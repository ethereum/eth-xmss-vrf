//! Cross-platform GPU key generation via `wgpu` (Vulkan, Metal, DX12) for both leanXMSS and
//! leanVRF.
//!
//! One reusable [`GpuKeygen`] context compiles all compute pipelines once and executes bounded GPU
//! submissions so individual dispatches stay well below OS GPU watchdog timeouts.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, mpsc};

use zeroize::Zeroizing;

use crate::keygen::{BatchChecker, BatchProgress};
use crate::vrf::Value;
use crate::xmss::{Digest, PublicParam};
use crate::{Error, Seed};

const XMSS_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss.wgsl")
);
const XMSS_FOLD_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_fold.wgsl")
);
const VRF_WGSL: &str = concat!(include_str!("keccak.wgsl"), "\n", include_str!("vrf.wgsl"));

fn lock_unpoisoned<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

enum AdapterPolicy {
    HardwareOnly,
    AllowSoftware,
}

struct BatchCaps {
    xmss_nodes: u32,
    vrf_subtrees: u32,
    verify_threads: usize,
}

// Keep dispatches below Windows' 2 s TDR watchdog even on low-power display GPUs.
const CONSERVATIVE: BatchCaps = BatchCaps {
    xmss_nodes: 32,       // 2^18 leaves, 1,024 level-8 workgroups, ~70M permutations
    vrf_subtrees: 16_384, // 2^24 slots, 128 workgroups, ~38.5M permutations
    verify_threads: 2,    // Integrated GPUs share bandwidth and power with the CPU.
};

// Amortize wave tails on high-SM cards while staying below TDR and 65,535 workgroups.
const DISCRETE: BatchCaps = BatchCaps {
    xmss_nodes: 128,       // 2^20 leaves, 4,096 level-8 workgroups, ~279M permutations
    vrf_subtrees: 131_072, // 2^27 slots, 1,024 workgroups, ~308M permutations
    verify_threads: 8,
};

/// Level-10 subtrees (1,024-slot batches) computed per VRF workgroup (`128` threads x 1 subtree).
const VRF_SUBTREES_PER_WG: u32 = 128;

/// One cached level's reusable buffers, with `N` bytes per node and `P` bytes per uniform.
struct Batches<'a, const N: usize, const P: usize> {
    gpu: &'a GpuKeygen,
    count: usize,
    cap: usize,
    staging: wgpu::Buffer,
    params: wgpu::Buffer,
    storage: wgpu::Buffer,
    readback: wgpu::Buffer,
    bind_group: wgpu::BindGroup,
}

impl<'a, const N: usize, const P: usize> Batches<'a, N, P> {
    fn new(
        gpu: &'a GpuKeygen,
        count: usize,
        max_nodes: usize,
        progress: &mut BatchProgress<'_>,
    ) -> Result<Self, Error> {
        progress.check_cancelled()?;
        gpu.check_device_error()?;
        let cap = count.min(max_nodes);
        let output_bytes = (cap * N) as u64;
        let staging = gpu.buffer(
            "eth-xmss-vrf-params-staging",
            P as u64,
            wgpu::BufferUsages::MAP_WRITE | wgpu::BufferUsages::COPY_SRC,
        );
        let params = gpu.buffer(
            "eth-xmss-vrf-params",
            P as u64,
            wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
        );
        let storage = gpu.buffer(
            "eth-xmss-vrf-output",
            output_bytes,
            wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
        );
        let readback = gpu.buffer(
            "eth-xmss-vrf-readback",
            output_bytes,
            wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        );
        let bind_group = gpu.create_params_storage_bg("eth-xmss-vrf-keygen-bg", &params, &storage);
        Ok(Self {
            gpu,
            count,
            cap,
            staging,
            params,
            storage,
            readback,
            bind_group,
        })
    }

    // Use our own wipeable staging buffer, not wgpu's temporary queue upload buffers.
    fn upload(&self, label: &str, data: &[u8; P]) -> Result<wgpu::CommandEncoder, Error> {
        let slice = self.staging.slice(..);
        let (tx, rx) = mpsc::channel();
        slice.map_async(wgpu::MapMode::Write, move |res| {
            let _ = tx.send(res);
        });
        self.gpu
            .device
            .poll(wgpu::PollType::Wait {
                submission_index: None,
                timeout: None,
            })
            .map_err(|e| Error::Gpu(format!("GPU staging poll failed: {e}")))?;
        rx.recv()
            .map_err(|_| Error::Gpu("GPU staging map channel closed".to_owned()))?
            .map_err(|e| Error::Gpu(format!("GPU staging buffer map failed: {e}")))?;
        slice
            .get_mapped_range_mut()
            .map_err(|e| Error::Gpu(format!("GPU staging mapped range failed: {e}")))?
            .copy_from_slice(data);
        self.staging.unmap();
        let mut encoder = self
            .gpu
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor { label: Some(label) });
        encoder.copy_buffer_to_buffer(&self.staging, 0, &self.params, 0, P as u64);
        Ok(encoder)
    }

    fn run<F>(
        &self,
        progress: &mut BatchProgress<'_>,
        cache: &mut Vec<[u8; N]>,
        checker: &mut BatchChecker<[u8; N], F>,
        mut encode: impl FnMut(u32, u32) -> Result<wgpu::CommandEncoder, Error>,
    ) -> Result<(), Error>
    where
        F: FnMut(usize) -> [u8; N],
    {
        // VRF may already have a CPU-computed left boundary. Checker indices are GPU-relative.
        let start = cache.len();
        for offset in (0..self.count).step_by(self.cap) {
            progress.check_cancelled()?;
            let nodes = (self.count - offset).min(self.cap);
            let bytes = (nodes * N) as u64;
            let mut encoder = encode(offset as u32, nodes as u32)?;
            encoder.copy_buffer_to_buffer(&self.storage, 0, &self.readback, 0, bytes);
            let submission = self.gpu.queue.submit(Some(encoder.finish()));

            // Check the previous batch while this submission is in flight.
            checker.verify_pending(progress)?;
            self.gpu.readback_chunks(&self.readback, bytes, submission, cache)?;

            let end = start + offset + nodes;
            checker.stage_batch(offset, &cache[start + offset..end]);
            progress.advance(end as u64)?;
        }
        checker.verify_pending(progress)
    }
}

/// Drain in-flight work and wipe both seed buffers even on errors, cancellation or unwind.
/// Device loss can also make wgpu panic, so cleanup must remain best-effort.
impl<const N: usize, const P: usize> Drop for Batches<'_, N, P> {
    fn drop(&mut self) {
        if self.gpu.device_lost.load(Ordering::Acquire) {
            return;
        }
        let _ = catch_unwind(AssertUnwindSafe(|| {
            let Ok(encoder) = self.upload("eth-xmss-vrf-wipe-enc", &[0; P]) else {
                return;
            };
            if let Some(idx) = self.gpu.queue.submit(Some(encoder.finish())) {
                let _ = self.gpu.device.poll(wgpu::PollType::Wait {
                    submission_index: Some(idx),
                    timeout: None,
                });
            }
        }));
    }
}

fn dispatch(
    encoder: &mut wgpu::CommandEncoder,
    label: &str,
    pipeline: &wgpu::ComputePipeline,
    groups: &[&wgpu::BindGroup],
    workgroups: u32,
) {
    let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
        label: Some(label),
        timestamp_writes: None,
    });
    pass.set_pipeline(pipeline);
    for (index, &group) in groups.iter().enumerate() {
        pass.set_bind_group(index as u32, group, &[]);
    }
    pass.dispatch_workgroups(workgroups, 1, 1);
}

/// Reusable `wgpu` compute context for leanXMSS and leanVRF key generation.
pub struct GpuKeygen {
    adapter_name: String,
    backend_name: String,
    software: bool,
    caps: BatchCaps,
    device: wgpu::Device,
    queue: wgpu::Queue,
    bind_group_layout: wgpu::BindGroupLayout,
    xmss_level8_bgl: wgpu::BindGroupLayout,
    xmss_pipeline: wgpu::ComputePipeline,
    xmss_fold_pipeline: wgpu::ComputePipeline,
    vrf_pipeline: wgpu::ComputePipeline,
    device_error: Arc<Mutex<Option<String>>>,
    device_lost: Arc<AtomicBool>,
}

impl GpuKeygen {
    /// Initializes a hardware GPU adapter and compiles the leanXMSS and leanVRF keygen compute
    /// shaders.
    ///
    /// Rejects CPU software emulators (such as Mesa `llvmpipe` or Microsoft WARP) because native
    /// CPU keygen is substantially faster than emulating WGSL on the CPU. Use
    /// [`Self::new_allow_software`] in test/CI environments that intentionally run on software
    /// Vulkan/DX12 drivers.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::Gpu`] if no hardware GPU adapter or device can be initialized.
    pub fn new() -> Result<Self, Error> {
        pollster::block_on(Self::new_async(AdapterPolicy::HardwareOnly))
    }

    /// Initializes a GPU adapter (including CPU software emulators such as Mesa `llvmpipe` or
    /// Microsoft WARP when no hardware GPU is present) and compiles both keygen compute shaders.
    ///
    /// Intended for CI and testing; production callers should prefer [`Self::new`].
    ///
    /// # Errors
    ///
    /// Fails with [`Error::Gpu`] if no GPU adapter or device can be initialized.
    pub fn new_allow_software() -> Result<Self, Error> {
        pollster::block_on(Self::new_async(AdapterPolicy::AllowSoftware))
    }

    async fn new_async(policy: AdapterPolicy) -> Result<Self, Error> {
        let instance = wgpu::Instance::default();
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                ..Default::default()
            })
            .await
            .map_err(|e| Error::Gpu(format!("no suitable GPU adapter found: {e}")))?;

        let info = adapter.get_info();
        if let (wgpu::DeviceType::Cpu, AdapterPolicy::HardwareOnly) = (info.device_type, policy) {
            return Err(Error::Gpu(format!(
                "only software GPU adapter '{}' ({:?}) found; use CPU keygen instead (or GpuKeygen::new_allow_software for testing)",
                info.name, info.backend
            )));
        }
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor {
                label: Some("eth-xmss-vrf-gpu"),
                required_limits: wgpu::Limits::downlevel_defaults().using_resolution(adapter.limits()),
                memory_hints: wgpu::MemoryHints::Performance,
                ..Default::default()
            })
            .await
            .map_err(|e| Error::Gpu(format!("failed to create GPU device: {e}")))?;

        let device_error: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
        let device_lost = Arc::new(AtomicBool::new(false));
        {
            let slot = Arc::clone(&device_error);
            device.on_uncaptured_error(Arc::new(move |err| {
                lock_unpoisoned(&slot).get_or_insert_with(|| err.to_string());
            }));
        }
        {
            let slot = Arc::clone(&device_error);
            let lost = Arc::clone(&device_lost);
            device.set_device_lost_callback(move |reason, msg| {
                if reason != wgpu::DeviceLostReason::Destroyed {
                    lost.store(true, Ordering::Release);
                    lock_unpoisoned(&slot).get_or_insert_with(|| format!("device lost ({reason:?}): {msg}"));
                }
            });
        }

        let binding = |binding, ty| wgpu::BindGroupLayoutEntry {
            binding,
            visibility: wgpu::ShaderStages::COMPUTE,
            ty: wgpu::BindingType::Buffer {
                ty,
                has_dynamic_offset: false,
                min_binding_size: None,
            },
            count: None,
        };
        let bind_group_layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("eth-xmss-vrf-keygen-bgl"),
            entries: &[
                binding(0, wgpu::BufferBindingType::Uniform),
                binding(1, wgpu::BufferBindingType::Storage { read_only: false }),
            ],
        });
        let xmss_level8_bgl = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("eth-xmss-level8-bgl"),
            entries: &[binding(0, wgpu::BufferBindingType::Storage { read_only: true })],
        });

        let pipeline_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("eth-xmss-vrf-keygen-layout"),
            bind_group_layouts: &[Some(&bind_group_layout)],
            immediate_size: 0,
        });

        let xmss_fold_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("eth-xmss-fold-layout"),
            bind_group_layouts: &[Some(&bind_group_layout), Some(&xmss_level8_bgl)],
            immediate_size: 0,
        });

        let pipeline = |shader_label, label, source: &'static str, layout, entry| {
            let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some(shader_label),
                source: wgpu::ShaderSource::Wgsl(source.into()),
            });
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some(label),
                layout: Some(layout),
                module: &module,
                entry_point: Some(entry),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            })
        };
        let xmss_pipeline = pipeline(
            "eth-xmss-keygen-shader",
            "eth-xmss-keygen-pipeline",
            XMSS_WGSL,
            &pipeline_layout,
            "main",
        );
        let xmss_fold_pipeline = pipeline(
            "eth-xmss-fold-shader",
            "eth-xmss-fold-pipeline",
            XMSS_FOLD_WGSL,
            &xmss_fold_layout,
            "fold_level8_to_13",
        );
        let vrf_pipeline = pipeline(
            "eth-vrf-keygen-shader",
            "eth-vrf-keygen-pipeline",
            VRF_WGSL,
            &pipeline_layout,
            "main",
        );

        let gpu = Self {
            adapter_name: info.name,
            backend_name: format!("{:?}", info.backend),
            software: info.device_type == wgpu::DeviceType::Cpu,
            caps: if info.device_type == wgpu::DeviceType::DiscreteGpu {
                DISCRETE
            } else {
                CONSERVATIVE
            },
            device,
            queue,
            bind_group_layout,
            xmss_level8_bgl,
            xmss_pipeline,
            xmss_fold_pipeline,
            vrf_pipeline,
            device_error,
            device_lost,
        };
        gpu.check_device_error()?;
        Ok(gpu)
    }

    fn check_device_error(&self) -> Result<(), Error> {
        if let Some(msg) = lock_unpoisoned(&self.device_error).as_deref() {
            return Err(Error::Gpu(format!("GPU device error: {msg}")));
        }
        Ok(())
    }

    /// Name of the active GPU device (e.g. `"NVIDIA GeForce RTX 5090"`).
    pub fn adapter_name(&self) -> &str {
        &self.adapter_name
    }

    /// Active `wgpu` backend name (e.g. `"Vulkan"`, `"Metal"`, `"Dx12"`).
    pub fn backend_name(&self) -> &str {
        &self.backend_name
    }

    /// Returns `true` if the active adapter is a CPU software emulator (e.g. `llvmpipe` or WARP).
    pub fn is_software_adapter(&self) -> bool {
        self.software
    }

    pub(crate) fn verify_thread_cap(&self) -> usize {
        self.caps.verify_threads
    }

    /// Computes all `count = 2^(b - 13)` leanXMSS level-13 Merkle tree nodes for `b >= 13`,
    /// overlapping each previous batch's CPU cross-check with the next GPU dispatch.
    pub(crate) fn compute_xmss_cached_level(
        &self,
        pp: &PublicParam,
        seed: &Seed,
        first_node: u32,
        count: usize,
        progress: &mut BatchProgress<'_>,
        checker: &mut BatchChecker<Digest, impl FnMut(usize) -> Digest>,
    ) -> Result<Vec<Digest>, Error> {
        let max_batch_nodes = self.caps.xmss_nodes;
        assert!(max_batch_nodes > 0 && max_batch_nodes <= 2_047);
        let end_node = u64::from(first_node).checked_add(count as u64);
        assert!(
            end_node.is_some_and(|e| e <= (1u64 << 19)),
            "XMSS GPU node range overflows 2^19 level-13 nodes"
        );
        if count == 0 {
            return Ok(Vec::new());
        }
        let batches = Batches::new(self, count, max_batch_nodes as usize, progress)?;
        // 32 level-8 nodes per level-13 node, each stored bit-interleaved as 6 u32s (24 B).
        let level8_buf = self.buffer(
            "eth-xmss-level8",
            (batches.cap * 32 * 24) as u64,
            wgpu::BufferUsages::STORAGE,
        );
        let level8_out = self.create_params_storage_bg("eth-xmss-pass1-bg", &batches.params, &level8_buf);
        let level8_in = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("eth-xmss-pass2-bg1"),
            layout: &self.xmss_level8_bgl,
            entries: &[wgpu::BindGroupEntry {
                binding: 0,
                resource: level8_buf.as_entire_binding(),
            }],
        });

        // `Params` in xmss.wgsl and xmss_fold.wgsl: pp, base, count, pad, seed.
        let mut params = Zeroizing::new([0u8; 64]);
        params[..20].copy_from_slice(pp);
        params[32..].copy_from_slice(seed);
        let mut cached = Vec::with_capacity(count);
        batches.run(progress, &mut cached, checker, |offset, nodes| {
            params[20..24].copy_from_slice(&(first_node + offset).to_le_bytes());
            params[24..28].copy_from_slice(&nodes.to_le_bytes());
            let mut encoder = batches.upload("eth-xmss-keygen-enc", &params)?;
            dispatch(
                &mut encoder,
                "eth-xmss-level8-pass",
                &self.xmss_pipeline,
                &[&level8_out],
                nodes << 5,
            );
            dispatch(
                &mut encoder,
                "eth-xmss-fold-pass",
                &self.xmss_fold_pipeline,
                &[&batches.bind_group, &level8_in],
                nodes.div_ceil(64),
            );
            Ok(encoder)
        })?;
        Ok(cached)
    }

    /// Appends `count` full leanVRF Merkle nodes at height `10 + fold_steps` (`fold_steps <= 6`),
    /// starting at node index `first_node`, overlapping each previous batch's CPU cross-check with
    /// the next GPU dispatch.
    pub(crate) fn compute_vrf_cached_level(
        &self,
        seed: &Seed,
        first_node: u64,
        count: usize,
        fold_steps: usize,
        progress: &mut BatchProgress<'_>,
        cache: &mut Vec<Value>,
        checker: &mut BatchChecker<Value, impl FnMut(usize) -> Value>,
    ) -> Result<(), Error> {
        let max_batch_subtrees = self.caps.vrf_subtrees;
        assert!(fold_steps <= 6, "VRF GPU fold_steps {fold_steps} exceeds max 6");
        let end_batch = first_node
            .checked_add(count as u64)
            .and_then(|n| n.checked_shl(fold_steps as u32));
        assert!(
            end_batch.is_some_and(|e| e <= (1u64 << 22)),
            "VRF GPU batch range overflows 2^22 secret batches"
        );
        if count == 0 {
            return Ok(());
        }
        let max_nodes = ((max_batch_subtrees as usize) >> fold_steps).max(1);
        let batches = Batches::new(self, count, max_nodes, progress)?;
        let nodes_per_wg = VRF_SUBTREES_PER_WG >> fold_steps;

        // `Params` in vrf.wgsl: seed, base batch, count, fold steps, pad.
        let mut params = Zeroizing::new([0u8; 48]);
        params[..32].copy_from_slice(seed);
        params[40..44].copy_from_slice(&(fold_steps as u32).to_le_bytes());
        batches.run(progress, cache, checker, |offset, nodes| {
            let base_batch = ((first_node + u64::from(offset)) << fold_steps) as u32;
            params[32..36].copy_from_slice(&base_batch.to_le_bytes());
            params[36..40].copy_from_slice(&nodes.to_le_bytes());
            let mut encoder = batches.upload("eth-vrf-keygen-enc", &params)?;
            dispatch(
                &mut encoder,
                "eth-vrf-keygen-pass",
                &self.vrf_pipeline,
                &[&batches.bind_group],
                nodes.div_ceil(nodes_per_wg),
            );
            Ok(encoder)
        })
    }

    fn buffer(&self, label: &str, size: u64, usage: wgpu::BufferUsages) -> wgpu::Buffer {
        self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some(label),
            size,
            usage,
            mapped_at_creation: false,
        })
    }

    fn create_params_storage_bg(
        &self,
        label: &str,
        params_buf: &wgpu::Buffer,
        storage_buf: &wgpu::Buffer,
    ) -> wgpu::BindGroup {
        self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some(label),
            layout: &self.bind_group_layout,
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: params_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: storage_buf.as_entire_binding(),
                },
            ],
        })
    }

    fn readback_chunks<const N: usize>(
        &self,
        readback_buf: &wgpu::Buffer,
        copy_bytes: u64,
        submission: Option<wgpu::SubmissionIndex>,
        out: &mut Vec<[u8; N]>,
    ) -> Result<(), Error> {
        self.check_device_error()?;
        let slice = readback_buf.slice(0..copy_bytes);
        let (tx, rx) = mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        self.device
            .poll(wgpu::PollType::Wait {
                submission_index: submission,
                timeout: None,
            })
            .map_err(|e| Error::Gpu(format!("GPU poll failed: {e}")))?;
        self.check_device_error()?;
        rx.recv()
            .map_err(|_| Error::Gpu("GPU readback channel closed".to_owned()))?
            .map_err(|e| Error::Gpu(format!("GPU buffer map failed: {e}")))?;

        {
            let mapped = slice
                .get_mapped_range()
                .map_err(|e| Error::Gpu(format!("GPU mapped range failed: {e}")))?;
            out.extend_from_slice(mapped.as_chunks::<N>().0);
        }
        readback_buf.unmap();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::GpuKeygen;
    use crate::keygen::{BatchChecker, BatchProgress};
    use crate::{CancelToken, Error, KeygenOptions, SEED_LEN, vrf, xmss};

    fn test_gpu() -> GpuKeygen {
        GpuKeygen::new_allow_software().expect("GPU or software Vulkan adapter")
    }

    #[test]
    fn xmss_gpu_keygen_matches_cpu_bit_for_bit() {
        let gpu = test_gpu();
        if gpu.is_software_adapter() {
            // Default `GpuKeygen::new()` must reject CPU software emulators.
            assert!(matches!(GpuKeygen::new(), Err(Error::Gpu(_))));
        }
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
        let message: [u8; 40] = core::array::from_fn(|i| (i as u8).wrapping_mul(19).wrapping_add(3));

        // Exercises CPU fallback (b < 13), exact cached level (b = 13), and multi-node GPU folding.
        for b in [4u32, 12, 13, 14, 16] {
            let cpu_sk = xmss::SecretKey::from_seed(&seed, b).unwrap();
            let gpu_sk = xmss::SecretKey::from_seed_gpu(&gpu, &seed, b).unwrap();
            assert_eq!(gpu_sk.public_key(), cpu_sk.public_key(), "pk mismatch at b={b}");
            assert_eq!(
                gpu_sk.cache_to_bytes(),
                cpu_sk.cache_to_bytes(),
                "cache mismatch at b={b}"
            );
            let sig = gpu_sk.sign(&message, (1u32 << b) - 1).unwrap();
            gpu_sk.public_key().verify(&message, &sig).unwrap();
        }

        // Targeted high leaf-index check: top two level-13 subtrees of a 2^32-leaf tree
        // (leaves 2^32 - 16384 .. 2^32), exercising all high bytes of big-endian leaf indices.
        let pp: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(41).wrapping_add(5));
        let high_first = (1u32 << 19) - 2;
        let mut progress = BatchProgress::new(2, KeygenOptions::new()).unwrap();
        let gpu_high = gpu
            .compute_xmss_cached_level(&pp, &seed, high_first, 2, &mut progress, &mut BatchChecker::noop())
            .unwrap();
        for (i, node) in gpu_high.iter().enumerate() {
            let first_leaf = (high_first + i as u32) << 13;
            let cpu_node = xmss::keygen::cached_subtree_root(&pp, &seed, 32, first_leaf);
            assert_eq!(*node, cpu_node, "high-index XMSS node mismatch at offset {i}");
        }
    }

    #[test]
    fn vrf_gpu_keygen_matches_cpu_bit_for_bit() {
        let gpu = test_gpu();
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(53).wrapping_add(7));

        // Empty range must return InvalidVrfRange.
        assert_eq!(
            vrf::SecretKey::from_seed_gpu(&gpu, &seed, core::ops::RangeInclusive::new(10, 5)).unwrap_err(),
            Error::InvalidVrfRange { first: 10, last: 5 }
        );

        let ranges = [
            // Small subrange (CPU fallback, level < 10)
            0..=0,
            100..=1_999,
            0..=(1 << 16) - 1,
            // Aligned multi-subtree ranges hitting GPU at level=10 (fold_steps=0)
            0..=(1 << 19) - 1,
            0..=(1 << 20) - 1,
            // Unaligned subrange crossing cached-subtree boundaries on both ends (level=10)
            37..=(1 << 19) + 123,
            // Unaligned subrange near u32::MAX (level=10, exercises high batch indices)
            (u32::MAX - 300_000)..=u32::MAX,
            // Range with 2^20 + 1 slots -> level=11 (fold_steps=1), unaligned right boundary
            0..=(1 << 20),
            // Unaligned on both ends at level=11 (fold_steps=1)
            5_000..=(1 << 20) + 7_777,
        ];

        for slots in ranges {
            let cpu_sk = vrf::SecretKey::from_seed(&seed, slots.clone()).unwrap();
            let mut events = Vec::new();
            let options = KeygenOptions::new().with_progress(|done, total| events.push((done, total)));
            let gpu_sk = vrf::SecretKey::from_seed_gpu_with_options(&gpu, &seed, slots.clone(), options).unwrap();
            if slots == (37..=(1 << 19) + 123) {
                // Both partial nodes count toward progress, but not GPU checker indices.
                assert_eq!(events.first(), Some(&(1, 513)));
                assert_eq!(events.last(), Some(&(513, 513)));
                assert!(events.windows(2).all(|pair| pair[0].0 < pair[1].0));
            }
            assert_eq!(gpu_sk.public_key(), cpu_sk.public_key(), "pk mismatch for {slots:?}");
            assert_eq!(
                gpu_sk.cache_to_bytes(),
                cpu_sk.cache_to_bytes(),
                "cache mismatch for {slots:?}"
            );

            // Round-trip through from_cache_bytes and verify boundary + interior slots.
            let pk = gpu_sk.public_key();
            let reloaded = vrf::SecretKey::from_cache_bytes(&seed, &pk, &gpu_sk.cache_to_bytes()).unwrap();
            let first = *slots.start();
            let last = *slots.end();
            let mid = first + (last - first) / 2;
            for slot in [first, mid, last] {
                let proof = reloaded.prove(slot).unwrap();
                let out = pk.verify(slot.into(), &proof).unwrap();
                assert_eq!(out, proof.output());
            }
        }
    }

    #[test]
    fn vrf_gpu_fold_steps_zero_through_six_match_cpu() {
        let gpu = test_gpu();
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(73).wrapping_add(19));

        // Build a 2^17-slot CPU tree (covering two level-16 subtrees: indices 0 and 1).
        let cpu_sk = vrf::SecretKey::from_seed(&seed, 0..=(1 << 17) - 1).unwrap();
        let proof_zero = cpu_sk.prove(0).unwrap().to_bytes();
        let proof_high = cpu_sk.prove(1 << 16).unwrap().to_bytes();

        for fold_steps in 0..=6usize {
            let level = 10 + fold_steps;
            let mut progress = BatchProgress::new(2, KeygenOptions::new()).unwrap();
            let mut nodes = Vec::with_capacity(2);
            gpu.compute_vrf_cached_level(
                &seed,
                0,
                2,
                fold_steps,
                &mut progress,
                &mut nodes,
                &mut BatchChecker::noop(),
            )
            .unwrap();
            assert_eq!(nodes.len(), 2);

            // Proof layout: 40-byte secret followed by 32 x 40-byte siblings bottom-up.
            // Sibling of slot 0 at `level` is node `(level, 1)`.
            let cpu_node1 = &proof_zero[(level + 1) * 40..(level + 2) * 40];
            assert_eq!(
                nodes[1].as_slice(),
                cpu_node1,
                "node 1 mismatch at fold_steps={fold_steps} (level={level})"
            );

            if fold_steps == 6 {
                // Sibling of slot 2^16 at level 16 is node `(16, 0)`.
                let cpu_node0 = &proof_high[(level + 1) * 40..(level + 2) * 40];
                assert_eq!(
                    nodes[0].as_slice(),
                    cpu_node0,
                    "node 0 mismatch at fold_steps=6 (level=16)"
                );
            }
        }

        // 3 height-16 (fold_steps=6) nodes ending at node 65_535 (slots up to u32::MAX),
        // exercising max u32 slot indices and a partial final workgroup (2 nodes + 1 node).
        let high_cpu = vrf::SecretKey::from_seed(&seed, (65_532u32 << 16)..=u32::MAX).unwrap();
        let mut high_progress = BatchProgress::new(3, KeygenOptions::new()).unwrap();
        let mut high_gpu = Vec::with_capacity(3);
        gpu.compute_vrf_cached_level(
            &seed,
            65_533,
            3,
            6,
            &mut high_progress,
            &mut high_gpu,
            &mut BatchChecker::noop(),
        )
        .unwrap();
        assert_eq!(high_gpu.len(), 3);
        let expected_siblings = [
            high_cpu.prove(65_532u32 << 16).unwrap().to_bytes(), // sibling at lv 16 is 65_533
            high_cpu.prove(65_535u32 << 16).unwrap().to_bytes(), // sibling at lv 16 is 65_534
            high_cpu.prove(65_534u32 << 16).unwrap().to_bytes(), // sibling at lv 16 is 65_535
        ];
        for (i, proof) in expected_siblings.iter().enumerate() {
            let cpu_node = &proof[(16 + 1) * 40..(16 + 2) * 40];
            assert_eq!(
                high_gpu[i].as_slice(),
                cpu_node,
                "high-index VRF height-16 node mismatch at index {}",
                65_533 + i
            );
        }
    }

    #[test]
    fn multi_batch_loops_match_single_batch_and_support_options() {
        let mut gpu = test_gpu();
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(97).wrapping_add(23));
        let pp: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(29).wrapping_add(13));

        // XMSS: 5 level-13 nodes split across 3 batches (2 + 2 + 1).
        let mut p1 = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let xmss_single = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p1, &mut BatchChecker::noop())
            .unwrap();
        gpu.caps.xmss_nodes = 2;
        let mut xmss_events = Vec::new();
        let mut p2 = BatchProgress::new(
            5,
            KeygenOptions::new().with_progress(|done, total| xmss_events.push((done, total))),
        )
        .unwrap();
        let xmss_multi = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p2, &mut BatchChecker::noop())
            .unwrap();
        p2.finish().unwrap();
        assert_eq!(xmss_multi, xmss_single);
        assert_eq!(xmss_events.last().copied(), Some((5, 5)));
        assert!(
            xmss_events
                .windows(2)
                .all(|w| w[0].0 < w[1].0 && w[0].1 == 5 && w[1].1 == 5),
            "XMSS progress events not strictly monotonic: {xmss_events:?}"
        );

        // Cancel between multi-batch XMSS dispatches.
        let token = CancelToken::new();
        let token_cb = token.clone();
        let mut p_cancel = BatchProgress::new(
            5,
            KeygenOptions::new()
                .with_cancel(token)
                .with_progress(move |_, _| token_cb.cancel()),
        )
        .unwrap();
        let err = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p_cancel, &mut BatchChecker::noop())
            .unwrap_err();
        assert_eq!(err, Error::Cancelled);

        // VRF: 10 level-11 nodes (fold_steps=1, 20 secret batches) split across 4 batches of 6
        // secret batches (= 3 nodes/batch -> 3 + 3 + 3 + 1).
        let mut vp1 = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut vrf_single = Vec::with_capacity(10);
        gpu.compute_vrf_cached_level(&seed, 5, 10, 1, &mut vp1, &mut vrf_single, &mut BatchChecker::noop())
            .unwrap();
        gpu.caps.vrf_subtrees = 6;
        let mut vrf_events = Vec::new();
        let mut vp2 = BatchProgress::new(
            10,
            KeygenOptions::new().with_progress(|done, total| vrf_events.push((done, total))),
        )
        .unwrap();
        let mut vrf_multi = Vec::with_capacity(10);
        gpu.compute_vrf_cached_level(&seed, 5, 10, 1, &mut vp2, &mut vrf_multi, &mut BatchChecker::noop())
            .unwrap();
        vp2.finish().unwrap();
        assert_eq!(vrf_multi, vrf_single);
        assert_eq!(vrf_events.last().copied(), Some((10, 10)));
        assert!(
            vrf_events
                .windows(2)
                .all(|w| w[0].0 < w[1].0 && w[0].1 == 10 && w[1].1 == 10),
            "VRF progress events not strictly monotonic: {vrf_events:?}"
        );

        // Cancel between multi-batch VRF dispatches, then verify the GpuKeygen context remains
        // clean and reusable afterward.
        let vtoken = CancelToken::new();
        let vtoken_cb = vtoken.clone();
        let mut vp_cancel = BatchProgress::new(
            10,
            KeygenOptions::new()
                .with_cancel(vtoken)
                .with_progress(move |_, _| vtoken_cb.cancel()),
        )
        .unwrap();
        let verr = gpu
            .compute_vrf_cached_level(
                &seed,
                5,
                10,
                1,
                &mut vp_cancel,
                &mut Vec::with_capacity(10),
                &mut BatchChecker::noop(),
            )
            .unwrap_err();
        assert_eq!(verr, Error::Cancelled);

        // Context remains clean and produces identical output after cancellation.
        let mut vp_after = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut vrf_after = Vec::with_capacity(10);
        gpu.compute_vrf_cached_level(
            &seed,
            5,
            10,
            1,
            &mut vp_after,
            &mut vrf_after,
            &mut BatchChecker::noop(),
        )
        .unwrap();
        assert_eq!(vrf_after, vrf_single);

        // Pre-cancelled token aborts high-level from_seed_gpu_with_options before any GPU work.
        let pre = CancelToken::new();
        pre.cancel();
        assert_eq!(
            xmss::SecretKey::from_seed_gpu_with_options(&gpu, &seed, 13, KeygenOptions::new().with_cancel(pre.clone()))
                .unwrap_err(),
            Error::Cancelled
        );
        assert_eq!(
            vrf::SecretKey::from_seed_gpu_with_options(
                &gpu,
                &seed,
                0..=(1 << 19) - 1,
                KeygenOptions::new().with_cancel(pre)
            )
            .unwrap_err(),
            Error::Cancelled
        );
    }

    #[test]
    fn multi_batch_checker_overlaps_fails_fast_and_recovers_context() {
        let mut gpu = test_gpu();
        gpu.caps.xmss_nodes = 2;
        gpu.caps.vrf_subtrees = 3;
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(61).wrapping_add(17));
        let pp: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(31).wrapping_add(9));

        // 1. Real multi-batch XMSS (5 nodes across 3 batches of cap 2) with real BatchChecker.
        let mut p_ok = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let mut checked_xmss = Vec::new();
        let mut xmss_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            checked_xmss.push(idx);
            xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13)
        });
        let xmss_ok = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p_ok, &mut xmss_checker)
            .unwrap();
        assert_eq!(xmss_ok.len(), 5);
        assert!(checked_xmss.contains(&0) && checked_xmss.contains(&4));
        assert!(
            checked_xmss.iter().any(|&i| (2..4).contains(&i)),
            "middle batch must be checked: {checked_xmss:?}"
        );

        // 2. Forced mismatch in batch 0 fails inside `verify_pending` *while batch 1 is in-flight*
        // on the GPU, exercising `Batches::drop` drain and leaving `gpu` clean for reuse.
        let mut p_bad = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let mut bad_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            let mut node = xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13);
            if idx == 0 {
                node[0] ^= 0xff;
            }
            node
        });
        let err = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p_bad, &mut bad_checker)
            .unwrap_err();
        assert!(
            matches!(err, Error::Gpu(ref msg) if msg.contains("node 0 of 5")),
            "expected fail-fast Error::Gpu at node 0, got {err:?}"
        );

        // Context remains clean after mid-flight Error::Gpu drain.
        let mut p_after_err = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let xmss_after_err = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p_after_err, &mut BatchChecker::noop())
            .unwrap();
        assert_eq!(xmss_after_err, xmss_ok);

        // 3. Cancellation inside `verify_pending` while batch 1 is in-flight drains cleanly and
        // leaves `gpu` reusable.
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut p_cancel = BatchProgress::new(5, KeygenOptions::new().with_cancel(token)).unwrap();
        let mut cancel_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            token_chk.cancel();
            xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13)
        });
        let cerr = gpu
            .compute_xmss_cached_level(&pp, &seed, 0, 5, &mut p_cancel, &mut cancel_checker)
            .unwrap_err();
        assert_eq!(cerr, Error::Cancelled);

        // 4. Real multi-batch VRF (10 nodes across 4 batches) with mid-flight mismatch + reuse.
        let cpu_vrf = vrf::SecretKey::from_seed(&seed, 0..=(1 << 20) - 1).unwrap();
        let cache = cpu_vrf.cache_to_bytes();
        let cpu_nodes = cache[8..].as_chunks::<40>().0;

        let mut vp_ok = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut checked_vrf = Vec::new();
        let mut vrf_checker = BatchChecker::new("leanVRF", 10, &seed, |idx| {
            checked_vrf.push(idx);
            cpu_nodes[idx]
        });
        let mut vrf_ok = Vec::with_capacity(10);
        gpu.compute_vrf_cached_level(&seed, 0, 10, 0, &mut vp_ok, &mut vrf_ok, &mut vrf_checker)
            .unwrap();
        assert_eq!(vrf_ok, cpu_nodes[..10]);
        assert!(checked_vrf.contains(&0) && checked_vrf.contains(&9));

        let mut vp_bad = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut vrf_bad_checker = BatchChecker::new("leanVRF", 10, &seed, |idx| {
            let mut n = cpu_nodes[idx];
            if idx == 0 {
                n[0] ^= 0xff;
            }
            n
        });
        let verr = gpu
            .compute_vrf_cached_level(
                &seed,
                0,
                10,
                0,
                &mut vp_bad,
                &mut Vec::with_capacity(10),
                &mut vrf_bad_checker,
            )
            .unwrap_err();
        assert!(
            matches!(verr, Error::Gpu(ref msg) if msg.contains("node 0 of 10")),
            "expected fail-fast VRF Error::Gpu at node 0, got {verr:?}"
        );

        let mut vp_reuse = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut vrf_reuse = Vec::with_capacity(10);
        gpu.compute_vrf_cached_level(
            &seed,
            0,
            10,
            0,
            &mut vp_reuse,
            &mut vrf_reuse,
            &mut BatchChecker::noop(),
        )
        .unwrap();
        assert_eq!(vrf_reuse, cpu_nodes[..10]);
    }
}

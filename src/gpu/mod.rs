//! Cross-platform GPU key generation via `wgpu` (Vulkan, Metal, DX12) for both leanXMSS and
//! leanVRF.
//!
//! A [`GpuKeygen`] context reuses compiled compute pipelines and executes bounded GPU
//! submissions so individual dispatches stay well below OS GPU watchdog timeouts.

mod tuning;

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, mpsc};

use zeroize::Zeroizing;

use crate::keygen::{BatchChecker, BatchProgress};
use crate::vrf::VALUE_LEN as VRF_VALUE_LEN;
use crate::{Error, Seed};

const XMSS_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("keccak_f1600.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_chain.wgsl"),
    "\n",
    include_str!("xmss.wgsl")
);
// Keep the separator at the start of xmss_single.wgsl. This preserves the
// original shader bytes and cache keys in both LF and CRLF checkouts.
const XMSS_STREAMED_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("keccak_f1600.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_streamed_chain.wgsl"),
    "\n",
    include_str!("xmss_rate.wgsl"),
    include_str!("xmss_single.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
// Streamed leaf scheduling and fold, with a lane-complemented permutation.
const XMSS_COMPLEMENTED_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_complemented.wgsl"),
    "\n",
    include_str!("xmss_complemented_chain.wgsl"),
    "\n",
    include_str!("xmss_rate.wgsl"),
    include_str!("xmss_single.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
// Vulkan can schedule integer multiply-adds alongside bitwise operations.
const XMSS_MUL_ADD_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_mul_add.wgsl"),
    "\n",
    include_str!("xmss_complemented_chain.wgsl"),
    "\n",
    include_str!("xmss_rate.wgsl"),
    include_str!("xmss_single.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
// Metal uses one chain per iteration with indexed lanes and paired round constants.
const XMSS_INDEXED_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_indexed.wgsl"),
    "\n",
    include_str!("xmss_complemented_chain.wgsl"),
    include_str!("xmss_single.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
// Original complemented permutation with two chains per iteration on DX12.
const XMSS_PAIRED_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_complemented.wgsl"),
    "\n",
    include_str!("xmss_complemented_chain.wgsl"),
    "\n",
    include_str!("xmss_paired.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
// Same leaf scheduling and fold as Streamed, with the portable chain digest.
const XMSS_HYBRID_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("keccak_f1600.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_chain.wgsl"),
    "\n",
    include_str!("xmss_rate.wgsl"),
    include_str!("xmss_single.wgsl"),
    "\n",
    include_str!("xmss_streamed.wgsl")
);
const XMSS_FOLD_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("keccak_f1600.wgsl"),
    "\n",
    include_str!("xmss_common.wgsl"),
    "\n",
    include_str!("xmss_fold.wgsl")
);
const VRF_WGSL: &str = concat!(
    include_str!("keccak.wgsl"),
    "\n",
    include_str!("keccak_f1600.wgsl"),
    "\n",
    include_str!("vrf.wgsl")
);

fn lock_unpoisoned<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Conservative XMSS batch cap for integrated/virtual/software GPUs (`32 * 8,192 = 2^18` leaves,
/// `1,024` level-8 workgroups, ~70M Keccak permutations). Calibration can lower this on
/// slow display GPUs to reduce the risk of exceeding the OS watchdog timeout.
const MAX_XMSS_BATCH_NODES_CONSERVATIVE: u32 = 32;

/// XMSS batch cap for discrete GPUs (`128 * 8,192 = 2^20` leaves, `4,096` level-8 workgroups,
/// ~279M Keccak permutations) to amortize per-dispatch wave tails on high-SM cards while
/// remaining below WebGPU's 65,535 workgroup limit.
const MAX_XMSS_BATCH_NODES_DISCRETE: u32 = 128;

/// Conservative VRF batch cap for integrated/virtual/software GPUs (`16,384 * 1,024 = 2^24` slots,
/// `128` workgroups, ~38.5M Keccak permutations) to stay well below Windows' 2 s TDR watchdog.
const MAX_VRF_BATCH_SUBTREES_CONSERVATIVE: u32 = 16_384;

/// VRF batch cap for discrete GPUs (`131,072 * 1,024 = 2^27` slots, `1,024` workgroups, ~308M
/// Keccak permutations = 2,048 level-16 cached nodes) to avoid wave starvation on high-SM cards
/// while staying well below 2 s TDR and WebGPU's 65,535 workgroup limit.
const MAX_VRF_BATCH_SUBTREES_DISCRETE: u32 = 131_072;

/// Level-10 subtrees (1,024-slot batches) computed per VRF workgroup (`128` threads x 1 subtree).
const VRF_SUBTREES_PER_WG: u32 = 128;

/// Uniform buffer layout matching `struct Params` in `xmss.wgsl` and `xmss_fold.wgsl`
/// (`16 * u32 = 64` bytes).
struct XmssParams {
    pp: [u8; 20],
    base_node: u32,
    node_count: u32,
    seed: Zeroizing<Seed>,
}

impl XmssParams {
    const BYTES: usize = 16 * 4;

    fn to_le_bytes(&self) -> Zeroizing<[u8; Self::BYTES]> {
        let mut out = Zeroizing::new([0u8; Self::BYTES]);
        out[0..20].copy_from_slice(&self.pp);
        out[20..24].copy_from_slice(&self.base_node.to_le_bytes());
        out[24..28].copy_from_slice(&self.node_count.to_le_bytes());
        // Keep bytes 28..32 zero. The multiply-add shader uses ~_pad for wrapping negation.
        out[32..64].copy_from_slice(&*self.seed);
        out
    }
}

/// Uniform buffer layout matching `struct Params` in `vrf.wgsl` (`12 * u32 = 48` bytes).
struct VrfParams {
    seed: Zeroizing<Seed>,
    base_batch: u32,
    out_count: u32,
    fold_steps: u32,
}

impl VrfParams {
    const BYTES: usize = 12 * 4;

    fn to_le_bytes(&self) -> Zeroizing<[u8; Self::BYTES]> {
        let mut out = Zeroizing::new([0u8; Self::BYTES]);
        out[0..32].copy_from_slice(&*self.seed);
        out[32..36].copy_from_slice(&self.base_batch.to_le_bytes());
        out[36..40].copy_from_slice(&self.out_count.to_le_bytes());
        out[40..44].copy_from_slice(&self.fold_steps.to_le_bytes());
        // bytes 44..48: `_pad: u32 = 0`
        out
    }
}

const MAX_PARAMS_BYTES: usize = XmssParams::BYTES;
const _: () = assert!(VrfParams::BYTES <= MAX_PARAMS_BYTES);

struct BatchBuffers {
    params_staging: wgpu::Buffer,
    params_buf: wgpu::Buffer,
    storage_buf: wgpu::Buffer,
    readback_buf: wgpu::Buffer,
    bind_group: wgpu::BindGroup,
}

/// Best-effort wipe of the host-visible staging buffer and GPU `Params` uniform buffer holding
/// secret seed material on every exit path (including cancellation, errors, and unwinds), without
/// creating unzeroized `wgpu` staging buffers or panicking if the device was lost.
struct GpuBufWipe<'a> {
    device: &'a wgpu::Device,
    queue: &'a wgpu::Queue,
    staging: &'a wgpu::Buffer,
    params_buf: &'a wgpu::Buffer,
    len: usize,
    device_lost: &'a AtomicBool,
}

impl Drop for GpuBufWipe<'_> {
    fn drop(&mut self) {
        const ZEROS: [u8; MAX_PARAMS_BYTES] = [0u8; MAX_PARAMS_BYTES];
        if self.device_lost.load(Ordering::Acquire) {
            return;
        }
        let _ = catch_unwind(AssertUnwindSafe(|| {
            if write_staging_buffer(self.device, self.staging, &ZEROS[..self.len]).is_err() {
                return;
            }
            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("eth-xmss-vrf-wipe-enc"),
                });
            encoder.copy_buffer_to_buffer(self.staging, 0, self.params_buf, 0, self.len as u64);
            if let Some(idx) = self.queue.submit(Some(encoder.finish())) {
                let _ = self.device.poll(wgpu::PollType::Wait {
                    submission_index: Some(idx),
                    timeout: None,
                });
            }
        }));
    }
}

fn write_staging_buffer(
    device: &wgpu::Device,
    staging: &wgpu::Buffer,
    data: &[u8],
) -> Result<(), Error> {
    let slice = staging.slice(0..data.len() as u64);
    let (tx, rx) = mpsc::channel();
    slice.map_async(wgpu::MapMode::Write, move |res| {
        let _ = tx.send(res);
    });
    device
        .poll(wgpu::PollType::Wait {
            submission_index: None,
            timeout: None,
        })
        .map_err(|e| Error::Gpu(format!("GPU staging poll failed: {e}")))?;
    rx.recv()
        .map_err(|_| Error::Gpu("GPU staging map channel closed".to_owned()))?
        .map_err(|e| Error::Gpu(format!("GPU staging buffer map failed: {e}")))?;
    {
        let mut mapped = slice
            .get_mapped_range_mut()
            .map_err(|e| Error::Gpu(format!("GPU staging mapped range failed: {e}")))?;
        mapped.copy_from_slice(data);
    }
    staging.unmap();
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kernel {
    Portable,
    Streamed(u32), // First-pass workgroup width, one leaf per thread.
    Complemented(u32),
    MulAdd(u32),
    Paired(u32),
    Hybrid(u32),
    Indexed(u32),
}

#[derive(Clone)]
pub(crate) struct XmssPlan {
    kernel: Kernel,
    batch: u32,
    first: wgpu::ComputePipeline,
    fold: wgpu::ComputePipeline,
}

impl XmssPlan {
    fn new(
        device: &wgpu::Device,
        layout: &wgpu::PipelineLayout,
        fold_layout: &wgpu::PipelineLayout,
        kernel: Kernel,
        batch: u32,
    ) -> Self {
        let (source, width) = match kernel {
            Kernel::Portable => (XMSS_WGSL, None),
            Kernel::Streamed(width) => (XMSS_STREAMED_WGSL, Some(("LEAVES", f64::from(width)))),
            Kernel::Complemented(width) => (XMSS_COMPLEMENTED_WGSL, Some(("LEAVES", f64::from(width)))),
            Kernel::MulAdd(width) => (XMSS_MUL_ADD_WGSL, Some(("LEAVES", f64::from(width)))),
            Kernel::Paired(width) => (XMSS_PAIRED_WGSL, Some(("LEAVES", f64::from(width)))),
            Kernel::Hybrid(width) => (XMSS_HYBRID_WGSL, Some(("LEAVES", f64::from(width)))),
            Kernel::Indexed(width) => (XMSS_INDEXED_WGSL, Some(("LEAVES", f64::from(width)))),
        };
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("eth-xmss-keygen-shader"),
            source: wgpu::ShaderSource::Wgsl(source.into()),
        });
        let first = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("eth-xmss-keygen-pipeline"),
            layout: Some(layout),
            module: &module,
            entry_point: Some("main"),
            compilation_options: wgpu::PipelineCompilationOptions {
                constants: width.as_slice(),
                ..Default::default()
            },
            cache: None,
        });
        let (fold_module, entry) = match kernel {
            Kernel::Portable => {
                let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
                    label: Some("eth-xmss-fold-shader"),
                    source: wgpu::ShaderSource::Wgsl(XMSS_FOLD_WGSL.into()),
                });
                (shader, "fold_level8_to_13")
            }
            _ => (module, "fold"),
        };
        let fold = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("eth-xmss-fold-pipeline"),
            layout: Some(fold_layout),
            module: &fold_module,
            entry_point: Some(entry),
            compilation_options: wgpu::PipelineCompilationOptions::default(),
            cache: None,
        });
        Self {
            kernel,
            batch,
            first,
            fold,
        }
    }
}

/// Reusable `wgpu` compute context for leanXMSS and leanVRF key generation.
///
/// The first hardware-backed XMSS call compares shader and batch configurations on public
/// test data unless a cached selection exists. `ETH_XMSS_VRF_GPU_AUTOTUNE=0` retains the
/// portable defaults. `ETH_XMSS_VRF_GPU_CACHE_DIR` overrides the per-user cache directory
/// with an absolute path, or disables disk caching when empty.
pub struct GpuKeygen {
    info: wgpu::AdapterInfo,
    backend_name: String,
    device: wgpu::Device,
    queue: wgpu::Queue,
    bind_group_layout: wgpu::BindGroupLayout,
    xmss_fold_bgl: wgpu::BindGroupLayout,
    pipeline_layout: wgpu::PipelineLayout,
    xmss_fold_layout: wgpu::PipelineLayout,
    portable: XmssPlan,
    // Keep at most one plan, keyed by the CPU verification thread count.
    selected: Mutex<Option<(usize, XmssPlan)>>,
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
        pollster::block_on(Self::new_async(false))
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
        pollster::block_on(Self::new_async(true))
    }

    async fn new_async(allow_software: bool) -> Result<Self, Error> {
        let instance = wgpu::Instance::default();
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                ..Default::default()
            })
            .await
            .map_err(|e| Error::Gpu(format!("no suitable GPU adapter found: {e}")))?;

        let info = adapter.get_info();
        let software_adapter = info.device_type == wgpu::DeviceType::Cpu;
        let discrete_gpu = info.device_type == wgpu::DeviceType::DiscreteGpu;
        if software_adapter && !allow_software {
            return Err(Error::Gpu(format!(
                "only software GPU adapter '{}' ({:?}) found; use CPU keygen instead (or GpuKeygen::new_allow_software for testing)",
                info.name, info.backend
            )));
        }
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor {
                label: Some("eth-xmss-vrf-gpu"),
                required_limits: wgpu::Limits::downlevel_defaults()
                    .using_resolution(adapter.limits()),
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
                    lock_unpoisoned(&slot)
                        .get_or_insert_with(|| format!("device lost ({reason:?}): {msg}"));
                }
            });
        }

        let bind_group_layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("eth-xmss-vrf-keygen-bgl"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Uniform,
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 1,
                    visibility: wgpu::ShaderStages::COMPUTE,
                    ty: wgpu::BindingType::Buffer {
                        ty: wgpu::BufferBindingType::Storage { read_only: false },
                        has_dynamic_offset: false,
                        min_binding_size: None,
                    },
                    count: None,
                },
            ],
        });

        let xmss_fold_bgl = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("eth-xmss-fold-bgl"),
            entries: &[wgpu::BindGroupLayoutEntry {
                binding: 0,
                visibility: wgpu::ShaderStages::COMPUTE,
                ty: wgpu::BindingType::Buffer {
                    ty: wgpu::BufferBindingType::Storage { read_only: true },
                    has_dynamic_offset: false,
                    min_binding_size: None,
                },
                count: None,
            }],
        });

        let pipeline_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("eth-xmss-vrf-keygen-layout"),
            bind_group_layouts: &[Some(&bind_group_layout)],
            immediate_size: 0,
        });

        let xmss_fold_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("eth-xmss-fold-layout"),
            bind_group_layouts: &[Some(&bind_group_layout), Some(&xmss_fold_bgl)],
            immediate_size: 0,
        });

        let batch = if discrete_gpu {
            MAX_XMSS_BATCH_NODES_DISCRETE
        } else {
            MAX_XMSS_BATCH_NODES_CONSERVATIVE
        };
        let portable = XmssPlan::new(&device, &pipeline_layout, &xmss_fold_layout, Kernel::Portable, batch);

        let vrf_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("eth-vrf-keygen-shader"),
            source: wgpu::ShaderSource::Wgsl(VRF_WGSL.into()),
        });
        let vrf_pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("eth-vrf-keygen-pipeline"),
            layout: Some(&pipeline_layout),
            module: &vrf_shader,
            entry_point: Some("main"),
            compilation_options: wgpu::PipelineCompilationOptions::default(),
            cache: None,
        });

        let gpu = Self {
            backend_name: format!("{:?}", info.backend),
            info,
            device,
            queue,
            bind_group_layout,
            xmss_fold_bgl,
            pipeline_layout,
            xmss_fold_layout,
            portable,
            selected: Mutex::new(None),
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
        &self.info.name
    }

    /// Active `wgpu` backend name (e.g. `"Vulkan"`, `"Metal"`, `"Dx12"`).
    pub fn backend_name(&self) -> &str {
        &self.backend_name
    }

    /// Returns `true` if the active adapter is a CPU software emulator (e.g. `llvmpipe` or WARP).
    pub fn is_software_adapter(&self) -> bool {
        self.info.device_type == wgpu::DeviceType::Cpu
    }

    pub(crate) fn is_discrete_gpu(&self) -> bool {
        self.info.device_type == wgpu::DeviceType::DiscreteGpu
    }

    fn vrf_batch_cap(&self) -> u32 {
        if self.is_discrete_gpu() {
            MAX_VRF_BATCH_SUBTREES_DISCRETE
        } else {
            MAX_VRF_BATCH_SUBTREES_CONSERVATIVE
        }
    }

    /// Computes all `count = 2^(b - 13)` leanXMSS level-13 Merkle tree nodes for `b >= 13`,
    /// overlapping each previous batch's CPU cross-check with the next GPU dispatch.
    pub(crate) fn compute_xmss_cached_level<const N: usize, F>(
        &self,
        plan: &XmssPlan,
        pp: &[u8; N],
        seed: &Seed,
        count: usize,
        progress: &mut BatchProgress<'_>,
        checker: &mut BatchChecker<[u8; N], F>,
    ) -> Result<Vec<[u8; N]>, Error>
    where
        F: FnMut(usize) -> [u8; N],
    {
        self.dispatch_xmss(plan, pp, seed, 0, count, progress, Some(checker))
    }

    // Only public tuning probes check their output separately, outside the timed dispatch.
    #[allow(clippy::too_many_arguments)]
    fn dispatch_xmss<const N: usize, F>(
        &self,
        plan: &XmssPlan,
        pp: &[u8; N],
        seed: &Seed,
        first_node: u32,
        count: usize,
        progress: &mut BatchProgress<'_>,
        mut checker: Option<&mut BatchChecker<[u8; N], F>>,
    ) -> Result<Vec<[u8; N]>, Error>
    where
        F: FnMut(usize) -> [u8; N],
    {
        assert_eq!(N, 20);
        assert!((1..=self.portable.batch).contains(&plan.batch));
        let end_node = u64::from(first_node).checked_add(count as u64);
        assert!(
            end_node.is_some_and(|e| e <= (1u64 << 19)),
            "XMSS GPU node range overflows 2^19 level-13 nodes"
        );
        if count == 0 {
            return Ok(Vec::new());
        }
        progress.check_cancelled()?;
        self.check_device_error()?;
        let batch_cap = count.min(plan.batch as usize);
        let out_buf_bytes = (batch_cap * N) as u64;
        // The portable pass writes 32 level-8 roots per cached node, the streamed pass 2,048 level-2 roots.
        // Both cover 8,192 leaves and store six u32s per intermediate root.
        let (groups_per_node, roots_per_node, nodes_per_fold_group) = match plan.kernel {
            Kernel::Portable => (32, 32, 64),
            Kernel::Streamed(width)
            | Kernel::Complemented(width)
            | Kernel::MulAdd(width)
            | Kernel::Paired(width)
            | Kernel::Indexed(width)
            | Kernel::Hybrid(width) => (8_192 / width, 2_048, 1),
        };
        let intermediate_bytes = (batch_cap * roots_per_node * 24) as u64;

        let bufs = self.create_batch_buffers(XmssParams::BYTES, out_buf_bytes);
        let intermediate = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-intermediate"),
            size: intermediate_bytes,
            usage: wgpu::BufferUsages::STORAGE,
            mapped_at_creation: false,
        });
        let pass1_bg = self.create_params_storage_bg("eth-xmss-pass1-bg", &bufs.params_buf, &intermediate);
        let pass2_bg1 = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("eth-xmss-pass2-bg1"),
            layout: &self.xmss_fold_bgl,
            entries: &[wgpu::BindGroupEntry {
                binding: 0,
                resource: intermediate.as_entire_binding(),
            }],
        });

        let _wipe = GpuBufWipe {
            device: &self.device,
            queue: &self.queue,
            staging: &bufs.params_staging,
            params_buf: &bufs.params_buf,
            len: XmssParams::BYTES,
            device_lost: &self.device_lost,
        };

        let mut pp_bytes = [0u8; 20];
        pp_bytes.copy_from_slice(pp);
        let mut params = XmssParams {
            pp: pp_bytes,
            base_node: 0,
            node_count: 0,
            seed: Zeroizing::new(*seed),
        };

        let mut cached = Vec::with_capacity(count);
        let mut base = 0usize;

        while base < count {
            progress.check_cancelled()?;
            let batch = (count - base).min(batch_cap);
            let batch_u32 = batch as u32;
            params.base_node = first_node + base as u32;
            params.node_count = batch_u32;
            let params_bytes = params.to_le_bytes();

            write_staging_buffer(&self.device, &bufs.params_staging, &*params_bytes)?;

            let copy_bytes = (batch * N) as u64;
            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("eth-xmss-keygen-enc"),
                });
            encoder.copy_buffer_to_buffer(
                &bufs.params_staging,
                0,
                &bufs.params_buf,
                0,
                XmssParams::BYTES as u64,
            );
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("eth-xmss-first-pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&plan.first);
                pass.set_bind_group(0, &pass1_bg, &[]);
                pass.dispatch_workgroups(batch_u32 * groups_per_node, 1, 1);
            }
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("eth-xmss-fold-pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&plan.fold);
                pass.set_bind_group(0, &bufs.bind_group, &[]);
                pass.set_bind_group(1, &pass2_bg1, &[]);
                pass.dispatch_workgroups(batch_u32.div_ceil(nodes_per_fold_group), 1, 1);
            }
            encoder.copy_buffer_to_buffer(&bufs.storage_buf, 0, &bufs.readback_buf, 0, copy_bytes);
            let submission = self.queue.submit(Some(encoder.finish()));

            // Overlap the previous batch's CPU cross-check with this asynchronous GPU dispatch.
            if let Some(checker) = &mut checker {
                checker.verify_pending(progress)?;
            }

            self.readback_chunks(&bufs.readback_buf, copy_bytes, submission, &mut cached)?;

            if let Some(checker) = &mut checker {
                checker.stage_batch(base, &cached[base..base + batch]);
            }
            base += batch;
            progress.advance(base as u64)?;
        }
        if let Some(checker) = checker {
            checker.verify_pending(progress)?;
        }

        Ok(cached)
    }

    /// Computes `count` full leanVRF Merkle nodes at height `10 + fold_steps` (`fold_steps <= 6`),
    /// starting at node index `first_node`, overlapping each previous batch's CPU cross-check with
    /// the next GPU dispatch.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn compute_vrf_cached_level<F>(
        &self,
        seed: &Seed,
        first_node: u64,
        count: usize,
        fold_steps: usize,
        progress: &mut BatchProgress<'_>,
        progress_base: u64,
        checker: &mut BatchChecker<[u8; VRF_VALUE_LEN], F>,
    ) -> Result<Vec<[u8; VRF_VALUE_LEN]>, Error>
    where
        F: FnMut(usize) -> [u8; VRF_VALUE_LEN],
    {
        self.compute_vrf_cached_level_with_batch_cap(
            seed,
            first_node,
            count,
            fold_steps,
            self.vrf_batch_cap(),
            progress,
            progress_base,
            checker,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_vrf_cached_level_with_batch_cap<F>(
        &self,
        seed: &Seed,
        first_node: u64,
        count: usize,
        fold_steps: usize,
        max_batch_subtrees: u32,
        progress: &mut BatchProgress<'_>,
        progress_base: u64,
        checker: &mut BatchChecker<[u8; VRF_VALUE_LEN], F>,
    ) -> Result<Vec<[u8; VRF_VALUE_LEN]>, Error>
    where
        F: FnMut(usize) -> [u8; VRF_VALUE_LEN],
    {
        assert!(fold_steps <= 6, "VRF GPU fold_steps {fold_steps} exceeds max 6");
        let end_batch = first_node
            .checked_add(count as u64)
            .and_then(|n| n.checked_shl(fold_steps as u32));
        assert!(
            end_batch.is_some_and(|e| e <= (1u64 << 22)),
            "VRF GPU batch range overflows 2^22 secret batches"
        );
        if count == 0 {
            return Ok(Vec::new());
        }
        progress.check_cancelled()?;
        self.check_device_error()?;
        let max_nodes_per_batch = ((max_batch_subtrees as usize) >> fold_steps).max(1);
        let batch_cap = count.min(max_nodes_per_batch);
        let out_buf_bytes = (batch_cap * VRF_VALUE_LEN) as u64;
        let nodes_per_wg = VRF_SUBTREES_PER_WG >> fold_steps;

        let bufs = self.create_batch_buffers(VrfParams::BYTES, out_buf_bytes);
        let _wipe = GpuBufWipe {
            device: &self.device,
            queue: &self.queue,
            staging: &bufs.params_staging,
            params_buf: &bufs.params_buf,
            len: VrfParams::BYTES,
            device_lost: &self.device_lost,
        };
        let mut params = VrfParams {
            seed: Zeroizing::new(*seed),
            base_batch: 0,
            out_count: 0,
            fold_steps: fold_steps as u32,
        };

        let mut cached = Vec::with_capacity(count);
        let mut offset = 0usize;

        while offset < count {
            progress.check_cancelled()?;
            let batch_nodes = (count - offset).min(batch_cap);
            let base_batch = ((first_node + offset as u64) << fold_steps) as u32;
            let out_count = batch_nodes as u32;
            let workgroups = out_count.div_ceil(nodes_per_wg);

            params.base_batch = base_batch;
            params.out_count = out_count;
            let params_bytes = params.to_le_bytes();

            write_staging_buffer(&self.device, &bufs.params_staging, &*params_bytes)?;

            let copy_bytes = (batch_nodes * VRF_VALUE_LEN) as u64;
            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("eth-vrf-keygen-enc"),
                });
            encoder.copy_buffer_to_buffer(
                &bufs.params_staging,
                0,
                &bufs.params_buf,
                0,
                VrfParams::BYTES as u64,
            );
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("eth-vrf-keygen-pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.vrf_pipeline);
                pass.set_bind_group(0, &bufs.bind_group, &[]);
                pass.dispatch_workgroups(workgroups, 1, 1);
            }
            encoder.copy_buffer_to_buffer(&bufs.storage_buf, 0, &bufs.readback_buf, 0, copy_bytes);
            let submission = self.queue.submit(Some(encoder.finish()));

            // Overlap the previous batch's CPU cross-check with this asynchronous GPU dispatch.
            checker.verify_pending(progress)?;

            self.readback_chunks(&bufs.readback_buf, copy_bytes, submission, &mut cached)?;

            checker.stage_batch(offset, &cached[offset..offset + batch_nodes]);
            offset += batch_nodes;
            progress.advance(progress_base + offset as u64)?;
        }
        checker.verify_pending(progress)?;

        Ok(cached)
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

    fn create_batch_buffers(&self, params_bytes: usize, out_buf_bytes: u64) -> BatchBuffers {
        let params_staging = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-vrf-params-staging"),
            size: params_bytes as u64,
            usage: wgpu::BufferUsages::MAP_WRITE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let params_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-vrf-params"),
            size: params_bytes as u64,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let storage_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-vrf-output"),
            size: out_buf_bytes,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let readback_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-vrf-readback"),
            size: out_buf_bytes,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let bind_group =
            self.create_params_storage_bg("eth-xmss-vrf-keygen-bg", &params_buf, &storage_buf);
        BatchBuffers {
            params_staging,
            params_buf,
            storage_buf,
            readback_buf,
            bind_group,
        }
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
            for chunk in mapped.as_chunks::<N>().0 {
                out.push(*chunk);
            }
        }
        readback_buf.unmap();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{GpuKeygen, XmssPlan};
    use crate::keygen::{BatchChecker, BatchProgress};
    use crate::{CancelToken, Error, KeygenOptions, SEED_LEN, vrf, xmss};

    #[test]
    fn xmss_uniform_keeps_reserved_word_zero() {
        let params = super::XmssParams {
            pp: [0xa5; 20],
            base_node: (1 << 19) - 85,
            node_count: 85,
            seed: super::Zeroizing::new([0x5a; SEED_LEN]),
        };
        assert_eq!(&params.to_le_bytes()[28..32], &[0; 4]);
    }

    fn test_gpu() -> GpuKeygen {
        let gpu = GpuKeygen::new_allow_software().expect("GPU or software Vulkan adapter");
        // Exercise the reference implementation without publishing test timings to a user cache.
        let progress = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        let threads = progress.verify_threads(gpu.is_discrete_gpu());
        *gpu.selected.lock().unwrap() = Some((threads, gpu.portable.clone()));
        gpu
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
            .dispatch_xmss(
                &gpu.portable,
                &pp,
                &seed,
                high_first,
                2,
                &mut progress,
                Some(&mut BatchChecker::noop()),
            )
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
            vrf::SecretKey::from_seed_gpu(&gpu, &seed, core::ops::RangeInclusive::new(10, 5))
                .unwrap_err(),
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
            let gpu_sk = vrf::SecretKey::from_seed_gpu(&gpu, &seed, slots.clone()).unwrap();
            assert_eq!(
                gpu_sk.public_key(),
                cpu_sk.public_key(),
                "pk mismatch for {slots:?}"
            );
            assert_eq!(
                gpu_sk.cache_to_bytes(),
                cpu_sk.cache_to_bytes(),
                "cache mismatch for {slots:?}"
            );

            // Round-trip through from_cache_bytes and verify boundary + interior slots.
            let pk = gpu_sk.public_key();
            let reloaded =
                vrf::SecretKey::from_cache_bytes(&seed, &pk, &gpu_sk.cache_to_bytes()).unwrap();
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
            let nodes = gpu
                .compute_vrf_cached_level(
                    &seed,
                    0,
                    2,
                    fold_steps,
                    &mut progress,
                    0,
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
        let high_gpu = gpu
            .compute_vrf_cached_level(
                &seed,
                65_533,
                3,
                6,
                &mut high_progress,
                0,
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
        let gpu = test_gpu();
        let seed: [u8; SEED_LEN] = core::array::from_fn(|i| (i as u8).wrapping_mul(97).wrapping_add(23));
        let pp: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(29).wrapping_add(13));

        // XMSS: 5 level-13 nodes split across 3 batches (2 + 2 + 1).
        let mut p1 = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let xmss_single = gpu
            .compute_xmss_cached_level(&gpu.portable, &pp, &seed, 5, &mut p1, &mut BatchChecker::noop())
            .unwrap();
        let mut xmss_events = Vec::new();
        let mut p2 = BatchProgress::new(
            5,
            KeygenOptions::new().with_progress(|done, total| xmss_events.push((done, total))),
        )
        .unwrap();
        let plan = XmssPlan {
            batch: 2,
            ..gpu.portable.clone()
        };
        let xmss_multi = gpu
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p2, &mut BatchChecker::noop())
            .unwrap();
        p2.into_final().finish().unwrap();
        assert_eq!(xmss_multi, xmss_single);
        assert_eq!(xmss_events.last().copied(), Some((5, 5)));
        assert!(
            xmss_events.windows(2).all(|w| w[0].0 < w[1].0 && w[0].1 == 5 && w[1].1 == 5),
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
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p_cancel, &mut BatchChecker::noop())
            .unwrap_err();
        assert_eq!(err, Error::Cancelled);

        // VRF: 10 level-11 nodes (fold_steps=1, 20 secret batches) split across 4 batches of 6
        // secret batches (= 3 nodes/batch -> 3 + 3 + 3 + 1).
        let mut vp1 = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let vrf_single = gpu
            .compute_vrf_cached_level(&seed, 5, 10, 1, &mut vp1, 0, &mut BatchChecker::noop())
            .unwrap();
        let mut vrf_events = Vec::new();
        let mut vp2 = BatchProgress::new(
            10,
            KeygenOptions::new().with_progress(|done, total| vrf_events.push((done, total))),
        )
        .unwrap();
        let vrf_multi = gpu
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                5,
                10,
                1,
                6,
                &mut vp2,
                0,
                &mut BatchChecker::noop(),
            )
            .unwrap();
        vp2.into_final().finish().unwrap();
        assert_eq!(vrf_multi, vrf_single);
        assert_eq!(vrf_events.last().copied(), Some((10, 10)));
        assert!(
            vrf_events.windows(2).all(|w| w[0].0 < w[1].0 && w[0].1 == 10 && w[1].1 == 10),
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
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                5,
                10,
                1,
                6,
                &mut vp_cancel,
                0,
                &mut BatchChecker::noop(),
            )
            .unwrap_err();
        assert_eq!(verr, Error::Cancelled);

        // Context remains clean and produces identical output after cancellation.
        let mut vp_after = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let vrf_after = gpu
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                5,
                10,
                1,
                6,
                &mut vp_after,
                0,
                &mut BatchChecker::noop(),
            )
            .unwrap();
        assert_eq!(vrf_after, vrf_single);

        // Pre-cancelled token aborts high-level from_seed_gpu_with_options before any GPU work.
        let pre = CancelToken::new();
        pre.cancel();
        assert_eq!(
            xmss::SecretKey::from_seed_gpu_with_options(
                &gpu,
                &seed,
                13,
                KeygenOptions::new().with_cancel(pre.clone())
            )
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
        let gpu = test_gpu();
        let seed: [u8; SEED_LEN] =
            core::array::from_fn(|i| (i as u8).wrapping_mul(61).wrapping_add(17));
        let pp: [u8; 20] = core::array::from_fn(|i| (i as u8).wrapping_mul(31).wrapping_add(9));

        // 1. Real multi-batch XMSS (5 nodes across 3 batches of cap 2) with real BatchChecker.
        let plan = XmssPlan {
            batch: 2,
            ..gpu.portable.clone()
        };
        let mut p_ok = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let mut checked_xmss = Vec::new();
        let mut xmss_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            checked_xmss.push(idx);
            xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13)
        });
        let xmss_ok = gpu
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p_ok, &mut xmss_checker)
            .unwrap();
        assert_eq!(xmss_ok.len(), 5);
        assert!(checked_xmss.contains(&0) && checked_xmss.contains(&4));
        assert!(
            checked_xmss.iter().any(|&i| (2..4).contains(&i)),
            "middle batch must be checked: {checked_xmss:?}"
        );

        // 2. Forced mismatch in batch 0 fails inside `verify_pending` *while batch 1 is in-flight*
        // on the GPU, exercising `GpuBufWipe::drop` drain and leaving `gpu` clean for reuse.
        let mut p_bad = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let mut bad_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            let mut node = xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13);
            if idx == 0 {
                node[0] ^= 0xff;
            }
            node
        });
        let err = gpu
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p_bad, &mut bad_checker)
            .unwrap_err();
        assert!(
            matches!(err, Error::Gpu(ref msg) if msg.contains("node 0 of 5")),
            "expected fail-fast Error::Gpu at node 0, got {err:?}"
        );

        // Context remains clean after mid-flight Error::Gpu drain.
        let mut p_after_err = BatchProgress::new(5, KeygenOptions::new()).unwrap();
        let xmss_after_err = gpu
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p_after_err, &mut BatchChecker::noop())
            .unwrap();
        assert_eq!(xmss_after_err, xmss_ok);

        // 3. Cancellation inside `verify_pending` while batch 1 is in-flight drains cleanly and
        // leaves `gpu` reusable.
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut p_cancel =
            BatchProgress::new(5, KeygenOptions::new().with_cancel(token)).unwrap();
        let mut cancel_checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
            token_chk.cancel();
            xmss::keygen::cached_subtree_root(&pp, &seed, 16, (idx as u32) << 13)
        });
        let cerr = gpu
            .compute_xmss_cached_level(&plan, &pp, &seed, 5, &mut p_cancel, &mut cancel_checker)
            .unwrap_err();
        assert_eq!(cerr, Error::Cancelled);

        // 4. Real multi-batch VRF (10 nodes across 4 batches) with mid-flight mismatch + reuse.
        let cpu_vrf = vrf::SecretKey::from_seed(&seed, 0..=(1 << 20) - 1).unwrap();
        let cache = cpu_vrf.cache_to_bytes();
        let cpu_nodes: Vec<[u8; 40]> = cache[8..].as_chunks::<40>().0.to_vec();

        let mut vp_ok = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let mut checked_vrf = Vec::new();
        let mut vrf_checker = BatchChecker::new("leanVRF", 10, &seed, |idx| {
            checked_vrf.push(idx);
            cpu_nodes[idx]
        });
        let vrf_ok = gpu
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                0,
                10,
                0,
                3,
                &mut vp_ok,
                0,
                &mut vrf_checker,
            )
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
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                0,
                10,
                0,
                3,
                &mut vp_bad,
                0,
                &mut vrf_bad_checker,
            )
            .unwrap_err();
        assert!(
            matches!(verr, Error::Gpu(ref msg) if msg.contains("node 0 of 10")),
            "expected fail-fast VRF Error::Gpu at node 0, got {verr:?}"
        );

        let mut vp_reuse = BatchProgress::new(10, KeygenOptions::new()).unwrap();
        let vrf_reuse = gpu
            .compute_vrf_cached_level_with_batch_cap(
                &seed,
                0,
                10,
                0,
                3,
                &mut vp_reuse,
                0,
                &mut BatchChecker::noop(),
            )
            .unwrap();
        assert_eq!(vrf_reuse, cpu_nodes[..10]);
    }
}

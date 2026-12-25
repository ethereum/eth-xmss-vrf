//! Cross-platform GPU key generation via `wgpu` (Vulkan, Metal, DX12).
//!
//! Computes the cached level-10 Merkle tree nodes (`2^(b - 10)` digests) on the GPU in bounded
//! chunks, then hands them to [`super::keygen::Tree`] to build the upper levels on the CPU.

use std::sync::mpsc;

use super::Seed;
use super::hash::{Digest, N, PublicParam};
use crate::Error;
use crate::keccak_hash::wipe;

/// Maximum level-10 subtrees dispatched in one GPU submission (`16,384 * 1,024 = 2^24` leaves).
/// Kept well below the 65,535 workgroup limit and short enough to avoid GPU watchdog timeouts.
const MAX_BATCH_NODES: u32 = 16_384;

/// Size in bytes of the `Params` uniform buffer (16 x `u32`).
const PARAMS_BYTES: usize = 16 * 4;

/// Reusable `wgpu` compute context for leanXMSS key generation.
pub struct GpuKeygen {
    adapter_name: String,
    backend_name: String,
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipeline: wgpu::ComputePipeline,
    bind_group_layout: wgpu::BindGroupLayout,
}

impl GpuKeygen {
    /// Initializes a high-performance GPU adapter and compiles the leanXMSS keygen shader.
    ///
    /// # Errors
    ///
    /// Fails with [`Error::Gpu`] if no suitable GPU adapter or device can be initialized.
    pub fn new() -> Result<Self, Error> {
        pollster::block_on(Self::new_async())
    }

    async fn new_async() -> Result<Self, Error> {
        let instance = wgpu::Instance::default();
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                ..Default::default()
            })
            .await
            .map_err(|e| Error::Gpu(format!("no suitable GPU adapter found: {e}")))?;

        let info = adapter.get_info();
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor {
                label: Some("eth-xmss-gpu"),
                required_limits: wgpu::Limits::downlevel_defaults().using_resolution(adapter.limits()),
                memory_hints: wgpu::MemoryHints::Performance,
                ..Default::default()
            })
            .await
            .map_err(|e| Error::Gpu(format!("failed to create GPU device: {e}")))?;

        let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("eth-xmss-keygen-shader"),
            source: wgpu::ShaderSource::Wgsl(include_str!("gpu/keygen.wgsl").into()),
        });

        let bind_group_layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("eth-xmss-keygen-bgl"),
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

        let pipeline_layout = device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
            label: Some("eth-xmss-keygen-layout"),
            bind_group_layouts: &[Some(&bind_group_layout)],
            immediate_size: 0,
        });

        let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("eth-xmss-keygen-pipeline"),
            layout: Some(&pipeline_layout),
            module: &shader,
            entry_point: Some("main"),
            compilation_options: wgpu::PipelineCompilationOptions::default(),
            cache: None,
        });

        Ok(Self {
            adapter_name: info.name,
            backend_name: format!("{:?}", info.backend),
            device,
            queue,
            pipeline,
            bind_group_layout,
        })
    }

    /// Name of the active GPU device (e.g. `"NVIDIA GeForce RTX 5090"`).
    pub fn adapter_name(&self) -> &str {
        &self.adapter_name
    }

    /// Active `wgpu` backend name (e.g. `"Vulkan"`, `"Metal"`, `"Dx12"`).
    pub fn backend_name(&self) -> &str {
        &self.backend_name
    }

    /// Computes all `count = 2^(b - 10)` level-10 Merkle tree nodes for `b >= 10` on the GPU.
    pub(crate) fn compute_cached_level(
        &self,
        pp: &PublicParam,
        seed: &Seed,
        count: usize,
    ) -> Result<Vec<Digest>, Error> {
        let batch_cap = count.min(MAX_BATCH_NODES as usize);
        let out_buf_bytes = (batch_cap * N) as u64;

        let params_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-params"),
            size: PARAMS_BYTES as u64,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });

        let storage_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-level10"),
            size: out_buf_bytes,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let readback_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("eth-xmss-readback"),
            size: out_buf_bytes,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });

        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("eth-xmss-keygen-bg"),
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
        });

        let mut cached = Vec::with_capacity(count);
        let mut params_bytes = [0u8; PARAMS_BYTES];
        params_bytes[0..20].copy_from_slice(pp);
        params_bytes[32..64].copy_from_slice(seed);

        let mut base = 0usize;
        while base < count {
            let batch = (count - base).min(batch_cap);
            let batch_u32 = batch as u32;
            params_bytes[20..24].copy_from_slice(&(base as u32).to_le_bytes());
            params_bytes[24..28].copy_from_slice(&batch_u32.to_le_bytes());
            self.queue.write_buffer(&params_buf, 0, &params_bytes);

            let copy_bytes = (batch * N) as u64;
            let mut encoder = self
                .device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                    label: Some("eth-xmss-keygen-enc"),
                });
            {
                let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                    label: Some("eth-xmss-keygen-pass"),
                    timestamp_writes: None,
                });
                pass.set_pipeline(&self.pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups(batch_u32, 1, 1);
            }
            encoder.copy_buffer_to_buffer(&storage_buf, 0, &readback_buf, 0, copy_bytes);
            self.queue.submit(Some(encoder.finish()));

            let slice = readback_buf.slice(0..copy_bytes);
            let (tx, rx) = mpsc::channel();
            slice.map_async(wgpu::MapMode::Read, move |res| {
                let _ = tx.send(res);
            });
            self.device
                .poll(wgpu::PollType::wait_indefinitely())
                .map_err(|e| Error::Gpu(format!("GPU poll failed: {e}")))?;
            rx.recv()
                .map_err(|_| Error::Gpu("GPU readback channel closed".to_owned()))?
                .map_err(|e| Error::Gpu(format!("GPU buffer map failed: {e}")))?;

            {
                let mapped = slice
                    .get_mapped_range()
                    .map_err(|e| Error::Gpu(format!("GPU mapped range failed: {e}")))?;
                for chunk in mapped.as_chunks::<N>().0 {
                    cached.push(*chunk);
                }
            }
            readback_buf.unmap();
            base += batch;
        }

        // Best-effort wipe of seed bytes on both CPU stack and GPU uniform buffer.
        wipe(&mut params_bytes);
        self.queue.write_buffer(&params_buf, 0, &params_bytes);
        self.queue.submit(std::iter::empty());
        let _ = self.device.poll(wgpu::PollType::wait_indefinitely());

        Ok(cached)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{SEED_LEN, SecretKey};
    use super::GpuKeygen;

    #[test]
    fn gpu_keygen_matches_cpu_bit_for_bit() {
        let gpu = GpuKeygen::new().expect("GPU adapter");
        let seed = [0x3au8; SEED_LEN];
        let message = [0x42u8; 40];

        for b in [10u32, 11, 12, 14] {
            let cpu_sk = SecretKey::from_seed_pruned(seed, b).unwrap();
            let gpu_sk = SecretKey::from_seed_pruned_gpu(&gpu, seed, b).unwrap();
            assert_eq!(gpu_sk.public_key(), cpu_sk.public_key(), "pk mismatch at b={b}");
            assert_eq!(
                gpu_sk.cache_to_bytes(),
                cpu_sk.cache_to_bytes(),
                "cache mismatch at b={b}"
            );
            let sig = gpu_sk.sign(&message, (1u32 << b) - 1).unwrap();
            gpu_sk.public_key().verify(&message, &sig).unwrap();
        }
    }
}

//! First-use leanXMSS calibration. Only public, synthetic inputs reach the benchmark.

use std::path::Path;
use std::sync::TryLockError;
use std::time::{Duration, Instant};

use super::{GpuKeygen, Kernel, MAX_XMSS_BATCH_NODES_CONSERVATIVE, MAX_XMSS_BATCH_NODES_DISCRETE, XmssPlan};
use crate::keygen::{BatchChecker, BatchProgress};
use crate::{Error, KeygenOptions, Seed, xmss};

mod cache;

const PP: [u8; 20] = *b"XMSS tuning test pp!";
const SEED: Seed = *b"Public XMSS GPU calibration seed";
const END: u32 = 1 << 19; // Last probe leaf is u32::MAX.
const WARMUP: u32 = 4;
const MAX_TRIAL: Duration = Duration::from_millis(500);
// Break near-ties in order of increasing workgroups per node.
const KERNELS: [Kernel; 17] = [
    Kernel::Portable,
    Kernel::Streamed(256),
    Kernel::Complemented(256),
    Kernel::MulAdd(256),
    Kernel::Paired(256),
    Kernel::Hybrid(256),
    Kernel::Streamed(128),
    Kernel::Complemented(128),
    Kernel::MulAdd(128),
    Kernel::Paired(128),
    Kernel::Hybrid(128),
    Kernel::Streamed(64),
    Kernel::Complemented(64),
    Kernel::MulAdd(64),
    Kernel::Paired(64),
    Kernel::Hybrid(64),
    // On the M2, 128 threads tied 64 and 256 was slower. Time one extra pipeline.
    Kernel::Indexed(64),
];

// Only compile the additional schedules on backends where they have helped.
// Use the same filter when reading a cached plan.
fn kernels(backend: wgpu::Backend) -> impl Iterator<Item = Kernel> {
    KERNELS.into_iter().filter(move |kernel| match kernel {
        Kernel::Hybrid(_) | Kernel::Indexed(_) => backend == wgpu::Backend::Metal,
        Kernel::Paired(_) => backend == wgpu::Backend::Dx12,
        Kernel::MulAdd(_) => backend == wgpu::Backend::Vulkan,
        _ => true,
    })
}

// Non-power-of-two batches can fill the last wave more evenly. For example,
// 85 subtrees at 256 leaves per group distribute 2,720 groups over 170 SMs.
fn batches(limit: u32) -> impl DoubleEndedIterator<Item = u32> {
    [
        1,
        2,
        4,
        8,
        16,
        MAX_XMSS_BATCH_NODES_CONSERVATIVE,
        42,
        64,
        85,
        MAX_XMSS_BATCH_NODES_DISCRETE,
    ]
    .into_iter()
    .filter(move |&batch| batch <= limit)
}

fn trial_limit(limit: u32, elapsed: Duration, count: u32) -> u32 {
    // One cached subtree is the smallest dispatch. This is a timing estimate,
    // so the device's hard cap still applies even when the timer reads zero.
    batches(limit)
        .rfind(|&batch| elapsed * batch <= MAX_TRIAL * count)
        .unwrap_or(1)
}

// Keep the original sweep on fast GPUs. With a low measured limit, compare
// kernels at that size only to bound the number of long trials.
fn trial_batches(limit: u32, max: u32) -> impl DoubleEndedIterator<Item = u32> {
    batches(max)
        .filter(move |&batch| batch == limit || (limit >= MAX_XMSS_BATCH_NODES_CONSERVATIVE && batch * 4 >= limit))
}

struct Trial {
    plan: XmssPlan,
    ns_per_node: [u128; 3],
}

// Time the reference checks with the same worker pool as real key generation.
// The first and last nodes are checked only once per key, so measure each
// subtree separately to estimate the one varying check per steady-state batch.
fn check_reference(
    reference: &[[u8; 20]],
    threads: usize,
    progress: &mut BatchProgress<'_>,
) -> Result<Duration, Error> {
    let first = END - reference.len() as u32;
    xmss::keygen::with_xmss_verify_pool(&PP, &SEED, 32, threads, |compute| {
        let mut times = Vec::with_capacity(3);
        let mut checker = BatchChecker::new("leanXMSS calibration", reference.len(), &SEED, |idx| {
            let start = Instant::now();
            let node = compute((first + idx as u32) << 13);
            times.push(start.elapsed());
            node
        });
        checker.stage_batch(0, reference);
        checker.verify_pending(progress)?;
        times.sort_unstable();
        Ok(times[times.len() / 2])
    })
}

fn ns_per_node(batch: u32, gpu: Duration, check: Duration) -> u128 {
    // The CPU verifies the previous batch while the GPU runs the next one.
    // The slower stage limits throughput. A zero GPU timer is never a win.
    if gpu.is_zero() {
        return 0;
    }
    gpu.max(check).as_nanos() / u128::from(batch)
}

fn winner(scores: &[u128], baseline: u128) -> Option<usize> {
    // Trials are ordered by kernel preference, then by decreasing batch size.
    // Near ties favor fewer workgroups per node, then fewer CPU checks per key.
    let fastest = scores.iter().copied().filter(|&time| time > 0).min()?;
    scores
        .iter()
        .position(|&time| time > 0 && time * 100 <= baseline * 95 && time * 100 <= fastest * 102)
}

impl GpuKeygen {
    pub(crate) fn xmss_plan(&self, threads: usize, progress: &mut BatchProgress<'_>) -> Result<XmssPlan, Error> {
        // A cancellation callback can re-enter keygen. Never wait for calibration or
        // hold this lock while running a caller's real key generation.
        let mut selected = match self.selected.try_lock() {
            Ok(guard) => guard,
            Err(TryLockError::WouldBlock) => return Ok(self.portable.clone()),
            Err(TryLockError::Poisoned(err)) => err.into_inner(),
        };
        if let Some((cached_threads, plan)) = &*selected
            && *cached_threads == threads
        {
            return Ok(plan.clone());
        }
        let plan =
            if self.is_software_adapter() || std::env::var_os("ETH_XMSS_VRF_GPU_AUTOTUNE").is_some_and(|v| v == "0") {
                self.portable.clone()
            } else {
                self.select_plan(cache::path(&self.info, threads).as_deref(), threads, progress)?
            };
        *selected = Some((threads, plan.clone()));
        Ok(plan)
    }

    fn select_plan(
        &self,
        path: Option<&Path>,
        threads: usize,
        progress: &mut BatchProgress<'_>,
    ) -> Result<XmssPlan, Error> {
        progress.check_cancelled()?;
        if let Some((kernel, batch)) = path.and_then(|path| cache::load(path, self.portable.batch, self.info.backend)) {
            // The on-disk choice is only a hint. Recheck a full high-index subtree
            // against the CPU before the optional pipeline sees any key material.
            if let Some(plan) = self.compile_candidate(kernel, batch) {
                if kernel == Kernel::Portable {
                    return Ok(plan);
                }
                let (nodes, _) = self.probe(&plan, 1, progress)?;
                if nodes[0] == xmss::keygen::cached_subtree_root(&PP, &SEED, 32, (END - 1) << 13) {
                    return Ok(plan);
                }
            }
            self.check_device_error()?;
            return self.bounded_portable(progress);
        }

        let portable = self.bounded_portable(progress)?;
        let plan = self.calibrate(portable, threads, progress)?;
        progress.check_cancelled()?;
        if let Some(path) = path {
            let _ = cache::store(path, plan.kernel, plan.batch);
        }
        Ok(plan)
    }

    fn compile_candidate(&self, kernel: Kernel, batch: u32) -> Option<XmssPlan> {
        if kernel == Kernel::Portable {
            return Some(XmssPlan {
                batch,
                ..self.portable.clone()
            });
        }
        // Unsupported optional pipelines must not poison the portable or VRF pipeline.
        let oom = self.device.push_error_scope(wgpu::ErrorFilter::OutOfMemory);
        let internal = self.device.push_error_scope(wgpu::ErrorFilter::Internal);
        let validation = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let plan = XmssPlan::new(
            &self.device,
            &self.pipeline_layout,
            &self.xmss_fold_layout,
            kernel,
            batch,
        );
        let errors = [validation, internal, oom].map(|scope| pollster::block_on(scope.pop()));
        errors.iter().all(Option::is_none).then_some(plan)
    }

    fn probe(
        &self,
        plan: &XmssPlan,
        count: u32,
        progress: &mut BatchProgress<'_>,
    ) -> Result<(Vec<[u8; 20]>, Duration), Error> {
        progress.check_cancelled()?;
        // Never charge these nodes to the caller's progress or time their callbacks.
        let mut silent = BatchProgress::new(u64::from(count), KeygenOptions::new())?;
        let start = Instant::now();
        let nodes = self.dispatch_xmss(
            plan,
            &PP,
            &SEED,
            END - count,
            count as usize,
            &mut silent,
            None::<&mut BatchChecker<_, fn(usize) -> _>>,
        )?;
        Ok((nodes, start.elapsed()))
    }

    fn bounded_portable(&self, progress: &mut BatchProgress<'_>) -> Result<XmssPlan, Error> {
        // A full reference batch can itself exceed the watchdog on a slow GPU.
        // Warm up with one subtree before estimating the cost of larger batches.
        let (_, first) = self.probe(&self.portable, 1, progress)?;
        let sample = trial_limit(WARMUP, first, 1);
        let (_, elapsed) = self.probe(&self.portable, sample, progress)?;
        Ok(XmssPlan {
            batch: trial_limit(self.portable.batch, elapsed, sample),
            ..self.portable.clone()
        })
    }

    fn calibrate(
        &self,
        portable: XmssPlan,
        threads: usize,
        progress: &mut BatchProgress<'_>,
    ) -> Result<XmssPlan, Error> {
        let limit = portable.batch;
        let (reference, _) = self.probe(&portable, limit, progress)?;
        let check = check_reference(&reference, threads, progress)?;
        #[cfg(test)]
        eprintln!("CPU check with {threads} threads: {check:?}");

        let count = WARMUP.min(limit);
        let mut trials = Vec::new();
        for kernel in kernels(self.info.backend) {
            progress.check_cancelled()?;
            let Some(plan) = self.compile_candidate(kernel, limit) else {
                continue;
            };
            // Warm up each pipeline before timing. A bad optional kernel is discarded.
            let (warmup, elapsed) = self.probe(&plan, count, progress)?;
            if !reference.ends_with(&warmup) {
                continue;
            }
            let max = if kernel == Kernel::Portable {
                limit
            } else {
                trial_limit(limit, elapsed, count)
            };
            for batch in trial_batches(limit, max).rev() {
                trials.push(Trial {
                    plan: XmssPlan { batch, ..plan.clone() },
                    ns_per_node: [0; 3],
                });
            }
        }
        // Reverse the order between rounds to reduce sensitivity to boost clocks.
        let mut invalid = Vec::new();
        for round in 0..3 {
            if round > 0 {
                trials.reverse(); // The final round restores KERNELS order.
            }
            for trial in &mut trials {
                if invalid.contains(&trial.plan.kernel) {
                    continue;
                }
                let batch = trial.plan.batch;
                let (nodes, duration) = self.probe(&trial.plan, batch, progress)?;
                if nodes != reference[reference.len() - batch as usize..] {
                    invalid.push(trial.plan.kernel);
                } else {
                    trial.ns_per_node[round] = ns_per_node(batch, duration, check);
                }
            }
        }

        self.check_device_error()?;
        // A mismatch at any batch size disqualifies the entire kernel.
        trials.retain(|t| !invalid.contains(&t.plan.kernel));
        let mut scores = Vec::new();
        let mut baseline = None;
        for trial in &mut trials {
            trial.ns_per_node.sort_unstable();
            let time = trial.ns_per_node[1];
            scores.push(time);
            if trial.plan.kernel == Kernel::Portable && trial.plan.batch == limit {
                baseline = Some(time);
            }
            #[cfg(test)]
            eprintln!("{:?} x {}: {time} ns/node", trial.plan.kernel, trial.plan.batch);
        }
        let baseline = baseline.ok_or_else(|| Error::Gpu("leanXMSS portable calibration mismatch".into()))?;
        Ok(match winner(&scores, baseline) {
            Some(index) => trials.swap_remove(index).plan,
            None => portable,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trial_sizes_respect_the_warmup_and_device_limits() {
        let small = MAX_XMSS_BATCH_NODES_CONSERVATIVE;
        let large = MAX_XMSS_BATCH_NODES_DISCRETE;
        assert_eq!(trial_limit(large, Duration::ZERO, 4), large);
        assert_eq!(trial_limit(small, Duration::from_millis(1), 4), small);
        assert_eq!(trial_limit(large, Duration::from_millis(45), 4), 42);
        assert_eq!(trial_limit(small, Duration::from_millis(225), 4), 8);
        assert_eq!(trial_limit(WARMUP, Duration::from_millis(250), 1), 2);
        assert_eq!(trial_limit(WARMUP, Duration::from_millis(251), 1), 1);
        assert_eq!(trial_limit(small, MAX_TRIAL * 2, 1), 1);
        assert!(trial_batches(large, large).eq([32, 42, 64, 85, 128]));
        assert!(trial_batches(large, 85).eq([32, 42, 64, 85]));
        assert!(trial_batches(large, 42).eq([32, 42]));
        assert!(trial_batches(small, small).eq([8, 16, 32]));
        assert!(trial_batches(8, 8).eq([8]));
        assert!(trial_batches(8, 4).next().is_none());
        assert!(trial_batches(1, 1).eq([1]));
    }

    #[test]
    fn backend_specific_schedules_keep_all_common_choices() {
        let cross_vendor = [
            Kernel::Portable,
            Kernel::Streamed(256),
            Kernel::Complemented(256),
            Kernel::Streamed(128),
            Kernel::Complemented(128),
            Kernel::Streamed(64),
            Kernel::Complemented(64),
        ];
        for backend in [wgpu::Backend::Vulkan, wgpu::Backend::Dx12, wgpu::Backend::Metal] {
            let choices: Vec<_> = kernels(backend).collect();
            let metal = backend == wgpu::Backend::Metal;
            assert_eq!(choices.len(), cross_vendor.len() + 3 + usize::from(metal));
            assert!(cross_vendor.iter().all(|kernel| choices.contains(kernel)));
            for width in [64, 128, 256] {
                assert_eq!(
                    choices.contains(&Kernel::MulAdd(width)),
                    backend == wgpu::Backend::Vulkan
                );
                assert_eq!(choices.contains(&Kernel::Paired(width)), backend == wgpu::Backend::Dx12);
                assert_eq!(choices.contains(&Kernel::Hybrid(width)), metal);
                assert_eq!(choices.contains(&Kernel::Indexed(width)), metal && width == 64);
            }
        }
    }

    #[test]
    fn small_gains_keep_the_baseline_and_close_results_follow_trial_order() {
        assert_eq!(winner(&[], 100), None);
        assert_eq!(winner(&[0, 75], 100), Some(1));
        assert_eq!(winner(&[97, 100], 100), None);
        assert_eq!(winner(&[95, 100], 100), Some(0));
        assert_eq!(winner(&[96, 95], 100), Some(1));
        assert_eq!(winner(&[81, 80], 100), Some(0));
        assert_eq!(winner(&[82, 80], 100), Some(1));
    }

    #[test]
    fn verification_cost_can_change_the_best_batch_or_keep_the_portable_plan() {
        let pick = |ms| {
            let score = |batch, gpu| ns_per_node(batch, Duration::from_millis(gpu), Duration::from_millis(ms));
            winner(&[score(85, 26), score(42, 12)], score(128, 56))
        };
        assert_eq!(pick(8), Some(1));
        assert_eq!(pick(15), Some(0));
        assert_eq!(pick(60), None);
        assert_eq!(ns_per_node(85, Duration::ZERO, Duration::from_millis(12)), 0);
    }

    #[test]
    fn timed_reference_checks_reject_corruption_and_respect_cancellation() {
        let token = crate::CancelToken::new();
        let options = KeygenOptions::new()
            .with_cancel(token.clone())
            .with_progress(|_, _| panic!("calibration produced a progress event"));
        let mut progress = BatchProgress::new(1, options).unwrap();
        let mut node = xmss::keygen::cached_subtree_root(&PP, &SEED, 32, (END - 1) << 13);
        check_reference(&[node], 2, &mut progress).unwrap();
        node[0] ^= 1;
        assert!(matches!(check_reference(&[node], 2, &mut progress), Err(Error::Gpu(_))));
        token.cancel();
        assert_eq!(check_reference(&[node], 2, &mut progress), Err(Error::Cancelled));
    }

    #[test]
    fn cancelled_and_reentrant_calls_do_not_publish_a_selection() {
        let gpu = GpuKeygen::new_allow_software().unwrap();
        let token = crate::CancelToken::new();
        let options = KeygenOptions::new()
            .with_cancel(token.clone())
            .with_progress(|_, _| panic!("calibration produced a progress event"));
        let mut progress = BatchProgress::new(1, options).unwrap();
        token.cancel();
        assert!(matches!(gpu.select_plan(None, 1, &mut progress), Err(Error::Cancelled)));
        assert!(gpu.selected.lock().unwrap().is_none());

        // Reentrant calls during calibration must never block on their own lock.
        let busy = gpu.selected.lock().unwrap();
        let mut fresh = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        assert_eq!(gpu.xmss_plan(1, &mut fresh).unwrap().kernel, Kernel::Portable);
        assert!(busy.is_none());
    }

    #[test]
    fn indexed_permutation_only_changes_the_round_constant_load() {
        let complemented = include_str!("xmss_complemented.wgsl");
        let indexed = include_str!("xmss_indexed.wgsl");
        let load = "vec2<u32>(RC_EVEN[round], RC_ODD[round])";
        assert!(complemented.contains(load));
        assert!(indexed.ends_with(&complemented.replace(load, "round_constant(round)")));
    }

    #[test]
    fn cached_optional_kernels_match_cpu_keygen() {
        let gpu = GpuKeygen::new_allow_software().unwrap();
        if gpu.is_software_adapter() {
            return;
        }
        let path = std::env::temp_dir().join(format!("xmss-cache-{:016x}.txt", rand::random::<u64>()));
        let mut progress = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        let seed = [0x42; 32];
        let cpu = xmss::SecretKey::from_seed(&seed, 16).unwrap();
        let optional = [
            Kernel::Complemented(128),
            Kernel::MulAdd(128),
            Kernel::Paired(128),
            Kernel::Hybrid(128),
            Kernel::Indexed(64),
        ];
        for kernel in kernels(gpu.info.backend).filter(|k| optional.contains(k)) {
            cache::store(&path, kernel, 2).unwrap();
            let threads = progress.verify_threads(gpu.is_discrete_gpu());
            let plan = gpu.select_plan(Some(&path), threads, &mut progress).unwrap();
            std::fs::remove_file(&path).unwrap();
            assert_eq!((plan.kernel, plan.batch), (kernel, 2));
            *gpu.selected.lock().unwrap() = Some((threads, plan.clone()));

            // A cached shader must verify even the one-node tail of a 2 + 2 + 1 dispatch.
            let mut chunks = BatchProgress::new(5, KeygenOptions::new()).unwrap();
            let mut checker = BatchChecker::new("leanXMSS", 5, &seed, |idx| {
                let mut node = xmss::keygen::cached_subtree_root(&PP, &seed, 16, (idx as u32) << 13);
                if idx == 4 {
                    node[0] ^= 1;
                }
                node
            });
            let err = gpu
                .compute_xmss_cached_level(&plan, &PP, &seed, 5, &mut chunks, &mut checker)
                .unwrap_err();
            assert!(matches!(err, Error::Gpu(msg) if msg.contains("node 4 of 5")));

            // Reuse the same context after the mismatch and check all four batches.
            let key = xmss::SecretKey::from_seed_gpu(&gpu, &seed, 16).unwrap();
            assert_eq!(key.public_key(), cpu.public_key());
            assert_eq!(key.cache_to_bytes(), cpu.cache_to_bytes());
        }
    }

    #[test]
    fn all_kernel_widths_match_the_cpu_and_invalid_pipelines_are_isolated() {
        let gpu = GpuKeygen::new_allow_software().unwrap();
        let mut info = gpu.info.clone();
        let id = cache::fingerprint(&info, 8);
        assert_ne!(cache::fingerprint(&info, 1), id);
        info.driver_info.push_str("test");
        assert_ne!(cache::fingerprint(&info, 8), id);
        info = gpu.info.clone();
        info.device_pci_bus_id.push_str("other");
        assert_ne!(cache::fingerprint(&info, 8), id);

        let invalid = gpu.device.limits().max_compute_workgroup_size_x + 1;
        assert!(gpu.compile_candidate(Kernel::Streamed(invalid), 2).is_none());
        assert!(gpu.compile_candidate(Kernel::Complemented(invalid), 2).is_none());
        if gpu.info.backend == wgpu::Backend::Vulkan {
            assert!(gpu.compile_candidate(Kernel::MulAdd(invalid), 2).is_none());
        }
        if gpu.info.backend == wgpu::Backend::Metal {
            assert!(gpu.compile_candidate(Kernel::Indexed(invalid), 2).is_none());
        }
        assert!(gpu.compile_candidate(Kernel::Paired(invalid), 2).is_none());
        assert!(gpu.compile_candidate(Kernel::Hybrid(invalid), 2).is_none());
        let mut progress = BatchProgress::new(
            1,
            KeygenOptions::new().with_progress(|_, _| panic!("synthetic progress")),
        )
        .unwrap();
        let expected: Vec<_> = (END - 3..END)
            .map(|idx| xmss::keygen::cached_subtree_root(&PP, &SEED, 32, idx << 13))
            .collect();
        for kernel in KERNELS {
            if matches!(kernel, Kernel::MulAdd(_)) && gpu.info.backend != wgpu::Backend::Vulkan {
                continue;
            }
            if matches!(kernel, Kernel::Indexed(_)) && gpu.info.backend != wgpu::Backend::Metal {
                continue;
            }
            let plan = gpu.compile_candidate(kernel, 2).expect("XMSS shader");
            // Two batches, including a partial dispatch that reaches leaf u32::MAX.
            let (nodes, _) = gpu.probe(&plan, 3, &mut progress).unwrap();
            assert_eq!(nodes, expected, "{kernel:?}");
        }
    }

    #[test]
    #[ignore = "hardware GPU timing comparison"]
    fn bench_xmss_autotune() {
        let gpu = GpuKeygen::new().unwrap();
        let mut progress = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        let start = Instant::now();
        let portable = gpu.bounded_portable(&mut progress).unwrap();
        let threads = progress.verify_threads(gpu.is_discrete_gpu());
        let plan = gpu.calibrate(portable.clone(), threads, &mut progress).unwrap();
        println!(
            "{} ({}): {:?} x {}, calibration {:.3} s",
            gpu.adapter_name(),
            gpu.backend_name(),
            plan.kernel,
            plan.batch,
            start.elapsed().as_secs_f64()
        );
        const COUNT: u32 = 256;
        let (expected, _) = gpu.probe(&portable, COUNT, &mut progress).unwrap();
        for i in [0, plan.batch - 1, plan.batch, COUNT - 1] {
            let first = (END - COUNT + i) << 13;
            assert_eq!(
                expected[i as usize],
                xmss::keygen::cached_subtree_root(&PP, &SEED, 32, first)
            );
        }
        let mut times = [[Duration::ZERO; 7]; 2];
        for i in 0..7 {
            for path in [i % 2, 1 - (i % 2)] {
                let (nodes, elapsed) = gpu.probe([&portable, &plan][path], COUNT, &mut progress).unwrap();
                assert_eq!(nodes.len(), expected.len());
                for (idx, node) in nodes.iter().enumerate() {
                    assert_eq!(*node, expected[idx], "mismatch at node {}", END - COUNT + idx as u32);
                }
                times[path][i] = elapsed;
            }
        }
        let [base, chosen] = times.map(|mut samples| {
            samples.sort_unstable();
            samples[samples.len() / 2].as_secs_f64() * 1000.0
        });
        println!(
            "{COUNT} cached nodes, median of 7: portable {base:.2} ms, selected {chosen:.2} ms, {:.3}x",
            base / chosen
        );
    }

    #[test]
    #[ignore = "one eighth of a full key on a hardware GPU"]
    fn bench_xmss_sustained() {
        let gpu = GpuKeygen::new().unwrap();
        let mut progress = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        let threads = progress.verify_threads(gpu.is_discrete_gpu());
        let plan = gpu.xmss_plan(threads, &mut progress).unwrap();
        const B: u32 = 29;
        let start = Instant::now();
        let key = xmss::SecretKey::from_seed_gpu(&gpu, &SEED, B).unwrap();
        let seconds = start.elapsed().as_secs_f64();
        let message = [0x42; 40];
        let signature = key.sign(&message, (1 << B) - 1).unwrap();
        key.public_key().verify(&message, &signature).unwrap();
        println!(
            "leanXMSS b={B} on {} ({}) with {:?} x {} took {seconds:.3} s",
            gpu.adapter_name(),
            gpu.backend_name(),
            plan.kernel,
            plan.batch
        );
    }
}

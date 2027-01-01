//! Shared key generation options, cooperative cancellation, and dynamic CPU work-queue execution
//! (requires `std`).

use core::fmt;
use core::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc::{RecvTimeoutError, sync_channel};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

use crate::Error;

/// Default minimum interval between intermediate progress callbacks and cancel-check polls.
const DEFAULT_PROGRESS_INTERVAL: Duration = Duration::from_millis(50);

/// Calling-thread progress callback receiving cumulative `(done, total)` work units.
type ProgressCallback<'a> = Box<dyn FnMut(u64, u64) + 'a>;

/// Calling-thread cooperative cancellation predicate returning `true` to cancel key generation.
type CancelCheck<'a> = Box<dyn FnMut() -> bool + 'a>;

/// Cooperative cancellation handle shared across keygen execution (CPU worker threads and GPU
/// batch boundaries).
///
/// Cloning a `CancelToken` produces another handle to the same underlying flag. Calling
/// [`CancelToken::cancel`] signals any in-flight key generation using this token to stop at the
/// next work-unit or GPU-batch boundary and return [`Error::Cancelled`].
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    /// Creates a new, uncancelled token.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Signals cancellation to all holders of this token.
    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }

    /// Returns `true` if [`Self::cancel`] has been called on this token (or any clone of it).
    #[must_use]
    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

const _: () = {
    const fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<CancelToken>();
};

/// Configuration for key generation (thread count, cancellation, and progress reporting).
///
/// Start from [`KeygenOptions::new`] (or [`Default::default`]) and chain builder methods as needed.
///
/// This type is intentionally `!Send` because progress callbacks ([`Self::with_progress`]) and
/// cancellation polls ([`Self::with_cancel_check`]) execute exclusively on the calling thread,
/// allowing closures to borrow local non-`Send` state without synchronization. Construct it on the
/// thread that calls `from_seed_with_options` (for example, inside a GIL-free section in
/// FFI/Python bindings).
#[derive(Default)]
#[non_exhaustive]
pub struct KeygenOptions<'a> {
    #[cfg(feature = "gpu")]
    gpu: Option<&'a crate::GpuKeygen>,
    threads: Option<NonZeroUsize>,
    cancel: Option<CancelToken>,
    cancel_check: Option<CancelCheck<'a>>,
    on_progress: Option<ProgressCallback<'a>>,
}

impl<'a> KeygenOptions<'a> {
    /// Creates default options: use [`std::thread::available_parallelism`], no cancellation token,
    /// no cancellation poll callback, and no progress callback.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Sets the maximum number of CPU worker threads to use for key generation.
    ///
    /// When omitted, defaults to [`std::thread::available_parallelism`] (falling back to `1`).
    /// Effective concurrency is clamped to the number of work units and to what the OS allows.
    /// Each active worker holds per-thread working buffers (several MiB for XMSS), so avoid
    /// passing arbitrarily large values.
    #[must_use]
    pub fn with_threads(mut self, threads: NonZeroUsize) -> Self {
        self.threads = Some(threads);
        self
    }

    #[cfg(feature = "gpu")]
    pub(crate) fn with_gpu(mut self, gpu: &'a crate::GpuKeygen) -> Self {
        self.gpu = Some(gpu);
        self
    }

    /// Attaches a cooperative [`CancelToken`] checked between work units.
    #[must_use]
    pub fn with_cancel(mut self, cancel: CancelToken) -> Self {
        self.cancel = Some(cancel);
        self
    }

    /// Attaches a calling-thread cancellation predicate invoked before allocation, periodically
    /// (~every 50 ms) while workers run, around progress callbacks, and before/after finalization.
    ///
    /// Returning `true` aborts key generation cleanly with [`Error::Cancelled`]. This is intended
    /// for FFI bindings that must periodically poll host-language signals (such as Python `SIGINT`)
    /// or foreign cancellation handles (such as `threading.Event`) on the calling thread without
    /// installing a synthetic progress callback. Replaces any previously configured predicate.
    #[must_use]
    pub fn with_cancel_check<F>(mut self, check: F) -> Self
    where
        F: FnMut() -> bool + 'a,
    {
        self.cancel_check = Some(Box::new(check));
        self
    }

    /// Attaches a progress callback receiving cumulative `(done, total)` work units.
    ///
    /// The callback is serialized and invoked **only on the calling thread** (never concurrently
    /// from worker threads), throttled during execution, and always invoked with `done == total`
    /// once the key is ready upon successful completion. Replaces any previously configured
    /// progress callback.
    #[must_use]
    pub fn with_progress<F>(mut self, on_progress: F) -> Self
    where
        F: FnMut(u64, u64) + 'a,
    {
        self.on_progress = Some(Box::new(on_progress));
        self
    }
}

impl fmt::Debug for KeygenOptions<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeygenOptions")
            .field("threads", &self.threads)
            .field("cancel", &self.cancel)
            .field("cancel_check", &self.cancel_check.as_ref().map(|_| ".."))
            .field("on_progress", &self.on_progress.as_ref().map(|_| ".."))
            .finish()
    }
}

/// Resolves the effective worker thread count for `work_units` units of work (`1..=work_units`).
fn effective_threads(requested: Option<NonZeroUsize>, work_units: usize) -> usize {
    let requested = requested.map_or_else(
        || std::thread::available_parallelism().map_or(1, usize::from),
        usize::from,
    );
    requested.clamp(1, work_units.max(1))
}

/// The calling thread owns all callbacks, including the final tick after tree folding.
pub(crate) struct BatchProgress<'a> {
    options: KeygenOptions<'a>,
    total: u64,
    reported: u64,
    last_report: Option<Instant>,
    min_interval: Duration,
    poll_interval: Duration,
}

impl<'a> BatchProgress<'a> {
    /// Check cancellation before allocating the cached level or starting any workers.
    pub(crate) fn new(total: u64, options: KeygenOptions<'a>) -> Result<Self, Error> {
        let mut progress = Self {
            options,
            total,
            reported: 0,
            last_report: None,
            min_interval: DEFAULT_PROGRESS_INTERVAL,
            poll_interval: DEFAULT_PROGRESS_INTERVAL,
        };
        progress.check_cancelled()?;
        Ok(progress)
    }

    #[cfg(feature = "gpu")]
    pub(crate) fn gpu(&self) -> Option<&'a crate::GpuKeygen> {
        self.options.gpu
    }

    #[cfg(feature = "gpu")]
    pub(crate) fn verify_threads(&self, default_cap: usize) -> usize {
        self.options
            .threads
            .map_or_else(|| effective_threads(None, default_cap), usize::from)
    }

    fn check_token(&self) -> Result<(), Error> {
        if self.options.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
            return Err(Error::Cancelled);
        }
        Ok(())
    }

    pub(crate) fn check_cancelled(&mut self) -> Result<(), Error> {
        self.check_token()?;
        if let Some(check) = &mut self.options.cancel_check {
            if check() {
                return Err(Error::Cancelled);
            }
            // The predicate may signal the token while returning false.
            self.check_token()?;
        }
        Ok(())
    }

    fn report(&mut self, done: u64) -> Result<(), Error> {
        if let Some(callback) = &mut self.options.on_progress {
            callback(done, self.total);
            self.check_cancelled()?;
        }
        Ok(())
    }

    fn report_delay(&self, done: u64) -> Duration {
        if self.options.on_progress.is_none() || done <= self.reported || done >= self.total {
            return Duration::MAX;
        }
        self.last_report
            .map_or(Duration::ZERO, |last| self.min_interval.saturating_sub(last.elapsed()))
    }

    pub(crate) fn advance(&mut self, done: u64) -> Result<(), Error> {
        self.check_cancelled()?;
        if self.report_delay(done).is_zero() {
            self.reported = done;
            self.last_report = Some(Instant::now());
            self.report(done)?;
        }
        Ok(())
    }

    pub(crate) fn finish(mut self) -> Result<(), Error> {
        self.check_cancelled()?;
        if self.total > 0 {
            self.report(self.total)?;
        }
        Ok(())
    }

    /// CPU work uses deadlines rather than polling a foreign runtime after every chunk.
    fn observe(&mut self, done: u64, poll: &mut Option<Instant>) -> Result<Duration, Error> {
        self.check_token()?;
        let poll_delay = poll.map_or(Duration::MAX, |last| self.poll_interval.saturating_sub(last.elapsed()));
        let wait = self.report_delay(done).min(poll_delay);
        if !wait.is_zero() {
            return Ok(wait);
        }
        self.advance(done)?;
        if let Some(last) = poll {
            *last = Instant::now();
            return Ok(self.report_delay(done).min(self.poll_interval));
        }
        Ok(Duration::MAX)
    }

    pub(crate) fn fill<T: Send>(
        &mut self,
        items: &mut [T],
        chunk_size: usize,
        work: impl Fn(usize, &mut [T]) + Sync,
    ) -> Result<(), Error> {
        let threads = effective_threads(self.options.threads, items.len().div_ceil(chunk_size));
        if (threads > 1 || self.options.cancel_check.is_some())
            && self.run_workers(items, chunk_size, threads, &work)?
        {
            return Ok(());
        }

        // Single-threaded fast path, also used if the OS could not start a worker.
        let mut poll = self.options.cancel_check.as_ref().map(|_| Instant::now());
        let mut done = 0;
        for (index, chunk) in items.chunks_mut(chunk_size).enumerate() {
            self.check_token()?;
            work(index, chunk);
            done += chunk.len() as u64;
            self.observe(done, &mut poll)?;
        }
        Ok(())
    }

    fn run_workers<T: Send>(
        &mut self,
        items: &mut [T],
        chunk_size: usize,
        threads: usize,
        work: &(impl Fn(usize, &mut [T]) + Sync),
    ) -> Result<bool, Error> {
        let queue = Mutex::new(items.chunks_mut(chunk_size).enumerate());
        let done = AtomicUsize::new(0);
        let stop = AtomicBool::new(false);
        let token = self.options.cancel.clone();
        let stopped = || stop.load(Ordering::Acquire) || token.as_ref().is_some_and(CancelToken::is_cancelled);
        let reporting = self.options.on_progress.is_some();

        thread::scope(|scope| {
            // One outstanding wakeup suffices: the counter holds the latest snapshot. Dropping
            // the last sender wakes the caller even on panic, without a worker count or sentinel.
            let (wake, events) = sync_channel(1);
            let mut started = false;
            let _guard = AbortOnPanic(&stop);
            for _ in 0..threads {
                if stopped() {
                    break;
                }
                let wake = wake.clone();
                let (queue, done, stop, stopped) = (&queue, &done, &stop, &stopped);
                let worker = move || {
                    let _guard = AbortOnPanic(stop);
                    while !stopped() {
                        let Some((index, chunk)) = queue.lock().unwrap().next() else {
                            break;
                        };
                        work(index, chunk);
                        if reporting {
                            done.fetch_add(chunk.len(), Ordering::Release);
                            let _ = wake.try_send(());
                        }
                    }
                };
                if thread::Builder::new().spawn_scoped(scope, worker).is_err() {
                    break;
                }
                started = true;
            }
            drop(wake);

            let mut poll = self.options.cancel_check.as_ref().map(|_| Instant::now());
            loop {
                let count = done.load(Ordering::Acquire) as u64;
                if stopped() {
                    return Err(Error::Cancelled);
                }
                let wait = self
                    .observe(count, &mut poll)
                    .inspect_err(|_| stop.store(true, Ordering::Release))?;
                if let Err(RecvTimeoutError::Disconnected) = events.recv_timeout(wait) {
                    self.check_token()?;
                    return Ok(started);
                }
            }
        })
    }
}

/// Stop siblings before `thread::scope` joins them if a worker or a callback unwinds.
struct AbortOnPanic<'a>(&'a AtomicBool);

impl Drop for AbortOnPanic<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            self.0.store(true, Ordering::Release);
        }
    }
}

/// Derives a one-way 64-bit domain-separated PRF selector from `seed` via SHAKE256 so that
/// exposing a failed node index in [`Error::Gpu`] reveals zero information about `seed`.
#[cfg(feature = "gpu")]
fn seed_mix(seed: &[u8; 32]) -> u64 {
    let mut out = [0u8; 8];
    crate::keccak::shake256(&[b"eth-xmss-vrf-gpu-check", seed], &mut out);
    u64::from_le_bytes(out)
}

/// Deterministic, batch-varying offset in `0..batch_len` via SplitMix64 finalizer so fixed-offset
/// GPU shader or driver faults cannot evade cross-checking across batches.
#[cfg(feature = "gpu")]
fn batch_check_offset(mix: u64, batch_idx: u64, batch_len: usize) -> usize {
    let mut x = mix ^ batch_idx.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^= x >> 31;
    (x as usize) % batch_len
}

/// Deferred per-batch GPU/CPU cross-checker.
///
/// After each GPU batch readback, [`Self::stage_batch`] records one varying node from that batch
/// (plus node `0` on the first batch and `total_count - 1` on the last). Immediately after the
/// next GPU batch is submitted (`queue.submit`), [`Self::verify_pending`] recomputes the staged
/// node(s) on CPU while the GPU executes the new batch, then runs once more after the final batch.
#[cfg(feature = "gpu")]
pub(crate) struct BatchChecker<T, F> {
    scheme: &'static str,
    total_count: usize,
    seed_mix: u64,
    batch_idx: u64,
    pending: [Option<(usize, T)>; 3],
    compute_cpu: F,
}

#[cfg(feature = "gpu")]
impl<T: Copy + PartialEq, F: FnMut(usize) -> T> BatchChecker<T, F> {
    pub(crate) fn new(scheme: &'static str, total_count: usize, seed: &[u8; 32], compute_cpu: F) -> Self {
        Self {
            scheme,
            total_count,
            seed_mix: seed_mix(seed),
            batch_idx: 0,
            pending: [None, None, None],
            compute_cpu,
        }
    }

    /// Stages the checked node(s) from the completed batch `batch_start..batch_start + batch.len()`.
    pub(crate) fn stage_batch(&mut self, batch_start: usize, batch: &[T]) {
        if self.total_count == 0 || batch.is_empty() {
            return;
        }
        debug_assert!(
            self.pending.iter().all(Option::is_none),
            "previous batch was not verified"
        );
        assert!(batch_start + batch.len() <= self.total_count);
        let sample = batch_check_offset(self.seed_mix, self.batch_idx, batch.len());
        let last = batch.len() - 1;
        self.pending = [
            (batch_start == 0 && sample != 0).then_some(0),
            Some(sample),
            (batch_start + batch.len() == self.total_count && sample != last).then_some(last),
        ]
        .map(|offset| offset.map(|i| (batch_start + i, batch[i])));
        self.batch_idx += 1;
    }

    /// Verifies any staged node(s) from the previous batch against CPU recomputation.
    pub(crate) fn verify_pending(&mut self, progress: &mut BatchProgress<'_>) -> Result<(), Error> {
        for (idx, gpu_node) in core::mem::take(&mut self.pending).into_iter().flatten() {
            progress.check_cancelled()?;
            if gpu_node != (self.compute_cpu)(idx) {
                return Err(Error::Gpu(format!(
                    "{} GPU/CPU cross-check failed at cached node {idx} of {}: \
                     GPU output disagrees with CPU reference (possible GPU driver or hardware \
                     fault)",
                    self.scheme, self.total_count
                )));
            }
        }
        Ok(())
    }
}

#[cfg(all(test, feature = "gpu"))]
impl<T: Copy + PartialEq> BatchChecker<T, fn(usize) -> T> {
    pub(crate) fn noop() -> Self {
        Self {
            scheme: "",
            total_count: 0,
            seed_mix: 0,
            batch_idx: 0,
            pending: [None, None, None],
            compute_cpu: |_| unreachable!("noop batch checker must not invoke compute_cpu"),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::{Condvar, MutexGuard};

    use super::*;

    fn par_fill_chunks_with_intervals<'a, T: Send>(
        items: &mut [T],
        chunk_size: usize,
        options: KeygenOptions<'a>,
        min_interval: Duration,
        poll_interval: Duration,
        work: impl Fn(usize, &mut [T]) + Sync,
    ) -> Result<BatchProgress<'a>, Error> {
        let mut progress = BatchProgress::new(items.len() as u64, options)?;
        progress.min_interval = min_interval;
        progress.poll_interval = poll_interval;
        progress.fill(items, chunk_size, work)?;
        Ok(progress)
    }

    fn nz(n: usize) -> NonZeroUsize {
        NonZeroUsize::new(n).unwrap()
    }

    fn run_with_interval<F>(
        count: usize,
        chunk_size: usize,
        options: KeygenOptions<'_>,
        min_interval: Duration,
        work: F,
    ) -> Result<Vec<usize>, Error>
    where
        F: Fn(usize, &mut [usize]) + Sync,
    {
        let mut items = vec![0usize; count];
        let progress = par_fill_chunks_with_intervals(
            &mut items,
            chunk_size,
            options,
            min_interval,
            DEFAULT_PROGRESS_INTERVAL,
            work,
        )?;
        progress.finish()?;
        Ok(items)
    }

    fn wait_while<T>(sync: &(Mutex<T>, Condvar), mut cond: impl FnMut(&mut T) -> bool) -> MutexGuard<'_, T> {
        let guard = sync.0.lock().unwrap();
        let (guard, timeout) = sync
            .1
            .wait_timeout_while(guard, Duration::from_secs(5), &mut cond)
            .unwrap();
        assert!(!timeout.timed_out(), "timed out waiting on condition");
        guard
    }

    #[test]
    fn cancel_token_and_options_builders() {
        let token = CancelToken::new();
        let clone = token.clone();
        assert!(!token.is_cancelled() && !clone.is_cancelled());

        let defaults = KeygenOptions::new();
        assert_eq!(defaults.threads, None);
        assert!(defaults.cancel.is_none());

        let opts = KeygenOptions::new()
            .with_threads(nz(8))
            .with_cancel(token.clone())
            .with_progress(|_, _| {});
        assert_eq!(opts.threads, Some(nz(8)));
        assert!(opts.cancel.is_some());
        assert_eq!(effective_threads(opts.threads, 1), 1);
        assert_eq!(effective_threads(opts.threads, 3), 3);
        assert_eq!(effective_threads(opts.threads, 8), 8);
        assert_eq!(effective_threads(opts.threads, 16), 8);
        assert!(format!("{opts:?}").contains("KeygenOptions"));

        clone.cancel();
        assert!(token.is_cancelled() && clone.is_cancelled());
    }

    #[test]
    fn parallel_chunks_do_not_hold_queue_lock_during_work() {
        let sync = (Mutex::new(0usize), Condvar::new());
        let in_flight = AtomicUsize::new(0);
        let max_in_flight = AtomicUsize::new(0);

        let items = run_with_interval(
            6,
            1,
            KeygenOptions::new().with_threads(nz(2)),
            DEFAULT_PROGRESS_INTERVAL,
            |idx, dst| {
                let cur = in_flight.fetch_add(1, Ordering::AcqRel) + 1;
                max_in_flight.fetch_max(cur, Ordering::AcqRel);
                if idx < 2 {
                    *sync.0.lock().unwrap() += 1;
                    sync.1.notify_all();
                    let guard = wait_while(&sync, |n| *n < 2);
                    assert!(*guard >= 2);
                }
                dst[0] = idx + 1;
                in_flight.fetch_sub(1, Ordering::AcqRel);
            },
        )
        .unwrap();

        assert_eq!(items, vec![1, 2, 3, 4, 5, 6]);
        assert!(max_in_flight.load(Ordering::Acquire) >= 2);
    }

    #[test]
    fn parallel_chunks_dynamically_steals_around_slow_worker() {
        let sync = (Mutex::new(0usize), Condvar::new());

        let items = run_with_interval(
            12,
            1,
            KeygenOptions::new().with_threads(nz(2)),
            DEFAULT_PROGRESS_INTERVAL,
            |idx, dst| {
                if idx == 0 {
                    // Hold chunk 0 until the other worker steals >= 4 chunks from the front half
                    // (`idx < 6`), which would deadlock under static equal partitioning.
                    let guard = wait_while(&sync, |fast| *fast < 4);
                    assert!(*guard >= 4);
                } else if idx < 6 {
                    *sync.0.lock().unwrap() += 1;
                    sync.1.notify_all();
                }
                dst[0] = idx + 10;
            },
        )
        .unwrap();

        assert_eq!(items, (10..22).collect::<Vec<_>>());
    }

    #[test]
    fn progress_runs_on_calling_thread_monotonic_throttled_and_reaches_total() {
        let caller_tid = std::thread::current().id();
        for threads in [1, 4] {
            for min_interval in [Duration::ZERO, Duration::from_secs(60)] {
                let mut events = Vec::new();
                let opts = KeygenOptions::new()
                    .with_threads(nz(threads))
                    .with_progress(|done, total| {
                        assert_eq!(std::thread::current().id(), caller_tid);
                        events.push((done, total));
                    });
                let items = run_with_interval(17, 3, opts, min_interval, |idx, dst| {
                    for (off, slot) in dst.iter_mut().enumerate() {
                        *slot = idx * 3 + off;
                    }
                })
                .unwrap();

                assert!(!events.is_empty());
                let mut prev = 0u64;
                for &(done, total) in &events {
                    assert_eq!(total, 17);
                    assert!(done > prev && done <= total, "non-monotonic: {events:?}");
                    prev = done;
                }
                assert_eq!(events.last().copied(), Some((17, 17)));
                if min_interval == Duration::from_secs(60) {
                    assert!(events.len() <= 2, "expected throttling: {events:?}");
                }
                if threads == 1 {
                    if min_interval == Duration::ZERO {
                        assert_eq!(events.len(), 6, "expected one event per chunk: {events:?}");
                    } else {
                        assert_eq!(events, vec![(3, 17), (17, 17)]);
                    }
                }
                assert_eq!(items, (0..17).collect::<Vec<_>>());
            }
        }
    }

    #[test]
    fn external_cancel_stops_parallel_workers_early() {
        let num_threads = 3usize;
        let processed = AtomicUsize::new(0);
        let sync = Arc::new((Mutex::new((0usize, false)), Condvar::new()));
        let token = CancelToken::new();

        let sync_ext = Arc::clone(&sync);
        let token_ext = token.clone();
        let canceller = std::thread::spawn(move || {
            let mut guard = wait_while(&sync_ext, |state| state.0 < num_threads);
            // Cancel strictly before releasing in-flight workers so no further chunk is pulled.
            token_ext.cancel();
            guard.1 = true;
            sync_ext.1.notify_all();
        });

        let opts = KeygenOptions::new().with_threads(nz(num_threads)).with_cancel(token);
        let err = run_with_interval(32, 1, opts, DEFAULT_PROGRESS_INTERVAL, |idx, dst| {
            if idx < num_threads {
                sync.0.lock().unwrap().0 += 1;
                sync.1.notify_all();
                let guard = wait_while(&sync, |state| !state.1);
                assert!(guard.1);
            }
            dst[0] = 1;
            processed.fetch_add(1, Ordering::AcqRel);
        })
        .unwrap_err();

        canceller.join().unwrap();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(processed.load(Ordering::Acquire), num_threads);
    }

    #[test]
    fn cancel_during_work_skips_progress_callback() {
        for threads in [1usize, 2] {
            let token = CancelToken::new();
            let token_work = token.clone();
            let mut progress_calls = 0usize;
            let opts = KeygenOptions::new()
                .with_threads(nz(threads))
                .with_cancel(token)
                .with_progress(|_, _| progress_calls += 1);
            let err = run_with_interval(8, 1, opts, Duration::ZERO, |_, dst| {
                token_work.cancel();
                dst[0] = 1;
            })
            .unwrap_err();
            assert_eq!(err, Error::Cancelled);
            assert_eq!(progress_calls, 0);
        }
    }

    #[test]
    fn cancel_pre_mid_and_final_callback() {
        // Pre-cancelled: zero work runs, zero callbacks invoked.
        for threads in [1, 4] {
            let token = CancelToken::new();
            token.cancel();
            let work_ran = AtomicUsize::new(0);
            let mut progress_calls = 0usize;
            let opts = KeygenOptions::new()
                .with_threads(nz(threads))
                .with_cancel(token)
                .with_progress(|_, _| progress_calls += 1);
            let err = run_with_interval(8, 1, opts, DEFAULT_PROGRESS_INTERVAL, |_, _| {
                work_ran.fetch_add(1, Ordering::Relaxed);
            })
            .unwrap_err();
            assert_eq!(err, Error::Cancelled);
            assert_eq!(work_ran.load(Ordering::Relaxed), 0);
            assert_eq!(progress_calls, 0);
        }

        // Mid-flight cancel from progress callback on single thread stops after 1 chunk.
        let token = CancelToken::new();
        let token_cb = token.clone();
        let processed = AtomicUsize::new(0);
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel(token)
            .with_progress(|done, total| {
                events.push((done, total));
                token_cb.cancel();
            });
        let err = run_with_interval(32, 1, opts, DEFAULT_PROGRESS_INTERVAL, |_, dst| {
            dst[0] = 1;
            processed.fetch_add(1, Ordering::AcqRel);
        })
        .unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(processed.load(Ordering::Acquire), 1);
        assert_eq!(events, vec![(1, 32)]);

        // Cancel inside final `(total, total)` callback.
        for threads in [1, 2] {
            let token = CancelToken::new();
            let token_cb = token.clone();
            let opts = KeygenOptions::new()
                .with_threads(nz(threads))
                .with_cancel(token)
                .with_progress(|done, total| {
                    if done == total {
                        token_cb.cancel();
                    }
                });
            let err = run_with_interval(4, 1, opts, Duration::from_secs(60), |_, dst| {
                dst[0] = 1;
            })
            .unwrap_err();
            assert_eq!(err, Error::Cancelled);
        }
    }

    struct SignalOnDrop<'a>(&'a (Mutex<bool>, Condvar));

    impl Drop for SignalOnDrop<'_> {
        fn drop(&mut self) {
            *self.0.0.lock().unwrap() = true;
            self.0.1.notify_all();
        }
    }

    #[test]
    fn spawned_worker_panic_aborts_siblings() {
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);

        let res = catch_unwind(AssertUnwindSafe(|| {
            let opts = KeygenOptions::new().with_threads(nz(2));
            let _ = run_with_interval(64, 1, opts, Duration::ZERO, |idx, dst| {
                if idx == 0 {
                    let _signal = SignalOnDrop(&sync);
                    panic!("worker boom");
                }
                drop(wait_while(&sync, |done| !*done));
                std::thread::sleep(Duration::from_millis(5));
                dst[0] = 1;
                processed.fetch_add(1, Ordering::AcqRel);
            });
        }));
        assert!(res.is_err());
        assert!(processed.load(Ordering::Acquire) < 32);
    }

    #[test]
    fn progress_panic_aborts_background_workers() {
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);

        let res = catch_unwind(AssertUnwindSafe(|| {
            let opts = KeygenOptions::new().with_threads(nz(4)).with_progress(|_, _| {
                let _signal = SignalOnDrop(&sync);
                panic!("progress callback boom");
            });
            let _ = run_with_interval(100, 1, opts, Duration::ZERO, |idx, dst| {
                if idx > 0 {
                    drop(wait_while(&sync, |done| !*done));
                    std::thread::sleep(Duration::from_millis(5));
                }
                dst[0] = 1;
                processed.fetch_add(1, Ordering::AcqRel);
            });
        }));
        assert!(res.is_err());
        assert!(processed.load(Ordering::Acquire) < 50);
    }

    #[test]
    fn progress_does_not_stall_behind_slow_worker() {
        let caller = std::thread::current().id();
        let sync = (Mutex::new(false), Condvar::new());
        let mut events = Vec::new();

        let opts = KeygenOptions::new().with_threads(nz(2)).with_progress(|done, total| {
            assert_eq!(std::thread::current().id(), caller);
            events.push((done, total));
            if done >= 1 {
                *sync.0.lock().unwrap() = true;
                sync.1.notify_all();
            }
        });

        // Chunk 0 blocks until the calling thread receives a progress update from the sibling
        // worker completing chunk 1+; would deadlock if the calling thread ran worker 0.
        let items = run_with_interval(8, 1, opts, Duration::ZERO, |idx, dst| {
            if idx == 0 {
                let guard = wait_while(&sync, |notified| !*notified);
                assert!(*guard);
            }
            dst[0] = idx + 1;
        })
        .unwrap();

        assert_eq!(items, (1..=8).collect::<Vec<_>>());
        assert!(events.len() >= 2, "expected intermediate + final progress: {events:?}");
        assert_eq!(events.last().copied(), Some((8, 8)));
    }

    #[test]
    fn cancel_check_polls_during_slow_chunk() {
        let caller = std::thread::current().id();
        for threads in [1usize, 2] {
            let sync = (Mutex::new((0usize, false)), Condvar::new());
            let processed = AtomicUsize::new(0);
            let mut polls = 0usize;

            let opts = KeygenOptions::new().with_threads(nz(threads)).with_cancel_check(|| {
                assert_eq!(std::thread::current().id(), caller);
                polls += 1;
                let mut st = sync.0.lock().unwrap();
                if st.0 >= threads {
                    // Release the blocked chunks once a periodic poll fires while all workers
                    // are in flight.
                    st.1 = true;
                    sync.1.notify_all();
                    return true;
                }
                false
            });

            let mut items = vec![0usize; 64];
            let err = par_fill_chunks_with_intervals(
                &mut items,
                1,
                opts,
                DEFAULT_PROGRESS_INTERVAL,
                Duration::from_millis(5),
                |idx, dst| {
                    if idx < threads {
                        {
                            let mut st = sync.0.lock().unwrap();
                            st.0 += 1;
                            sync.1.notify_all();
                        }
                        let guard = wait_while(&sync, |st| !st.1);
                        assert!(guard.1);
                    }
                    // Give the coordinator time to store `abort = true` after `cancel_check`
                    // returns before workers can pull additional chunks.
                    std::thread::sleep(Duration::from_millis(10));
                    dst[0] = 1;
                    processed.fetch_add(1, Ordering::AcqRel);
                },
            )
            .err()
            .expect("expected cancellation");

            assert_eq!(err, Error::Cancelled);
            assert!(polls >= 2, "expected preflight + periodic poll while chunk blocked");
            assert!(processed.load(Ordering::Acquire) < 16);
        }
    }

    #[test]
    fn cancel_check_is_throttled_not_called_per_chunk() {
        let mut polls = 0usize;
        let opts = KeygenOptions::new().with_threads(nz(4)).with_cancel_check(|| {
            polls += 1;
            false
        });
        let mut items = vec![0usize; 200];
        let progress = par_fill_chunks_with_intervals(
            &mut items,
            1,
            opts,
            Duration::from_secs(60),
            Duration::from_secs(60),
            |idx, dst| dst[0] = idx + 1,
        )
        .unwrap();
        progress.finish().unwrap();
        // Exactly 1 preflight poll + 1 finish poll (never per-chunk).
        assert_eq!(polls, 2, "expected throttled cancel_check, got {polls} polls");
        assert_eq!(items, (1..=200).collect::<Vec<_>>());
    }

    #[test]
    fn coordinator_respects_single_thread() {
        let in_flight = AtomicUsize::new(0);
        let max_in_flight = AtomicUsize::new(0);
        let opts = KeygenOptions::new().with_threads(nz(1)).with_cancel_check(|| false);
        let items = run_with_interval(16, 1, opts, DEFAULT_PROGRESS_INTERVAL, |idx, dst| {
            let cur = in_flight.fetch_add(1, Ordering::AcqRel) + 1;
            max_in_flight.fetch_max(cur, Ordering::AcqRel);
            std::thread::sleep(Duration::from_millis(1));
            dst[0] = idx + 1;
            in_flight.fetch_sub(1, Ordering::AcqRel);
        })
        .unwrap();
        assert_eq!(items, (1..=16).collect::<Vec<_>>());
        assert_eq!(max_in_flight.load(Ordering::Acquire), 1);
    }

    #[test]
    fn coordinator_worker_panic_wakes_and_propagates() {
        let res = catch_unwind(AssertUnwindSafe(|| {
            let opts = KeygenOptions::new()
                .with_threads(nz(2))
                .with_cancel_check(|| false)
                .with_progress(|_, _| {});
            let mut items = vec![0usize; 32];
            // Worker exit must wake the coordinator without waiting on a timeout.
            let _ = par_fill_chunks_with_intervals(
                &mut items,
                1,
                opts,
                Duration::from_secs(60),
                Duration::from_secs(60),
                |idx, dst| {
                    if idx == 0 {
                        panic!("coordinator worker boom");
                    }
                    std::thread::sleep(Duration::from_millis(2));
                    dst[0] = 1;
                },
            );
        }));
        assert!(res.is_err());
    }

    #[test]
    fn cancel_check_panic_aborts_background_workers() {
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);
        let mut calls = 0usize;

        let res = catch_unwind(AssertUnwindSafe(|| {
            let opts = KeygenOptions::new().with_threads(nz(4)).with_cancel_check(|| {
                calls += 1;
                if calls >= 2 {
                    let _signal = SignalOnDrop(&sync);
                    panic!("cancel_check boom");
                }
                false
            });
            let mut items = vec![0usize; 100];
            let _ = par_fill_chunks_with_intervals(
                &mut items,
                1,
                opts,
                DEFAULT_PROGRESS_INTERVAL,
                Duration::from_millis(5),
                |_, dst| {
                    drop(wait_while(&sync, |done| !*done));
                    std::thread::sleep(Duration::from_millis(5));
                    dst[0] = 1;
                    processed.fetch_add(1, Ordering::AcqRel);
                },
            );
        }));
        assert!(res.is_err());
        assert!(processed.load(Ordering::Acquire) < 50);
    }

    #[test]
    fn cancel_check_and_progress_combined() {
        let caller = std::thread::current().id();
        let mut polls = 0usize;
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(nz(4))
            .with_cancel_check(|| {
                assert_eq!(std::thread::current().id(), caller);
                polls += 1;
                false
            })
            .with_progress(|done, total| {
                assert_eq!(std::thread::current().id(), caller);
                events.push((done, total));
            });
        let items = run_with_interval(16, 1, opts, Duration::ZERO, |idx, dst| {
            dst[0] = idx * 2;
        })
        .unwrap();
        assert_eq!(items, (0..16).map(|i| i * 2).collect::<Vec<_>>());
        assert!(polls >= 2);
        assert_eq!(events.last().copied(), Some((16, 16)));
    }

    #[test]
    fn finish_rechecks_cancel_token_when_cancel_check_flips_it_and_returns_false() {
        // Case 1: cancel_check flips CancelToken before final callback (no on_progress).
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut calls = 0usize;
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel(token)
            .with_cancel_check(move || {
                calls += 1;
                if calls >= 2 {
                    token_chk.cancel();
                }
                false
            });
        let mut items = vec![0usize; 4];
        let progress = par_fill_chunks_with_intervals(
            &mut items,
            1,
            opts,
            Duration::from_secs(60),
            Duration::from_secs(60),
            |idx, dst| dst[0] = idx + 1,
        )
        .unwrap();
        assert_eq!(progress.finish(), Err(Error::Cancelled));

        // Case 2: cancel_check flips CancelToken while returning false during post-callback check
        // in finish().
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut calls = 0usize;
        let mut saw_final = false;
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel(token)
            .with_cancel_check(move || {
                calls += 1;
                // Call 1: preflight; Call 2: finish pre-callback; Call 3: finish post-callback.
                if calls >= 3 {
                    token_chk.cancel();
                }
                false
            })
            .with_progress(|done, total| {
                if done == total {
                    saw_final = true;
                }
            });
        let mut items = vec![0usize; 4];
        let progress = par_fill_chunks_with_intervals(
            &mut items,
            4,
            opts,
            Duration::from_secs(60),
            Duration::from_secs(60),
            |idx, dst| dst.fill(idx + 1),
        )
        .unwrap();
        assert_eq!(progress.finish(), Err(Error::Cancelled));
        assert!(saw_final, "expected final callback to run before post-callback cancel");
    }

    #[test]
    fn final_progress_check_cancelled_before_folding() {
        // External CancelToken cancelled right after chunks finish is caught before folding.
        let token = CancelToken::new();
        let mut progress_called = false;
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel(token.clone())
            .with_progress(|_, _| progress_called = true);
        let mut items = vec![0usize; 4];
        let mut progress = par_fill_chunks_with_intervals(
            &mut items,
            4,
            opts,
            Duration::from_secs(60),
            Duration::from_secs(60),
            |_, dst| dst.fill(1),
        )
        .unwrap();
        token.cancel();
        assert_eq!(progress.check_cancelled(), Err(Error::Cancelled));
        drop(progress);
        assert!(!progress_called);

        // cancel_check flipping token (while returning false) is also caught before folding.
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut calls = 0usize;
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel(token)
            .with_cancel_check(move || {
                calls += 1;
                if calls >= 2 {
                    token_chk.cancel();
                }
                false
            });
        let mut items = vec![0usize; 4];
        let mut progress = par_fill_chunks_with_intervals(
            &mut items,
            4,
            opts,
            Duration::from_secs(60),
            Duration::from_secs(60),
            |_, dst| dst.fill(1),
        )
        .unwrap();
        assert_eq!(progress.check_cancelled(), Err(Error::Cancelled));
    }

    #[cfg(feature = "gpu")]
    #[test]
    fn batch_checker_checks_every_batch_with_varying_offsets_fails_fast_and_respects_cancel() {
        use std::collections::BTreeSet;

        let seed = [0x42u8; 32];

        // 1. 16 batches of 32 nodes (512 total): every single batch gets a checked node,
        // edge nodes 0 and 511 are checked, and offsets within batches vary (not stuck on edges).
        let total = 512usize;
        let batch_len = 32usize;
        let mut visited = BTreeSet::new();
        let mut progress = BatchProgress::new(total as u64, KeygenOptions::new()).unwrap();
        let mut checker = BatchChecker::new("leanXMSS", total, &seed, |idx| {
            visited.insert(idx);
            idx * 10 + 1
        });
        for b in 0..(total / batch_len) {
            checker.verify_pending(&mut progress).unwrap();
            let start = b * batch_len;
            let batch: Vec<usize> = (start..start + batch_len).map(|i| i * 10 + 1).collect();
            checker.stage_batch(start, &batch);
        }
        checker.verify_pending(&mut progress).unwrap();

        assert!(visited.contains(&0), "first node must be checked");
        assert!(visited.contains(&(total - 1)), "last node must be checked");
        let mut offsets = BTreeSet::new();
        for b in 0..(total / batch_len) {
            let start = b * batch_len;
            let in_batch: Vec<usize> = visited.range(start..start + batch_len).copied().collect();
            assert!(!in_batch.is_empty(), "batch {b} had no checked node");
            for idx in in_batch {
                offsets.insert(idx - start);
            }
        }
        assert!(
            offsets.len() > 4,
            "checked batch offsets should vary across batches, got {offsets:?}"
        );

        // 2. Single-node and zero-node edge cases.
        let mut p0 = BatchProgress::new(0, KeygenOptions::new()).unwrap();
        let mut c0: BatchChecker<usize, _> = BatchChecker::new("test", 0, &seed, |_| unreachable!());
        c0.stage_batch(0, &[]);
        c0.verify_pending(&mut p0).unwrap();

        let mut p1 = BatchProgress::new(1, KeygenOptions::new()).unwrap();
        let mut checked_one = 0usize;
        let mut c1 = BatchChecker::new("test", 1, &seed, |idx| {
            assert_eq!(idx, 0);
            checked_one += 1;
            77
        });
        c1.stage_batch(0, &[77]);
        c1.verify_pending(&mut p1).unwrap();
        assert_eq!(checked_one, 1);

        // 3. Corruption of an entire inner batch (batch 3 of 16) fails immediately on batch 4
        // (fail-fast) with Error::Gpu naming the scheme and node index.
        let mut p_bad = BatchProgress::new(total as u64, KeygenOptions::new()).unwrap();
        let mut c_bad = BatchChecker::new("leanXMSS", total, &seed, |idx| idx);
        let mut batches_run = 0usize;
        let mut err = None;
        for b in 0..(total / batch_len) {
            if let Err(e) = c_bad.verify_pending(&mut p_bad) {
                err = Some(e);
                break;
            }
            batches_run += 1;
            let start = b * batch_len;
            let batch: Vec<usize> = (start..start + batch_len)
                .map(|i| if b == 3 { i ^ 0xff } else { i })
                .collect();
            c_bad.stage_batch(start, &batch);
        }
        match err.expect("corrupted batch 3 must fail") {
            Error::Gpu(msg) => {
                assert!(msg.contains("leanXMSS"), "missing scheme: {msg}");
                assert!(msg.contains("of 512"), "missing total count: {msg}");
            }
            other => panic!("expected Error::Gpu, got {other:?}"),
        }
        assert_eq!(batches_run, 4, "must fail right after batch 3 is staged");

        // 4. Cancellation between checked nodes aborts with Error::Cancelled.
        let token = CancelToken::new();
        let token_chk = token.clone();
        let mut p_cancel = BatchProgress::new(16, KeygenOptions::new().with_cancel(token)).unwrap();
        let mut checks = 0usize;
        let mut c_cancel = BatchChecker::new("leanVRF", 16, &seed, |idx| {
            checks += 1;
            token_chk.cancel();
            idx
        });
        let batch: Vec<usize> = (0..16).collect();
        c_cancel.stage_batch(0, &batch);
        assert_eq!(c_cancel.verify_pending(&mut p_cancel), Err(Error::Cancelled));
        assert_eq!(checks, 1);
    }
}

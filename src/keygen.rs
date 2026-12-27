//! Shared key generation options, cooperative cancellation, and dynamic CPU work-queue execution
//! (requires `std`).

use core::fmt;
use core::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use crate::Error;

/// Default minimum interval between intermediate progress callbacks.
const DEFAULT_PROGRESS_INTERVAL: Duration = Duration::from_millis(50);

/// Calling-thread progress callback receiving cumulative `(done, total)` work units.
type ProgressCallback<'a> = Box<dyn FnMut(u64, u64) + 'a>;

/// Cooperative cancellation handle shared across CPU worker threads and GPU batches.
///
/// Cloning a `CancelToken` produces another handle to the same underlying flag. Calling
/// [`CancelToken::cancel`] signals any in-flight key generation using this token to stop at the
/// next work-unit boundary and return [`Error::Cancelled`].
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
/// This type is intentionally `!Send` because progress callbacks execute exclusively on the
/// calling thread, allowing callbacks to borrow local non-`Send` state without synchronization.
/// Construct it on the thread that calls `from_seed_with_options` (for example, inside a GIL-free
/// section in FFI/Python bindings).
#[derive(Default)]
#[non_exhaustive]
pub struct KeygenOptions<'a> {
    threads: Option<NonZeroUsize>,
    cancel: Option<CancelToken>,
    on_progress: Option<ProgressCallback<'a>>,
}

impl<'a> KeygenOptions<'a> {
    /// Creates default options: use [`std::thread::available_parallelism`], no cancellation token,
    /// and no progress callback.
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

    /// Attaches a cooperative [`CancelToken`] checked between work units.
    #[must_use]
    pub fn with_cancel(mut self, cancel: CancelToken) -> Self {
        self.cancel = Some(cancel);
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

    /// Returns `true` if cancellation has been requested via the attached [`CancelToken`].
    pub(crate) fn is_cancelled(&self) -> bool {
        self.cancel.as_ref().is_some_and(CancelToken::is_cancelled)
    }

    /// Consumes options into the thread limit, cancellation token, and calling-thread
    /// [`ProgressReporter`] for `total` work units (reusable by CPU and GPU backends).
    pub(crate) fn into_parts(self, total: u64) -> (Option<NonZeroUsize>, Option<CancelToken>, ProgressReporter<'a>) {
        (
            self.threads,
            self.cancel,
            ProgressReporter::new(self.on_progress, total),
        )
    }
}

impl fmt::Debug for KeygenOptions<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeygenOptions")
            .field("threads", &self.threads)
            .field("cancel", &self.cancel)
            .field("on_progress", &self.on_progress.as_ref().map(|_| ".."))
            .finish()
    }
}

/// Resolves the effective worker thread count for `work_units` units of work (`1..=work_units`).
pub(crate) fn effective_threads(requested: Option<NonZeroUsize>, work_units: usize) -> usize {
    let requested = requested.map_or_else(
        || std::thread::available_parallelism().map_or(1, usize::from),
        usize::from,
    );
    requested.clamp(1, work_units.max(1))
}

/// Throttled calling-thread progress reporter guaranteeing strictly monotonic `(done, total)`
/// updates ending at `(total, total)` via [`Self::finish_and_check`] once the key is ready.
pub(crate) struct ProgressReporter<'a> {
    callback: Option<ProgressCallback<'a>>,
    min_interval: Duration,
    last_reported: Option<Instant>,
    last_done: u64,
    total: u64,
}

impl<'a> ProgressReporter<'a> {
    pub(crate) fn new(callback: Option<ProgressCallback<'a>>, total: u64) -> Self {
        Self::with_interval(callback, total, DEFAULT_PROGRESS_INTERVAL)
    }

    fn with_interval(callback: Option<ProgressCallback<'a>>, total: u64, min_interval: Duration) -> Self {
        Self {
            callback,
            min_interval,
            last_reported: None,
            last_done: 0,
            total,
        }
    }

    /// Reports cumulative intermediate `done` progress (`done < total`) if it advanced and the
    /// throttle window has elapsed (the first non-zero intermediate report is emitted immediately).
    ///
    /// The terminal `(total, total)` event is deferred to [`Self::finish_and_check`] so callers
    /// never observe 100% completion before final upper-tree folding finishes.
    pub(crate) fn report(&mut self, done: u64) {
        let Some(cb) = self.callback.as_mut() else {
            return;
        };
        if done >= self.total || done <= self.last_done {
            return;
        }
        let now = Instant::now();
        let should_emit = self
            .last_reported
            .is_none_or(|prev| now.duration_since(prev) >= self.min_interval);
        if should_emit {
            self.last_done = done;
            self.last_reported = Some(now);
            cb(done, self.total);
        }
    }

    /// Checks cancellation, emits the final `(total, total)` progress event once, and re-checks
    /// `cancel` before returning `Ok(())`.
    pub(crate) fn finish_and_check(&mut self, cancel: Option<&CancelToken>) -> Result<(), Error> {
        if cancel.is_some_and(CancelToken::is_cancelled) {
            return Err(Error::Cancelled);
        }
        if let Some(cb) = self.callback.as_mut()
            && self.last_done < self.total
        {
            self.last_done = self.total;
            self.last_reported = Some(Instant::now());
            cb(self.total, self.total);
        }
        if cancel.is_some_and(CancelToken::is_cancelled) {
            return Err(Error::Cancelled);
        }
        Ok(())
    }
}

/// Sets an abort flag if dropped while still armed (i.e. on panic unwind), so sibling workers
/// stop pulling new chunks before `std::thread::scope` joins them.
struct AbortOnDrop<'a> {
    flag: &'a AtomicBool,
    armed: bool,
}

impl<'a> AbortOnDrop<'a> {
    fn new(flag: &'a AtomicBool) -> Self {
        Self { flag, armed: true }
    }

    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for AbortOnDrop<'_> {
    fn drop(&mut self) {
        if self.armed {
            self.flag.store(true, Ordering::Release);
        }
    }
}

/// Processes `items` in chunks of `chunk_size` using a dynamic work queue across up to `threads`
/// threads.
///
/// Worker 0 runs on the calling thread so `reporter` is strictly serialized and only invoked on
/// the calling thread. Every worker checks cancellation before claiming each chunk and drops the
/// queue mutex guard before invoking `work`. Callers must invoke
/// [`ProgressReporter::finish_and_check`] after any remaining post-processing (such as upper-tree
/// folding) completes.
pub(crate) fn run_parallel_chunks<T, F>(
    items: &mut [T],
    chunk_size: usize,
    threads: Option<NonZeroUsize>,
    cancel: Option<&CancelToken>,
    reporter: &mut ProgressReporter<'_>,
    work: F,
) -> Result<(), Error>
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    debug_assert!(chunk_size > 0);
    if cancel.is_some_and(CancelToken::is_cancelled) {
        return Err(Error::Cancelled);
    }

    let total = items.len();
    if total == 0 {
        return Ok(());
    }

    let num_chunks = total.div_ceil(chunk_size);
    let threads = effective_threads(threads, num_chunks);

    let queue = Mutex::new(items.chunks_mut(chunk_size).enumerate());
    let completed = AtomicUsize::new(0);
    let abort = AtomicBool::new(false);
    let work_ref = &work;
    let queue_ref = &queue;
    let completed_ref = &completed;
    let abort_ref = &abort;

    let should_stop =
        || abort_ref.load(Ordering::Acquire) || cancel.is_some_and(CancelToken::is_cancelled);
    let step = || -> Option<u64> {
        if should_stop() {
            return None;
        }
        // Drop the MutexGuard before running `work` or invoking `on_progress`.
        let next = {
            let Ok(mut guard) = queue_ref.lock() else {
                return None;
            };
            guard.next()
        };
        let (chunk_idx, dst) = next?;
        let len = dst.len();
        work_ref(chunk_idx, dst);
        Some((completed_ref.fetch_add(len, Ordering::AcqRel) + len) as u64)
    };
    let step_ref = &step;

    std::thread::scope(|scope| {
        // Arm before spawning so any panic during setup or execution signals already-spawned
        // workers to stop before `std::thread::scope` joins them.
        let mut caller_guard = AbortOnDrop::new(abort_ref);

        for _ in 1..threads {
            if should_stop() {
                break;
            }
            let spawned = std::thread::Builder::new().spawn_scoped(scope, move || {
                let mut worker_guard = AbortOnDrop::new(abort_ref);
                while step_ref().is_some() {}
                worker_guard.disarm();
            });
            if spawned.is_err() {
                // OS refused additional threads (e.g. PID/task limit): continue with the threads
                // already spawned plus worker 0 on the calling thread.
                break;
            }
        }

        // Run worker 0 on the calling thread so progress callbacks never run off-thread.
        while let Some(done) = step() {
            if should_stop() {
                break;
            }
            reporter.report(done);
            if should_stop() {
                break;
            }
        }
        caller_guard.disarm();
    });

    if abort.load(Ordering::Acquire)
        || cancel.is_some_and(CancelToken::is_cancelled)
        || completed.load(Ordering::Acquire) < total
    {
        return Err(Error::Cancelled);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::Condvar;

    use super::*;

    fn run_with_interval<T, F>(
        items: &mut [T],
        chunk_size: usize,
        options: KeygenOptions<'_>,
        min_interval: Duration,
        work: F,
    ) -> Result<(), Error>
    where
        T: Send,
        F: Fn(usize, &mut [T]) + Sync,
    {
        let total = items.len() as u64;
        let threads = options.threads;
        let cancel = options.cancel;
        let mut reporter = ProgressReporter::with_interval(options.on_progress, total, min_interval);
        run_parallel_chunks(items, chunk_size, threads, cancel.as_ref(), &mut reporter, work)?;
        reporter.finish_and_check(cancel.as_ref())
    }

    #[test]
    fn cancel_token_clones_share_state() {
        let token = CancelToken::new();
        let clone = token.clone();
        assert!(!token.is_cancelled());
        assert!(!clone.is_cancelled());

        clone.cancel();
        assert!(token.is_cancelled());
        assert!(clone.is_cancelled());
    }

    #[test]
    fn keygen_options_builders_and_clamping() {
        let defaults = KeygenOptions::new();
        assert_eq!(defaults.threads, None);
        assert!(defaults.cancel.is_none());
        assert!(!defaults.is_cancelled());

        let token = CancelToken::new();
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(8).unwrap())
            .with_cancel(token.clone())
            .with_progress(|_, _| {});
        assert_eq!(opts.threads, NonZeroUsize::new(8));
        assert!(opts.cancel.is_some());
        assert_eq!(effective_threads(opts.threads, 1), 1);
        assert_eq!(effective_threads(opts.threads, 3), 3);
        assert_eq!(effective_threads(opts.threads, 8), 8);
        assert_eq!(effective_threads(opts.threads, 16), 8);
        assert!(format!("{opts:?}").contains("KeygenOptions"));

        token.cancel();
        assert!(opts.is_cancelled());
    }

    #[test]
    fn parallel_chunks_do_not_hold_queue_lock_during_work() {
        let mut items = vec![0usize; 6];
        let sync = (Mutex::new(0usize), Condvar::new());
        let in_flight = AtomicUsize::new(0);
        let max_in_flight = AtomicUsize::new(0);

        let opts = KeygenOptions::new().with_threads(NonZeroUsize::new(2).unwrap());
        let (threads, cancel, mut reporter) = opts.into_parts(items.len() as u64);
        run_parallel_chunks(&mut items, 1, threads, cancel.as_ref(), &mut reporter, |idx, dst| {
            let cur = in_flight.fetch_add(1, Ordering::AcqRel) + 1;
            max_in_flight.fetch_max(cur, Ordering::AcqRel);
            if idx < 2 {
                let (lock, cvar) = &sync;
                let mut arrived = lock.lock().unwrap();
                *arrived += 1;
                cvar.notify_all();
                let (guard, timeout) = cvar
                    .wait_timeout_while(arrived, Duration::from_secs(5), |&mut n| n < 2)
                    .unwrap();
                assert!(
                    !timeout.timed_out() && *guard >= 2,
                    "workers did not execute concurrently (queue mutex held across work?)"
                );
            }
            dst[0] = idx + 1;
            in_flight.fetch_sub(1, Ordering::AcqRel);
        })
        .unwrap();
        reporter.finish_and_check(cancel.as_ref()).unwrap();

        assert_eq!(items, vec![1, 2, 3, 4, 5, 6]);
        assert!(max_in_flight.load(Ordering::Acquire) >= 2);
    }

    #[test]
    fn parallel_chunks_dynamically_steals_around_slow_worker() {
        let mut items = vec![0usize; 12];
        let sync = (Mutex::new(0usize), Condvar::new());

        let opts = KeygenOptions::new().with_threads(NonZeroUsize::new(2).unwrap());
        run_with_interval(&mut items, 1, opts, DEFAULT_PROGRESS_INTERVAL, |idx, dst| {
            let (lock, cvar) = &sync;
            if idx == 0 {
                // Hold the first chunk until the other worker steals at least 4 chunks from the
                // front half (`idx < 6`), which would deadlock under static equal partitioning.
                let guard = lock.lock().unwrap();
                let (guard, timeout) = cvar
                    .wait_timeout_while(guard, Duration::from_secs(5), |&mut fast| fast < 4)
                    .unwrap();
                assert!(
                    !timeout.timed_out() && *guard >= 4,
                    "fast worker did not dynamically steal chunks around slow worker"
                );
            } else {
                let mut fast = lock.lock().unwrap();
                if idx < 6 {
                    *fast += 1;
                    cvar.notify_all();
                }
            }
            dst[0] = idx + 10;
        })
        .unwrap();

        let expected: Vec<usize> = (10..22).collect();
        assert_eq!(items, expected);
    }

    #[test]
    fn progress_runs_on_calling_thread_monotonic_throttled_and_reaches_total() {
        let caller_tid = std::thread::current().id();
        for threads in [1, 4] {
            for min_interval in [Duration::ZERO, Duration::from_secs(60)] {
                let mut items = vec![0usize; 17];
                let mut events = Vec::new();
                let opts = KeygenOptions::new()
                    .with_threads(NonZeroUsize::new(threads).unwrap())
                    .with_progress(|done, total| {
                        assert_eq!(
                            std::thread::current().id(),
                            caller_tid,
                            "on_progress must run only on the calling thread"
                        );
                        events.push((done, total));
                    });
                run_with_interval(&mut items, 3, opts, min_interval, |idx, dst| {
                    for (off, slot) in dst.iter_mut().enumerate() {
                        *slot = idx * 3 + off;
                    }
                })
                .unwrap();

                assert!(!events.is_empty(), "expected at least one progress event");
                let mut prev = 0u64;
                for &(done, total) in &events {
                    assert_eq!(total, 17);
                    assert!(done > prev, "progress not strictly monotonic: {events:?}");
                    assert!(done <= total);
                    prev = done;
                }
                assert_eq!(events.last().copied(), Some((17, 17)));
                if min_interval == Duration::from_secs(60) {
                    assert!(
                        events.len() <= 2,
                        "expected throttling to emit at most initial + final events, got {events:?}"
                    );
                }
                if threads == 1 {
                    if min_interval == Duration::ZERO {
                        assert_eq!(events.len(), 6, "expected one event per chunk: {events:?}");
                    } else {
                        assert_eq!(events, vec![(3, 17), (17, 17)]);
                    }
                }
                let expected: Vec<usize> = (0..17).collect();
                assert_eq!(items, expected);
            }
        }
    }

    #[test]
    fn external_cancel_stops_parallel_workers_early() {
        // Deterministically verifies that parallel workers actually observe cancellation between
        // chunks instead of draining the whole queue (would fail if `should_stop` ignored cancel).
        let num_threads = 3usize;
        let mut items = vec![0usize; 32];
        let processed = AtomicUsize::new(0);
        let sync = Arc::new((Mutex::new((0usize, false)), Condvar::new()));
        let token = CancelToken::new();

        let sync_ext = Arc::clone(&sync);
        let token_ext = token.clone();
        let canceller = std::thread::spawn(move || {
            let (lock, cvar) = &*sync_ext;
            let guard = lock.lock().unwrap();
            let (mut guard, timeout) = cvar
                .wait_timeout_while(guard, Duration::from_secs(5), |state| state.0 < num_threads)
                .unwrap();
            assert!(!timeout.timed_out(), "workers did not all start concurrently");
            // Cancel strictly BEFORE releasing the in-flight workers so no further chunk is pulled.
            token_ext.cancel();
            guard.1 = true;
            cvar.notify_all();
        });

        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(num_threads).unwrap())
            .with_cancel(token);
        let err = run_with_interval(&mut items, 1, opts, DEFAULT_PROGRESS_INTERVAL, |idx, dst| {
            if idx < num_threads {
                let (lock, cvar) = &*sync;
                let mut guard = lock.lock().unwrap();
                guard.0 += 1;
                cvar.notify_all();
                let (guard, timeout) = cvar
                    .wait_timeout_while(guard, Duration::from_secs(5), |state| !state.1)
                    .unwrap();
                assert!(!timeout.timed_out() && guard.1);
            }
            dst[0] = 1;
            processed.fetch_add(1, Ordering::AcqRel);
        })
        .unwrap_err();

        canceller.join().unwrap();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(
            processed.load(Ordering::Acquire),
            num_threads,
            "parallel workers drained extra chunks after external cancellation"
        );
    }

    #[test]
    fn cancel_during_work_skips_progress_callback() {
        for threads in [1usize, 2] {
            let token = CancelToken::new();
            let token_work = token.clone();
            let mut items = vec![0usize; 8];
            let mut progress_calls = 0usize;
            let opts = KeygenOptions::new()
                .with_threads(NonZeroUsize::new(threads).unwrap())
                .with_cancel(token)
                .with_progress(|_, _| progress_calls += 1);
            let err = run_with_interval(&mut items, 1, opts, Duration::ZERO, |_, dst| {
                token_work.cancel();
                dst[0] = 1;
            })
            .unwrap_err();
            assert_eq!(err, Error::Cancelled);
            assert_eq!(
                progress_calls, 0,
                "progress callback must not be invoked after cancellation during work"
            );
        }
    }

    #[test]
    fn cancel_pre_mid_and_final_callback() {
        // Pre-cancelled: zero work runs, zero callbacks invoked.
        for threads in [1, 4] {
            let token = CancelToken::new();
            token.cancel();
            let mut items = vec![0usize; 8];
            let work_ran = AtomicUsize::new(0);
            let mut progress_calls = 0usize;
            let opts = KeygenOptions::new()
                .with_threads(NonZeroUsize::new(threads).unwrap())
                .with_cancel(token)
                .with_progress(|_, _| progress_calls += 1);
            let err = run_with_interval(&mut items, 1, opts, DEFAULT_PROGRESS_INTERVAL, |_, _| {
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
        let mut items = vec![0usize; 32];
        let processed = AtomicUsize::new(0);
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(1).unwrap())
            .with_cancel(token)
            .with_progress(|done, total| {
                events.push((done, total));
                token_cb.cancel();
            });
        let err = run_with_interval(&mut items, 1, opts, DEFAULT_PROGRESS_INTERVAL, |_, dst| {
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
            let mut items = vec![0usize; 4];
            let opts = KeygenOptions::new()
                .with_threads(NonZeroUsize::new(threads).unwrap())
                .with_cancel(token)
                .with_progress(|done, total| {
                    if done == total {
                        token_cb.cancel();
                    }
                });
            let err = run_with_interval(&mut items, 1, opts, Duration::from_secs(60), |_, dst| {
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

    fn wait_for(sync: &(Mutex<bool>, Condvar)) {
        let guard = sync.0.lock().unwrap();
        let (guard, timeout) = sync
            .1
            .wait_timeout_while(guard, Duration::from_secs(5), |done| !*done)
            .unwrap();
        assert!(!timeout.timed_out() && *guard);
    }

    #[test]
    fn spawned_worker_panic_aborts_caller() {
        // Explicitly panic on a spawned worker (never the calling thread) and signal via
        // `SignalOnDrop` so unwinding—including any RUST_BACKTRACE formatting—is already underway
        // before the caller resumes.
        let caller = std::thread::current().id();
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);
        let mut items = vec![0usize; 64];
        let opts = KeygenOptions::new().with_threads(NonZeroUsize::new(2).unwrap());

        let res = catch_unwind(AssertUnwindSafe(|| {
            let _ = run_with_interval(&mut items, 1, opts, Duration::ZERO, |_, dst| {
                if std::thread::current().id() != caller {
                    let _signal = SignalOnDrop(&sync);
                    panic!("worker boom");
                }
                wait_for(&sync);
                std::thread::sleep(Duration::from_millis(5));
                dst[0] = 1;
                processed.fetch_add(1, Ordering::AcqRel);
            });
        }));
        assert!(res.is_err(), "expected spawned worker panic to propagate");
        assert!(
            processed.load(Ordering::Acquire) < 32,
            "caller was not aborted promptly after spawned worker panic: processed={}",
            processed.load(Ordering::Acquire)
        );
    }

    #[test]
    fn progress_panic_aborts_background_workers() {
        let caller = std::thread::current().id();
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);
        let mut items = vec![0usize; 100];
        let opts = KeygenOptions::new()
            .with_threads(NonZeroUsize::new(4).unwrap())
            .with_progress(|_, _| {
                let _signal = SignalOnDrop(&sync);
                panic!("progress callback boom");
            });

        let res = catch_unwind(AssertUnwindSafe(|| {
            let _ = run_with_interval(&mut items, 1, opts, Duration::ZERO, |_, dst| {
                if std::thread::current().id() != caller {
                    wait_for(&sync);
                    std::thread::sleep(Duration::from_millis(5));
                }
                dst[0] = 1;
                processed.fetch_add(1, Ordering::AcqRel);
            });
        }));
        assert!(res.is_err(), "expected panic from progress callback");
        assert!(
            processed.load(Ordering::Acquire) < 50,
            "background workers were not aborted promptly on unwind: processed={}",
            processed.load(Ordering::Acquire)
        );
    }
}

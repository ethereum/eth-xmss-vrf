//! Shared key generation options, cooperative cancellation, and dynamic CPU work-queue execution
//! (requires `std`).

use core::fmt;
use core::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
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
    threads: Option<NonZeroUsize>,
    cancel: Option<CancelToken>,
    cancel_check: Option<CancelCheck<'a>>,
    on_progress: Option<ProgressCallback<'a>>,
    preflight_done: bool,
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

    /// Returns [`Error::Cancelled`] if [`Self::with_cancel`] is cancelled or (at most once during
    /// preflight) [`Self::with_cancel_check`] reports cancellation.
    pub(crate) fn check_cancelled(&mut self) -> Result<(), Error> {
        if self.cancel.as_ref().is_some_and(CancelToken::is_cancelled) {
            return Err(Error::Cancelled);
        }
        if !self.preflight_done {
            self.preflight_done = true;
            if self.cancel_check.as_mut().is_some_and(|check| check()) {
                return Err(Error::Cancelled);
            }
        }
        Ok(())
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

/// Sets an abort flag if dropped while armed (i.e. on panic unwind), so sibling workers stop
/// pulling new chunks before `std::thread::scope` joins them.
struct AbortOnDrop<'a>(&'a AtomicBool, bool);

impl Drop for AbortOnDrop<'_> {
    fn drop(&mut self) {
        if self.1 {
            self.0.store(true, Ordering::Release);
        }
    }
}

fn lock_unpoisoned<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Shared progress & liveness state between worker threads and the sleeping coordinator thread.
struct CoordinatorState {
    completed: usize,
    active_workers: usize,
    /// Set by the coordinator right before sleeping when it wants the next chunk completion to
    /// wake it for a progress update. Avoids per-chunk `notify_one()` syscalls when `on_progress`
    /// is `None` or currently inside its throttle window.
    want_progress_notify: bool,
}

/// Worker guard that signals `abort` on panic unwind and always decrements `active_workers`,
/// waking the coordinator thread on panic or when the last worker exits.
struct WorkerGuard<'a> {
    abort: &'a AtomicBool,
    coord: &'a (Mutex<CoordinatorState>, Condvar),
    armed: bool,
}

impl Drop for WorkerGuard<'_> {
    fn drop(&mut self) {
        let panicked = self.armed;
        if panicked {
            self.abort.store(true, Ordering::Release);
        }
        let mut st = lock_unpoisoned(&self.coord.0);
        st.active_workers -= 1;
        if panicked || st.active_workers == 0 {
            self.coord.1.notify_one();
        }
    }
}

/// Carries the remaining calling-thread progress/cancellation state after [`par_fill_chunks`] so
/// the caller can fold the upper tree and then emit the final `(total, total)` progress tick.
pub(crate) struct FinalProgress<'a> {
    total: u64,
    last_done: u64,
    cancel: Option<CancelToken>,
    cancel_check: Option<CancelCheck<'a>>,
    on_progress: Option<ProgressCallback<'a>>,
}

impl FinalProgress<'_> {
    /// Checks cancellation, emits `(total, total)` if not yet reported, and re-checks cancellation
    /// after the final callback runs so cancellations triggered inside it are respected.
    pub(crate) fn finish(mut self) -> Result<(), Error> {
        let mut is_cancelled = || {
            self.cancel.as_ref().is_some_and(CancelToken::is_cancelled)
                || self.cancel_check.as_mut().is_some_and(|check| check())
        };
        if is_cancelled() {
            return Err(Error::Cancelled);
        }
        if let Some(cb) = self.on_progress.as_mut()
            && self.last_done < self.total
        {
            cb(self.total, self.total);
            if is_cancelled() {
                return Err(Error::Cancelled);
            }
        }
        Ok(())
    }
}

/// Calling-thread progress & cancellation driver for sequential batch loops (such as GPU
/// submissions), sharing the exact throttling, monotonicity, and cancellation semantics of
/// [`par_fill_chunks`].
#[cfg(feature = "gpu")]
pub(crate) struct BatchProgress<'a> {
    total: u64,
    last_done: u64,
    last_reported: Option<Instant>,
    cancel: Option<CancelToken>,
    cancel_check: Option<CancelCheck<'a>>,
    on_progress: Option<ProgressCallback<'a>>,
}

#[cfg(feature = "gpu")]
impl<'a> BatchProgress<'a> {
    pub(crate) fn new(total: u64, mut options: KeygenOptions<'a>) -> Result<Self, Error> {
        options.check_cancelled()?;
        Ok(Self {
            total,
            last_done: 0,
            last_reported: None,
            cancel: options.cancel,
            cancel_check: options.cancel_check,
            on_progress: options.on_progress,
        })
    }

    pub(crate) fn check_cancelled(&mut self) -> Result<(), Error> {
        if self.cancel.as_ref().is_some_and(CancelToken::is_cancelled)
            || self.cancel_check.as_mut().is_some_and(|check| check())
        {
            return Err(Error::Cancelled);
        }
        Ok(())
    }

    pub(crate) fn advance(&mut self, done: u64) -> Result<(), Error> {
        self.check_cancelled()?;
        if let Some(cb) = self.on_progress.as_mut()
            && done < self.total
            && done > self.last_done
        {
            let now = Instant::now();
            if self
                .last_reported
                .is_none_or(|prev| now.duration_since(prev) >= DEFAULT_PROGRESS_INTERVAL)
            {
                self.last_done = done;
                self.last_reported = Some(now);
                cb(done, self.total);
                self.check_cancelled()?;
            }
        }
        Ok(())
    }

    pub(crate) fn into_final(self) -> FinalProgress<'a> {
        FinalProgress {
            total: self.total,
            last_done: self.last_done,
            cancel: self.cancel,
            cancel_check: self.cancel_check,
            on_progress: self.on_progress,
        }
    }
}

/// Fills `items` in chunks of `chunk_size` via a dynamic work queue and returns a
/// [`FinalProgress`] handle to emit the final `(total, total)` progress tick after upper-tree
/// finalization.
///
/// When a `cancel_check` predicate is attached or `on_progress` is used with multiple threads,
/// workers run on spawned threads while the calling thread sleeps on a [`Condvar`], waking on
/// chunk completions or every ~50 ms. That keeps callbacks strictly calling-thread-only while
/// preventing a slow chunk from stalling progress updates or signal/cancellation polling.
pub(crate) fn par_fill_chunks<'a, T, F>(
    items: &mut [T],
    chunk_size: usize,
    options: KeygenOptions<'a>,
    work: F,
) -> Result<FinalProgress<'a>, Error>
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    par_fill_chunks_with_intervals(
        items,
        chunk_size,
        options,
        DEFAULT_PROGRESS_INTERVAL,
        DEFAULT_PROGRESS_INTERVAL,
        work,
    )
}

fn par_fill_chunks_with_intervals<'a, T, F>(
    items: &mut [T],
    chunk_size: usize,
    mut options: KeygenOptions<'a>,
    min_interval: Duration,
    poll_interval: Duration,
    work: F,
) -> Result<FinalProgress<'a>, Error>
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    assert!(chunk_size > 0);
    options.check_cancelled()?;
    let KeygenOptions {
        threads,
        cancel,
        mut cancel_check,
        mut on_progress,
        preflight_done: _,
    } = options;

    let count = items.len();
    let total = count as u64;
    let mut last_reported: Option<Instant> = None;
    let mut last_done = 0u64;

    if count > 0 {
        let threads = effective_threads(threads, count.div_ceil(chunk_size));
        let queue = Mutex::new(items.chunks_mut(chunk_size).enumerate());
        let abort = AtomicBool::new(false);
        let is_token_cancelled = || cancel.as_ref().is_some_and(CancelToken::is_cancelled);
        let should_stop = || abort.load(Ordering::Acquire) || is_token_cancelled();
        let use_coordinator = cancel_check.is_some() || (on_progress.is_some() && threads > 1);

        let done_count = if !use_coordinator {
            // Fast path: no cancel_check, and either no progress callback or single-threaded.
            let completed = AtomicUsize::new(0);
            let step = || -> Option<u64> {
                if should_stop() {
                    return None;
                }
                // Temporary MutexGuard drops at the semicolon before `work` runs.
                let (chunk_idx, dst) = queue.lock().ok()?.next()?;
                let len = dst.len();
                work(chunk_idx, dst);
                Some((completed.fetch_add(len, Ordering::AcqRel) + len) as u64)
            };
            let (abort_ref, step_ref) = (&abort, &step);

            std::thread::scope(|scope| {
                let mut caller_guard = AbortOnDrop(abort_ref, true);
                for _ in 1..threads {
                    if should_stop() {
                        break;
                    }
                    let spawned = std::thread::Builder::new().spawn_scoped(scope, move || {
                        let mut worker_guard = AbortOnDrop(abort_ref, true);
                        while step_ref().is_some() {}
                        worker_guard.1 = false;
                    });
                    if spawned.is_err() {
                        break;
                    }
                }
                while let Some(done) = step() {
                    if should_stop() {
                        break;
                    }
                    if let Some(cb) = on_progress.as_mut()
                        && done < total
                        && done > last_done
                    {
                        let now = Instant::now();
                        if last_reported
                            .is_none_or(|prev| now.duration_since(prev) >= min_interval)
                        {
                            last_done = done;
                            last_reported = Some(now);
                            cb(done, total);
                        }
                    }
                    if should_stop() {
                        break;
                    }
                }
                caller_guard.1 = false;
            });

            completed.load(Ordering::Acquire)
        } else {
            // Coordinator path: spawn worker threads and keep the calling thread responsive on a
            // Condvar for throttled progress updates and periodic cancel_check polling.
            let coord = (
                Mutex::new(CoordinatorState {
                    completed: 0,
                    active_workers: 1, // Placeholder held until the spawn loop completes.
                    want_progress_notify: false,
                }),
                Condvar::new(),
            );
            let (abort_ref, coord_ref, queue_ref, work_ref, should_stop_ref) =
                (&abort, &coord, &queue, &work, &should_stop);
            let has_progress = on_progress.is_some();

            std::thread::scope(|scope| {
                let mut caller_guard = AbortOnDrop(abort_ref, true);
                let mut spawned = 0usize;

                for _ in 0..threads {
                    if should_stop() {
                        break;
                    }
                    lock_unpoisoned(&coord_ref.0).active_workers += 1;
                    let res = std::thread::Builder::new().spawn_scoped(scope, move || {
                        let mut guard = WorkerGuard {
                            abort: abort_ref,
                            coord: coord_ref,
                            armed: true,
                        };
                        loop {
                            if should_stop_ref() {
                                break;
                            }
                            let Some((chunk_idx, dst)) =
                                queue_ref.lock().ok().and_then(|mut q| q.next())
                            else {
                                break;
                            };
                            let len = dst.len();
                            work_ref(chunk_idx, dst);
                            let mut st = lock_unpoisoned(&coord_ref.0);
                            st.completed += len;
                            if st.want_progress_notify {
                                st.want_progress_notify = false;
                                coord_ref.1.notify_one();
                            }
                        }
                        guard.armed = false;
                    });
                    if res.is_ok() {
                        spawned += 1;
                    } else {
                        lock_unpoisoned(&coord_ref.0).active_workers -= 1;
                        break;
                    }
                }

                // Release the spawn-phase placeholder (calling thread is the sole Condvar waiter
                // and has not entered the wait loop yet, so no notification is needed here).
                lock_unpoisoned(&coord_ref.0).active_workers -= 1;

                let mut last_poll = Instant::now();
                if spawned == 0 {
                    // OS refused all worker threads: fall back to inline execution on caller.
                    loop {
                        if should_stop() {
                            break;
                        }
                        let Some((chunk_idx, dst)) =
                            queue_ref.lock().ok().and_then(|mut q| q.next())
                        else {
                            break;
                        };
                        let len = dst.len();
                        work(chunk_idx, dst);
                        let done = {
                            let mut st = lock_unpoisoned(&coord_ref.0);
                            st.completed += len;
                            st.completed as u64
                        };
                        if should_stop() {
                            break;
                        }
                        let now = Instant::now();
                        let fire_progress = on_progress.is_some()
                            && done < total
                            && done > last_done
                            && last_reported
                                .is_none_or(|prev| now.duration_since(prev) >= min_interval);
                        if let Some(check) = cancel_check.as_mut()
                            && (fire_progress || now.duration_since(last_poll) >= poll_interval)
                        {
                            last_poll = now;
                            if check() {
                                abort.store(true, Ordering::Release);
                                break;
                            }
                        }
                        if fire_progress && let Some(cb) = on_progress.as_mut() {
                            last_done = done;
                            last_reported = Some(now);
                            cb(done, total);
                            if should_stop() {
                                break;
                            }
                            if let Some(check) = cancel_check.as_mut() {
                                last_poll = Instant::now();
                                if check() {
                                    abort.store(true, Ordering::Release);
                                    break;
                                }
                            }
                        }
                    }
                } else {
                    loop {
                        // Snapshot (done, active) FIRST so locking `coord_ref.0` establishes a
                        // happens-before edge with any worker's `token.cancel()` or panic `abort`
                        // that ran before releasing `coord_ref.0`.
                        let (done, active) = {
                            let st = lock_unpoisoned(&coord_ref.0);
                            (st.completed as u64, st.active_workers)
                        };
                        if should_stop() {
                            break;
                        }

                        let now = Instant::now();
                        let mut progress_wait: Option<Duration> = None;
                        let mut fire_progress = false;
                        if has_progress && done < total && done > last_done {
                            match last_reported {
                                Some(prev) if now.duration_since(prev) < min_interval => {
                                    progress_wait = Some(min_interval - now.duration_since(prev));
                                }
                                _ => fire_progress = true,
                            }
                        }

                        let mut poll_wait: Option<Duration> = None;
                        if let Some(check) = cancel_check.as_mut() {
                            let elapsed = now.duration_since(last_poll);
                            if fire_progress || elapsed >= poll_interval {
                                last_poll = now;
                                if check() {
                                    abort.store(true, Ordering::Release);
                                    break;
                                }
                            } else {
                                poll_wait = Some(poll_interval - elapsed);
                            }
                        }

                        if fire_progress && let Some(cb) = on_progress.as_mut() {
                            last_done = done;
                            last_reported = Some(now);
                            cb(done, total);
                            if should_stop() {
                                break;
                            }
                            if let Some(check) = cancel_check.as_mut() {
                                last_poll = Instant::now();
                                if check() {
                                    abort.store(true, Ordering::Release);
                                    break;
                                }
                            }
                            continue;
                        }

                        if active == 0 {
                            break;
                        }

                        let wait_for_progress = has_progress && progress_wait.is_none();
                        let timeout = match (progress_wait, poll_wait) {
                            (Some(a), Some(b)) => Some(a.min(b)),
                            (Some(a), None) => Some(a),
                            (None, Some(b)) => Some(b),
                            (None, None) => cancel_check.as_ref().map(|_| poll_interval),
                        };

                        let mut st = lock_unpoisoned(&coord_ref.0);
                        let wake_now = |st: &CoordinatorState| {
                            (wait_for_progress && st.completed as u64 > done)
                                || st.active_workers == 0
                                || should_stop()
                        };
                        if !wake_now(&st) {
                            st.want_progress_notify = wait_for_progress;
                            st = match timeout {
                                Some(dur) => coord_ref
                                    .1
                                    .wait_timeout_while(st, dur, |st| !wake_now(st))
                                    .unwrap_or_else(|e| e.into_inner())
                                    .0,
                                None => coord_ref
                                    .1
                                    .wait_while(st, |st| !wake_now(st))
                                    .unwrap_or_else(|e| e.into_inner()),
                            };
                            st.want_progress_notify = false;
                        }
                        drop(st);
                    }
                }

                caller_guard.1 = false;
            });

            lock_unpoisoned(&coord.0).completed
        };

        if should_stop() || done_count < count {
            return Err(Error::Cancelled);
        }
    }

    Ok(FinalProgress {
        total,
        last_done,
        cancel,
        cancel_check,
        on_progress,
    })
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::*;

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

    fn wait_while<T>(
        sync: &(Mutex<T>, Condvar),
        mut cond: impl FnMut(&mut T) -> bool,
    ) -> MutexGuard<'_, T> {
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

        let mut items = vec![0usize; 6];
        par_fill_chunks(
            &mut items,
            1,
            KeygenOptions::new().with_threads(nz(2)),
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
        .unwrap()
        .finish()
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
    fn spawned_worker_panic_aborts_caller() {
        let caller = std::thread::current().id();
        let sync = (Mutex::new(false), Condvar::new());
        let processed = AtomicUsize::new(0);

        let res = catch_unwind(AssertUnwindSafe(|| {
            let opts = KeygenOptions::new().with_threads(nz(2));
            let _ = run_with_interval(64, 1, opts, Duration::ZERO, |_, dst| {
                if std::thread::current().id() != caller {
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
            let opts = KeygenOptions::new()
                .with_threads(nz(4))
                .with_progress(|_, _| {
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

        let opts = KeygenOptions::new()
            .with_threads(nz(2))
            .with_progress(|done, total| {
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

            let opts = KeygenOptions::new()
                .with_threads(nz(threads))
                .with_cancel_check(|| {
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
        let opts = KeygenOptions::new()
            .with_threads(nz(4))
            .with_cancel_check(|| {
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
        let opts = KeygenOptions::new()
            .with_threads(nz(1))
            .with_cancel_check(|| false);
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
            // Long intervals ensure the coordinator is woken immediately by WorkerGuard::drop
            // rather than waiting on a timeout.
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
            let opts = KeygenOptions::new()
                .with_threads(nz(4))
                .with_cancel_check(|| {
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
}

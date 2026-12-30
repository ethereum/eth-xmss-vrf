//! Shared key generation options, cooperative cancellation, and dynamic CPU work-queue execution
//! (requires `std`).

use core::fmt;
use core::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, Ordering};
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

    /// Returns the caller-requested thread count, if explicitly configured.
    pub(crate) fn requested_threads(&self) -> Option<NonZeroUsize> {
        self.threads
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

/// Decision returned by [`ProgressDriver::step`] for one observation of `done` work units.
enum StepOutcome {
    /// Cancelled via token, abort flag, or `cancel_check`; stop workers and exit.
    Cancelled,
    /// An intermediate progress callback ran; the coordinator should re-snapshot state immediately.
    Progressed,
    /// Nothing fired yet; the coordinator may sleep until the next completion or optional timeout.
    Idle {
        wait_for_progress: bool,
        timeout: Option<Duration>,
    },
}

/// Calling-thread progress throttling and cooperative cancellation policy shared across
/// [`par_fill_chunks`], [`BatchProgress`], and [`FinalProgress`].
struct ProgressDriver<'a> {
    total: u64,
    unit_scale: u64,
    last_done: u64,
    last_reported: Option<Instant>,
    last_poll: Option<Instant>,
    min_interval: Duration,
    poll_interval: Duration,
    cancel: Option<CancelToken>,
    cancel_check: Option<CancelCheck<'a>>,
    on_progress: Option<ProgressCallback<'a>>,
}

impl<'a> ProgressDriver<'a> {
    /// Consumes `options`, runs the single preflight cancellation check (before callers allocate
    /// large tree buffers), and returns `(requested_threads, driver)`.
    fn start(
        total: u64,
        unit_scale: u64,
        options: KeygenOptions<'a>,
        min_interval: Duration,
        poll_interval: Duration,
    ) -> Result<(Option<NonZeroUsize>, Self), Error> {
        assert!(unit_scale > 0);
        let KeygenOptions {
            threads,
            cancel,
            cancel_check,
            on_progress,
        } = options;
        let mut driver = Self {
            total,
            unit_scale,
            last_done: 0,
            last_reported: None,
            last_poll: None,
            min_interval,
            poll_interval,
            cancel,
            cancel_check,
            on_progress,
        };
        driver.check_cancelled()?;
        driver.reset_poll_timer();
        Ok((threads, driver))
    }

    fn reset_poll_timer(&mut self) {
        if self.cancel_check.is_some() {
            self.last_poll = Some(Instant::now());
        }
    }

    fn is_token_cancelled(&self) -> bool {
        self.cancel.as_ref().is_some_and(CancelToken::is_cancelled)
    }

    /// Checks [`CancelToken`], invokes `cancel_check` if present, and rechecks [`CancelToken`]
    /// afterward so a `cancel_check` closure that cancels the token while returning `false` still
    /// triggers [`Error::Cancelled`].
    fn check_cancelled(&mut self) -> Result<(), Error> {
        if self.is_token_cancelled()
            || self.cancel_check.as_mut().is_some_and(|check| check())
            || self.is_token_cancelled()
        {
            return Err(Error::Cancelled);
        }
        Ok(())
    }

    fn poll_cancel_at(&mut self, now: Instant) -> bool {
        if self.is_token_cancelled() {
            return true;
        }
        if let Some(check) = self.cancel_check.as_mut() {
            self.last_poll = Some(now);
            if check() || self.is_token_cancelled() {
                return true;
            }
        }
        false
    }

    /// Applies throttled `cancel_check` polling and intermediate `on_progress` reporting for one
    /// observed `done` count. Callers in the coordinator loop must read `(done, active)` under the
    /// coordinator mutex before calling `step` so `aborted` / `CancelToken` observe a happens-before
    /// edge with completing or panicking workers.
    fn step(&mut self, raw_done: u64, aborted: &impl Fn() -> bool) -> StepOutcome {
        if aborted() || self.is_token_cancelled() {
            return StepOutcome::Cancelled;
        }

        let done = raw_done / self.unit_scale;
        let has_progress = self.on_progress.is_some();
        let has_cancel_check = self.cancel_check.is_some();
        if !has_progress && !has_cancel_check {
            return StepOutcome::Idle {
                wait_for_progress: false,
                timeout: None,
            };
        }

        let now = Instant::now();
        let mut progress_wait: Option<Duration> = None;
        let mut fire_progress = false;
        if has_progress && done < self.total && done > self.last_done {
            match self.last_reported {
                Some(prev) if now.duration_since(prev) < self.min_interval => {
                    progress_wait = Some(self.min_interval - now.duration_since(prev));
                }
                _ => fire_progress = true,
            }
        }

        let mut poll_wait: Option<Duration> = None;
        if has_cancel_check {
            let elapsed = self
                .last_poll
                .map_or(self.poll_interval, |prev| now.duration_since(prev));
            if fire_progress || elapsed >= self.poll_interval {
                if self.poll_cancel_at(now) {
                    return StepOutcome::Cancelled;
                }
                poll_wait = Some(self.poll_interval);
            } else {
                poll_wait = Some(self.poll_interval - elapsed);
            }
        }

        if fire_progress && let Some(cb) = self.on_progress.as_mut() {
            self.last_done = done;
            self.last_reported = Some(now);
            cb(done, self.total);
            if aborted()
                || self.is_token_cancelled()
                || (has_cancel_check && self.poll_cancel_at(Instant::now()))
            {
                return StepOutcome::Cancelled;
            }
            return StepOutcome::Progressed;
        }

        let wait_for_progress = has_progress && progress_wait.is_none();
        let timeout = match (progress_wait, poll_wait) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => has_cancel_check.then_some(self.poll_interval),
        };
        StepOutcome::Idle {
            wait_for_progress,
            timeout,
        }
    }
}

/// Carries the remaining calling-thread progress/cancellation state after [`par_fill_chunks`] so
/// the caller can fold the upper tree and then emit the final `(total, total)` progress tick.
pub(crate) struct FinalProgress<'a> {
    driver: ProgressDriver<'a>,
}

impl FinalProgress<'_> {
    /// Checks cancellation (both [`CancelToken`] and `cancel_check`), returning
    /// [`Error::Cancelled`] if cancelled. Call immediately before upper-tree folding so a late
    /// cancellation avoids folding work.
    pub(crate) fn check_cancelled(&mut self) -> Result<(), Error> {
        self.driver.check_cancelled()
    }

    /// Checks cancellation, emits `(total, total)` if not yet reported, and re-checks cancellation
    /// after the final callback runs so cancellations triggered inside it are respected.
    pub(crate) fn finish(mut self) -> Result<(), Error> {
        self.driver.check_cancelled()?;
        if let Some(cb) = self.driver.on_progress.as_mut()
            && self.driver.last_done < self.driver.total
        {
            cb(self.driver.total, self.driver.total);
            self.driver.check_cancelled()?;
        }
        Ok(())
    }
}

/// Calling-thread progress & cancellation driver for sequential batch loops (such as GPU
/// submissions), sharing the exact throttling, monotonicity, and cancellation semantics of
/// [`par_fill_chunks`].
#[cfg(feature = "gpu")]
pub(crate) struct BatchProgress<'a> {
    driver: ProgressDriver<'a>,
}

#[cfg(feature = "gpu")]
impl<'a> BatchProgress<'a> {
    pub(crate) fn new(total: u64, options: KeygenOptions<'a>) -> Result<Self, Error> {
        let (_, driver) = ProgressDriver::start(
            total,
            1,
            options,
            DEFAULT_PROGRESS_INTERVAL,
            DEFAULT_PROGRESS_INTERVAL,
        )?;
        Ok(Self { driver })
    }

    pub(crate) fn check_cancelled(&mut self) -> Result<(), Error> {
        self.driver.check_cancelled()
    }

    pub(crate) fn advance(&mut self, done: u64) -> Result<(), Error> {
        self.driver.check_cancelled()?;
        if let Some(cb) = self.driver.on_progress.as_mut()
            && done < self.driver.total
            && done > self.driver.last_done
        {
            let now = Instant::now();
            if self
                .driver
                .last_reported
                .is_none_or(|prev| now.duration_since(prev) >= self.driver.min_interval)
            {
                self.driver.last_done = done;
                self.driver.last_reported = Some(now);
                cb(done, self.driver.total);
                self.driver.check_cancelled()?;
            }
        }
        Ok(())
    }

    pub(crate) fn into_final(self) -> FinalProgress<'a> {
        FinalProgress {
            driver: self.driver,
        }
    }
}

/// Spot-checks up to three deterministic GPU-computed cached nodes (`0`, `count / 2`,
/// `count - 1`) against CPU recomputation so broken GPU drivers, shader miscompilations, or
/// batch-offset bugs fail with [`Error::Gpu`] before returning a corrupt key.
#[cfg(feature = "gpu")]
pub(crate) fn verify_gpu_nodes<T: PartialEq>(
    scheme: &str,
    gpu_nodes: &[T],
    progress: &mut BatchProgress<'_>,
    mut compute_cpu: impl FnMut(usize) -> T,
) -> Result<(), Error> {
    let count = gpu_nodes.len();
    if count == 0 {
        return Ok(());
    }
    let mut indices = [0usize; 3];
    let mut len = 0usize;
    for idx in [0, count / 2, count - 1] {
        if !indices[..len].contains(&idx) {
            indices[len] = idx;
            len += 1;
        }
    }
    for &idx in &indices[..len] {
        progress.check_cancelled()?;
        if gpu_nodes[idx] != compute_cpu(idx) {
            return Err(Error::Gpu(format!(
                "{scheme} GPU/CPU cross-check failed at cached node {idx} of {count}: \
                 GPU output disagrees with CPU reference (possible GPU driver or hardware fault)"
            )));
        }
    }
    Ok(())
}

fn run_inline<T, F>(
    items: &mut [T],
    chunk_size: usize,
    driver: &mut ProgressDriver<'_>,
    work: &F,
) -> Result<(), Error>
where
    F: Fn(usize, &mut [T]),
{
    let mut done = 0u64;
    for (chunk_idx, dst) in items.chunks_mut(chunk_size).enumerate() {
        if driver.is_token_cancelled() {
            return Err(Error::Cancelled);
        }
        work(chunk_idx, dst);
        done += dst.len() as u64;
        if matches!(driver.step(done, &|| false), StepOutcome::Cancelled) {
            return Err(Error::Cancelled);
        }
    }
    Ok(())
}

fn run_coordinated<T, F>(
    items: &mut [T],
    chunk_size: usize,
    threads: usize,
    driver: &mut ProgressDriver<'_>,
    work: &F,
) -> Result<(), Error>
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    let count = items.len();
    let cancel_workers = driver.cancel.clone();
    let abort = AtomicBool::new(false);
    let should_stop = || {
        abort.load(Ordering::Acquire)
            || cancel_workers
                .as_ref()
                .is_some_and(CancelToken::is_cancelled)
    };

    let (spawned, done_count) = {
        let queue = Mutex::new(items.chunks_mut(chunk_size).enumerate());
        let coord = (
            Mutex::new(CoordinatorState {
                completed: 0,
                active_workers: 1, // Placeholder held until the spawn loop completes.
                want_progress_notify: false,
            }),
            Condvar::new(),
        );
        let (abort_ref, coord_ref, queue_ref, should_stop_ref) =
            (&abort, &coord, &queue, &should_stop);

        let spawned = std::thread::scope(|scope| {
            let mut caller_guard = AbortOnDrop(abort_ref, true);
            let mut spawned = 0usize;

            for _ in 0..threads {
                if should_stop() || queue_ref.lock().is_ok_and(|q| q.len() == 0) {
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
                        work(chunk_idx, dst);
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
            driver.reset_poll_timer();

            if spawned > 0 {
                loop {
                    // Snapshot (done, active) FIRST so locking `coord_ref.0` establishes a
                    // happens-before edge with any worker's `token.cancel()` or panic `abort`
                    // that ran before releasing `coord_ref.0`.
                    let (done, active) = {
                        let st = lock_unpoisoned(&coord_ref.0);
                        (st.completed as u64, st.active_workers)
                    };
                    let (wait_for_progress, timeout) = match driver.step(done, &should_stop) {
                        StepOutcome::Cancelled => {
                            abort.store(true, Ordering::Release);
                            break;
                        }
                        StepOutcome::Progressed => continue,
                        StepOutcome::Idle {
                            wait_for_progress,
                            timeout,
                        } => (wait_for_progress, timeout),
                    };

                    if active == 0 {
                        break;
                    }

                    let mut st = lock_unpoisoned(&coord_ref.0);
                    let wake_now = |st: &CoordinatorState| {
                        // Compare raw completion count here so `wait_while` never goes back to
                        // sleep with `want_progress_notify == false` after an intermediate raw
                        // completion clears the flag before a full `unit_scale` group finishes.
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
            spawned
        });

        (spawned, lock_unpoisoned(&coord.0).completed)
    };

    if spawned == 0 {
        // OS refused all worker threads (or cancelled before spawning): run inline on the caller.
        return run_inline(items, chunk_size, driver, work);
    }
    if should_stop() || done_count < count {
        return Err(Error::Cancelled);
    }
    Ok(())
}

/// Runs the single preflight cancellation check before allocating a `count`-element `Vec`, then
/// fills it in chunks of `chunk_size` via a dynamic work queue and returns `(vec, FinalProgress)`.
pub(crate) fn par_fill_vec<'a, T, F>(
    count: usize,
    chunk_size: usize,
    fill: T,
    options: KeygenOptions<'a>,
    work: F,
) -> Result<(Vec<T>, FinalProgress<'a>), Error>
where
    T: Clone + Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    par_fill_vec_scaled(count, chunk_size, 1, fill, options, work)
}

/// Like [`par_fill_vec`], but reports progress in units of `unit_scale` elements (`total =
/// count / unit_scale`), preserving monotonic `(done, total)` reporting when a caller subdivides
/// work units for finer-grained parallelism.
pub(crate) fn par_fill_vec_scaled<'a, T, F>(
    count: usize,
    chunk_size: usize,
    unit_scale: u64,
    fill: T,
    options: KeygenOptions<'a>,
    work: F,
) -> Result<(Vec<T>, FinalProgress<'a>), Error>
where
    T: Clone + Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    assert!(chunk_size > 0);
    assert!(unit_scale > 0 && (count as u64).is_multiple_of(unit_scale));
    let (threads, mut driver) = ProgressDriver::start(
        (count as u64) / unit_scale,
        unit_scale,
        options,
        DEFAULT_PROGRESS_INTERVAL,
        DEFAULT_PROGRESS_INTERVAL,
    )?;
    let mut items = vec![fill; count];
    if count > 0 {
        let threads = effective_threads(threads, count.div_ceil(chunk_size));
        if threads == 1 && driver.cancel_check.is_none() {
            run_inline(&mut items, chunk_size, &mut driver, &work)?;
        } else {
            run_coordinated(&mut items, chunk_size, threads, &mut driver, &work)?;
        }
    }
    Ok((items, FinalProgress { driver }))
}

/// Fills `items` in chunks of `chunk_size` via a dynamic work queue and returns a
/// [`FinalProgress`] handle to emit the final `(total, total)` progress tick after upper-tree
/// finalization.
#[cfg(test)]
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

#[cfg(test)]
fn par_fill_chunks_with_intervals<'a, T, F>(
    items: &mut [T],
    chunk_size: usize,
    options: KeygenOptions<'a>,
    min_interval: Duration,
    poll_interval: Duration,
    work: F,
) -> Result<FinalProgress<'a>, Error>
where
    T: Send,
    F: Fn(usize, &mut [T]) + Sync,
{
    assert!(chunk_size > 0);
    let count = items.len();
    let (threads, mut driver) =
        ProgressDriver::start(count as u64, 1, options, min_interval, poll_interval)?;

    if count > 0 {
        let threads = effective_threads(threads, count.div_ceil(chunk_size));
        if threads == 1 && driver.cancel_check.is_none() {
            run_inline(items, chunk_size, &mut driver, &work)?;
        } else {
            run_coordinated(items, chunk_size, threads, &mut driver, &work)?;
        }
    }

    Ok(FinalProgress { driver })
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::AtomicUsize;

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
    fn verify_gpu_nodes_checks_first_mid_last_detects_corruption_and_respects_cancel() {
        for (count, expected) in [
            (0usize, &[][..]),
            (1, &[0][..]),
            (2, &[0, 1][..]),
            (3, &[0, 1, 2][..]),
            (16, &[0, 8, 15][..]),
        ] {
            let gpu_nodes: Vec<usize> = (0..count).map(|i| i * 10 + 1).collect();
            let mut visited = Vec::new();
            let mut progress = BatchProgress::new(count as u64, KeygenOptions::new()).unwrap();
            verify_gpu_nodes("test", &gpu_nodes, &mut progress, |idx| {
                visited.push(idx);
                idx * 10 + 1
            })
            .unwrap();
            assert_eq!(visited, expected);
        }

        // Corruption at any checked position (first, mid, last) must fail with Error::Gpu.
        for bad_idx in [0usize, 8, 15] {
            let mut gpu_nodes: Vec<usize> = (0..16).collect();
            gpu_nodes[bad_idx] ^= 0xff;
            let mut progress = BatchProgress::new(16, KeygenOptions::new()).unwrap();
            let err = verify_gpu_nodes("leanXMSS", &gpu_nodes, &mut progress, |idx| idx)
                .unwrap_err();
            match err {
                Error::Gpu(msg) => {
                    assert!(msg.contains("leanXMSS"), "missing scheme: {msg}");
                    assert!(
                        msg.contains(&format!("node {bad_idx} of 16")),
                        "missing node index: {msg}"
                    );
                }
                other => panic!("expected Error::Gpu, got {other:?}"),
            }
        }

        // Cancellation between spot-check nodes aborts with Error::Cancelled.
        let token = CancelToken::new();
        let token_chk = token.clone();
        let gpu_nodes: Vec<usize> = (0..16).collect();
        let mut progress =
            BatchProgress::new(16, KeygenOptions::new().with_cancel(token)).unwrap();
        let mut checks = 0usize;
        let err = verify_gpu_nodes("leanVRF", &gpu_nodes, &mut progress, |idx| {
            checks += 1;
            token_chk.cancel();
            idx
        })
        .unwrap_err();
        assert_eq!(err, Error::Cancelled);
        assert_eq!(checks, 1);
    }

    #[test]
    fn scaled_progress_reports_monotonically_and_finishes() {
        let mut events = Vec::new();
        let opts = KeygenOptions::new()
            .with_threads(nz(4))
            .with_progress(|done, total| events.push((done, total)));
        let (items, progress) = par_fill_vec_scaled(32, 1, 8, 0usize, opts, |idx, dst| {
            dst[0] = idx + 1;
        })
        .unwrap();
        progress.finish().unwrap();
        assert_eq!(items, (1..=32).collect::<Vec<_>>());
        assert!(!events.is_empty());
        let mut prev = 0;
        for &(done, total) in &events {
            assert_eq!(total, 4);
            assert!(done > prev && done <= total, "non-monotonic: {events:?}");
            prev = done;
        }
        assert_eq!(events.last().copied(), Some((4, 4)));

        // Also exercise ProgressDriver::step directly with zero throttle interval.
        let stepped = std::cell::RefCell::new(Vec::new());
        let opts =
            KeygenOptions::new().with_progress(|done, total| stepped.borrow_mut().push((done, total)));
        let (_, mut driver) =
            ProgressDriver::start(4, 4, opts, Duration::ZERO, Duration::ZERO).unwrap();
        for raw_done in 1..=16u64 {
            let _ = driver.step(raw_done, &|| false);
        }
        assert_eq!(*stepped.borrow(), vec![(1, 4), (2, 4), (3, 4)]);
        FinalProgress { driver }.finish().unwrap();
        assert_eq!(*stepped.borrow(), vec![(1, 4), (2, 4), (3, 4), (4, 4)]);
    }

    #[test]
    fn scaled_progress_wakes_and_reports_intermediate_unit_before_completion() {
        // Regression test: with `unit_scale = 8`, raw completions 1..=7 must not lose the
        // `want_progress_notify` wakeup before raw completion 8 crosses scaled unit 1.
        // Chunk 8 blocks until the coordinator actually delivers `(1, 2)` on the calling thread.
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

        let (items, progress) = par_fill_vec_scaled(16, 1, 8, 0usize, opts, |idx, dst| {
            if idx < 8 {
                // Spread raw completions slightly so the coordinator observes intermediate raw
                // counts 1..7 before 8.
                std::thread::sleep(Duration::from_millis(1));
            } else if idx == 8 {
                let guard = wait_while(&sync, |notified| !*notified);
                assert!(*guard);
            }
            dst[0] = idx + 1;
        })
        .unwrap();
        progress.finish().unwrap();

        assert_eq!(items, (1..=16).collect::<Vec<_>>());
        assert_eq!(events, vec![(1, 2), (2, 2)]);
    }
}

//! Shared Python boundary for the CPU and GPU extension modules.

use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::OnceLock;

use eth_xmss_vrf::{Error, KeygenOptions, SEED_LEN, Seed, vrf, xmss};
use pyo3::PyTypeInfo;
use pyo3::exceptions::{PyAttributeError, PyException, PyTypeError, PyValueError};
use pyo3::intern;
use pyo3::prelude::*;
use pyo3::types::{PyFloat, PyInt};
use zeroize::Zeroizing;

/// Borrows a fixed-size Python bytes argument.
///
/// # Errors
/// Raises `ValueError` for the wrong length.
pub fn fixed<'a, const N: usize>(bytes: &'a [u8], name: &str) -> PyResult<&'a [u8; N]> {
    bytes.try_into().map_err(|_| {
        PyValueError::new_err(format!(
            "{name} must be exactly {N} bytes, got {}",
            bytes.len()
        ))
    })
}

/// Copies a seed into zeroizing storage before releasing the GIL.
///
/// # Errors
/// Raises `ValueError` for the wrong length.
pub fn seed_bytes(seed: &[u8]) -> PyResult<Zeroizing<Seed>> {
    Ok(Zeroizing::new(*fixed(seed, "seed")?))
}

/// A synchronous `on_progress(done, total)` callback.
pub struct ProgressCallback(Py<PyAny>);

impl<'a, 'py> FromPyObject<'a, 'py> for ProgressCallback {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        if !obj.is_callable() {
            return Err(PyTypeError::new_err("on_progress must be callable or None"));
        }
        let py = obj.py();
        let inspect = py.import(intern!(py, "inspect"))?;
        if inspect
            .call_method1(intern!(py, "iscoroutinefunction"), (obj,))?
            .is_truthy()?
            || inspect
                .call_method1(intern!(py, "isasyncgenfunction"), (obj,))?
                .is_truthy()?
        {
            return Err(PyTypeError::new_err(
                "on_progress must be a synchronous callable, not an async function",
            ));
        }
        Ok(Self(obj.to_owned().unbind()))
    }
}

impl ProgressCallback {
    fn call(&self, py: Python<'_>, done: u64, total: u64) -> PyResult<()> {
        let ret = self.0.bind(py).call1((done, total))?;
        // Common synchronous returns, including bool (an int subclass).
        if ret.is_none() || ret.is_instance_of::<PyInt>() || ret.is_instance_of::<PyFloat>() {
            return Ok(());
        }
        let inspect = py.import(intern!(py, "inspect"))?;
        if inspect
            .call_method1(intern!(py, "isawaitable"), (&ret,))?
            .is_truthy()?
            || inspect
                .call_method1(intern!(py, "isasyncgen"), (&ret,))?
                .is_truthy()?
        {
            if let Err(err) = ret.call_method0(intern!(py, "close"))
                && !err.is_instance_of::<PyException>(py)
            {
                return Err(err);
            }
            return Err(PyTypeError::new_err(
                "on_progress must be a synchronous callable and must not return an awaitable",
            ));
        }
        Ok(())
    }
}

/// A cancellation object exposing a callable `is_set()` (e.g. `threading.Event`).
pub struct CancelHandle(Py<PyAny>);

impl<'a, 'py> FromPyObject<'a, 'py> for CancelHandle {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        match obj.getattr(intern!(obj.py(), "is_set")) {
            Ok(method) if method.is_callable() => Ok(Self(obj.to_owned().unbind())),
            Err(err) if !err.is_instance_of::<PyAttributeError>(obj.py()) => Err(err),
            _ => Err(PyTypeError::new_err(
                "cancel must expose a callable is_set() method or be None",
            )),
        }
    }
}

// Both hooks run on the calling thread. Once a hook fails, never re-enter Python for another.
fn interrupted(error: &OnceLock<PyErr>, call: impl FnOnce(Python<'_>) -> PyResult<()>) -> bool {
    if error.get().is_some() {
        return true;
    }
    if let Err(err) = Python::attach(call) {
        error.get_or_init(|| err);
        return true;
    }
    false
}

/// Each wheel supplies its own exception classes and package name.
pub trait Binding {
    /// Base exception for unexpected native errors.
    type NativeError: PyTypeInfo;
    /// Cancellation exception derived from the base exception.
    type Cancelled: PyTypeInfo;
    /// Distribution name used in panic diagnostics.
    const PACKAGE: &'static str;

    /// Adds the common constants and exceptions, using the wheel's own version.
    ///
    /// # Errors
    /// Propagates Python module initialization failures.
    fn register(module: &Bound<'_, PyModule>, version: &str) -> PyResult<()> {
        if let Some((release, pre)) = version.split_once('-') {
            let (stage, number) = pre.split_once('.').unwrap_or((pre, "0"));
            let stage = match stage {
                "alpha" => "a",
                "beta" => "b",
                other => other,
            };
            module.add("__version__", format!("{release}{stage}{number}"))?;
        } else {
            module.add("__version__", version)?;
        }
        module.add("SEED_LEN", SEED_LEN)?;
        module.add("XMSS_PUBLIC_KEY_LEN", xmss::PUBLIC_KEY_LEN)?;
        module.add("XMSS_LOG_LIFETIME", xmss::LOG_LIFETIME)?;
        module.add("VRF_PUBLIC_KEY_LEN", vrf::PUBLIC_KEY_LEN)?;
        module.add("VRF_TREE_DEPTH", vrf::TREE_DEPTH)?;
        let py = module.py();
        for exception in [py.get_type::<Self::NativeError>(), py.get_type::<Self::Cancelled>()] {
            module.add(exception.name()?, exception)?;
        }
        Ok(())
    }

    /// Translates input errors separately from cancellation and unexpected failures.
    #[must_use]
    fn api_error(error: Error) -> PyErr {
        match error {
            Error::InvalidLength { .. }
            | Error::InvalidLogLifetime { .. }
            | Error::InvalidVrfRange { .. }
            | Error::InvalidCache
            | Error::InvalidLeafIndex { .. }
            | Error::InvalidVrfSlot { .. } => PyValueError::new_err(error.to_string()),
            Error::Cancelled => PyErr::new::<Self::Cancelled, _>(error.to_string()),
            _ => PyErr::new::<Self::NativeError, _>(error.to_string()),
        }
    }

    /// Runs native work without the GIL.
    ///
    /// # Errors
    /// Translates both Rust errors and panics into Python exceptions.
    fn native<T: Send>(
        py: Python<'_>,
        work: impl FnOnce() -> Result<T, Error> + Send,
    ) -> PyResult<T> {
        py.detach(|| catch_unwind(AssertUnwindSafe(work)))
            .map_err(|panic| {
                let reason = panic
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| panic.downcast_ref::<&str>().copied())
                    .unwrap_or("");
                PyErr::new::<Self::NativeError, _>(format!("{} panicked: {reason}", Self::PACKAGE))
            })?
            .map_err(Self::api_error)
    }

    /// Runs keygen detached, reattaching only on the caller for signals and Python hooks.
    ///
    /// # Errors
    /// Preserves the first Python exception across native cancellation and worker cleanup.
    fn keygen<T: Send>(
        py: Python<'_>,
        seed: &[u8],
        threads: Option<NonZeroUsize>,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
        work: impl FnOnce(&Seed, KeygenOptions<'_>) -> Result<T, Error> + Send,
    ) -> PyResult<T> {
        let seed = seed_bytes(seed)?;
        // Borrow the handles and exception slot so even a panic drops them under the GIL.
        let error = OnceLock::new();
        let result = Self::native(py, || {
            let mut options = KeygenOptions::new().with_cancel_check(|| {
                interrupted(&error, |py| {
                    py.check_signals()?;
                    if let Some(CancelHandle(event)) = &cancel
                        && event
                            .bind(py)
                            .call_method0(intern!(py, "is_set"))?
                            .is_truthy()?
                    {
                        return Err(Self::api_error(Error::Cancelled));
                    }
                    Ok(())
                })
            });
            if let Some(threads) = threads {
                options = options.with_threads(threads);
            }
            if let Some(callback) = &on_progress {
                // Keygen rechecks the cancellation predicate immediately after each callback.
                let error = &error;
                options = options.with_progress(move |done, total| {
                    interrupted(error, |py| callback.call(py, done, total));
                });
            }
            // Both native constructors validate the scheme parameters before the first poll.
            work(&seed, options)
        });
        error.into_inner().map_or(result, Err)
    }
}

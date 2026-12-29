//! GPU-accelerated leanXMSS and leanVRF key generation for Python via WebGPU (`wgpu`).

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, PoisonError};

use ::eth_xmss_vrf::{CancelToken, Error, GpuKeygen, KeygenOptions, SEED_LEN, Seed, vrf, xmss};
use pyo3::create_exception;
use pyo3::exceptions::{PyAttributeError, PyException, PyTypeError, PyValueError};
use pyo3::intern;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyBytes, PyFloat, PyInt, PyType};
use zeroize::Zeroize;

create_exception!(
    eth_xmss_vrf_gpu,
    EthXmssVrfGpuError,
    PyException,
    "GPU or unexpected native error from eth-xmss-vrf-gpu."
);

create_exception!(
    eth_xmss_vrf_gpu,
    KeygenCancelledError,
    EthXmssVrfGpuError,
    "GPU key generation was cancelled."
);

/// Stack/closure seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        Zeroize::zeroize(&mut self.0);
    }
}

fn api_error(error: &Error) -> PyErr {
    match error {
        Error::InvalidLength { .. }
        | Error::InvalidLogLifetime { .. }
        | Error::InvalidVrfRange { .. }
        | Error::InvalidCache
        | Error::InvalidLeafIndex { .. }
        | Error::InvalidVrfSlot { .. } => PyValueError::new_err(error.to_string()),
        Error::Cancelled => KeygenCancelledError::new_err(error.to_string()),
        _ => EthXmssVrfGpuError::new_err(error.to_string()),
    }
}

/// Runs `work` without the GIL, and reports a Rust panic as an `EthXmssVrfGpuError`.
fn native<T: Send>(py: Python<'_>, work: impl FnOnce() -> T + Send) -> PyResult<T> {
    py.detach(|| catch_unwind(AssertUnwindSafe(work)))
        .map_err(|panic| {
            let reason = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("");
            EthXmssVrfGpuError::new_err(format!("eth-xmss-vrf-gpu panicked: {reason}"))
        })
}

fn fixed<const N: usize>(bytes: &[u8], name: &str) -> PyResult<[u8; N]> {
    bytes.try_into().map_err(|_| {
        PyValueError::new_err(format!(
            "{name} must be exactly {N} bytes, got {}",
            bytes.len()
        ))
    })
}

fn is_async_callable(py: Python<'_>, obj: &Bound<'_, PyAny>) -> PyResult<bool> {
    let inspect = py.import(intern!(py, "inspect"))?;
    let is_coro = inspect.getattr(intern!(py, "iscoroutinefunction"))?;
    let is_agen = inspect.getattr(intern!(py, "isasyncgenfunction"))?;
    let partial_ty = py
        .import(intern!(py, "functools"))?
        .getattr(intern!(py, "partial"))?;

    let mut target = obj.clone();
    while target.is_instance(&partial_ty)? {
        target = target.getattr(intern!(py, "func"))?;
    }
    if is_coro.call1((&target,))?.is_truthy()? || is_agen.call1((&target,))?.is_truthy()? {
        return Ok(true);
    }
    if !target.is_instance_of::<PyType>()
        && let Ok(call_attr) = target.getattr(intern!(py, "__call__"))
        && (is_coro.call1((&call_attr,))?.is_truthy()?
            || is_agen.call1((&call_attr,))?.is_truthy()?)
    {
        return Ok(true);
    }
    Ok(false)
}

/// Validated synchronous callable passed to `on_progress(done, total)`.
struct ProgressCallback(Py<PyAny>);

impl<'a, 'py> FromPyObject<'a, 'py> for ProgressCallback {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        if !obj.is_callable() {
            return Err(PyTypeError::new_err("on_progress must be callable or None"));
        }
        let owned = obj.to_owned();
        if is_async_callable(obj.py(), &owned)? {
            return Err(PyTypeError::new_err(
                "on_progress must be a synchronous callable, not an async coroutine function",
            ));
        }
        Ok(Self(owned.unbind()))
    }
}

fn invoke_progress(py: Python<'_>, cb: &Py<PyAny>, done: u64, total: u64) -> PyResult<()> {
    let ret = cb.bind(py).call1((done, total))?;
    if ret.is_none()
        || ret.is_instance_of::<PyBool>()
        || ret.is_instance_of::<PyInt>()
        || ret.is_instance_of::<PyFloat>()
    {
        return Ok(());
    }
    let inspect = py.import(intern!(py, "inspect"))?;
    let is_awaitable = inspect
        .getattr(intern!(py, "isawaitable"))?
        .call1((&ret,))?
        .is_truthy()?;
    let is_asyncgen = inspect
        .getattr(intern!(py, "isasyncgen"))?
        .call1((&ret,))?
        .is_truthy()?;
    if is_awaitable || is_asyncgen {
        if let Ok(close) = ret.getattr(intern!(py, "close"))
            && close.is_callable()
            && let Err(err) = close.call0()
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

/// Validated cancellation object exposing a callable `.is_set()` method (e.g. `threading.Event`).
struct CancelHandle(Py<PyAny>);

impl<'a, 'py> FromPyObject<'a, 'py> for CancelHandle {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        let bad_type = || {
            PyTypeError::new_err("cancel must expose a callable is_set() method or be None")
        };
        match obj.getattr(intern!(obj.py(), "is_set")) {
            Ok(is_set) if is_set.is_callable() => Ok(Self(obj.to_owned().unbind())),
            Ok(_) => Err(bad_type()),
            Err(err) if err.is_instance_of::<PyAttributeError>(obj.py()) => Err(bad_type()),
            Err(err) => Err(err),
        }
    }
}

fn check_interrupted(py: Python<'_>, cancel: Option<&CancelHandle>) -> PyResult<()> {
    py.check_signals()?;
    if let Some(CancelHandle(ev)) = cancel
        && ev
            .bind(py)
            .call_method0(intern!(py, "is_set"))?
            .is_truthy()?
    {
        return Err(KeygenCancelledError::new_err("key generation was cancelled"));
    }
    Ok(())
}

/// Runs GPU keygen detached from the GIL, polling Python signals (`SIGINT`) and `cancel.is_set()`
/// between GPU batches and invoking `on_progress(done, total)` strictly on the calling thread.
fn run_gpu_keygen<T, F>(
    py: Python<'_>,
    on_progress: Option<&ProgressCallback>,
    cancel: Option<&CancelHandle>,
    work: F,
) -> PyResult<T>
where
    T: Send,
    F: FnOnce(KeygenOptions<'_>) -> Result<T, Error> + Send,
{
    let token = CancelToken::new();
    let py_err: Mutex<Option<PyErr>> = Mutex::new(None);
    let py_err_ref = &py_err;

    let result = native(py, || {
        let mut options = KeygenOptions::new()
            .with_cancel(token.clone())
            .with_cancel_check(move || {
                if py_err_ref
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_some()
                {
                    return true;
                }
                if let Err(err) = Python::attach(|py| check_interrupted(py, cancel)) {
                    *py_err_ref.lock().unwrap_or_else(PoisonError::into_inner) = Some(err);
                    return true;
                }
                false
            });
        if let Some(ProgressCallback(cb)) = on_progress {
            let token_cb = token.clone();
            options = options.with_progress(move |done, total| {
                if py_err_ref
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .is_some()
                {
                    return;
                }
                if let Err(err) = Python::attach(|py| invoke_progress(py, cb, done, total)) {
                    *py_err_ref.lock().unwrap_or_else(PoisonError::into_inner) = Some(err);
                    token_cb.cancel();
                }
            });
        }
        work(options)
    });

    if let Some(err) = py_err.into_inner().unwrap_or_else(PoisonError::into_inner) {
        return Err(err);
    }
    result?.map_err(|e| api_error(&e))
}

/// Reusable WebGPU (`wgpu`) compute context for leanXMSS and leanVRF key generation.
#[pyclass(name = "GpuKeygen", frozen, module = "eth_xmss_vrf_gpu")]
struct PyGpuKeygen {
    inner: Arc<GpuKeygen>,
}

#[pymethods]
impl PyGpuKeygen {
    /// Initializes a hardware GPU adapter and compiles the leanXMSS and leanVRF keygen shaders.
    ///
    /// By default, CPU software emulators (such as Mesa `llvmpipe` or Microsoft WARP) are rejected
    /// because native CPU keygen is much faster; pass `allow_software=True` for testing/CI.
    #[new]
    #[pyo3(signature = (*, allow_software = false))]
    fn new(py: Python<'_>, allow_software: bool) -> PyResult<Self> {
        let gpu = native(py, move || {
            if allow_software {
                GpuKeygen::new_allow_software()
            } else {
                GpuKeygen::new()
            }
        })?
        .map_err(|e| api_error(&e))?;
        Ok(Self {
            inner: Arc::new(gpu),
        })
    }

    /// Name of the active GPU device (e.g. `"NVIDIA GeForce RTX 5090"`).
    #[getter]
    fn adapter_name(&self) -> &str {
        self.inner.adapter_name()
    }

    /// Active `wgpu` backend name (e.g. `"Vulkan"`, `"Metal"`, `"Dx12"`).
    #[getter]
    fn backend_name(&self) -> &str {
        self.inner.backend_name()
    }

    /// Whether the active adapter is a CPU software emulator (e.g. `llvmpipe` or WARP).
    #[getter]
    fn is_software_adapter(&self) -> bool {
        self.inner.is_software_adapter()
    }

    /// Generates a leanXMSS public key and tree cache on the GPU for `[0, 2^log_lifetime - 1]`.
    ///
    /// Optional keyword-only arguments:
    /// - `on_progress(done, total)`: called on the calling thread between GPU batches.
    /// - `cancel`: a `threading.Event` (or any object with `.is_set() -> bool`) checked between
    ///   GPU batches, raising `KeygenCancelledError`. `Ctrl-C` (`SIGINT`) is also checked between
    ///   batches when called from the main thread.
    ///
    /// Returns `(public_key, cache)` bytes suitable for `eth_xmss_vrf.XmssSecretKey.from_cache_bytes`.
    /// Never reuse one seed with two lifetimes. Fails with `ValueError` if `seed` is not 32 bytes
    /// or `log_lifetime > 32`.
    #[pyo3(signature = (seed, log_lifetime, *, on_progress = None, cancel = None))]
    #[allow(clippy::needless_pass_by_value)]
    fn xmss_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        log_lifetime: u32,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let seed = ZeroizingSeed(fixed::<SEED_LEN>(seed, "seed")?);
        if u64::from(log_lifetime) > xmss::LOG_LIFETIME as u64 {
            return Err(api_error(&Error::InvalidLogLifetime { log_lifetime }));
        }
        let gpu = Arc::clone(&self.inner);
        let (pk, cache) = run_gpu_keygen(py, on_progress.as_ref(), cancel.as_ref(), |options| {
            let sk =
                xmss::SecretKey::from_seed_gpu_with_options(&gpu, &seed.0, log_lifetime, options)?;
            let pk = sk.public_key().to_bytes();
            let cache = sk.cache_to_bytes();
            drop(sk);
            Ok((pk, cache))
        })?;
        Ok((PyBytes::new(py, &pk), PyBytes::new(py, &cache)))
    }

    /// Generates a leanVRF public key and tree cache on the GPU for inclusive slots `[first, last]`.
    ///
    /// Optional keyword-only arguments:
    /// - `on_progress(done, total)`: called on the calling thread between GPU batches.
    /// - `cancel`: a `threading.Event` (or any object with `.is_set() -> bool`) checked between
    ///   GPU batches, raising `KeygenCancelledError`. `Ctrl-C` (`SIGINT`) is also checked between
    ///   batches when called from the main thread.
    ///
    /// Pass `0, 2**32 - 1` for the full tree. Returns `(public_key, cache)` bytes suitable for
    /// `eth_xmss_vrf.VrfSecretKey.from_cache_bytes`. Never reuse one seed with two slot ranges.
    /// Fails with `ValueError` if `seed` is not 32 bytes or `first > last`.
    #[pyo3(signature = (seed, first, last, *, on_progress = None, cancel = None))]
    #[allow(clippy::needless_pass_by_value)]
    fn vrf_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let seed = ZeroizingSeed(fixed::<SEED_LEN>(seed, "seed")?);
        if first > last {
            return Err(api_error(&Error::InvalidVrfRange { first, last }));
        }
        let gpu = Arc::clone(&self.inner);
        let (pk, cache) = run_gpu_keygen(py, on_progress.as_ref(), cancel.as_ref(), |options| {
            let sk = vrf::SecretKey::from_seed_gpu_with_options(
                &gpu,
                &seed.0,
                first..=last,
                options,
            )?;
            let pk = sk.public_key().to_bytes();
            let cache = sk.cache_to_bytes();
            drop(sk);
            Ok((pk, cache))
        })?;
        Ok((PyBytes::new(py, &pk), PyBytes::new(py, &cache)))
    }

    fn __repr__(&self) -> String {
        format!(
            "GpuKeygen(adapter={:?}, backend={:?})",
            self.inner.adapter_name(),
            self.inner.backend_name()
        )
    }
}

fn pep440_version(version: &str) -> String {
    let Some((release, pre)) = version.split_once('-') else {
        return version.to_owned();
    };
    let (stage, number) = pre.split_once('.').unwrap_or((pre, "0"));
    let stage = match stage {
        "alpha" => "a",
        "beta" => "b",
        other => other,
    };
    format!("{release}{stage}{number}")
}

#[pymodule]
fn eth_xmss_vrf_gpu(py: Python<'_>, module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add("__version__", pep440_version(env!("CARGO_PKG_VERSION")))?;
    module.add("SEED_LEN", SEED_LEN)?;
    module.add("XMSS_PUBLIC_KEY_LEN", xmss::PUBLIC_KEY_LEN)?;
    module.add("XMSS_LOG_LIFETIME", xmss::LOG_LIFETIME)?;
    module.add("VRF_PUBLIC_KEY_LEN", vrf::PUBLIC_KEY_LEN)?;
    module.add("VRF_TREE_DEPTH", vrf::TREE_DEPTH)?;
    module.add("EthXmssVrfGpuError", py.get_type::<EthXmssVrfGpuError>())?;
    module.add("KeygenCancelledError", py.get_type::<KeygenCancelledError>())?;
    module.add_class::<PyGpuKeygen>()?;
    module.add(
        "__all__",
        [
            "__version__",
            "SEED_LEN",
            "XMSS_PUBLIC_KEY_LEN",
            "XMSS_LOG_LIFETIME",
            "VRF_PUBLIC_KEY_LEN",
            "VRF_TREE_DEPTH",
            "EthXmssVrfGpuError",
            "KeygenCancelledError",
            "GpuKeygen",
        ],
    )?;
    Ok(())
}

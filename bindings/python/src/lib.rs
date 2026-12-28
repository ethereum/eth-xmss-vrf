//! Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.

use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind};

use ::eth_xmss_vrf::{CancelToken, Error, KeygenOptions, SEED_LEN, Seed, vrf, xmss};
use pyo3::create_exception;
use pyo3::exceptions::{
    PyAttributeError, PyException, PyOverflowError, PyTypeError, PyValueError,
};
use pyo3::intern;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyBytes, PyInt, PyType};
use pyo3::{PyTypeInfo, wrap_pyfunction};
use zeroize::Zeroize;

create_exception!(
    eth_xmss_vrf,
    EthXmssVrfError,
    PyException,
    "Unexpected native error from eth-xmss-vrf."
);

create_exception!(
    eth_xmss_vrf,
    KeygenCancelledError,
    EthXmssVrfError,
    "Key generation was cancelled."
);

/// Stack seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        Zeroize::zeroize(&mut self.0);
    }
}

fn api_error(error: Error) -> PyErr {
    match error {
        Error::InvalidLength { .. }
        | Error::InvalidLogLifetime { .. }
        | Error::InvalidVrfRange { .. }
        | Error::InvalidCache
        | Error::InvalidLeafIndex { .. }
        | Error::InvalidVrfSlot { .. } => PyValueError::new_err(error.to_string()),
        Error::Cancelled => KeygenCancelledError::new_err(error.to_string()),
        _ => EthXmssVrfError::new_err(error.to_string()),
    }
}

/// Runs `work` without the GIL, and reports a Rust panic as an `EthXmssVrfError`.
fn native<T: Send>(py: Python<'_>, work: impl FnOnce() -> T + Send) -> PyResult<T> {
    py.detach(|| catch_unwind(AssertUnwindSafe(work)))
        .map_err(|panic| {
            let reason = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("");
            EthXmssVrfError::new_err(format!("eth-xmss-vrf panicked: {reason}"))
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

fn parse_threads(threads: Option<&Bound<'_, PyAny>>) -> PyResult<Option<NonZeroUsize>> {
    let Some(obj) = threads else {
        return Ok(None);
    };
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "threads must be a positive integer or None, not bool",
        ));
    }
    let idx = if obj.is_instance_of::<PyInt>() {
        obj.clone()
    } else {
        let coerced = obj.py().import("operator")?.getattr("index")?.call1((obj,))?;
        if coerced.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(
                "threads must be a positive integer or None, not bool",
            ));
        }
        coerced
    };
    if let Ok(n) = idx.extract::<usize>() {
        return NonZeroUsize::new(n)
            .map(Some)
            .ok_or_else(|| PyValueError::new_err("threads must be at least 1, got 0"));
    }
    // Use base `int.__lt__` so `int` subclasses overriding `__lt__` cannot hijack sign checks.
    let is_negative = PyInt::type_object(idx.py())
        .getattr("__lt__")?
        .call1((&idx, 0))?
        .is_truthy()?;
    if is_negative {
        Err(PyValueError::new_err("threads must be at least 1"))
    } else {
        Err(PyOverflowError::new_err(format!(
            "threads exceeds maximum supported value ({})",
            usize::MAX
        )))
    }
}

fn parse_on_progress(on_progress: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Py<PyAny>>> {
    let Some(cb) = on_progress else {
        return Ok(None);
    };
    if !cb.is_callable() {
        return Err(PyTypeError::new_err(
            "on_progress must be callable or None",
        ));
    }
    Ok(Some(cb.clone().unbind()))
}

fn parse_cancel(cancel: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Py<PyAny>>> {
    let Some(ev) = cancel else {
        return Ok(None);
    };
    match ev.getattr(intern!(ev.py(), "is_set")) {
        Ok(is_set) if is_set.is_callable() => Ok(Some(ev.clone().unbind())),
        Ok(_) => Err(PyTypeError::new_err(
            "cancel must expose a callable is_set() method or be None",
        )),
        Err(err) if err.is_instance_of::<PyAttributeError>(ev.py()) => Err(PyTypeError::new_err(
            "cancel must expose a callable is_set() method or be None",
        )),
        Err(err) => Err(err),
    }
}

fn is_cancel_set(py: Python<'_>, cancel: Option<&Py<PyAny>>) -> PyResult<bool> {
    let Some(ev) = cancel else {
        return Ok(false);
    };
    ev.bind(py).call_method0(intern!(py, "is_set"))?.is_truthy()
}

/// Runs key generation without holding the GIL, periodically re-attaching on the calling thread
/// to check Python signals (`SIGINT`), poll `cancel.is_set()`, and invoke `on_progress(done, total)`.
///
/// On the first `PyErr` or cancellation, the internal [`CancelToken`] is flipped and all Rust
/// worker threads are joined while detached from the GIL before returning the preserved error.
fn run_keygen<T, F>(
    py: Python<'_>,
    threads: Option<NonZeroUsize>,
    on_progress: Option<Py<PyAny>>,
    cancel: Option<Py<PyAny>>,
    work: F,
) -> PyResult<T>
where
    T: Send,
    F: FnOnce(KeygenOptions<'_>) -> Result<T, Error> + Send,
{
    py.check_signals()?;
    if is_cancel_set(py, cancel.as_ref())? {
        return Err(KeygenCancelledError::new_err("key generation was cancelled"));
    }

    let token = CancelToken::new();
    let mut py_err: Option<PyErr> = None;

    let result = native(py, || {
        let mut options = KeygenOptions::new().with_cancel(token.clone());
        if let Some(threads) = threads {
            options = options.with_threads(threads);
        }
        let token_cb = token.clone();
        let on_progress_ref = on_progress.as_ref();
        let cancel_ref = cancel.as_ref();
        let py_err_ref = &mut py_err;
        options = options.with_progress(move |done, total| {
            if py_err_ref.is_some() {
                return;
            }
            let cancelled = Python::attach(|py| {
                let tick = (|| -> PyResult<()> {
                    py.check_signals()?;
                    if is_cancel_set(py, cancel_ref)? {
                        return Err(KeygenCancelledError::new_err(
                            "key generation was cancelled",
                        ));
                    }
                    if let Some(cb) = on_progress_ref {
                        cb.bind(py).call1((done, total))?;
                        py.check_signals()?;
                        if is_cancel_set(py, cancel_ref)? {
                            return Err(KeygenCancelledError::new_err(
                                "key generation was cancelled",
                            ));
                        }
                    }
                    Ok(())
                })();
                if let Err(err) = tick {
                    *py_err_ref = Some(err);
                    true
                } else {
                    false
                }
            });
            if cancelled {
                token_cb.cancel();
            }
        });
        work(options)
    });

    if let Some(err) = py_err {
        return Err(err);
    }
    result?.map_err(api_error)
}

/// A stateful leanXMSS secret key.
///
/// Never sign two different messages at the same leaf index.
#[pyclass(name = "XmssSecretKey", frozen, module = "eth_xmss_vrf")]
struct PyXmssSecretKey {
    inner: xmss::SecretKey,
}

#[pymethods]
impl PyXmssSecretKey {
    /// Derives a key with leaf indices `[0, 2^log_lifetime - 1]` (pass `32` for the full tree).
    ///
    /// Optional keyword-only arguments:
    /// - `threads` (`>= 1`): cap CPU worker threads (`None` uses system parallelism). Avoid setting
    ///   this above the number of logical CPUs (`os.cpu_count()`); extra threads add per-thread
    ///   buffer memory (roughly 10 MiB each) without helping throughput.
    /// - `on_progress(done, total)`: called on the calling thread with cumulative progress.
    /// - `cancel`: a `threading.Event` (or any object with `.is_set() -> bool`) to cancel keygen,
    ///   raising `KeygenCancelledError`. `Ctrl-C` (`SIGINT`) interrupts keygen only when `from_seed`
    ///   is called from the main thread (regardless of `threads`); calls from other threads (for
    ///   example, in a `ThreadPoolExecutor`) need `cancel`.
    ///
    /// Never reuse one seed with two lifetimes. Fails if `log_lifetime > 32`.
    #[classmethod]
    #[pyo3(signature = (seed, log_lifetime, *, threads = None, on_progress = None, cancel = None))]
    fn from_seed(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        log_lifetime: u32,
        threads: Option<&Bound<'_, PyAny>>,
        on_progress: Option<&Bound<'_, PyAny>>,
        cancel: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let threads = parse_threads(threads)?;
        let on_progress = parse_on_progress(on_progress)?;
        let cancel = parse_cancel(cancel)?;
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        if log_lifetime > xmss::LOG_LIFETIME as u32 {
            return Err(api_error(Error::InvalidLogLifetime { log_lifetime }));
        }
        Ok(Self {
            inner: run_keygen(py, threads, on_progress, cancel, |options| {
                xmss::SecretKey::from_seed_with_options(&seed.0, log_lifetime, options)
            })?,
        })
    }

    /// Loads a key from its 32-byte seed, authentic 40-byte public key, and tree cache.
    #[classmethod]
    fn from_cache_bytes(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        public_key: &[u8],
        cache: &[u8],
    ) -> PyResult<Self> {
        let public_key = xmss::PublicKey::from_bytes(public_key).map_err(api_error)?;
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || {
                xmss::SecretKey::from_cache_bytes(&seed.0, &public_key, cache)
            })?
            .map_err(api_error)?,
        })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let mut seed = self.inner.to_bytes();
        let bytes = PyBytes::new(py, &seed);
        Zeroize::zeroize(&mut seed);
        bytes
    }

    /// Returns the key's tree cache (no secret material) for `from_cache_bytes`.
    fn cache_to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.cache_to_bytes())
    }

    /// The 40-byte public key.
    #[getter]
    fn public_key<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.public_key().to_bytes())
    }

    /// Inclusive `(first, last)` leaf index range the key signs at.
    #[getter]
    fn leaf_indices(&self) -> (xmss::LeafIndex, xmss::LeafIndex) {
        self.inner.leaf_indices().into_inner()
    }

    /// Signs a 40-byte message at `leaf_index`, returning a 2264-byte signature.
    fn sign<'py>(
        &self,
        py: Python<'py>,
        message: &[u8],
        leaf_index: xmss::LeafIndex,
    ) -> PyResult<Bound<'py, PyBytes>> {
        let msg: xmss::Message = fixed(message, "message")?;
        let sig = native(py, || self.inner.sign(&msg, leaf_index))?.map_err(api_error)?;
        Ok(PyBytes::new(py, &sig.to_bytes()))
    }

    fn __repr__(&self) -> String {
        let pk = self.inner.public_key().to_bytes();
        let (first, last) = self.inner.leaf_indices().into_inner();
        format!(
            "XmssSecretKey(public_key=0x{:02x}{:02x}{:02x}{:02x}..., leaf_indices=({first}, {last}))",
            pk[0], pk[1], pk[2], pk[3]
        )
    }
}

/// Returns `True` if `signature` is a valid leanXMSS signature of `message` under `public_key`.
///
/// Raises `ValueError` if any input has the wrong byte length.
#[pyfunction]
fn xmss_verify(
    py: Python<'_>,
    public_key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> PyResult<bool> {
    let public_key = xmss::PublicKey::from_bytes(public_key).map_err(api_error)?;
    let message: xmss::Message = fixed(message, "message")?;
    let signature = xmss::Signature::from_bytes(signature).map_err(api_error)?;
    match native(py, move || proved::xmss::verify(&public_key, &message, &signature))? {
        Ok(()) => Ok(true),
        Err(Error::VerificationFailed { .. }) => Ok(false),
        Err(error) => Err(api_error(error)),
    }
}

/// A leanVRF secret key over a range of slots (the whole tree unless pruned).
#[pyclass(name = "VrfSecretKey", frozen, module = "eth_xmss_vrf")]
struct PyVrfSecretKey {
    inner: vrf::SecretKey,
}

#[pymethods]
impl PyVrfSecretKey {
    /// Derives a VRF key over inclusive slots `[first, last]` (pass `0, 2**32 - 1` for the full
    /// tree).
    ///
    /// Optional keyword-only arguments:
    /// - `threads` (`>= 1`): cap CPU worker threads (`None` uses system parallelism). Avoid setting
    ///   this above the number of logical CPUs (`os.cpu_count()`); extra threads add per-thread
    ///   buffer memory (roughly 10 MiB each) without helping throughput.
    /// - `on_progress(done, total)`: called on the calling thread with cumulative progress.
    /// - `cancel`: a `threading.Event` (or any object with `.is_set() -> bool`) to cancel keygen,
    ///   raising `KeygenCancelledError`. `Ctrl-C` (`SIGINT`) interrupts keygen only when `from_seed`
    ///   is called from the main thread (regardless of `threads`); calls from other threads (for
    ///   example, in a `ThreadPoolExecutor`) need `cancel`.
    ///
    /// Never reuse one seed with two slot ranges. Fails if `first > last`.
    #[classmethod]
    #[pyo3(signature = (seed, first, last, *, threads = None, on_progress = None, cancel = None))]
    #[allow(clippy::too_many_arguments)]
    fn from_seed(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
        threads: Option<&Bound<'_, PyAny>>,
        on_progress: Option<&Bound<'_, PyAny>>,
        cancel: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let threads = parse_threads(threads)?;
        let on_progress = parse_on_progress(on_progress)?;
        let cancel = parse_cancel(cancel)?;
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        if first > last {
            return Err(api_error(Error::InvalidVrfRange { first, last }));
        }
        Ok(Self {
            inner: run_keygen(py, threads, on_progress, cancel, |options| {
                vrf::SecretKey::from_seed_with_options(&seed.0, first..=last, options)
            })?,
        })
    }

    /// Loads a VRF key from its 32-byte seed, authentic 40-byte public key (root), and cache.
    #[classmethod]
    fn from_cache_bytes(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        public_key: &[u8],
        cache: &[u8],
    ) -> PyResult<Self> {
        let public_key = vrf::PublicKey::from_bytes(public_key).map_err(api_error)?;
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || {
                vrf::SecretKey::from_cache_bytes(&seed.0, &public_key, cache)
            })?
            .map_err(api_error)?,
        })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let mut seed = self.inner.to_bytes();
        let bytes = PyBytes::new(py, &seed);
        Zeroize::zeroize(&mut seed);
        bytes
    }

    /// Returns the key's cache (no secret material) for `from_cache_bytes`.
    fn cache_to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.cache_to_bytes())
    }

    /// The 40-byte VRF public key (Merkle root).
    #[getter]
    fn public_key<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.public_key().to_bytes())
    }

    /// Inclusive `(first, last)` slot range covered by this key.
    #[getter]
    fn slots(&self) -> (vrf::Slot, vrf::Slot) {
        self.inner.slots().into_inner()
    }

    /// Produces a 1320-byte VRF proof for `slot` (40-byte output followed by 32 siblings).
    fn prove<'py>(&self, py: Python<'py>, slot: vrf::Slot) -> PyResult<Bound<'py, PyBytes>> {
        let proof = native(py, || self.inner.prove(slot))?.map_err(api_error)?;
        Ok(PyBytes::new(py, &proof.to_bytes()))
    }

    fn __repr__(&self) -> String {
        let pk = self.inner.public_key().to_bytes();
        let (first, last) = self.inner.slots().into_inner();
        format!(
            "VrfSecretKey(public_key=0x{:02x}{:02x}{:02x}{:02x}..., slots=({first}, {last}))",
            pk[0], pk[1], pk[2], pk[3]
        )
    }
}

/// Returns `True` if `proof` opens `slot` under `public_key`.
///
/// The 40-byte VRF output is `proof[:40]`. Raises `ValueError` if any input has the wrong length.
#[pyfunction]
fn vrf_verify(py: Python<'_>, public_key: &[u8], slot: u64, proof: &[u8]) -> PyResult<bool> {
    let public_key = vrf::PublicKey::from_bytes(public_key).map_err(api_error)?;
    let proof = vrf::Proof::from_bytes(proof).map_err(api_error)?;
    match native(py, move || proved::vrf::verify(&public_key, slot, &proof))? {
        Ok(_) => Ok(true),
        Err(Error::VrfVerificationFailed { .. }) => Ok(false),
        Err(error) => Err(api_error(error)),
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
fn eth_xmss_vrf(py: Python<'_>, module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add(
        "__all__",
        [
            "__version__",
            "SEED_LEN",
            "XMSS_PUBLIC_KEY_LEN",
            "XMSS_MESSAGE_LEN",
            "XMSS_SIGNATURE_LEN",
            "XMSS_LOG_LIFETIME",
            "VRF_PUBLIC_KEY_LEN",
            "VRF_OUTPUT_LEN",
            "VRF_PROOF_LEN",
            "VRF_TREE_DEPTH",
            "EthXmssVrfError",
            "KeygenCancelledError",
            "XmssSecretKey",
            "xmss_verify",
            "VrfSecretKey",
            "vrf_verify",
        ],
    )?;
    module.add("__version__", pep440_version(env!("CARGO_PKG_VERSION")))?;
    module.add("SEED_LEN", SEED_LEN)?;
    module.add("XMSS_PUBLIC_KEY_LEN", xmss::PUBLIC_KEY_LEN)?;
    module.add("XMSS_MESSAGE_LEN", xmss::MESSAGE_LEN)?;
    module.add("XMSS_SIGNATURE_LEN", xmss::SIGNATURE_LEN)?;
    module.add("XMSS_LOG_LIFETIME", xmss::LOG_LIFETIME)?;
    module.add("VRF_PUBLIC_KEY_LEN", vrf::PUBLIC_KEY_LEN)?;
    module.add("VRF_OUTPUT_LEN", vrf::OUTPUT_LEN)?;
    module.add("VRF_PROOF_LEN", vrf::PROOF_LEN)?;
    module.add("VRF_TREE_DEPTH", vrf::TREE_DEPTH)?;
    module.add("EthXmssVrfError", py.get_type::<EthXmssVrfError>())?;
    module.add("KeygenCancelledError", py.get_type::<KeygenCancelledError>())?;
    module.add_class::<PyXmssSecretKey>()?;
    module.add_function(wrap_pyfunction!(xmss_verify, module)?)?;
    module.add_class::<PyVrfSecretKey>()?;
    module.add_function(wrap_pyfunction!(vrf_verify, module)?)?;
    Ok(())
}

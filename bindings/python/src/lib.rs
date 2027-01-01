//! Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.

use std::num::NonZeroUsize;

use ::eth_xmss_vrf::{vrf, xmss};
use pyo3::PyTypeInfo;
use pyo3::create_exception;
use pyo3::exceptions::{PyException, PyOverflowError, PyTypeError, PyValueError};
use pyo3::intern;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyBytes, PyInt, PyType};
use pyo3::wrap_pyfunction;
use python_common::{Binding, CancelHandle, ProgressCallback, fixed, seed_bytes};
use zeroize::Zeroizing;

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

struct Cpu;

impl Binding for Cpu {
    type NativeError = EthXmssVrfError;
    type Cancelled = KeygenCancelledError;
    const PACKAGE: &'static str = "eth-xmss-vrf";
}

/// Positive CPU thread count (`>= 1`), rejecting `bool` even though `bool` subclasses `int`, and
/// distinguishing negative values (`ValueError`) from `> usize::MAX` (`OverflowError`).
struct ThreadCount(NonZeroUsize);

impl<'a, 'py> FromPyObject<'a, 'py> for ThreadCount {
    type Error = PyErr;

    fn extract(obj: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        let py = obj.py();
        if obj.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err(
                "threads must be a positive integer or None, not bool",
            ));
        }
        let idx = if obj.is_instance_of::<PyInt>() {
            obj.to_owned()
        } else {
            py.import(intern!(py, "operator"))?
                .getattr(intern!(py, "index"))?
                .call1((obj,))?
        };
        if let Ok(n) = idx.extract::<usize>() {
            return NonZeroUsize::new(n)
                .map(Self)
                .ok_or_else(|| PyValueError::new_err("threads must be at least 1, got 0"));
        }
        // Negative `int`s (including huge negative values) -> ValueError; > usize::MAX -> OverflowError.
        if idx.extract::<isize>().is_ok()
            || PyInt::type_object(py)
                .getattr(intern!(py, "__lt__"))?
                .call1((&idx, 0))?
                .is_truthy()?
        {
            return Err(PyValueError::new_err("threads must be at least 1"));
        }
        Err(PyOverflowError::new_err(format!(
            "threads exceeds maximum supported value ({})",
            usize::MAX
        )))
    }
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
        threads: Option<ThreadCount>,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<Self> {
        Cpu::keygen(
            py,
            seed,
            threads.map(|n| n.0),
            on_progress,
            cancel,
            |seed, options| xmss::SecretKey::from_seed_with_options(seed, log_lifetime, options),
        )
        .map(|inner| Self { inner })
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
        let public_key = xmss::PublicKey::from_bytes(public_key).map_err(Cpu::api_error)?;
        let seed = seed_bytes(seed)?;
        Cpu::native(py, move || {
            xmss::SecretKey::from_cache_bytes(&seed, &public_key, cache)
        })
        .map(|inner| Self { inner })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let seed = Zeroizing::new(self.inner.to_bytes());
        PyBytes::new(py, &*seed)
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

    /// Pre-computes and caches the `2^13` bottom subtree containing `leaf_index` in memory.
    ///
    /// Optional: `sign` populates the cache lazily if this is never called. Call ahead of startup
    /// or before crossing a `2^13` leaf boundary to move the subtree build off the signing path.
    /// No-op if the subtree is already cached; raises `ValueError` if `leaf_index` is outside the
    /// key's range.
    fn prepare_subtree(&self, py: Python<'_>, leaf_index: xmss::LeafIndex) -> PyResult<()> {
        Cpu::native(py, || self.inner.prepare_subtree(leaf_index))
    }

    /// Signs a 40-byte message at `leaf_index`, returning a 2264-byte signature.
    fn sign<'py>(
        &self,
        py: Python<'py>,
        message: &[u8],
        leaf_index: xmss::LeafIndex,
    ) -> PyResult<Bound<'py, PyBytes>> {
        let msg = fixed(message, "message")?;
        let sig = Cpu::native(py, || self.inner.sign(msg, leaf_index))?;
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
    let public_key = fixed(public_key, "public_key")?;
    let message = fixed(message, "message")?;
    let signature = fixed(signature, "signature")?;
    Cpu::native(py, || {
        Ok(proved::xmss::verify_bytes(public_key, message, signature))
    })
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
        threads: Option<ThreadCount>,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<Self> {
        Cpu::keygen(
            py,
            seed,
            threads.map(|n| n.0),
            on_progress,
            cancel,
            |seed, options| vrf::SecretKey::from_seed_with_options(seed, first..=last, options),
        )
        .map(|inner| Self { inner })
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
        let public_key = vrf::PublicKey::from_bytes(public_key).map_err(Cpu::api_error)?;
        let seed = seed_bytes(seed)?;
        Cpu::native(py, move || {
            vrf::SecretKey::from_cache_bytes(&seed, &public_key, cache)
        })
        .map(|inner| Self { inner })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let seed = Zeroizing::new(self.inner.to_bytes());
        PyBytes::new(py, &*seed)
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
        let proof = Cpu::native(py, || self.inner.prove(slot))?;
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
    let public_key = fixed(public_key, "public_key")?;
    let proof = fixed(proof, "proof")?;
    Cpu::native(py, || {
        Ok(proved::vrf::verify_bytes(public_key, slot, proof))
    })
}

#[pymodule]
fn eth_xmss_vrf(module: &Bound<'_, PyModule>) -> PyResult<()> {
    Cpu::register(module, env!("CARGO_PKG_VERSION"))?;
    module.add("XMSS_MESSAGE_LEN", xmss::MESSAGE_LEN)?;
    module.add("XMSS_SIGNATURE_LEN", xmss::SIGNATURE_LEN)?;
    module.add("VRF_OUTPUT_LEN", vrf::OUTPUT_LEN)?;
    module.add("VRF_PROOF_LEN", vrf::PROOF_LEN)?;
    module.add_class::<PyXmssSecretKey>()?;
    module.add_function(wrap_pyfunction!(xmss_verify, module)?)?;
    module.add_class::<PyVrfSecretKey>()?;
    module.add_function(wrap_pyfunction!(vrf_verify, module)?)?;
    Ok(())
}

//! Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF.

use std::panic::{AssertUnwindSafe, catch_unwind};

use ::eth_xmss_vrf::{Error, SEED_LEN, Seed, vrf, xmss};
use pyo3::create_exception;
use pyo3::exceptions::{PyException, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyType};
use pyo3::wrap_pyfunction;

create_exception!(
    eth_xmss_vrf,
    EthXmssVrfError,
    PyException,
    "Unexpected native error from eth-xmss-vrf."
);

/// Stack/closure seed wiped automatically on drop (including early returns and unwinds).
struct ZeroizingSeed(Seed);

impl Drop for ZeroizingSeed {
    fn drop(&mut self) {
        ::eth_xmss_vrf::internals::wipe(&mut self.0);
    }
}

fn api_error(error: Error) -> PyErr {
    match error {
        Error::InvalidLength { .. }
        | Error::InvalidPruning { .. }
        | Error::InvalidVrfRange { .. }
        | Error::InvalidCache
        | Error::InvalidLeafIndex { .. }
        | Error::InvalidVrfSlot { .. } => PyValueError::new_err(error.to_string()),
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

/// A stateful leanXMSS secret key.
///
/// Never sign two different messages at the same leaf index.
#[pyclass(name = "XmssSecretKey", frozen, module = "eth_xmss_vrf")]
struct PyXmssSecretKey {
    inner: xmss::SecretKey,
}

#[pymethods]
impl PyXmssSecretKey {
    /// Generates a full key from OS randomness. Slow: keep its cache.
    #[classmethod]
    fn generate(_cls: &Bound<'_, PyType>, py: Python<'_>) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, xmss::SecretKey::generate)?,
        })
    }

    /// Generates a pruned key with leaf indices `[0, 2^b - 1]` from OS randomness. Fails if `b > 32`.
    #[classmethod]
    fn generate_pruned(_cls: &Bound<'_, PyType>, py: Python<'_>, b: u32) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, move || xmss::SecretKey::generate_pruned(b))?.map_err(api_error)?,
        })
    }

    /// Derives a full key from its 32-byte seed.
    #[classmethod]
    fn from_seed(_cls: &Bound<'_, PyType>, py: Python<'_>, seed: &[u8]) -> PyResult<Self> {
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || xmss::SecretKey::from_seed(seed.0))?,
        })
    }

    /// Derives a pruned key with leaf indices `[0, 2^b - 1]`. Fails if `b > 32`.
    #[classmethod]
    fn from_seed_pruned(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        b: u32,
    ) -> PyResult<Self> {
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || xmss::SecretKey::from_seed_pruned(seed.0, b))?
                .map_err(api_error)?,
        })
    }

    /// Decodes a full key from its 32-byte seed (alias of `from_seed`).
    #[classmethod]
    fn from_bytes(cls: &Bound<'_, PyType>, py: Python<'_>, data: &[u8]) -> PyResult<Self> {
        Self::from_seed(cls, py, data)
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
                xmss::SecretKey::from_cache_bytes(seed.0, &public_key, cache)
            })?
            .map_err(api_error)?,
        })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let mut seed = self.inner.to_bytes();
        let bytes = PyBytes::new(py, &seed);
        ::eth_xmss_vrf::internals::wipe(&mut seed);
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
    match native(py, move || proved_xmss::verify(&public_key, &message, &signature))? {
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
    /// Generates a full VRF key (`0..=2^32 - 1`) from OS randomness. Slow: keep its cache.
    #[classmethod]
    fn generate(_cls: &Bound<'_, PyType>, py: Python<'_>) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, vrf::SecretKey::generate)?,
        })
    }

    /// Generates a pruned VRF key over inclusive slots `[first, last]` from OS randomness.
    #[classmethod]
    fn generate_pruned(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        first: vrf::Slot,
        last: vrf::Slot,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, move || vrf::SecretKey::generate_pruned(first..=last))?
                .map_err(api_error)?,
        })
    }

    /// Derives a full VRF key from its 32-byte seed.
    #[classmethod]
    fn from_seed(_cls: &Bound<'_, PyType>, py: Python<'_>, seed: &[u8]) -> PyResult<Self> {
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || vrf::SecretKey::from_seed(seed.0))?,
        })
    }

    /// Derives a pruned VRF key over inclusive slots `[first, last]`. Fails if `first > last`.
    #[classmethod]
    fn from_seed_pruned(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
    ) -> PyResult<Self> {
        let seed = ZeroizingSeed(fixed(seed, "seed")?);
        Ok(Self {
            inner: native(py, move || {
                vrf::SecretKey::from_seed_pruned(seed.0, first..=last)
            })?
            .map_err(api_error)?,
        })
    }

    /// Decodes a full VRF key from its 32-byte seed (alias of `from_seed`).
    #[classmethod]
    fn from_bytes(cls: &Bound<'_, PyType>, py: Python<'_>, data: &[u8]) -> PyResult<Self> {
        Self::from_seed(cls, py, data)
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
                vrf::SecretKey::from_cache_bytes(seed.0, &public_key, cache)
            })?
            .map_err(api_error)?,
        })
    }

    /// Returns the 32-byte secret seed.
    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        let mut seed = self.inner.to_bytes();
        let bytes = PyBytes::new(py, &seed);
        ::eth_xmss_vrf::internals::wipe(&mut seed);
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
    match native(py, move || public_key.verify(slot, &proof))? {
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
            "PROTOCOL_VERSION",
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
            "XmssSecretKey",
            "xmss_verify",
            "VrfSecretKey",
            "vrf_verify",
        ],
    )?;
    module.add("__version__", pep440_version(env!("CARGO_PKG_VERSION")))?;
    module.add("PROTOCOL_VERSION", ::eth_xmss_vrf::PROTOCOL_VERSION)?;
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
    module.add_class::<PyXmssSecretKey>()?;
    module.add_function(wrap_pyfunction!(xmss_verify, module)?)?;
    module.add_class::<PyVrfSecretKey>()?;
    module.add_function(wrap_pyfunction!(vrf_verify, module)?)?;
    Ok(())
}

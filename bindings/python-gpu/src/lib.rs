//! GPU-accelerated leanXMSS and leanVRF key generation for Python via WebGPU (`wgpu`).

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use ::eth_xmss_vrf::{Error, GpuKeygen, SEED_LEN, Seed, vrf, xmss};
use pyo3::create_exception;
use pyo3::exceptions::{PyException, PyValueError};
use pyo3::prelude::*;
use pyo3::types::PyBytes;
use zeroize::Zeroize;

create_exception!(
    eth_xmss_vrf_gpu,
    EthXmssVrfGpuError,
    PyException,
    "GPU or unexpected native error from eth-xmss-vrf-gpu."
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

/// Reusable WebGPU (`wgpu`) compute context for leanXMSS and leanVRF key generation.
#[pyclass(name = "GpuKeygen", frozen, module = "eth_xmss_vrf_gpu")]
struct PyGpuKeygen {
    inner: Arc<GpuKeygen>,
}

#[pymethods]
impl PyGpuKeygen {
    /// Initializes a high-performance GPU adapter and compiles the leanXMSS and leanVRF keygen
    /// shaders.
    #[new]
    fn new(py: Python<'_>) -> PyResult<Self> {
        let gpu = native(py, GpuKeygen::new)?.map_err(|e| api_error(&e))?;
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

    /// Generates a leanXMSS public key and tree cache on the GPU for `[0, 2^log_lifetime - 1]`.
    ///
    /// Returns `(public_key, cache)` bytes suitable for `eth_xmss_vrf.XmssSecretKey.from_cache_bytes`.
    /// Never reuse one seed with two lifetimes. Fails with `ValueError` if `seed` is not 32 bytes
    /// or `log_lifetime > 32`.
    fn xmss_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        log_lifetime: u32,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let seed = ZeroizingSeed(fixed::<SEED_LEN>(seed, "seed")?);
        let gpu = Arc::clone(&self.inner);
        let (pk, cache) = native(py, move || {
            let sk = xmss::SecretKey::from_seed_gpu(&gpu, &seed.0, log_lifetime)?;
            let pk = sk.public_key().to_bytes();
            let cache = sk.cache_to_bytes();
            drop(sk);
            Ok::<_, Error>((pk, cache))
        })?
        .map_err(|e| api_error(&e))?;
        Ok((PyBytes::new(py, &pk), PyBytes::new(py, &cache)))
    }

    /// Generates a leanVRF public key and tree cache on the GPU for inclusive slots `[first, last]`.
    ///
    /// Pass `0, 2**32 - 1` for the full tree. Returns `(public_key, cache)` bytes suitable for
    /// `eth_xmss_vrf.VrfSecretKey.from_cache_bytes`. Never reuse one seed with two slot ranges.
    /// Fails with `ValueError` if `seed` is not 32 bytes or `first > last`.
    fn vrf_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let seed = ZeroizingSeed(fixed::<SEED_LEN>(seed, "seed")?);
        let gpu = Arc::clone(&self.inner);
        let (pk, cache) = native(py, move || {
            let sk = vrf::SecretKey::from_seed_gpu(&gpu, &seed.0, first..=last)?;
            let pk = sk.public_key().to_bytes();
            let cache = sk.cache_to_bytes();
            drop(sk);
            Ok::<_, Error>((pk, cache))
        })?
        .map_err(|e| api_error(&e))?;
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
            "GpuKeygen",
        ],
    )?;
    Ok(())
}

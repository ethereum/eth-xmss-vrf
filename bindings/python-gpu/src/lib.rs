//! GPU-accelerated leanXMSS and leanVRF key generation for Python via WebGPU (`wgpu`).

use ::eth_xmss_vrf::{GpuKeygen, vrf, xmss};
use pyo3::create_exception;
use pyo3::exceptions::PyException;
use pyo3::prelude::*;
use pyo3::types::PyBytes;
use python_common::{Binding, CancelHandle, ProgressCallback};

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

struct Gpu;

impl Binding for Gpu {
    type NativeError = EthXmssVrfGpuError;
    type Cancelled = KeygenCancelledError;
    const PACKAGE: &'static str = "eth-xmss-vrf-gpu";
}

/// Reusable WebGPU (`wgpu`) compute context for leanXMSS and leanVRF key generation.
#[pyclass(name = "GpuKeygen", frozen, module = "eth_xmss_vrf_gpu")]
struct PyGpuKeygen {
    inner: GpuKeygen,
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
        Gpu::native(py, || {
            if allow_software {
                GpuKeygen::new_allow_software()
            } else {
                GpuKeygen::new()
            }
        })
        .map(|inner| Self { inner })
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
    fn xmss_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        log_lifetime: u32,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let (pk, cache) = Gpu::keygen(py, seed, None, on_progress, cancel, |seed, options| {
            let sk = xmss::SecretKey::from_seed_gpu_with_options(
                &self.inner,
                seed,
                log_lifetime,
                options,
            )?;
            Ok((sk.public_key().to_bytes(), sk.cache_to_bytes()))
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
    fn vrf_keygen<'py>(
        &self,
        py: Python<'py>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
        on_progress: Option<ProgressCallback>,
        cancel: Option<CancelHandle>,
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let (pk, cache) = Gpu::keygen(py, seed, None, on_progress, cancel, |seed, options| {
            let sk = vrf::SecretKey::from_seed_gpu_with_options(
                &self.inner,
                seed,
                first..=last,
                options,
            )?;
            Ok((sk.public_key().to_bytes(), sk.cache_to_bytes()))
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

#[pymodule]
fn eth_xmss_vrf_gpu(module: &Bound<'_, PyModule>) -> PyResult<()> {
    Gpu::register(module, env!("CARGO_PKG_VERSION"))?;
    module.add_class::<PyGpuKeygen>()
}

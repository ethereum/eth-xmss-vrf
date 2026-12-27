"""GPU-accelerated leanXMSS and leanVRF key generation for eth-xmss-vrf via WebGPU (wgpu)."""

from typing import final

__all__ = [
    "__version__",
    "SEED_LEN",
    "XMSS_PUBLIC_KEY_LEN",
    "XMSS_LOG_LIFETIME",
    "VRF_PUBLIC_KEY_LEN",
    "VRF_TREE_DEPTH",
    "EthXmssVrfGpuError",
    "GpuKeygen",
]

__version__: str
SEED_LEN: int
XMSS_PUBLIC_KEY_LEN: int
XMSS_LOG_LIFETIME: int
VRF_PUBLIC_KEY_LEN: int
VRF_TREE_DEPTH: int

class EthXmssVrfGpuError(Exception):
    """GPU or unexpected native error from eth-xmss-vrf-gpu."""

@final
class GpuKeygen:
    """Reusable WebGPU (wgpu) compute context for leanXMSS and leanVRF key generation."""

    def __init__(self) -> None: ...
    @property
    def adapter_name(self) -> str: ...
    @property
    def backend_name(self) -> str: ...
    def xmss_keygen(self, seed: bytes, log_lifetime: int) -> tuple[bytes, bytes]: ...
    def vrf_keygen(self, seed: bytes, first: int, last: int) -> tuple[bytes, bytes]: ...
    def __repr__(self) -> str: ...

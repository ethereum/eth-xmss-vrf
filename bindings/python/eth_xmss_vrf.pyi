"""Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF."""

from collections.abc import Callable
from typing import Protocol, Self, SupportsIndex, final

__all__ = [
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
]

__version__: str
SEED_LEN: int
XMSS_PUBLIC_KEY_LEN: int
XMSS_MESSAGE_LEN: int
XMSS_SIGNATURE_LEN: int
XMSS_LOG_LIFETIME: int
VRF_PUBLIC_KEY_LEN: int
VRF_OUTPUT_LEN: int
VRF_PROOF_LEN: int
VRF_TREE_DEPTH: int

class EthXmssVrfError(Exception):
    """Unexpected native error from eth-xmss-vrf."""

class KeygenCancelledError(EthXmssVrfError):
    """Key generation was cancelled."""

class _CancelEvent(Protocol):
    def is_set(self) -> bool: ...

@final
class XmssSecretKey:
    """A stateful leanXMSS secret key. Never sign two different messages at the same leaf index."""

    @classmethod
    def from_seed(
        cls,
        seed: bytes,
        log_lifetime: int,
        *,
        threads: SupportsIndex | None = None,
        on_progress: Callable[[int, int], object] | None = None,
        cancel: _CancelEvent | None = None,
    ) -> Self: ...
    @classmethod
    def from_cache_bytes(cls, seed: bytes, public_key: bytes, cache: bytes) -> Self: ...
    def to_bytes(self) -> bytes: ...
    def cache_to_bytes(self) -> bytes: ...
    @property
    def public_key(self) -> bytes: ...
    @property
    def leaf_indices(self) -> tuple[int, int]: ...
    def prepare_subtree(self, leaf_index: int) -> None: ...
    def sign(self, message: bytes, leaf_index: int) -> bytes: ...
    def __repr__(self) -> str: ...

def xmss_verify(public_key: bytes, message: bytes, signature: bytes) -> bool: ...

@final
class VrfSecretKey:
    """A leanVRF secret key over a range of slots (the whole tree unless pruned)."""

    @classmethod
    def from_seed(
        cls,
        seed: bytes,
        first: int,
        last: int,
        *,
        threads: SupportsIndex | None = None,
        on_progress: Callable[[int, int], object] | None = None,
        cancel: _CancelEvent | None = None,
    ) -> Self: ...
    @classmethod
    def from_cache_bytes(cls, seed: bytes, public_key: bytes, cache: bytes) -> Self: ...
    def to_bytes(self) -> bytes: ...
    def cache_to_bytes(self) -> bytes: ...
    @property
    def public_key(self) -> bytes: ...
    @property
    def slots(self) -> tuple[int, int]: ...
    def prove(self, slot: int) -> bytes: ...
    def __repr__(self) -> str: ...

def vrf_verify(public_key: bytes, slot: int, proof: bytes) -> bool: ...

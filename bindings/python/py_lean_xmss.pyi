"""Python bindings for leanXMSS post-quantum signatures."""

from typing import Self, final

__all__ = [
    "__version__",
    "PROTOCOL_VERSION",
    "PUBLIC_KEY_LEN",
    "MESSAGE_LEN",
    "SEED_LEN",
    "SIGNATURE_LEN",
    "LOG_LIFETIME",
    "LeanXmssError",
    "SecretKey",
    "verify",
]

__version__: str
PROTOCOL_VERSION: int
PUBLIC_KEY_LEN: int
MESSAGE_LEN: int
SEED_LEN: int
SIGNATURE_LEN: int
LOG_LIFETIME: int

class LeanXmssError(Exception):
    """Unexpected native error from lean-xmss."""

@final
class SecretKey:
    """A stateful leanXMSS secret key. Never sign two different messages at the same leaf index."""

    @classmethod
    def generate(cls) -> Self: ...
    @classmethod
    def from_seed(cls, seed: bytes) -> Self: ...
    @classmethod
    def from_seed_pruned(cls, seed: bytes, b: int) -> Self: ...
    @classmethod
    def from_bytes(cls, data: bytes) -> Self: ...
    @classmethod
    def from_cache_bytes(cls, seed: bytes, public_key: bytes, cache: bytes) -> Self: ...
    def to_bytes(self) -> bytes: ...
    def cache_to_bytes(self) -> bytes: ...
    @property
    def public_key(self) -> bytes: ...
    @property
    def leaf_indices(self) -> tuple[int, int]: ...
    def sign(self, message: bytes, leaf_index: int) -> bytes: ...
    def __repr__(self) -> str: ...

def verify(public_key: bytes, message: bytes, signature: bytes) -> bool: ...

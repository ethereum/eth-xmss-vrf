"""Live Python differential tests against pinned `ethereum/lean-xmss-specs@v0.2` (`evm/xmss.py`).

Checks unmodified `evm/xmss.py` against both:
1. `eth_xmss_vrf` Python binding (formally verified Linux x86_64/aarch64 assembly on Linux)
2. `eth-xmss-vrf` pure Rust core crate (via `examples/interop_helper.rs`)

Run locally from `bindings/python` after checking out `ethereum/lean-xmss-specs` at the pinned SHA:
    LEAN_XMSS_SPECS_DIR=/path/to/lean-xmss-specs uv run --extra dev pytest -v ../../tests/interop/test_lean_xmss_specs.py
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import importlib.util
import os
import subprocess
import sys
from pathlib import Path
from types import ModuleType

import eth_xmss_vrf as exv
import pytest

INTEROP_DIR = Path(__file__).resolve().parent
if str(INTEROP_DIR) not in sys.path:
    sys.path.insert(0, str(INTEROP_DIR))

from helpers import (  # noqa: E402
    PINNED_EVM_XMSS_PY_SHA256,
    PINNED_LEAN_XMSS_SPECS_REV,
    PINNED_LEAN_XMSS_SPECS_TAG,
    PureRustHelper,
    assert_python_uses_proved_asm_on_linux,
    lake_manifest_leanxmss_rev,
    xmss_negative_cases,
)

SPEC_SEED = bytes(0x80 + i for i in range(32))
SEED_A = bytes(range(32))
SEED_B = bytes((0x5A ^ (i * 11)) & 0xFF for i in range(32))

# Deterministic message nonces per `(log_lifetime, seed_idx, leaf)` whose WOTS+C randomizer
# grinding converges in 24..1973 trials (just like `formal/Tests/Spec.lean`'s `smallMessage`),
# keeping unmodified pure-Python `evm/xmss.py` signing fast while still exercising multi-step
# randomizer increments.
_MESSAGE_NONCES: dict[tuple[int, int, int], int] = {
    (0, 0, 0): 23,
    (0, 1, 0): 53,
    (0, 2, 0): 30,
    (1, 0, 0): 85,
    (1, 0, 1): 84,
    (1, 1, 0): 87,
    (1, 1, 1): 14,
    (1, 2, 0): 52,
    (1, 2, 1): 13,
    (2, 0, 0): 110,
    (2, 0, 1): 10,
    (2, 0, 3): 3,
    (2, 1, 0): 40,
    (2, 1, 1): 11,
    (2, 1, 3): 31,
    (2, 2, 0): 5,
    (2, 2, 1): 74,
    (2, 2, 3): 10,
    (10, 0, 0): 62,
    (10, 0, 511): 8,
    (10, 0, 1023): 3,
    (10, 1, 0): 15,
    (10, 1, 511): 31,
    (10, 1, 1023): 69,
    (11, 0, 0): 63,
    (11, 0, 1023): 51,
    (11, 0, 2047): 81,
    (11, 1, 0): 0,
    (11, 1, 1023): 25,
    (11, 1, 2047): 72,
}


def _resolve_specs_dir() -> Path:
    raw = os.environ.get("LEAN_XMSS_SPECS_DIR")
    if not raw:
        pytest.fail(
            "LEAN_XMSS_SPECS_DIR is not set. Check out ethereum/lean-xmss-specs at "
            f"{PINNED_LEAN_XMSS_SPECS_TAG} ({PINNED_LEAN_XMSS_SPECS_REV}) and pass "
            "LEAN_XMSS_SPECS_DIR=/path/to/lean-xmss-specs."
        )
    specs_dir = Path(raw).resolve()
    xmss_py = specs_dir / "evm" / "xmss.py"
    if not xmss_py.is_file():
        pytest.fail(f"expected reference signer at {xmss_py}, but file does not exist")
    return specs_dir


def _load_spec_module(xmss_py: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location("lean_xmss_specs_evm_xmss", xmss_py)
    assert spec is not None and spec.loader is not None, f"cannot load {xmss_py}"
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _message_for(log_lifetime: int, seed_idx: int, leaf: int) -> bytes:
    nonce = _MESSAGE_NONCES[(log_lifetime, seed_idx, leaf)]
    return (
        bytes(range(32))
        + log_lifetime.to_bytes(2, "big")
        + leaf.to_bytes(2, "big")
        + nonce.to_bytes(4, "big")
    )


def _leaves_for(log_lifetime: int) -> list[int]:
    last = (1 << log_lifetime) - 1
    return sorted({0, last // 2, last})


def _spec_keygen_and_sign_worker(
    args: tuple[str, bytes, int, list[tuple[int, bytes]]],
) -> tuple[bytes, int, list[tuple[int, bytes]], bytes, list[bytes]]:
    """Top-level worker running unmodified `evm/xmss.py` keygen + sign in a subprocess."""
    xmss_py_str, seed, log_lifetime, leaf_messages = args
    spec_mod = _load_spec_module(Path(xmss_py_str))
    last = (1 << log_lifetime) - 1
    spec_pk, spec_sk = spec_mod.keygen_range(seed, 0, last)
    spec_sigs = [spec_mod.sign(spec_sk, leaf, msg) for leaf, msg in leaf_messages]
    for sig in spec_sigs:
        assert sig is not None, f"evm/xmss.py failed to sign at b={log_lifetime}"
    return seed, log_lifetime, leaf_messages, spec_pk, spec_sigs


def _verify_differential_case(
    spec_mod: ModuleType,
    rust_helper: PureRustHelper,
    seed: bytes,
    log_lifetime: int,
    leaf_messages: list[tuple[int, bytes]],
    spec_pk: bytes,
    spec_sigs: list[bytes],
    *,
    check_negatives: bool,
) -> None:
    py_sk = exv.XmssSecretKey.from_seed(seed, log_lifetime)
    py_pk = py_sk.public_key
    rust_pk, rust_sigs = rust_helper.xmss_sign_many(seed, log_lifetime, leaf_messages)

    assert py_pk == rust_pk, (
        f"[local regression] b={log_lifetime} seed={seed[:4].hex()}: "
        f"Python pk != Rust pk"
    )
    assert py_pk == spec_pk, (
        f"b={log_lifetime} seed={seed[:4].hex()}: "
        f"eth-xmss-vrf pk ({py_pk.hex()}) != evm/xmss.py pk ({spec_pk.hex()})"
    )

    for (leaf, message), spec_sig, rust_sig in zip(
        leaf_messages, spec_sigs, rust_sigs, strict=True
    ):
        py_sig = py_sk.sign(message, leaf)
        assert py_sig == rust_sig, (
            f"[local regression] b={log_lifetime} leaf={leaf}: Python sig != Rust sig"
        )
        assert py_sig == spec_sig, (
            f"b={log_lifetime} leaf={leaf} seed={seed[:4].hex()}: "
            f"eth-xmss-vrf signature bytes differ from evm/xmss.py"
        )

        # Verify evm/xmss.py signature in eth_xmss_vrf (proved Linux asm) AND pure Rust.
        assert exv.xmss_verify(spec_pk, message, spec_sig) is True, (
            f"eth_xmss_vrf (Python/proved asm) rejected evm/xmss.py sig (b={log_lifetime}, leaf={leaf})"
        )
        assert rust_helper.xmss_verify(spec_pk, message, spec_sig) is True, (
            f"eth-xmss-vrf (pure Rust) rejected evm/xmss.py sig (b={log_lifetime}, leaf={leaf})"
        )

        # Verify eth_xmss_vrf signature in evm/xmss.py.
        assert spec_mod.verify(py_pk, message, py_sig) is True, (
            f"evm/xmss.py rejected eth_xmss_vrf sig (b={log_lifetime}, leaf={leaf})"
        )

    if check_negatives:
        _, sample_msg = leaf_messages[-1]
        sample_sig = spec_sigs[-1]
        for label, bad_pk, bad_msg, bad_sig in xmss_negative_cases(spec_pk, sample_msg, sample_sig):
            assert spec_mod.verify(bad_pk, bad_msg, bad_sig) is False, (
                f"evm/xmss.py accepted mutated case '{label}' (b={log_lifetime})"
            )
            assert exv.xmss_verify(bad_pk, bad_msg, bad_sig) is False, (
                f"eth_xmss_vrf (Python/proved asm) accepted mutated case '{label}' (b={log_lifetime})"
            )
            assert rust_helper.xmss_verify(bad_pk, bad_msg, bad_sig) is False, (
                f"eth-xmss-vrf (pure Rust) accepted mutated case '{label}' (b={log_lifetime})"
            )


@pytest.fixture(scope="session")
def specs_dir() -> Path:
    return _resolve_specs_dir()


@pytest.fixture(scope="session")
def spec_mod(specs_dir: Path) -> ModuleType:
    return _load_spec_module(specs_dir / "evm" / "xmss.py")


def test_pinned_spec_commit_matches_lake_manifest(specs_dir: Path) -> None:
    manifest_rev = lake_manifest_leanxmss_rev()
    assert PINNED_LEAN_XMSS_SPECS_REV == manifest_rev, (
        f"helpers.py PINNED_LEAN_XMSS_SPECS_REV ({PINNED_LEAN_XMSS_SPECS_REV}) does not match "
        f"formal/lake-manifest.json leanxmss rev ({manifest_rev})"
    )

    if os.environ.get("ALLOW_UNPINNED_SPEC") == "1":
        return

    xmss_py = specs_dir / "evm" / "xmss.py"
    actual_sha256 = hashlib.sha256(xmss_py.read_bytes()).hexdigest()
    assert actual_sha256 == PINNED_EVM_XMSS_PY_SHA256, (
        f"[lean-xmss-specs version drift] {xmss_py} SHA-256 is {actual_sha256}, expected "
        f"{PINNED_EVM_XMSS_PY_SHA256} from {PINNED_LEAN_XMSS_SPECS_TAG} "
        f"({PINNED_LEAN_XMSS_SPECS_REV}). Check out the pinned commit or set "
        f"ALLOW_UNPINNED_SPEC=1."
    )

    if (specs_dir / ".git").exists():
        head = subprocess.check_output(
            ["git", "-C", str(specs_dir), "rev-parse", "HEAD"],
            text=True,
        ).strip()
        assert head == PINNED_LEAN_XMSS_SPECS_REV, (
            f"[lean-xmss-specs version drift] {specs_dir} is at {head}, expected pinned "
            f"{PINNED_LEAN_XMSS_SPECS_TAG} ({PINNED_LEAN_XMSS_SPECS_REV}). "
            f"Check out the pinned commit or set ALLOW_UNPINNED_SPEC=1."
        )


def test_python_binding_links_proved_asm_on_linux() -> None:
    assert_python_uses_proved_asm_on_linux()


def test_live_differential_small_heights(
    specs_dir: Path, spec_mod: ModuleType, rust_helper: PureRustHelper
) -> None:
    """Differential test across multiple seeds for b in {0, 1, 2}."""
    xmss_py_str = str(specs_dir / "evm" / "xmss.py")
    seeds = (SPEC_SEED, SEED_A, SEED_B)
    for b in (0, 1, 2):
        leaves = _leaves_for(b)
        for seed_idx, seed in enumerate(seeds):
            leaf_messages = [(leaf, _message_for(b, seed_idx, leaf)) for leaf in leaves]
            _, _, _, spec_pk, spec_sigs = _spec_keygen_and_sign_worker(
                (xmss_py_str, seed, b, leaf_messages)
            )
            _verify_differential_case(
                spec_mod,
                rust_helper,
                seed,
                b,
                leaf_messages,
                spec_pk,
                spec_sigs,
                check_negatives=(seed_idx == 0),
            )


def test_live_differential_cached_level_heights(
    specs_dir: Path, spec_mod: ModuleType, rust_helper: PureRustHelper
) -> None:
    """Differential test across multiple seeds for b in {10, 11} (at and above cached level 10)."""
    xmss_py_str = str(specs_dir / "evm" / "xmss.py")
    tasks: list[tuple[str, bytes, int, list[tuple[int, bytes]]]] = []
    # Submit b=11 first so longer pure-Python jobs start immediately on separate workers.
    for b in (11, 10):
        leaves = _leaves_for(b)
        for seed_idx, seed in enumerate((SPEC_SEED, SEED_A)):
            leaf_messages = [(leaf, _message_for(b, seed_idx, leaf)) for leaf in leaves]
            tasks.append((xmss_py_str, seed, b, leaf_messages))

    max_workers = min(len(tasks), os.cpu_count() or 1)
    with concurrent.futures.ProcessPoolExecutor(max_workers=max_workers) as pool:
        results = list(pool.map(_spec_keygen_and_sign_worker, tasks))

    seen_heights: set[int] = set()
    for seed, b, leaf_messages, spec_pk, spec_sigs in results:
        check_negatives = b not in seen_heights
        seen_heights.add(b)
        _verify_differential_case(
            spec_mod,
            rust_helper,
            seed,
            b,
            leaf_messages,
            spec_pk,
            spec_sigs,
            check_negatives=check_negatives,
        )

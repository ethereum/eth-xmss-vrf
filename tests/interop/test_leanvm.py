"""Bidirectional cross-implementation interop tests against pinned leanVM (`py-lean-pq`).

Tests both leanXMSS and leanVRF across three verification/implementation paths:
1. `eth-xmss-vrf` pure Rust core crate (via `examples/interop_helper.rs`)
2. `eth_xmss_vrf` Python binding (formally verified Linux x86_64/aarch64 assembly on Linux)
3. `py_lean_pq` (`leanEthereum/leanVM` pinned release)

Run locally from `bindings/python`:
    uv run --frozen --extra dev --group interop pytest -v ../../tests/interop/test_leanvm.py
"""

from __future__ import annotations

import os
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any, TypeVar

import eth_xmss_vrf as exv
import pytest

INTEROP_DIR = Path(__file__).resolve().parent
if str(INTEROP_DIR) not in sys.path:
    sys.path.insert(0, str(INTEROP_DIR))

from helpers import (  # noqa: E402
    PINNED_LEANVM_COMMIT,
    PINNED_LEANVM_PACKAGE,
    PINNED_LEANVM_PROTOCOL_VERSION,
    PINNED_LEANVM_TAG,
    PINNED_LEANVM_VERSION,
    PureRustHelper,
    assert_python_uses_proved_asm_on_linux,
    format_leanvm_failure,
    load_vrf_known_answer_rejects,
    load_vrf_known_answers,
    load_xmss_reference_cases,
    load_xmss_spec_vectors,
    vrf_negative_cases,
    xmss_negative_cases,
)

# Pinned VRF seed from `tests/lean_vrf/main.rs` (Keccak256(b"leanxmss vrf test")).
VRF_TEST_SEED = bytes.fromhex(
    "ae8ad4091dca43641a47eccc4010f7f84a6e9c8f2df7f4ee929638ebfcfad026"
)
ALT_SEED_A = bytes(range(32))
ALT_SEED_B = bytes((0xA5 ^ i) for i in range(32))
SPEC_SEED = bytes(0x80 + i for i in range(32))


_T = TypeVar("_T")


@pytest.fixture(scope="session")
def lpq() -> Any:
    try:
        import py_lean_pq
    except ImportError as exc:
        pytest.fail(
            f"{PINNED_LEANVM_PACKAGE}=={PINNED_LEANVM_VERSION} is not installed. "
            f"Run via: cd bindings/python && uv run --frozen --extra dev --group interop "
            f"pytest -v ../../tests/interop/test_leanvm.py ({exc})"
        )
    return py_lean_pq


def _lpq_call(lpq: Any, context: str, fn: Callable[[], _T]) -> _T:
    """Invoke a leanVM API call and classify API/runtime errors with drift vs regression context."""
    try:
        return fn()
    except (TypeError, AttributeError, ValueError, lpq.LeanPqError) as exc:
        pytest.fail(format_leanvm_failure(lpq, context, f"{type(exc).__name__}: {exc}"))


def _lpq_xmss_verify(lpq: Any, pk: bytes, message: bytes, sig: bytes) -> bool:
    try:
        lpq.xmss_verify(pk, message, sig)
        return True
    except lpq.LeanPqError as exc:
        if "panicked" in str(exc).lower():
            pytest.fail(format_leanvm_failure(lpq, "leanVM xmss_verify", f"panic: {exc}"))
        return False
    except (TypeError, AttributeError, ValueError) as exc:
        pytest.fail(
            format_leanvm_failure(lpq, "leanVM xmss_verify", f"{type(exc).__name__}: {exc}")
        )


def _lpq_vrf_verify(lpq: Any, root: bytes, slot: int, proof: bytes) -> bool:
    try:
        lpq.vrf_verify(root, slot, proof)
        return True
    except lpq.LeanPqError as exc:
        if "panicked" in str(exc).lower():
            pytest.fail(format_leanvm_failure(lpq, "leanVM vrf_verify", f"panic: {exc}"))
        return False
    except (TypeError, AttributeError, ValueError) as exc:
        pytest.fail(
            format_leanvm_failure(lpq, "leanVM vrf_verify", f"{type(exc).__name__}: {exc}")
        )


def _message_for(tag: int, leaf_or_slot: int) -> bytes:
    return bytes(((tag * 31 + leaf_or_slot * 17 + i * 7 + 3) & 0xFF) for i in range(40))


def test_pinned_leanvm_version(lpq: Any) -> None:
    if os.environ.get("ALLOW_UNPINNED_LEANVM") == "1":
        pytest.skip(
            f"ALLOW_UNPINNED_LEANVM=1: running against py-lean-pq=={lpq.__version__} "
            f"(PROTOCOL_VERSION={lpq.PROTOCOL_VERSION})"
        )
    assert lpq.__version__ == PINNED_LEANVM_VERSION, (
        f"[leanVM version drift] installed {PINNED_LEANVM_PACKAGE}=={lpq.__version__}, "
        f"expected pinned {PINNED_LEANVM_PACKAGE}=={PINNED_LEANVM_VERSION} "
        f"(leanEthereum/leanVM@{PINNED_LEANVM_TAG} / {PINNED_LEANVM_COMMIT[:8]}). "
        f"Install the pinned version or set ALLOW_UNPINNED_LEANVM=1 to test against a newer release."
    )
    assert lpq.PROTOCOL_VERSION == PINNED_LEANVM_PROTOCOL_VERSION, (
        f"[leanVM version drift] installed {PINNED_LEANVM_PACKAGE}=={lpq.__version__} reports "
        f"PROTOCOL_VERSION={lpq.PROTOCOL_VERSION}, expected {PINNED_LEANVM_PROTOCOL_VERSION} "
        f"(leanEthereum/leanVM@{PINNED_LEANVM_TAG} / {PINNED_LEANVM_COMMIT[:8]})."
    )


def test_python_binding_links_proved_asm_on_linux() -> None:
    assert_python_uses_proved_asm_on_linux()


def test_xmss_static_spec_vectors_three_way(lpq: Any, rust_helper: PureRustHelper) -> None:
    """Cross-check all 33 reference.hex cases and spec.hex across Rust, proved asm, and leanVM."""
    cases = load_xmss_reference_cases()
    assert len(cases) == 33
    assert sum(1 for _, accept, _, _, _ in cases if accept) == 6

    for name, expected, pk, msg, sig in cases:
        py_ok = exv.xmss_verify(pk, msg, sig)
        rust_ok = rust_helper.xmss_verify(pk, msg, sig)
        lpq_ok = _lpq_xmss_verify(lpq, pk, msg, sig)
        assert py_ok is expected and rust_ok is expected, (
            f"[local regression] reference.hex {name}: expected={expected} "
            f"python={py_ok} rust={rust_ok}"
        )
        assert lpq_ok is expected, format_leanvm_failure(
            lpq,
            f"reference.hex {name}",
            f"expected={expected} leanVM={lpq_ok} (eth-xmss-vrf Rust & Python both={expected})",
            local_rust_and_py_agree=(py_ok is rust_ok),
        )

    spec_seed, spec_pks, spec_msg, spec_sig = load_xmss_spec_vectors()
    for b in range(3):
        py_pk = exv.XmssSecretKey.from_seed(spec_seed, b).public_key
        rust_pk = rust_helper.xmss_keygen(spec_seed, b)
        lpq_pk = _lpq_call(
            lpq,
            f"spec.hex b={b} keygen",
            lambda b=b: lpq.XmssSecretKey.from_seed_pruned(spec_seed, b).public_key,
        )
        assert py_pk == spec_pks[b] and rust_pk == spec_pks[b], (
            f"[local regression] spec.hex b={b} public key mismatch"
        )
        assert lpq_pk == spec_pks[b], format_leanvm_failure(
            lpq,
            f"spec.hex b={b} public key",
            f"leanVM={lpq_pk.hex()} != spec={spec_pks[b].hex()}",
            local_rust_and_py_agree=(py_pk == rust_pk),
        )

    lpq_sk2 = _lpq_call(
        lpq,
        "spec.hex b=2 keygen",
        lambda: lpq.XmssSecretKey.from_seed_pruned(spec_seed, 2),
    )
    lpq_sig = _lpq_call(
        lpq,
        "spec.hex b=2 leaf=3 sign",
        lambda: lpq_sk2.sign(spec_msg, 3),
    )
    assert lpq_sig == spec_sig, format_leanvm_failure(
        lpq,
        "spec.hex b=2 leaf=3 signature",
        "leanVM signature differs from pinned spec.hex",
    )
    assert exv.xmss_verify(spec_pks[2], spec_msg, lpq_sig) is True
    assert rust_helper.xmss_verify(spec_pks[2], spec_msg, lpq_sig) is True
    assert _lpq_xmss_verify(lpq, spec_pks[2], spec_msg, spec_sig) is True


@pytest.mark.parametrize(
    ("log_lifetime", "seeds"),
    [
        (0, [ALT_SEED_A, SPEC_SEED]),
        (1, [ALT_SEED_A, ALT_SEED_B]),
        (2, [ALT_SEED_A, ALT_SEED_B, SPEC_SEED]),
        (4, [ALT_SEED_A, ALT_SEED_B, SPEC_SEED]),
        (10, [ALT_SEED_A, SPEC_SEED]),
        (11, [ALT_SEED_A, SPEC_SEED]),
    ],
)
def test_xmss_bidirectional_interop(
    lpq: Any,
    rust_helper: PureRustHelper,
    log_lifetime: int,
    seeds: list[bytes],
) -> None:
    """Bidirectional XMSS keygen, signing, verification, and negative cases vs leanVM."""
    last_leaf = (1 << log_lifetime) - 1
    leaves = sorted({0, last_leaf // 2, last_leaf})

    for seed_idx, seed in enumerate(seeds):
        leaf_messages = [(leaf, _message_for(log_lifetime * 10 + seed_idx, leaf)) for leaf in leaves]
        py_sk = exv.XmssSecretKey.from_seed(seed, log_lifetime)
        rust_pk, rust_sigs = rust_helper.xmss_sign_many(seed, log_lifetime, leaf_messages)
        lpq_sk = _lpq_call(
            lpq,
            f"XMSS keygen (b={log_lifetime}, seed#{seed_idx})",
            lambda seed=seed: lpq.XmssSecretKey.from_seed_pruned(seed, log_lifetime),
        )

        py_pk = py_sk.public_key
        lpq_pk = _lpq_call(
            lpq,
            f"XMSS public_key (b={log_lifetime}, seed#{seed_idx})",
            lambda: lpq_sk.public_key,
        )
        assert py_pk == rust_pk, (
            f"[local regression] XMSS pk mismatch (b={log_lifetime} seed#{seed_idx}): "
            f"python={py_pk.hex()} rust={rust_pk.hex()}"
        )
        assert py_pk == lpq_pk, format_leanvm_failure(
            lpq,
            f"XMSS pk (b={log_lifetime}, seed#{seed_idx})",
            f"eth-xmss-vrf={py_pk.hex()} != leanVM={lpq_pk.hex()}",
            local_rust_and_py_agree=(py_pk == rust_pk),
        )

        for (leaf, msg), rust_sig in zip(leaf_messages, rust_sigs, strict=True):
            py_sig = py_sk.sign(msg, leaf)
            lpq_sig = _lpq_call(
                lpq,
                f"XMSS sign (b={log_lifetime}, seed#{seed_idx}, leaf={leaf})",
                lambda msg=msg, leaf=leaf: lpq_sk.sign(msg, leaf),
            )

            assert py_sig == rust_sig, (
                f"[local regression] XMSS sig mismatch (b={log_lifetime}, leaf={leaf})"
            )
            assert py_sig == lpq_sig, format_leanvm_failure(
                lpq,
                f"XMSS sig (b={log_lifetime}, seed#{seed_idx}, leaf={leaf})",
                "eth-xmss-vrf signature bytes differ from leanVM",
                local_rust_and_py_agree=(py_sig == rust_sig),
            )

            # eth-xmss-vrf signs (Python & pure Rust) -> verify in leanVM.
            assert _lpq_xmss_verify(lpq, py_pk, msg, py_sig) is True, format_leanvm_failure(
                lpq,
                f"leanVM verify of eth-xmss-vrf Python sig (b={log_lifetime}, leaf={leaf})",
                "leanVM rejected valid eth-xmss-vrf signature",
            )
            assert _lpq_xmss_verify(lpq, rust_pk, msg, rust_sig) is True, format_leanvm_failure(
                lpq,
                f"leanVM verify of eth-xmss-vrf Rust sig (b={log_lifetime}, leaf={leaf})",
                "leanVM rejected valid pure-Rust signature",
            )

            # leanVM signs -> verify in eth-xmss-vrf (both pure Rust and Python proved Linux asm).
            py_ok = exv.xmss_verify(lpq_pk, msg, lpq_sig)
            rust_ok = rust_helper.xmss_verify(lpq_pk, msg, lpq_sig)
            assert py_ok is True and rust_ok is True, format_leanvm_failure(
                lpq,
                f"eth-xmss-vrf verify of leanVM sig (b={log_lifetime}, leaf={leaf})",
                f"python={py_ok} rust={rust_ok}",
                local_rust_and_py_agree=(py_ok is rust_ok),
            )

        # Negative cases on the first seed for each height: every region 1-bit flip rejected by all.
        if seed_idx == 0:
            sample_leaf, sample_msg = leaf_messages[-1]
            sample_sig = py_sk.sign(sample_msg, sample_leaf)
            for label, bad_pk, bad_msg, bad_sig in xmss_negative_cases(
                py_pk, sample_msg, sample_sig
            ):
                py_ok = exv.xmss_verify(bad_pk, bad_msg, bad_sig)
                rust_ok = rust_helper.xmss_verify(bad_pk, bad_msg, bad_sig)
                lpq_ok = _lpq_xmss_verify(lpq, bad_pk, bad_msg, bad_sig)
                assert py_ok is False and rust_ok is False, (
                    f"[local regression] XMSS negative case '{label}' accepted "
                    f"(b={log_lifetime}, leaf={sample_leaf}): python={py_ok} rust={rust_ok}"
                )
                assert lpq_ok is False, format_leanvm_failure(
                    lpq,
                    f"XMSS negative case '{label}' (b={log_lifetime}, leaf={sample_leaf})",
                    "leanVM accepted mutated XMSS signature",
                )


def test_vrf_static_known_answers_three_way(lpq: Any, rust_helper: PureRustHelper) -> None:
    """Cross-check VRF known_answer.hex and known_answer_rejects.hex across Rust, proved asm, and leanVM."""
    valids = load_vrf_known_answers()
    assert len(valids) == 4
    for name, seed, first, last, slot, expected_pk, expected_proof in valids:
        py_key = exv.VrfSecretKey.from_seed(seed, first, last)
        rust_pk, [rust_proof] = rust_helper.vrf_prove_many(seed, first, last, [slot])
        lpq_key = _lpq_call(
            lpq,
            f"VRF KAT keygen ({name})",
            lambda seed=seed, first=first, last=last: lpq.VrfKey.from_seed_pruned(
                seed, first, last
            ),
        )
        lpq_root = _lpq_call(lpq, f"VRF KAT root ({name})", lambda: lpq_key.root())

        assert py_key.public_key == expected_pk and rust_pk == expected_pk, (
            f"[local regression] VRF KAT pk mismatch: {name}"
        )
        assert py_key.prove(slot) == expected_proof and rust_proof == expected_proof, (
            f"[local regression] VRF KAT proof mismatch: {name}"
        )
        assert lpq_root == expected_pk, format_leanvm_failure(
            lpq,
            f"VRF KAT root ({name})",
            f"leanVM={lpq_root.hex()} != expected={expected_pk.hex()}",
        )
        lpq_proof = _lpq_call(
            lpq,
            f"VRF KAT prove ({name})",
            lambda slot=slot: lpq_key.proof(slot),
        )
        assert lpq_proof == expected_proof, format_leanvm_failure(
            lpq,
            f"VRF KAT proof ({name})",
            "leanVM proof bytes differ from known_answer.hex",
        )
        assert _lpq_vrf_verify(lpq, expected_pk, slot, expected_proof) is True
        assert exv.vrf_verify(expected_pk, slot, lpq_proof) is True
        assert rust_helper.vrf_verify(expected_pk, slot, lpq_proof) == expected_proof[:40]

    rejects = load_vrf_known_answer_rejects()
    assert len(rejects) == 11
    for name, pk, slot, proof in rejects:
        py_ok = exv.vrf_verify(pk, slot, proof)
        rust_out = rust_helper.vrf_verify(pk, slot, proof)
        lpq_ok = _lpq_vrf_verify(lpq, pk, slot, proof)
        assert py_ok is False and rust_out is None, (
            f"[local regression] VRF reject KAT '{name}' accepted: python={py_ok} rust={rust_out}"
        )
        assert lpq_ok is False, format_leanvm_failure(
            lpq,
            f"VRF reject KAT '{name}'",
            "leanVM accepted rejected VRF vector",
        )


@pytest.mark.parametrize(
    ("label", "first", "last", "slots"),
    [
        ("single_slot_zero", 0, 0, [0]),
        ("aligned_1024", 0, 1023, [0, 511, 512, 1023]),
        ("aligned_65536", 0, 65535, [0, 1023, 1024, 32768, 65535]),
        ("unaligned_100_199", 100, 199, [100, 150, 199]),
        (
            "unaligned_12345_162344",
            12_345,
            162_344,
            [12_345, 12_799, 12_800, 51_199, 51_200, 162_344],
        ),
        (
            "cross_2pow31",
            (1 << 31) - 3,
            (1 << 31) + 2,
            [(1 << 31) - 3, (1 << 31) - 1, 1 << 31, (1 << 31) + 2],
        ),
        (
            "high_slot_u32_max_5",
            2**32 - 5,
            2**32 - 1,
            [2**32 - 5, 2**32 - 3, 2**32 - 1],
        ),
        ("single_slot_u32_max", 2**32 - 1, 2**32 - 1, [2**32 - 1]),
    ],
)
def test_vrf_bidirectional_interop(
    lpq: Any,
    rust_helper: PureRustHelper,
    label: str,
    first: int,
    last: int,
    slots: list[int],
) -> None:
    """Bidirectional VRF keygen, proving, verification, and negative cases vs leanVM."""
    for seed_idx, seed in enumerate((VRF_TEST_SEED, ALT_SEED_A)):
        py_key = exv.VrfSecretKey.from_seed(seed, first, last)
        rust_pk, rust_proofs = rust_helper.vrf_prove_many(seed, first, last, slots)
        lpq_key = _lpq_call(
            lpq,
            f"VRF keygen ({label}, {first}..={last}, seed#{seed_idx})",
            lambda seed=seed: lpq.VrfKey.from_seed_pruned(seed, first, last),
        )

        py_pk = py_key.public_key
        lpq_pk = _lpq_call(
            lpq,
            f"VRF root ({label}, {first}..={last}, seed#{seed_idx})",
            lambda: lpq_key.root(),
        )
        assert len(py_pk) == exv.VRF_PUBLIC_KEY_LEN == 40
        assert py_pk == rust_pk, (
            f"[local regression] VRF pk mismatch ({label}, seed#{seed_idx}): "
            f"python={py_pk.hex()} rust={rust_pk.hex()}"
        )
        assert py_pk == lpq_pk, format_leanvm_failure(
            lpq,
            f"VRF root ({label}, {first}..={last}, seed#{seed_idx})",
            f"eth-xmss-vrf={py_pk.hex()} != leanVM={lpq_pk.hex()}",
            local_rust_and_py_agree=(py_pk == rust_pk),
        )

        for slot, rust_proof in zip(slots, rust_proofs, strict=True):
            py_proof = py_key.prove(slot)
            lpq_proof = _lpq_call(
                lpq,
                f"VRF prove ({label}, slot={slot}, seed#{seed_idx})",
                lambda slot=slot: lpq_key.proof(slot),
            )
            assert len(py_proof) == exv.VRF_PROOF_LEN == 1320
            assert py_proof == rust_proof, (
                f"[local regression] VRF proof mismatch ({label}, slot={slot})"
            )
            assert py_proof == lpq_proof, format_leanvm_failure(
                lpq,
                f"VRF proof ({label}, slot={slot}, seed#{seed_idx})",
                "eth-xmss-vrf 1320-byte proof differs from leanVM",
                local_rust_and_py_agree=(py_proof == rust_proof),
            )

            # eth-xmss-vrf proves -> verify in leanVM.
            assert _lpq_vrf_verify(lpq, py_pk, slot, py_proof) is True, format_leanvm_failure(
                lpq,
                f"leanVM verify of eth-xmss-vrf proof ({label}, slot={slot})",
                "leanVM rejected valid eth-xmss-vrf VRF proof",
            )

            # leanVM proves -> verify in eth-xmss-vrf (pure Rust and Python proved Linux asm).
            py_ok = exv.vrf_verify(lpq_pk, slot, lpq_proof)
            rust_out = rust_helper.vrf_verify(lpq_pk, slot, lpq_proof)
            rust_ok = rust_out is not None
            if rust_ok:
                assert rust_out == lpq_proof[: exv.VRF_OUTPUT_LEN], (
                    f"[local regression] pure Rust vrf_verify returned wrong output bytes "
                    f"({label}, slot={slot})"
                )
            assert py_ok is True and rust_ok is True, format_leanvm_failure(
                lpq,
                f"eth-xmss-vrf verify of leanVM proof ({label}, slot={slot})",
                f"python={py_ok} rust={rust_ok}",
                local_rust_and_py_agree=(py_ok is rust_ok),
            )

        # Negative cases on the first seed for each range.
        if seed_idx == 0:
            sample_slot = slots[-1]
            sample_proof = py_key.prove(sample_slot)
            for neg_label, bad_pk, bad_slot, bad_proof in vrf_negative_cases(
                py_pk, sample_slot, sample_proof
            ):
                py_ok = exv.vrf_verify(bad_pk, bad_slot, bad_proof)
                rust_out = rust_helper.vrf_verify(bad_pk, bad_slot, bad_proof)
                lpq_ok = _lpq_vrf_verify(lpq, bad_pk, bad_slot, bad_proof)
                assert py_ok is False and rust_out is None, (
                    f"[local regression] VRF negative case '{neg_label}' accepted "
                    f"({label}, slot={sample_slot}): python={py_ok} rust={rust_out}"
                )
                assert lpq_ok is False, format_leanvm_failure(
                    lpq,
                    f"VRF negative case '{neg_label}' ({label}, slot={sample_slot})",
                    "leanVM accepted mutated VRF proof",
                )

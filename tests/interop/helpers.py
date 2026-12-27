"""Shared pins, pure-Rust subprocess helper, vector loaders, and diagnostics for interop tests."""

from __future__ import annotations

import json
import os
import platform
import select
import shutil
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]

# Pinned ethereum/lean-xmss-specs target (must match formal/lake-manifest.json).
PINNED_LEAN_XMSS_SPECS_TAG = "v0.2"
PINNED_LEAN_XMSS_SPECS_REV = "85ea0cc29991a8fd3a25fc9ccba0f1282253f468"
PINNED_EVM_XMSS_PY_SHA256 = (
    "a15f404e7cd59669d419e44dfdbd8934d34dccebfae18ca51377dd28792dcb5a"
)

# Pinned leanVM / py-lean-pq target for hegota-devnet-2 / consensus-specs
# (power-of-two `b` XMSS pruning matching lean-xmss-specs@v0.2; ethstaker-deposit-cli
# PR #846 moves from main's 0.25.0 hegota-devnet-1 pin to 0.26.0).
PINNED_LEANVM_PACKAGE = "py-lean-pq"
PINNED_LEANVM_VERSION = "0.26.0"
PINNED_LEANVM_TAG = "bindings-v0.26.0"
PINNED_LEANVM_COMMIT = "5693a0f899bf77f02e59c567e88c8ac22302555a"
PINNED_LEANVM_PROTOCOL_VERSION = 13

HELPER_READ_TIMEOUT_SECS = 60.0

PROVED_ASM_SYMBOLS = (
    "__eth_xmss_proved_xmss_verify",
    "__eth_vrf_proved_vrf_verify",
)


def lake_manifest_leanxmss_rev() -> str:
    manifest = json.loads((REPO_ROOT / "formal" / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if pkg.get("name") == "leanxmss":
            return str(pkg["rev"])
    raise AssertionError("leanxmss package not found in formal/lake-manifest.json")


def is_proved_asm_linux_platform() -> bool:
    return (
        sys.platform == "linux"
        and platform.machine() in {"x86_64", "AMD64", "aarch64", "arm64"}
        and sys.byteorder == "little"
        and sys.maxsize > 2**32
    )


def assert_python_uses_proved_asm_on_linux() -> None:
    """On 64-bit little-endian Linux x86_64/aarch64, confirm the extension links proved asm."""
    if not is_proved_asm_linux_platform():
        return

    import eth_xmss_vrf.eth_xmss_vrf as native_mod

    so_path = Path(native_mod.__file__)
    assert so_path.is_file(), f"extension shared object missing: {so_path}"

    nm = shutil.which("nm") or shutil.which("llvm-nm")
    assert nm is not None, "nm or llvm-nm is required on Linux to verify proved asm linkage"
    proc = subprocess.run([nm, str(so_path)], capture_output=True, text=True, check=False)
    assert proc.returncode == 0, f"{nm} {so_path} failed: {proc.stderr}"
    symbols = {
        parts[-1]
        for line in proc.stdout.splitlines()
        if (parts := line.split())
    }
    missing = [sym for sym in PROVED_ASM_SYMBOLS if sym not in symbols]
    assert not missing, (
        f"[local regression] Python extension {so_path} on Linux is missing proved assembly "
        f"symbols {missing}; expected proved Linux assembly verification to be active"
    )


def _default_helper_binary() -> Path:
    exe = "interop_helper.exe" if sys.platform == "win32" else "interop_helper"
    target_dir_env = os.environ.get("CARGO_TARGET_DIR")
    if target_dir_env:
        target_dir = Path(target_dir_env)
        if not target_dir.is_absolute():
            target_dir = REPO_ROOT / target_dir
    else:
        target_dir = REPO_ROOT / "target"
    return target_dir / "release" / "examples" / exe


def ensure_pure_rust_helper_binary() -> Path:
    override = os.environ.get("ETH_XMSS_VRF_INTEROP_HELPER")
    if override:
        path = Path(override)
        assert path.is_file(), f"ETH_XMSS_VRF_INTEROP_HELPER not found: {path}"
        return path

    subprocess.run(
        ["cargo", "build", "--release", "--example", "interop_helper"],
        cwd=REPO_ROOT,
        check=True,
    )
    binary = _default_helper_binary()
    assert binary.is_file(), f"failed to build interop_helper at {binary}"
    return binary


class PureRustHelper:
    """Persistent subprocess wrapper over `examples/interop_helper.rs` (pure Rust, no asm)."""

    def __init__(self, binary: Path | None = None) -> None:
        self._binary = binary or ensure_pure_rust_helper_binary()
        self._dead_error: str | None = None
        self._proc = subprocess.Popen(
            [str(self._binary)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def close(self) -> None:
        if self._proc.poll() is None:
            if self._proc.stdin is not None:
                try:
                    self._proc.stdin.close()
                except OSError:
                    pass
            try:
                self._proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self._proc.kill()
                self._proc.wait()

    def __enter__(self) -> PureRustHelper:
        return self

    def __exit__(self, *_: object) -> None:
        self.close()

    def _record_death(self, reason: str) -> RuntimeError:
        stderr = ""
        if self._proc.stderr is not None:
            try:
                stderr = self._proc.stderr.read().strip()
            except OSError:
                stderr = ""
        rc = self._proc.poll()
        msg = f"pure-Rust interop_helper {reason} (rc={rc})"
        if stderr:
            msg = f"{msg}: {stderr}"
        self._dead_error = msg
        return RuntimeError(msg)

    def _request(self, command: str) -> str:
        if self._dead_error is not None:
            raise RuntimeError(f"pure-Rust interop_helper already failed: {self._dead_error}")
        if self._proc.poll() is not None:
            raise self._record_death("exited before request")
        assert self._proc.stdin is not None and self._proc.stdout is not None
        try:
            self._proc.stdin.write(command + "\n")
            self._proc.stdin.flush()
        except BrokenPipeError:
            raise self._record_death("closed stdin unexpectedly") from None

        if sys.platform != "win32":
            ready, _, _ = select.select([self._proc.stdout], [], [], HELPER_READ_TIMEOUT_SECS)
            if not ready:
                self._proc.kill()
                self._proc.wait()
                raise self._record_death(
                    f"timed out after {HELPER_READ_TIMEOUT_SECS:.0f}s waiting for response"
                )

        line = self._proc.stdout.readline()
        if not line:
            raise self._record_death("exited unexpectedly")
        line = line.strip()
        if line.startswith("ERR "):
            raise RuntimeError(f"pure-Rust interop_helper error: {line[4:]}")
        return line

    def xmss_keygen(self, seed: bytes, log_lifetime: int) -> bytes:
        resp = self._request(f"xmss_keygen {seed.hex()} {log_lifetime}")
        tag, pk_hex = resp.split(" ", 1)
        assert tag == "OK", f"unexpected response: {resp}"
        return bytes.fromhex(pk_hex)

    def xmss_sign_many(
        self, seed: bytes, log_lifetime: int, leaf_messages: list[tuple[int, bytes]]
    ) -> tuple[bytes, list[bytes]]:
        items = " ".join(f"{leaf}:{msg.hex()}" for leaf, msg in leaf_messages)
        resp = self._request(f"xmss_sign {seed.hex()} {log_lifetime} {items}")
        parts = resp.split(" ")
        assert parts[0] == "OK" and len(parts) == 2 + len(leaf_messages), (
            f"unexpected response: {resp}"
        )
        return bytes.fromhex(parts[1]), [bytes.fromhex(s) for s in parts[2:]]

    def xmss_verify(self, public_key: bytes, message: bytes, signature: bytes) -> bool:
        resp = self._request(f"xmss_verify {public_key.hex()} {message.hex()} {signature.hex()}")
        if resp == "VALID":
            return True
        if resp == "INVALID":
            return False
        raise RuntimeError(f"unexpected xmss_verify response: {resp}")

    def vrf_keygen(self, seed: bytes, first: int, last: int) -> bytes:
        resp = self._request(f"vrf_keygen {seed.hex()} {first} {last}")
        tag, pk_hex = resp.split(" ", 1)
        assert tag == "OK", f"unexpected response: {resp}"
        return bytes.fromhex(pk_hex)

    def vrf_prove_many(
        self, seed: bytes, first: int, last: int, slots: list[int]
    ) -> tuple[bytes, list[bytes]]:
        slot_csv = ",".join(str(s) for s in slots)
        resp = self._request(f"vrf_prove {seed.hex()} {first} {last} {slot_csv}")
        parts = resp.split(" ")
        assert parts[0] == "OK" and len(parts) == 2 + len(slots), f"unexpected response: {resp}"
        return bytes.fromhex(parts[1]), [bytes.fromhex(p) for p in parts[2:]]

    def vrf_verify(self, public_key: bytes, slot: int, proof: bytes) -> bytes | None:
        resp = self._request(f"vrf_verify {public_key.hex()} {slot} {proof.hex()}")
        if resp == "INVALID":
            return None
        parts = resp.split(" ")
        assert len(parts) == 2 and parts[0] == "VALID", f"unexpected vrf_verify response: {resp}"
        return bytes.fromhex(parts[1])


def load_xmss_reference_cases() -> list[tuple[str, bool, bytes, bytes, bytes]]:
    ref_path = REPO_ROOT / "tests" / "lean_xmss" / "reference.hex"
    by_name: dict[str, list[bytes]] = {}
    cases: list[tuple[str, bool, bytes, bytes, bytes]] = []
    for line in ref_path.read_text().splitlines():
        if line.startswith("#"):
            continue
        tokens = line.split(" ")
        name = tokens[0]
        accept = tokens[1] == "accept"
        if tokens[2].startswith("@"):
            fields = [bytearray(f) for f in by_name[tokens[2][1:]]]
            for field, patch in zip(fields, tokens[3:], strict=True):
                if patch == "-":
                    continue
                for run in patch.split(","):
                    offset_s, hex_bytes = run.split(":")
                    offset = int(offset_s, 16)
                    raw = bytes.fromhex(hex_bytes)
                    field[offset : offset + len(raw)] = raw
            resolved = [bytes(f) for f in fields]
        else:
            resolved = [bytes.fromhex(t) for t in tokens[2:5]]
        by_name[name] = resolved
        cases.append((name, accept, resolved[0], resolved[1], resolved[2]))
    return cases


def load_xmss_spec_vectors() -> tuple[bytes, list[bytes], bytes, bytes]:
    spec_path = REPO_ROOT / "tests" / "lean_xmss" / "spec.hex"
    lines = [
        bytes.fromhex(line)
        for line in spec_path.read_text().splitlines()
        if not line.startswith("#")
    ]
    assert len(lines) == 5
    seed = bytes(0x80 + i for i in range(32))
    return seed, lines[:3], lines[3], lines[4]


def load_vrf_known_answers() -> list[tuple[str, bytes, int, int, int, bytes, bytes]]:
    path = REPO_ROOT / "tests" / "lean_vrf" / "known_answer.hex"
    out = []
    for line in path.read_text().splitlines():
        name, seed_hex, first_s, last_s, slot_s, pk_hex, proof_hex = line.split()
        out.append(
            (
                name,
                bytes.fromhex(seed_hex),
                int(first_s),
                int(last_s),
                int(slot_s),
                bytes.fromhex(pk_hex),
                bytes.fromhex(proof_hex),
            )
        )
    return out


def load_vrf_known_answer_rejects() -> list[tuple[str, bytes, int, bytes]]:
    path = REPO_ROOT / "tests" / "lean_vrf" / "known_answer_rejects.hex"
    out = []
    for line in path.read_text().splitlines():
        name, pk_hex, slot_s, proof_hex = line.split()
        out.append((name, bytes.fromhex(pk_hex), int(slot_s), bytes.fromhex(proof_hex)))
    return out


def flip_bit(data: bytes, byte_offset: int, mask: int = 0x01) -> bytes:
    buf = bytearray(data)
    buf[byte_offset] ^= mask
    return bytes(buf)


def xmss_negative_cases(
    pk: bytes, message: bytes, sig: bytes
) -> Iterator[tuple[str, bytes, bytes, bytes]]:
    """Yield 1-bit mutations covering every XMSS public key, message, and signature region."""
    # Public key: 20-byte parameter P + 20-byte Merkle root.
    yield ("pk_param_first", flip_bit(pk, 0, 0x01), message, sig)
    yield ("pk_param_last", flip_bit(pk, 19, 0x80), message, sig)
    yield ("pk_root_first", flip_bit(pk, 20, 0x01), message, sig)
    yield ("pk_root_last", flip_bit(pk, 39, 0x80), message, sig)
    # Message: 40 bytes.
    yield ("msg_first", pk, flip_bit(message, 0, 0x01), sig)
    yield ("msg_last", pk, flip_bit(message, 39, 0x80), sig)
    # Signature: 4-byte leaf index | 20-byte randomizer | 80*20-byte chains | 32*20-byte path.
    yield ("leaf_index_msb", pk, message, flip_bit(sig, 0, 0x80))
    yield ("leaf_index_lsb", pk, message, flip_bit(sig, 3, 0x01))
    yield ("randomizer_first", pk, message, flip_bit(sig, 4, 0x01))
    yield ("randomizer_last", pk, message, flip_bit(sig, 23, 0x80))
    yield ("chain_first", pk, message, flip_bit(sig, 24, 0x01))
    yield ("chain_mid", pk, message, flip_bit(sig, 824, 0x01))
    yield ("chain_last", pk, message, flip_bit(sig, 1623, 0x80))
    yield ("path_first", pk, message, flip_bit(sig, 1624, 0x01))
    yield ("path_mid", pk, message, flip_bit(sig, 1944, 0x01))
    yield ("path_last", pk, message, flip_bit(sig, 2263, 0x80))


def vrf_negative_cases(
    pk: bytes, slot: int, proof: bytes
) -> Iterator[tuple[str, bytes, int, bytes]]:
    """Yield wrong-slot, 64-bit slot-overflow, and 1-bit tamper mutations for VRF."""
    adjacent = slot + 1 if slot < (1 << 32) - 1 else slot - 1
    yield ("wrong_slot_adjacent", pk, adjacent, proof)
    yield ("wrong_slot_xor1", pk, slot ^ 1, proof)
    yield ("slot_plus_2pow32", pk, slot + (1 << 32), proof)
    yield ("slot_u64_max", pk, (1 << 64) - 1, proof)
    # Root (40 B).
    yield ("root_first", flip_bit(pk, 0, 0x01), slot, proof)
    yield ("root_last", flip_bit(pk, 39, 0x80), slot, proof)
    # Output / secret (proof[0..40]).
    yield ("output_first", pk, slot, flip_bit(proof, 0, 0x01))
    yield ("output_last", pk, slot, flip_bit(proof, 39, 0x80))
    # Merkle siblings (32 * 40 B at proof[40..1320]).
    yield ("sibling0_first", pk, slot, flip_bit(proof, 40, 0x01))
    yield ("sibling0_last", pk, slot, flip_bit(proof, 79, 0x80))
    yield ("sibling15_mid", pk, slot, flip_bit(proof, 40 + 15 * 40 + 20, 0x01))
    yield ("sibling31_first", pk, slot, flip_bit(proof, 1280, 0x01))
    yield ("sibling31_last", pk, slot, flip_bit(proof, 1319, 0x80))


def format_leanvm_failure(
    lpq: Any,
    context: str,
    detail: str,
    *,
    local_rust_and_py_agree: bool = True,
) -> str:
    """Classify an interop failure as leanVM version drift vs local eth-xmss-vrf regression."""
    installed_ver = getattr(lpq, "__version__", "<unknown>")
    installed_proto = getattr(lpq, "PROTOCOL_VERSION", "<unknown>")
    version_matches = (
        installed_ver == PINNED_LEANVM_VERSION
        and installed_proto == PINNED_LEANVM_PROTOCOL_VERSION
    )
    if not version_matches:
        classification = "leanVM version drift"
        hint = (
            f"installed {PINNED_LEANVM_PACKAGE}=={installed_ver} "
            f"(PROTOCOL_VERSION={installed_proto}) differs from pinned "
            f"{PINNED_LEANVM_PACKAGE}=={PINNED_LEANVM_VERSION} "
            f"(PROTOCOL_VERSION={PINNED_LEANVM_PROTOCOL_VERSION}, "
            f"leanEthereum/leanVM@{PINNED_LEANVM_TAG} / {PINNED_LEANVM_COMMIT[:8]})"
        )
    elif not local_rust_and_py_agree:
        classification = "local regression (pure Rust vs proved Python binding divergence)"
        hint = (
            f"pure Rust eth-xmss-vrf and Python proved binding disagree while "
            f"{PINNED_LEANVM_PACKAGE}=={installed_ver} matches the pinned release"
        )
    else:
        classification = "local regression (mismatch against pinned leanVM)"
        hint = (
            f"{PINNED_LEANVM_PACKAGE}=={installed_ver} (PROTOCOL_VERSION={installed_proto}) "
            f"matches the pinned release ({PINNED_LEANVM_TAG}); check recent eth-xmss-vrf "
            f"changes and run `cargo test --release` / `tests/interop/test_lean_xmss_specs.py` "
            f"to isolate the divergence"
        )
    return f"[{classification}] {context}: {detail} ({hint})"

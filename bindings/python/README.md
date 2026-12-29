# `eth-xmss-vrf` (Python)

Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), `xmss_verify` and `vrf_verify` run Lean 4–verified assembly, and the published
Linux wheel `.so` ELFs are formally verified as final linked shared libraries in CI and on release
([formal verification scope](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/README.md)).
Key generation, signing/proving, cache reconstruction, and non-Linux verifiers are implemented in
Rust and covered by unit, KAT, and differential tests rather than Lean 4 proofs.

## Installation

Requires Python 3.11+. Prebuilt `abi3` wheels are published to [PyPI](https://pypi.org/project/eth-xmss-vrf/)
for Linux (`x86_64`, `aarch64`, `manylinux_2_28`), macOS (`arm64`, `x86_64`), and Windows (`x86_64`, `arm64`):

```sh
pip install eth-xmss-vrf
# or
uv add eth-xmss-vrf
```

For GPU-accelerated leanXMSS and leanVRF key generation via WebGPU (`wgpu`), install the companion
[`eth-xmss-vrf-gpu`](https://pypi.org/project/eth-xmss-vrf-gpu/) package:

```sh
pip install "eth-xmss-vrf[gpu]"
```

## Stateful XMSS signing

> **Warning:** **leanXMSS is stateful and this library does not persist used leaf indices.**
> Callers must durably and atomically reserve each `leaf_index` before calling `sign` (including
> across crashes, restarts, backups, and concurrent signer instances). Signing two different
> messages with the same `(seed, leaf_index)` breaks security.

## Example

```python
import eth_xmss_vrf as exv

# XMSS (`from_seed` also accepts keyword-only `threads`, `on_progress`, and `cancel`)
xmss_key = exv.XmssSecretKey.from_seed(b"\x01" * exv.SEED_LEN, 4)
message = b"\x42" * exv.XMSS_MESSAGE_LEN
signature = xmss_key.sign(message, 0)
assert exv.xmss_verify(xmss_key.public_key, message, signature)

# VRF
vrf_key = exv.VrfSecretKey.from_seed(b"\x09" * exv.SEED_LEN, 100, 199)
proof = vrf_key.prove(150)
assert exv.vrf_verify(vrf_key.public_key, 150, proof)
output = proof[: exv.VRF_OUTPUT_LEN]
```

## Building from source

Requires Rust (1.88+), `uv`, and on Linux `clang` plus `rustup component add llvm-tools`:

```sh
cd bindings/python
uv run --extra dev pytest tests/
```

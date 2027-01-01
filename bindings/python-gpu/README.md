# `eth-xmss-vrf-gpu` (Python)

Standalone companion package providing GPU-accelerated leanXMSS and leanVRF key generation for
[`eth-xmss-vrf`](https://pypi.org/project/eth-xmss-vrf/) via WebGPU (`wgpu`). This package performs
GPU key generation only (no signature or VRF verification) and is covered by unit and differential
tests rather than Lean 4 proofs; generated `(public_key, cache)` bytes load into `eth-xmss-vrf`.

Supported backends: **Vulkan** (Linux / Windows), **Metal** (macOS), and **DirectX 12** (Windows).

## Installation

Requires Python 3.11+. Prebuilt `abi3` wheels are published to [PyPI](https://pypi.org/project/eth-xmss-vrf-gpu/)
for Linux (`x86_64`, `aarch64`, `manylinux_2_28`), macOS (`arm64`, `x86_64`), and Windows (`x86_64`, `arm64`):

```sh
pip install eth-xmss-vrf-gpu
# or alongside the core package:
pip install "eth-xmss-vrf[gpu]"
```

## Seed and state safety

> **Warning:** Never reuse a seed across two XMSS lifetimes or overlapping slot ranges. Once a key
> is loaded into `eth-xmss-vrf`, callers must durably and atomically reserve each XMSS `leaf_index`
> before signing — the library does not persist used leaf indices.

## GPU tuning

The first hardware-backed `xmss_keygen` call can take a few extra seconds to compare shaders
and batch sizes. Calibration uses fixed public inputs, accounts for the time to verify a
subtree on the CPU and excludes calibration work from progress callbacks. The Rust library
caches only tuning settings, keyed by adapter, driver and verification thread count.
Software adapters and `vrf_keygen` skip calibration.

Set `ETH_XMSS_VRF_GPU_CACHE_DIR` to an absolute directory for an isolated cache, or to an empty
string for memory-only selection. Set `ETH_XMSS_VRF_GPU_AUTOTUNE=0` to keep the portable defaults.
See [GPU tuning for leanXMSS](https://github.com/ethereum/eth-xmss-vrf#gpu-tuning-for-leanxmss)
for the cache locations and benchmarks.

## Example

One shared `GpuKeygen` context generates `(public_key, cache)` bytes on the GPU for both
leanXMSS (`xmss_keygen`) and leanVRF (`vrf_keygen`), which load directly into
`eth_xmss_vrf.XmssSecretKey.from_cache_bytes` and `eth_xmss_vrf.VrfSecretKey.from_cache_bytes`:

```python
import eth_xmss_vrf as exv
from eth_xmss_vrf_gpu import GpuKeygen

gpu = GpuKeygen()
print(f"Using {gpu.adapter_name} ({gpu.backend_name})")

# leanXMSS
xmss_seed = b"\x01" * exv.SEED_LEN
xmss_pk, xmss_cache = gpu.xmss_keygen(xmss_seed, 20)
xmss_key = exv.XmssSecretKey.from_cache_bytes(xmss_seed, xmss_pk, xmss_cache)
message = b"\x42" * exv.XMSS_MESSAGE_LEN
signature = xmss_key.sign(message, 0)
assert exv.xmss_verify(xmss_pk, message, signature)

# leanVRF (pass 0, 2**32 - 1 for the full tree)
vrf_seed = b"\x02" * exv.SEED_LEN
vrf_pk, vrf_cache = gpu.vrf_keygen(vrf_seed, 0, (1 << 20) - 1)
vrf_key = exv.VrfSecretKey.from_cache_bytes(vrf_seed, vrf_pk, vrf_cache)
proof = vrf_key.prove(0)
assert exv.vrf_verify(vrf_pk, 0, proof)
```

## Building from source

Install `uv` and Rust 1.89 or newer. The locked `keccak` dependency requires Rust 1.89.

```sh
cd bindings/python-gpu
uv run --extra dev pytest -v tests/
```

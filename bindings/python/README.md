# `eth-xmss-vrf` (Python)

Python bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64`
and `aarch64`), both leanXMSS and leanVRF verification run the formally verified `xmss_verify` and
`vrf_verify` assembly.

## Build and test

```sh
cd bindings/python
uv run --extra dev pytest tests/
```

## Example

```python
import eth_xmss_vrf as exv

# XMSS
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

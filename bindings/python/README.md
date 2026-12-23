# `py-lean-xmss`

Python bindings for leanXMSS post-quantum signatures. On Linux (`x86_64` and `aarch64`),
verification runs the formally verified `xmss_verify` assembly.

## Build and test

```sh
cd bindings/python
uv run --extra dev pytest tests/
```

## Example

```python
import py_lean_xmss as xmss

key = xmss.SecretKey.from_seed_pruned(b"\x01" * xmss.SEED_LEN, 4)
message = b"\x42" * xmss.MESSAGE_LEN
signature = key.sign(message, 0)
assert xmss.verify(key.public_key, message, signature)
```

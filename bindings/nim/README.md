# Nim bindings (`lean_xmss`)

Nim bindings for leanXMSS post-quantum signatures. On Linux (`amd64` and `arm64`), verification
runs the formally verified `xmss_verify` assembly.

## Build and test

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/nim/native/x86_64-linux-gnu
cd bindings/nim
nimble test -d:leanXmssNativeDir="$(pwd)/native/x86_64-linux-gnu"
```

# Nim bindings (`eth_xmss_vrf`)

Nim bindings for Ethereum post-quantum leanXMSS signatures and leanVRF. On Linux (`x86_64` /
`amd64` and `aarch64` / `arm64`), both leanXMSS and leanVRF verification run the formally verified
`xmss_verify` and `vrf_verify` assembly.

## Build and test

```sh
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/nim/native/x86_64-linux-gnu
cd bindings/nim
nimble test -d:ethXmssVrfNativeDir="$(pwd)/native/x86_64-linux-gnu"
```

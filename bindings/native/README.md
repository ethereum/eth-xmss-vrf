# `eth-xmss-vrf-native`

Internal C ABI bridge for the Go, Java, Nim, and Zig bindings over `eth-xmss-vrf`.
Not a public C API; see [include/eth_xmss_vrf_native.h](include/eth_xmss_vrf_native.h) for the contract.

Build and test from `bindings/`:

```sh
cargo test --release -p eth-xmss-vrf-native
```

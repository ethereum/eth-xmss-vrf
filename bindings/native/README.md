# `lean-xmss-native`

Internal C ABI bridge for the Go, Java, .NET, Nim, and Zig bindings over `lean-xmss`.
Not a public C API; see [include/lean_xmss_native.h](include/lean_xmss_native.h) for the contract.

Build and test from `bindings/`:

```sh
cargo test --release -p lean-xmss-native
```

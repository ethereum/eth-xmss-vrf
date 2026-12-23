# leanXMSS Signatures

Rust implementation and multi-language bindings for the **leanXMSS** stateful post-quantum
signature scheme, ported from [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM)
and conforming to the [leanXMSS specification](https://github.com/ethereum/lean-xmss) (`v0.1`).

## Parameters

| Property | Value |
| --- | --- |
| Construction | Single Merkle tree `h = 32` · WOTS+C `v = 80, w = 4, T = 160` · FIPS 205 addresses |
| Hash | Keccak-256 truncated to `n = 20` bytes (160-bit); SIMD-batched (AVX-512 / AVX2 / NEON) for signing & keygen |
| Lifetime | `2^32` signatures, one per leaf index (stateful: never sign twice at one leaf index) |
| Pruned keys | `[0, 2^b)` for `b <= 32`; never reuse a seed across two values of `b` |
| Keys | 40 B public key (`P || root`), 32 B secret seed |
| Message | 40 B |
| Signature | 2,264 B (4-byte big-endian leaf index first) |
| Verification | 114 Keccak-256 calls (126 permutations); works in `no_std` |

## Repository layout

- **Root crate (`lean_xmss`)**: standalone Rust implementation with zero runtime dependencies and
  an internal SIMD-accelerated `keccak256` module. Verification is `no_std`; signing uses the
  default `std` feature.
- **`asm/`**: formally verified Linux `x86_64` and `aarch64` verification assembly and
  `SHA256SUMS` from `leanEthereum/leanVM`.
- **`bindings/`**: separate Cargo workspace and language bindings using the proved Linux assembly
  verifier (falling back to pure Rust on other platforms):
  - `bindings/proved_xmss` — Linux verified assembly bridge
  - `bindings/rust` (`lean-xmss`) — ergonomic safe Rust API
  - `bindings/native` (`lean-xmss-native`) — internal C ABI static/shared library
  - `bindings/python`, `bindings/node`, `bindings/go`, `bindings/java`, `bindings/dotnet`,
    `bindings/nim`, `bindings/zig`

## Quick start

```sh
# Test core crate (release + no_std check)
cargo test --release
cargo check --no-default-features

# Test Rust safe API, proved Linux assembly differential/stress suite, and C ABI
(cd bindings && cargo test --release --workspace)
```

See [bindings/README.md](bindings/README.md) for building and testing each language binding.

## License

Dual-licensed under MIT or Apache-2.0, at your option: [LICENSE-MIT](LICENSE-MIT), [LICENSE-APACHE](LICENSE-APACHE).

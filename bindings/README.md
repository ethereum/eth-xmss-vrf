# Bindings

Internal C ABI, verified Linux XMSS/VRF assembly bridges, and language bindings for `eth-xmss-vrf`
(Python, Node.js, Go, Java, Nim, and Zig).

## Verified Linux assembly

On Linux `x86_64` and `aarch64`, all bindings verify leanXMSS signatures and leanVRF proofs using
the formally verified assembly (`formal/verified_asm/signatures-{x86_64,aarch64}.s`,
`formal/verified_asm/xmss-wrapper-{x86_64,aarch64}.s`, and
`formal/verified_asm/vrf-verify-{x86_64,aarch64}.s`, pinned by `formal/verified_asm/SHA256SUMS`
and proved in [`formal/`](../formal/README.md)). Other targets fall back to the pure Rust verifiers
in the root `eth-xmss-vrf` crate.

Building from source on Linux requires `clang` and Rust's `llvm-tools` component
(`rustup component add llvm-tools`).

## Build and test

| Binding | Command (from repository root) |
| --- | --- |
| Proved asm (`proved-xmss`, `proved-vrf`) & [C native (`eth-xmss-vrf-native`)](native/README.md) | `(cd bindings && cargo test --release --workspace)` |
| [Python (`eth-xmss-vrf`)](python/README.md) | `(cd bindings/python && uv run --extra dev pytest tests/)` |
| [Node.js (`@ethereum/eth-xmss-vrf`)](node/README.md) | `(cd bindings/node && npm install && npm run build && npm test)` |
| [Go (`ethxmssvrf`)](go/README.md) | stage static lib, then `(cd bindings/go && CGO_LDFLAGS=-Wl,--no-relax go test -v ./...)` |
| [Java (`org.ethereum.ethxmssvrf`)](java/README.md) | `gradle -p bindings/java test` |
| [Nim (`eth_xmss_vrf`)](nim/README.md) | stage static lib, then `(cd bindings/nim && nimble test -d:ethXmssVrfNativeDir=...)` |
| [Zig (`eth_xmss_vrf`)](zig/README.md) | stage static lib, then `(cd bindings/zig && zig build test -Doptimize=ReleaseSafe -Dnative-dir=...)` |

## Releases

<!-- x-release-please-start-version -->
Current release version: `0.1.0` (tag `v0.1.0`).
<!-- x-release-please-end -->

Merging the pull request maintained by [release-please](../release-please-config.json) bumps the
versions across the core crate and bindings, updates [CHANGELOG.md](../CHANGELOG.md), and creates
the `vX.Y.Z` tag.

# Bindings

Internal C ABI, verified Linux assembly bridge, and language bindings for leanXMSS signatures (Python,
Node.js, Go, Java, .NET, Nim, and Zig).

## Verified Linux assembly

On Linux `x86_64` and `aarch64`, all bindings verify leanXMSS signatures using the formally
verified assembly (`asm/signatures-{x86_64,aarch64}.s` and `asm/xmss-wrapper-{x86_64,aarch64}.s`,
pinned by `asm/SHA256SUMS`) ported from [leanVM](https://github.com/leanEthereum/leanVM). Other
targets fall back to the pure Rust verifier in the root `lean_xmss` crate.

Building from source on Linux requires `clang` and Rust's `llvm-tools` component
(`rustup component add llvm-tools`).

## Build and test

| Binding | Command (from repository root) |
| --- | --- |
| Proved asm (`proved-xmss`) & [C native (`lean-xmss-native`)](native/README.md) | `(cd bindings && cargo test --release --workspace)` |
| [Python (`py-lean-xmss`)](python/README.md) | `(cd bindings/python && uv run --extra dev pytest tests/)` |
| [Node.js (`@ethereum/lean-xmss`)](node/README.md) | `(cd bindings/node && npm install && npm run build && npm test)` |
| [Go (`leanxmss`)](go/README.md) | stage static lib, then `(cd bindings/go && CGO_LDFLAGS=-Wl,--no-relax go test -v ./...)` |
| [Java (`org.ethereum.leanxmss`)](java/README.md) | `gradle -p bindings/java test` |
| [.NET (`Ethereum.LeanXmss`)](dotnet/README.md) | `dotnet test bindings/dotnet/Ethereum.LeanXmss.slnx` |
| [Nim (`lean_xmss`)](nim/README.md) | stage static lib, then `(cd bindings/nim && nimble test -d:leanXmssNativeDir=...)` |
| [Zig (`lean_xmss`)](zig/README.md) | stage static lib, then `(cd bindings/zig && zig build test -Doptimize=ReleaseSafe -Dnative-dir=...)` |

## Releases

<!-- x-release-please-start-version -->
Current release version: `0.1.0` (tag `v0.1.0`).
<!-- x-release-please-end -->

Merging the pull request maintained by [release-please](../release-please-config.json) bumps the
versions across the core crate and bindings, updates [CHANGELOG.md](../CHANGELOG.md), and creates
the `vX.Y.Z` tag.

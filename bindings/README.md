# Bindings

Internal C ABI, verified Linux XMSS/VRF assembly bridges, and language bindings for `eth-xmss-vrf`
(Python, Node.js, Go, Java, Nim, and Zig).

## Verified Linux assembly & verification scope

On little-endian 64-bit Linux (`x86_64` and `aarch64`), all verifier bindings run the Lean 4–verified
**leanXMSS** (`xmss_verify`) and **leanVRF** (`vrf_verify`) assembly
(`formal/verified_asm/{xmss-verify,vrf-verify}-{x86_64,aarch64}.s`, pinned by
`formal/verified_asm/SHA256SUMS` and proved in [`formal/`](../formal/README.md) for functional
equivalence, memory confinement, error codes, and System V / AAPCS64 ABI preservation). Other
targets fall back to the pure Rust verifiers in the root `eth-xmss-vrf` crate.

- **Not proved in Lean 4** (covered by unit, KAT, and differential tests): Rust key generation,
  signing/proving, cache reconstruction, pure-Rust verifiers, and GPU (`wgpu`/WGSL) key generation,
  plus the trusted computing base (Lean ELF decoder, machine/ABI model, and release/artifact tooling;
  see [`formal/README.md`](../formal/README.md#trusted-computing-base-tcb)).
- **Distribution artifact verification**:
  - **Python (`eth-xmss-vrf`)**: final Linux `x86_64`/`aarch64` wheel `.so` ELFs are formally
    verified in Lean 4 in CI and on release.
  - **Node.js & Java**: Linux `x86_64`/`aarch64` shared libraries embed the verified assembly; CI
    verifies the pinned assembly and CI-built Linux shared libraries, while release workflows run
    symbol/packaging checks and functional smoke tests.
  - **Go, Nim, Zig**: link prebuilt static archives (`libeth_xmss_vrf_native.a`) containing the
    verified assembly objects; final consumer executables are linked downstream by the user's
    toolchain (see each binding README for Linux linker requirements).
  - **Python GPU (`eth-xmss-vrf-gpu`)**: GPU key generation only (no verifier; loads into
    `eth-xmss-vrf`).

Building from source on Linux requires `clang` and Rust's `llvm-tools` component
(`rustup component add llvm-tools`).

## Stateful XMSS signing

> **Warning — caller-managed state:** **leanXMSS is stateful and none of the bindings persist used
> leaf indices.** Callers must durably and atomically reserve each `leaf_index` before signing
> (including across crashes, restarts, backups, and concurrent signer instances); signing two
> different messages with the same `(seed, leaf_index)` breaks security.

## Installing prebuilt packages

All language bindings ship prebuilt native binaries for Linux (`x86_64`, `aarch64`), macOS
(`arm64`, `x86_64`), and Windows (`x86_64`; Python also ships Windows `arm64`) with no Rust
toolchain required at install time:

| Ecosystem | Distribution | Docs |
| --- | --- | --- |
| Python (3.11+) | PyPI (`eth-xmss-vrf`, `abi3` wheels) | [bindings/python/README.md](python/README.md) |
| Python GPU (3.11+) | PyPI (`eth-xmss-vrf-gpu`, optional `wgpu` keygen) | [bindings/python-gpu/README.md](python-gpu/README.md) |
| Node.js (18.17+) | npm (`@kevaundray/eth-xmss-vrf`, platform `optionalDependencies`) | [bindings/node/README.md](node/README.md) |
| Go (1.24+, cgo) | GitHub Pages static GOPROXY (`ethereum.github.io/eth-xmss-vrf/go`) | [bindings/go/README.md](go/README.md) |
| Java (25, FFM) | GitHub Pages static Maven repo (`org.ethereum:eth-xmss-vrf`) & fat JAR | [bindings/java/README.md](java/README.md) |
| Nim (2.4.4+) | Nimble subdir + auto-downloaded GitHub Release `.a` archive | [bindings/nim/README.md](nim/README.md) |
| Zig (0.16.0+) | GitHub Release tarball with bundled static archives | [bindings/zig/README.md](zig/README.md) |

## Building from source

| Binding | Command (from repository root) |
| --- | --- |
| Proved asm (`proved`) & [C native (`eth-xmss-vrf-native`)](native/README.md) | `(cd bindings && cargo test --release --workspace)` |
| [Python (`eth-xmss-vrf`)](python/README.md) | `(cd bindings/python && uv run --extra dev pytest tests/)` |
| [Python GPU (`eth-xmss-vrf-gpu`)](python-gpu/README.md) | `(cd bindings/python-gpu && uv run --extra dev pytest tests/)` |
| [Node.js (`@kevaundray/eth-xmss-vrf`)](node/README.md) | `(cd bindings/node && npm install && npm run build && npm test)` |
| [Go (`ethxmssvrf`)](go/README.md) | stage static lib, then `(cd bindings/go && CGO_LDFLAGS=-Wl,--no-relax go test -v ./...)` |
| [Java (`org.ethereum.ethxmssvrf`)](java/README.md) | `gradle -p bindings/java test` |
| [Nim (`eth_xmss_vrf`)](nim/README.md) | stage static lib, then `(cd bindings/nim && nimble test -d:ethXmssVrfNativeDir=...)` |
| [Zig (`eth_xmss_vrf`)](zig/README.md) | stage static lib, then `(cd bindings/zig && zig build test -Doptimize=ReleaseSafe -Dnative-dir=...)` |

## Releases

<!-- x-release-please-start-version -->
Current release version: `0.4.1`.
<!-- x-release-please-end -->

Merging the pull request maintained by [release-please](../release-please-config.json) bumps the
versions across the core crate and bindings, updates [CHANGELOG.md](../CHANGELOG.md), and creates
the `vX.Y.Z` tag.

# leanXMSS Signatures

## Overview

### What

A Rust cryptographic library and multi-language bindings implementing **leanXMSS**, a stateful post-quantum hash-based signature scheme over Keccak-256 (one height-32 Merkle tree over WOTS+C keys with FIPS 205 addresses).

### Why

leanXMSS provides compact, fast-to-verify post-quantum signatures designed for Ethereum consensus. The core Rust crate has zero runtime dependencies (`no_std` verification) with SIMD-accelerated batched Keccak-256/SHAKE256 for key generation and signing, while the Linux `x86_64` and `aarch64` bindings execute formally verified verification assembly from `leanVM`.

| Property | Value |
| --- | --- |
| Construction | Single Merkle tree `h = 32` · WOTS+C `v = 80, w = 4, T = 160` · FIPS 205 addresses |
| Hash | Keccak-256 truncated to `n = 20` bytes (160-bit) |
| Lifetime | `2^32` signatures (stateful: never sign two messages at the same leaf index) |
| Pruned keys | `[0, 2^b)` for `b <= 32` (never reuse a seed across two values of `b`) |
| Keys & message | 40 B public key (`P \|\| root`), 32 B secret seed, 40 B message |
| Signature | 2,264 B (4-byte big-endian leaf index first) |
| Verification | 114 Keccak-256 calls (126 permutations); `no_std` compatible |

## Installation

<!-- x-release-please-start-version -->

### Rust

Add the core crate directly from Git:

```toml
lean_xmss = { git = "https://github.com/ethereum/lean-xmss-signatures.git", tag = "v0.1.0" }
```

Or use the safe wrapper crate (`bindings/rust`, which links the formally verified Linux assembly):

```toml
lean-xmss = { git = "https://github.com/ethereum/lean-xmss-signatures.git", tag = "v0.1.0" }
```

### Python

```sh
pip install "git+https://github.com/ethereum/lean-xmss-signatures.git@v0.1.0#subdirectory=bindings/python"
```

### Node

```sh
npm i @ethereum/lean-xmss@0.1.0
```

### Java

Requires Java 25 (FFM API). See [bindings/java/README.md](bindings/java/README.md):

```kotlin
implementation("org.ethereum:lean-xmss:0.1.0")
```

### C# (.NET)

Requires .NET 10. See [bindings/dotnet/README.md](bindings/dotnet/README.md):

```sh
dotnet add package Ethereum.LeanXmss --version 0.1.0
```

### Go

Requires Go 1.24+ with cgo (and `CGO_LDFLAGS=-Wl,--no-relax` on Linux):

```sh
go get github.com/ethereum/lean-xmss-signatures/bindings/go@v0.1.0
```

### Nim

> Use the GitHub URL for Nim (`bindings/nim`, Nim 2.4.4+):

```nim
requires "https://github.com/ethereum/lean-xmss-signatures?subdir=bindings/nim#v0.1.0"
```

### Zig

Requires Zig 0.16+. See [bindings/zig/README.md](bindings/zig/README.md) for Linux linker flags (`-Doptimize=ReleaseSafe` on `x86_64`, `exe.use_lld = false` on `aarch64`):

```sh
zig fetch --save=lean_xmss "https://github.com/ethereum/lean-xmss-signatures/archive/refs/tags/v0.1.0.tar.gz"
```

<!-- x-release-please-end -->

## Building from source

This library is written in Rust and offers bindings to C, Python, Node.js, Go, Java, C# (.NET), Nim, and Zig. These bindings live in the [`bindings`](bindings/) folder.

If you only intend to modify the core cryptography, a Rust toolchain is all that is needed. For the bindings on Linux (`x86_64` and `aarch64`), building from source also requires `clang` and Rust's `llvm-tools` component (`rustup component add llvm-tools`) to assemble and verify the proved assembly in [`asm/`](asm/). Check each language's README in [`bindings/`](bindings/README.md) for language-specific prerequisites.

To build and test the core Rust crate:

```sh
cargo test --release
cargo check --no-default-features
```

To build and test the safe Rust API, proved Linux assembly differential/stress suite, and C ABI:

```sh
(cd bindings && cargo test --release --workspace)
```

## Benchmarks

Core crate benchmarks can be run by calling:

```sh
cargo bench
```

To benchmark verification comparing pure Rust against the formally verified Linux assembly:

```sh
(cd bindings && cargo bench -p lean-xmss)
```

> Note: These benchmark the underlying Rust library and verified Linux assembly. They do not account for any FFI marshaling overhead when calling from another language; in practice, that overhead is negligible compared to key generation and signing and small relative to verification.

Measured on an AMD Ryzen 9 7950X3D (Linux `x86_64`):

### Core crate (`-C target-cpu=native`, 8-lane AVX-512 Keccak)

| Operation | Mean | Median | Min | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `keygen pruned b=8` (`2^8` leaves) | 7.139 ms | 5.856 ms | 5.151 ms | 140.1 ops/s |
| `keygen pruned b=10` (`2^10` leaves) | 22.968 ms | 22.897 ms | 22.312 ms | 43.5 ops/s |
| `keygen pruned b=12` (`2^12` leaves) | 97.107 ms | 95.695 ms | 93.531 ms | 10.3 ops/s |
| `cache load b=10` | 14.29 µs | 14.14 µs | 13.77 µs | 69,979 ops/s |
| `sign (b=10)` | 31.225 ms | 29.103 ms | 23.468 ms | 32.0 ops/s |
| `verify` (pure Rust, native AVX-512) | 19.80 µs | 19.18 µs | 17.96 µs | 50,495 ops/s |

### Bindings verifier (portable `x86-64` baseline, Linux `USING_PROVED_ASM = true`)

| Verifier | Mean | Median | Min | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `lean_xmss::verify` (portable pure Rust) | 31.92 µs | 30.76 µs | 22.04 µs | 31,327 ops/s |
| `proved_xmss::verify_bytes` (verified GPR-only `x86_64` asm) | 69.57 µs | 69.67 µs | 46.52 µs | 14,374 ops/s |
| `PublicKey::verify` (safe Rust API) | 75.39 µs | 69.13 µs | 45.71 µs | 13,264 ops/s |

## Specification

This library conforms to and is tested against the [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss) specification at commit `3b90ffe0b12ca3686240cb4024d1c30a3e7bc345` (`v0.1`), and was ported from [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM) at commit `e3869eba4a948d1f9156583ae060de658f0733a7`.

## License

Licensed and distributed under either of:

- MIT license: [LICENSE-MIT](LICENSE-MIT) or <http://opensource.org/licenses/MIT>
- Apache License, Version 2.0: [LICENSE-APACHE](LICENSE-APACHE) or <http://www.apache.org/licenses/LICENSE-2.0>

at your option. These files may not be copied, modified, or distributed except according to those terms.

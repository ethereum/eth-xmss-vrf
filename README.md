# leanXMSS Signatures

Rust implementation and multi-language bindings for **leanXMSS**, a stateful post-quantum hash-based signature scheme over Keccak-256 (`h = 32`, WOTS+C `v = 80, w = 4, T = 160`, 40 B public key, 32 B seed, 40 B message, 2,264 B signature).

The core crate is `#![forbid(unsafe_code)]` with `no_std` verification, parallel CPU keygen, and optional cross-platform `wgpu` GPU keygen (`--features gpu`). On Linux `x86_64` and `aarch64`, the bindings verify using formally verified assembly in [`asm/`](asm/).

> Stateful scheme: never sign two different messages at the same leaf index, and never reuse a seed across two pruning heights `b`.

## Installation

<!-- x-release-please-start-version -->

### Rust

Core crate:

```toml
lean_xmss = { git = "https://github.com/ethereum/lean-xmss-signatures.git", tag = "v0.1.0" }
```

Safe wrapper crate (`bindings/rust`, links proved Linux assembly):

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

Requires Java 25 ([docs](bindings/java/README.md)):

```kotlin
implementation("org.ethereum:lean-xmss:0.1.0")
```

### C# (.NET)

Requires .NET 10 ([docs](bindings/dotnet/README.md)):

```sh
dotnet add package Ethereum.LeanXmss --version 0.1.0
```

### Go

Requires Go 1.24+ with cgo and `CGO_LDFLAGS=-Wl,--no-relax` on Linux ([docs](bindings/go/README.md)):

```sh
go get github.com/ethereum/lean-xmss-signatures/bindings/go@v0.1.0
```

### Nim

Requires Nim 2.4.4+ ([docs](bindings/nim/README.md)):

```nim
requires "https://github.com/ethereum/lean-xmss-signatures?subdir=bindings/nim#v0.1.0"
```

### Zig

Requires Zig 0.16+ ([docs](bindings/zig/README.md)):

```sh
zig fetch --save=lean_xmss "https://github.com/ethereum/lean-xmss-signatures/archive/refs/tags/v0.1.0.tar.gz"
```

<!-- x-release-please-end -->

## Building from source

Core cryptography only needs Rust. Building [`bindings/`](bindings/README.md) on Linux (`x86_64`/`aarch64`) also requires `clang` and `rustup component add llvm-tools`.

```sh
cargo test --release
cargo check --no-default-features
(cd bindings && cargo test --release --workspace)
```

## Benchmarks

```sh
cargo bench --bench lean_xmss                     # CPU core crate
cargo bench --features gpu --bench gpu_keygen     # GPU keygen (Vulkan / Metal / DX12)
(cd bindings && cargo bench -p lean-xmss)         # Pure Rust vs. proved Linux asm verify
```

Measured on an AMD Ryzen 9 7950X3D (16c/32t) and NVIDIA GeForce RTX 5090 (Linux `x86_64`):

| Operation | CPU (16c/32t, native) | GPU (`wgpu` / RTX 5090) |
| --- | ---: | ---: |
| `keygen b=10` (`2^10` leaves) | 24.7 ms | — |
| `keygen b=12` (`2^12` leaves) | 31.7 ms | 10.4 ms |
| `keygen b=16` (`2^16` leaves) | 193.1 ms | 10.4 ms |
| `keygen b=20` (`2^20` leaves) | ~3.1 s *(est.)* | 73.2 ms |
| `keygen b=24` (`2^24` leaves) | ~50 s *(est.)* | 1.03 s |
| `keygen b=30` (`2^30` leaves, est.) | ~52 min | ~66 s |
| `keygen b=32` (`2^32` leaves, est.) | ~3.5 hours | ~4.4 min |
| `cache load b=10` | 15.5 µs | — |
| `sign (b=10)` | 30.1 ms | — |
| `verify` (pure Rust, native) | 16.3 µs | — |
| `verify` (pure Rust, portable) | 20.0 µs | — |
| `verify` (proved `x86_64` asm) | 59.7 µs | — |

## Specification

Conforms to [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss) at commit `3b90ffe0b12ca3686240cb4024d1c30a3e7bc345` (`v0.1`).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).

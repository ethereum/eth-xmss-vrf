# leanXMSS Signatures

Rust implementation and multi-language bindings for **leanXMSS**, a stateful post-quantum hash-based signature scheme over Keccak-256 (`h = 32`, WOTS+C `v = 80, w = 4, T = 160`, 40 B public key, 32 B seed, 40 B message, 2,264 B signature).

The core crate is `#![forbid(unsafe_code)]` with `no_std` verification, parallel CPU keygen, and optional cross-platform `wgpu` GPU keygen (`--features gpu`). On Linux `x86_64` and `aarch64`, the bindings verify using formally verified assembly in [`verified_asm/`](verified_asm/), with the Lean 4 machine-code proofs in [`formal/`](formal/).

> Stateful scheme: never sign two different messages at the same leaf index, and never reuse a seed across two pruning heights `b`.

## Installation

<!-- x-release-please-start-version -->

### Rust

```toml
lean_xmss = { git = "https://github.com/ethereum/lean-xmss-signatures.git", tag = "v0.1.0" }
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

### Keygen CLI

Generate a key and tree cache (`seed.bin`, `public_key.bin`, `cache.bin`) loadable from Rust or any binding via `from_cache_bytes`:

```sh
cargo run --release -- keygen --out ./key --b 20
cargo run --release --features gpu -- keygen --out ./key --b 32 --gpu
```

## Benchmarks

```sh
RUSTFLAGS="-C target-cpu=native" cargo bench --locked --bench lean_xmss  # CPU core crate (native SIMD)
cargo bench --locked --features gpu --bench gpu_keygen  # GPU keygen (Vulkan / Metal / DX12)
(cd bindings && cargo bench -p proved-xmss)       # Pure Rust vs. proved Linux asm verify
```

### NUC14RVH-B

Measured on a **NUC14RVH-B** with an Intel Core Ultra 7 155H (16c/22t) and integrated Intel Arc Graphics (Vulkan), running Ubuntu 24.04.5 LTS (Linux `x86_64`, kernel `7.0.0-43-generic`):

- Source: [`828b375`](https://github.com/ethereum/lean-xmss-signatures/commit/828b375fa5b7d2b7939c0ab479d8f13eee75057a); Rust `1.98.0-nightly (f28ac764c 2026-06-23)`; Mesa `25.2.8`.
- `balanced` power profile, `powersave` CPU governor; benchmarks run sequentially.
- Values are the benchmark harnesses' reported means after warmup. CPU core results use `target-cpu=native` (4 Keccak SIMD lanes); the bindings benchmark uses portable Rust and confirms `USING_PROVED_ASM = true`.
- `—` means not measured. No extrapolated timings are included; the stock CPU benchmark stops at `b=16`, and the GPU benchmark stops at `b=24`.

| Operation | CPU (16c/22t, native unless noted) | GPU (`wgpu` / Intel Arc) |
| --- | ---: | ---: |
| `keygen b=8` (`2^8` leaves) | 11.36 ms | — |
| `keygen b=10` (`2^10` leaves) | 44.68 ms | — |
| `keygen b=12` (`2^12` leaves) | 69.05 ms | 45.06 ms |
| `keygen b=14` (`2^14` leaves) | 117.22 ms | 58.73 ms |
| `keygen b=16` (`2^16` leaves) | 396.56 ms | 222.25 ms |
| `keygen b=18` (`2^18` leaves) | — | 849.39 ms |
| `keygen b=20` (`2^20` leaves) | — | 3.456 s |
| `keygen b=22` (`2^22` leaves) | — | 14.153 s |
| `keygen b=24` (`2^24` leaves) | — | 20.152 s |
| `cache load b=10` | 21.57 µs | — |
| `sign (b=10)` | 61.03 ms | — |
| `verify` (pure Rust, native) | 26.64 µs | — |
| `verify + decode` (pure Rust, native) | 26.79 µs | — |
| `verify` (pure Rust, portable; bindings benchmark) | 27.43 µs | — |
| `verify_bytes` (proved `x86_64` asm; bindings benchmark) | 39.98 µs | — |

### Desktop keygen reference: RTX 5090

Historical measurements on an AMD Ryzen 9 7950X3D (16c/32t) and NVIDIA GeForce RTX 5090 (Linux `x86_64`), retained from the [previous README](https://github.com/ethereum/lean-xmss-signatures/blob/828b375fa5b7d2b7939c0ab479d8f13eee75057a/README.md#benchmarks). These were not rerun for the NUC update.

Speedup is the desktop CPU time divided by the RTX 5090 time, not a comparison against the NUC CPU. `—` means no measured value was reported; estimates are omitted.

| Operation | Ryzen 9 7950X3D (native) | RTX 5090 (`wgpu`) | GPU speedup vs. desktop CPU |
| --- | ---: | ---: | ---: |
| `keygen b=10` (`2^10` leaves) | 24.7 ms | — | — |
| `keygen b=12` (`2^12` leaves) | 31.7 ms | 10.4 ms | 3.0× |
| `keygen b=16` (`2^16` leaves) | 193.1 ms | 10.4 ms | 18.6× |
| `keygen b=20` (`2^20` leaves) | — | 73.2 ms | — |
| `keygen b=24` (`2^24` leaves) | — | 1.03 s | — |

## Specification & Formal Verification

- **Normative specification & security proofs**: [ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) ([`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/main/formal/Scheme/Spec.lean)), conforming to `v0.1`.
- **Assembly proofs**: [`formal/`](formal/README.md) proves the Linux `x86_64` and `aarch64` assembly verifiers in [`verified_asm/`](verified_asm/) against `Spec.Schemes.LeanXmss.verify` (`./formal/scripts/check.sh`).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).

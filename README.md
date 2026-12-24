# eth-xmss-vrf

Rust implementation and multi-language bindings for Ethereum's post-quantum validator primitives:

- **leanXMSS** (`eth_xmss_vrf::xmss`): stateful hash-based signature scheme over Keccak-256 (`h = 32`, WOTS+C `v = 80, w = 4, T = 160`, 40 B public key, 32 B seed, 40 B message, 2,264 B signature).
- **leanVRF** (`eth_xmss_vrf::vrf`): slotted hash-based VRF over SHAKE256 (`h = 32`, `2^32` slots, 40 B public key / output, 32 B seed, 1,320 B proof, 33 SHAKE256 permutations to verify).

The core crate is `#![forbid(unsafe_code)]` with `no_std` verification for both XMSS and VRF, parallel CPU keygen, and optional cross-platform `wgpu` GPU keygen (`--features gpu`). On Linux `x86_64` and `aarch64`, the bindings verify XMSS signatures using formally verified assembly in [`formal/verified_asm/`](formal/verified_asm/), with the Lean 4 machine-code proofs and `lake comparator` challenge in [`formal/`](formal/).

> Stateful XMSS: never sign two different messages at the same leaf index, and never reuse an XMSS seed across two pruning heights `b`.

## Installation

<!-- x-release-please-start-version -->

### Rust

```toml
eth-xmss-vrf = { git = "https://github.com/ethereum/eth-xmss-vrf.git", tag = "v0.1.0" }
```

### Python

```sh
pip install "git+https://github.com/ethereum/eth-xmss-vrf.git@v0.1.0#subdirectory=bindings/python"
```

### Node

```sh
npm i @ethereum/eth-xmss-vrf@0.1.0
```

### Java

Requires Java 25 ([docs](bindings/java/README.md)):

```kotlin
implementation("org.ethereum:eth-xmss-vrf:0.1.0")
```

### Go

Requires Go 1.24+ with cgo and `CGO_LDFLAGS=-Wl,--no-relax` on Linux ([docs](bindings/go/README.md)):

```sh
go get github.com/ethereum/eth-xmss-vrf/bindings/go@v0.1.0
```

### Nim

Requires Nim 2.4.4+ ([docs](bindings/nim/README.md)):

```nim
requires "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#v0.1.0"
```

### Zig

Requires Zig 0.16+ ([docs](bindings/zig/README.md)):

```sh
zig fetch --save=eth_xmss_vrf "https://github.com/ethereum/eth-xmss-vrf/archive/refs/tags/v0.1.0.tar.gz"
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

Generate XMSS or VRF keys and tree caches (`seed.bin`, `public_key.bin`, `cache.bin`) loadable from Rust or any binding via `from_cache_bytes`:

```sh
cargo run --release -- xmss keygen --out ./xmss-key --b 20
cargo run --release --features gpu -- xmss keygen --out ./xmss-key --b 32 --gpu
cargo run --release -- vrf keygen --out ./vrf-key --first 0 --last 1048575
```

## Benchmarks

```sh
RUSTFLAGS="-C target-cpu=native" cargo bench --locked --bench eth_xmss_vrf  # CPU core crate (XMSS + VRF)
cargo bench --locked --features gpu --bench gpu_keygen  # XMSS GPU keygen (Vulkan / Metal / DX12)
(cd bindings && cargo bench --locked -p proved-xmss --bench verify)  # Pure Rust vs. proved Linux asm verify
```

### NUC14RVH-B (XMSS)

Measured on a **NUC14RVH-B** with an Intel Core Ultra 7 155H (16c/22t) and integrated Intel Arc Graphics (Vulkan), running Ubuntu 24.04.5 LTS (Linux `x86_64`, kernel `7.0.0-43-generic`):

- `performance` system and platform profiles, `performance` CPU energy preference on all 22 logical CPUs, turbo enabled.
- Unmarked values are the benchmark harnesses' reported means after warmup. CPU core results use `target-cpu=native` (4 Keccak SIMD lanes); the bindings benchmark uses portable Rust and confirms `USING_PROVED_ASM = true`.
- `†` marks a single keygen CLI measurement, not a warmed benchmark mean. `—` means not measured.

| Operation | CPU (16c/22t, native unless noted) | GPU (`wgpu` / Intel Arc) |
| --- | ---: | ---: |
| `keygen b=8` (`2^8` leaves) | 10.77 ms | — |
| `keygen b=10` (`2^10` leaves) | 43.32 ms | — |
| `keygen b=12` (`2^12` leaves) | 65.72 ms | 45.12 ms |
| `keygen b=14` (`2^14` leaves) | 116.62 ms | 58.35 ms |
| `keygen b=16` (`2^16` leaves) | 387.90 ms | 232.05 ms |
| `keygen b=18` (`2^18` leaves) | 1.519 s † | 846.97 ms |
| `keygen b=20` (`2^20` leaves) | 5.909 s † | 3.439 s |
| `keygen b=22` (`2^22` leaves) | 23.472 s † | 14.158 s |
| `keygen b=24` (`2^24` leaves) | 94.970 s † | 20.159 s |
| `keygen b=25` (`2^25` leaves) | 207.473 s † | 40.361 s † |
| `keygen b=26` (`2^26` leaves) | 438.492 s † | 80.660 s † |
| `keygen b=27` (`2^27` leaves) | 865.408 s † | 161.274 s † |
| `cache load b=10` | 21.84 µs | — |
| `sign (b=10)` | 61.62 ms | — |
| `verify` (pure Rust, native) | 26.51 µs | — |
| `verify + decode` (pure Rust, native) | 26.64 µs | — |
| `verify` (pure Rust, portable; bindings benchmark) | 27.07 µs | — |
| `verify_bytes` (proved `x86_64` asm; bindings benchmark) | 41.85 µs | — |
| `verify` (proved `x86_64` asm, typed API; bindings benchmark) | 41.65 µs | — |
| `decode + verify` (proved `x86_64` asm; bindings benchmark) | 41.76 µs | — |

#### Large-tree extrapolations (NUC14RVH-B)

Measurements stop at `b=27`: about **14 min 25 s on CPU** and **2 min 41 s on GPU**. Extrapolating via `t(b) = t(27) × 2^(b−27)`:

| Keygen size | CPU estimate | GPU estimate |
| --- | ---: | ---: |
| `b=28` | ~28.8 min | ~5.4 min |
| `b=29` | ~57.7 min | ~10.8 min |
| `b=30` | ~115.4 min | ~21.5 min |
| `b=31` | ~230.8 min | ~43.0 min |
| `b=32` | ~461.6 min | ~86.0 min |

### Desktop keygen reference: RTX 5090 (XMSS)

Measurements on an AMD Ryzen 9 7950X3D (16c/32t) and NVIDIA GeForce RTX 5090 (Linux `x86_64`):

| Operation | Ryzen 9 7950X3D (native) | RTX 5090 (`wgpu`) | GPU speedup vs. desktop CPU |
| --- | ---: | ---: | ---: |
| `keygen b=10` (`2^10` leaves) | 24.7 ms | — | — |
| `keygen b=12` (`2^12` leaves) | 31.7 ms | 10.4 ms | 3.0× |
| `keygen b=16` (`2^16` leaves) | 193.1 ms | 10.4 ms | 18.6× |
| `keygen b=20` (`2^20` leaves) | — | 73.2 ms | — |
| `keygen b=24` (`2^24` leaves) | — | 1.03 s | — |

## Specifications & Formal Verification

- **leanXMSS specification & security proofs**: [ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) ([`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)), conforming to `v0.2`.
- **leanVRF specification**: [`doc/lean_vrf/main.tex`](doc/lean_vrf/main.tex).
- **End-to-end verifier proofs**: [`formal/`](formal/README.md) proves [`ethereum/lean-xmss-specs`](https://github.com/ethereum/lean-xmss-specs) (`(leanXMSS.Spec.scheme b).verify`) equal to `EthXmss.Spec.Schemes.LeanXmss` (`LeanXmss.verify`) and proves the Linux `x86_64` and `aarch64` XMSS assembly verifiers in [`formal/verified_asm/`](formal/verified_asm/) against `LeanXmss.verify` (all 5 headline theorems checked via [`formal/EthXmss/Challenge/`](formal/EthXmss/Challenge/) and `lake comparator` in `./formal/scripts/check.sh`).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).

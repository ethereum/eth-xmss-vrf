# eth-xmss-vrf

Rust implementation and multi-language bindings for Ethereum's post-quantum validator primitives:

- **leanXMSS** (`eth_xmss_vrf::xmss`): stateful hash-based signature scheme over Keccak-256 (`h = 32`, WOTS+C `v = 80, w = 4, T = 160`, 40 B public key, 32 B seed, 40 B message, 2,264 B signature).
- **leanVRF** (`eth_xmss_vrf::vrf`): slotted hash-based VRF over SHAKE256 (`h = 32`, `2^32` slots, 40 B public key / output, 32 B seed, 1,320 B proof, 33 SHAKE256 permutations to verify).

The core crate is `#![forbid(unsafe_code)]` with `no_std` verification for both XMSS and VRF, parallel CPU keygen, and optional cross-platform `wgpu` GPU keygen (`--features gpu`). On Linux `x86_64` and `aarch64`, the bindings verify XMSS signatures using formally verified assembly ([`formal/`](formal/README.md)).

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

Intel Core Ultra 7 155H (16c/22t) with integrated Intel Arc Graphics (Vulkan), Ubuntu 24.04 (`x86_64`, `target-cpu=native`; proved asm via bindings benchmark):

| Operation | CPU | GPU (`wgpu` / Intel Arc) |
| --- | ---: | ---: |
| `keygen b=10` (`2^10` leaves) | 43.3 ms | — |
| `keygen b=16` (`2^16` leaves) | 387.9 ms | 232.1 ms |
| `keygen b=20` (`2^20` leaves) | 5.91 s | 3.44 s |
| `keygen b=24` (`2^24` leaves) | 94.97 s | 20.16 s |
| `keygen b=27` (`2^27` leaves) | 14m 25s | 2m 41s |
| `cache load b=10` | 21.84 µs | — |
| `sign (b=10)` | 61.62 ms | — |
| `verify` (pure Rust) | 26.51 µs | — |
| `verify` (proved `x86_64` asm) | 41.65 µs | — |

Extrapolating linearly from `b=27`, a full `b=32` (`2^32`-leaf) keygen takes ~7.7 h on CPU or ~86 min on integrated Arc GPU.

### Desktop GPU reference: RTX 5090 (XMSS)

AMD Ryzen 9 7950X3D (16c/32t, `target-cpu=native`) and NVIDIA GeForce RTX 5090 (Linux `x86_64`):

| Operation | Ryzen 9 7950X3D | RTX 5090 (`wgpu`) |
| --- | ---: | ---: |
| `keygen b=12` (`2^12` leaves) | 31.7 ms | 10.4 ms |
| `keygen b=16` (`2^16` leaves) | 193.1 ms | 10.4 ms |
| `keygen b=20` (`2^20` leaves) | — | 73.2 ms |
| `keygen b=24` (`2^24` leaves) | — | 1.03 s |

## Specifications & Formal Verification

- **leanXMSS specification & security proofs**: [ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) ([`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)), conforming to `v0.2`.
- **leanVRF specification**: [`doc/lean_vrf/main.tex`](doc/lean_vrf/main.tex).
- **End-to-end verifier proofs**: [`formal/`](formal/README.md) proves the Linux `x86_64` and `aarch64` XMSS assembly verifiers in [`formal/verified_asm/`](formal/verified_asm/) equivalent to `ethereum/lean-xmss-specs` (`v0.2`), checked via `lake comparator` (`./formal/scripts/check.sh`).

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).

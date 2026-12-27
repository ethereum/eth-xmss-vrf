# eth-xmss-vrf

Rust implementation and multi-language bindings for Ethereum's post-quantum validator primitives. There are two primitives:

- **leanXMSS**: a stateful hash-based signature scheme over Keccak-256
- **leanVRF**: a hash-based indexed VRF over SHAKE256. Concretely, it is a merkle tree with 40 byte hash digests.

## Specifications

- **leanXMSS specification & security proofs**: [ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) ([`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)), conforming to `v0.2`.
- **leanVRF specification**: [`formal/EthVRF/Spec/LeanVrf.lean`](formal/EthVRF/Spec/LeanVrf.lean) (Lean 4 spec & correctness proof, cross-checked against `tests/lean_vrf/`) and [`doc/lean_vrf/main.tex`](doc/lean_vrf/main.tex).

The VRF is currently specified in this repository, since its just a merkle tree. However this will be moved in the future.

## Formal Verification

We currently prove that the Linux `x86_64` and `aarch64` XMSS assembly verifiers in [`formal/verified_asm/`](formal/verified_asm/) are equivalent to the official leanXMSS specifications. We do not guarantee that the assembly will be unchanged when linked into a larger program.

These XMSS assembly verifiers are used in the multi-language bindings.

## Installation

Prebuilt packages and native archives are published for Linux (`x86_64`, `aarch64`), macOS (`arm64`, `x86_64`), and Windows (`x86_64`). No Rust toolchain is required to install any of the language bindings.

### Rust

Requires Rust 1.88+ ([crates.io](https://crates.io/crates/eth-xmss-vrf)):

```sh
cargo add eth-xmss-vrf
```

Or in `Cargo.toml`:

<!-- x-release-please-start-version -->
```toml
eth-xmss-vrf = "0.1.0"
```
<!-- x-release-please-end -->

Optional features: `--no-default-features` for `no_std` verification, `--no-default-features --features std` for library-only `std` without the CLI, and `--features gpu` for WebGPU (`wgpu`) XMSS keygen.

### Python

Requires Python 3.11+ with prebuilt `abi3` wheels ([PyPI](https://pypi.org/project/eth-xmss-vrf/) · [docs](bindings/python/README.md)):

```sh
pip install eth-xmss-vrf
# or: uv add eth-xmss-vrf
```

### Node.js

Requires Node.js 18.17+ with prebuilt native addons ([npm](https://www.npmjs.com/package/@kevaundray/eth-xmss-vrf) · [docs](bindings/node/README.md)):

```sh
npm install @kevaundray/eth-xmss-vrf
```

### Go

Requires Go 1.24+ with cgo enabled; on Linux, pass `CGO_LDFLAGS=-Wl,--no-relax` when building or testing ([docs](bindings/go/README.md)):

<!-- x-release-please-start-version -->
```sh
go get ethereum.github.io/eth-xmss-vrf/go@v0.1.0
```
<!-- x-release-please-end -->

### Java

Requires Java 25 (FFM API); run with `--enable-native-access=ALL-UNNAMED` (or `--enable-native-access=org.ethereum.ethxmssvrf` for JPMS). See [docs](bindings/java/README.md) for Maven and direct fat JAR downloads:

<!-- x-release-please-start-version -->
```kotlin
repositories {
    maven("https://ethereum.github.io/eth-xmss-vrf/maven")
}
dependencies {
    implementation("org.ethereum:eth-xmss-vrf:0.1.0")
}
```
<!-- x-release-please-end -->

### Nim

Requires Nim 2.4.4+; automatically downloads and caches the prebuilt native archive on first build ([docs](bindings/nim/README.md)):

<!-- x-release-please-start-version -->
```nim
requires "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#v0.1.0"
```
<!-- x-release-please-end -->

### Zig

Requires Zig 0.16.0+ ([docs](bindings/zig/README.md)):

<!-- x-release-please-start-version -->
```sh
zig fetch --save=eth_xmss_vrf "https://github.com/ethereum/eth-xmss-vrf/releases/download/v0.1.0/eth-xmss-vrf-zig-0.1.0.tar.gz"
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

To run the benchmarks:

```sh
RUSTFLAGS="-C target-cpu=native" cargo bench --locked --bench eth_xmss_vrf  # CPU core crate (XMSS + VRF)
cargo bench --locked --features gpu --bench gpu_keygen  # XMSS GPU keygen (Vulkan / Metal / DX12)
(cd bindings && cargo bench --locked -p proved --bench verify)  # Pure Rust vs. proved Linux asm verify
```

### NUC 14 (XMSS)

NUC14 satisfies the requirements of EIP-7870.

Intel Core Ultra 7 155H (16c/22t) with integrated Intel Arc Graphics (Vulkan):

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

If one has a GPU, then keygen can be significantly faster. Below we show numbers on a powerful server.

AMD Ryzen 9 7950X3D (16c/32t) and NVIDIA GeForce RTX 5090:

| Operation | Ryzen 9 7950X3D | RTX 5090 (`wgpu`) |
| --- | ---: | ---: |
| `keygen b=10` (`2^10` leaves) | 25.4 ms | — |
| `keygen b=16` (`2^16` leaves) | 191.6 ms | 10.4 ms |
| `keygen b=20` (`2^20` leaves) | 2.88 s | 72.9 ms |
| `keygen b=24` (`2^24` leaves) | 45.75 s | 1.04 s |
| `keygen b=27` (`2^27` leaves) | 6m 08s | 8.48 s |
| `keygen b=30` (`2^30` leaves) | — | 1m 07s |
| `keygen b=32` (`2^32` leaves) | — | 4m 27s |
| `cache load b=10` | 15.59 µs | — |
| `sign (b=10)` | 31.77 ms | — |
| `verify` (pure Rust) | 16.18 µs | — |
| `verify` (proved `x86_64` asm) | 33.46 µs | — |

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).

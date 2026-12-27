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
npm i <TODO>
```

### Java

Requires Java 25 ([docs](bindings/java/README.md)):

```kotlin
repositories {
    maven("https://ethereum.github.io/eth-xmss-vrf/maven")
}
dependencies {
    implementation("org.ethereum:eth-xmss-vrf:0.1.0")
}
```

### Go

Requires Go 1.24+ with cgo and `CGO_LDFLAGS=-Wl,--no-relax` on Linux ([docs](bindings/go/README.md)):

```sh
go get ethereum.github.io/eth-xmss-vrf/go@v0.1.0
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

### Cross-implementation interop tests

`.github/workflows/interop.yml` runs two interop suites against both the pure-Rust core crate (via `examples/interop_helper.rs`) and the Python binding (which runs the formally verified Linux `x86_64` and `aarch64` assembly verifiers on Linux).

The leanVM suite (`tests/interop/test_leanvm.py`) is pinned to `py-lean-pq==0.26.0` (hash-locked in `bindings/python/uv.lock`, built from `leanEthereum/leanVM` tag `bindings-v0.26.0`, commit `5693a0f899bf77f02e59c567e88c8ac22302555a`, `PROTOCOL_VERSION == 13`). This matches the `hegota-devnet-2` / `consensus-specs` target (and `ethstaker-deposit-cli` PR #846, which moves off `0.25.0`'s arbitrary-N pruning to `lean-xmss-specs@v0.2` power-of-two `b` pruning):

```sh
cargo build --release --example interop_helper
(cd bindings/python && uv run --frozen --extra dev --group interop pytest -v ../../tests/interop/test_leanvm.py)
```

Failures label `[leanVM version drift]` when the installed `py-lean-pq` version or `PROTOCOL_VERSION` differs from the pin (including API signature mismatches) and `[local regression]` when `eth-xmss-vrf` disagrees with the pinned release or its pure-Rust and proved-assembly verifiers diverge. Set `ALLOW_UNPINNED_LEANVM=1` to probe a newer `py-lean-pq` release locally.

The live `ethereum/lean-xmss-specs@v0.2` differential suite (`tests/interop/test_lean_xmss_specs.py`) is pinned to `85ea0cc29991a8fd3a25fc9ccba0f1282253f468` (matching `formal/lake-manifest.json`) and takes about two minutes locally because `evm/xmss.py` runs `b = 10` and `b = 11` in pure Python:

```sh
git clone https://github.com/ethereum/lean-xmss-specs.git /tmp/lean-xmss-specs
git -C /tmp/lean-xmss-specs checkout 85ea0cc29991a8fd3a25fc9ccba0f1282253f468
cargo build --release --example interop_helper
(cd bindings/python && LEAN_XMSS_SPECS_DIR=/tmp/lean-xmss-specs uv run --frozen --extra dev pytest -v ../../tests/interop/test_lean_xmss_specs.py)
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

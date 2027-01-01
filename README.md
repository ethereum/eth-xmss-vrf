# eth-xmss-vrf

Rust implementation and multi-language bindings for Ethereum's post-quantum validator primitives. There are two primitives:

- **leanXMSS**: a stateful hash-based signature scheme over Keccak-256
- **leanVRF**: a hash-based indexed VRF over SHAKE256. Concretely, it is a merkle tree with 40 byte hash digests.

## Specifications

- **leanXMSS specification & security proofs**: [ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) ([`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)), conforming to `v0.2`.
- **leanVRF specification**: [`formal/EthVRF/Spec/LeanVrf.lean`](formal/EthVRF/Spec/LeanVrf.lean)

The VRF is currently specified in this repository, since its just a merkle tree. However this will be moved in the future.

## Stateful XMSS Signing

> **Warning — caller-managed state:** **leanXMSS is a stateful signature scheme and this library does not track or persist used leaf indices.** Before signing, callers must durably and atomically reserve each `leaf_index` (including across crashes, restarts, backup restores, and concurrent signer instances). Signing two different messages with the same `(seed, leaf_index)` breaks security.

## Formal Verification

Lean 4 proofs in [`formal/`](formal/README.md) establish the following verification boundary:

- **Proved in Lean 4**: the pinned Linux `x86_64` and `aarch64` **leanXMSS** (`xmss_verify`) and **leanVRF** (`vrf_verify`) verification assembly in [`formal/verified_asm/`](formal/verified_asm/) — covering functional equivalence to the specifications, memory confinement / write framing, error codes, and System V / AAPCS64 ABI preservation.
- **Not proved in Lean 4**: Rust key generation, signing/proving, cache reconstruction, pure-Rust verifiers, and GPU (`wgpu`/WGSL) key generation (all covered by unit, KAT, and differential tests), as well as the trusted computing base (normative specs, Kraken operational semantics, Lean machine/ABI models, Lean ELF64 decoder/validator, and release/artifact tooling — see [`formal/README.md`](formal/README.md#trusted-computing-base-tcb)).

How the verified assembly reaches published packages today:

| Ecosystem / Package | Linux `x86_64` & `aarch64` Verifier | Distribution Artifact Verification |
| --- | --- | --- |
| Python (`eth-xmss-vrf`) | Verified `xmss_verify` & `vrf_verify` asm | Final Linux `x86_64`/`aarch64` wheel `.so` ELFs are formally verified in Lean 4 in CI and on release |
| Node.js (`@kevaundray/eth-xmss-vrf`) & Java (`org.ethereum:eth-xmss-vrf`) | Verified `xmss_verify` & `vrf_verify` asm | Shared libraries embed the verified assembly; CI checks the pinned assembly and CI-built Linux shared libraries, while release workflows run symbol/packaging checks and functional smoke tests |
| Go, Nim, Zig | Verified `xmss_verify` & `vrf_verify` asm | Link prebuilt static archives (`libeth_xmss_vrf_native.a`) containing the verified assembly objects; final executables are linked downstream by the user's toolchain |
| Rust (`crates.io`, `eth-xmss-vrf`) | Pure Rust (`no_std`-compatible) | Pure Rust implementation (does not link the verified Linux assembly) |
| Python GPU (`eth-xmss-vrf-gpu`) | None (GPU keygen only) | Key generation only; loads `(public_key, cache)` into `eth-xmss-vrf` |

Non-Linux targets (macOS, Windows) in the multi-language bindings fall back to the pure Rust verifiers.

## Installation

Prebuilt packages and native archives are published for Linux (`x86_64`, `aarch64`), macOS (`arm64`, `x86_64`), and Windows (`x86_64`). No Rust toolchain is required to install any of the language bindings.

### Rust

```sh
cargo add eth-xmss-vrf
```

Or in `Cargo.toml`:

<!-- x-release-please-start-version -->
```toml
eth-xmss-vrf = "0.8.0"
```
<!-- x-release-please-end -->

### Python

```sh
pip install eth-xmss-vrf
# or: uv add eth-xmss-vrf
```

For GPU-accelerated leanXMSS and leanVRF key generation via WebGPU (`wgpu`), install the companion [`eth-xmss-vrf-gpu`](bindings/python-gpu/README.md) package (`pip install "eth-xmss-vrf[gpu]"`).

### Node.js

```sh
npm install @kevaundray/eth-xmss-vrf
```

### Go

<!-- x-release-please-start-version -->
```sh
go get ethereum.github.io/eth-xmss-vrf/go@v0.8.0
```
<!-- x-release-please-end -->

### Java

<!-- x-release-please-start-version -->
```kotlin
repositories {
    maven("https://ethereum.github.io/eth-xmss-vrf/maven")
}
dependencies {
    implementation("org.ethereum:eth-xmss-vrf:0.8.0")
}
```
<!-- x-release-please-end -->

### Nim

<!-- x-release-please-start-version -->
```nim
requires "https://github.com/ethereum/eth-xmss-vrf?subdir=bindings/nim#nim-v0.8.0"
```
<!-- x-release-please-end -->

(`#nim-v<version>` checksum-pinned tags begin with the next release; `#v0.4.1` uses the legacy unverified archive downloader unless you pass `-d:ethXmssVrfNativeDir=DIR`.)

### Zig

<!-- x-release-please-start-version -->
```sh
VERSION=0.8.0
zig fetch --save=eth_xmss_vrf "https://github.com/ethereum/eth-xmss-vrf/releases/download/v${VERSION}/eth-xmss-vrf-zig-${VERSION}.tar.gz"
```
<!-- x-release-please-end -->

## Building from source

```sh
cargo test --release
cargo check --no-default-features
(cd bindings && cargo test --release --workspace)
```

### Keygen CLI

Generate XMSS or VRF keys and tree caches (`seed.bin`, `public_key.bin`, `cache.bin`) loadable from Rust or any binding via `from_cache_bytes`:

```sh
cargo run --release --features cli -- xmss keygen --out ./xmss-key --b 20
cargo run --release --features cli,gpu -- xmss keygen --out ./xmss-key --b 32 --gpu
cargo run --release --features cli -- vrf keygen --out ./vrf-key --first 0 --last 1048575
cargo run --release --features cli,gpu -- vrf keygen --out ./vrf-key --gpu
# Pass `--threads <N>` to cap CPU worker threads (defaults to available parallelism):
cargo run --release --features cli -- xmss keygen --out ./xmss-key --b 20 --threads 8
# Progress (percentage, elapsed, ETA) is auto-enabled on interactive terminals; pass `--progress`
# to force newline-delimited updates when piped, or `--no-progress` to suppress them:
cargo run --release --features cli -- xmss keygen --out ./xmss-key --b 20 --progress
```

> **Warning: authenticate the public key before loading a cache.** `from_cache_bytes` checks that the cache matches the public key it is given, not that its Merkle root is the one generated from the seed. If both files are replaced together, they still match, and a leanXMSS key loaded from them can be made to reuse a one-time key. The CLI output files carry no integrity protection. Use a public key from a trusted source, such as an [ERC-8519](https://eips.ethereum.org/EIPS/eip-8519) keystore: its checksum covers the leanXMSS public key and the VRF root, and cannot be recomputed without the password.

## Benchmarks

To run the benchmarks:

```sh
RUSTFLAGS="-C target-cpu=native" cargo bench --locked --bench eth_xmss_vrf  # CPU core crate (XMSS + VRF)
cargo bench --locked --features gpu --bench gpu_keygen  # XMSS + VRF GPU keygen (Vulkan / Metal / DX12)
(cd bindings && cargo bench --locked -p proved --bench verify)  # Pure Rust vs. proved Linux asm verify
```

### GPU tuning for leanXMSS

The first hardware-backed XMSS call on a `GpuKeygen` context checks for a cached configuration.
On a miss, it times the portable shader and two streamed WOTS+C variants at 64, 128 and 256
threads per first-pass workgroup. One uses the original streamed chain digest. The other
uses [Keccak lane complementing](https://keccak.team/files/Keccak-implementation-3.2.pdf#page=14)
to reduce bitwise negations while computing the same 24 rounds. Each backend also tries
a specialized variant at all three widths. Vulkan pairs round constants and uses integer
multiply-adds for bitwise inversion. DX12 uses indexed state access and two chains per
iteration. Metal combines the portable chain digest with streamed leaf generation and reduction.
Metal also tries a 64-thread variant that processes one chain at a time with indexed state
access, lane complementing and paired round constants.
Software adapters keep the portable path. Opening a context and running leanVRF skip calibration.

Calibration starts with one public subtree and estimates a batch cap before running the
full reference. It targets submissions of at most 500 ms, down to one subtree, and never
exceeds the device's existing batch limit. On slow adapters it compares kernels at the
reduced cap to limit calibration time.

Calibration checks sampled reference nodes on the CPU using the caller's verification thread
count. It checks every candidate node against the reference and polls for cancellation without
reporting artificial progress. During key generation the CPU verifies the previous batch while
the GPU runs the next one. To estimate steady-state time per node, the tuner divides the slower
of a GPU batch and a CPU subtree check by the number of nodes in the batch.

The portable shader at the measured cap wins unless a candidate reduces the median time per
node by at least 5%. Among qualifying results within 2% of the fastest, the tuner prefers fewer
workgroups per node, then larger batches for the same shader. Heavy CPU or GPU load can affect
the decision.

Each cache file stores only the kernel, workgroup width when applicable, and batch size. The
filename depends on adapter and driver information reported by wgpu, backend, platform, crate
version, shader sources and verification thread count. Each cached optional kernel must pass a
CPU check before processing a caller's seed. For both portable and tuned shaders, the CPU
cross-checks a varying node in every batch, including a final partial batch, plus the first
and last nodes when distinct.

- The cache lives in `eth-xmss-vrf` under `%LOCALAPPDATA%` on Windows, `~/Library/Caches` on macOS
  or `$XDG_CACHE_HOME` (default `~/.cache`) on Linux. Delete the matching `xmss-*.txt` file and
  reopen the context to calibrate again.
- Set `ETH_XMSS_VRF_GPU_CACHE_DIR` to an absolute directory to override the location. An empty
  value or an unavailable directory leaves the selection in memory for the life of the context.
- Set `ETH_XMSS_VRF_GPU_AUTOTUNE=0` before first use to skip calibration and the cache and keep
  the portable shader and original batch size.

Run these release tests separately on an idle hardware GPU. The first bypasses the tuning
cache, alternates seven comparisons over the last `2^21` leaves and checks every output.
It times GPU dispatch and readback alone. The second uses normal selection for a `b=29`
key, times key generation including per-batch CPU checks after calibration and verifies a
signature at the last leaf.

```sh
cargo test --release --locked --features gpu --lib bench_xmss_autotune -- --ignored --nocapture
cargo test --release --locked --features gpu --lib bench_xmss_sustained -- --ignored --nocapture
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

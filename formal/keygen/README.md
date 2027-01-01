# Key generation: from the Rust source to the specification

Lean 4 proofs that leanXMSS key generation in [`src/xmss/keygen.rs`](../../src/xmss/keygen.rs)
computes `leanXMSS.Spec.keygen` of
[`lean-xmss-specs`](https://github.com/ethereum/lean-xmss-specs) `v0.2`.

The proofs in [`formal/`](../README.md) are about the assembly of the verifiers.
This package is about Rust source.
[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) are tools that translate Rust to Lean:
Charon reads the crate through the compiler, and Aeneas writes each function as a Lean function.
They run on a patched copy of the crate, and the theorems are about the functions they write.

```text
src/keccak/scalar.rs, src/xmss/{primitives,fused,keygen,verify}.rs
   |  extraction/patches/        six patches, tested against the crate
   v
.extract/crate
   |  Charon, Aeneas
   v
EthXmssKeygen/Code/{Types,Funs}.lean
   |  EthXmssKeygen/Proofs/      checked by Lean
   v
leanXMSS.Spec.keygen
```

## What is proved

Except for the last three of the table, each theorem says that the Rust function returns a value on
every input that meets its stated conditions.
It therefore also excludes a panic, an overflow, an index out of bounds and an endless loop.
For loading a cache, `cache_total` gives that guarantee.

The statements are in [`EthXmssKeygen/Statements/`](EthXmssKeygen/Statements/).
Those about code that hashes in batches of width `W` hold for every `W >= 1`.
The specification asks an oracle for each permutation, and the theorems hold for every oracle that
answers a forward permutation as Keccak-f[1600].

| Theorem | Rust function | Statement |
| --- | --- | --- |
| `keccakF_spec` | `keccak_f` | It is Keccak-f[1600]. |
| `hash3_spec`, `shake3_spec` | the scalar sponges | They are Keccak-256 and SHAKE256. |
| `wotsLeaves_spec` | `wots_leaves_fused` | Entry `i` is the one-time public key of leaf `first + i`. |
| `merkleNodes_spec` | `xmss_merkle_nodes` | Entry `i` is the hash of children `2i` and `2i + 1`. |
| `keyValues_spec` | `key_values` | The public parameter and the randomizer's secret are the specification's. |
| `surrogate_spec`, `node_spec` | `surrogate`, `node` | Each is the specification's function for that value. |
| `subtree_spec` | `subtree` | It rebuilds levels 0 to 13 under any leaf of the key, for a signature's path. |
| `cachedSubtreeRoot_spec` | `cached_subtree_root` | It is the node of level 13. |
| **`fromSeed_spec`** | `SecretKey::from_seed` | **For every seed and every `b <= 32`, it returns the specification's key.** |
| `fromSeed_rejects` | `SecretKey::from_seed` | For every `b > 32`, it returns the error that names `b`. |
| `cache_roundTrip` | `cache_to_bytes`, `from_cache_bytes` | A saved key loads back unchanged. |
| `cache_bytes` | `cache_to_bytes` | The bytes are the leaf range, then the nodes of level 13. |
| `cache_total` | `from_cache_bytes` | It returns on all bytes, and an accepted key has the caller's seed and public key. |
| `cache_rejects` | `from_cache_bytes` | Its only error is `InvalidCache`. |
| `cache_canonical` | both | An accepted cache is the exact bytes that the key saves. |
| `cache_binding` | `from_cache_bytes` | With a generated key's public key: that key, or a hash collision. |

### Example: `b = 0`

The tree has one leaf, and 32 spine levels above it.

- The specification stores levels 0 to 32. Levels 0 to 31 hold two nodes: node 0, and a surrogate
  for the missing half. Level 32 holds the root alone.
- The Rust code stores levels 13 to 32, with node 0 alone, and recomputes the surrogates.

So the two keys are not the same data, and `Matches` in
[`Statements/Keygen.lean`](EthXmssKeygen/Statements/Keygen.lean) says how they correspond: same
public key bytes, seed, public parameter, randomizer's secret, root and pruning, and each stored
Rust level is the specification's level without the surrogate.

## What is trusted

1. Lean's kernel, with the axioms `propext`, `Quot.sound` and `Classical.choice` only.
2. The specification, and the statements in `EthXmssKeygen/Statements/`.
3. Charon and Aeneas (`b89ab1e`), and the model of Rust in Aeneas's Lean library.
4. [`Code/FunsExternal.lean`](EthXmssKeygen/Code/FunsExternal.lean) and
   [`Code/TypesExternal.lean`](EthXmssKeygen/Code/TypesExternal.lean): hand-written models of 16
   functions and one type of the standard library that Aeneas's library lacks.
5. [`extraction/patches/`](extraction/patches/): each patch says what it changes and why the result
   stays the same. They are tested, not proved.
6. The RustCrypto crates. The published key generation permutes with the SIMD backends of `keccak`,
   and hashes its small inputs with `sha3`. The extracted code uses `src/keccak/scalar.rs` for both.
   Trusted: `keccak` is Keccak-f[1600] on each lane, and `sha3` is Keccak-256 and SHAKE256.
7. The work queue of `src/keygen.rs`. The published `from_seed` calls `from_seed_with_options` with
   the default options, which computes the nodes of level 13 on that queue, each from its own index.
   The extracted `from_seed` computes them in a loop.
   Trusted: with the default options, the queue fills every entry and returns no error.
8. `rustc`, the allocator, and enough memory: allocation does not fail in the model.

## What is not covered

- Side channels, and the wiping of secrets.
- Signing, options other than the default, cancellation, progress reports, and key generation on a
  GPU.
- The security of the scheme, which `lean-xmss-specs` proves for the specification.

## How the patches are tested

[`extraction/differential/`](extraction/differential/) runs the patched crate against the crate of
this repository, with overflow checks on.

- Keys: the public key, the randomizer's secret, the leaf range and the cache, for `b` from 0 to 6
  at widths 1, 2, 3, 4, 8 and 11, and for `b` from 10 to 15 at widths 3 and 8.
- Errors: four values of `b` above 32.
- Loading: valid and damaged caches, for `b` equal to 0, 3 and 14.

It does not run `b` from 7 to 9 or from 16 to 32, and CI runs it on x86-64 only.

[`extraction/mutations.py`](extraction/mutations.py) breaks the patched code in 20 places, one at a
time, and requires that the test fails each time.

## Running it

The proofs need `elan`, and `bubblewrap` for the comparator:

```sh
cd formal/keygen
lake exe cache get
lake build
lake comparator --config comparator.json
```

`lake comparator` checks that [`Proofs/Main.lean`](EthXmssKeygen/Proofs/Main.lean) proves exactly
the theorems of [`Challenge.lean`](EthXmssKeygen/Challenge.lean), which imports no proof.

The extraction needs Linux on x86-64, `curl`, `patch`, `python3`, `rustup`, and the toolchain that
Charon pins:

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal \
  --component rustc-dev,llvm-tools,rust-src,miri
./extraction/extract.sh --check    # Code/ is what the source extracts to
cargo test --manifest-path extraction/differential/Cargo.toml
python3 extraction/mutations.py
```

When the Rust source changes, a patch may stop applying, and `prepare.sh` then fails.
Refresh the patch, run `extract.sh` without `--check`, and repair the proofs that break.

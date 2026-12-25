# Formal Verification

Lean 4 proofs (using [Kraken](https://github.com/kevaundray/kraken)) establishing the end-to-end
chain from the normative specification in
[ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs) (`v0.2`) to the pinned
Linux `x86_64` and `aarch64` assembly verifiers in [`verified_asm/`](verified_asm/) and the linked
ELF shared libraries shipped by the bindings.

## Normative Specification & Security Proofs

The authoritative leanXMSS specification and SUF-CMA security proof live in
**[ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs)** (`v0.2`):

- Normative scheme spec: [`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)
- Security proofs: [`formal/README.md`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/README.md)
- Reference EVM verifier & Python signer: [`evm/`](https://github.com/ethereum/lean-xmss-specs/tree/v0.2/evm)

## Package Layout

Everything lives in a single Lake package ([`lakefile.toml`](lakefile.toml)) under the `EthXmss.*`
and `EthVRF.*` namespaces (avoiding module-root collisions with `ethereum/lean-xmss-specs` and
other dependencies):

### `EthXmss/`

- **[`EthXmss/Challenge/`](EthXmss/Challenge/)** & **`comparator-{spec,x64,arm}.json`** — imports
  only `EthXmss.Statements.*` (no `Proofs/` imports) and states the headline XMSS theorems across
  three modules (x86-64 and AArch64 are separate because Kraken defines the same root names per
  architecture). `lake comparator` independently verifies in a `bwrap` sandbox that the proof
  modules (`EthXmss.Proofs.SpecEquiv`, `EthXmss.Proofs.XmssAsm.{X64,Arm}`) prove those exact
  theorem types using only `[propext, Quot.sound, Classical.choice]`:
  1. `SpecEquiv.verify_eq_spec` — `(leanXMSS.Spec.scheme b).verify` from `ethereum/lean-xmss-specs`
     (`v0.2`) agrees with `LeanXmss.verify` for every pruning height `b ≤ 32` under concrete
     `Keccak-f[1600]`.
  2. `XmssAsm.{X64,Arm}.xmss_verify`, `xmss_verify_checked` — memory-confined and full-memory
     functional correctness, write framing, and System V / AAPCS64 ABI preservation of the core
     verifier and the C-ABI `xmss_verify_checked` entry point used by all bindings.
  3. `XmssAsm.{X64,Arm}.linked_elf_verify_confined` — any raw ELF64 binary accepted by
     `verify{X64,Arm}Elf` satisfies the confined verification theorems.
- **`EthXmss/Spec/`** — pure Lean verifier specification (`LeanXmss.verify`).
- **`EthXmss/Model/`** — definitions-only machine models
  ([`Memory.lean`](EthXmss/Model/Memory.lean), [`X64.lean`](EthXmss/Model/X64.lean),
  [`Arm.lean`](EthXmss/Model/Arm.lean) — ~250 lines total, zero proofs).
- **`EthXmss/Asm/`** — pinned rustc assembly ingestion (`Ingest/`) and ingested x86-64/AArch64
  programs (`X64/`, `Arm/`), cross-checked byte-for-byte by [`scripts/faithful.sh`](scripts/faithful.sh).
- **`EthXmss/Elf/`** — pure Lean linked-ELF64 parser, x86-64/AArch64 instruction decoders, and
  validators (`verifyX64Elf`, `verifyArmElf`, `mkX64Host`, `mkArmHost`).
- **`EthXmss/Statements/`** — all headline theorem statements (`SpecEquiv.lean`, `CAbi.lean`,
  `{X64,BinaryX64,Arm,BinaryArm}.lean`).
- **`EthXmss/Proofs/`** — all proofs (`SpecEquiv.lean`, `XmssAsm/`, `Elf/`, `Fast/`, `Native*`,
  and verification CLIs in `Cli/`).
- **`verified_asm/`** — pinned rustc 1.99.1 assembly artifacts (`SHA256SUMS`), plus
  [`verified_asm/entry.rs`](verified_asm/entry.rs) and [`scripts/gen-asm.sh`](scripts/gen-asm.sh)
  to emit clean scalar x86-64 and AArch64 assembly directly from `eth-xmss-vrf` in zero-dependency
  `no_std` mode (does not overwrite the pinned `.s` files until proofs are ported).

### `EthVRF/`

- **`EthVRF/Spec/`** — executable Lean 4 specification of leanVRF over SHAKE256
  ([`Shake.lean`](EthVRF/Spec/Shake.lean), [`LeanVrf.lean`](EthVRF/Spec/LeanVrf.lean)), matching
  [`doc/lean_vrf/main.tex`](../doc/lean_vrf/main.tex) and `src/vrf/mod.rs`.
- **`EthVRF/Statements/Correctness.lean`** & **[`EthVRF/Challenge/Correctness.lean`](EthVRF/Challenge/Correctness.lean)** (`comparator-vrf.json`) — states `LeanVrf.VerifyProveCorrect` (for every seed, every pruned or full slot range `[first, last]` within `0..2^32 - 1`, and every `slot ∈ [first, last]`, `verifyBytes` accepts `proveBytes` against `publicKeyBytes`).
- **`EthVRF/Proofs/`** — proves `LeanVrf.verify_prove_correct` (checked by `lake comparator --config comparator-vrf.json`) and provides `check-vrf-kat`, which cross-checks `publicKeyBytes`, `proveBytes`, and `verifyBytes` against all 15 shared vectors in `tests/lean_vrf/`.

## How the Pinned Assembly Is Checked

1. **Comparator check** (`lake comparator --config comparator-{spec,x64,arm,vrf}.json`): sandboxed
   check of [`EthXmss/Challenge/`](EthXmss/Challenge/) and
   [`EthVRF/Challenge/Correctness.lean`](EthVRF/Challenge/Correctness.lean) against the proof
   modules for statement equality, axioms, and kernel acceptance.
2. **Ingest faithfulness** ([`scripts/faithful.sh`](scripts/faithful.sh)):
   Kraken re-prints the ingested Lean programs (`print-rustc-code-{x64,arm}`), assembles both the
   re-printed assembly and `verified_asm/{signatures,xmss-wrapper}-{x86_64,aarch64}.s` with `clang`, and
   checks byte-for-byte and relocation equality via `compare.py`.
3. **Known-answer tests** (`check-xmss-bytes-kat` & `check-vrf-kat`): cross-checks `LeanXmss.verify`
   and `LeanVrf.{publicKeyBytes, proveBytes, verifyBytes}` against
   [`tests/lean_xmss/`](../tests/lean_xmss/) (23 vectors) and
   [`tests/lean_vrf/`](../tests/lean_vrf/) (15 vectors).
4. **Linked-ELF verification** (`check-linked-elf-xmss-{x64,arm}`): pure Lean ELF64 parser and
   x86-64/AArch64 instruction decoder that verifies the compiled `libeth_xmss_vrf_native.so` directly
   from raw bytes.

> Note: `verified_asm/signatures-{x86_64,aarch64}.s` and `verified_asm/xmss-wrapper-{x86_64,aarch64}.s` are pinned
> rustc 1.99.1 fat-LTO artifacts (compiled without SIMD/FP registers because Kraken models
> general-purpose registers only). Changing the Rust verifier does not automatically re-prove new
> assembly — updating `verified_asm/*.s` requires updating the corresponding basic-block proofs in
> `Proofs/lean_sig_asm/`.

## Running the Proofs

Requires Lean 4 (`elan`, toolchain `leanprover/lean4:v4.36.0` from `lean-toolchain`), `clang`,
`bubblewrap` (`bwrap`), and `python3`:

```sh
./formal/scripts/check.sh
```

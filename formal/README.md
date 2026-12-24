# Formal Verification

Lean 4 machine-code proofs (using [Kraken](https://github.com/kevaundray/kraken)) that the pinned
Linux `x86_64` and `aarch64` assembly verifiers in [`verified_asm/`](../verified_asm/) implement leanXMSS
verification (`Spec.Schemes.LeanXmss.verify`), preserve the calling convention, and only touch
their stack frame and documented read-only input regions.

## Normative Specification & Security Proofs

The authoritative leanXMSS specification and SUF-CMA security proof live in
**[ethereum/lean-xmss-specs](https://github.com/ethereum/lean-xmss-specs)** (`v0.2`):

- Normative scheme spec: [`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/Scheme/Spec.lean)
- Security proofs: [`formal/README.md`](https://github.com/ethereum/lean-xmss-specs/blob/v0.2/formal/README.md)
- Reference EVM verifier & Python signer: [`evm/`](https://github.com/ethereum/lean-xmss-specs/tree/v0.2/evm)

[`Spec/Schemes/LeanXmss.lean`](Spec/Schemes/LeanXmss.lean) states the pure Lean verifier
specification (`LeanXmss.verify`) that the machine-code proofs target.
[`SpecEquiv/Statement.lean`](SpecEquiv/Statement.lean) states its equivalence to the normative
specification from `ethereum/lean-xmss-specs` (`v0.2`), proved in
[`Proofs/spec_equiv/SpecEquivProof.lean`](Proofs/spec_equiv/SpecEquivProof.lean).

## What Is Proved

Every exported theorem is pinned by `#guard_msgs` to Lean's three standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`):

- [`SpecEquiv/Statement.lean`](SpecEquiv/Statement.lean) &
  [`Proofs/spec_equiv/SpecEquivProof.lean`](Proofs/spec_equiv/SpecEquivProof.lean) (normative spec ↔ local pure spec):
  - `SpecEquiv.verify_eq_spec_of_impl : VerifyEqSpec` — for **any** oracle implementation whose
    forward permutation is concrete `Keccak-f[1600]` (independent of coins or inverse queries),
    `leanXMSS.Spec.verify` from `ethereum/lean-xmss-specs` (`v0.2`) equals `LeanXmss.verify`.
  - `SpecEquiv.verify_eq_spec` — concrete specialization for `keccakFImpl`.
  - `SpecEquiv.scheme_verify_eq_spec : SchemeVerifyEqSpec` — same equivalence for
    `(leanXMSS.Spec.scheme b).verify` across every pruning height `b ≤ 32`.
- [`Proofs/lean_sig_asm/XmssAsm/X64.lean`](Proofs/lean_sig_asm/XmssAsm/X64.lean) (local pure spec ↔ x86-64 binary):
  - `XmssAsm.X64.theorems_hold` — functional correctness, memory confinement, and System V ABI
    preservation of `xmss_verify`, `xmss_verify_bool`, and `xmss_verify_checked` on x86-64.
  - `XmssAsm.X64.linkedElfVerifyConfined` — any raw ELF64 binary accepted by the pure Lean
    validator `verifyX64Elf` satisfies the confined verification theorems.
- [`Proofs/lean_sig_asm/XmssAsm/Arm.lean`](Proofs/lean_sig_asm/XmssAsm/Arm.lean) (local pure spec ↔ AArch64 binary):
  - `XmssAsm.Arm.theorems_hold` — functional correctness, memory confinement, and AAPCS64 ABI
    preservation of `xmss_verify`, `xmss_verify_bool`, and `xmss_verify_checked` on AArch64.
  - `XmssAsm.Arm.linkedElfVerifyConfined` — linked ELF64 binary theorem for AArch64.

## How the Pinned Assembly Is Checked

1. **Ingest faithfulness** ([`scripts/faithful.sh`](scripts/faithful.sh)):
   Kraken re-prints the ingested Lean programs (`print-rustc-code-{x64,arm}`), assembles both the
   re-printed assembly and `verified_asm/{signatures,xmss-wrapper}-{x86_64,aarch64}.s` with `clang`, and
   checks byte-for-byte and relocation equality via `compare.py`.
2. **Known-answer tests** (`check-xmss-bytes-kat`): cross-checks `LeanXmss.verify` and the byte
   model against [`tests/lean_xmss/known_answer.hex`](../tests/lean_xmss/known_answer.hex),
   [`tests/lean_xmss/known_answer_rejects.hex`](../tests/lean_xmss/known_answer_rejects.hex), and
   derived single-byte mutations (23 vectors total).
3. **Linked-ELF verification** (`check-linked-elf-xmss-{x64,arm}`): pure Lean ELF64 parser and
   x86-64/AArch64 instruction decoder that verifies the compiled `libeth_xmss_vrf_native.so` directly
   from raw bytes.

> Note: `verified_asm/signatures-{x86_64,aarch64}.s` and `verified_asm/xmss-wrapper-{x86_64,aarch64}.s` are pinned
> rustc 1.99.1 fat-LTO artifacts (compiled without SIMD/FP registers because Kraken models
> general-purpose registers only). Changing the Rust verifier does not automatically re-prove new
> assembly — updating `verified_asm/*.s` requires updating the corresponding basic-block proofs in
> `Proofs/lean_sig_asm/`.

## Running the Proofs

Requires Lean 4 (`elan`, toolchain `leanprover/lean4:v4.36.0` from `lean-toolchain`), `clang`, and
`python3`:

```sh
./formal/scripts/check.sh
```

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
  2. `XmssAsm.{X64,Arm}.xmss_verify` — memory-confined and full-memory functional correctness,
     write framing (3,584 B stack on x86-64, 3,456 B on AArch64), invalid-argument error codes
     (`2..7`), and System V / AAPCS64 ABI preservation of the single C-ABI `xmss_verify` entry
     point used by all bindings.
  3. `XmssAsm.{X64,Arm}.linked_elf_verify_confined` — any raw ELF64 binary accepted by
     `verify{X64,Arm}Elf` satisfies the confined verification theorems.
- **`EthXmss/Spec/`** — pure Lean verifier specification (`LeanXmss.verify`).
- **`EthXmss/Model/`** — definitions-only machine and ABI models
  ([`Memory.lean`](EthXmss/Model/Memory.lean), [`X64.lean`](EthXmss/Model/X64.lean),
  [`Arm.lean`](EthXmss/Model/Arm.lean) — ~330 lines total under `EthXmss.Model`,
  `EthXmss.Model.X64`, and `EthXmss.Model.Arm`). This directory **is part of the trusted computing
  base**; it is kept definitions-only so an auditor can inspect every line of the ABI/memory model
  without wading through proofs.
- **`EthXmss/Asm/`** — pinned rustc assembly ingestion (`Ingest/`) and ingested x86-64/AArch64
  programs (`X64/`, `Arm/`), cross-checked byte-for-byte by [`scripts/faithful.sh`](scripts/faithful.sh).
- **`EthXmss/Elf/`** — pure Lean linked-ELF64 parser, x86-64/AArch64 instruction decoders, and
  validators (`verifyX64Elf`, `verifyArmElf`, `mkX64Host`, `mkArmHost`).
- **`EthXmss/Statements/`** — all headline theorem statements (`SpecEquiv.lean`, `CAbi.lean`,
  `{X64,BinaryX64,Arm,BinaryArm}.lean`).
- **`EthXmss/Proofs/`** — all proofs (`SpecEquiv.lean`, `Common/`, `X64/`, `Arm/`, `XmssAsm/`,
  `Elf/`, and verification CLIs in `Cli/`).
- **`verified_asm/`** — pinned rustc 1.99.1 assembly artifacts (`SHA256SUMS`: XMSS
  `xmss-verify-{x86_64,aarch64}.s` and VRF `vrf-verify-{x86_64,aarch64}.s`), plus
  [`verified_asm/xmss_entry.rs`](verified_asm/xmss_entry.rs),
  [`verified_asm/vrf_entry.rs`](verified_asm/vrf_entry.rs) (sharing
  [`verified_asm/runtime.rs`](verified_asm/runtime.rs)),
  [`scripts/gen-asm.sh`](scripts/gen-asm.sh), and [`Dockerfile.asm`](Dockerfile.asm) to
  reproducibly emit and verify scalar x86-64 and AArch64 assembly directly from `eth-xmss-vrf`
  in zero-dependency `no_std` mode.

### `EthVRF/`

- **`EthVRF/Spec/`** — executable Lean 4 specification of leanVRF over SHAKE256
  ([`Shake.lean`](EthVRF/Spec/Shake.lean), [`LeanVrf.lean`](EthVRF/Spec/LeanVrf.lean)), matching
  [`doc/lean_vrf/main.tex`](../doc/lean_vrf/main.tex) and `src/vrf/mod.rs`.
- **`EthVRF/Asm/`** — ingested x86-64 and AArch64 programs from `verified_asm/vrf-verify-{x86_64,aarch64}.s`,
  reusing `EthXmss.Asm.Ingest.*` and cross-checked byte-for-byte by [`scripts/faithful.sh`](scripts/faithful.sh).
- **`EthVRF/Statements/`** & **[`EthVRF/Challenge/`](EthVRF/Challenge/)** (`comparator-vrf.json`,
  `comparator-vrf-x64.json`, `comparator-vrf-arm.json`) — states and challenges:
  1. `LeanVrf.verify_prove_correct` — for every seed, every pruned or full slot range `[first, last]`
     within `0..2^32 - 1`, and every `slot ∈ [first, last]`, `verifyBytes` accepts `proveBytes`
     against `publicKeyBytes`.
  2. `VrfAsm.{X64,Arm}.vrf_verify`, `vrf_verify_checked` — memory-confined and full-memory
     functional correctness against `LeanVrf.verify` (for all 64-bit slots), write framing, and
     System V / AAPCS64 ABI preservation of the core verifier and C-ABI entry point.
  3. `VrfAsm.{X64,Arm}.linked_elf_verify_confined` — any raw ELF64 binary accepted by
     `verify{X64,Arm}Elf` satisfies the confined VRF verification theorems.
- **`EthVRF/Proofs/`** — proves `LeanVrf.verify_prove_correct` and the x86-64 / AArch64 assembly
  and linked-ELF theorems (`EthVRF/Proofs/{Common,X64,Arm,VrfAsm}/`), plus CLIs (`check-vrf-kat`,
  `print-vrf-code-{x64,arm}`, `check-linked-elf-vrf-{x64,arm}`).

## Trusted Computing Base (TCB)

To trust the end-to-end guarantee from the mathematical specs down to the linked ELF binaries, an
auditor only needs to inspect the following components (everything under `EthXmss/Proofs/` and
`EthVRF/Proofs/` is untrusted and machine-checked by Lean's kernel):

1. **Normative specifications** — [`ethereum/lean-xmss-specs`](https://github.com/ethereum/lean-xmss-specs)
   (`v0.2`, `leanXMSS.Spec.scheme`) for leanXMSS, and [`EthVRF/Spec/`](EthVRF/Spec/)
   (`EthVRF/Spec/Shake.lean`, `EthVRF/Spec/LeanVrf.lean`) for leanVRF.
2. **Kraken operational semantics** — Kraken's x86-64 and AArch64 instruction semantics (`step1`,
   `Eventually`, `Executable`, `Layout`, and x86-64 `Host`). Headline theorems state execution
   directly via `Eventually (step1 Host.exe)` from the entry label with `Placed` as a hypothesis,
   so Kraken's `Program.wp` weakest-precondition layer is **not** in the TCB.
3. **Machine & ABI models (`EthXmss/Model/`)** — ~330 lines defining `Saved`, `StackOk`, `BytesAt`,
   `SameOutside`, `ReadOnlyBuf`, `CallPost`, `RunConfined`, `Placed`, `GotAt`, `tableAt`, and
   AArch64 `Host` across
   [`Memory.lean`](EthXmss/Model/Memory.lean), [`X64.lean`](EthXmss/Model/X64.lean), and
   [`Arm.lean`](EthXmss/Model/Arm.lean). These definitions **are** in the TCB and are kept
   definitions-only specifically so an auditor can read every line of the ABI/memory model without
   wading through proofs.
4. **Theorem statements & comparator challenges** — [`EthXmss/Statements/`](EthXmss/Statements/),
   [`EthXmss/Challenge/`](EthXmss/Challenge/), [`EthVRF/Statements/`](EthVRF/Statements/), and
   [`EthVRF/Challenge/`](EthVRF/Challenge/), which formulate the C-ABI preconditions, postconditions,
   confinement regions, and linked-ELF statements.
5. **Linked-ELF binary verifier (`EthXmss/Elf/`)** — pure Lean ELF64 parser, x86-64/AArch64
   instruction decoders, and executable validators (`verifyX64Elf`, `verifyArmElf`, `mkX64Host`,
   `mkArmHost`) that link raw shared-library bytes to the verified programs, `.rodata`, and RELRO
   GOT slots (together with the pinned `.s` ingestion faithfulness check in
   [`scripts/faithful.sh`](scripts/faithful.sh)).
6. **Lean 4 kernel & `lake comparator`** — Lean 4's kernel (standard axioms
   `[propext, Quot.sound, Classical.choice]` only) and `lake comparator` (sandboxed statement and
   axiom verification).

## How the Pinned Assembly Is Checked

1. **Comparator check** (`lake comparator --config comparator-{spec,x64,arm,vrf,vrf-x64,vrf-arm}.json`):
   sandboxed check of [`EthXmss/Challenge/`](EthXmss/Challenge/) and
   [`EthVRF/Challenge/`](EthVRF/Challenge/) against the proof modules for statement equality,
   axioms, and kernel acceptance.
2. **Ingest faithfulness** ([`scripts/faithful.sh`](scripts/faithful.sh)):
   Kraken re-prints the ingested Lean programs (`print-rustc-code-{x64,arm}` and
   `print-vrf-code-{x64,arm}`), assembles both the re-printed assembly and
   `verified_asm/{xmss-verify,vrf-verify}-{x86_64,aarch64}.s` with `clang`, and
   checks byte-for-byte and relocation equality via `compare.py`.
3. **Known-answer tests** (`check-xmss-bytes-kat` & `check-vrf-kat`): cross-checks `LeanXmss.verify`
   and `LeanVrf.{publicKeyBytes, proveBytes, verifyBytes}` against
   [`tests/lean_xmss/`](../tests/lean_xmss/) (23 vectors) and
   [`tests/lean_vrf/`](../tests/lean_vrf/) (15 vectors).
4. **Linked-ELF verification** (`check-linked-elf-{xmss,vrf}-{x64,arm}`): pure Lean ELF64 parser
   and x86-64/AArch64 instruction decoder that verifies the compiled `libeth_xmss_vrf_native.so`,
   Python extension `.so`, and Node.js `.node` addon directly from raw bytes.
5. **Reproducible Rust-to-assembly check** ([`scripts/gen-asm.sh`](scripts/gen-asm.sh) &
   [`Dockerfile.asm`](Dockerfile.asm)): `gen-asm.sh --scheme xmss --verify-pinned` compiles
   `src/xmss/verify.rs` + `formal/verified_asm/xmss_entry.rs` with pinned `rustc 1.99.1` and
   `--remap-path-prefix` and asserts byte-for-byte equality against the committed
   `verified_asm/xmss-verify-{x86_64,aarch64}.{s,aligns}`.

> Note: `verified_asm/{xmss-verify,vrf-verify}-{x86_64,aarch64}.s` are pinned
> rustc 1.99.1 fat-LTO artifacts (compiled without SIMD/FP registers because Kraken models
> general-purpose registers only). Changing the Rust verifiers does not automatically re-prove new
> assembly — updating `verified_asm/*.s` requires updating the corresponding basic-block proofs in
> `EthXmss/Proofs/{X64,Arm}/` or `EthVRF/Proofs/{X64,Arm}/`.

## Running the Proofs

Requires Lean 4 (`elan`, toolchain `leanprover/lean4:v4.36.0` from `lean-toolchain`), `clang`,
`bubblewrap` (`bwrap`), and `python3`:

```sh
./formal/scripts/check.sh
```

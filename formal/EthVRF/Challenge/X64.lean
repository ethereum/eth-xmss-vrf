module

public import EthVRF.Statements.X64
public import EthVRF.Statements.BinaryX64

@[expose] public section

/-!
# Comparator challenge: x86-64 leanVRF assembly and linked-ELF theorems

Imports only `EthVRF.Statements.{X64,BinaryX64}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-vrf-x64.json` against `EthVRF.Proofs.VrfAsm.X64`.
-/

namespace VrfAsm.X64

open VrfAsm.Statement VrfAsm.Statement.X64 VrfAsm.Statement.BinaryX64

/-- Core verifier: returns `LeanVrf.verify` under System V ABI, never reads outside declared
inputs/stack/rodata/GOT (`VerifyConfined`), and never writes outside its stack (`VerifyCorrect`). -/
theorem vrf_verify : VerifyConfined ∧ VerifyCorrect :=
  sorry

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading input memory, and verifies valid inputs identically to `LeanVrf.verify`. -/
theorem vrf_verify_checked :
    VerifyCheckedInvalid ∧ VerifyCheckedInvalidCorrect ∧
    VerifyCheckedValidConfined ∧ VerifyCheckedValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyX64Elf` satisfies the
confined correctness theorems for `vrf_verify` and `vrf_verify_checked`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end VrfAsm.X64

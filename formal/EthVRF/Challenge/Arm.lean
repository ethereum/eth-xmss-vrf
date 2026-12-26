module

public import EthVRF.Statements.Arm
public import EthVRF.Statements.BinaryArm

@[expose] public section

/-!
# Comparator challenge: AArch64 leanVRF assembly and linked-ELF theorems

Imports only `EthVRF.Statements.{Arm,BinaryArm}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-vrf-arm.json` against `EthVRF.Proofs.VrfAsm.Arm`.
-/

namespace VrfAsm.Arm

open VrfAsm.Statement VrfAsm.Statement.Arm VrfAsm.Statement.BinaryArm

/-- Core verifier: returns `LeanVrf.verify` under AAPCS64, never reads outside declared
inputs/stack/rodata (`VerifyConfined`), and never writes outside its stack (`VerifyCorrect`). -/
theorem vrf_verify : VerifyConfined ∧ VerifyCorrect :=
  sorry

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading any data memory, and verifies valid inputs identically to `LeanVrf.verify`. -/
theorem vrf_verify_checked :
    VerifyCheckedInvalid ∧ VerifyCheckedInvalidCorrect ∧
    VerifyCheckedValidConfined ∧ VerifyCheckedValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyArmElf` satisfies the
confined correctness theorems for `vrf_verify` and `vrf_verify_checked`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end VrfAsm.Arm

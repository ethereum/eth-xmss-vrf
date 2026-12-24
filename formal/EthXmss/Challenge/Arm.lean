module

public import EthXmss.Statements.Arm
public import EthXmss.Statements.BinaryArm

@[expose] public section

/-!
# Comparator challenge: AArch64 leanXMSS assembly and linked-ELF theorems

Imports only `EthXmss.Statements.{Arm,BinaryArm}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-arm.json` against `EthXmss.Proofs.XmssAsm.Arm`.
-/

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm

/-- Core verifier: returns `LeanXmss.verify` under AAPCS64 ABI, never reads outside declared
inputs/stack/rodata (`VerifyConfined`), and never writes outside its stack (`VerifyCorrect`). -/
theorem xmss_verify : VerifyConfined ∧ VerifyCorrect :=
  sorry

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading input memory, and verifies valid inputs identically to `LeanXmss.verify`. -/
theorem xmss_verify_checked :
    WrapperCheckedInvalid ∧ WrapperCheckedInvalidCorrect ∧
    WrapperCheckedValidConfined ∧ WrapperCheckedValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyArmElf` satisfies the
confined correctness theorems for `xmss_verify` and `xmss_verify_checked`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end XmssAsm.Arm

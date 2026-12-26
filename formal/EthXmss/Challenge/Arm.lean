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

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading input memory, and verifies valid inputs identically to `LeanXmss.verify` under AAPCS64
ABI with memory confinement and write framing. -/
theorem xmss_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧ VerifyValidConfined ∧ VerifyValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyArmElf` satisfies the
confined correctness theorems for `xmss_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end XmssAsm.Arm

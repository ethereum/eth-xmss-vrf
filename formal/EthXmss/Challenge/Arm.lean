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

theorem xmss_verify : VerifyConfined ∧ VerifyCorrect :=
  sorry

theorem xmss_verify_bool : WrapperBoolConfined ∧ WrapperBoolCorrect :=
  sorry

theorem xmss_verify_checked :
    WrapperCheckedInvalid ∧ WrapperCheckedInvalidCorrect ∧
    WrapperCheckedValidConfined ∧ WrapperCheckedValidCorrect :=
  sorry

theorem linked_elf_verify_confined (mode : WrapperMode) : LinkedElfVerifyConfined mode :=
  sorry

end XmssAsm.Arm

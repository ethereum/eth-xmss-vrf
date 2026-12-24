module

public import EthXmss.Statements.X64
public import EthXmss.Statements.BinaryX64

@[expose] public section

/-!
# Comparator challenge: x86-64 leanXMSS assembly and linked-ELF theorems

Imports only `EthXmss.Statements.{X64,BinaryX64}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-x64.json` against `EthXmss.Proofs.XmssAsm.X64`.
-/

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64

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

end XmssAsm.X64

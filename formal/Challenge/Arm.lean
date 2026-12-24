module

public import Bridge.XmssAsm.Statement.Arm
public import Bridge.XmssAsm.Statement.BinaryArm

@[expose] public section

/-!
# Comparator challenge: AArch64 leanXMSS assembly and linked-ELF theorems

Imports only `Bridge.XmssAsm.Statement.{Arm,BinaryArm}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-arm.json` against `XmssAsm.Arm`.
-/

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm

theorem theorems_hold : Theorems :=
  sorry

theorem linkedElfVerifyConfined (mode : WrapperMode) : LinkedElfVerifyConfined mode :=
  sorry

end XmssAsm.Arm

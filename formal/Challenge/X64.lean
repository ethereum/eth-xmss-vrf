module

public import Bridge.XmssAsm.Statement.X64
public import Bridge.XmssAsm.Statement.BinaryX64

@[expose] public section

/-!
# Comparator challenge: x86-64 leanXMSS assembly and linked-ELF theorems

Imports only `Bridge.XmssAsm.Statement.{X64,BinaryX64}` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-x64.json` against `XmssAsm.X64`.
-/

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64

theorem theorems_hold : Theorems :=
  sorry

theorem linkedElfVerifyConfined (mode : WrapperMode) : LinkedElfVerifyConfined mode :=
  sorry

end XmssAsm.X64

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

/-- C-ABI entry point called by all bindings: rejects null pointers / wrong lengths without
reading input memory, and verifies valid inputs identically to `LeanXmss.verify` under System V
ABI (memory-confined and full-memory). -/
theorem xmss_verify :
    VerifyCheckedInvalid ∧ VerifyCheckedInvalidCorrect ∧
    VerifyCheckedValidConfined ∧ VerifyCheckedValidCorrect :=
  sorry

/-- End-to-end linked-ELF theorem: any ELF64 binary accepted by `verifyX64Elf` satisfies the
confined correctness theorems for `xmss_verify` (and its internal `xmss_verify_unchecked` helper). -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined :=
  sorry

end XmssAsm.X64

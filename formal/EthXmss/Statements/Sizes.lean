module

public import EthXmss.Spec.Schemes.LeanXmss

/-!
# Shared input sizes, wrapper error codes, and wrapper selection for leanXMSS statements
-/

@[expose] public section

namespace XmssAsm.Statement

/-- Canonical byte length of a leanXMSS public key (public parameter + root). -/
abbrev pkSize : Nat := 40

/-- Canonical byte length of a leanXMSS message. -/
abbrev msgSize : Nat := 40

/-- Canonical byte length of a leanXMSS signature (leaf index + randomizer + chains + path). -/
abbrev sigSize : Nat := 2264

/-- Which bindings wrappers to include in a linked ELF specification. -/
inductive WrapperMode where
  | none
  | bool
  | checked
  | all
  deriving Repr, BEq, DecidableEq

/-- Specification of `xmss_verify_checked`'s pointer and length checks before calling
`xmss_verify`: returns `some code` (`2..7`) when an input pointer/length is rejected, or
`none` when all three lengths match (`40, 40, 2264`) and all three pointers are non-null. -/
def checkedErrorCode (pk pkLen msg msgLen sig sigLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 40#64 then some 3
  else if msgLen = 0#64 then some 5
  else if msg = 0#64 then some 4
  else if msgLen ≠ 40#64 then some 5
  else if sigLen = 0#64 then some 7
  else if sig = 0#64 then some 6
  else if sigLen ≠ 2264#64 then some 7
  else none

end XmssAsm.Statement

end

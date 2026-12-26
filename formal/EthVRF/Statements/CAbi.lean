module

public import EthVRF.Spec.LeanVrf

/-!
# Shared input sizes and `vrf_verify_checked` error codes for leanVRF statements
-/

@[expose] public section

namespace VrfAsm.Statement

/-- Canonical byte length of a leanVRF public key (40-byte Merkle root). -/
abbrev pkSize : Nat := 40

/-- Canonical byte length of a leanVRF proof (40-byte secret + 32 × 40-byte siblings). -/
abbrev proofSize : Nat := 1320

/-- Specification of `vrf_verify_checked`'s pointer and length checks before calling
`vrf_verify`: returns `some code` (`2..5`) when an input pointer/length is rejected, or
`none` when both lengths match (`40, 1320`) and both pointers are non-null. -/
def checkedErrorCode (pk pkLen proof proofLen : BitVec 64) : Option Nat :=
  if pkLen = 0#64 then some 3
  else if pk = 0#64 then some 2
  else if pkLen ≠ 40#64 then some 3
  else if proofLen = 0#64 then some 5
  else if proof = 0#64 then some 4
  else if proofLen ≠ 1320#64 then some 5
  else none

end VrfAsm.Statement

end

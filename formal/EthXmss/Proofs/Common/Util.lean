module

public import EthXmss.Statements.CAbi

/-!
# Shared architecture-independent proof utilities for leanXMSS

Small arithmetic, byte-slicing, and `checkedErrorCode` lemmas shared across the x86-64 and
AArch64 leanXMSS assembly proofs (`EthXmss/Proofs/{X64,Arm,XmssAsm}/`).
-/

namespace EthXmss.Proofs.Common

open XmssAsm.Statement

public section

theorem sub_toNat {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

theorem add_toNat {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt h]

theorem frame_sub_eq (sp : BitVec 64) {n m : Nat} (h : m ≤ n) :
    sp - BitVec.ofNat 64 n + BitVec.ofNat 64 (n - m) = sp - BitVec.ofNat 64 m := by
  have hnm : BitVec.ofNat 64 (n - m) + BitVec.ofNat 64 m = BitVec.ofNat 64 n := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  have heq : (sp - BitVec.ofNat 64 n + BitVec.ofNat 64 (n - m)) + BitVec.ofNat 64 m =
      (sp - BitVec.ofNat 64 m) + BitVec.ofNat 64 m := by
    rw [BitVec.add_assoc, hnm, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h := congrArg (· - BitVec.ofNat 64 m) heq
  simpa [BitVec.add_sub_cancel] using h

theorem replicate_eq (n : Nat) (c : UInt8) :
    List.replicate n c = (List.range n).map fun _ => c := by
  rw [List.map_const', List.length_range]

theorem wordBytes_getElem (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) =
      UInt8.ofNat (x.toNat / 2 ^ (8 * i) % 256) := by
  simp only [EthXmss.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

theorem checkedErrorCode_none_spec {pk pkLen msg msgLen sig sigLen : BitVec 64}
    (h : checkedErrorCode pk pkLen msg msgLen sig sigLen = none) :
    pkLen = 40#64 ∧ pk ≠ 0#64 ∧ msgLen = 40#64 ∧ msg ≠ 0#64 ∧ sigLen = 2264#64 ∧ sig ≠ 0#64 := by
  unfold checkedErrorCode at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ h2 h3 _ h5 h6 _ h8 h9
  exact ⟨Classical.not_not.mp h3, h2, Classical.not_not.mp h6, h5, Classical.not_not.mp h9, h8⟩

end

end EthXmss.Proofs.Common

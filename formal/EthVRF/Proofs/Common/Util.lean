module

public import EthXmss.Proofs.Elf.MemMono
public import EthVRF.Statements.CAbi

/-!
# Shared architecture-independent proof utilities for leanVRF

Small arithmetic, byte-slicing, `checkedErrorCode`, and `MemFrame` lifting lemmas shared across
the x86-64 and AArch64 leanVRF assembly proofs (`EthVRF/Proofs/{X64,Arm,VrfAsm}/`).
-/

namespace EthVRF.Proofs.Common

open EthXmss.Model VrfAsm.Statement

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

theorem and_clear_low (x : BitVec 64) {k : Nat} (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).toNat = x.toNat - x.toNat % 2 ^ k := by
  have h : (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)) = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hpow : 2 ^ 64 - 2 ^ k = 2 ^ k * (2 ^ (64 - k) - 1) := by
      rw [Nat.mul_sub, ← Nat.pow_add, Nat.mul_one, Nat.add_sub_of_le (by omega)]
    have hlt64 : 2 ^ 64 - 2 ^ k < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) (Nat.two_pow_pos k)
    by_cases hik : i < k
    · have hbit : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        have h2 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, h2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
        have ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
        rw [hm, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]; omega
      simp [hbit, hik]
    · have hbit : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).getLsbD i = true := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have h2 : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, h2, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
        have hdiv : (2 ^ (64 - k) - 1) / 2 ^ (i - k) = 2 ^ (64 - i) - 1 := by
          have hmul : 2 ^ (i - k) * 2 ^ (64 - i) = 2 ^ (64 - k) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hpos : 0 < 2 ^ (64 - i) := Nat.two_pow_pos _
          have hposK : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
          apply Nat.div_eq_of_lt_le
          · rw [Nat.mul_comm, Nat.mul_sub, hmul, Nat.mul_one]
            have : 0 < 2 ^ (i - k) := Nat.two_pow_pos _; omega
          · rw [Nat.mul_comm, Nat.sub_add_cancel hpos, hmul]; omega
        rw [hdiv]
        have ⟨m, hm⟩ : ∃ m, 64 - i = m + 1 := ⟨63 - i, by omega⟩
        rw [hm, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
        have : 0 < 2 ^ m := Nat.two_pow_pos _
        omega
      simp [hbit, hik, hi, show k + (i - k) = i by omega]
  rw [h]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hmod := Nat.div_add_mod x.toNat (2 ^ k)
  have hdiv : x.toNat / 2 ^ k * 2 ^ k = x.toNat - x.toNat % 2 ^ k := by
    rw [Nat.mul_comm]; omega
  rw [hdiv]
  exact Nat.mod_eq_of_lt (by omega)

theorem checkedErrorCode_none_spec {pk pkLen proof proofLen : BitVec 64}
    (h : checkedErrorCode pk pkLen proof proofLen = none) :
    pkLen = 40#64 ∧ pk ≠ 0#64 ∧ proofLen = 1320#64 ∧ proof ≠ 0#64 := by
  unfold checkedErrorCode at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i _ h2 h3 _ h5 h6
  exact ⟨Classical.not_not.mp h3, h2, Classical.not_not.mp h6, h5⟩

/-! ## Lifting `MemFrame` from restricted to full data memory -/

theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    {P : BitVec 64 → Prop}
    (hframe : MemFrame (restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : SameOutside (restrictMemory initDmem regs) d₁' P) :
    SameOutside initDmem d₂ P := by
  intro p hp
  cases hd0 : (restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hsub := restrictMemory_sub initDmem regs p b hd0
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, hsub]

theorem frame_memKept {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : MemFrame (restrictMemory initDmem regs) initDmem d₁' d₂) :
    Kept initDmem d₂ := by
  intro p hp
  cases hd0 : (restrictMemory initDmem regs).get? p with
  | none =>
    rw [hframe.out p hd0]
    exact hp
  | some b =>
    cases hd1 : d₁'.get? p with
    | none =>
      have hnone := (hframe.dom p).mp hd1
      rw [hd0] at hnone
      cases hnone
    | some b' =>
      rw [hframe.sub p b' hd1]
      rfl

theorem frame_dmemUnchanged {initDmem d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : MemFrame (restrictMemory initDmem regs) initDmem
      (restrictMemory initDmem regs) d₂) :
    SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, restrictMemory_sub initDmem regs p b hd0]

end

end EthVRF.Proofs.Common

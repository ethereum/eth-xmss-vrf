module

public import EthXmss.Proofs.Model.Keccak.Hasher
public import EthXmss.Proofs.Common.Util

/-!
# Shared byte-level Keccak hasher lemmas (architecture-independent)

Relates memory byte slices to `EthXmss.Model.Keccak.{HasherHolds, updateStep, xorBlock, finalBlock,
finalize, hashBytes}` for both x86-64 and AArch64 `Update`, `Finalize`, and `Hash` proofs.
-/

namespace EthXmss.Proofs.Common.HasherBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Semantics EthXmss.Protocol.KeccakHash
open Native.Keccak Native.Keccak.Proof

public section

theorem if_pos_eq {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := by simp [h]

theorem if_neg_eq {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b := by simp [h]

theorem ext_getD {l l' : List UInt8} (hl : l.length = l'.length)
    (h : ∀ i < l.length, l.getD i 0 = l'.getD i 0) : l = l' :=
  List.ext_getElem hl fun i h1 h2 => by
    have := h i h1
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem length_writeAt {h src : List UInt8} {off : Nat} (hl : off + src.length ≤ h.length) :
    (writeAt h off src).length = h.length := by
  simp only [writeAt, List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_writeAt (h src : List UInt8) (off i : Nat) (hl : off + src.length ≤ h.length) :
    (writeAt h off src).getD i 0 =
      if off ≤ i ∧ i < off + src.length then src.getD (i - off) 0 else h.getD i 0 := by
  simp only [writeAt, List.getD_eq_getElem?_getD, List.append_assoc]
  by_cases h1 : i < off
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
    simp [show ¬(off ≤ i ∧ i < off + src.length) by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take, Nat.min_eq_left (by omega)]
    by_cases h2 : i < off + src.length
    · rw [List.getElem?_append_left (by omega)]
      have hcond : off ≤ i ∧ i < off + src.length := ⟨by omega, h2⟩
      simp [hcond]
    · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
      simp only [show ¬(off ≤ i ∧ i < off + src.length) by omega, ↓reduceIte]
      congr 2; omega

theorem laneOf_byte (f : Nat → UInt8) {k : Nat} (hk : k < 8) :
    ((laneOf f) >>> (8 * k).toUInt64).toUInt8 = f k := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  have h8 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hj : j < 8
  · rw [testBit_laneOf, show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]
    simp [hj, show 8 * k + j < 64 by omega]
  · simp [hj, testBit_byte _ (show 8 ≤ j by omega)]

theorem getD_stateBytes (A : KeccakState) (p : Nat) :
    (stateBytes A).getD p 0 = (Keccak.lane A (p / 8) >>> (8 * (p % 8)).toUInt64).toUInt8 := by
  rw [stateBytes, getD_wordsBytes]
  congr 2
  simp [Keccak.lane, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

theorem getD_xorBlock (st blk : List UInt8) {j : Nat} (hj : j < 200) :
    (EthXmss.Model.Keccak.xorBlock st blk).getD j 0 =
      if j < 136 then st.getD j 0 ^^^ blk.getD j 0 else st.getD j 0 := by
  rw [EthXmss.Model.Keccak.xorBlock, getD_stateBytes, lane_xorRate _ _ (by omega),
    lane_stateOf _ (by omega)]
  have hj8 : 8 * (j / 8) + j % 8 = j := by omega
  by_cases h : j < 136
  · rw [if_pos_eq (by omega), if_pos_eq h, littleEndianLane_eq, littleEndianLane_eq, ← laneOf_xor,
      laneOf_byte _ (by omega), hj8]
  · rw [if_neg_eq (by omega), if_neg_eq h, littleEndianLane_eq, laneOf_byte _ (by omega), hj8]

theorem updateStep_nil {h a : List UInt8} (hh : HasherHolds h a) : (updateStep h []).1 = h := by
  obtain ⟨rest, hr, rfl⟩ := hh
  have hT : (a.drop (136 * (a.length / 136))).length = a.length % 136 := by simp; omega
  rw [updateStep_split _ _ _ [] (length_stateBytes _) hT hr (Nat.mod_lt _ (by omega))]
  simp [show ¬(a.length % 136 = 136) by omega]

theorem holds_updateStep_drop {H0 H D : List UInt8} {c : Nat} (hc : c ≤ D.length)
    (hH : ∀ a, HasherHolds H0 a → HasherHolds H (a ++ D.take c)) (a : List UInt8)
    (ha : HasherHolds H0 a) :
    HasherHolds (updateStep H (D.drop c)).1
      (a ++ D.take (c + min (136 - bufLen H) (D.length - c))) := by
  have hh := hH a ha
  by_cases hD : c = D.length
  · subst hD
    rw [List.drop_length, updateStep_nil hh, Nat.sub_self, Nat.min_zero, Nat.add_zero]
    exact hh
  · obtain ⟨k, hk0, hkl, hrest, hh'⟩ :=
      holds_updateStep (data := D.drop c) hh (by rw [ne_eq, List.drop_eq_nil_iff]; omega)
    have hk : k = min (136 - bufLen H) (D.length - c) := by
      have h2 : (updateStep H (D.drop c)).2 =
          (D.drop c).drop (min (136 - bufLen H) (D.drop c).length) := by
        simp only [updateStep]; split <;> rfl
      rw [hrest] at h2
      have := congrArg List.length h2
      simp only [List.length_drop] at this hkl; omega
    rw [List.append_assoc, ← List.take_add, hk] at hh'
    exact hh'

theorem getD_finalBlock (tail : List UInt8) (ht : tail.length < 136) {i : Nat} (hi : i < 136) :
    (finalBlock tail).getD i 0 =
      ((if i < tail.length then tail.getD i 0 else 0) ^^^
       (if i = tail.length then (0x01 : UInt8) else 0)) ^^^
      (if i = 135 then (0x80 : UInt8) else 0) := by
  have hbaseLen : (tail ++ List.replicate (136 - tail.length) 0).length = 136 := by simp; omega
  have hgetBase : ∀ j < 136, (tail ++ List.replicate (136 - tail.length) 0).getD j 0 =
      if j < tail.length then tail.getD j 0 else 0 := fun j hj => by
    simp only [List.getD_eq_getElem?_getD]
    by_cases hlt : j < tail.length
    · rw [List.getElem?_append_left hlt, if_pos_eq hlt]
    · rw [List.getElem?_append_right (by omega), if_neg_eq hlt, List.getElem?_replicate]
      simp [show j - tail.length < 136 - tail.length by omega]
  have hmod : ∀ (l : List UInt8) (idx : Nat) (f : UInt8 → UInt8) (j : Nat),
      j < l.length → (l.modify idx f).getD j 0 = if j = idx then f (l.getD j 0) else l.getD j 0 := by
    intro l idx f j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
    by_cases he : j = idx
    · subst he; simp [hj]
    · have hne : idx ≠ j := Ne.symm he
      simp [he, hne]
  unfold finalBlock
  have h1Len : ((tail ++ List.replicate (136 - tail.length) 0).modify tail.length (· ^^^ 0x01)).length = 136 := by
    simpa using hbaseLen
  rw [hmod _ 135 (· ^^^ 0x80) i (by omega), hmod _ tail.length (· ^^^ 0x01) i (by omega),
    hgetBase i hi]
  by_cases h1 : i = tail.length <;> by_cases h2 : i = 135
  · subst h1; simp [h2]
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

theorem u64_xor_byte {x y : BitVec 64} {k : Nat} :
    UInt8.ofNat ((x ^^^ y).toNat / 2 ^ (8 * k) % 256) =
      UInt8.ofNat (x.toNat / 2 ^ (8 * k) % 256) ^^^ UInt8.ofNat (y.toNat / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [UInt8.toNat_ofNat', UInt8.toNat_xor, Nat.testBit_xor,
    show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  by_cases hj : j < 8
  · simp [hj, Nat.testBit_div_two_pow, BitVec.toNat_xor, Nat.testBit_xor]
  · simp [hj]

theorem wordBytes_getD (x : UInt64) {j : Nat} (hj : j < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes x).getD j 0 =
      UInt8.ofNat (x.toNat / 2 ^ (8 * j) % 256) := by
  simp only [EthXmss.Protocol.KeccakHash.wordBytes, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow]
  have hmod : (8 * j) % 64 = 8 * j := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

theorem wordBytes_toUInt64_getD (v : Nat) (hv : v < 2 ^ 64) {j : Nat} (hj : j < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes v.toUInt64).getD j 0 =
      UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 2 ^ (8 * j) % 256) := by
  rw [wordBytes_getD _ hj, Nat.toUInt64_eq, UInt64.toNat_ofNat', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]

end

end EthXmss.Proofs.Common.HasherBytes

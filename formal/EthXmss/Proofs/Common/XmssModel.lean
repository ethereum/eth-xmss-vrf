module

public import EthXmss.Proofs.Model.Xmss.Verify
public import EthXmss.Proofs.Common.HasherBytes

/-!
# Shared pure algebraic helpers for leanXMSS `verify_bytes` (x86-64 and AArch64)

Provides byte-level lemmas connecting machine words/immediates to `EthXmss.Model.Xmss`:
- `be32_u32Of_reverse`: 4 big-endian bytes round-trip through `u32Of` + `be32`
- `frame_bytes_x64`: the 3 x86-64 immediates (`5573325903463453184`, `8515515479739749203`, `49`)
  equal `EthXmss.Model.Xmss.frame`
- `adrs_chain_bytes`, `adrs_leaf_bytes`, `adrs_tree_bytes`: exact 22-byte encodings of `adrs`
- `chain_zero`, `chain_step`: stepping `chain` one position at a time
- `pathFold_step`: stepping `pathFold` one Merkle level at a time
- `digits_getD`: individual digit extraction from `messageDigest`
-/

@[expose] public section

namespace EthXmss.Proofs.Common.XmssModel

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Protocol.KeccakHash
open EthXmss.Proofs.Common.HasherBytes

/-- `be32 x` has length 4. -/
theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, u32Bytes, leBytes]

/-- `be32 x` at byte index `k < 4`. -/
theorem getD_be32 (x : UInt32) {k : Nat} (hk : k < 4) :
    (be32 x).getD k 0 = UInt8.ofNat (x.toNat / 2 ^ (8 * (3 - k)) % 256) := by
  have hbe : be32 x = [UInt8.ofNat (x.toNat / 256 ^ 3), UInt8.ofNat (x.toNat / 256 ^ 2),
      UInt8.ofNat (x.toNat / 256 ^ 1), UInt8.ofNat (x.toNat / 256 ^ 0)] := rfl
  rw [hbe]
  interval_cases k <;> apply UInt8.toNat_inj.mp <;>
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      UInt8.toNat_ofNat'] <;> omega

/-- Four big-endian bytes decoded via `u32Of bs.reverse` re-encode to `bs`. -/
theorem be32_u32Of_reverse {bs : List UInt8} (hl : bs.length = 4) :
    be32 (u32Of bs.reverse) = bs := by
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
    apply ext_getD (by simp [length_be32])
    intro k hk
    rw [length_be32] at hk
    rw [getD_be32 _ hk]
    have hu : (u32Of [b3, b2, b1, b0]).toNat =
        b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)) := by
      simp only [u32Of, leNat, List.take, List.foldr, UInt32.toNat_ofNat', Nat.mul_zero, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [show [b0, b1, b2, b3].reverse = [b3, b2, b1, b0] from rfl, hu]
    interval_cases k <;> apply UInt8.toNat_inj.mp <;> simp only [List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_ofNat'] <;> omega

private theorem testBit_add_256_mul {a b i : Nat} (ha : a < 256) :
    (a + 256 * b).testBit i = if i < 8 then a.testBit i else b.testBit (i - 8) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h8
  · have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
      have hpow : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv]
    have hev : 2 ∣ 2 ^ (8 - i) := by
      obtain ⟨k, hk⟩ : ∃ k, 8 - i = k + 1 := ⟨7 - i, by omega⟩
      rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := hev
    rw [hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt ha, Nat.zero_add]

/-- `bswap32` of a 32-bit little-endian load of 4 bytes `b0, b1, b2, b3` equals
`u32Of [b3, b2, b1, b0]`. -/
theorem bswap32_of_bytes (b0 b1 b2 b3 : UInt8) :
    let le : BitVec 32 := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
    let be : UInt32 := u32Of [b3, b2, b1, b0]
    (((le &&& 0xFF#32) <<< 24) ||| ((le &&& 0xFF00#32) <<< 8) |||
     ((le >>> 8) &&& 0xFF00#32) ||| (le >>> 24)).toNat = be.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hbe : (u32Of [b3, b2, b1, b0]).toNat =
      b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)) := by
    simp only [u32Of, leNat, List.take, List.foldr, UInt32.toNat_ofNat', Nat.mul_zero, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  dsimp only; rw [hbe]
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · have hle_tb : ∀ j < 32,
        (BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))).getLsbD j =
        if j < 8 then b0.toNat.testBit j
        else if j < 16 then b1.toNat.testBit (j - 8)
        else if j < 24 then b2.toNat.testBit (j - 16)
        else b3.toNat.testBit (j - 24) := by
      intro j hj
      rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, testBit_add_256_mul h0]
      split_ifs with h8 h16 h24
      · rfl
      · rw [testBit_add_256_mul h1, if_pos_eq (by omega)]
      · rw [testBit_add_256_mul h1, if_neg_eq (by omega), testBit_add_256_mul h2, if_pos_eq (by omega),
          show j - 8 - 8 = j - 16 by omega]
      · rw [testBit_add_256_mul h1, if_neg_eq (by omega), testBit_add_256_mul h2, if_neg_eq (by omega),
          show j - 8 - 8 - 8 = j - 24 by omega]
    have hbe_tb : (b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat))).testBit i =
        if i < 8 then b3.toNat.testBit i
        else if i < 16 then b2.toNat.testBit (i - 8)
        else if i < 24 then b1.toNat.testBit (i - 16)
        else b0.toNat.testBit (i - 24) := by
      rw [testBit_add_256_mul h3]
      split_ifs with h8 h16 h24
      · rfl
      · rw [testBit_add_256_mul h2, if_pos_eq (by omega)]
      · rw [testBit_add_256_mul h2, if_neg_eq (by omega), testBit_add_256_mul h1, if_pos_eq (by omega),
          show i - 8 - 8 = i - 16 by omega]
      · rw [testBit_add_256_mul h2, if_neg_eq (by omega), testBit_add_256_mul h1, if_neg_eq (by omega),
          show i - 8 - 8 - 8 = i - 24 by omega]
    rw [← BitVec.getElem_eq_testBit_toNat _ i hi, ← BitVec.getLsbD_eq_getElem hi, hbe_tb]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem, hle_tb]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)) < 2 ^ 32 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The three x86-64 immediates (`u64`, `u64`, `u32`) spell `EthXmss.Model.Xmss.frame` (20 bytes). -/
theorem frame_bytes_x64 :
    wordBytes (5573325903463453184 : UInt64) ++
    wordBytes (8515515479739749203 : UInt64) ++
    u32Bytes (49 : UInt32) = EthXmss.Model.Xmss.frame := by
  decide

/-- Length of `adrs` is always 22. -/
theorem length_adrs (typ : UInt8) (k w2 w3 : UInt32) : (adrs typ k w2 w3).length = 22 := by
  simp [adrs, length_be32]

/-- `be32 n.toUInt32` for `n < 256` is `[0, 0, 0, n.toUInt8]`. -/
theorem be32_small {n : Nat} (hn : n < 256) :
    be32 n.toUInt32 = [0, 0, 0, UInt8.ofNat n] := by
  apply ext_getD (by simp [length_be32])
  intro k hk; rw [length_be32] at hk
  rw [getD_be32 _ hk]
  have hto : n.toUInt32.toNat = n := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [hto]
  interval_cases k <;> apply UInt8.toNat_inj.mp <;>
    simp [List.getD, UInt8.toNat_ofNat'] <;> omega

/-- `chain` with 0 remaining steps is the identity. -/
theorem chain_zero (pp : List UInt8) (e : UInt32) (i start : Nat) (v : List UInt8) :
    chain pp e i start 0 v = v := rfl

/-- One step of `chain`. -/
theorem chain_step (pp : List UInt8) (e : UInt32) (i pos steps : Nat) (v : List UInt8) :
    chain pp e i pos (steps + 1) v =
      chain pp e i (pos + 1) steps (th pp (adrs 0 e i.toUInt32 pos.toUInt32) v) := by
  simp [chain, List.range'_succ]

/-- One step of `pathFold` at level `z` (`z < path.length`), expressed via prefix `List.range z`. -/
theorem pathFold_prefix_step (leaf : List UInt8) (e : Nat) (path : List (List UInt8))
    (node : Nat → Nat → List UInt8 → List UInt8) (z : Nat) :
    (List.range (z + 1)).foldl (fun current z =>
      let sibling := path.getD z []
      node (z + 1) (e >>> (z + 1))
        (if e >>> z &&& 1 = 0 then current ++ sibling else sibling ++ current)) leaf =
    let cur := (List.range z).foldl (fun current z =>
      let sibling := path.getD z []
      node (z + 1) (e >>> (z + 1))
        (if e >>> z &&& 1 = 0 then current ++ sibling else sibling ++ current)) leaf
    let sibling := path.getD z []
    node (z + 1) (e >>> (z + 1))
      (if e >>> z &&& 1 = 0 then cur ++ sibling else sibling ++ cur) := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Length of `hashBytes` is 32. -/
theorem length_hashBytes (bs : List UInt8) : (hashBytes bs).length = 32 := by
  rw [show hashBytes bs = Native.Keccak.wordsBytes (keccak256 bs).toList from rfl,
    Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]

/-- Length of `th` is 20. -/
theorem length_th (pp a payload : List UInt8) : (th pp a payload).length = 20 := by
  simp [th, length_hashBytes]

/-- Length of `digits` is 80. -/
theorem length_digits (d : List UInt8) : (digits d).length = 80 := by
  simp [digits]

/-- `digits d` at index `i < 80`. -/
theorem getD_digits (d : List UInt8) {i : Nat} (hi : i < 80) :
    (digits d).getD i 0 = (d.getD (i / 4) 0 >>> (6 - 2 * (i % 4)).toUInt8) &&& 3 := by
  simp [digits, List.getD_eq_getElem?_getD, hi]

/-- Each digit of `digits d` is `< 4`. -/
theorem digits_getD_lt4 (d : List UInt8) {i : Nat} (hi : i < 80) :
    ((digits d).getD i 0).toNat < 4 := by
  rw [getD_digits d hi]
  rw [UInt8.toNat_and, show (3 : UInt8).toNat = 3 from rfl,
    Nat.and_two_pow_sub_one_eq_mod _ 2]
  exact Nat.mod_lt _ (by decide)

end EthXmss.Proofs.Common.XmssModel

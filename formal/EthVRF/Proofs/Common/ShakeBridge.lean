module

public import EthVRF.Spec.LeanVrf
public import EthXmss.Proofs.NativeRustc.Keccak.Sponge
public import EthXmss.Proofs.NativeRustc.Keccak.Permute

/-!
# Bridge between `EthVRF.Spec.{Shake,LeanVrf}` and byte-level Keccak (`NativeRustc.Keccak`)

Architecture-independent lemmas shared by the x86-64 and AArch64 leanVRF assembly proofs:
- `shake40_short`: for any input shorter than one SHAKE256 rate block (`data.length < 136`),
  `LeanVrf.shake40 data` equals the first 40 bytes of `keccakF (xorBlock (replicate 200 0) (padBlock data))`.
- `padBlock_getElem` / `padBlock_eq_map`: exact byte-by-byte characterization of
  `EthVRF.Shake.padBlock data` matching `memset(buf + pos, 0, 136 - pos); buf[pos] ^= 0x1F; buf[135] ^= 0x80`.
- `littleEndian_8_eq_wordBytes`: `LeanVrf.littleEndian 8 slot.toNat = wordBytes slot`.
- `climb_eq_climbTo`: connects `LeanVrf.climb` to an indexed loop over levels `0..31`.
-/

@[expose] public section

namespace EthVRF.Proofs.Common

open EthXmss.Semantics EthXmss.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak Native.Keccak.Proof

/-- Byte `i` of `EthVRF.Shake.padBlock data` for `data.length < 136` and `i < 136`. -/
def padByte (data : List UInt8) (i : Nat) : UInt8 :=
  let b0 := if i < data.length then data.getD i 0 else 0
  let b1 := if i = data.length then b0 ^^^ 0x1F else b0
  if i = 135 then b1 ^^^ 0x80 else b1

theorem padBlock_length {data : List UInt8} (h : data.length < 136) :
    (EthVRF.Shake.padBlock data).length = 136 := by
  simp only [EthVRF.Shake.padBlock, List.length_modify, List.length_append, List.length_replicate,
    rate]
  omega

private theorem getElem_modify_eq {α : Type} :
    ∀ (l : List α) (f : α → α) (idx i : Nat) (hi : i < (l.modify idx f).length),
      (l.modify idx f)[i] = if i = idx then f (l[i]'(by simpa using hi)) else l[i]'(by simpa using hi)
  | [], _, _, _, hi => by simp at hi
  | a :: l, f, 0, 0, _ => by simp
  | a :: l, f, 0, i + 1, _ => by simp
  | a :: l, f, idx + 1, 0, _ => by simp
  | a :: l, f, idx + 1, i + 1, hi => by
    simp only [List.modify, List.getElem_cons_succ, Nat.add_right_cancel_iff]
    exact getElem_modify_eq l f idx i (by simpa using hi)

theorem padBlock_getElem {data : List UInt8} (h : data.length < 136) {i : Nat}
    (hi : i < (EthVRF.Shake.padBlock data).length) :
    (EthVRF.Shake.padBlock data)[i] = padByte data i := by
  have hi136 : i < 136 := by rwa [padBlock_length h] at hi
  have hbase : (data ++ List.replicate (136 - data.length) 0)[i]'(by simp; omega) =
      if i < data.length then data.getD i 0 else 0 := by
    by_cases hilt : i < data.length
    · rw [List.getElem_append_left hilt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hilt, Option.getD_some]
      simp [hilt]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [hilt]
  change (((data ++ List.replicate (rate - data.length) 0).modify data.length (· ^^^ EthVRF.Shake.padFirst)).modify
      (rate - 1) (· ^^^ padLast))[i]'(by simpa [EthVRF.Shake.padBlock] using hi) = padByte data i
  rw [getElem_modify_eq, getElem_modify_eq]
  simp only [padByte, rate, EthVRF.Shake.padFirst, padLast, Nat.reduceSub, hbase]

theorem padBlock_eq_map {data : List UInt8} (h : data.length < 136) :
    EthVRF.Shake.padBlock data = (List.range 136).map (padByte data) := by
  apply List.ext_getElem
  · simp [padBlock_length h]
  · intro i h1 h2
    rw [padBlock_getElem h h1]
    simp

theorem rateBytes_eq_take_stateBytes (A : KeccakState) :
    EthVRF.Shake.rateBytes A = (stateBytes A).take 136 := by
  rw [EthVRF.Shake.rateBytes, show (136 : Nat) = 8 * 17 from rfl, take_stateBytes, wordsBytes]
  have htake : A.toList.take 17 = (List.range 17).map (Keccak.lane A) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < 17 := by simpa using h2
      simp [Keccak.lane, Array.getD_eq_getD_getElem?, show i < 25 by omega]
  rw [htake, List.flatMap_map]

private theorem getD_replicate_zero (n m : Nat) :
    (List.replicate n (0 : UInt8)).getD m 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : m < n
  · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact h),
      List.getElem_replicate, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega), Option.getD_none]

theorem stateOf_zero : stateOf (List.replicate 200 0) = Vector.replicate 25 0 := by
  apply Vector.ext
  intro i hi
  rw [stateOf, Vector.getElem_ofFn, Vector.getElem_replicate]
  unfold littleEndianLane
  have hstep : ∀ (l : List Nat),
      l.foldl (fun acc k => acc ||| ((List.replicate 200 (0 : UInt8)).getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64) (0 : UInt64) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      rw [List.foldl_cons, getD_replicate_zero]
      have h0 : (0 : UInt64) ||| ((0 : UInt8).toUInt64 <<< (8 * k).toUInt64) = 0 := by
        apply UInt64.toBitVec_inj.mp
        simp
      rw [h0]
      exact ih
  exact hstep (List.range 8)

/-- For any input `data` shorter than one SHAKE256 rate block (`data.length < 136`),
`LeanVrf.shake40 data` equals the first 40 bytes of `keccakF (xorBlock (replicate 200 0) (padBlock data))`. -/
theorem shake40_short {data : List UInt8} (h : data.length < 136) :
    LeanVrf.shake40 data =
      (keccakF (xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock data))).take 40 := by
  unfold LeanVrf.shake40 LeanVrf.valueBytes EthVRF.Shake.shake256 EthVRF.Shake.shake256With
  have hdiv : data.length / rate = 0 := Nat.div_eq_of_lt h
  have h40 : (40 - 1) / rate = 0 := by decide
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hdiv, h40,
    EthVRF.Shake.absorbWith, EthVRF.Shake.squeezeWith, absorbBlockWith,
    Id.run, pure, bind]
  rw [rateBytes_eq_take_stateBytes, List.take_take, Nat.min_eq_left (by decide)]
  rw [keccakF, xorBlock, stateOf_stateBytes, stateOf_zero]
  congr 2

theorem stateOf_padBlock_zero {block : List UInt8} (hb : block.length = 136) :
    stateOf (block ++ List.replicate 64 0) = xorRate (Vector.replicate 25 0) (littleEndianLane block) := by
  apply Vector.ext
  intro i hi
  rw [stateOf, xorRate, Vector.getElem_ofFn, Vector.getElem_ofFn]
  have hlane0 : Keccak.lane (Vector.replicate 25 0) i = 0 := by
    simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]
  unfold littleEndianLane
  by_cases h17 : i < 17
  · simp only [h17, ↓reduceIte, hlane0, UInt64.zero_xor]
    have hstep : ∀ (l : List Nat) (acc : UInt64), (∀ k ∈ l, k < 8) →
        l.foldl (fun acc k => acc ||| ((block ++ List.replicate 64 0).getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64) acc =
        l.foldl (fun acc k => acc ||| (block.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons k ks ih =>
        intro acc hl
        have hk : k < 8 := hl k (by simp)
        have hlt : 8 * i + k < block.length := by omega
        have hget : (block ++ List.replicate 64 0).getD (8 * i + k) 0 = block.getD (8 * i + k) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [List.foldl_cons, List.foldl_cons, hget]
        exact ih _ (fun x hx => hl x (by simp [hx]))
    exact hstep (List.range 8) 0 (fun k hk => by simpa using hk)
  · simp only [h17, ↓reduceIte, hlane0]
    have hstep : ∀ (l : List Nat), (∀ k ∈ l, k < 8) →
        l.foldl (fun acc k => acc ||| ((block ++ List.replicate 64 0).getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64) (0 : UInt64) = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons k ks ih =>
        intro hl
        have hk : k < 8 := hl k (by simp)
        have hge : block.length ≤ 8 * i + k := by omega
        have hget : (block ++ List.replicate 64 0).getD (8 * i + k) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
          have h2 : 8 * i + k - block.length < 64 := by omega
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate, Option.getD_some]
        rw [List.foldl_cons, hget]
        have h0 : (0 : UInt64) ||| ((0 : UInt8).toUInt64 <<< (8 * k).toUInt64) = 0 := by
          apply UInt64.toBitVec_inj.mp; simp
        rw [h0]
        exact ih (fun x hx => hl x (by simp [hx]))
    exact hstep (List.range 8) (fun k hk => by simpa using hk)

theorem shake40_short_pad {data : List UInt8} (h : data.length < 136) :
    LeanVrf.shake40 data =
      (keccakF (EthVRF.Shake.padBlock data ++ List.replicate 64 0)).take 40 := by
  rw [shake40_short h, keccakF, keccakF, xorBlock, stateOf_stateBytes, stateOf_zero,
      stateOf_padBlock_zero (padBlock_length h)]

/-- `LeanVrf.littleEndian 8 slot.toNat` equals `wordBytes slot`. -/
theorem littleEndian_8_eq_wordBytes (slot : UInt64) :
    LeanVrf.littleEndian 8 slot.toNat = wordBytes slot := by
  unfold LeanVrf.littleEndian wordBytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

/-- Indexed loop formulation of `LeanVrf.climb` over levels `0..n-1`. -/
def climbTo (leafVal : List UInt8) (slot : Nat) (proofBytes : List UInt8) : Nat → List UInt8
  | 0 => leafVal
  | k + 1 =>
    let cur := climbTo leafVal slot proofBytes k
    let sib := (proofBytes.drop (40 * (k + 1))).take 40
    if (slot >>> k) % 2 == 0 then LeanVrf.node cur sib else LeanVrf.node sib cur

private theorem foldl_climb_prefix (leafVal : List UInt8) (slot : Nat) (proofBytes : List UInt8) :
    ∀ n,
      (((List.range n).map fun i => (proofBytes.drop (40 * (i + 1))).take 40).zipIdx).foldl
        (fun current (sibling, level) =>
          if (slot >>> level) % 2 == 0 then LeanVrf.node current sibling else LeanVrf.node sibling current)
        leafVal = climbTo leafVal slot proofBytes n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.zipIdx_append,
      List.foldl_append, foldl_climb_prefix leafVal slot proofBytes n]
    simp [climbTo, List.length_map, List.length_range]

/-- `LeanVrf.climb` over `proof.path` equals `climbTo leafVal slot proof.bytes.toList 32`. -/
theorem climb_eq_climbTo (leafVal : List UInt8) (slot : Nat) (proof : LeanVrf.Proof) :
    LeanVrf.climb leafVal slot proof.path = climbTo leafVal slot proof.bytes.toList 32 := by
  unfold LeanVrf.climb LeanVrf.Proof.path LeanVrf.treeDepth LeanVrf.valueBytes
  exact foldl_climb_prefix leafVal slot proof.bytes.toList 32

/-- `LeanVrf.verify` rewritten in terms of `climbTo` and `decide`. -/
theorem verify_eq_decide_climbTo (pkBytes : Vector UInt8 40) (slot : UInt64)
    (proofBytes : Vector UInt8 1320) :
    LeanVrf.verify ⟨pkBytes⟩ slot ⟨proofBytes⟩ =
      decide (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat)
        slot.toNat proofBytes.toList 32 = pkBytes.toList) := by
  unfold LeanVrf.verify LeanVrf.Proof.secret LeanVrf.valueBytes
  rw [climb_eq_climbTo, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- Length of `LeanVrf.shake40 data` is 40 when `data.length < 136`. -/
theorem length_shake40_short {data : List UInt8} (h : data.length < 136) :
    (LeanVrf.shake40 data).length = 40 := by
  rw [shake40_short h, List.length_take, keccakF, length_stateBytes]
  decide

/-- Length of `climbTo` is 40 when the leaf value has length 40. -/
theorem length_climbTo {leafVal : List UInt8} (hl : leafVal.length = 40)
    (slot : Nat) (proofBytes : List UInt8) (hproof : proofBytes.length = 1320) :
    ∀ k ≤ 32, (climbTo leafVal slot proofBytes k).length = 40
  | 0, _ => hl
  | k + 1, hk => by
    have hcur := length_climbTo hl slot proofBytes hproof k (by omega)
    have hsib : ((proofBytes.drop (40 * (k + 1))).take 40).length = 40 := by
      simp [hproof]; omega
    unfold climbTo LeanVrf.node
    split_ifs
    · exact length_shake40_short (by simp [hcur, hsib])
    · exact length_shake40_short (by simp [hcur, hsib])

/-- Bit-test equivalence for the VRF climb loop: `((slot >>> k) &&& 1) == 0` iff `(slot.toNat >>> k) % 2 == 0`. -/
theorem bit0_shift_eq (slot : BitVec 64) (k : Nat) :
    ((slot >>> k) &&& 1#64 == 0#64) = ((slot.toNat >>> k) % 2 == 0) := by
  have h1 : ((slot >>> k) &&& 1#64).toNat = (slot.toNat >>> k) % 2 := by
    simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_one_is_mod]
  cases h : (slot.toNat >>> k) % 2 == 0
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro heq
    have := congrArg BitVec.toNat heq
    rw [h1] at this
    exact h this
  · simp only [beq_iff_eq] at h ⊢
    apply BitVec.eq_of_toNat_eq
    simpa [h1] using h

end EthVRF.Proofs.Common

module

public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Proofs.Basic
public import EthXmssKeygen.Proofs.Run

/-!
# Bytes in lanes

The kernels read and write 20-byte values as three little-endian words, and hash one-block messages
that they assemble in the lanes of a Keccak state.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-- The number that bytes write in little-endian order. -/
def leNat (l : Spec.Bytes) : ℕ := l.foldr (fun b n => b.toNat + 256 * n) 0

/-- The three words that hold the 20 bytes `l`, the last one on 32 bits. -/
def IsDigest (l : Spec.Bytes) (d0 d1 d2 : ℕ) : Prop :=
  l.length = 20 ∧ d0 = leNat (l.take 8) ∧ d1 = leNat ((l.drop 8).take 8) ∧ d2 = leNat (l.drop 16)

/-- Lane `i` of a one-block message of Keccak-256, padding included. -/
def blockLane (data : Spec.Bytes) (i : ℕ) : ℕ :=
  if i < 17 then leNat (((Keccak.padBlock Keccak.padFirst data).drop (8 * i)).take 8) else 0

@[simp] theorem leNat_nil : leNat [] = 0 := rfl

@[simp] theorem leNat_cons (b : UInt8) (l : Spec.Bytes) :
    leNat (b :: l) = b.toNat + 256 * leNat l := rfl

theorem leNat_append (a b : Spec.Bytes) :
    leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, leNat_cons, ih, List.length_cons]; ring

theorem leNat_lt (l : Spec.Bytes) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := b.toNat_lt
    simp only [leNat_cons, List.length_cons, pow_succ]
    omega

/-- Byte strings of one length that write the same number are equal. -/
theorem leNat_inj : ∀ {l l' : Spec.Bytes}, l.length = l'.length → leNat l = leNat l' → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, h' => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [leNat_cons] at h'
    have h1 : a = b := UInt8.toNat_inj.mp (by omega)
    have h2 : l = l' := leNat_inj (by simpa using h) (by omega)
    rw [h1, h2]

theorem bytes_length (l : List Std.U8) : (bytes l).length = l.length := by simp [bytes]

/-- The disjoint union of bits is a sum. -/
theorem or_shiftLeft_eq_add {a k : ℕ} (b : ℕ) (h : a < 2 ^ k) : a ||| b <<< k = a + 2 ^ k * b := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm b, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

/-- One more byte of a prefix adds its value, or zero past the end. -/
private theorem leNat_take_succ (l : Spec.Bytes) (k : ℕ) :
    leNat (l.take (k + 1)) = leNat (l.take k) + 256 ^ k * (l.getD k 0).toNat := by
  by_cases h : k < l.length
  · rw [List.take_succ_eq_append_getElem h, leNat_append]
    simp [List.length_take, Nat.min_eq_left h.le, List.getD_eq_getElem?_getD, h]
  · simp [List.take_of_length_le (Nat.not_lt.mp h), List.take_of_length_le
      ((Nat.not_lt.mp h).trans (Nat.le_succ k)), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.not_lt.mp h)]

private theorem leNat_take_lt (l : Spec.Bytes) (k : ℕ) : leNat (l.take k) < 2 ^ (8 * k) := by
  refine (leNat_lt _).trans_le ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by simp)

/-- A lane of a block, as the specification reads it. -/
theorem littleEndianLane_toNat (l : Spec.Bytes) (i : ℕ) :
    (Keccak.littleEndianLane l i).toNat = leNat ((l.drop (8 * i)).take 8) := by
  have key : ∀ k ≤ 8, ((List.range k).foldl (fun (acc : UInt64) k ↦ acc |||
      ((l.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64)) 0).toNat =
      leNat ((l.drop (8 * i)).take k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toNat_or,
        ih (by omega), leNat_take_succ]
      have h1 : ((l.drop (8 * i)).getD k 0) = l.getD (8 * i + k) 0 := by
        simp [List.getD_eq_getElem?_getD]
      have hb := (l.getD (8 * i + k) 0).toNat_lt
      have h2 : ((l.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64).toNat =
          (l.getD (8 * i + k) 0).toNat <<< (8 * k) := by
        have h3 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
          simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
        rw [UInt64.toNat_shiftLeft, h3, UInt8.toNat_toUInt64, Nat.shiftLeft_eq]
        apply Nat.mod_eq_of_lt
        calc _ < 2 ^ 8 * 2 ^ (8 * k) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
          _ = 2 ^ (8 + 8 * k) := by rw [pow_add]
          _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h1, h2, or_shiftLeft_eq_add _ (leNat_take_lt _ _), pow_mul]
      norm_num
  exact key 8 le_rfl

private theorem fromLEBytes_toNat (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map U8.bv)).toNat = leNat (bytes l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
    have hl := leNat_lt (bytes l)
    rw [bytes_length, show 256 = 2 ^ 8 from rfl, ← pow_mul] at hl
    have hp : 2 ^ (8 * (l.length + 1)) = 2 ^ 8 * 2 ^ (8 * l.length) := by rw [← pow_add]; ring_nf
    have hp0 : 0 < 2 ^ (8 * l.length) := by positivity
    change (BitVec.setWidth (8 * (b.bv :: l.map U8.bv).length) b.bv |||
      ((BitVec.fromLEBytes (l.map U8.bv)).setWidth (8 * (b.bv :: l.map U8.bv).length) <<< 8)).toNat
        = b.bv.toNat + 256 * leNat (bytes l)
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih, List.length_cons, List.length_map]
    rw [Nat.mod_eq_of_lt (a := b.bv.toNat) (by rw [hp]; nlinarith),
      Nat.mod_eq_of_lt (a := leNat _) (by rw [hp]; nlinarith),
      Nat.mod_eq_of_lt (by rw [hp, Nat.shiftLeft_eq]; nlinarith), or_shiftLeft_eq_add _ hb]
    norm_num

theorem leNat_toLEBytes : ∀ (k : ℕ) (v : BitVec (8 * k)),
    leNat (bytes (v.toLEBytes.map (@UScalar.mk UScalarTy.U8))) = v.toNat
  | 0, v => by
    have := v.isLt
    unfold BitVec.toLEBytes
    have h0 : v.toNat = 0 := by omega
    rw [h0]
    rfl
  | k + 1, v => by
    have hv := v.isLt
    have hp : 2 ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by rw [← pow_add]; ring_nf
    have ih := leNat_toLEBytes k (((v >>> 8).setWidth (8 * (k + 1) - 8)).cast (by omega))
    have hc : ∀ {m n : ℕ} (h : m = n) (w : BitVec m), (w.cast h).toLEBytes = w.toLEBytes := by
      intro m n h w; subst h; rfl
    rw [hc] at ih
    unfold BitVec.toLEBytes
    rw [ite_eq_left (by omega)]
    have h8 : (UInt8.ofBitVec (v.setWidth 8)).toNat = v.toNat % 2 ^ 8 := by
      simp [UInt8.toNat]
    have hs : 8 * (k + 1) - 8 = 8 * k := by omega
    change (UInt8.ofBitVec (v.setWidth 8)).toNat + 256 * leNat (bytes _) = _
    rw [ih, h8]
    simp only [BitVec.toNat_cast, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, hs]
    rw [Nat.mod_eq_of_lt (a := v.toNat / 2 ^ 8) (by rw [hp] at hv; exact Nat.div_lt_of_lt_mul hv)]
    omega

/-- A digest is determined by its three words. -/
theorem IsDigest.unique {l l' : Spec.Bytes} {d0 d1 d2 : ℕ} (h : IsDigest l d0 d1 d2)
    (h' : IsDigest l' d0 d1 d2) : l = l' := by
  obtain ⟨h, a, b, c⟩ := h
  obtain ⟨h', a', b', c'⟩ := h'
  have e1 : l.take 8 = l'.take 8 := leNat_inj (by simp [h, h']) (a ▸ a')
  have e2 : (l.drop 8).take 8 = (l'.drop 8).take 8 := leNat_inj (by simp [h, h']) (b ▸ b')
  have e3 : l.drop 16 = l'.drop 16 := leNat_inj (by simp [h, h']) (c ▸ c')
  have e : ∀ m : Spec.Bytes, m = m.take 8 ++ ((m.drop 8).take 8 ++ m.drop 16) := fun m => by
    conv_lhs => rw [← List.take_append_drop 8 m, ← List.take_append_drop 8 (m.drop 8)]
    rw [List.drop_drop]
  rw [e l, e l', e1, e2, e3]

theorem IsDigest.of_append {a b c : Spec.Bytes} (ha : a.length = 8) (hb : b.length = 8)
    (hc : c.length = 4) : IsDigest (a ++ (b ++ c)) (leNat a) (leNat b) (leNat c) := by
  refine ⟨by simp [ha, hb, hc], ?_, ?_, ?_⟩
  · rw [List.take_left' ha]
  · rw [List.drop_left' ha, List.take_left' hb]
  · rw [show 16 = a.length + 8 by omega, ← List.drop_drop, List.drop_left' rfl, List.drop_left' hb]

theorem leNat_wordBytes_take (w : UInt64) (k : ℕ) (hk : k ≤ 8) :
    leNat ((Keccak.wordBytes w).take k) = w.toNat % 2 ^ (8 * k) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [leNat_take_succ, ih (by omega)]
    have h3 : (8 * k).toUInt64.toNat % 64 = 8 * k := by
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have h : ((Keccak.wordBytes w).getD k 0).toNat = w.toNat / 2 ^ (8 * k) % 256 := by
      have hk8 : k < 8 := by omega
      simp only [Keccak.wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk8, Option.map_some, Option.getD_some, UInt64.toNat_toUInt8,
        UInt64.toNat_shiftRight, h3, Nat.shiftRight_eq_div_pow]
    rw [h, show 256 ^ k = 2 ^ (8 * k) by rw [pow_mul]; norm_num, Nat.mul_add, pow_add,
      Nat.mod_mul]
    rfl

/-- A lane of the state that Rust lanes hold, as a number. -/
theorem lane_lanes_toNat (st : Array Std.U64 25#usize) (i : ℕ) (hi : i < 25) :
    (Keccak.lane (lanes st) i).toNat = (st.val[i]!).val :=
  congrArg UInt64.toNat (lane_lanes st i hi)

theorem lane_zero (i : ℕ) (h : i < 25) : Keccak.lane (Vector.replicate 25 0) i = 0 := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, h]

/-- A state that holds a one-block message permutes to a state that starts with its hash. -/
theorem th_of_blockLane {π : Oracle} (hπ : π.IsKeccak) (P a x : Spec.Bytes)
    (hlen : (P ++ a ++ x).length < 136) (st st' : Array Std.U64 25#usize)
    (hst : ∀ i, i < 25 → (st.val[i]!).val = blockLane (P ++ a ++ x) i)
    (hst' : lanes st' = Keccak.keccakF1600 (lanes st)) :
    IsDigest (run π (Spec.th P a x)) (st'.val[0]!).val (st'.val[1]!).val
      ((st'.val[2]!).val % 2 ^ 32) := by
  have hin : (Vector.ofFn fun i : Fin 25 ↦ if i.val < 17 then
      Keccak.lane (Vector.replicate 25 0) i ^^^
        Keccak.littleEndianLane (Keccak.padBlock Keccak.padFirst (P ++ a ++ x)) i
      else Keccak.lane (Vector.replicate 25 0) i) = lanes st := by
    ext i hi
    have h := lane_lanes_toNat st i hi
    rw [hst i hi, blockLane] at h
    have h' : Keccak.lane (lanes st) i = (lanes st)[i] := by
      simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]
    rw [h'] at h
    rw [← UInt64.toNat_inj, h, Vector.getElem_ofFn, lane_zero i hi]
    split
    · simp [littleEndianLane_toNat]
    · rfl
  have hk : Keccak.keccak256 (P ++ a ++ x) = #v[Keccak.lane (lanes st') 0,
      Keccak.lane (lanes st') 1, Keccak.lane (lanes st') 2, Keccak.lane (lanes st') 3] := by
    rw [hst', ← hin]
    simp only [Keccak.keccak256, Keccak.keccak256With, Keccak.rate, Nat.div_eq_of_lt hlen,
      Keccak.absorbWith, Keccak.absorbBlockWith]
    rfl
  have hl : ∀ w, (Keccak.wordBytes w).length = 8 := fun w => by simp [Keccak.wordBytes]
  have hw : ∀ w, leNat (Keccak.wordBytes w) = w.toNat := fun w => by
    rw [← List.take_of_length_le (hl w).le, leNat_wordBytes_take w 8 le_rfl]
    exact Nat.mod_eq_of_lt w.toNat_lt
  have hr : run π (Spec.th P a x) = Keccak.wordBytes (Keccak.lane (lanes st') 0) ++
      (Keccak.wordBytes (Keccak.lane (lanes st') 1) ++
        (Keccak.wordBytes (Keccak.lane (lanes st') 2)).take 4) := by
    rw [run_th hπ, hk]
    simp [Keccak.digestBytes, List.take_append, hl, List.take_of_length_le]
  rw [hr, ← lane_lanes_toNat st' 0 (by omega), ← lane_lanes_toNat st' 1 (by omega),
    ← lane_lanes_toNat st' 2 (by omega), ← hw, ← hw, ← leNat_wordBytes_take _ 4 (by omega)]
  exact IsDigest.of_append (hl _) (hl _) (by simp [hl])

private theorem bytes_slice (l : List Std.U8) (a b : ℕ) :
    bytes (l.slice a b) = ((bytes l).drop a).take (b - a) := by
  simp [bytes, List.slice, List.map_take, List.map_drop]

theorem U64_from_le_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leNat (bytes a.val) := by
  rw [← fromLEBytes_toNat]; rfl

theorem U32_from_le_val (a : Array Std.U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leNat (bytes a.val) := by
  rw [← fromLEBytes_toNat]; rfl

/-- Reading `N` bytes of an array as an array of their own succeeds within the bounds. -/
theorem index_try_from {M : Std.Usize} (P : Array Std.U8 M) (i j N : Std.Usize)
    (h : j.val = i.val + N.val) (hj : j.val ≤ M.val) :
    ∃ s a, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) P { start := i, «end» := j } = ok s ∧
      core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s = ok (.Ok a) ∧
      bytes a.val = ((bytes P.val).drop i.val).take N.val := by
  have hP : P.to_slice.val = P.val := by simp [Array.to_slice]
  have hl : (P.to_slice.val.slice i.val j.val).length = N.val := by
    have : P.val.length = M.val := by simp
    rw [hP]
    simp only [List.slice, List.length_take, List.length_drop]; omega
  have hc : i ≤ j ∧ j.val ≤ P.to_slice.length := by
    constructor
    · scalar_tac
    · simpa [Slice.length, Array.to_slice] using hj
  let s : Slice Std.U8 := .from (P.to_slice.val.slice i.val j.val) (by rw [hl]; scalar_tac)
  have hs : s.val = P.to_slice.val.slice i.val j.val := Slice.from_val _ _
  refine ⟨s, .from s.val (by rw [hs, hl]), ?_, ?_, ?_⟩
  · change core.slice.index.SliceIndexRangeUsizeSlice.index { start := i, «end» := j } _ = _
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index
    rw [ite_eq_left hc]
  · unfold core.array.TryFromArrayCopySlice.try_from
    rw [dite_eq_left (by rw [Slice.length, hs, hl])]
  · rw [Array.from_val, hs, hP, bytes_slice, h, Nat.add_sub_cancel_left]

/-- `unpack_pp` returns the three words of the public parameter. -/
theorem unpack_pp_spec (P : Array Std.U8 20#usize) :
    ∃ p0 p1 p2, xmss.fused.unpack_pp P = ok (p0, p1, p2) ∧
      IsDigest (bytes P.val) p0.val p1.val p2.val := by
  obtain ⟨s, a, h1, h2, h3⟩ := index_try_from P 0#usize 8#usize 8#usize (by simp) (by simp)
  obtain ⟨t, b, k1, k2, k3⟩ := index_try_from P 8#usize 16#usize 8#usize (by simp) (by simp)
  have hP : P.val.length = 20 := by simp
  have hi : ∀ i : Std.Usize, (h : i.val < 20) → P.index_usize i = ok (P.val[i.val]) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := exists_of_spec (Array.index_usize_spec P i (by simpa using hi))
    exact hx
  refine ⟨_, _, _, by
    simp only [xmss.fused.unpack_pp, h1, h2, k1, k2, core.result.Result.unwrap, Std.bind_ok, lift,
      hi 16#usize (by simp), hi 17#usize (by simp), hi 18#usize (by simp), hi 19#usize (by simp)]
    rfl, by simp [bytes], ?_, ?_, ?_⟩
  · rw [U64_from_le_val, h3]; rfl
  · rw [U64_from_le_val, k3]; rfl
  · rw [U64_from_le_val]
    have hd : P.val.drop 16 = [P.val[16], P.val[17], P.val[18], P.val[19]] := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.length_cons, List.length_nil] at h2
      rw [List.getElem_drop]
      interval_cases n <;> rfl
    have : (bytes P.val).drop 16 = bytes (P.val.drop 16) := by simp [bytes]
    rw [this, hd]
    simp [bytes, Array.make]

/-- `read_digest20` returns the three words of a digest. -/
theorem read_digest20_spec (d : Array Std.U8 20#usize) :
    ∃ d0 d1 d2, xmss.fused.read_digest20 d = ok (d0, d1, d2) ∧
      IsDigest (bytes d.val) d0.val d1.val d2.val := by
  obtain ⟨s, a, h1, h2, h3⟩ := index_try_from d 0#usize 8#usize 8#usize (by simp) (by simp)
  obtain ⟨t, b, k1, k2, k3⟩ := index_try_from d 8#usize 16#usize 8#usize (by simp) (by simp)
  obtain ⟨u, c, l1, l2, l3⟩ := index_try_from d 16#usize 20#usize 4#usize (by simp) (by simp)
  have hd : d.val.length = 20 := by simp
  refine ⟨_, _, _, by
    simp only [xmss.fused.read_digest20, h1, h2, k1, k2, l1, l2, core.result.Result.unwrap,
      Std.bind_ok, lift]
    rfl, by simp [bytes], ?_, ?_, ?_⟩
  · rw [U64_from_le_val, h3]; rfl
  · rw [U64_from_le_val, k3]; rfl
  · have : (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes c)).val =
        (core.num.U32.from_le_bytes c).val := by simp
    rw [this, U32_from_le_val, l3]
    exact congrArg leNat (List.take_of_length_le (by simp [bytes]))

private theorem setSlice_digest {a b c d : List Std.U8} (ha : a.length = 8) (hb : b.length = 8)
    (hc : c.length = 4) (hd : d.length = 20) :
    ((d.setSlice! 0 a).setSlice! 8 b).setSlice! 16 c = a ++ (b ++ c) := by
  have ea : a.take 8 = a := List.take_of_length_le ha.le
  have eb : b.take 8 = b := List.take_of_length_le hb.le
  have ec : c.take 4 = c := List.take_of_length_le hc.le
  simp [List.setSlice!, ha, hb, hc, hd, ea, eb, ec, List.take_append, List.drop_append]

/-- `write_digest20` writes the first 20 bytes of a state. -/
theorem write_digest20_spec (st : Array Std.U64 25#usize) (dst : Array Std.U8 20#usize) :
    ∃ d, xmss.fused.write_digest20 st dst = ok d ∧
      IsDigest (bytes d.val) (st.val[0]!).val (st.val[1]!).val ((st.val[2]!).val % 2 ^ 32) := by
  apply exists_of_spec
  unfold xmss.fused.write_digest20
  step*
  have hst : st.val.length = 25 := by simp
  have hdst : dst.val.length = 20 := by simp
  have l0 : a.val.length = 8 := by simp
  have l1 : a1.val.length = 8 := by simp
  have l2 : a2.val.length = 4 := by simp
  have hd : (index_mut_back2 s8).val = a.val ++ (a1.val ++ a2.val) := by
    rw [s6_post2, s3_post2, s_post2, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post]
    simp only [Array.val_to_slice]
    exact setSlice_digest l0 l1 l2 hdst
  have hb : ∀ k l : List Std.U8, bytes (k ++ l) = bytes k ++ bytes l := by simp [bytes]
  have e0 : leNat (bytes a.val) = i.val := by rw [a_post]; exact leNat_toLEBytes 8 i.bv
  have e1 : leNat (bytes a1.val) = i1.val := by rw [a1_post]; exact leNat_toLEBytes 8 i1.bv
  have e2 : leNat (bytes a2.val) = i2.val % 2 ^ 32 := by
    rw [a2_post]
    refine (leNat_toLEBytes 4 i3.bv).trans ?_
    rw [i3_post]
    exact UScalar.cast_val_eq _ _
  rw [hd, hb, hb, getElem!_pos st.val 0 (by omega), getElem!_pos st.val 1 (by omega),
    getElem!_pos st.val 2 (by omega), ← i_post, ← i1_post, ← i2_post, ← e0, ← e1, ← e2]
  exact IsDigest.of_append (by simp [bytes_length, l0]) (by simp [bytes_length, l1])
    (by simp [bytes_length, l2])

/-- The loop of `par_f1600` permutes the states that its range still holds. -/
private theorem par_f1600_loop_spec (h : KeccakF) {W : Std.Usize}
    (r : core.ops.range.Range Std.Usize)
    (s : Array (Array Std.U64 25#usize) W) (hr : r.end = W) :
    WP.spec (keccak.simd.par_f1600_loop r s) fun s' => ∀ i, i < W.val →
      lanes (s'.val[i]!) = if r.start.val ≤ i then Keccak.keccakF1600 (lanes (s.val[i]!))
        else lanes (s.val[i]!) := by
  unfold keccak.simd.par_f1600_loop
  by_cases hlt : r.start.val < r.end.val
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec r hlt)
    rintro ⟨o, r'⟩ ⟨rfl, h1, h2⟩
    have hs : s.val.length = W.val := by simp
    have hw : r.start.val < W.val := by rw [hr] at hlt; exact hlt
    apply WP.spec_bind (Array.index_mut_usize_spec s r.start (by simpa using hw))
    rintro ⟨a, back⟩ ⟨rfl, rfl⟩
    have hsl : r.start.val < s.val.length := by omega
    obtain ⟨b, hb, hb'⟩ := h s.val[r.start.val]
    apply WP.spec_bind (WP.spec_mono (spec_of_exists ⟨b, hb, rfl⟩) fun x hx => hx)
    rintro _ rfl
    apply WP.spec_mono (par_f1600_loop_spec h r' (s.set r.start b) (h2.trans hr))
    intro s' hs' i hi
    rw [hs' i hi, h1, Array.set_val_eq]
    by_cases hir : r.start.val = i
    · subst hir
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, getElem!_pos _ _ (by simpa using hi),
        List.getElem_set_self, hb', getElem!_pos]
    · rw [show (s.val.set r.start.val b)[i]! = s.val[i]! by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hir]]
      by_cases h3 : r.start.val ≤ i
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
  · apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
    rintro ⟨o, r'⟩ ⟨rfl, rfl⟩
    refine (WP.spec_ok _).mpr fun i hi => ?_
    rw [ite_eq_right (by rw [hr] at hlt; omega)]
termination_by r.end.val - r.start.val
decreasing_by rw [h1, h2]; omega

/-- `par_f1600` permutes each of its states. -/
theorem par_f1600_spec (h : KeccakF) {W : Std.Usize} (s : Array (Array Std.U64 25#usize) W) :
    ∃ s', keccak.simd.par_f1600 s = ok s' ∧
      ∀ i, i < W.val → lanes (s'.val[i]!) = Keccak.keccakF1600 (lanes (s.val[i]!)) := by
  apply exists_of_spec
  apply WP.spec_mono (par_f1600_loop_spec h { start := 0#usize, «end» := W } s rfl)
  intro s' hs' i hi
  rw [hs' i hi, ite_eq_left (by simp)]

/-- The first `k` bytes write the number modulo `256 ^ k`. -/
theorem leNat_take (l : Spec.Bytes) (k : ℕ) : leNat (l.take k) = leNat l % 256 ^ k := by
  by_cases h : k ≤ l.length
  · conv_rhs => rw [← List.take_append_drop k l, leNat_append, List.length_take, Nat.min_eq_left h]
    have := leNat_lt (l.take k)
    rw [List.length_take, Nat.min_eq_left h] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · have h := (Nat.not_le.mp h).le
    rw [List.take_of_length_le h, Nat.mod_eq_of_lt
      ((leNat_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) h))]

/-- Without its first `k` bytes, a byte string writes the quotient by `256 ^ k`. -/
theorem leNat_drop (l : Spec.Bytes) (k : ℕ) : leNat (l.drop k) = leNat l / 256 ^ k := by
  by_cases h : k ≤ l.length
  · conv_rhs => rw [← List.take_append_drop k l, leNat_append, List.length_take, Nat.min_eq_left h]
    have := leNat_lt (l.take k)
    rw [List.length_take, Nat.min_eq_left h] at this
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]
  · have h := (Nat.not_le.mp h).le
    rw [List.drop_eq_nil_of_le h, Nat.div_eq_of_lt
      ((leNat_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) h)), leNat_nil]

/-- A word shifted left over a smaller one in a 64-bit lane adds the bits that stay in the lane. -/
theorem or_shiftLeft_mod {a k : ℕ} (b : ℕ) (h : a < 2 ^ k) (hk : k ≤ 64) :
    a ||| (b <<< k) % 2 ^ 64 = a + 2 ^ k * (b % 2 ^ (64 - k)) := by
  have : (b <<< k) % 2 ^ 64 = (b % 2 ^ (64 - k)) <<< k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hm, Nat.add_sub_cancel_left, pow_add, Nat.mul_comm b,
      Nat.mul_mod_mul_left, Nat.mul_comm]
  rw [this, or_shiftLeft_eq_add _ h]

/-- The padding of a last block: the first byte, zeros, and the last byte. -/
theorem padBlock_eq (f : UInt8) (data : Spec.Bytes) (h : data.length < 135) :
    Keccak.padBlock f data =
      data ++ (f :: (List.replicate (134 - data.length) 0 ++ [Keccak.padLast])) := by
  obtain ⟨n, hn⟩ : ∃ n, 135 = data.length + 1 + n := Nat.exists_eq_add_of_le (by omega)
  have h1 : Keccak.rate - data.length = n + 1 + 1 := by simp only [Keccak.rate]; omega
  have h2 : 134 - data.length = n := by omega
  have h3 : Keccak.rate - 1 = data.length + (n + 1) := by simp only [Keccak.rate]; omega
  have e : ∀ (l m : Spec.Bytes) (i : ℕ) (g : UInt8 → UInt8),
      (l ++ m).modify (l.length + i) g = l ++ m.modify i g := by
    intro l m i g
    induction l with
    | nil => simp
    | cons x l ih => simp [Nat.add_right_comm _ 1 i, ih]
  have e1 : (data ++ List.replicate (n + 1 + 1) 0).modify data.length (· ^^^ f) =
      data ++ (List.replicate (n + 1 + 1) 0).modify 0 (· ^^^ f) := e data _ 0 _
  have e2 := e (List.replicate n 0) [0] 0 (· ^^^ Keccak.padLast)
  rw [List.length_replicate, Nat.add_zero] at e2
  rw [Keccak.padBlock, h1, h2, h3, e1, e, List.replicate_succ, List.modify_zero_cons,
    List.modify_succ_cons, List.replicate_succ', e2]
  simp

/-- The big-endian bytes of a 32-bit word. -/
theorem bytes_to_be_bytes (x : Std.U32) :
    bytes (core.num.U32.to_be_bytes x).val = Spec.be 4 x.val := by
  have hx : x.val < 2 ^ 32 := x.bv.isLt
  have h : bytes (core.num.U32.to_be_bytes x).val =
      (bytes (x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))).reverse := by
    simp [core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]
  rw [h, List.reverse_eq_iff]
  refine leNat_inj (by simp [bytes, Spec.be]) ((leNat_toLEBytes 4 x.bv).trans ?_)
  change x.val = _
  simp [Spec.be, List.range_succ]
  omega

end EthXmssKeygen

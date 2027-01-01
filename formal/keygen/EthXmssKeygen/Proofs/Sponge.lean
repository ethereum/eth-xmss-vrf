module

public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Proofs.Basic
public import EthXmssKeygen.Proofs.SpongeSpec

/-!
# The scalar sponge

The byte-buffered hasher of `src/keccak/scalar.rs` against the specification's sponge.
-/

public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS leanXMSS.Keccak

namespace EthXmssKeygen.Sponge

/-! ### Words and bytes -/

private theorem bytes_getElem? (l : List Std.U8) (i : ℕ) :
    (bytes l)[i]? = l[i]?.map fun b => UInt8.ofBitVec b.bv := by simp [bytes]

private theorem bytes_getD (l : List Std.U8) (i : ℕ) :
    (bytes l).getD i 0 = UInt8.ofBitVec (l[i]!).bv := by
  rw [List.getD_eq_getElem?_getD, bytes_getElem?, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl

private theorem littleEndianLane_bit (l : List UInt8) (i j : ℕ) (hj : j < 64) :
    (littleEndianLane l i).toBitVec.getLsbD j =
      (l.getD (8 * i + j / 8) 0).toBitVec.getLsbD (j % 8) := by
  have key : ∀ n ≤ 8, ((List.range n).foldl (fun acc k ↦ acc ||| ((l.getD (8 * i + k) 0).toUInt64
      <<< (8 * k).toUInt64)) (0 : UInt64)).toBitVec.getLsbD j =
      (decide (j < 8 * n) && (l.getD (8 * i + j / 8) 0).toBitVec.getLsbD (j % 8)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : ((8 * n).toUInt64.toBitVec % 64).toNat = 8 * n := by
        simp [Nat.toUInt64]; omega
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or, BitVec.getLsbD_or,
        ih (by omega), UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hs,
        BitVec.getLsbD_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
      by_cases h1 : j < 8 * n
      · simp [h1, show j < 8 * (n + 1) by omega]
      · by_cases h2 : j < 8 * (n + 1)
        · have h3 : j / 8 = n := by omega
          have h4 : j % 8 = j - 8 * n := by omega
          simp [h1, h2, h3, h4, hj]; omega
        · have : 8 ≤ j - 8 * n := by omega
          simp [h1, h2, BitVec.getLsbD_of_ge _ _ this]
  rw [littleEndianLane, key 8 le_rfl]
  simp [hj]

private theorem from_le_bytes_eq (b : Array Std.U8 8#usize) (l : List UInt8) (i : ℕ)
    (h : ∀ k < 8, UInt8.ofBitVec (b.val[k]!).bv = l.getD (8 * i + k) 0) :
    UInt64.ofBitVec (core.num.U64.from_le_bytes b).bv = littleEndianLane l i := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [littleEndianLane_bit l i j hj, ← h _ (by omega)]
  have := BitVec.fromLEBytes_getElem! (b.val.map U8.bv) j
  have hl : j / 8 < b.val.length := by simp; omega
  simp only [BitVec.getElem!_eq_testBit_toNat] at this
  have hb : ∀ x : Std.Array Std.U8 8#usize, (core.num.U64.from_le_bytes x).bv.toNat =
      (BitVec.fromLEBytes (x.val.map U8.bv)).toNat := fun x => rfl
  show (core.num.U64.from_le_bytes b).bv.toNat.testBit j = _
  rw [hb, this]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

private theorem to_le_bytes_getElem (w : Std.U64) (k : ℕ) (hk : k < 8) :
    UInt8.ofBitVec ((core.num.U64.to_le_bytes w).val[k]!).bv =
      (wordBytes (UInt64.ofBitVec w.bv)).getD k 0 := by
  have hl : k < w.bv.toLEBytes.length := by
    rw [BitVec.toLEBytes_length]; simpa using hk
  have hs : ((8 * k).toUInt64.toBitVec % 64).toNat = 8 * k := by
    simp [Nat.toUInt64]; omega
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := BitVec.toLEBytes_getElem!_testBit w.bv k j hj
  simp only [BitVec.getElem!_eq_testBit_toNat] at this
  simp only [wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hs,
    BitVec.getLsbD_setWidth, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  rw [show decide (j < 8) = true by simpa using hj, Bool.true_and]
  refine Eq.trans ?_ this
  have hb : (core.num.U64.to_le_bytes w).val = w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp [core.num.U64.to_le_bytes]
  simp only [hb, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

/-! ### The block XOR -/

private theorem xor_block_loop_spec (n : ℕ) (iter : core.ops.range.Range Std.Usize)
    (self : keccak.scalar.Hasher) (he : iter.end.val = 17) (hn : n = 17 - iter.start.val) :
    keccak.scalar.Hasher.xor_block_loop iter self ⦃ h =>
      h.buf = self.buf ∧ h.pos = self.pos ∧ ∀ i < 25, UInt64.ofBitVec (h.state.val[i]!).bv =
        if iter.start.val ≤ i ∧ i < 17 then UInt64.ofBitVec (self.state.val[i]!).bv ^^^
          littleEndianLane (bytes self.buf.val) i
        else UInt64.ofBitVec (self.state.val[i]!).bv ⦄ := by
  induction n generalizing iter self with
  | zero =>
    rw [keccak.scalar.Hasher.xor_block_loop]
    step
    have : ¬ iter.start.val < iter.end.val := by omega
    simp_all only [ite_false, WP.spec_ok, true_and]
    intro i _
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.Hasher.xor_block_loop]
    step
    have hlt : iter.start.val < iter.end.val := by omega
    simp_all only [ite_true]
    step*
    refine ⟨h_post, h_post1, fun j hj => ?_⟩
    rw [h_post2 j hj, o_post.2]
    have hlen : self.buf.val.length = 136 := by simp
    have hw : UInt64.ofBitVec i15.bv =
        littleEndianLane (bytes self.buf.val) iter.start.val := by
      rw [i15_post]
      refine from_le_bytes_eq (Array.make 8#usize [i, i2, i4, i6, i8, i10, i12, i14]) _ _ ?_
      intro k hk
      rw [bytes_getD, getElem!_pos self.buf.val _ (by omega)]
      interval_cases k <;> simp_all [Nat.mul_comm]
    have hset : a.val = self.state.val.set iter.start.val i17 := by simp [a_post]
    by_cases hjs : j = iter.start.val
    · subst hjs
      have hs : iter.start.val < self.state.val.length := by simp; omega
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ← hw, hset,
        getElem!_pos _ _ (by simpa using hs), List.getElem_set_self,
        getElem!_pos self.state.val _ hs, ← i16_post]
      exact congrArg UInt64.ofBitVec i17_post1
    · have : a.val[j]! = self.state.val[j]! := by
        rw [hset]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjs)]
      rw [this]
      congr 1
      simp only [eq_iff_iff]; omega

private theorem xor_block_spec (self : keccak.scalar.Hasher) :
    keccak.scalar.Hasher.xor_block self ⦃ h => h.buf = self.buf ∧ h.pos = self.pos ∧
      lanes h.state = xorRate (lanes self.state) (bytes self.buf.val) ⦄ := by
  refine WP.spec_mono (xor_block_loop_spec 17 _ self rfl rfl) fun h ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
  ext i hi
  have := h3 i hi
  have hl := lane_lanes self.state i hi
  simp only [xorRate, Vector.getElem_ofFn, hl]
  have hl := lane_lanes h.state i hi
  simp only [lane, Array.getD_eq_getD_getElem?,
    Vector.getElem?_toArray, Vector.getElem?_eq_getElem hi, Option.getD_some] at hl
  rw [hl, this]
  simp

private theorem keccak_f_spec (h : KeccakF) (a : Array Std.U64 25#usize) :
    keccak.scalar.keccak_f a ⦃ b => lanes b = keccakF1600 (lanes a) ⦄ := by
  obtain ⟨b, hb, hl⟩ := h a
  simp [hb, hl]

/-! ### Absorbing -/

/-- The hasher after the bytes `data`: bytes of the buffer past the position are free. -/
private structure Absorbed (data : List UInt8) (h : keccak.scalar.Hasher) : Prop where
  pos : h.pos.val = data.length % 136
  state : lanes h.state = absorbed data
  buf : (bytes h.buf.val).take h.pos.val = leftover data

private theorem get_mut_range_spec (s : Slice Std.U8) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ s.val.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r ⦃ o back =>
      ∃ t, o = some t ∧ t.val = s.val.slice r.start.val r.end.val ∧
        t.val.length = r.end.val - r.start.val ∧
        ∀ t' : Slice Std.U8, t'.val.length = r.end.val - r.start.val →
          (back (some t')).val = s.val.setSlice! r.start.val t'.val ⦄ := by
  have hc : r.start ≤ r.end ∧ r.end.val ≤ s.length := ⟨h0, h1⟩
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
  rw [ite_eq_left hc]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, Slice.from_val .., ?_, fun t' ht => ?_⟩
  · simp only [Slice.from_val, List.slice, List.length_take, List.length_drop]; omega
  · have : t'.length = r.end.val - r.start.val := ht
    simp [this]

private theorem get_range_spec (s : Slice Std.U8) (r : core.ops.range.Range Std.Usize)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ s.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s r ⦃ o =>
      ∃ t, o = some t ∧ t.val = s.val.slice r.start.val r.end.val ∧
        t.val.length = r.end.val - r.start.val ⦄ := by
  have hc : r.start ≤ r.end ∧ r.end.val ≤ s.length := ⟨h0, h1⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_left hc]
  simp only [WP.spec_ok]
  refine ⟨_, rfl, Slice.from_val .., ?_⟩
  simp only [Slice.from_val, List.slice, List.length_take, List.length_drop]; omega

/-- Writing a slice into a list, as a concatenation. -/
private theorem setSlice!_eq {α : Type} (l t : List α) (i : ℕ) (h : i + t.length ≤ l.length) :
    l.setSlice! i t = l.take i ++ t ++ l.drop (i + t.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_length]

private theorem setSlice!_getElem! {α : Type} [Inhabited α] (l t : List α) (i x : ℕ)
    (h : i + t.length ≤ l.length) :
    (l.setSlice! i t)[x]! = if i ≤ x ∧ x < i + t.length then t[x - i]! else l[x]! := by
  rw [setSlice!_eq l t i h]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop]
  grind

private theorem Absorbed.append_lt {data d : List UInt8} {a : Array Std.U64 25#usize}
    {b b' : Array Std.U8 136#usize} {i i' : Std.Usize} (inv : Absorbed data ⟨a, b, i⟩)
    (hb : (bytes b'.val).take i'.val = leftover data ++ d) (hi : i'.val = i.val + d.length)
    (hlt : i'.val < 136) : Absorbed (data ++ d) ⟨a, b', i'⟩ := by
  have hp := inv.pos
  dsimp only at hp
  obtain ⟨h1, h2⟩ := absorbed_append_lt data d (by omega)
  refine ⟨?_, by rw [h1]; exact inv.state, by rw [h2]; exact hb⟩
  simp only [List.length_append]; omega

private theorem Absorbed.append_eq {data d : List UInt8} {a a' : Array Std.U64 25#usize}
    {b b' c : Array Std.U8 136#usize} {i i' : Std.Usize} (inv : Absorbed data ⟨a, b, i⟩)
    (hb : (bytes b'.val).take i'.val = leftover data ++ d) (hi : i'.val = i.val + d.length)
    (heq : i'.val = 136)
    (ha : lanes a' = keccakF1600 (xorRate (lanes a) (bytes b'.val))) :
    Absorbed (data ++ d) ⟨a', c, 0#usize⟩ := by
  have hp := inv.pos
  have hs := inv.state
  dsimp only at hp hs
  obtain ⟨h1, h2⟩ := absorbed_append_eq data d (by omega)
  rw [List.take_of_length_le (by simp [bytes, heq])] at hb
  refine ⟨?_, ?_, by rw [h2]; simp⟩
  · simp only [List.length_append]; simp; omega
  · rw [h1, ha, hb, hs, absorbBlock]

private theorem update_loop_spec (h : KeccakF) (n : ℕ) (a : Array Std.U64 25#usize)
    (buf : Array Std.U8 136#usize) (i : Std.Usize) (data : Slice Std.U8) (i1 : Std.Usize)
    (prev : List UInt8) (hn : data.val.length - i1.val = n) (hi : i1.val ≤ data.val.length)
    (inv : Absorbed (prev ++ bytes (data.val.take i1.val)) ⟨a, buf, i⟩) :
    keccak.scalar.Hasher.update_loop a buf i data i1 ⦃ a' buf' i' =>
      Absorbed (prev ++ bytes data.val) ⟨a', buf', i'⟩ ⦄ := by
  induction n using Nat.strong_induction_on generalizing a buf i i1 with
  | _ n ih =>
    rw [keccak.scalar.Hasher.update_loop]
    dsimp only
    have hpos : i.val < 136 := by have := inv.pos; simp only at this; omega
    have hR : keccak.RATE.val = 136 := by simp [keccak.RATE]
    by_cases hlt : i1.val < data.val.length
    · rw [ite_eq_left (by simpa using hlt)]
      step as ⟨avail, havail⟩
      step as ⟨rem, hrem⟩
      have htake : (if avail < rem then ok avail else ok rem : Result Std.Usize) ⦃ t =>
          t.val = min avail.val rem.val ⦄ := by
        split <;> simp <;> scalar_tac
      step with htake as ⟨take, ht⟩
      step as ⟨s, back, hs, hback⟩
      step as ⟨i4, hi4⟩
      step with get_mut_range_spec as ⟨o, back2, dst, ho, hdst, hdl, hb2⟩
      step as ⟨i5, hi5⟩
      have hL : data.len.val = data.val.length := by simp
      step with get_range_spec as ⟨o1, src, ho1, hsrc, hsl⟩
      subst ho ho1
      have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
        have : dst.len = src.len := by
          apply UScalar.eq_of_val_eq; simp only [Slice.len_val, Slice.length]; omega
        simp [core.slice.Slice.copy_from_slice, this]
      simp only [hcopy, Aeneas.Std.bind_ok]
      have hbl : buf.val.length = 136 := by simp
      have ha2 : (back (back2 (some src))).val = buf.val.setSlice! i.val src.val := by
        have h2 := hb2 src (by omega)
        rw [hback, Array.from_slice_val _ _ (by rw [h2, hs]; simp), h2, hs]
      generalize back (back2 (some src)) = a2 at ha2 ⊢
      have hd : bytes (data.val.take i5.val) = bytes (data.val.take i1.val) ++ bytes src.val := by
        rw [hsrc, bytes, bytes, bytes, ← List.map_append, List.slice, hi5, List.take_add]
        simp
      have hdl' : (bytes src.val).length = take.val := by simp [bytes]; omega
      have hb' : (bytes a2.val).take i4.val =
          leftover (prev ++ bytes (data.val.take i1.val)) ++ bytes src.val := by
        rw [← inv.buf, ha2, setSlice!_eq _ _ _ (by omega)]
        simp only [bytes, ← List.map_take, ← List.map_append]
        rw [List.take_left' (by simp only [List.length_append, List.length_take]; omega)]
      by_cases hfull : i4.val = 136
      · rw [ite_eq_left (show i4 ≥ keccak.RATE by scalar_tac)]
        step with xor_block_spec as ⟨self, h1, h2, h3⟩
        step with keccak_f_spec h as ⟨a3, h4⟩
        refine ih (data.val.length - i5.val) (by omega) _ _ _ i5 rfl (by omega) ?_
        rw [hd, ← List.append_assoc]
        exact inv.append_eq hb' (by omega) hfull (by rw [h4, h3])
      · rw [ite_eq_right (show ¬ i4 ≥ keccak.RATE by scalar_tac)]
        refine ih (data.val.length - i5.val) (by omega) _ _ _ i5 rfl (by omega) ?_
        rw [hd, ← List.append_assoc]
        exact inv.append_lt hb' (by omega) (by omega)
    · rw [ite_eq_right (by simpa using hlt)]
      have : data.val.take i1.val = data.val := List.take_of_length_le (by omega)
      rw [this] at inv
      simpa using inv

/-- `update` absorbs its bytes after those already absorbed. -/
private theorem update_spec (h : KeccakF) (self : keccak.scalar.Hasher) (data : Slice Std.U8)
    (prev : List UInt8) (inv : Absorbed prev self) :
    keccak.scalar.Hasher.update self data ⦃ r => Absorbed (prev ++ bytes data.val) r ⦄ := by
  have hpos := inv.pos
  have hR : keccak.RATE.val = 136 := by simp [keccak.RATE]
  rw [keccak.scalar.Hasher.update,
    ite_eq_right (show ¬ self.pos ≥ keccak.RATE by scalar_tac)]
  refine WP.spec_bind (update_loop_spec h _ self.state self.buf self.pos data 0#usize prev rfl
    (by simp) (by simpa [bytes] using inv)) ?_
  rintro ⟨a, b, i⟩ hr
  simpa using hr

private theorem new_spec : keccak.scalar.Hasher.new ⦃ r => Absorbed [] r ⦄ := by
  simp only [keccak.scalar.Hasher.new, WP.spec_ok]
  refine ⟨by simp, ?_, by simp [leftover]⟩
  simp only [absorbed, List.length_nil, Nat.zero_div, absorbBlocks]
  ext i hi
  simp only [lanes, Vector.getElem_ofFn, Vector.getElem_replicate, Array.repeat_val,
    List.getElem_replicate]
  rfl

/-! ### Padding -/

/-- A loop that clears what an iterator still yields. -/
private theorem clear_loop_spec
    (f : core.slice.iter.IterMut Std.U8 →
      (core.slice.iter.IterMut Std.U8 → core.slice.iter.IterMut Std.U8) →
      Result (core.slice.iter.IterMut Std.U8))
    (hf : ∀ iter back, f iter back = do
      let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
      match o with
      | none => ok (back (next_back iter1 none))
      | some _ => f iter1 (fun im => back (next_back im (some 0#u8))))
    (n : ℕ) (iter : core.slice.iter.IterMut Std.U8)
    (back : core.slice.iter.IterMut Std.U8 → core.slice.iter.IterMut Std.U8)
    (hn : n + iter.i = iter.slice.val.length)
    (hb : ∀ it, it.slice.val.length = iter.slice.val.length →
      (back it).slice.val = List.replicate iter.i 0#u8 ++ it.slice.val.drop iter.i) :
    f iter back ⦃ r => r.slice.val = List.replicate iter.slice.val.length 0#u8 ⦄ := by
  induction n generalizing iter back with
  | zero =>
    rw [hf]
    step as ⟨o, it, next_back, h1, h2, h3⟩
    cases o with
    | some x => simp only [Slice.length] at h3; omega
    | none =>
      simp only [WP.spec_ok, h2]
      rw [hb _ (by rw [h1]), h1, List.drop_of_length_le (by omega), List.append_nil]
      congr 1; omega
  | succ n ih =>
    rw [hf]
    step as ⟨o, it, next_back, h1, h2, h3⟩
    cases o with
    | none => simp only [Slice.length] at h3; omega
    | some x =>
      obtain ⟨hlt, -, hi, hnb⟩ := h3
      simp only [hnb]
      rw [← h1]
      refine ih _ _ (by rw [h1]; omega) fun im him => ?_
      have hset : (im.slice.setAtNat iter.i 0#u8).val = im.slice.val.set iter.i 0#u8 := by
        simp [Slice.setAtNat]
      rw [h1] at him
      rw [hb _ (by simp only [hset, List.length_set, him]), hset, hi, List.replicate_succ',
        List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp only [List.length_set]; omega),
        List.drop_set_of_lt (by omega)]
      simp

private theorem ext_getD (l m : List UInt8) (hl : l.length = m.length)
    (h : ∀ x < l.length, l.getD x 0 = m.getD x 0) : l = m := by
  refine List.ext_getElem hl fun x h1 h2 => ?_
  simpa [List.getD_eq_getElem?_getD, h1, h2] using h x h1

/-- A buffer whose tail is cleared. -/
private theorem padded_buf (b c : Array Std.U8 136#usize) (pos : ℕ) (t : Slice Std.U8)
    (hpos : pos < 136) (ht : t.val = List.replicate (136 - pos) 0#u8)
    (hc : c.val = b.val.setSlice! pos t.val) :
    c.val = b.val.take pos ++ List.replicate (136 - pos) 0#u8 := by
  have hb : b.val.length = 136 := by simp
  have hl : t.val.length = 136 - pos := by rw [ht]; simp
  rw [hc, setSlice!_eq _ _ _ (by omega), List.drop_of_length_le (by omega), ht, List.append_nil]

/-- The bytes of a buffer once padded. -/
private theorem pad_bytes (b c a1 a2 : Array Std.U8 136#usize) (pos : ℕ) (p q x y : Std.U8)
    (l : List UInt8) (hpos : pos < 136) (hl : (bytes b.val).take pos = l)
    (hc : c.val = b.val.take pos ++ List.replicate (136 - pos) 0#u8)
    (hx : x.bv = (c.val[pos]!).bv ^^^ p.bv) (h1 : a1.val = c.val.set pos x)
    (hy : y.bv = (a1.val[135]!).bv ^^^ q.bv) (hq : q = 128#u8) (h2 : a2.val = a1.val.set 135 y) :
    bytes a2.val = padBlock (UInt8.ofBitVec p.bv) l := by
  subst hq
  have hb : b.val.length = 136 := by simp
  have hll : l.length = pos := by
    rw [← hl]; simp only [bytes, List.length_take, List.length_map]; omega
  have hz : ∀ j < 136, UInt8.ofBitVec
      ((b.val.take pos ++ List.replicate (136 - pos) 0#u8)[j]!).bv =
        if j < l.length then l.getD j 0 else 0 := by
    intro j hj
    rw [← bytes_getD, hll, ← hl]
    simp only [List.getD_eq_getElem?_getD, bytes_getElem?, List.getElem?_append,
      List.length_take, List.getElem?_take, List.getElem?_replicate]
    by_cases h : j < pos
    · have h' : j < b.val.length := by omega
      simp only [h, show j < min pos b.val.length by omega, ite_true]
    · simp only [h, show ¬ j < min pos b.val.length by omega, ite_false,
        show j - min pos b.val.length < 136 - pos by omega, ite_true]
      rfl
  have h1' : ∀ j < 136, UInt8.ofBitVec (a1.val[j]!).bv =
      (if j < l.length then l.getD j 0 else 0) ^^^
        (if j = l.length then UInt8.ofBitVec p.bv else 0) := by
    intro j hj
    rw [← hz j hj, h1, ← hc]
    by_cases h : j = pos
    · subst h
      rw [getElem!_pos _ j (by simp; omega), List.getElem_set_self, ite_eq_left hll.symm]
      exact congrArg UInt8.ofBitVec hx
    · rw [ite_eq_right (by omega)]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
      exact (UInt8.xor_zero).symm
  apply List.ext_getElem?
  intro j
  rw [padBlock_getElem? _ _ (by omega), bytes_getElem?]
  by_cases hj : j < 136
  · rw [ite_eq_left hj, ← h1' j hj, h2]
    by_cases h : j = 135
    · subst h
      rw [List.getElem?_set_self (by simp), ite_eq_left rfl]
      exact congrArg (fun v => some (UInt8.ofBitVec v)) hy
    · have : j < a1.val.length := by simpa using hj
      rw [List.getElem?_set_ne (Ne.symm h), ite_eq_right h, getElem!_pos a1.val j this,
        List.getElem?_eq_getElem this]
      simp
  · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]
    rfl

/-! ### Squeezing 32 bytes -/

private theorem flatMap_getD (f : ℕ → List UInt8) (hf : ∀ i, (f i).length = 8) (n x : ℕ)
    (hx : x < 8 * n) :
    ((List.range n).flatMap f).getD x 0 = (f (x / 8)).getD (x % 8) 0 := by
  have hl : ∀ n, ((List.range n).flatMap f).length = 8 * n := by
    intro n; simp [List.length_flatMap, hf, Nat.mul_comm]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : x < 8 * n
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact h), ih h]
    · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
        show x / 8 = n by omega, show x - 8 * n = x % 8 by omega]
      simp

private theorem finalize_loop2_spec (n : ℕ) (iter : core.ops.range.Range Std.Usize)
    (a : Array Std.U64 25#usize) (out : Array Std.U8 32#usize) (he : iter.end.val = 4)
    (hn : n = 4 - iter.start.val) :
    keccak.scalar.Hasher.finalize_loop2 iter a out ⦃ r => ∀ x < 32,
      UInt8.ofBitVec (r.val[x]!).bv = if 8 * iter.start.val ≤ x then
        (wordBytes (lane (lanes a) (x / 8))).getD (x % 8) 0
      else UInt8.ofBitVec (out.val[x]!).bv ⦄ := by
  induction n generalizing iter out with
  | zero =>
    rw [keccak.scalar.Hasher.finalize_loop2]
    step
    have : ¬ iter.start.val < iter.end.val := by omega
    simp_all only [ite_false, WP.spec_ok]
    intro i _
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.Hasher.finalize_loop2]
    step
    have hlt : iter.start.val < iter.end.val := by omega
    simp_all only [ite_true]
    step*
    · have h1 : s1.length = 8 := by rw [s1_post]; simp [Array.to_slice, Slice.length]
      omega
    have hlo : out.val.length = 32 := by simp
    have h3 : a1 = core.num.U64.to_le_bytes i3 := by
      apply Std.Array.ext; rw [a1_post]; simp [core.num.U64.to_le_bytes]
    have h2 : s2.val = a1.val := by rw [s2_post, s1_post]; simp [Array.to_slice]
    have hl : a1.val.length = 8 := by simp
    rw [r_post x x_post, o_post.2, s_post2, setSlice!_getElem! _ _ _ _ (by rw [h2]; omega), h2, hl]
    by_cases h8 : 8 * iter.start.val ≤ x
    · by_cases h9 : x < 8 * (iter.start.val + 1)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h8, h3,
          to_le_bytes_getElem _ _ (by omega), show x / 8 = iter.start.val by omega,
          show x - i.val = x % 8 by omega, lane_lanes _ _ (by omega), i3_post, getElem!_pos]
      · rw [ite_eq_left (by omega), ite_eq_left h8]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h8]

/-- `finalize` is Keccak-256 of the bytes absorbed. -/
private theorem finalize_spec (h : KeccakF) (self : keccak.scalar.Hasher) (data : List UInt8)
    (inv : Absorbed data self) :
    keccak.scalar.Hasher.finalize self ⦃ d => bytes d.val = digestBytes (keccak256 data) ⦄ := by
  have hpos := inv.pos
  have hR : keccak.RATE.val = 136 := by simp [keccak.RATE]
  rw [keccak.scalar.Hasher.finalize, ite_eq_left (show self.pos < keccak.RATE by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨s, back, hs, hback⟩
  step with get_mut_range_spec as ⟨o, back2, tail, ho, ht, htl, hb2⟩
  subst ho
  simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    Aeneas.Std.bind_ok]
  step with clear_loop_spec keccak.scalar.Hasher.finalize_loop1
    (fun iter back => by rw [keccak.scalar.Hasher.finalize_loop1]; rfl) tail.val.length
    { slice := tail } (fun im => im) rfl (fun it _ => by simp) as ⟨r, hr⟩
  have hc := padded_buf self.buf (back (back2 (some r.slice))) self.pos.val r.slice
    (by omega) (by rw [hr, htl, hR])
    (by rw [hback, Array.from_slice_val _ _ (by rw [hb2 _ (by simp [hr, htl]), hs]; simp),
      hb2 _ (by simp [hr, htl]), hs])
  generalize back (back2 (some r.slice)) = c at hc ⊢
  step as ⟨i, hi⟩
  step as ⟨i1, _, hi1⟩
  step as ⟨a1, ha1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, _, hi4⟩
  step as ⟨a2, ha2⟩
  have hi2' : i2.val = 135 := by omega
  have h135 : a1.val[135]! = i3 := by
    rw [hi3, getElem!_pos _ _ (by simp)]; simp only [hi2']
  have hpad := pad_bytes self.buf c a1 a2 self.pos.val 1#u8 128#u8 i1 i4 _ (by omega) inv.buf hc
    (by rw [getElem!_pos _ _ (by simp; omega), ← hi]; exact hi1) (by simp [ha1])
    (by rw [h135]; exact hi4) rfl (by simp [ha2, hi2'])
  step with xor_block_spec as ⟨self1, hb, hp, hl⟩
  step with keccak_f_spec h as ⟨a3, ha3⟩
  refine WP.spec_mono (finalize_loop2_spec 4 _ a3 _ rfl rfl) fun d hd => ?_
  rw [hl, hpad, inv.state] at ha3
  rw [keccak256_eq]
  have hlen : (bytes d.val).length = 32 := by simp [bytes]
  have hlw : ∀ w : UInt64, (wordBytes w).length = 8 := by simp [wordBytes]
  refine ext_getD _ _ (by simp [hlen, List.length_flatMap, hlw]) fun x hx => ?_
  rw [hlen] at hx
  rw [flatMap_getD _ (fun _ => hlw _) 4 x (by omega), bytes_getD, hd x hx, ite_eq_left (by simp),
    ha3]
  rfl

/-! ### Squeezing any length -/

private theorem shake_lane_loop_spec (n : ℕ) (out : Slice Std.U8) (offset take j : Std.Usize)
    (w : Array Std.U8 8#usize) (k : Std.Usize)
    (ho : offset.val + take.val ≤ out.val.length) (hj : j.val ≤ 136) (hn : n = 8 - k.val)
    (hk : k.val ≤ 8) :
    keccak.scalar.Hasher.finalize_shake_loop2_loop0_loop0 out offset take j w k ⦃ r =>
      r.val.length = out.val.length ∧ ∀ x : ℕ, r.val[x]! =
        if offset.val + j.val + k.val ≤ x ∧ x < offset.val + take.val ∧
          x < offset.val + j.val + 8 then w.val[x - offset.val - j.val]! else out.val[x]! ⦄ := by
  have hm : out.val.length ≤ Std.Usize.max := out.property
  induction n generalizing out k with
  | zero =>
    rw [keccak.scalar.Hasher.finalize_shake_loop2_loop0_loop0,
      ite_eq_right (show ¬ k < 8#usize by scalar_tac)]
    simp only [WP.spec_ok, true_and]
    intro x
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.Hasher.finalize_shake_loop2_loop0_loop0,
      ite_eq_left (show k < 8#usize by scalar_tac)]
    step as ⟨i, hi⟩
    by_cases h : i.val < take.val
    · rw [ite_eq_left (show i < take by scalar_tac)]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨s, hs⟩
      step as ⟨k1, hk1⟩
      have hsv : s.val = out.val.set i3.val i1 := by simp [hs]
      have hsl : s.val.length = out.val.length := by rw [hsv, List.length_set]
      refine WP.spec_mono (ih s k1 (by omega) (by omega) (by omega) (by omega)) ?_
      rintro r ⟨hr, hx⟩
      refine ⟨by omega, fun x => ?_⟩
      rw [hx x]
      by_cases h1 : x = i3.val
      · have hw : k.val < w.val.length := by simp; omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hsv, h1,
          getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self, hi1,
          show i3.val - offset.val - j.val = k.val by omega, getElem!_pos w.val _ hw]
      · have h2 : s.val[x]! = out.val[x]! := by
          rw [hsv]
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h1)]
        rw [h2]
        congr 1
        simp only [eq_iff_iff]; omega
    · rw [ite_eq_right (show ¬ i < take by scalar_tac)]
      simp only [WP.spec_ok, true_and]
      intro x
      rw [ite_eq_right (by omega)]

private theorem shake_block_loop_spec (n : ℕ) (a : Array Std.U64 25#usize) (out : Slice Std.U8)
    (offset take j : Std.Usize) (ht : take.val ≤ 136)
    (ho : offset.val + take.val ≤ out.val.length) (hj : j.val ≤ 136) (h8 : j.val % 8 = 0)
    (hn : n = 136 - j.val) :
    keccak.scalar.Hasher.finalize_shake_loop2_loop0 a out offset take j ⦃ r =>
      r.val.length = out.val.length ∧ ∀ x : ℕ, UInt8.ofBitVec (r.val[x]!).bv =
        if offset.val + j.val ≤ x ∧ x < offset.val + take.val then
          (wordBytes (lane (lanes a) ((x - offset.val) / 8))).getD ((x - offset.val) % 8) 0
        else UInt8.ofBitVec (out.val[x]!).bv ⦄ := by
  induction n using Nat.strong_induction_on generalizing out j with
  | _ n ih =>
    rw [keccak.scalar.Hasher.finalize_shake_loop2_loop0]
    by_cases h : j.val < take.val
    · rw [ite_eq_left (show j < take by scalar_tac)]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      simp only [lift, Aeneas.Std.bind_ok]
      step with shake_lane_loop_spec 8 out offset take j _ 0#usize ho hj rfl (by simp)
        as ⟨s, hs, hsx⟩
      step as ⟨j1, hj1⟩
      refine WP.spec_mono (ih (136 - j1.val) (by omega) s j1 (by omega) (by omega) (by omega)
        rfl) ?_
      rintro r ⟨hr, hx⟩
      refine ⟨by omega, fun x => ?_⟩
      rw [hx x, hsx x]
      by_cases h1 : offset.val + j.val ≤ x ∧ x < offset.val + take.val
      · rw [ite_eq_left h1]
        by_cases h2 : offset.val + j1.val ≤ x
        · rw [ite_eq_left ⟨h2, h1.2⟩]
        · rw [ite_eq_right (by omega), ite_eq_left (by simp; omega),
            to_le_bytes_getElem _ _ (by omega), lane_lanes _ _ (by omega), hi1,
            show (x - offset.val) / 8 = i.val by omega,
            show (x - offset.val) % 8 = x - offset.val - j.val by omega, getElem!_pos]
      · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by simp; omega)]
    · rw [ite_eq_right (show ¬ j < take by scalar_tac)]
      simp only [WP.spec_ok, true_and]
      intro x
      rw [ite_eq_right (by omega)]

private theorem shake_loop_spec (h : KeccakF) (n : ℕ) (self : keccak.scalar.Hasher)
    (out : Slice Std.U8) (offset : Std.Usize) (hn : n = out.val.length - offset.val) :
    keccak.scalar.Hasher.finalize_shake_loop2 self out offset ⦃ r =>
      r.val.length = out.val.length ∧ ∀ x < out.val.length, UInt8.ofBitVec (r.val[x]!).bv =
        if offset.val ≤ x then squeezeByte (keccakF1600 (lanes self.state)) (x - offset.val)
        else UInt8.ofBitVec (out.val[x]!).bv ⦄ := by
  have hm : out.val.length ≤ Std.Usize.max := out.property
  have hR : keccak.RATE.val = 136 := by simp [keccak.RATE]
  have hL : out.len.val = out.val.length := by simp
  induction n using Nat.strong_induction_on generalizing self out offset with
  | _ n ih =>
    rw [keccak.scalar.Hasher.finalize_shake_loop2]
    dsimp only
    by_cases hlt : offset.val < out.val.length
    · rw [ite_eq_left (show offset < out.len by scalar_tac)]
      step with keccak_f_spec h as ⟨a, ha⟩
      step as ⟨rem, hrem⟩
      have htake : (if rem < keccak.RATE then ok rem else ok keccak.RATE : Result Std.Usize) ⦃ t =>
          t.val = min rem.val 136 ⦄ := by
        split <;> simp <;> scalar_tac
      step with htake as ⟨take, ht⟩
      step with shake_block_loop_spec 136 a out offset take 0#usize (by omega) (by omega)
        (by simp) (by simp) (by simp) as ⟨s, hs, hsx⟩
      step as ⟨o1, ho1⟩
      refine WP.spec_mono (ih (s.val.length - o1.val) (by omega) { self with state := a } s o1 rfl
        (by omega) (by simp)) ?_
      rintro r ⟨hr, hx⟩
      refine ⟨by omega, fun x hxl => ?_⟩
      rw [hx x (by omega), hsx x, ← ha]
      by_cases h1 : offset.val ≤ x
      · rw [ite_eq_left h1]
        by_cases h2 : o1.val ≤ x
        · rw [ite_eq_left h2, show x - offset.val = x - o1.val + 136 by omega, squeezeByte_add]
        · rw [ite_eq_right h2, ite_eq_left (by simp; omega), squeezeByte_of_lt _ _ (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by simp; omega)]
    · rw [ite_eq_right (show ¬ offset < out.len by scalar_tac)]
      simp only [WP.spec_ok, true_and]
      intro x hx
      rw [ite_eq_right (by omega)]

/-- `finalize_shake` fills its output with SHAKE256 of the bytes absorbed. -/
private theorem finalize_shake_spec (h : KeccakF) (self : keccak.scalar.Hasher)
    (data : List UInt8) (out : Slice Std.U8) (inv : Absorbed data self) :
    keccak.scalar.Hasher.finalize_shake self out ⦃ r =>
      bytes r.val = (shake256 data out.val.length).toList ⦄ := by
  have hpos := inv.pos
  have hR : keccak.RATE.val = 136 := by simp [keccak.RATE]
  rw [keccak.scalar.Hasher.finalize_shake, ite_eq_left (show self.pos < keccak.RATE by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  step as ⟨s, back, hs, hback⟩
  step with get_mut_range_spec as ⟨o, back2, tail, ho, ht, htl, hb2⟩
  subst ho
  simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    Aeneas.Std.bind_ok]
  step with clear_loop_spec keccak.scalar.Hasher.finalize_shake_loop1
    (fun iter back => by rw [keccak.scalar.Hasher.finalize_shake_loop1]; rfl) tail.val.length
    { slice := tail } (fun im => im) rfl (fun it _ => by simp) as ⟨r, hr⟩
  have hc := padded_buf self.buf (back (back2 (some r.slice))) self.pos.val r.slice
    (by omega) (by rw [hr, htl, hR])
    (by rw [hback, Array.from_slice_val _ _ (by rw [hb2 _ (by simp [hr, htl]), hs]; simp),
      hb2 _ (by simp [hr, htl]), hs])
  generalize back (back2 (some r.slice)) = c at hc ⊢
  step as ⟨i, hi⟩
  step as ⟨i1, _, hi1⟩
  step as ⟨a1, ha1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, _, hi4⟩
  step as ⟨a2, ha2⟩
  have hi2' : i2.val = 135 := by omega
  have h135 : a1.val[135]! = i3 := by
    rw [hi3, getElem!_pos _ _ (by simp)]; simp only [hi2']
  have hpad := pad_bytes self.buf c a1 a2 self.pos.val 31#u8 128#u8 i1 i4 _ (by omega) inv.buf hc
    (by rw [getElem!_pos _ _ (by simp; omega), ← hi]; exact hi1) (by simp [ha1])
    (by rw [h135]; exact hi4) rfl (by simp [ha2, hi2'])
  step with xor_block_spec as ⟨self1, hb, hp, hl⟩
  refine WP.spec_mono (shake_loop_spec h _ self1 out 0#usize rfl) fun r ⟨hrl, hrx⟩ => ?_
  rw [hl, hpad, inv.state] at hrx
  refine List.ext_getElem (by simp [bytes, hrl]) fun x h1 h2 => ?_
  have hx : x < out.val.length := by simpa using h2
  rw [shake256_getElem _ _ _ hx]
  have := hrx x hx
  rw [ite_eq_left (by simp), ← bytes_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    at this
  simp only [Option.getD_some, Nat.sub_zero, show (0#usize : Std.Usize).val = 0 by simp] at this
  exact this

end EthXmssKeygen.Sponge

namespace EthXmssKeygen

open Sponge

/-- The scalar Keccak-256 of three inputs is the specification's. -/
theorem hash3 (h : KeccakF) : Hash3 := by
  intro a b c
  apply exists_of_spec
  rw [keccak.scalar.hash3]
  step with new_spec as ⟨h0, i0⟩
  step with update_spec h h0 a [] i0 as ⟨h1, i1⟩
  step with update_spec h h1 b _ i1 as ⟨h2, i2⟩
  step with update_spec h h2 c _ i2 as ⟨h3, i3⟩
  exact finalize_spec h h3 _ i3

/-- The scalar SHAKE256 of three inputs is the specification's, for every output length. -/
theorem shake3 (h : KeccakF) : Shake3 := by
  intro a b c out
  apply exists_of_spec
  rw [keccak.scalar.shake3]
  step with new_spec as ⟨h0, i0⟩
  step with update_spec h h0 a [] i0 as ⟨h1, i1⟩
  step with update_spec h h1 b _ i1 as ⟨h2, i2⟩
  step with update_spec h h2 c _ i2 as ⟨h3, i3⟩
  exact finalize_shake_spec h h3 _ out i3

end EthXmssKeygen

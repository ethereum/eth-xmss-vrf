module

public import EthXmssKeygen.Proofs.WotsLeavesWalk

/-!
# Absorbing the ends of the chains

`push_end` absorbs the 20-byte end of chain `i` into the public key sponge of each lane.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

/-- A state with a word XORed into lane `w`. -/
def xorWord (a : St) (w : Std.Usize) (v : Std.U64) : St := a.set w (a.val[w.val]! ^^^ v)

theorem lanes_xorWord (a : St) (w : Std.Usize) (v : Std.U64) (hw : w.val < 25) :
    lanes (xorWord a w v) = xorLane (lanes a) w.val v.val := by
  apply state_ext; intro j hj
  apply UInt64.toNat_inj.1
  have hv : v.val < 2 ^ 64 := v.hBounds
  rw [lane_lanes_toNat _ _ hj, lane_xorLane _ _ _ _ hj, xorWord,
    set_get _ _ _ _ (by simpa using hw)]
  split
  · rename_i e; subst e
    rw [UInt64.toNat_xor, lane_lanes_toNat _ _ hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv,
      UScalar.val_xor]
  · rw [lane_lanes_toNat _ _ hj]

private theorem xor_loop_spec {T : Type} (inst : core.ops.function.FnMut T Std.Usize Std.U64)
    (word : T) (g : ℕ → Std.U64) (pk : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (hw : w.val < 25) (hg : ∀ l : Std.Usize, l.val < b.val →
      inst.call_mut word l = ok (g l.val, word)) :
    ∃ r, xmss.fused.xor_pk_word_loop inst ⟨0#usize, b⟩ pk w word = ok r ∧
      Filled (fun l => xorWord (pk.val[l]!) w (g l)) pk b.val r := by
  refine range_loop (fun it x => xmss.fused.xor_pk_word_loop inst it x w word) b (Filled _ pk) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.xor_pk_word_loop, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have e : x.val[i.val]! = pk.val[i.val]! := by rw [h]; simp
    refine ⟨_, h.set (by omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.xor_pk_word_loop, hn]
    simp only [bind_ok, uncurry_apply_pair, hg i hi, lift,
      index_eq _ i (show i.val < W.val by omega), index_mut_eq _ i (show i.val < W.val by omega),
      index25 _ w hw, update25 _ w _ hw, e, xorWord]

private theorem end_loop0_spec (pk : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d1 d2 : Regs) :
    ∃ r, xmss.fused.push_end_loop0 ⟨0#usize, b⟩ pk w d1 d2 = ok r ∧
      Filled (fun l => xorWord (pk.val[l]!) w (shr (d1.val[l]!) 48 ||| shl
        (d2.val[l]!) 16)) pk b.val r := by
  refine range_loop (fun it x => xmss.fused.push_end_loop0 it x w d1 d2) b (Filled _ pk) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.push_end_loop0, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have e : x.val[i.val]! = pk.val[i.val]! := by rw [h]; simp
    refine ⟨_, h.set (by omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.push_end_loop0, hn]
    simp only [bind_ok, uncurry_apply_pair, index8 _ i (show i.val < 8 by omega), shr_48, shl_16,
      lift,
      index_eq _ i (show i.val < W.val by omega), index_mut_eq _ i (show i.val < W.val by omega),
      index25 _ w hw, update25 _ w _ hw, e, xorWord]

private theorem end_loop1_spec (pk : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d2 : Regs) :
    ∃ r, xmss.fused.push_end_loop1 ⟨0#usize, b⟩ pk w d2 = ok r ∧
      Filled (fun l => xorWord (pk.val[l]!) w (shr (d2.val[l]!) 16)) pk b.val r := by
  refine range_loop (fun it x => xmss.fused.push_end_loop1 it x w d2) b (Filled _ pk) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.push_end_loop1, next_none i b hi]
    simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have e : x.val[i.val]! = pk.val[i.val]! := by rw [h]; simp
    refine ⟨_, h.set (by omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.push_end_loop1, hn]
    simp only [bind_ok, uncurry_apply_pair, index8 _ i (show i.val < 8 by omega), shr_16, lift,
      index_eq _ i (show i.val < W.val by omega), index_mut_eq _ i (show i.val < W.val by omega),
      index25 _ w hw, update25 _ w _ hw, e, xorWord]

/-- The sponges hold the states `s` after `q` bytes, and `w` is the word of byte `q`. -/
def AtByte (s : ℕ → Model.KeccakState) (b q : ℕ) (st : Array St W) (w : Std.Usize) : Prop :=
  w.val = q % 136 / 8 ∧ ∀ l, l < b → lanes (st.val[l]!) = s l

/-- A piece that ends inside its word leaves the position on that word. -/
private theorem AtByte.last {s : ℕ → Model.KeccakState} {b q : ℕ} {st st' : Array St W}
    {w : Std.Usize}
    (ha : AtByte s b q st w) (x : ℕ → Spec.Bytes) (m : ℕ) (g : ℕ → Std.U64) (hm : 0 < m)
    (h : q % 8 + m < 8) (hx : ∀ l, l < b → (x l).length = m)
    (hg : ∀ l, l < b → (g l).val = leNat (x l) * 256 ^ (q % 8))
    (hf : Filled (fun l => xorWord (st.val[l]!) w (g l)) st b st') :
    AtByte (fun l => absorbFrom q (s l) (x l)) b (q + m) st' w := by
  have hw := ha.1
  refine ⟨by omega, fun l hl => ?_⟩
  have hl' := hx l hl
  have hne : x l ≠ [] := by rintro e; simp [e] at hl'; omega
  rw [hf l]
  simp only [hl, ↓reduceIte]
  rw [lanes_xorWord _ _ _ (by omega), ha.2 l hl, hg l hl, hw, absorbFrom_piece _ _ _ hne (by omega)]
  exact (ite_eq_right (by omega)).symm

/-- `xor_pk_word` absorbs a piece that ends its word. -/
private theorem AtByte.push (h : KeccakF) {T : Type}
    (inst : core.ops.function.FnMut T Std.Usize Std.U64)
    (word : T) (g : ℕ → Std.U64) {s : ℕ → Model.KeccakState} {b : Std.Usize} {q : ℕ}
    {st : Array St W} {w : Std.Usize} (ha : AtByte s b.val q st w) (hW : b.val ≤ W.val)
    (hc : ∀ l : Std.Usize, l.val < b.val → inst.call_mut word l = ok (g l.val, word))
    (x : ℕ → Spec.Bytes) (m : ℕ) (hm : 0 < m) (hq : q % 8 + m = 8)
    (hx : ∀ l, l < b.val → (x l).length = m)
    (hg : ∀ l, l < b.val → (g l).val = leNat (x l) * 256 ^ (q % 8)) :
    ∃ st' w', xmss.fused.xor_pk_word inst st w b word = ok (st', w') ∧
      AtByte (fun l => absorbFrom q (s l) (x l)) b.val (q + m) st' w' := by
  have hw := ha.1
  obtain ⟨r, e, hf⟩ := xor_loop_spec inst word g st w b hW (by omega) hc
  obtain ⟨st', w', e', hw', hs⟩ := advance_spec h r w (by omega)
  refine ⟨st', w', ?_, by omega, fun l hl => ?_⟩
  · simp only [xmss.fused.xor_pk_word, e, bind_ok, e']
  have hl' := hx l hl
  have hne : x l ≠ [] := by rintro e; simp [e] at hl'; omega
  rw [hs l (by omega), hf l]
  simp only [hl, ↓reduceIte]
  rw [lanes_xorWord _ _ _ (by omega), ha.2 l hl, hg l hl, absorbFrom_piece _ _ _ hne (by omega),
    hl', hw]
  have hiff : q % 136 / 8 = 16 ↔ (q + m) % 136 = 0 := by omega
  simp only [hiff]

private theorem split3 (q : ℕ) (s : Model.KeccakState) (x : Spec.Bytes) (a b : ℕ)
    (h : a + b ≤ x.length) : absorbFrom q s x =
      absorbFrom (q + a + b) (absorbFrom (q + a) (absorbFrom q s (x.take a))
        ((x.drop a).take b)) (x.drop (a + b)) := by
  conv_lhs => rw [← List.take_append_drop a x, absorbFrom_append,
    ← List.take_append_drop b (x.drop a), absorbFrom_append, List.drop_drop]
  simp only [List.length_take, List.length_drop]
  congr 2 <;> omega

/-- `push_end` absorbs the end of chain `i` of each lane. -/
theorem push_end_spec (h : KeccakF) (i b : Std.Usize) (hW : b.val ≤ W.val) (h8 : b.val ≤ 8)
    (s : ℕ → Model.KeccakState) (x : ℕ → Spec.Bytes) (st : Array St W) (w : Std.Usize)
    (d0 d1 d2 : Regs) (ha : AtByte s b.val (42 + 20 * i.val) st w) (hx : Holds b.val x d0 d1 d2) :
    ∃ st' w', xmss.fused.push_end i b st w d0 d1 d2 = ok (st', w') ∧
      AtByte (fun l => absorbFrom (42 + 20 * i.val) (s l) (x l)) b.val (42 + 20 * (i.val + 1))
        st' w' := by
  have hw := ha.1
  generalize hq : 42 + 20 * i.val = q at *
  have hq' : 42 + 20 * (i.val + 1) = q + 20 := by omega
  have hd := fun l hl => isDigest_iff.1 (hx l hl)
  rw [hq']
  by_cases hp : i.val % 2 = 0
  · have q8 : q % 8 = 2 := by omega
    obtain ⟨st1, w1, e1, a1⟩ := ha.push h
      (xmss.fused.push_end.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64 W) d0
      (fun l => shl (d0.val[l]!) 16) hW (fun l hl => by
        simp only [xmss.fused.push_end.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
          index8 d0 l (by omega), bind_ok, shl_16])
      (fun l => (x l).take 6) 6 (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [shl_val, leNat_take, hn, q8]; omega)
    obtain ⟨st2, w2, e2, a2⟩ := a1.push h
      (xmss.fused.push_end.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 W) (d0, d1)
      (fun l => shr (d0.val[l]!) 48 ||| shl (d1.val[l]!) 16) hW (fun l hl => by
        simp only [xmss.fused.push_end.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
          index8 d0 l (by omega), index8 d1 l (by omega), bind_ok, shl_16, shr_48, lift, uncurry])
      (fun l => ((x l).drop 6).take 8) 8 (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [or_val, shl_val, shr_val, or_add (k := 16) (by omega) (by omega), leNat_part, hn,
          show (q + 6) % 8 = 0 by omega]
        omega)
    have hw2 := a2.1
    obtain ⟨st3, e3, f3⟩ := end_loop0_spec st2 w2 b hW h8 (by omega) d1 d2
    have a3 := a2.last (fun l => (x l).drop 14) 6 _ (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [or_val, shl_val, shr_val, or_add (k := 16) (by omega) (by omega), leNat_drop, hn,
          show (q + 6 + 8) % 8 = 0 by omega]
        omega) f3
    refine ⟨st3, w2, ?_, a3.1, fun l hl => ?_⟩
    · unfold xmss.fused.push_end
      simp only [lift, bind_ok, (and_one i).2 hp, ↓reduceIte, e1, e2, e3, uncurry_apply_pair]
    · rw [a3.2 l hl]; beta_reduce; rw [split3 q _ (x l) 6 8 (by rw [(hd l hl).1]; norm_num)]
  · have q8 : q % 8 = 6 := by omega
    have hc : ¬ (i &&& 1#usize) = 0#usize := fun h => hp ((and_one i).1 h)
    obtain ⟨st1, w1, e1, a1⟩ := ha.push h
      (xmss.fused.push_end.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 W) d0
      (fun l => shl (d0.val[l]!) 48) hW (fun l hl => by
        simp only [xmss.fused.push_end.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
          index8 d0 l (by omega), bind_ok, shl_48])
      (fun l => (x l).take 2) 2 (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [shl_val, leNat_take, hn, q8]; omega)
    obtain ⟨st2, w2, e2, a2⟩ := a1.push h
      (xmss.fused.push_end.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeU64 W) (d0, d1)
      (fun l => shr (d0.val[l]!) 16 ||| shl (d1.val[l]!) 48) hW (fun l hl => by
        simp only [xmss.fused.push_end.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
          index8 d0 l (by omega), index8 d1 l (by omega), bind_ok, shl_48, shr_16, lift, uncurry])
      (fun l => ((x l).drop 2).take 8) 8 (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [or_val, shl_val, shr_val, or_add (k := 48) (by omega) (by omega), leNat_part, hn,
          show (q + 2) % 8 = 0 by omega]
        omega)
    obtain ⟨st3, w3, e3, a3⟩ := a2.push h
      (xmss.fused.push_end.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeU64 W) (d1, d2)
      (fun l => shr (d1.val[l]!) 16 ||| shl (d2.val[l]!) 48) hW (fun l hl => by
        simp only [xmss.fused.push_end.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut,
          index8 d1 l (by omega), index8 d2 l (by omega), bind_ok, shl_48, shr_16, lift, uncurry])
      (fun l => ((x l).drop 10).take 8) 8 (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [or_val, shl_val, shr_val, or_add (k := 48) (by omega) (by omega), leNat_part, hn,
          show (q + 2 + 8) % 8 = 0 by omega]
        omega)
    have hw3 := a3.1
    obtain ⟨st4, e4, f4⟩ := end_loop1_spec st3 w3 b hW h8 (by omega) d2
    have a4 := a3.last (fun l => (x l).drop 18) 2 _ (by omega) (by omega)
      (fun l hl => by simp [(hd l hl).1])
      (fun l hl => by
        obtain ⟨_, b0, b1, b2, hn⟩ := hd l hl
        rw [shr_val, leNat_drop, hn, show (q + 2 + 8 + 8) % 8 = 0 by omega]
        omega) f4
    refine ⟨st4, w3, ?_, a4.1, fun l hl => ?_⟩
    · unfold xmss.fused.push_end
      simp only [lift, bind_ok, hc, ↓reduceIte, e1, e2, e3, e4, uncurry_apply_pair]
    · rw [a4.2 l hl]; beta_reduce; rw [split3 q _ (x l) 2 8 (by rw [(hd l hl).1]; norm_num),
        split3 (q + 2 + 8) _ ((x l).drop (2 + 8)) 8 0 (by simp [(hd l hl).1])]
      simp [absorbFrom, List.drop_drop]

end EthXmssKeygen.Wots

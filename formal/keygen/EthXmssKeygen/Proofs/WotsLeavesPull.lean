module

public import EthXmssKeygen.Proofs.WotsLeavesOps

/-!
# Reading the secrets from the SHAKE256 states

`pull_start` reads secret `i` of each lane, word by word.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

variable {W : Std.Usize}

private theorem loop0_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d : Regs) :
    ∃ r, xmss.fused.pull_start_loop0 ⟨0#usize, b⟩ shake w d = ok r ∧
      Filled (fun l => (shake.val[l]!).val[w.val]!) d b.val r := by
  refine range_loop (fun it x => xmss.fused.pull_start_loop0 it shake w x) b
    (Filled (fun l => (shake.val[l]!).val[w.val]!) d) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.pull_start_loop0, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    refine ⟨_, h.set (by simp; omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop0, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      update8 _ i _ (show i.val < 8 by omega)]

private theorem loop1_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d : Regs) :
    ∃ r, xmss.fused.pull_start_loop1 ⟨0#usize, b⟩ shake w d = ok r ∧
      Filled (fun l => (shake.val[l]!).val[w.val]!) d b.val r := by
  refine range_loop (fun it x => xmss.fused.pull_start_loop1 it shake w x) b
    (Filled (fun l => (shake.val[l]!).val[w.val]!) d) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.pull_start_loop1, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    refine ⟨_, h.set (by simp; omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop1, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      update8 _ i _ (show i.val < 8 by omega)]

private theorem loop2_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d : Regs) :
    ∃ r, xmss.fused.pull_start_loop2 ⟨0#usize, b⟩ shake w d = ok r ∧
      Filled (fun l => (shake.val[l]!).val[w.val]! &&& 4294967295#u64) d b.val r := by
  refine range_loop (fun it x => xmss.fused.pull_start_loop2 it shake w x) b
    (Filled (fun l => (shake.val[l]!).val[w.val]! &&& 4294967295#u64) d) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.pull_start_loop2, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    refine ⟨_, h.set (by simp; omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop2, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      update8 _ i _ (show i.val < 8 by omega), lift]

private theorem loop3_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d : Regs) :
    ∃ r, xmss.fused.pull_start_loop3 ⟨0#usize, b⟩ shake w d = ok r ∧
      Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d b.val r := by
  refine range_loop (fun it x => xmss.fused.pull_start_loop3 it shake w x) b
    (Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ _ (by simp) (filled_zero _ _)
  · rw [xmss.fused.pull_start_loop3, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    refine ⟨_, h.set (by simp; omega) rfl, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop3, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      update8 _ i _ (show i.val < 8 by omega), shr_32]

private theorem loop4_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d d' : Regs) :
    ∃ r, xmss.fused.pull_start_loop4 ⟨0#usize, b⟩ shake w d d' = ok r ∧
      Filled (fun l => d.val[l]! ||| shl ((shake.val[l]!).val[w.val]!) 32) d b.val r.1 ∧
      Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d' b.val r.2 := by
  refine range_loop (fun it (x : Regs × Regs) =>
    xmss.fused.pull_start_loop4 it shake w x.1 x.2) b
    (fun j r => Filled (fun l => d.val[l]! ||| shl ((shake.val[l]!).val[w.val]!) 32) d j r.1 ∧
      Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d' j r.2) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ (d, d') (by simp)
    ⟨filled_zero _ _, filled_zero _ _⟩
  · rw [xmss.fused.pull_start_loop4, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have e : x.1.val[i.val]! = d.val[i.val]! := by rw [h.1]; simp
    refine ⟨(_, _), ⟨h.1.set (by simp; omega) rfl, h.2.set (by simp; omega) rfl⟩, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop4, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      index8 _ i (show i.val < 8 by omega), update8 _ i _ (show i.val < 8 by omega), shl_32,
      shr_32, lift, e]
    rfl

private theorem loop5_spec (shake : Array St W) (w b : Std.Usize) (hW : b.val ≤ W.val)
    (h8 : b.val ≤ 8) (hw : w.val < 25) (d d' : Regs) :
    ∃ r, xmss.fused.pull_start_loop5 ⟨0#usize, b⟩ shake w d d' = ok r ∧
      Filled (fun l => d.val[l]! ||| shl ((shake.val[l]!).val[w.val]!) 32) d b.val r.1 ∧
      Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d' b.val r.2 := by
  refine range_loop (fun it (x : Regs × Regs) =>
    xmss.fused.pull_start_loop5 it shake w x.1 x.2) b
    (fun j r => Filled (fun l => d.val[l]! ||| shl ((shake.val[l]!).val[w.val]!) 32) d j r.1 ∧
      Filled (fun l => shr ((shake.val[l]!).val[w.val]!) 32) d' j r.2) _
    (fun i x hi h => ⟨x, ?_, h⟩) (fun i x hi h => ?_) _ (d, d') (by simp)
    ⟨filled_zero _ _, filled_zero _ _⟩
  · rw [xmss.fused.pull_start_loop5, next_none i b hi]; simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨i', hi', hn⟩ := next_some i b hi
    have e : x.1.val[i.val]! = d.val[i.val]! := by rw [h.1]; simp
    refine ⟨(_, _), ⟨h.1.set (by simp; omega) rfl, h.2.set (by simp; omega) rfl⟩, i', hi', ?_⟩
    rw [xmss.fused.pull_start_loop5, hn]
    simp only [bind_ok, uncurry_apply_pair, index_eq _ i (show i.val < W.val by omega),
      index25 _ w hw,
      index8 _ i (show i.val < 8 by omega), update8 _ i _ (show i.val < 8 by omega), shl_32,
      shr_32, lift, e]
    rfl

/-- The states of each lane are at word `n` of their output streams, which start at `s`. -/
def AtWord (s : ℕ → Model.KeccakState) (b n : ℕ) (st : Array St W) (w : Std.Usize) : Prop :=
  w.val = n % 17 ∧ ∀ l, l < b → lanes (st.val[l]!) = Keccak.keccakF1600^[n / 17] (s l)

private theorem AtWord.read {s : ℕ → Model.KeccakState} {b n : ℕ} {st : Array St W} {w : Std.Usize}
    (h : AtWord s b n st w) {l : ℕ} (hl : l < b) :
    ((st.val[l]!).val[w.val]!).val = streamWord (s l) n := by
  rw [← lane_lanes_toNat _ _ (by have := h.1; omega), h.2 l hl, h.1, streamWord]

/-- `advance_word` moves to the next word, and permutes the states after the last one. -/
theorem advance_spec (h : KeccakF) (st : Array St W) (w : Std.Usize) (hw : w.val < 17) :
    ∃ st' w', xmss.fused.advance_word st w = ok (st', w') ∧ w'.val = (w.val + 1) % 17 ∧
      ∀ l, l < W.val → lanes (st'.val[l]!) =
        if w.val = 16 then Keccak.keccakF1600 (lanes (st.val[l]!)) else lanes (st.val[l]!) := by
  obtain ⟨z, hz, hz'⟩ := add_eq w 1#usize (by scalar_tac)
  have hz' : z.val = w.val + 1 := hz'
  unfold xmss.fused.advance_word
  simp only [hz, rateLanes_eq, bind_ok]
  by_cases e : w.val = 16
  · obtain ⟨st', h1, h2⟩ := par_f1600_spec h st
    have : z = 17#usize := UScalar.eq_of_val_eq (by rw [hz', e]; rfl)
    refine ⟨st', 0#usize, ?_, by simp [e], fun l hl => by rw [h2 l hl, ite_eq_left e]⟩
    simp only [this, ↓reduceIte, h1, bind_ok]
  · have : ¬ z = 17#usize := by
      intro h; rw [h] at hz'; simp at hz'; omega
    refine ⟨st, z, ?_, by omega, fun l _ => by rw [ite_eq_right e]⟩
    simp only [this, ↓reduceIte]

private theorem AtWord.advance (h : KeccakF) {s : ℕ → Model.KeccakState} {b n : ℕ} {st : Array St W}
    {w : Std.Usize} (hb : b ≤ W.val) (ha : AtWord s b n st w) :
    ∃ st' w', xmss.fused.advance_word st w = ok (st', w') ∧ AtWord s b (n + 1) st' w' := by
  obtain ⟨st', w', h1, h2, h3⟩ := advance_spec h st w (by rw [ha.1]; omega)
  have hw := ha.1
  refine ⟨st', w', h1, by omega, fun l hl => ?_⟩
  rw [h3 l (by omega), ha.2 l hl]
  split
  · rw [show (n + 1) / 17 = n / 17 + 1 by omega, Function.iterate_succ_apply']
  · rw [show (n + 1) / 17 = n / 17 by omega]

theorem and_one (i : Std.Usize) : (i &&& 1#usize) = 0#usize ↔ i.val % 2 = 0 := by
  have h : (i &&& 1#usize).val = i.val % 2 := by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  refine ⟨fun e => ?_, fun e => UScalar.eq_of_val_eq (by rw [h, e]; rfl)⟩
  rw [← h, e]; rfl

/-- The word of the stream where secret `i` starts. -/
def secretWord (i : ℕ) : ℕ := 5 * (i / 2) + 2 * (i % 2)

/-- `pull_start` reads secret `i` of each lane, and leaves the states at the next secret. -/
theorem pull_start_spec (h : KeccakF) (P S : Spec.Bytes) (hP : P.length = 20) (hS : S.length = 32)
    (e : ℕ → ℕ) (i b : Std.Usize) (hi : i.val < 80) (hW : b.val ≤ W.val) (h8 : b.val ≤ 8)
    (st : Array St W) (w : Std.Usize) (d0 d1 d2 : Regs)
    (ha : AtWord (fun l => shakeStart P S (e l)) b.val (secretWord i.val) st w) :
    ∃ st' w' d0' d1' d2', xmss.fused.pull_start i b st w d0 d1 d2 =
        ok (st', w', d0', d1', d2') ∧
      (i.val < 79 →
        AtWord (fun l => shakeStart P S (e l)) b.val (secretWord (i.val + 1)) st' w') ∧
      ∀ l, l < b.val → IsDigest (secret P S (e l) i.val) (d0'.val[l]!).val (d1'.val[l]!).val
        (d2'.val[l]!).val := by
  have hw := ha.1
  by_cases hp : i.val % 2 = 0
  · obtain ⟨j, hj⟩ : ∃ j, i.val = 2 * j := ⟨i.val / 2, by omega⟩
    have hn : secretWord i.val = 5 * j := by unfold secretWord; omega
    have hn' : secretWord (i.val + 1) = 5 * j + 1 + 1 := by unfold secretWord; omega
    rw [hn] at ha hw
    obtain ⟨r0, e0, f0⟩ := loop0_spec st w b hW h8 (by omega) d0
    obtain ⟨st1, w1, a1, ha1⟩ := ha.advance h hW
    have hw1 := ha1.1
    obtain ⟨r1, e1, f1⟩ := loop1_spec st1 w1 b hW h8 (by omega) d1
    obtain ⟨st2, w2, a2, ha2⟩ := ha1.advance h hW
    have hw2 := ha2.1
    obtain ⟨r2, e2, f2⟩ := loop2_spec st2 w2 b hW h8 (by omega) d2
    refine ⟨st2, w2, r0, r1, r2, ?_, fun _ => hn' ▸ ha2, fun l hl => ?_⟩
    · unfold xmss.fused.pull_start
      simp only [lift, bind_ok, (and_one i).2 hp, ↓reduceIte, e0, a1, e1, a2, e2,
        uncurry_apply_pair]
    · rw [f0 l, f1 l, f2 l]
      simp only [hl, ↓reduceIte, mask_val, ha.read hl, ha1.read hl, ha2.read hl]
      rw [hj]
      exact secret_even P S (e l) j hP hS (by omega)
  · obtain ⟨j, hj⟩ : ∃ j, i.val = 2 * j + 1 := ⟨i.val / 2, by omega⟩
    have hn : secretWord i.val = 5 * j + 2 := by unfold secretWord; omega
    have hn' : secretWord (i.val + 1) = 5 * j + 2 + 1 + 1 + 1 := by unfold secretWord; omega
    rw [hn] at ha hw
    obtain ⟨r0, e0, f0⟩ := loop3_spec st w b hW h8 (by omega) d0
    obtain ⟨st1, w1, a1, ha1⟩ := ha.advance h hW
    have hw1 := ha1.1
    obtain ⟨r1, e1, f1, f1'⟩ := loop4_spec st1 w1 b hW h8 (by omega) r0 d1
    obtain ⟨st2, w2, a2, ha2⟩ := ha1.advance h hW
    have hw2 := ha2.1
    obtain ⟨r2, e2, f2, f2'⟩ := loop5_spec st2 w2 b hW h8 (by omega) r1.2 d2
    obtain ⟨st3, w3, a3, ha3⟩ := ha2.advance h hW
    obtain ⟨z, hz, hz'⟩ := add_eq i 1#usize (by scalar_tac)
    have hz' : z.val = i.val + 1 := hz'
    have hval : ∀ l, l < b.val → IsDigest (secret P S (e l) i.val) (r1.1.val[l]!).val
        (r2.1.val[l]!).val (r2.2.val[l]!).val := fun l hl => by
      rw [f1 l, f2 l, f2' l]
      simp only [hl, ↓reduceIte]
      rw [f0 l, f1' l]
      simp only [hl, ↓reduceIte, halves_val, shr_val, ha.read hl, ha1.read hl, ha2.read hl]
      rw [hj]
      exact secret_odd P S (e l) j hP hS (by omega)
    have hc : ¬ (i &&& 1#usize) = 0#usize := fun h => hp ((and_one i).1 h)
    by_cases hl : i.val < 79
    · refine ⟨st3, w3, r1.1, r2.1, r2.2, ?_, fun _ => hn' ▸ ha3, hval⟩
      have hlt : z < 80#usize := by rw [UScalar.lt_equiv]; simp; omega
      unfold xmss.fused.pull_start
      simp only [lift, bind_ok, hc, ↓reduceIte, e0, a1, e1, a2, e2, a3, v_eq, hz, hlt, uncurry]
    · refine ⟨st2, w2, r1.1, r2.1, r2.2, ?_, fun h => absurd h hl, hval⟩
      have hlt : ¬ z < 80#usize := by rw [UScalar.lt_equiv]; simp; omega
      unfold xmss.fused.pull_start
      simp only [lift, bind_ok, hc, ↓reduceIte, e0, a1, e1, a2, e2, v_eq, hz, hlt, uncurry]

end EthXmssKeygen.Wots

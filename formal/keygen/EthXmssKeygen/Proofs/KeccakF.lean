module

public import EthXmssKeygen.Statements.Keccak
public import EthXmssKeygen.Proofs.Basic

/-!
# Keccak-f[1600]

One theorem for each loop of the Rust permutation, then a round, then the 24 rounds.
-/

public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

/-! ### Words -/

/-- A Rust word as a word of the specification. -/
private def word (x : Std.U64) : UInt64 := UInt64.ofBitVec x.bv

private theorem word_xor (x y : Std.U64) : word (x ^^^ y) = word x ^^^ word y := rfl

private theorem word_and (x y : Std.U64) : word (x &&& y) = word x &&& word y := rfl

private theorem word_not (x : Std.U64) : word (~~~x) = ~~~word x := rfl

/-- The rotation of Rust is the rotation of the specification. -/
private theorem word_rotate (x : Std.U64) (n : Std.U32) (h : n.val < 64) :
    word (core.num.U64.rotate_left x n) = Keccak.rot (word x) n.val := by
  generalize hk : n.val = k at h
  have hr : word (core.num.U64.rotate_left x n) = UInt64.ofBitVec (x.bv.rotateLeft k) := by
    rw [← hk]; rfl
  rw [hr]
  apply UInt64.toBitVec_inj.1
  unfold Keccak.rot
  split
  · subst k
    ext i hi
    simp [word, BitVec.getElem_rotateLeft, *]
  · ext i hi
    have h1 : k % 64 = k := by omega
    have h2 : (64 - k) % 64 = 64 - k := by omega
    simp [word, BitVec.getElem_rotateLeft, h1, h2]
    split
    · simp [*, BitVec.getLsbD_eq_getElem (show 64 - k + i < 64 by omega)]
    · simp [*, BitVec.getLsbD_of_ge x.bv (64 - k + i) (by omega)]

private theorem getElem!_eq_getElem (l : List Std.U64) (i : ℕ) (h : i < l.length) : l[i]! = l[i] :=
  getElem!_pos l i h

private theorem lane_lanes_word (a : Array Std.U64 25#usize) {i : ℕ} (h : i < 25) :
    Keccak.lane (lanes a) i = word a.val[i]! := lane_lanes a i h

/-! ### Theta -/

/-- The first loop of theta writes the parity of each column. -/
private theorem parity_loop (a : Array Std.U64 25#usize) (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (c : Array Std.U64 5#usize)
    (hn : n = 5 - iter.start.val) (he : iter.end.val = 5) :
    keccak.scalar.keccak_f_loop0_loop0 iter a c ⦃ r => ∀ i, i < 5 →
      r.val[i]! = if iter.start.val ≤ i then
        a.val[i]! ^^^ a.val[i + 5]! ^^^ a.val[i + 10]! ^^^ a.val[i + 15]! ^^^ a.val[i + 20]!
        else c.val[i]! ⦄ := by
  induction n generalizing iter c with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hs : iter.start.val < 5 := by omega
    simp only [lift, bind_ok]
    step*
    rw [r_post i i_post]
    subst a1
    rw [set_get _ _ _ _ (by simpa using hs)]
    grind

/-- The inner loop of theta adds a word to each lane of a column. -/
private theorem column_loop (x : Std.Usize) (d : Std.U64) (hx : x.val < 5) (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
    (hn : n = 5 - iter.start.val) (he : iter.end.val = 5) :
    keccak.scalar.keccak_f_loop0_loop1_loop0 iter a x d ⦃ r => ∀ i, i < 25 →
      r.val[i]! = if i % 5 = x.val ∧ iter.start.val ≤ i / 5 then a.val[i]! ^^^ d
        else a.val[i]! ⦄ := by
  induction n generalizing iter a with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop1_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop1_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hs : iter.start.val < 5 := by omega
    have : (5#usize).val * iter.start.val ≤ Usize.max := by scalar_tac
    simp only [lift, bind_ok]
    step*
    rw [r_post i i_post]
    subst a1
    rw [set_get _ _ _ _ (by scalar_tac)]
    grind

/-- Theta's word for column `x`. -/
private def mix (c : Array Std.U64 5#usize) (x : ℕ) : Std.U64 :=
  c.val[(x + 4) % 5]! ^^^ core.num.U64.rotate_left c.val[(x + 1) % 5]! 1#u32

/-- The second loop of theta adds its word to each column. -/
private theorem theta_loop (c : Array Std.U64 5#usize) (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
    (hn : n = 5 - iter.start.val) (he : iter.end.val = 5) :
    keccak.scalar.keccak_f_loop0_loop1 iter a c ⦃ r => ∀ i, i < 25 →
      r.val[i]! = if iter.start.val ≤ i % 5 then a.val[i]! ^^^ mix c (i % 5)
        else a.val[i]! ⦄ := by
  induction n generalizing iter a with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop1]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop1]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hs : iter.start.val < 5 := by omega
    simp only [lift, bind_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hd : i2 ^^^ core.num.U64.rotate_left i5 1#u32 = mix c iter.start.val := by
      have h4 : (iter.start.val + 4) % 5 < c.val.length := by simp; omega
      have h1 : (iter.start.val + 1) % 5 < c.val.length := by simp; omega
      simp only [mix, getElem!_eq_getElem c.val _ h4, getElem!_eq_getElem c.val _ h1,
        hi, hi1, hi2, hi3, hi4, hi5]
    rw [hd]
    apply WP.spec_bind (column_loop _ _ hs 5 _ a (by simp) (by simp))
    intro a1 ha1
    apply WP.spec_mono (ih it a1 (by omega) (by rw [h2, he]))
    intro r hr i hi
    rw [hr i hi, ha1 i hi]
    have h0 : (0#usize).val = 0 := by simp
    grind

/-! ### Rho and pi -/

/-- The lane that step `k` writes. -/
private def piN (k : ℕ) : ℕ := keccak.scalar.PI.val[k]!.val

/-- The rotation of step `k`. -/
private def rhoN (k : ℕ) : ℕ := keccak.scalar.RHO.val[k]!.val

/-- The targets of the 24 steps. -/
private def piTable : List ℕ :=
  [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1]

/-- The lane that step `k` moves. -/
private def src (k : ℕ) : ℕ := if k = 0 then 1 else piN (k - 1)

private theorem piN_eq (k : ℕ) (h : k < 24) : piN k = piTable[k]! := by
  unfold piN keccak.scalar.PI piTable
  interval_cases k <;> simp

private theorem rhoN_eq (k : ℕ) (h : k < 24) : rhoN k = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44][k]! := by
  unfold rhoN keccak.scalar.RHO
  interval_cases k <;> simp

private theorem piN_lt (k : ℕ) (h : k < 24) : piN k < 25 := by
  rw [piN_eq k h]; decide +revert

private theorem rhoN_lt (k : ℕ) (h : k < 24) : rhoN k < 64 := by
  rw [rhoN_eq k h]; decide +revert

private theorem piN_inj (j k : ℕ) (hj : j < 24) (hk : k < 24) (h : piN j = piN k) : j = k := by
  rw [piN_eq j hj, piN_eq k hk] at h
  have : ∀ j < 24, ∀ k < 24, piTable[j]! = piTable[k]! → j = k := by decide
  exact this j hj k hk h

/-- Each lane but the first is the target of a step. -/
private theorem piN_surj (i : ℕ) (h : i < 25) (h0 : i ≠ 0) : ∃ k, k < 24 ∧ piN k = i := by
  have : ∃ k, k < 24 ∧ piTable[k]! = i := by decide +revert
  obtain ⟨k, hk, e⟩ := this
  exact ⟨k, hk, by rw [piN_eq k hk, e]⟩

/-- The tables of the Rust code follow the cycle of the specification's permutation. -/
private theorem src_spec (k : ℕ) (h : k < 24) :
    src k < 25 ∧ Keccak.keccakPi (src k) = piN k ∧ Keccak.keccakRho.getD (src k) 0 = rhoN k := by
  have e : src k = [1, 10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
      15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6][k]! := by
    unfold src
    split
    · subst k; rfl
    · rw [piN_eq _ (by omega)]; decide +revert
  rw [e, piN_eq k h, rhoN_eq k h]
  clear e
  decide +revert

/-- The state `a` and the carried word `last` before step `k`, from the state `A`. -/
private def RhoPi (A : Array Std.U64 25#usize) (k : ℕ) (a : Array Std.U64 25#usize)
    (last : Std.U64) : Prop :=
  (∀ j, j < k → word a.val[piN j]! = Keccak.rot (word A.val[src j]!) (rhoN j)) ∧
  (∀ i, i < 25 → (∀ j, j < k → piN j ≠ i) → a.val[i]! = A.val[i]!) ∧
  last = A.val[src k]!

/-- One step keeps the invariant. -/
private theorem rho_pi_step_spec (A a : Array Std.U64 25#usize) (last : Std.U64) (i : Std.Usize)
    (hi : i.val < 24) (h : RhoPi A i.val a last) :
    keccak.scalar.rho_pi_step a last i ⦃ last' a' => RhoPi A (i.val + 1) a' last' ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp := piN_lt _ hi
  have hr := rhoN_lt _ hi
  rw [keccak.scalar.rho_pi_step]
  simp only [lift, bind_ok]
  step as ⟨j, hj⟩
  have hj' : j.val = piN i.val := by simp [hj, piN, hi]
  step as ⟨tmp, ht⟩
  step as ⟨s, hs⟩
  have hs' : s.val = rhoN i.val := by simp [hs, rhoN, hi]
  step as ⟨a1, ha1⟩
  subst a1
  have hg := fun k => set_get a j (core.num.U64.rotate_left last s) k (by scalar_tac)
  refine ⟨fun k hk => ?_, fun k hk hne => ?_, ?_⟩
  · rw [hg, hj']
    by_cases hki : k = i.val
    · subst k
      rw [ite_eq_left rfl, word_rotate _ _ (by omega), hs', h3]
    · rw [ite_eq_right fun e => hki (piN_inj _ _ (by omega) hi e)]
      exact h1 k (by omega)
  · rw [hg, hj', ite_eq_right fun e => hne i.val (by omega) e.symm]
    exact h2 k hk fun j hj => hne j (by omega)
  · have := h2 (piN i.val) hp fun j hj e => by
      have := piN_inj _ _ (by omega) hi e; omega
    rw [ht, src, ite_eq_right (by omega), Nat.add_sub_cancel, ← this, ← hj']
    exact (getElem!_pos a.val _ (by scalar_tac)).symm

/-- The loop of rho and pi runs the remaining steps. -/
private theorem rho_pi_loop (A : Array Std.U64 25#usize) (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize) (last : Std.U64)
    (hn : n = 24 - iter.start.val) (hs : iter.start.val ≤ 24) (he : iter.end.val = 24)
    (h : RhoPi A iter.start.val a last) :
    keccak.scalar.keccak_f_loop0_loop2 iter a last ⦃ r => ∃ last', RhoPi A 24 r last' ⦄ := by
  induction n generalizing iter a last with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop2]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    exact ⟨last, by rwa [show iter.start.val = 24 by omega] at h⟩
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop2]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    apply WP.spec_bind (rho_pi_step_spec A a last _ (by omega) h)
    rintro ⟨last1, a1⟩ h'
    exact ih it a1 last1 (by omega) (by omega) (by rw [h2, he]) (by rw [h1]; exact h')

/-! ### Chi -/

/-- Chi on word `x` of the row `g`. -/
private def chi (g : ℕ → Std.U64) (x : ℕ) : Std.U64 :=
  g x ^^^ (~~~g ((x + 1) % 5) &&& g ((x + 2) % 5))

/-- One step of chi writes one word of a row. -/
private theorem chi_step_spec (a : Array Std.U64 25#usize) (t : Array Std.U64 5#usize)
    (base x : Std.Usize) (hx : x.val < 5) (hb : base.val ≤ 20) :
    keccak.scalar.chi_step a t base x ⦃ r => ∀ i, i < 25 →
      r.val[i]! = if i = base.val + x.val then chi (fun k => t.val[k]!) x.val else a.val[i]! ⦄ := by
  rw [keccak.scalar.chi_step]
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i9, hi9⟩
  step as ⟨r, hr⟩
  rename_i k hk
  have l1 : (x.val + 1) % 5 < t.val.length := by simp; omega
  have l2 : (x.val + 2) % 5 < t.val.length := by simp; omega
  rw [hr, set_get _ _ _ _ (by scalar_tac), hi9]
  simp only [chi, getElem!_eq_getElem t.val _ l1, getElem!_eq_getElem t.val _ l2,
    getElem!_eq_getElem t.val x.val (by simp; omega), hi, hi1, hi2, hi3, hi5, hi6, hi7]

/-- The inner loop of chi writes one row from its copy `t`. -/
private theorem row_loop (t : Array Std.U64 5#usize) (base : Std.Usize) (hb : base.val ≤ 20) (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
    (hn : n = 5 - iter.start.val) (he : iter.end.val = 5) :
    keccak.scalar.keccak_f_loop0_loop3_loop0 iter a base t ⦃ r => ∀ i, i < 25 →
      r.val[i]! = if base.val + iter.start.val ≤ i ∧ i < base.val + 5 then
        chi (fun k => t.val[k]!) (i - base.val) else a.val[i]! ⦄ := by
  induction n generalizing iter a with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop3_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop3_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    apply WP.spec_bind (chi_step_spec a t base _ (by omega) hb)
    intro a1 ha1
    apply WP.spec_mono (ih it a1 (by omega) (by rw [h2, he]))
    intro r hr i hi
    rw [hr i hi, ha1 i hi]
    grind

/-- Chi acts on each row. -/
private theorem chi_loop (n : ℕ)
    (iter : core.ops.range.Range Std.Usize) (a : Array Std.U64 25#usize)
    (hn : n = 5 - iter.start.val) (he : iter.end.val = 5) :
    keccak.scalar.keccak_f_loop0_loop3 iter a ⦃ r => ∀ i, i < 25 →
      r.val[i]! = if iter.start.val ≤ i / 5 then
        chi (fun k => a.val[i - i % 5 + k]!) (i % 5) else a.val[i]! ⦄ := by
  induction n generalizing iter a with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0_loop3]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0_loop3]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hs : iter.start.val < 5 := by omega
    have : (5#usize).val * iter.start.val ≤ Usize.max := by scalar_tac
    dsimp only
    step as ⟨base, hbase⟩
    step as ⟨w0, hw0⟩
    step as ⟨i1, hi1⟩
    step as ⟨w1, hw1⟩
    step as ⟨i2, hi2⟩
    step as ⟨w2, hw2⟩
    step as ⟨i3, hi3⟩
    step as ⟨w3, hw3⟩
    step as ⟨i4, hi4⟩
    step as ⟨w4, hw4⟩
    apply WP.spec_bind (row_loop _ base (by omega) 5 _ a (by simp) (by simp))
    intro a1 ha1
    have h0 : (0#usize).val = 0 := by simp
    simp only [h0, Nat.add_zero] at ha1
    apply WP.spec_mono (ih it a1 (by omega) (by rw [h2, he]))
    have ht : ∀ k, k < 5 → [w0, w1, w2, w3, w4][k]! = a.val[base.val + k]! := by
      intro k hk
      interval_cases k <;> simp [*] <;> grind
    intro r hr i hi
    have hc : ∀ x, x < 5 → chi (fun k => (Array.make 5#usize [w0, w1, w2, w3, w4]).val[k]!) x =
        chi (fun k => a.val[base.val + k]!) x := by
      intro x hx
      simp only [chi, Array.make_val]
      rw [ht x hx, ht _ (Nat.mod_lt _ (by omega)), ht _ (Nat.mod_lt _ (by omega))]
    have hrow : ∀ k, k < 5 → it.start.val ≤ i / 5 →
        a1.val[i - i % 5 + k]! = a.val[i - i % 5 + k]! := by
      intro k hk hle
      rw [ha1 _ (by omega), ite_eq_right (by omega)]
    rw [hr i hi]
    by_cases h3 : it.start.val ≤ i / 5
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
      simp only [chi]
      rw [hrow _ (by omega) h3, hrow _ (Nat.mod_lt _ (by omega)) h3,
        hrow _ (Nat.mod_lt _ (by omega)) h3]
    · rw [ite_eq_right h3, ha1 i hi]
      by_cases h4 : iter.start.val ≤ i / 5
      · rw [ite_eq_left (by omega), ite_eq_left h4, hc _ (by omega)]
        rw [show i - base.val = i % 5 by omega, show base.val = i - i % 5 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right h4]

/-! ### The specification's linear part -/

private theorem lane_set (b : Model.KeccakState) (i j : ℕ) (x : UInt64) (h : i < 25) :
    Keccak.lane (b.setIfInBounds i x) j = if j = i then x else Keccak.lane b j := by
  simp only [Keccak.lane, Vector.toArray_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  grind

private theorem lane_fold_of_ne (f : ℕ → ℕ) (g : ℕ → UInt64) (j : ℕ) (l : List ℕ)
    (b : Model.KeccakState) (hf : ∀ i ∈ l, f i < 25) (hj : ∀ i ∈ l, f i ≠ j) :
    Keccak.lane (l.foldl (fun b i => b.setIfInBounds (f i) (g i)) b) j = Keccak.lane b j := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun k hk => hf k (by simp [hk])) (fun k hk => hj k (by simp [hk])),
      lane_set _ _ _ _ (hf i (by simp)), ite_eq_right (hj i (by simp)).symm]

/-- Writes at distinct places: each place holds the word written there. -/
private theorem lane_fold (f : ℕ → ℕ) (g : ℕ → UInt64) (l : List ℕ) (b : Model.KeccakState)
    (hf : ∀ i ∈ l, f i < 25) (hl : l.Pairwise (fun i j => f j ≠ f i)) (i : ℕ) (hi : i ∈ l) :
    Keccak.lane (l.foldl (fun b i => b.setIfInBounds (f i) (g i)) b) (f i) = g i := by
  induction l generalizing b with
  | nil => simp at hi
  | cons k l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [lane_fold_of_ne f g _ l _ (fun k hk => hf k (by simp [hk])) hl.1,
        lane_set _ _ _ _ (hf i (by simp)), ite_eq_left rfl]
    · exact ih _ (fun k hk => hf k (by simp [hk])) hl.2 hi

/-- The parity of a column of the specification's state. -/
private def parity (a : Model.KeccakState) (x : ℕ) : UInt64 :=
  Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^ Keccak.lane a (x + 10) ^^^
    Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)

/-- Theta on one lane. -/
private def thetaLane (a : Model.KeccakState) (i : ℕ) : UInt64 :=
  Keccak.lane a i ^^^ parity a ((i + 4) % 5) ^^^ Keccak.rot (parity a ((i + 1) % 5)) 1

private theorem lane_linear (a : Model.KeccakState) (i : ℕ) (h : i < 25) :
    Keccak.lane (Keccak.linear a) (Keccak.keccakPi i) =
      Keccak.rot (thetaLane a i) (Keccak.keccakRho.getD i 0) := by
  unfold Keccak.linear
  simp only []
  rw [lane_fold Keccak.keccakPi (fun i => Keccak.rot (Keccak.lane _ i) (Keccak.keccakRho.getD i 0))
    (List.range 25) _ (by decide) (by decide) i (by simpa using h), lane_ofFn,
    dite_eq_left h]
  have h4 : (i + 4) % 5 < 5 := by omega
  have h1 : (i + 1) % 5 < 5 := by omega
  simp [thetaLane, parity, h4, h1]

/-! ### The rounds -/

/-- The state after the theta, rho and pi of a round. -/
private theorem linear_eq (a a1 a2 : Array Std.U64 25#usize) (c : Array Std.U64 5#usize)
    (last : Std.U64)
    (hc : ∀ i, i < 5 → c.val[i]! = a.val[i]! ^^^ a.val[i + 5]! ^^^ a.val[i + 10]! ^^^
      a.val[i + 15]! ^^^ a.val[i + 20]!)
    (h1 : ∀ i, i < 25 → a1.val[i]! = a.val[i]! ^^^ mix c (i % 5))
    (h2 : RhoPi a1 24 a2 last) (i : ℕ) (hi : i < 25) :
    word a2.val[i]! = Keccak.lane (Keccak.linear (lanes a)) i := by
  have hp : ∀ x, x < 5 → word c.val[x]! = parity (lanes a) x := by
    intro x hx
    simp only [hc x hx, word_xor, parity]
    rw [lane_lanes_word a (by omega), lane_lanes_word a (by omega), lane_lanes_word a (by omega),
      lane_lanes_word a (by omega), lane_lanes_word a (by omega)]
  have ht : ∀ i, i < 25 → word a1.val[i]! = thetaLane (lanes a) i := by
    intro i hi
    have h5 : (1#u32).val = 1 := by simp
    rw [h1 i hi, mix, word_xor, word_xor, word_rotate _ _ (by simp), h5,
      hp _ (Nat.mod_lt _ (by omega)), hp _ (Nat.mod_lt _ (by omega)), thetaLane,
      lane_lanes_word a hi, UInt64.xor_assoc, show (i % 5 + 4) % 5 = (i + 4) % 5 by omega,
      show (i % 5 + 1) % 5 = (i + 1) % 5 by omega]
  by_cases h0 : i = 0
  · subst i
    have h3 := lane_linear (lanes a) 0 (by omega)
    have h4 := h2.2.1 0 (by omega) fun j hj e => by
      rw [piN_eq j hj] at e
      revert e
      decide +revert
    rw [h4, ht 0 hi]
    exact h3.symm
  · obtain ⟨k, hk, rfl⟩ := piN_surj i hi h0
    obtain ⟨s1, s2, s3⟩ := src_spec k hk
    rw [h2.1 k hk, ← s2, lane_linear _ _ s1, s3, ht _ s1]

/-- Chi and iota after the linear part make a round. -/
private theorem round_eq (a a2 a3 a4 : Array Std.U64 25#usize) (rc : Std.U64)
    (h2 : ∀ i, i < 25 → word a2.val[i]! = Keccak.lane (Keccak.linear (lanes a)) i)
    (h3 : ∀ i, i < 25 → a3.val[i]! = chi (fun k => a2.val[i - i % 5 + k]!) (i % 5))
    (h4 : a4 = a3.set 0#usize (a3.val[0]! ^^^ rc)) :
    lanes a4 = Keccak.round (lanes a) (word rc) := by
  have hl : ∀ i, i < 25 → Keccak.lane (lanes a4) i =
      Keccak.lane (Keccak.round (lanes a) (word rc)) i := by
    intro i hi
    have hx : ∀ i, (h : i < 25) → word a3.val[i]! = Keccak.lane (Keccak.linear (lanes a)) i ^^^
        (~~~Keccak.lane (Keccak.linear (lanes a)) (i - i % 5 + (i + 1) % 5) &&&
          Keccak.lane (Keccak.linear (lanes a)) (i - i % 5 + (i + 2) % 5)) := by
      intro i hi
      rw [h3 i hi, chi, word_xor, word_and, word_not, h2 _ (by omega), h2 _ (by omega),
        h2 _ (by omega), show i - i % 5 + i % 5 = i by omega,
        show (i % 5 + 1) % 5 = (i + 1) % 5 by omega, show (i % 5 + 2) % 5 = (i + 2) % 5 by omega]
    have h0 : (0#usize).val = 0 := by simp
    unfold Keccak.round
    simp only []
    rw [lane_lanes_word _ hi, h4, set_get _ _ _ _ (by simp), h0, lane_set _ _ _ _ (by omega),
      lane_ofFn, lane_ofFn, dite_eq_left hi, dite_eq_left (by omega)]
    split
    · rw [word_xor, hx 0 (by omega)]
    · exact hx i hi
  apply Vector.ext
  intro i hi
  have := hl i hi
  simpa [Keccak.lane, hi] using this

/-- The round constants agree. -/
private theorem rc_val : keccak.scalar.RC.val.map word = Keccak.keccakRC := by
  unfold keccak.scalar.RC Keccak.keccakRC
  simp [word]

/-- The outer loop runs the rounds of the remaining constants. -/
private theorem rounds_loop (n : ℕ) (iter : core.ops.range.Range Std.Usize)
    (a : Array Std.U64 25#usize) (hn : n = 24 - iter.start.val) (he : iter.end.val = 24) :
    keccak.scalar.keccak_f_loop0 iter a ⦃ r =>
      lanes r = (Keccak.keccakRC.drop iter.start.val).foldl Keccak.round (lanes a) ⦄ := by
  have h0 : (0#usize).val = 0 := by simp
  induction n generalizing iter a with
  | zero =>
    rw [keccak.scalar.keccak_f_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_right (by omega)] at h1
    simp only [h1.1, WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by simp [Keccak.keccakRC]; omega), List.foldl_nil]
  | succ n ih =>
    rw [keccak.scalar.keccak_f_loop0]
    step as ⟨o, it, h1, h2⟩
    rw [ite_eq_left (by omega)] at h1
    obtain ⟨rfl, h1⟩ := h1
    have hs : iter.start.val < 24 := by omega
    simp only [lift, bind_ok]
    step as ⟨rc, hrc⟩
    apply WP.spec_bind (parity_loop a 5 _ _ (by simp) (by simp))
    intro c hc
    apply WP.spec_bind (theta_loop c 5 _ a (by simp) (by simp))
    intro a1 ha1
    step as ⟨last, hlast⟩
    apply WP.spec_bind (rho_pi_loop a1 24 _ a1 last (by simp) (by simp) (by simp)
      ⟨by simp, by simp, by simp [src, hlast]⟩)
    rintro a2 ⟨last', ha2⟩
    apply WP.spec_bind (chi_loop 5 _ a2 (by simp) (by simp))
    intro a3 ha3
    step as ⟨w, hw⟩
    step as ⟨a4, ha4⟩
    apply WP.spec_mono (ih it a4 (by omega) (by rw [h2, he]))
    intro r hr
    have hlin := linear_eq a a1 a2 c last' (fun i hi => by simpa using hc i hi)
      (fun i hi => by simpa using ha1 i hi) ha2
    have hround := round_eq a a2 a3 a4 rc hlin (fun i hi => by simpa using ha3 i hi)
      (by rw [ha4, hw]; simp)
    have hl : iter.start.val < Keccak.keccakRC.length := by simpa [Keccak.keccakRC] using hs
    have hk : Keccak.keccakRC[iter.start.val] = word rc := by
      simp only [← rc_val, List.getElem_map, hrc]
    rw [hr, List.drop_eq_getElem_cons hl, List.foldl_cons, hk, ← hround, h1]

/-- The Rust permutation returns, and is Keccak-f[1600]. -/
theorem keccakF : KeccakF := by
  intro a
  obtain ⟨b, hb, h⟩ := exists_of_spec (rounds_loop 24 { start := 0#usize, «end» := 24#usize } a
    (by simp) (by simp))
  exact ⟨b, hb, by simpa [Keccak.keccakF1600] using h⟩

end EthXmssKeygen

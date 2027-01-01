module

public import EthXmssKeygen.Statements.Kernels
public import EthXmssKeygen.Proofs.Externals
public import EthXmssKeygen.Proofs.TreeSpec

/-!
# The trees that the Rust code builds

One theorem for each function that builds levels of the tree, up to the cached tree of a key.
-/

@[expose] public section

open Aeneas Aeneas.Std Result WP eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen

variable {π : Oracle} {P S : Spec.Bytes}

/-- A level of the tree, as the Rust code stores it. -/
abbrev Level := alloc.vec.Vec (Array Std.U8 20#usize)

/-- The digests of each level of a stored tree. -/
def levelsOf (v : alloc.vec.Vec Level) : List (List Spec.Bytes) := v.val.map fun l => digests l.val

/-! ### Steps -/

@[simp] theorem digests_length (l : List (Array Std.U8 20#usize)) :
    (digests l).length = l.length := by simp [digests]

private theorem merkle_nodes_step (hm : MerkleNodes π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (level first : Std.U32) (z : ℕ)
    (children out : Slice (Array Std.U8 20#usize)) (hz : level.val = z + 1)
    (hlen : children.val.length = 2 * out.val.length)
    (hfirst : first.val + out.val.length ≤ 2 ^ 32) :
    xmss.fused.xmss_merkle_nodes W P level first children out ⦃ out' =>
      digests out'.val = parents π (bytes P.val) z first.val (digests children.val) ⦄ := by
  refine spec_of_exists ?_
  obtain ⟨o, h, h'⟩ := hm W P level first children out hW hlen hfirst
  exact ⟨o, h, by rw [h', parents, hz]; simp [hlen]⟩

/-- `n` values remain in an inclusive range, the first one is `s`. -/
private def Remaining (r : core.ops.range.RangeInclusive Std.Usize) (s n : ℕ) : Prop :=
  if n = 0 then r.exhausted = true ∨ r.«end».val < r.start.val
  else r.exhausted = false ∧ r.start.val = s ∧ r.«end».val + 1 = s + n

private theorem next_done {r : core.ops.range.RangeInclusive Std.Usize} {s : ℕ}
    (h : Remaining r s 0) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize r ⦃ x => x = (none, r) ⦄ := by
  refine spec_mono
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r) ?_
  rintro ⟨o, r'⟩ hx
  simp only [Remaining, ite_true] at h
  simpa [h] using hx

private theorem next_step {r : core.ops.range.RangeInclusive Std.Usize} {s n : ℕ}
    (h : Remaining r s (n + 1)) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize r ⦃ x => ∃ i, x.1 = some i ∧ i.val = s ∧
        Remaining x.2 (s + 1) n ⦄ := by
  refine spec_mono
    (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r) ?_
  rintro ⟨o, r'⟩ hx
  simp only [Remaining, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [uncurry'_pair, h1, Bool.false_eq_true, false_or] at hx
  rw [ite_eq_right (by omega)] at hx
  refine ⟨r.start, ?_⟩
  split_ifs at hx with hlt
  · obtain ⟨a, b, c, d⟩ := hx
    refine ⟨a, h2, ?_⟩
    rw [Remaining, ite_eq_right (by omega), c]
    exact ⟨d, by simpa [h2] using b, by omega⟩
  · obtain ⟨a, b, c, d⟩ := hx
    refine ⟨a, h2, ?_⟩
    rw [Remaining, ite_eq_left (by omega)]
    exact .inl d

private theorem last_level {levels : alloc.vec.Vec Level} {f : ℕ → List Spec.Bytes} {k : ℕ}
    (hl : levelsOf levels = (List.range (k + 1)).map f) :
    ∃ v, levels.val.getLast? = some v ∧ digests v.val = f k := by
  have h := congrArg List.getLast? hl
  rw [List.range_succ] at h
  simpa [levelsOf] using h

private theorem levelsOf_length {levels : alloc.vec.Vec Level} {f : ℕ → List Spec.Bytes} {k : ℕ}
    (hl : levelsOf levels = (List.range k).map f) : levels.val.length = k := by
  simpa [levelsOf] using congrArg List.length hl

theorem clone_digest (a : Array Std.U8 20#usize) :
    (core.clone.CloneArray 20#usize core.clone.CloneU8).clone a = ok a := by
  obtain ⟨b, h, h'⟩ := exists_of_spec
    (core.array.CloneArray.clone_spec core.clone.CloneU8 a (by simp))
  rw [h']; exact h' ▸ h

theorem cast_u32 {x : Std.Usize} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h

private theorem deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem shl_one {i : Std.Usize} (hi : i.val < 32) (h : 2 ^ i.val ≤ Usize.max) :
    (1#usize <<< i) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have h32 := System.Platform.le_numBits
  refine spec_mono (Usize.ShiftLeft_spec 1#usize i (by omega)) ?_
  rintro r ⟨hr, -⟩
  rw [hr, Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt]
  scalar_tac

theorem small_usize {n : ℕ} (h : n ≤ 2 ^ 32 - 1) : n ≤ Usize.max := by scalar_tac

/-! ### `build_merkle` -/

/-- The loop adds the `n` levels that remain. -/
private theorem build_merkle_loop_spec (hm : MerkleNodes π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (first : Std.U32) (z : Std.Usize) (base : List Spec.Bytes) (N : ℕ)
    (hN : N < 32) (hz : z.val + N ≤ 32) (hbase : base.length = 2 ^ N)
    (hfirst : first.val + 2 ^ N ≤ 2 ^ 32) :
    ∀ (n k : ℕ) (iter : core.ops.range.RangeInclusive Std.Usize) (levels : alloc.vec.Vec Level),
      k + n = N → Remaining iter (z.val + k + 1) n →
      levelsOf levels = (List.range (k + 1)).map (levelAbove π (bytes P.val) z.val first.val base) →
      xmss.keygen.build_merkle_loop W iter P first z levels ⦃ v =>
        levelsOf v = (List.range (N + 1)).map (levelAbove π (bytes P.val) z.val first.val base) ∧
          v.val.head? = levels.val.head? ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k iter levels hk hi hl
    rw [xmss.keygen.build_merkle_loop]
    refine spec_bind (next_done hi) ?_
    rintro _ rfl
    obtain rfl : k = N := by omega
    simpa using hl
  | succ n ih =>
    intro k iter levels hk hi hl
    rw [xmss.keygen.build_merkle_loop]
    refine spec_bind (next_step hi) ?_
    rintro ⟨_, iter'⟩ ⟨level, rfl, hlevel, hi'⟩
    obtain ⟨below, hb, hbd⟩ := last_level hl
    have hlen := levelsOf_length hl
    have hb' : (alloc.vec.Vec.deref levels).val.getLast? = some below := by
      simpa [alloc.vec.Vec.deref] using hb
    have hbl : below.val.length = 2 * 2 ^ n := by
      rw [← digests_length, hbd, levelAbove_length, hbase, ← hk, pow_add, pow_succ]
      rw [Nat.mul_div_cancel_left _ (by positivity)]; ring
    have hpow : 2 ^ (n + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [core.slice.Slice.last, bind_ok, hb', core.option.Option.unwrap, Result.ofOption]
    step as ⟨i, hi1⟩
    step as ⟨fh, hfh⟩
    step as ⟨i2, hi2⟩
    step with alloc.vec.from_elem_global_spec _ _ _ (clone_digest _) as ⟨ps, hps, hps'⟩
    have h2 : i2.val = 2 ^ n := by rw [hi2]; simp [hbl]
    have hk1 : i.val = k + 1 := by omega
    have hfh' : fh.val = first.val / 2 ^ (k + 1) := by rw [hfh, hk1, Nat.shiftRight_eq_div_pow]
    have hps2 : ps.val.length = 2 ^ n := by rw [← h2]; exact hps'
    have hle : first.val / 2 ^ (k + 1) ≤ first.val := Nat.div_le_self _ _
    have h2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (merkle_nodes_step hm hW P _ fh (z.val + k) _ _ ?_ ?_ ?_) ?_
    · rw [cast_u32 (by omega)]; exact hlevel
    · rw [deref_val, hbl]; exact congrArg (2 * ·) hps2.symm
    · change fh.val + ps.val.length ≤ _
      rw [hfh', hps2]; omega
    intro s3 hs3
    have hlt : levels.val.length < Usize.max := by
      have := small_usize (n := 33) (by norm_num); omega
    step as ⟨levels1, hl1⟩
    refine spec_mono (ih (k + 1) iter' levels1 (by omega) (by simpa [add_assoc] using hi') ?_) ?_
    · rw [levelsOf, hl1, List.map_append, ← levelsOf, hl, List.range_succ (n := k + 1),
        List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, levelAbove]
      rw [← hbd, ← hfh']
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hs3
    · rintro v ⟨h, h'⟩
      refine ⟨h, h'.trans ?_⟩
      rw [hl1, List.head?_append_of_ne_nil]
      exact List.ne_nil_of_length_pos (by omega)

/-- `build_merkle` returns `base`, nodes of level `z` from `first` on, and the levels above it up
to its root. -/
private theorem build_merkle_spec (hm : MerkleNodes π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (first : Std.U32) (z top : Std.Usize) (base : Level)
    (hz : z.val ≤ top.val) (htop : top.val ≤ 32) (hN : top.val - z.val < 32)
    (hbase : base.val.length = 2 ^ (top.val - z.val))
    (hfirst : first.val + 2 ^ (top.val - z.val) ≤ 2 ^ 32) :
    xmss.keygen.build_merkle W P first z top base ⦃ v =>
      levelsOf v = (List.range (top.val - z.val + 1)).map
        (levelAbove π (bytes P.val) z.val first.val (digests base.val)) ∧
      v.val.head? = some base ⦄ := by
  rw [xmss.keygen.build_merkle]
  step as ⟨i, hi⟩
  refine spec_bind (shl_one (by omega) (hi ▸ hbase ▸ base.property)) ?_
  intro r hr
  have hm' : alloc.vec.Vec.len base = r := by
    apply UScalar.eq_of_val_eq; simp [hr, hbase, hi]
  simp only [hm', massert, ite_true, bind_ok]
  have h33 := small_usize (n := 33) (by norm_num)
  step as ⟨i1, hi1⟩
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨levels1, hl1⟩
  step as ⟨i2, hi2⟩
  step as ⟨iter, ha, hb, hc⟩
  refine spec_mono (build_merkle_loop_spec hm hW P first z (digests base.val) _ hN (by omega)
    (by simpa using hbase) hfirst _ 0 iter levels1 (zero_add _) ?_ ?_) ?_
  · unfold Remaining
    split_ifs with h
    · exact .inr (by rw [ha, hb]; omega)
    · exact ⟨hc, by rw [ha]; omega, by rw [hb]; omega⟩
  · simp [levelsOf, hl1, levelAbove]
  · rintro v ⟨h, h'⟩
    exact ⟨h, by simp [h', hl1]⟩

/-! ### `extend_spine` -/

/-- The loop adds node `0` of each of the levels `z + 1` to `z + n`. -/
private theorem extend_spine_loop_spec (hs : Surrogate π) (hn : Node π) (P : Array Std.U8 20#usize)
    (S : Array Std.U8 32#usize) :
    ∀ (n : ℕ) (iter : core.ops.range.Range Std.Usize) (levels : alloc.vec.Vec Level) (last : Level),
      iter.«end».val = iter.start.val + n → iter.«end».val ≤ 32 → levels.val.length + n < 100 →
      levels.val.getLast? = some last → 0 < last.val.length →
      xmss.keygen.extend_spine_loop iter P S levels ⦃ v =>
        levelsOf v = levelsOf levels ++ (List.range n).map (fun i =>
          [spineNode π (bytes P.val) (bytes S.val) iter.start.val
            ((digests last.val).getD 0 []) (i + 1)]) ∧
          v.val.head? = levels.val.head? ⦄ := by
  intro n
  induction n with
  | zero =>
    intro iter levels last hi _ _ _ _
    rw [xmss.keygen.extend_spine_loop]
    step as ⟨o, iter1, h, h'⟩
    rw [ite_eq_right (by omega)] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | succ n ih =>
    intro iter levels last hi he hlen hlast hpos
    rw [xmss.keygen.extend_spine_loop]
    step as ⟨o, iter1, h, h'⟩
    rw [ite_eq_left (by omega)] at h
    obtain ⟨rfl, h1⟩ := h
    have hb' : (alloc.vec.Vec.deref levels).val.getLast? = some last := by
      simpa [alloc.vec.Vec.deref] using hlast
    have h100 := small_usize (n := 100) (by norm_num)
    simp only [core.slice.Slice.last, bind_ok, hb', core.option.Option.unwrap, Result.ofOption]
    step as ⟨top, htop⟩
    step as ⟨i, hi1⟩
    refine spec_bind (spec_of_exists (hs P S iter.start)) ?_
    intro a ha
    refine spec_bind (spec_of_exists (hn P i 0#u32 _)) ?_
    intro d hd
    simp only [lift, bind_ok]
    step as ⟨levels1, hl1⟩
    have hd' : bytes d.val = spineNode π (bytes P.val) (bytes S.val) iter.start.val
        ((digests last.val).getD 0 []) 1 := by
      rw [hd, hi1]
      simp [spineNode, digests, Array.make, ha, htop, List.getD_eq_getElem?_getD, hpos]
    have hv : (alloc.slice.Slice.into_vec (Std.Array.to_slice
        (Array.make 1#usize [d]))).val = [d] := by
      simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.make]
    refine spec_mono (ih iter1 levels1 _ (by rw [h']; omega) (by rw [h']; omega)
      (by rw [hl1]; simp; omega) (by rw [hl1]; simp; rfl) (by rw [hv]; simp)) ?_
    rintro v ⟨e1, e2⟩
    constructor
    · rw [e1, hv, h1]
      have hd0 : (digests [d]).getD 0 [] = bytes d.val := by simp [digests]
      rw [hd0, hd', List.range_succ_eq_map]
      simp only [spineNode_succ, List.map_cons, List.map_map]
      rw [levelsOf, hl1, List.map_append, ← levelsOf]
      simp only [List.map_cons, List.map_nil, hv, List.append_assoc, List.singleton_append,
        zero_add]
      rw [← hd']
      rfl
    · rw [e2, hl1, List.head?_append_of_ne_nil]
      rintro h0; simp [h0] at hlast

/-- `build_merkle` then `extend_spine`: the full levels `z` to `mid`, then node `0` of each level
up to `top`. -/
private theorem build_then_extend (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π)
    {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize)
    (first : Std.U32) (z mid top : Std.Usize) (base : Level)
    (hz : z.val ≤ mid.val) (hmid : mid.val ≤ top.val) (htop : top.val ≤ 32)
    (hN : mid.val - z.val < 32) (hbase : base.val.length = 2 ^ (mid.val - z.val))
    (hfirst : first.val + 2 ^ (mid.val - z.val) ≤ 2 ^ 32) :
    (do
      let levels ← xmss.keygen.build_merkle W P first z mid base
      xmss.keygen.extend_spine P S mid top levels) ⦃ v =>
      levelsOf v = (List.range (mid.val - z.val + 1)).map
          (levelAbove π (bytes P.val) z.val first.val (digests base.val)) ++
        (List.range (top.val - mid.val)).map (fun i =>
          [spineNode π (bytes P.val) (bytes S.val) mid.val
            ((levelAbove π (bytes P.val) z.val first.val (digests base.val)
              (mid.val - z.val)).getD 0 []) (i + 1)]) ∧
      v.val.head? = some base ⦄ := by
  refine spec_bind (build_merkle_spec hm hW P first z mid base hz (by omega) hN hbase hfirst) ?_
  rintro levels ⟨hl, hh⟩
  obtain ⟨last, hlast, hd⟩ := last_level hl
  have hlen := levelsOf_length hl
  have hpos : 0 < last.val.length := by
    rw [← digests_length, hd, levelAbove_length, digests_length, hbase,
      Nat.div_self (by positivity)]
    exact Nat.one_pos
  refine spec_mono (extend_spine_loop_spec hs hn P S (top.val - mid.val) _ levels last
    (by simp; omega) (by simpa using htop) (by omega) hlast hpos) ?_
  rintro v ⟨h, h'⟩
  exact ⟨by rw [h, hl, hd], h'.trans hh⟩

/-! ### The cached tree -/

/-- What is hashed into node `j` of level `z + 1` of a tree pruned at `b`, where `level` lists the
nodes of level `z`: two nodes in the full part, node `0` and the surrogate on the spine. -/
def childrenAt (π : Oracle) (P S : Spec.Bytes) (b z : ℕ) (level : List Spec.Bytes) (j : ℕ) :
    Spec.Bytes :=
  if z < b then level.getD (2 * j) [] ++ level.getD (2 * j + 1) []
  else level.getD 0 [] ++ run π (Spec.surrogate P S z)

/-- Each level of a cached tree hashes the level below it. -/
private theorem tower_step {P S : Spec.Bytes} {b t : ℕ} {base : List Spec.Bytes}
    {L : List (List Spec.Bytes)} (ht : t = max b 13) (hb : b ≤ 32)
    (hbase : base.length = 2 ^ (b - 13))
    (hL : L = (List.range (t - 13 + 1)).map (levelAbove π P 13 0 base) ++
      (List.range (32 - t)).map fun i =>
        [spineNode π P S t ((levelAbove π P 13 0 base (t - 13)).getD 0 []) (i + 1)])
    (z : ℕ) (hz : 13 ≤ z) (hz' : z < 32) :
    L.getD (z + 1 - 13) [] = (List.range (2 ^ (b - (z + 1)))).map fun j =>
      run π (Spec.treeNode P (z + 1) j (childrenAt π P S b z (L.getD (z - 13) []) j)) := by
  have hfull : ∀ k, k ≤ t - 13 → L.getD k [] = levelAbove π P 13 0 base k := by
    intro k hk
    rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [show k < t - 13 + 1 by omega]
  have hspine : ∀ i, i < 32 - t → L.getD (t - 13 + 1 + i) [] =
      [spineNode π P S t ((levelAbove π P 13 0 base (t - 13)).getD 0 []) (i + 1)] := by
    intro i hi
    rw [hL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [hi]
  by_cases hzb : z < b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hz
    have hhalf : 2 ^ (b - (13 + k + 1) + 1) / 2 = 2 ^ (b - (13 + k + 1)) := by
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    rw [show 13 + k + 1 - 13 = k + 1 by omega, show 13 + k - 13 = k by omega,
      hfull _ (by omega), hfull _ (by omega), levelAbove, parents, levelAbove_length, hbase,
      Nat.pow_div (by omega) (by norm_num), show b - 13 - k = b - (13 + k + 1) + 1 by omega,
      hhalf]
    simp [childrenAt, hzb]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ z by omega)
    rw [show t + i + 1 - 13 = t - 13 + 1 + i by omega, hspine _ (by omega),
      show b - (t + i + 1) = 0 by omega]
    have h0 : (L.getD (t + i - 13) []).getD 0 [] =
        spineNode π P S t ((levelAbove π P 13 0 base (t - 13)).getD 0 []) i := by
      cases i with
      | zero => rw [add_zero, hfull _ le_rfl]; rfl
      | succ i => rw [show t + (i + 1) - 13 = t - 13 + 1 + i by omega, hspine _ (by omega)]; rfl
    simp only [pow_zero, List.range_one, List.map_cons, List.map_nil, childrenAt, hzb, ite_false,
      h0]
    rfl

/-- From any nodes of level `13`, `from_cached_level` returns a tree that holds them and, above
them, the 19 levels that they hash to. -/
theorem from_cached_level_spec (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π)
    {W : Std.Usize} (hW : 1 ≤ W.val) (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize)
    (b : Std.U32) (cached : Level) (hb : b.val ≤ 32)
    (hc : cached.val.length = 2 ^ (b.val - 13)) :
    ∃ t, xmss.keygen.Tree.from_cached_level W P S b cached = ok t ∧
      t.log_lifetime = b ∧ t.upper.val.head? = some cached ∧ t.upper.val.length = 20 ∧
      ∀ z, 13 ≤ z → z < 32 → (levelsOf t.upper).getD (z + 1 - 13) [] =
        (List.range (2 ^ (b.val - (z + 1)))).map fun j =>
          run π (Spec.treeNode (bytes P.val) (z + 1) j
            (childrenAt π (bytes P.val) (bytes S.val) b.val z
              ((levelsOf t.upper).getD (z - 13) []) j)) := by
  apply exists_of_spec
  rw [xmss.keygen.Tree.from_cached_level]
  simp only [lift, bind_ok]
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  have h32 : xmss.LOG_LIFETIME.val = 32 := by rw [xmss.LOG_LIFETIME]; rfl
  have htv : (core.cmp.impls.OrdUsize.max (UScalar.cast .Usize b) xmss.keygen.CACHED_LEVEL).val =
      max b.val 13 := by simp [h13]
  generalize core.cmp.impls.OrdUsize.max (UScalar.cast .Usize b) xmss.keygen.CACHED_LEVEL = t at *
  have hsub : t.val - 13 = b.val - 13 := by omega
  have hpow : 2 ^ (b.val - 13) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := build_then_extend hm hs hn hW P S 0#u32 xmss.keygen.CACHED_LEVEL t xmss.LOG_LIFETIME
    cached (by omega) (by omega) (by omega) (by omega) (by rw [h13, hsub, hc])
    (by rw [h13, hsub]; simp; omega)
  have h' := exists_of_spec h
  obtain ⟨v, hv, hl, hh⟩ := h'
  obtain ⟨u, hu, hv'⟩ : ∃ u, xmss.keygen.build_merkle W P 0#u32 xmss.keygen.CACHED_LEVEL t cached =
      ok u ∧ xmss.keygen.extend_spine P S t xmss.LOG_LIFETIME u = ok v := by
    obtain ⟨u, hu, -⟩ := exists_of_spec (build_merkle_spec hm hW P 0#u32 xmss.keygen.CACHED_LEVEL t
      cached (by omega) (by omega) (by omega) (by rw [h13, hsub, hc])
      (by rw [h13, hsub]; simp; omega))
    exact ⟨u, hu, by simpa [hu] using hv⟩
  rw [hu, bind_ok, hv', bind_ok, spec_ok]
  refine ⟨rfl, hh, ?_, ?_⟩
  · have := congrArg List.length hl
    simp only [levelsOf, List.length_map, List.length_append, List.length_range] at this
    change v.val.length = 20
    omega
  · rw [h13, h32, show (0#u32).val = 0 from rfl] at hl
    exact tower_step htv hb (by simpa using hc) hl

/-! ### The bottom subtree -/

private theorem wots_leaves_step (hl : WotsLeaves π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (first : Std.U32)
    (out : Slice (Array Std.U8 20#usize)) (n : ℕ) (hn : out.val.length = n)
    (h : first.val + n ≤ 2 ^ 32) :
    xmss.fused.wots_leaves_fused W P S first out ⦃ out' =>
      digests out'.val = leavesFrom π (bytes P.val) (bytes S.val) first.val n ⦄ := by
  subst hn
  exact spec_of_exists (hl W P S first out hW h)

private theorem leavesFrom_length (first n : ℕ) : (leavesFrom π P S first n).length = n := by
  simp [leavesFrom]

/-- `wots_public_leaves` returns the one-time public keys from `first` on. -/
private theorem wots_public_leaves_spec (hl : WotsLeaves π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (S : Array Std.U8 32#usize) (first : Std.U32) (n : Std.Usize)
    (h : first.val + n.val ≤ 2 ^ 32) :
    xmss.keygen.wots_public_leaves W P S first n ⦃ v =>
      digests v.val = leavesFrom π (bytes P.val) (bytes S.val) first.val n.val ⦄ := by
  rw [xmss.keygen.wots_public_leaves]
  step with alloc.vec.from_elem_global_spec _ _ _ (clone_digest _) as ⟨ps, hps, hps'⟩
  simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (wots_leaves_step hl hW P S first _ n.val hps' h) ?_
  intro s hs
  simpa [alloc.vec.Vec.val] using hs

private theorem above_spec (leaf : Std.U32) :
    xmss.keygen.above leaf xmss.keygen.CACHED_LEVEL ⦃ i => i.val = leaf.val / 2 ^ 13 ⦄ := by
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  rw [xmss.keygen.above]
  simp only [lift, bind_ok]
  refine spec_bind (U64.ShiftRight_spec _ _ (by omega)) ?_
  rintro i ⟨hi, -⟩
  rw [spec_ok, UScalar.cast_val_eq, hi, h13, Nat.shiftRight_eq_div_pow,
    core.convert.num.FromU64U32.from_val_eq]
  apply Nat.mod_eq_of_lt
  have : leaf.val < 2 ^ 32 := by scalar_tac
  exact lt_of_le_of_lt (Nat.div_le_self _ _) this

theorem shl_13 {i : Std.U32} (h : i.val * 2 ^ 13 < 2 ^ 32) :
    (i <<< xmss.keygen.CACHED_LEVEL) ⦃ r => r.val = i.val * 2 ^ 13 ⦄ := by
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  refine spec_mono (U32.ShiftLeft_spec i _ (by omega)) ?_
  rintro r ⟨hr, -⟩
  rw [hr, h13, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  scalar_tac

/-- `subtree` rebuilds the levels that the specification gives to the leaves under `leaf`. -/
theorem subtree (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π) (hn : Node π) :
    Subtree π := by
  intro W P S b leaf hW hb hleaf
  apply exists_of_spec
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  have hleaf32 : leaf.val < 2 ^ 32 := by scalar_tac
  have hdm := Nat.div_mul_le_self leaf.val (2 ^ 13)
  rw [xmss.keygen.subtree]
  refine spec_bind (above_spec leaf) fun i hi => ?_
  refine spec_bind (shl_13 (by omega)) fun first hfirst => ?_
  rw [hi] at hfirst
  simp only [lift, bind_ok]
  have htv : (core.cmp.impls.OrdUsize.min (UScalar.cast .Usize b) xmss.keygen.CACHED_LEVEL).val =
      min b.val 13 := by simp [h13]
  generalize core.cmp.impls.OrdUsize.min (UScalar.cast .Usize b) xmss.keygen.CACHED_LEVEL = t at *
  have hpow : 2 ^ t.val ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hroom : first.val + 2 ^ t.val ≤ 2 ^ 32 := by omega
  refine spec_bind (shl_one (by omega) (small_usize (by omega))) fun n hn2 => ?_
  refine spec_bind (wots_public_leaves_spec hl hW P S first n (by omega)) fun base hbase => ?_
  have hlen : base.val.length = 2 ^ t.val := by
    rw [← digests_length, hbase, leavesFrom_length, hn2]
  have h := build_then_extend hm hs hn hW P S first 0#usize t xmss.keygen.CACHED_LEVEL base
    (by simp) (by omega) (by omega) (by simp; omega) (by simpa using hlen) (by simpa using hroom)
  refine spec_mono h ?_
  rintro v ⟨hv, -⟩
  rw [h13, hbase, hn2, show (0#usize).val = 0 from rfl, Nat.sub_zero, hfirst] at hv
  change levelsOf v = _
  rw [hv]
  split_ifs with hb13
  · rw [show t.val = 13 by omega, fullLevels, run_merkle]
    simp
  · have h0 : leaf.val / 2 ^ 13 = 0 := Nat.div_eq_of_lt
      (hleaf.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [show t.val = b.val by omega, h0, zero_mul, spineNodes_eq, realRoot, fullLevels, run_merkle,
      List.range_succ_eq_map (n := 13 - b.val)]
    simp [List.getD_eq_getElem?_getD, Function.comp_def]

private theorem take_setSlice {α : Type} {l s : List α} {n : ℕ} (hs : s.length = n)
    (hn : n ≤ l.length) :
    (l.setSlice! 0 s).take n = s := by
  subst hs
  simp [List.setSlice!, hn]

/-- The loop folds the first `count` nodes of `src` into the root of their tree. -/
private theorem fold_loop_spec (hm : MerkleNodes π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (first : Std.U32) (base : List Spec.Bytes)
    (hbase : base.length = 2 ^ 13) (hfirst : first.val + 2 ^ 13 ≤ 2 ^ 32) :
    ∀ (n k : ℕ) (iter : core.ops.range.RangeInclusive Std.Usize)
      (back : Slice (Array Std.U8 20#usize) → Slice (Array Std.U8 20#usize) →
        Slice (Array Std.U8 20#usize) × Slice (Array Std.U8 20#usize))
      (src dst : Slice (Array Std.U8 20#usize)) (count : Std.Usize),
      k + n = 13 → Remaining iter (k + 1) n → count.val = 2 ^ n →
      2 ^ n ≤ src.val.length → 2 ^ n ≤ 2 * dst.val.length →
      digests (src.val.take (2 ^ n)) = levelAbove π (bytes P.val) 0 first.val base k →
      xmss.keygen.fold_cached_subtree_loop W iter back P first src dst count ⦃ r =>
        digests (r.1.val.take 1) = levelAbove π (bytes P.val) 0 first.val base 13 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k iter back src dst count hk hi hcount hsrc hdst hd
    rw [xmss.keygen.fold_cached_subtree_loop]
    refine spec_bind (next_done hi) ?_
    rintro _ rfl
    obtain rfl : k = 13 := by omega
    simpa using hd
  | succ n ih =>
    intro k iter back src dst count hk hi hcount hsrc hdst hd
    rw [xmss.keygen.fold_cached_subtree_loop]
    refine spec_bind (next_step hi) ?_
    rintro ⟨_, iter'⟩ ⟨level, rfl, hlevel, hi'⟩
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpow : 2 ^ n ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [lift, bind_ok]
    step as ⟨pc, hpc⟩
    have hpc' : pc.val = 2 ^ n := by rw [hpc, hcount, hp]; simp
    step as ⟨fh, hfh⟩
    have hfh' : fh.val = first.val / 2 ^ (k + 1) := by rw [hfh, hlevel, Nat.shiftRight_eq_div_pow]
    have hle : first.val / 2 ^ (k + 1) ≤ first.val := Nat.div_le_self _ _
    step as ⟨s, hs, hs'⟩
    step as ⟨s1, ib, hs1, hs1', hib⟩
    rw [List.slice_zero_j, hcount] at hs
    refine spec_bind (merkle_nodes_step hm hW P _ fh k s s1 ?_ ?_ ?_) ?_
    · rw [cast_u32 (by omega)]; exact hlevel
    · change s.val.length = count.val at hs'
      change s1.val.length = pc.val at hs1'
      omega
    · change s1.val.length = pc.val at hs1'
      omega
    intro s2 hs2
    have hs2' : digests s2.val = levelAbove π (bytes P.val) 0 first.val base (k + 1) := by
      rw [hs2, hs, hd, hfh', levelAbove, zero_add]
    have hlen2 : s2.val.length = 2 ^ n := by
      rw [← digests_length, hs2', levelAbove_length, hbase, Nat.pow_div (by omega) (by norm_num)]
      congr 1; omega
    refine ih (k + 1) iter' _ (ib s2) src pc (by omega) hi' hpc' ?_ (by omega) ?_
    · rw [hib, List.length_setSlice!]; omega
    · rw [← hs2', hib]
      congr 1
      exact take_setSlice hlen2 (by omega)

private theorem fold_cached_subtree_spec (hm : MerkleNodes π) {W : Std.Usize} (hW : 1 ≤ W.val)
    (P : Array Std.U8 20#usize) (first : Std.U32) (nodes parents : Slice (Array Std.U8 20#usize))
    (hn : nodes.val.length = 2 ^ 13) (hp : parents.val.length = 2 ^ 12)
    (hfirst : first.val + 2 ^ 13 ≤ 2 ^ 32) :
    xmss.keygen.fold_cached_subtree W P first nodes parents ⦃ r =>
      bytes r.1.val =
        (levelAbove π (bytes P.val) 0 first.val (digests nodes.val) 13).getD 0 [] ⦄ := by
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  rw [xmss.keygen.fold_cached_subtree]
  step as ⟨iter, ha, hb, hc⟩
  refine spec_bind (fold_loop_spec hm hW P first (digests nodes.val) (by simpa using hn) hfirst
    13 0 iter _ nodes parents _ rfl ?_ (by simpa using hn) (by omega) (by omega) ?_) ?_
  · exact ⟨hc, by rw [ha]; rfl, by rw [hb, h13]⟩
  · rw [← hn, List.take_length]; rfl
  rintro ⟨src, back⟩ hr
  simp only at hr ⊢
  have hlen : 0 < src.val.length := by
    have := congrArg List.length hr
    rw [levelAbove_length, digests_length, digests_length, hn, List.length_take] at this
    norm_num at this
    omega
  step as ⟨a, h⟩
  obtain ⟨n1, n2⟩ := back
  change ok (a, n1, n2) ⦃ _ ⦄
  rw [spec_ok, ← hr, h]
  simp [digests, List.getD_eq_getElem?_getD, hlen]

/-- `cached_subtree_root` returns the specification's node of level `13`. -/
theorem cachedSubtreeRoot (hl : WotsLeaves π) (hm : MerkleNodes π) (hs : Surrogate π)
    (hn : Node π) : CachedSubtreeRoot π := by
  intro W P S b first hW hb hfirst hdvd
  have h13 : xmss.keygen.CACHED_LEVEL.val = 13 := by rw [xmss.keygen.CACHED_LEVEL]; rfl
  apply exists_of_spec
  rw [xmss.keygen.cached_subtree_root]
  simp only [lift, bind_ok]
  have hlt : UScalar.cast .Usize b < xmss.keygen.CACHED_LEVEL ↔ b.val < 13 := by
    rw [UScalar.lt_equiv, h13]; simp
  by_cases hb13 : b.val < 13
  · rw [ite_eq_left (hlt.2 hb13), ite_eq_right (by omega)]
    refine spec_bind (spec_of_exists (subtree hl hm hs hn W P S b first hW hb hfirst))
      fun v hv => ?_
    rw [ite_eq_right (by omega)] at hv
    have hlen := congrArg List.length hv
    simp only [List.length_map, List.length_append, fullLevels_length, spineNodes_eq,
      List.length_drop, List.length_range] at hlen
    have hg := congrArg (fun l => (l.getD 13 []).getD 0 []) hv
    have hlen13 := congrArg (fun l => (l.getD 13 []).length) hv
    simp only [List.getD_eq_getElem?_getD] at hg hlen13
    rw [List.getElem?_append_right (by rw [fullLevels_length]; omega), fullLevels_length]
      at hg hlen13
    simp only [alloc.vec.Vec.index_slice_index]
    step as ⟨v1, hv1⟩
    simp only [h13] at hv1
    have e2 : 12 - b.val + 1 = 13 - b.val := by omega
    have hl13 : 13 < v.val.length := by omega
    have hv1len : v1.val.length = 1 := by
      simpa [hl13, ← hv1, spineNodes_eq, e2] using hlen13
    step as ⟨a, ha⟩
    simpa [hl13, ← hv1, spineNodes_eq, e2, digests, hv1len, ← ha,
      List.getD_eq_getElem?_getD] using hg
  · rw [ite_eq_right (mt hlt.1 hb13), ite_eq_left (by omega)]
    have hroom : first.val + 2 ^ 13 ≤ 2 ^ 32 := by
      have : first.val < 2 ^ 32 := by scalar_tac
      omega
    refine spec_bind (shl_one (by omega) (by rw [h13]; exact small_usize (by norm_num)))
      fun n hn2 => ?_
    rw [h13] at hn2
    step with alloc.vec.from_elem_global_spec _ _ _ (clone_digest _) as ⟨nodes, hn0, hnodes⟩
    step as ⟨m, hm2⟩
    step with alloc.vec.from_elem_global_spec _ _ _ (clone_digest _) as ⟨ps, hp0, hps⟩
    simp only [alloc.vec.Vec.deref_mut]
    refine spec_bind (wots_leaves_step hl hW P S first _ (2 ^ 13) (hnodes.trans hn2) hroom)
      fun s hs1 => ?_
    have hslen : s.val.length = 2 ^ 13 := by rw [← digests_length, hs1, leavesFrom_length]
    refine spec_bind (fold_cached_subtree_spec hm hW P first s ps.slice hslen ?_ hroom) ?_
    · exact hps.trans (by rw [hm2, hn2]; norm_num)
    rintro ⟨a, r1, r2⟩ ha
    change ok a ⦃ _ ⦄
    rw [fullLevels, run_merkle, ← hs1]
    simpa [List.getD_eq_getElem?_getD] using ha

end EthXmssKeygen

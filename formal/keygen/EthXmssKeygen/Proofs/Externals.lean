module

public import EthXmssKeygen.Proofs.Basic

/-!
# The models of the standard library functions

What each model of `Code/FunsExternal.lean` returns, as facts on lists.
-/

public section

open Aeneas Aeneas.Std Result WP eth_xmss_vrf

namespace EthXmssKeygen

/-- `borrow` views an array as a slice. -/
@[step]
theorem borrow_spec {T : Type _} {N : Std.Usize} (a : Array T N) :
    Array.Insts.CoreBorrowBorrowSlice.borrow a ⦃ s => s.val = a.val ⦄ := by
  simp [Array.Insts.CoreBorrowBorrowSlice.borrow]

/-- `start` reads the first bound of a range. -/
@[step]
theorem rangeInclusive_start_spec {Idx : Type _} (r : core.ops.range.RangeInclusive Idx) :
    core.ops.range.RangeInclusive.start r ⦃ i => i = r.start ⦄ := by
  simp [core.ops.range.RangeInclusive.start]

/-- `end` reads the last bound of a range. -/
@[step]
theorem rangeInclusive_end_spec {Idx : Type _} (r : core.ops.range.RangeInclusive Idx) :
    core.ops.range.RangeInclusive.end r ⦃ i => i = r.«end» ⦄ := by
  simp [core.ops.range.RangeInclusive.end]

/-- `last` returns the last element, if there is one. -/
@[step]
theorem last_spec {T : Type _} (s : Slice T) :
    core.slice.Slice.last s ⦃ o => o = s.val.getLast? ⦄ := by
  simp [core.slice.Slice.last]

/-- `?` continues with the value of an option, or leaves the function. -/
@[step]
theorem branch_spec {T : Type _} (o : Option T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch o ⦃ r =>
      r = match o with
        | none => .Break none
        | some x => .Continue x ⦄ := by
  cases o <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- A function that `?` leaves returns `None`. -/
@[step]
theorem from_residual_spec (T : Type _) (o : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T o
      ⦃ r => r = none ⦄ := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- The number of trailing zeros of `2^b` is `b`. -/
@[step]
theorem trailing_zeros_spec (x : Std.U64) (b : ℕ) (hb : b ≤ 63) (hx : x.val = 2 ^ b) :
    core.num.U64.trailing_zeros x ⦃ r => r.val = b ⦄ := by
  have hbit (i : ℕ) : x.bv.getLsbD i = decide (b = i) := by
    have : x.bv.toNat = 2 ^ b := hx
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow]
  have hidx : (List.range 64).findIdx (fun i => x.bv.getLsbD i) = b := by
    rw [List.findIdx_eq (by simp; omega)]
    simp [hbit]
    omega
  simp only [core.num.U64.trailing_zeros, spec_ok, hidx]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt hb (by decide))

/-- `split_first_chunk` splits off the first `N` elements. -/
@[step]
theorem split_first_chunk_spec {T : Type _} (N : Std.Usize) (s : Slice T) :
    core.slice.Slice.split_first_chunk N s ⦃ o =>
      if N.val ≤ s.val.length then
        ∃ a rest, o = some (a, rest) ∧ a.val = s.val.take N.val ∧ rest.val = s.val.drop N.val
      else o = none ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  split
  · simp [Slice.drop, Array.make, *]
  · simp [*]

/-- The rows of `N` elements that a list of `n * N` elements holds. -/
@[expose] def rows {T : Type _} (N n : ℕ) (l : List T) : List (List T) :=
  (List.range n).map fun i => (l.drop (i * N)).take N

private theorem flatten_rows {T : Type _} (N n : ℕ) (l : List T) :
    (rows N n l).flatten = l.take (n * N) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows, List.range_succ, List.map_append, List.flatten_append, ← rows, ih, Nat.succ_mul,
      List.take_add]
    simp

private theorem chunk_val {T : Type _} (N : Std.Usize) (l : List T) (i : ℕ)
    (h : i * N.val + N.val ≤ l.length) :
    (model.chunk N l i h).val = (l.drop (i * N.val)).take N.val := by
  simp [model.chunk, Array.make]

/-- `as_chunks` cuts a slice into chunks of `N` elements and the shorter rest. -/
@[step]
theorem as_chunks_spec {T : Type _} (N : Std.Usize) (s : Slice T) (hN : N.val ≠ 0) :
    core.slice.Slice.as_chunks N s ⦃ (chunks : Slice (Array T N)) (rest : Slice T) =>
      chunks.val.length = s.val.length / N.val ∧
      chunks.val.map (·.val) = rows N.val (s.val.length / N.val) s.val ∧
      chunks.val.flatMap (·.val) = s.val.take (s.val.length / N.val * N.val) ∧
      rest.val = s.val.drop (s.val.length / N.val * N.val) ⦄ := by
  have hmap (n : ℕ) (h : ∀ i : Fin n, i.val * N.val + N.val ≤ s.val.length) :
      (List.ofFn fun i : Fin n => model.chunk N s.val i.val (h i)).map (·.val) =
        rows N.val n s.val := by
    apply List.ext_getElem <;> simp [rows, chunk_val]
  simp only [core.slice.Slice.as_chunks, hN, ite_false, spec_ok, uncurry'_pair, Slice.from_val]
  exact ⟨by simp, hmap _ _, by rw [List.flatMap_def, hmap, flatten_rows], trivial⟩

/-- `as_flattened` puts the rows one after the other. -/
@[step]
theorem as_flattened_spec {T : Type _} {N : Std.Usize} (s : Slice (Array T N))
    (h : s.val.length * N.val ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ t =>
      t.val = s.val.flatMap (·.val) ∧ t.val.length = s.val.length * N.val ⦄ := by
  have h' : (s.val.flatMap (·.val)).length ≤ Usize.max := by rwa [length_flatMap_val]
  rw [core.slice.SliceArray.as_flattened, dite_eq_left h', spec_ok, Slice.from_val]
  exact ⟨rfl, length_flatMap_val _⟩

/-- `as_flattened_mut` gives the rows one after the other, and cuts what is written back into
rows. -/
@[step]
theorem as_flattened_mut_spec {T : Type _} {N : Std.Usize} (s : Slice (Array T N))
    (h : s.val.length * N.val ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s
      ⦃ (t : Slice T) (back : Slice T → Slice (Array T N)) =>
        t.val = s.val.flatMap (·.val) ∧ t.val.length = s.val.length * N.val ∧
        ∀ u : Slice T, u.val.length = s.val.length * N.val →
          (back u).val.length = s.val.length ∧
          (back u).val.map (·.val) = rows N.val s.val.length u.val ∧
          (back u).val.flatMap (·.val) = u.val ⦄ := by
  have h' : (s.val.flatMap (·.val)).length ≤ Usize.max := by rwa [length_flatMap_val]
  rw [core.slice.SliceArray.as_flattened_mut, dite_eq_left h', spec_ok, uncurry'_pair,
    Slice.from_val]
  refine ⟨rfl, length_flatMap_val _, fun u hu => ?_⟩
  have hmap (h : ∀ i : Fin s.val.length, i.val * N.val + N.val ≤ u.val.length) :
      (List.ofFn fun i : Fin s.val.length => model.chunk N u.val i.val (h i)).map (·.val) =
        rows N.val s.val.length u.val := by
    apply List.ext_getElem <;> simp [rows, chunk_val]
  simp only [hu, dite_eq_left, Slice.from_val]
  exact ⟨by simp, hmap _, by rw [List.flatMap_def, hmap, flatten_rows, ← hu, List.take_length]⟩

private theorem extend_from_slice_u8 (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧
      r.val = v.val ++ s.val := by
  obtain ⟨l, hl, hl'⟩ := exists_of_spec
    (List.clone_spec (clone := core.clone.CloneU8.clone) (l := s.val) (by intros; rfl))
  change _ = ok l at hl
  refine ⟨alloc.vec.Vec.from (v.val ++ l.val) (by rw [List.length_append, l.property]; exact h),
    ?_, ?_⟩
  · have h' : v.length + s.length ≤ Usize.max := h
    rw [alloc.vec.Vec.extend_from_slice, dite_eq_left h', hl, bind_tc_ok]
  · simp [hl'.1]

private theorem foldlM_extend {N : Std.Usize} (l : List (Array Std.U8 N))
    (v : alloc.vec.Vec Std.U8) (h : v.val.length + l.length * N.val ≤ Usize.max) :
    ∃ r, l.foldlM (fun (acc : alloc.vec.Vec Std.U8) a => do
        let b ← (Array.Insts.CoreBorrowBorrowSlice Std.U8 N).borrow a
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 acc b) v = ok r ∧
      r.val = v.val ++ l.flatMap (·.val) := by
  induction l generalizing v with
  | nil => exact ⟨v, rfl, by simp⟩
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul] at h
    obtain ⟨w, hw, hw'⟩ := extend_from_slice_u8 v a.to_slice (by simp; omega)
    obtain ⟨r, hr, hr'⟩ := ih w (by simp [hw']; omega)
    refine ⟨r, ?_, by simp [hr', hw']⟩
    simpa [List.foldlM_cons, Array.Insts.CoreBorrowBorrowSlice.borrow, hw] using hr

/-- `concat` of byte arrays puts them one after the other in a vector. -/
@[step]
theorem concat_spec {N : Std.Usize} (s : Slice (Array Std.U8 N))
    (h : s.val.length * N.val ≤ Usize.max) :
    alloc.slice.Slice.concat (Slice.Insts.AllocSliceConcatTVec core.clone.CloneU8
      (Array.Insts.CoreBorrowBorrowSlice Std.U8 N)) s ⦃ v => v.val = s.val.flatMap (·.val) ⦄ := by
  obtain ⟨r, hr, hr'⟩ := foldlM_extend s.val (alloc.vec.Vec.new Std.U8) (by simpa using h)
  simp only [alloc.slice.Slice.concat, Slice.Insts.AllocSliceConcatTVec.concat]
  rw [hr]
  simpa using hr'

private theorem extendLoop_spec {T : Type _} (s : Slice T) (n i : ℕ) (v : alloc.vec.Vec T)
    (hn : n = s.val.length - i) (h : v.val.length + n ≤ Usize.max) :
    ∃ r, model.extendLoop core.slice.iter.IteratorSliceIter.next v ⟨s, i⟩ = ok r ∧
      r.val = v.val ++ s.val.drop i := by
  induction n generalizing i v with
  | zero =>
    refine ⟨v, ?_, by rw [List.drop_eq_nil_of_le (by omega), List.append_nil]⟩
    have hi : ¬ i < s.val.length := by omega
    rw [model.extendLoop]
    simp [core.slice.iter.IteratorSliceIter.next, hi]
  | succ n ih =>
    have hi : i < s.val.length := by omega
    obtain ⟨w, hw, hw'⟩ := exists_of_spec
      (alloc.vec.Vec.push_spec v s.val[i] (by omega))
    obtain ⟨r, hr, hr'⟩ := ih (i + 1) w (by omega) (by simp [hw']; omega)
    refine ⟨r, ?_, ?_⟩
    · have hnext : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ =
          ok (some s.val[i], ⟨s, i + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, hi]
        rfl
      rw [model.extendLoop, hnext, bind_ok]
      change Std.bind (alloc.vec.Vec.push v s.val[i]) _ = _
      rw [hw, bind_ok, hr]
    · rw [hr', hw', List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]

/-- `extend` by a slice appends its elements. -/
@[step]
theorem extend_spec {T : Type _} (A : Type _) (copyInst : core.marker.Copy T)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend A copyInst
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter T) v s
      ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨r, hr, hr'⟩ := extendLoop_spec s s.val.length 0 v (by simp) h
  simp only [alloc.vec.Vec.Insts.CoreIterTraitsCollectExtendSharedAT.extend,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [bind_ok, hr]
  simpa using hr'

end EthXmssKeygen

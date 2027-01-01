module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Shared facts

Specifications as equations, and the entries of arrays, of digests and of Keccak states.
-/

public section

open Aeneas Aeneas.Std Result WP
open leanXMSS

namespace EthXmssKeygen

/-- A computation that meets a specification returns a value that meets it. -/
theorem exists_of_spec {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m <;> simp_all

/-- A computation that returns a value that meets a specification meets it. -/
theorem spec_of_exists {α : Type _} {m : Result α} {p : α → Prop} (h : ∃ x, m = ok x ∧ p x) :
    m ⦃ x => p x ⦄ := by
  obtain ⟨x, rfl, hx⟩ := h; simpa

/-- The entries of an array after a write. -/
theorem set_get {α : Type} [Inhabited α] {n : Std.Usize} (v : Array α n) (i : Std.Usize) (x : α)
    (j : ℕ) (h : i.val < n.val) :
    (v.set i x).val[j]! = if j = i.val then x else v.val[j]! := by
  rw [Array.set_val_eq]
  split
  · subst j; simp [h]
  · rename_i e; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

/-- Arrays of `N` elements, one after the other, hold `N` elements each. -/
theorem length_flatMap_val {T : Type _} {N : Std.Usize} (l : List (Array T N)) :
    (l.flatMap (·.val)).length = l.length * N.val := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons]
    ring

/-- The bytes of digests, one after the other. -/
theorem digests_flatten (l : List (Array Std.U8 20#usize)) :
    (digests l).flatten = bytes (l.flatMap (·.val)) := by
  simp [bytes, digests, List.flatMap, List.map_flatten]
  rfl

/-- A lane of a state given lane by lane. -/
theorem lane_ofFn (f : Fin 25 → UInt64) (i : ℕ) :
    Keccak.lane (Vector.ofFn f) i = if h : i < 25 then f ⟨i, h⟩ else 0 := by
  unfold Keccak.lane
  split <;> rename_i h <;> simp [Array.getD, h]

/-- A lane of the state that Rust lanes hold. -/
theorem lane_lanes (a : Array Std.U64 25#usize) (i : ℕ) (hi : i < 25) :
    Keccak.lane (lanes a) i = UInt64.ofBitVec (a.val[i]!).bv := by
  simp [Keccak.lane, lanes, hi]

end EthXmssKeygen

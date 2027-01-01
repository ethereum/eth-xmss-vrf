module

public import EthXmssKeygen.Proofs.WotsLeavesSpec

/-!
# The operations of the fused kernel

What each primitive step of the extracted kernel returns, as equations on values in range.
-/

@[expose] public section

open Aeneas Aeneas.Std Result eth_xmss_vrf
open leanXMSS

namespace EthXmssKeygen.Wots

/-- The Rust array of 25 lanes. -/
abbrev St := Array Std.U64 25#usize

/-- The Rust array with one entry a lane of a batch. -/
abbrev Regs := Array Std.U64 8#usize

theorem index_eq {α : Type} [Inhabited α] {n : Std.Usize} (v : Array α n) (i : Std.Usize)
    (h : i.val < n.val) : v.index_usize i = ok (v.val[i.val]!) := by
  have h' : i.val < v.val.length := by simpa using h
  obtain ⟨x, e, hx⟩ := exists_of_spec (Array.index_usize_spec v i (by simpa using h))
  rw [e, hx, getElem!_pos v.val i.val h']

theorem update_eq {α : Type} {n : Std.Usize} (v : Array α n) (i : Std.Usize) (x : α)
    (h : i.val < n.val) : v.update i x = ok (v.set i x) := by
  obtain ⟨y, e, hy⟩ := exists_of_spec (Array.update_spec v i x (by simpa using h))
  rw [e, hy]

theorem index_mut_eq {α : Type} [Inhabited α] {n : Std.Usize} (v : Array α n) (i : Std.Usize)
    (h : i.val < n.val) : v.index_mut_usize i = ok (v.val[i.val]!, v.set i) := by
  simp [Array.index_mut_usize, index_eq v i h]

/-- A range that is not empty yields its start. -/
theorem next_some (i e : Std.Usize) (h : i.val < e.val) :
    ∃ i' : Std.Usize, i'.val = i.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ =
        ok (some i, ⟨i', e⟩) := by
  obtain ⟨⟨o, ⟨i', e'⟩⟩, heq, h1, h2, h3⟩ :=
    exists_of_spec (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i, e⟩ h)
  simp only at h1 h2 h3
  subst h1 h3
  exact ⟨i', h2, heq⟩

theorem next_none (i e : Std.Usize) (h : ¬ i.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i, e⟩ = ok (none, ⟨i, e⟩) := by
  obtain ⟨⟨o, r⟩, heq, h1, h2⟩ :=
    exists_of_spec (core.iter.range.IteratorRange.next_Usize_none_spec ⟨i, e⟩ (by simpa using h))
  subst h1 h2
  exact heq

/-- A loop over a range keeps an invariant on its index and its state. -/
theorem range_loop {ty : UScalarTy} {α β : Type}
    (F : core.ops.range.Range (UScalar ty) → α → Result β) (b : UScalar ty)
    (P : ℕ → α → Prop) (Q : β → Prop)
    (hend : ∀ i x, ¬ i.val < b.val → P b.val x → ∃ y, F ⟨i, b⟩ x = ok y ∧ Q y)
    (hstep : ∀ i x, i.val < b.val → P i.val x →
      ∃ x', P (i.val + 1) x' ∧ ∃ i', i'.val = i.val + 1 ∧ F ⟨i, b⟩ x = F ⟨i', b⟩ x')
    (i : UScalar ty) (x : α) (hi : i.val ≤ b.val) (h : P i.val x) :
    ∃ y, F ⟨i, b⟩ x = ok y ∧ Q y := by
  generalize hk : b.val - i.val = k
  induction k generalizing i x with
  | zero =>
    have e : i.val = b.val := by omega
    exact hend i x (by omega) (e ▸ h)
  | succ k ih =>
    obtain ⟨x', hx', i', hi', e⟩ := hstep i x (by omega) h
    rw [e]
    exact ih i' x' (by omega) (hi' ▸ hx') (by omega)

/-- The entries below `j` of an array are those of `g`, and the others those of `d`. -/
def Filled {α : Type} [Inhabited α] {n : Std.Usize} (g : ℕ → α) (d : Array α n) (j : ℕ)
    (r : Array α n) : Prop :=
  ∀ l, r.val[l]! = if l < j then g l else d.val[l]!

theorem filled_zero {α : Type} [Inhabited α] {n : Std.Usize} (g : ℕ → α) (d : Array α n) :
    Filled g d 0 d := fun l => by simp

theorem Filled.set {α : Type} [Inhabited α] {n : Std.Usize} {g : ℕ → α} {d r : Array α n}
    {i : Std.Usize} (h : Filled g d i.val r) (hi : i.val < n.val) {v : α} (hv : v = g i.val) :
    Filled g d (i.val + 1) (r.set i v) := by
  intro l
  rw [set_get _ _ _ _ hi, h l]
  grind

theorem index8 (v : Regs) (i : Std.Usize) (h : i.val < 8) : v.index_usize i = ok (v.val[i.val]!) :=
  index_eq v i h

theorem index25 (v : St) (i : Std.Usize) (h : i.val < 25) : v.index_usize i = ok (v.val[i.val]!) :=
  index_eq v i h

theorem update8 (v : Regs) (i : Std.Usize) (x : Std.U64) (h : i.val < 8) :
    v.update i x = ok (v.set i x) := update_eq v i x h

theorem update25 (v : St) (i : Std.Usize) (x : Std.U64) (h : i.val < 25) :
    v.update i x = ok (v.set i x) := update_eq v i x h

theorem add_eq (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) :
    ∃ z : Std.Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  exists_of_spec (Usize.add_spec h)

theorem rateLanes_eq : keccak.simd.RATE_LANES = ok 17#usize := by
  obtain ⟨z, e, hz⟩ := exists_of_spec (Usize.div_spec 136#usize (y := 8#usize) (by simp))
  simp only [global_simps]
  rw [e]; congr 1; apply UScalar.eq_of_val_eq; simp [hz]

theorem v_eq : xmss.V = ok 80#usize := by
  obtain ⟨y, e', hy⟩ := exists_of_spec (Usize.mul_spec (x := 8#usize) (y := 20#usize)
    (by scalar_tac))
  obtain ⟨z, e, hz⟩ := exists_of_spec (Usize.div_spec y (y := 2#usize) (by simp))
  simp only [global_simps]
  rw [e', bind_ok, e]; congr 1; apply UScalar.eq_of_val_eq; simp [hz, hy]

theorem chainLen_eq : xmss.CHAIN_LEN = ok 4#usize := by
  simp only [global_simps]
  obtain ⟨z, e, hz, _⟩ := exists_of_spec (Usize.ShiftLeft_spec 1#usize 2#usize
    (by rcases System.Platform.numBits_eq with h | h <;> simp [h]))
  rw [e]; congr 1; apply UScalar.eq_of_val_eq; rw [hz]
  exact Nat.mod_eq_of_lt (by simp; scalar_tac)

/-! ### Words as numbers -/

/-- A right shift. -/
def shr (x : Std.U64) (k : ℕ) : Std.U64 := ⟨x.bv >>> k⟩

/-- A left shift. -/
def shl (x : Std.U64) (k : ℕ) : Std.U64 := ⟨x.bv <<< k⟩

theorem shr_val (x : Std.U64) (k : ℕ) : (shr x k).val = x.val / 2 ^ k := by
  change (x.bv >>> k).toNat = x.bv.toNat / 2 ^ k
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shl_val (x : Std.U64) (k : ℕ) : (shl x k).val = x.val * 2 ^ k % 2 ^ 64 := by
  change (x.bv <<< k).toNat = x.bv.toNat * 2 ^ k % 2 ^ 64
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shr_16 (x : Std.U64) : x >>> 16#i32 = ok (shr x 16) := rfl
theorem shr_32 (x : Std.U64) : x >>> 32#i32 = ok (shr x 32) := rfl
theorem shr_48 (x : Std.U64) : x >>> 48#i32 = ok (shr x 48) := rfl
theorem shl_8 (x : Std.U64) : x <<< 8#i32 = ok (shl x 8) := rfl
theorem shl_16 (x : Std.U64) : x <<< 16#i32 = ok (shl x 16) := rfl
theorem shl_32 (x : Std.U64) : x <<< 32#i32 = ok (shl x 32) := rfl
theorem shl_40 (x : Std.U64) : x <<< 40#i32 = ok (shl x 40) := rfl
theorem shl_48 (x : Std.U64) : x <<< 48#i32 = ok (shl x 48) := rfl
theorem shl_56 (x : Std.U64) : x <<< 56#i32 = ok (shl x 56) := rfl

theorem or_val (x y : Std.U64) : (x ||| y).val = x.val ||| y.val := by
  simp

/-- A disjoint union of bits is a sum. -/
theorem or_add {a b k : ℕ} (h : a < 2 ^ k) (hb : b % 2 ^ k = 0) : a ||| b = a + b := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero hb
  rw [← or_shiftLeft_eq_add c h, Nat.shiftLeft_eq, mul_comm]

theorem mask_val (x : Std.U64) : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod x.val 32

/-- The two halves of a 20-byte value that starts inside a word. -/
theorem halves_val (a b : Std.U64) :
    (shr a 32 ||| shl b 32).val = a.val / 2 ^ 32 + 2 ^ 32 * (b.val % 2 ^ 32) := by
  have h : a.val < 2 ^ 64 := a.hBounds
  rw [or_val, shr_val, shl_val, or_add (k := 32) (by omega) (by omega)]; omega

/-! ### Constants -/

theorem padLast_eq : keccak.simd.PAD_LAST_LANE = ok 9223372036854775808#u64 := by
  simp only [global_simps, lift, bind_ok, shl_56]
  rfl

theorem lane3Pk_eq : xmss.fused.ADRS_WOTS_PK_LANE3 = ok 1099511627776#u64 := by
  simp only [global_simps, lift, bind_ok, shl_40]
  rfl

theorem lane3Prf_eq : xmss.fused.ADRS_WOTS_PRF_LANE3 = ok 5497558138880#u64 := by
  simp only [global_simps, lift, bind_ok, shl_40]
  rfl

end EthXmssKeygen.Wots

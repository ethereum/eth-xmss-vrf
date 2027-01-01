module

public import EthXmssKeygen.Statements.Vocabulary

/-!
# Running the specification

How a run distributes over the monad's operations, and the value of each hash under Keccak-f[1600].
-/

public section

open Aeneas Aeneas.Std
open leanXMSS OracleComp OracleSpec

namespace EthXmssKeygen

variable {π : Oracle} {α β : Type}

@[simp] theorem run_pure (x : α) : run π (pure x) = x := by simp [run]

@[simp] theorem run_bind (c : Spec.Perm α) (f : α → Spec.Perm β) :
    run π (c >>= f) = run π (f (run π c)) := by simp [run]

@[simp] theorem run_map (f : α → β) (c : Spec.Perm α) : run π (f <$> c) = f (run π c) := by
  simp [run]

private theorem run_query (h : π.IsKeccak) (x : Model.KeccakState) :
    run π (Model.queryPermutation x) = Keccak.keccakF1600 x := by
  simp [run, Model.queryPermutation, h x]
  rfl

@[simp] theorem run_foldlM (f : α → β → Spec.Perm α) (init : α) (l : List β) :
    run π (l.foldlM f init) = l.foldl (fun a b => run π (f a b)) init := by
  induction l generalizing init with
  | nil => simp
  | cons b l ih => simp [List.foldlM, ih]

@[simp] theorem run_mapM (f : α → Spec.Perm β) (l : List α) :
    run π (l.mapM f) = l.map fun a => run π (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.mapM_cons, ih]

private theorem run_absorb (h : π.IsKeccak) (first : UInt8) (k : ℕ) (state : Model.KeccakState)
    (data : List UInt8) :
    run π (Keccak.absorbWith Model.queryPermutation first k state data) =
      Id.run (Keccak.absorbWith (fun s => pure (Keccak.keccakF1600 s)) first k state data) := by
  induction k generalizing state data with
  | zero => simp [Keccak.absorbWith, Keccak.absorbBlockWith, run_query h]
  | succ k ih => simp [Keccak.absorbWith, Keccak.absorbBlockWith, run_query h, ih]

private theorem run_squeeze (h : π.IsKeccak) (more : ℕ) (state : Model.KeccakState) :
    run π (Keccak.squeezeWith Model.queryPermutation more state) =
      Id.run (Keccak.squeezeWith (fun s => pure (Keccak.keccakF1600 s)) more state) := by
  induction more generalizing state with
  | zero => simp [Keccak.squeezeWith]
  | succ k ih => simp [Keccak.squeezeWith, run_query h, ih]

private theorem run_keccak256 (h : π.IsKeccak) (data : Spec.Bytes) :
    run π (Spec.keccak256 data) = Keccak.digestBytes (Keccak.keccak256 data) := by
  simp [Spec.keccak256, Keccak.keccak256, Keccak.keccak256With, run_absorb h]

theorem run_shake256 (h : π.IsKeccak) (data : Spec.Bytes) (n : ℕ) :
    run π (Spec.shake256 data n) = (Keccak.shake256 data n).toList := by
  simp [Spec.shake256, Keccak.shake256, Keccak.shake256With, run_absorb h, run_squeeze h]

theorem run_th (h : π.IsKeccak) (P a x : Spec.Bytes) :
    run π (Spec.th P a x) = (Keccak.digestBytes (Keccak.keccak256 (P ++ a ++ x))).take 20 := by
  simp [Spec.th, run_keccak256 h, Spec.N]

end EthXmssKeygen

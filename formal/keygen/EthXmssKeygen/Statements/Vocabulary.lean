module

public import EthXmssKeygen.Code.Funs
public import Scheme.Spec

/-!
# Vocabulary of the statements

The extracted Rust code works on machine integers, and the specification on `UInt8` and `UInt64`.

The functions below read a Rust value as the specification's value, and run the specification.

The specification asks an oracle for each permutation.

A statement that takes an oracle `π` is claimed only when `π` answers as Keccak-f.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace EthXmssKeygen

open leanXMSS (Spec.Bytes)

/-- The bytes of a Rust buffer. -/
def bytes (l : List Std.U8) : Spec.Bytes := l.map fun b => UInt8.ofBitVec b.bv

/-- The bytes of each digest of a Rust buffer of digests. -/
def digests (l : List (Array Std.U8 20#usize)) : List Spec.Bytes := l.map fun d => bytes d.val

/-- The Keccak state that 25 Rust lanes hold. -/
def lanes (a : Array Std.U64 25#usize) : leanXMSS.Model.KeccakState :=
  Vector.ofFn fun i => UInt64.ofBitVec (a.val[i.val]'(by simp)).bv

/-- An answer to each query of the specification: one value for each coin and each permutation. -/
abbrev Oracle := QueryImpl leanXMSS.Model.RandomPermutationOracles Id

/-- The forward permutation is Keccak-f[1600]. Nothing is assumed of the other queries. -/
def Oracle.IsKeccak (π : Oracle) : Prop :=
  ∀ x, π (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x

/-- The result of a computation of the specification under the answers `π`. -/
def run (π : Oracle) {α : Type} (c : leanXMSS.Spec.Perm α) : α := Id.run (simulateQ π c)

end EthXmssKeygen

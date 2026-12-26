module

public import Kraken.Mem

/-!
# Shared 64-bit data-memory model

Architecture-independent predicates on Kraken's byte-addressed 64-bit data memory (`Mem 64`),
shared by the x86-64 and AArch64 machine models (`EthXmss.Model.X64`, `EthXmss.Model.Arm`).
-/

namespace EthXmss.Model

@[expose] public section

/-- Every byte of data memory in `d` is still mapped in `d'`. -/
def Kept (d d' : Mem 64) : Prop :=
  ∀ p, (d.get? p).isSome → (d'.get? p).isSome

/-- The `n` bytes starting at `a` are mapped in `d`. -/
def Mapped (d : Mem 64) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome

/-- The `bs.length` bytes starting at `a` in `d` equal `bs`. -/
def BytesAt (d : Mem 64) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), d.get? (a + BitVec.ofNat 64 i) = some bs[i]

/-- Address `p` lies in the `n`-byte modular range starting at `a`. -/
def InRange (a : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  (p - a).toNat < n

/-- `d'` agrees with `d` at every address outside `R`. -/
def SameOutside (d d' : Mem 64) (R : BitVec 64 → Prop) : Prop :=
  ∀ p, ¬ R p → d'.get? p = d.get? p

/-- The `n` bytes from `a` do not wrap past `2^64`. -/
def NoWrap (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64

/-- The `n` bytes from `a` and the `n'` bytes from `a'` are disjoint (for non-wrapping ranges). -/
def Apart (a : BitVec 64) (n : Nat) (a' : BitVec 64) (n' : Nat) : Prop :=
  a.toNat + n ≤ a'.toNat ∨ a'.toNat + n' ≤ a.toNat

/-- Address `p` belongs to at least one `(base, len)` region in `areas`. -/
def ReadRegions (areas : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  ∃ a ∈ areas, ∃ i < a.2, p = a.1 + BitVec.ofNat 64 i

/-- Unmap every byte of `d` outside `areas`. -/
noncomputable def restrictMemory (d : Mem 64) (areas : List (BitVec 64 × Nat)) : Mem 64 := by
  classical
  exact d.filter fun p _ => decide (ReadRegions areas p)

end

end EthXmss.Model

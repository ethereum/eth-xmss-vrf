module

public import EthXmss.Model.Memory

/-!
# Lemmas for `restrictMemory` and `ReadRegions`
-/

namespace EthXmss.Model

public section

theorem restrictMemory_inside (d : Mem 64) {areas : List (BitVec 64 × Nat)}
    {a : BitVec 64} {n i : Nat} (ha : (a, n) ∈ areas) (hi : i < n) :
    (restrictMemory d areas).get? (a + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 i) := by
  classical
  have h : ReadRegions areas (a + BitVec.ofNat 64 i) := ⟨(a, n), ha, i, hi, rfl⟩
  simp only [restrictMemory, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_filter', h, decide_true]
  cases d[a + BitVec.ofNat 64 i]? <;> rfl

theorem restrictMemory_outside (d : Mem 64) {areas : List (BitVec 64 × Nat)}
    {p : BitVec 64} (hp : ¬ ReadRegions areas p) :
    (restrictMemory d areas).get? p = none := by
  classical
  simp [restrictMemory, Std.ExtHashMap.getElem?_filter', hp]

theorem BytesAt.restrict {d : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) {areas : List (BitVec 64 × Nat)}
    (ha : (a, bs.length) ∈ areas) : BytesAt (restrictMemory d areas) a bs := by
  intro i hi
  rw [restrictMemory_inside d ha hi]
  exact h i hi

theorem Mapped.restrict {d : Mem 64} {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) {areas : List (BitVec 64 × Nat)}
    (ha : (a, n) ∈ areas) : Mapped (restrictMemory d areas) a n := by
  intro i hi
  rw [restrictMemory_inside d ha hi]
  exact h i hi

end

end EthXmss.Model

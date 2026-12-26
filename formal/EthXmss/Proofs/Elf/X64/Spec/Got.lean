module

public import EthXmss.Proofs.Elf.X64.Spec.Mem

/-!
# Framing and transport lemmas for `GotAt`
-/

namespace EthXmss.Model.X64

public section

/-- A subset of the symbols needs only the corresponding loader assumptions. -/
theorem GotAt.symbols [Labels] {m : MachineData} {n : Nat}
    {areas : List (BitVec 64 × Nat)} {symbols symbols' : List Label}
    (h : GotAt m n areas symbols) (hs : symbols'.Sublist symbols) :
    GotAt m n areas symbols' :=
  ⟨fun l hl => h.1 l (hs.subset hl), h.2.sublist hs⟩

/-- Forgetting protected areas does not change the slot contents or stack separation. -/
theorem GotAt.areas [Labels] {m : MachineData} {n : Nat}
    {areas areas' : List (BitVec 64 × Nat)} {symbols : List Label}
    (h : GotAt m n areas symbols) (ha : ∀ a ∈ areas', a ∈ areas) :
    GotAt m n areas' symbols := by
  refine ⟨?_, h.2⟩
  intro l hl
  obtain ⟨hb, hn, hs, harea⟩ := h.1 l hl
  exact ⟨hb, hn, hs, fun a hmem => harea a (ha a hmem)⟩

/-- A callee's frame preserves all GOT bytes when none of its writes can reach a slot. -/
theorem GotAt.bytes_sameOutside [Labels] {m m' : MachineData} {n : Nat}
    {areas : List (BitVec 64 × Nat)} {symbols : List Label} {writes : BitVec 64 → Prop}
    (h : GotAt m n areas symbols) (hsame : SameOutside m.dmem m'.dmem writes)
    (hapart : ∀ l ∈ symbols, ∀ i < 8, ¬writes (gotAddr l + BitVec.ofNat 64 i)) :
    ∀ l ∈ symbols,
      BytesAt m'.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt) := by
  intro l hl i hi
  rw [hsame _ (hapart l hl i (by simpa only [Int.toBytes_length] using hi))]
  exact (h.1 l hl).1 i hi

/-- Moving to another state preserves the GOT when its bytes and protected geometry agree. -/
theorem GotAt.transport [Labels] {m m' : MachineData} {n n' : Nat}
    {areas areas' : List (BitVec 64 × Nat)} {symbols : List Label}
    (h : GotAt m n areas symbols)
    (hbytes : ∀ l ∈ symbols, ∀ i < 8,
      m'.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m.dmem.get? (gotAddr l + BitVec.ofNat 64 i))
    (hstack : ∀ l ∈ symbols,
      Apart (gotAddr l) 8 (rspOf m' - BitVec.ofNat 64 n') (n' + 8))
    (hareas : ∀ l ∈ symbols, ∀ a ∈ areas', Apart (gotAddr l) 8 a.1 a.2) :
    GotAt m' n' areas' symbols := by
  refine ⟨?_, h.2⟩
  intro l hl
  obtain ⟨hb, hn, _, _⟩ := h.1 l hl
  refine ⟨?_, hn, hstack l hl, hareas l hl⟩
  intro i hi
  rw [hbytes l hl i (by simpa only [Int.toBytes_length] using hi)]
  exact hb i hi

end

end EthXmss.Model.X64

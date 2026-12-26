module

public import EthXmss.Proofs.Elf.Arm.Basic

/-!
# Internal proof contracts of AArch64 `memcpy` and `memset`
-/

namespace EthXmss.Model.Arm

@[expose] public section

/-- The `n` bytes of `d` from `a` (`0` where unmapped). -/
def bytesOf (d : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0

/-- `memcpy`'s precondition. `dst` and `src` are disjoint (`Apart`), so the contract does not cover
`dst = src`, which the code handles too. -/
def MemcpyPre (m : MachineData) : Prop :=
  let d := m.regs.X0.toBitVec; let s := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  Mapped m.dmem d n ∧ Mapped m.dmem s n ∧ NoWrap d n ∧ NoWrap s n ∧ Apart d n s n

/-- `memcpy`'s postcondition. -/
def MemcpyPost (m m' : MachineData) : Prop :=
  let d := m.regs.X0.toBitVec; let s := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  m'.regs.X0 = m.regs.X0 ∧ BytesAt m'.dmem d (bytesOf m.dmem s n) ∧
    SameOutside m.dmem m'.dmem (InRange d n) ∧ Saved m m'

/-- `memset`'s precondition. -/
def MemsetPre (m : MachineData) : Prop :=
  Mapped m.dmem m.regs.X0.toBitVec m.regs.X2.toNat ∧ NoWrap m.regs.X0.toBitVec m.regs.X2.toNat

/-- `memset`'s postcondition. -/
def MemsetPost (m m' : MachineData) : Prop :=
  let d := m.regs.X0.toBitVec; let n := m.regs.X2.toNat
  m'.regs.X0 = m.regs.X0 ∧ BytesAt m'.dmem d (List.replicate n m.regs.X1.toUInt8) ∧
    SameOutside m.dmem m'.dmem (InRange d n) ∧ Saved m m'

end

end EthXmss.Model.Arm

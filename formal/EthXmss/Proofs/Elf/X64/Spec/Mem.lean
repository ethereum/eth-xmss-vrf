module

public import EthXmss.Proofs.Elf.X64.Basic

/-!
# Internal proof contracts of x86-64 `memcpy` and `memset`
-/

namespace EthXmss.Model.X64

@[expose] public section

/-- The `n` bytes of `d` from `a` (`0` where unmapped). -/
def bytesOf (d : DataMem) (a : BitVec 64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0

/-- `memcpy`'s precondition; the destination apart from the return address at RSP. `dst` and `src`
are disjoint (`Apart`), so the contract does not cover `dst = src`, which the code handles too. -/
def MemcpyPre (m : MachineData) : Prop :=
  let d := reg m .rdi; let s := reg m .rsi; let n := (reg m .rdx).toNat
  StackOk m 0 ∧ Mapped m.dmem d n ∧ Mapped m.dmem s n ∧ NoWrap d n ∧ NoWrap s n ∧
    Apart d n s n ∧ Apart d n (rspOf m) 8

/-- `memcpy`'s postcondition. -/
def MemcpyPost (m m' : MachineData) : Prop :=
  let d := reg m .rdi; let s := reg m .rsi; let n := (reg m .rdx).toNat
  reg m' .rax = d ∧ BytesAt m'.dmem d (bytesOf m.dmem s n) ∧
    SameOutside m.dmem m'.dmem (InRange d n) ∧ Saved m m'

/-- `memset`'s precondition; the destination apart from the return address at RSP. -/
def MemsetPre (m : MachineData) : Prop :=
  let d := reg m .rdi; let n := (reg m .rdx).toNat
  StackOk m 0 ∧ Mapped m.dmem d n ∧ NoWrap d n ∧ Apart d n (rspOf m) 8

/-- `memset`'s postcondition. -/
def MemsetPost (m m' : MachineData) : Prop :=
  let d := reg m .rdi; let n := (reg m .rdx).toNat
  reg m' .rax = d ∧ BytesAt m'.dmem d (List.replicate n (UInt8.ofNat (reg m .rsi).toNat)) ∧
    SameOutside m.dmem m'.dmem (InRange d n) ∧ Saved m m'

end

end EthXmss.Model.X64

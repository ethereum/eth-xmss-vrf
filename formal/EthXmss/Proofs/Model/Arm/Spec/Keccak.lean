module

public import EthXmss.Proofs.Elf.Arm.Spec.Mem
public import EthXmss.Proofs.Elf.Arm.Data
public import EthXmss.Asm.Arm.Rodata
public import EthXmss.Proofs.Model.Keccak.Hasher

/-!
# Shared Keccak-f[1600] contracts and stack budgets (AArch64)
-/

namespace EthXmss.Model.Arm

open EthXmss.Model

@[expose] public section

/-- Label of the Keccak round constants in `xmss-verify-aarch64.s`. -/
def roundConstantsLabel : String := EthXmss.Asm.Arm.Xmss.data1Label

/-- The round constants' bytes: the 24 constants, little-endian. -/
def rcBytes : List UInt8 := EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes

/-- The bytes rustc's assembly holds at the round constants' label. -/
def rcTable : List UInt8 := tableAt roundConstantsLabel EthXmss.Asm.Arm.Xmss.rodata

/-- The stack `keccak_f` uses. -/
def keccakFStack : Nat := 192

/-- The stack `Hasher::update` uses, `keccak_f`'s included. -/
def updateStack : Nat := 64 + keccakFStack

/-- The stack `Hasher::finalize` uses, `keccak_f`'s included. -/
def finalizeStack : Nat := 32 + keccakFStack

/-- The stack `keccak256::hash` uses, `update`'s included. -/
def hashStack : Nat := 384 + updateStack

/-- The `n` bytes below SP. -/
def stackBelow (m : MachineData) (n : Nat) : BitVec 64 := m.regs.SP.toBitVec - BitVec.ofNat 64 n

section
variable [Labels]

/-- The address of the round constants. -/
def rcAddr : BitVec 64 := (label roundConstantsLabel).toBitVec

/-- The round constants are at their label, apart from the `n` bytes below SP. -/
def RcAt (m : MachineData) (n : Nat) : Prop :=
  BytesAt m.dmem rcAddr rcBytes ∧ NoWrap rcAddr 192 ∧ Apart rcAddr 192 (stackBelow m n) n

/-- `keccak_f`'s precondition. -/
def KeccakFPre (m : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  StackOk m keccakFStack ∧ RcAt m keccakFStack ∧ Mapped m.dmem a 200 ∧ NoWrap a 200 ∧
    Apart a 200 (stackBelow m keccakFStack) keccakFStack ∧ Apart a 200 rcAddr 192

/-- `keccak_f`'s postcondition. -/
def KeccakFPost (m m' : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  BytesAt m'.dmem a (Keccak.keccakF (bytesOf m.dmem a 200)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange a 200 p ∨ InRange (stackBelow m keccakFStack)
      keccakFStack p) ∧ Saved m m'

/-- `Hasher::update`'s precondition. -/
def UpdatePre (m : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec; let d := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  0 < n ∧ StackOk m updateStack ∧ RcAt m updateStack ∧ (∃ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a) ∧
    Mapped m.dmem h 344 ∧ NoWrap h 344 ∧ Mapped m.dmem d n ∧ NoWrap d n ∧ Apart h 344 d n ∧
    Apart h 344 (stackBelow m updateStack) updateStack ∧ Apart d n (stackBelow m updateStack) updateStack ∧
    Apart h 344 rcAddr 192

/-- `Hasher::update`'s postcondition. -/
def UpdatePost (m m' : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec; let d := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  (∀ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a →
    Keccak.HasherHolds (bytesOf m'.dmem h 344) (a ++ bytesOf m.dmem d n)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange h 344 p ∨ InRange (stackBelow m updateStack)
      updateStack p) ∧ Saved m m'

/-- `Hasher::finalize`'s precondition. -/
def FinalizePre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let h := m.regs.X1.toBitVec
  StackOk m finalizeStack ∧ RcAt m finalizeStack ∧
    (∃ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a) ∧ Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
    Mapped m.dmem o 32 ∧ NoWrap o 32 ∧ Apart o 32 h 344 ∧
    Apart h 344 (stackBelow m finalizeStack) finalizeStack ∧
    Apart o 32 (stackBelow m finalizeStack) finalizeStack ∧ Apart o 32 rcAddr 192 ∧
    Apart h 344 rcAddr 192

/-- `Hasher::finalize`'s postcondition. -/
def FinalizePost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let h := m.regs.X1.toBitVec
  BytesAt m'.dmem o (Keccak.finalize (bytesOf m.dmem h 344)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 32 p ∨ InRange h 344 p ∨
      InRange (stackBelow m finalizeStack) finalizeStack p) ∧ Saved m m'

/-- `keccak256::hash(out, data)`'s precondition (fixed 124-byte input). -/
def HashPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let d := m.regs.X1.toBitVec
  StackOk m hashStack ∧ RcAt m hashStack ∧ Mapped m.dmem d 124 ∧ NoWrap d 124 ∧
    Mapped m.dmem o 32 ∧ NoWrap o 32 ∧ Apart d 124 (stackBelow m hashStack) hashStack ∧
    Apart o 32 (stackBelow m hashStack) hashStack ∧ Apart o 32 d 124 ∧
    Apart o 32 rcAddr 192

/-- `keccak256::hash(out, data)`'s postcondition (fixed 124-byte input). -/
def HashPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let d := m.regs.X1.toBitVec
  BytesAt m'.dmem o (Keccak.hashBytes (bytesOf m.dmem d 124)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 32 p ∨ InRange (stackBelow m hashStack)
      hashStack p) ∧ Saved m m'

end

end

end EthXmss.Model.Arm

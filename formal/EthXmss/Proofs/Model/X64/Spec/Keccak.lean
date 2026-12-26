module

public import EthXmss.Proofs.Elf.X64.Spec.Mem
public import EthXmss.Proofs.Elf.X64.Spec.Got
public import EthXmss.Proofs.Elf.X64.Data
public import EthXmss.Asm.X64.Rodata
public import EthXmss.Proofs.Model.Keccak.Hasher

/-!
# Shared Keccak-f[1600] contracts and stack budgets (x86-64)
-/

namespace EthXmss.Model.X64

open EthXmss.Model

@[expose] public section

/-- Label of the Keccak round constants in `xmss-verify-x86_64.s`. -/
def roundConstantsLabel : String := EthXmss.Asm.X64.Xmss.data1Label

/-- The round constants' bytes: the 24 constants, little-endian. -/
def rcBytes : List UInt8 := EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes

/-- The bytes rustc's assembly holds at the round constants' label. -/
def rcTable : List UInt8 := tableAt roundConstantsLabel EthXmss.Asm.X64.Xmss.rodata

/-- The stack `keccak_f` uses: 6 pushes (48) + 224-byte frame. -/
def keccakFStack : Nat := 272

/-- The stack `Hasher::update` uses: 7 pushes (56) + `keccak_f`'s return address (8) + stack (272). -/
def updateStack : Nat := 336

/-- The stack `Hasher::finalize` uses: 3 pushes (24) + `keccak_f`'s return address (8) + stack (272). -/
def finalizeStack : Nat := 304

/-- The stack `keccak256::hash` uses: 3 pushes (24) + 352-byte frame + `update`'s return address (8) + stack (336). -/
def hashStack : Nat := 720

/-- The `n` bytes below RSP. -/
def stackBelow (m : MachineData) (n : Nat) : BitVec 64 := rspOf m - BitVec.ofNat 64 n

section
variable [Labels]

/-- The address of the round constants. -/
def rcAddr : BitVec 64 := (label roundConstantsLabel).toBitVec

/-- The round constants are at their label, apart from the `n` bytes below RSP and the return
address at RSP. -/
def RcAt (m : MachineData) (n : Nat) : Prop :=
  BytesAt m.dmem rcAddr rcBytes ∧ NoWrap rcAddr 192 ∧ Apart rcAddr 192 (stackBelow m n) (n + 8)

/-- `keccak_f`'s precondition. -/
def KeccakFPre (m : MachineData) : Prop :=
  let a := reg m .rdi
  StackOk m keccakFStack ∧ RcAt m keccakFStack ∧ Mapped m.dmem a 200 ∧ NoWrap a 200 ∧
    Apart a 200 (stackBelow m keccakFStack) (keccakFStack + 8) ∧ Apart a 200 rcAddr 192

/-- `keccak_f`'s postcondition. -/
def KeccakFPost (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  BytesAt m'.dmem a (Keccak.keccakF (bytesOf m.dmem a 200)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange a 200 p ∨ InRange (stackBelow m keccakFStack)
      keccakFStack p) ∧ Saved m m'

/-- `Hasher::update`'s precondition (for non-empty input `n > 0` or arbitrary `n`). -/
def UpdatePre (m : MachineData) : Prop :=
  let h := reg m .rdi; let d := reg m .rsi; let n := (reg m .rdx).toNat
  0 < n ∧ StackOk m updateStack ∧ RcAt m updateStack ∧ (∃ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a) ∧
    Mapped m.dmem h 344 ∧ NoWrap h 344 ∧ Mapped m.dmem d n ∧ NoWrap d n ∧ Apart h 344 d n ∧
    Apart h 344 (stackBelow m updateStack) (updateStack + 8) ∧
    Apart d n (stackBelow m updateStack) (updateStack + 8) ∧ Apart h 344 rcAddr 192 ∧
    GotAt m updateStack [(h, 344)] ["memcpy"]

/-- `Hasher::update`'s postcondition. -/
def UpdatePost (m m' : MachineData) : Prop :=
  let h := reg m .rdi; let d := reg m .rsi; let n := (reg m .rdx).toNat
  (∀ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a →
    Keccak.HasherHolds (bytesOf m'.dmem h 344) (a ++ bytesOf m.dmem d n)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange h 344 p ∨ InRange (stackBelow m updateStack)
      updateStack p) ∧ Saved m m'

/-- `Hasher::finalize`'s precondition. -/
def FinalizePre (m : MachineData) : Prop :=
  let o := reg m .rdi; let h := reg m .rsi
  StackOk m finalizeStack ∧ RcAt m finalizeStack ∧
    (∃ a, Keccak.HasherHolds (bytesOf m.dmem h 344) a) ∧ Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
    Mapped m.dmem o 32 ∧ NoWrap o 32 ∧ Apart o 32 h 344 ∧
    Apart h 344 (stackBelow m finalizeStack) (finalizeStack + 8) ∧
    Apart o 32 (stackBelow m finalizeStack) (finalizeStack + 8) ∧ Apart o 32 rcAddr 192 ∧
    Apart h 344 rcAddr 192 ∧
    GotAt m finalizeStack [(o, 32), (h, 344)] ["memset"]

/-- `Hasher::finalize`'s postcondition. -/
def FinalizePost (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let h := reg m .rsi
  BytesAt m'.dmem o (Keccak.finalize (bytesOf m.dmem h 344)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 32 p ∨ InRange h 344 p ∨
      InRange (stackBelow m finalizeStack) finalizeStack p) ∧ Saved m m'

/-- `keccak256::hash(out, data)`'s precondition (fixed 124-byte input). -/
def HashPre (m : MachineData) : Prop :=
  let o := reg m .rdi; let d := reg m .rsi
  StackOk m hashStack ∧ RcAt m hashStack ∧ Mapped m.dmem d 124 ∧ NoWrap d 124 ∧
    Mapped m.dmem o 32 ∧ NoWrap o 32 ∧ Apart d 124 (stackBelow m hashStack) (hashStack + 8) ∧
    Apart o 32 (stackBelow m hashStack) (hashStack + 8) ∧ Apart o 32 d 124 ∧
    Apart o 32 rcAddr 192 ∧
    GotAt m hashStack [(o, 32)] ["memcpy", "memset"]

/-- `keccak256::hash(out, data)`'s postcondition (fixed 124-byte input). -/
def HashPost (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let d := reg m .rsi
  BytesAt m'.dmem o (Keccak.hashBytes (bytesOf m.dmem d 124)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 32 p ∨ InRange (stackBelow m hashStack)
      hashStack p) ∧ Saved m m'

end

end

end EthXmss.Model.X64

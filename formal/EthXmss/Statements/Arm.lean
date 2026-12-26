module

public import EthXmss.Spec.Schemes.LeanXmss
public import EthXmss.Statements.CAbi
public import EthXmss.Model.Arm
public import EthXmss.Asm.Arm.Memcmp
public import EthXmss.Asm.Arm.Memcpy
public import EthXmss.Asm.Arm.Memset
public import EthXmss.Asm.Arm.KeccakF
public import EthXmss.Asm.Arm.Update
public import EthXmss.Asm.Arm.Finalize
public import EthXmss.Asm.Arm.Hash
public import EthXmss.Asm.Arm.VerifyBytes
public import EthXmss.Asm.Arm.XmssVerify
public import EthXmss.Asm.Arm.Rodata

/-!
# End-theorem statements for the AArch64 rustc-compiled leanXMSS verifier

Statement-only module defining the correctness and confinement statements for the single C-ABI
entry point `xmss_verify` over `EthXmss.Model.Arm.Host`.
Proved in `EthXmss/Proofs/XmssAsm/Arm.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.Arm

open EthXmss.Model EthXmss.Model.Arm EthXmss.Protocol.KeccakHash XmssAsm.Statement
open EthXmss.Asm.Arm.Xmss

/-- Label of the 20-byte framed context `FRAME` (`0 | 18 | CONTEXT`) in `.rodata`. -/
abbrev framedContextLabel : String := EthXmss.Asm.Arm.Xmss.data0Label

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthXmss.Asm.Arm.Xmss.data1Label

/-- Full 20-byte framed context table in `.rodata`. -/
abbrev framedContextBytes : List UInt8 := tableAt framedContextLabel rodata

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev framedContextSize : Nat := framedContextBytes.length
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Stack bytes below entry SP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 3456

/-- Address of the framed context in `.rodata`. -/
abbrev framedContextAddr [Labels] : BitVec 64 := (label framedContextLabel).toBitVec

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label roundConstsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) stackSize

/-- All nine functions (`xmss_verify` and its eight callees) are placed in `Host.prog`. -/
structure CorePlaced [EthXmss.Model.Arm.Host] : Prop where
  verify      : ∃ k, Placed XmssVerify.code k
  verifyBytes : ∃ k, Placed VerifyBytes.code k
  memcmp      : ∃ k, Placed Memcmp.code k
  memcpy      : ∃ k, Placed Memcpy.code k
  memset      : ∃ k, Placed Memset.code k
  keccakF     : ∃ k, Placed KeccakF.code k
  update      : ∃ k, Placed Update.code k
  finalize    : ∃ k, Placed Finalize.code k
  hash        : ∃ k, Placed Hash.code k

/-- Common precondition for valid-length/non-null AArch64 `xmss_verify`. -/
def VerifyPre [Labels] (stackSize : Nat)
    (pkAddr msgAddr sigAddr : MachineData → BitVec 64)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) : Prop :=
  StackOk initState stackSize ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem framedContextAddr framedContextBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (pkAddr initState) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (msgAddr initState) msgBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (sigAddr initState) sigBytes.toList initState stackSize

/-- Allowed memory regions for a confined AArch64 verification run. -/
def verifyRegions [Labels] (stackSize : Nat)
    (pkAddr msgAddr sigAddr : MachineData → BitVec 64)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize),
    (pkAddr initState, pkSize), (msgAddr initState, msgSize), (sigAddr initState, sigSize),
    (roundConstsAddr, roundConstsSize), (framedContextAddr, framedContextSize) ]

/-- Postcondition for valid-length/non-null AArch64 `xmss_verify`:
returns to `X30`, sets `X0 = expectedRet`, modifies no memory outside the `stackSize`-byte stack
frame, and preserves AAPCS64 callee-saved registers and SP. -/
def VerifyPost (initState : MachineData) (stackSize : Nat)
    (expectedRet : UInt64) (finalState : MachineState) : Prop :=
  finalState.pc = retOf initState ∧
  finalState.data.regs.X0 = expectedRet ∧
  SameOutside initState.dmem finalState.data.dmem (InRange (stackBottom initState stackSize) stackSize) ∧
  Saved initState finalState.data

/-- Unmap every byte outside `allowedRegions` and run `entry` to a state satisfying `post`. -/
def RunConfined [EthXmss.Model.Arm.Host] (entry : Label) (initState : MachineData)
    (allowedRegions : List (BitVec 64 × Nat))
    (post : MachineData → MachineState → Prop) : Prop :=
  let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
  Eventually (step1 EthXmss.Model.Arm.Host.exe) (post confinedState) ⟨confinedState, label entry⟩

/-! ## Per-host conclusions (shared by assembly and linked-ELF statements) -/

/-- Invalid pointer/length rejection by AArch64 `xmss_verify`, confined to empty data memory. -/
def VerifyInvalidOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode →
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label XmssVerify.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `xmss_verify` on `Host`. -/
def VerifyInvalidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label XmssVerify.entryLabel⟩

/-- Memory-confined valid-argument execution of AArch64 `xmss_verify` on `Host`. -/
def VerifyValidConfinedOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    VerifyPre xmssStackSize
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes initState →
    RunConfined XmssVerify.entryLabel initState
      (verifyRegions xmssStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec) initState)
      (fun s => VerifyPost s xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))

/-- Full-memory valid-argument execution of AArch64 `xmss_verify` on `Host`. -/
def VerifyValidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    VerifyPre xmssStackSize
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes initState →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (VerifyPost initState xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))
      ⟨initState, label XmssVerify.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyInvalid : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed XmssVerify.code k) → VerifyInvalidOn

def VerifyInvalidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed XmssVerify.code k) → VerifyInvalidCorrectOn

def VerifyValidConfined : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyValidConfinedOn

def VerifyValidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyValidCorrectOn

end XmssAsm.Statement.Arm

end

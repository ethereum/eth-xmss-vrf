module

public import EthXmss.Spec.Schemes.LeanXmss
public import EthXmss.Statements.Sizes
public import EthXmss.Model.Arm
public import EthXmss.Asm.Arm.Rodata.Names
public import EthXmss.Asm.Arm.Code.Xmss
public import EthXmss.Asm.Arm.Code.Xmss.XmssVerify
public import EthXmss.Asm.Arm.Code.Xmss.XmssVerify.Names
public import EthXmss.Asm.Arm.Code.Common.Program
public import EthXmss.Asm.Arm.Code.Common.Memcpy
public import EthXmss.Asm.Arm.Code.Common.Memset
public import EthXmss.Asm.Arm.Code.Common.KeccakF
public import EthXmss.Asm.Arm.Code.Common.Update
public import EthXmss.Asm.Arm.Code.Common.Finalize
public import EthXmss.Asm.Arm.Code.Common.Hash
public import EthXmss.Asm.Arm.Wrapper.Code.XmssBool
public import EthXmss.Asm.Arm.Wrapper.Code.XmssChecked

/-!
# End-theorem statements for the AArch64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, the bindings wrapper statements
for `xmss_verify_bool` and `xmss_verify_checked`, and `Theorems` over `NativeRustcArm.Host`.
Proved in `EthXmss/Proofs/XmssAsm/Arm.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.Arm

open NativeRustc NativeRustcArm EthXmss.Protocol.KeccakHash XmssAsm.Statement

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcArm.roundConstantsLabel Common.rodata

abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Label of the framed context `FRAME` (`0 | 18 | CONTEXT`, 20 bytes) in rustc's AArch64 `.rodata`. -/
abbrev framedContextLabel : String := ".Lanon.810959939c50a2dc974efe8625271b19.0"

/-- Full 20-byte framed context table in `.rodata`. -/
abbrev framedContextTable : List UInt8 :=
  tableAt framedContextLabel Xmss.rodata

/-- First 16 bytes of the framed context copied from `.rodata` (the last 4 bytes are an immediate). -/
abbrev framedContextSize : Nat := 16
abbrev framedContextBytes : List UInt8 := framedContextTable.take framedContextSize

/-- Stack bytes below entry SP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 7200

/-- Stack bytes below entry SP used by the AArch64 wrappers. -/
abbrev wrapperStackSize : Nat := 16 + xmssStackSize

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcArm.roundConstantsLabel).toBitVec

/-- Address of the framed context in `.rodata`. -/
abbrev framedContextAddr [Labels] : BitVec 64 := (label framedContextLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) stackSize

/-- Return address (`X30`) lies outside every placed directive of `Fs`, ensuring `Eventually`
cannot stop at an instruction inside the called functions before they return. -/
def RetOutside [NativeRustcArm.Host] (m : MachineData) (Fs : List (List Directive)) : Prop :=
  ∀ F ∈ Fs, ∀ k, Placed F k → ∀ j < F.length, retOf m ≠ NativeRustcArm.Host.addrOf (k + j)

/-- The seven core functions executed by `xmss_verify`. -/
abbrev verifyCodes : List (List Directive) :=
  [Xmss.XmssVerify.code, Common.Memcpy.code, Common.Memset.code, Common.KeccakF.code,
    Common.Update.code, Common.Finalize.code, Common.Hash.code]

/-- All seven core functions (`xmss_verify` and its six callees) are placed in `Host.prog`. -/
structure CorePlaced [NativeRustcArm.Host] : Prop where
  verify   : ∃ k, Placed Xmss.XmssVerify.code k
  memcpy   : ∃ k, Placed Common.Memcpy.code k
  memset   : ∃ k, Placed Common.Memset.code k
  keccakF  : ∃ k, Placed Common.KeccakF.code k
  update   : ∃ k, Placed Common.Update.code k
  finalize : ∃ k, Placed Common.Finalize.code k
  hash     : ∃ k, Placed Common.Hash.code k

/-- Common precondition for AArch64 `xmss_verify`, `xmss_verify_bool`, and valid `xmss_verify_checked`. -/
def VerifyPre [NativeRustcArm.Host] (stackSize : Nat) (codes : List (List Directive))
    (pkAddr msgAddr sigAddr : MachineData → BitVec 64)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) : Prop :=
  RetOutside initState codes ∧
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

/-- Postcondition shared by AArch64 `xmss_verify`, `xmss_verify_bool`, and valid
`xmss_verify_checked`: returns to `X30`, sets `X0 = expectedRet`, modifies no memory outside the
`stackSize`-byte stack frame, and preserves AAPCS64 callee-saved registers and SP. -/
def VerifyPost (initState : MachineData) (stackSize : Nat)
    (expectedRet : UInt64) (finalState : MachineState) : Prop :=
  finalState.pc = retOf initState ∧
  finalState.data.regs.X0 = expectedRet ∧
  SameOutside initState.dmem finalState.data.dmem (InRange (stackBottom initState stackSize) stackSize) ∧
  Saved initState finalState.data

/-- Unmap every byte outside `allowedRegions` and run `entry` to a state satisfying `post`. -/
def RunConfined [NativeRustcArm.Host] (entry : Label) (initState : MachineData)
    (allowedRegions : List (BitVec 64 × Nat))
    (post : MachineData → MachineState → Prop) : Prop :=
  let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
  Eventually (step1 NativeRustcArm.Host.exe) (post confinedState) ⟨confinedState, label entry⟩

/-! ## Per-host conclusions (shared by assembly and linked-ELF statements) -/

/-- Full-memory correctness of AArch64 `xmss_verify` on `Host`. -/
def VerifyCorrectOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    VerifyPre xmssStackSize verifyCodes
      (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec)
      pkBytes msgBytes sigBytes initState →
    Eventually (step1 NativeRustcArm.Host.exe)
      (VerifyPost initState xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))
      ⟨initState, label NativeRustcArm.Xmss.XmssVerify.entryLabel⟩

/-- Memory-confined correctness of AArch64 `xmss_verify` on `Host`. -/
def VerifyConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    VerifyPre xmssStackSize verifyCodes
      (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec)
      pkBytes msgBytes sigBytes initState →
    RunConfined NativeRustcArm.Xmss.XmssVerify.entryLabel initState
      (verifyRegions xmssStackSize (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec) initState)
      (fun s => VerifyPost s xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))

/-- Full-memory correctness of AArch64 `xmss_verify_bool` on `Host`. -/
def WrapperBoolCorrectOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    VerifyPre wrapperStackSize (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes)
      (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec)
      pkBytes msgBytes sigBytes initState →
    Eventually (step1 NativeRustcArm.Host.exe)
      (VerifyPost initState wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))
      ⟨initState, label NativeRustcArm.Wrapper.XmssBool.entryLabel⟩

/-- Memory-confined correctness of AArch64 `xmss_verify_bool` on `Host`. -/
def WrapperBoolConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    VerifyPre wrapperStackSize (NativeRustcArm.Wrapper.XmssBool.code :: verifyCodes)
      (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec)
      pkBytes msgBytes sigBytes initState →
    RunConfined NativeRustcArm.Wrapper.XmssBool.entryLabel initState
      (verifyRegions wrapperStackSize (·.regs.X0.toBitVec) (·.regs.X1.toBitVec) (·.regs.X2.toBitVec) initState)
      (fun s => VerifyPost s wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))

/-- Invalid pointer/length rejection by AArch64 `xmss_verify_checked`, confined to empty data memory. -/
def WrapperCheckedInvalidOn [NativeRustcArm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    RetOutside initState [NativeRustcArm.Wrapper.XmssChecked.code] →
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode →
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedInvalidCorrectOn [NativeRustcArm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    RetOutside initState [NativeRustcArm.Wrapper.XmssChecked.code] →
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = some errCode →
    Eventually (step1 NativeRustcArm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-- Memory-confined valid execution of AArch64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedValidConfinedOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    VerifyPre wrapperStackSize (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes)
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes initState →
    RunConfined NativeRustcArm.Wrapper.XmssChecked.entryLabel initState
      (verifyRegions wrapperStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec) initState)
      (fun s => VerifyPost s wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))

/-- Full-memory valid execution of AArch64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedValidCorrectOn [NativeRustcArm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X2.toBitVec initState.regs.X3.toBitVec
      initState.regs.X4.toBitVec initState.regs.X5.toBitVec = none →
    VerifyPre wrapperStackSize (NativeRustcArm.Wrapper.XmssChecked.code :: verifyCodes)
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes initState →
    Eventually (step1 NativeRustcArm.Host.exe)
      (VerifyPost initState wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))
      ⟨initState, label NativeRustcArm.Wrapper.XmssChecked.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyCorrect : Prop :=
  ∀ [NativeRustcArm.Host], CorePlaced → VerifyCorrectOn

def VerifyConfined : Prop :=
  ∀ [NativeRustcArm.Host], CorePlaced → VerifyConfinedOn

def WrapperBoolConfined : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssBool.code k) → CorePlaced →
    WrapperBoolConfinedOn

def WrapperBoolCorrect : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssBool.code k) → CorePlaced →
    WrapperBoolCorrectOn

def WrapperCheckedInvalid : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssChecked.code k) →
    WrapperCheckedInvalidOn

def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssChecked.code k) →
    WrapperCheckedInvalidCorrectOn

def WrapperCheckedValidConfined : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssChecked.code k) → CorePlaced →
    WrapperCheckedValidConfinedOn

def WrapperCheckedValidCorrect : Prop :=
  ∀ [NativeRustcArm.Host], (∃ k, Placed NativeRustcArm.Wrapper.XmssChecked.code k) → CorePlaced →
    WrapperCheckedValidCorrectOn

/-- **The end theorems of the AArch64 leanXMSS machine-code verifier and bindings wrappers.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect

end XmssAsm.Statement.Arm

end

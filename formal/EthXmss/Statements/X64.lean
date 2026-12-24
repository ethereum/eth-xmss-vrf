module

public import EthXmss.Spec.Schemes.LeanXmss
public import EthXmss.Statements.Sizes
public import EthXmss.Model.X64
public import EthXmss.Asm.X64.Rodata.Names
public import EthXmss.Asm.X64.Code.Xmss
public import EthXmss.Asm.X64.Code.Xmss.XmssVerify
public import EthXmss.Asm.X64.Code.Xmss.XmssVerify.Names
public import EthXmss.Asm.X64.Code.Common.Program
public import EthXmss.Asm.X64.Code.Common.Memcpy
public import EthXmss.Asm.X64.Code.Common.Memset
public import EthXmss.Asm.X64.Code.Common.KeccakF
public import EthXmss.Asm.X64.Code.Common.Update
public import EthXmss.Asm.X64.Code.Common.Finalize
public import EthXmss.Asm.X64.Code.Common.Hash
public import EthXmss.Asm.X64.Wrapper.Code.XmssBool
public import EthXmss.Asm.X64.Wrapper.Code.XmssChecked

/-!
# End-theorem statements for the x86-64 rustc-compiled leanXMSS verifier

Statement-only module defining `VerifyCorrect`, `VerifyConfined`, the bindings wrapper statements
for `xmss_verify_bool` and `xmss_verify_checked`, and `Theorems` over Kraken's x86-64 `Host`.
Proved in `EthXmss/Proofs/XmssAsm/X64.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.X64

open NativeRustc NativeRustcX64 EthXmss.Protocol.KeccakHash XmssAsm.Statement

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 :=
  tableAt NativeRustcX64.roundConstantsLabel Common.rodata

abbrev roundConstsSize : Nat := roundConstsBytes.length
abbrev retAddrSize : Nat := 8
abbrev gotSlotSize : Nat := 8

/-- Stack bytes below entry RSP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 7328

/-- Stack bytes below entry RSP used by the x86-64 wrappers. -/
abbrev wrapperStackSize : Nat := 16 + xmssStackSize

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label NativeRustcX64.roundConstantsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame
and the 8-byte return address at RSP. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) (stackSize + retAddrSize)

/-- All seven core functions (`xmss_verify` and its six callees) are placed in `Host.prog`. -/
structure CorePlaced [Host] : Prop where
  verify   : ∃ k, Placed Xmss.XmssVerify.code k
  memcpy   : ∃ k, Placed Common.Memcpy.code k
  memset   : ∃ k, Placed Common.Memset.code k
  keccakF  : ∃ k, Placed Common.KeccakF.code k
  update   : ∃ k, Placed Common.Update.code k
  finalize : ∃ k, Placed Common.Finalize.code k
  hash     : ∃ k, Placed Common.Hash.code k

/-- Common precondition for `xmss_verify`, `xmss_verify_bool`, and valid `xmss_verify_checked`. -/
def VerifyPre [Labels] (stackSize : Nat) (pkReg msgReg sigReg : Reg64) (gotSyms : List Label)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64) : Prop :=
  StackOk initState stackSize ∧
  BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState pkReg) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState msgReg) msgBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState sigReg) sigBytes.toList initState stackSize ∧
  GotAt initState stackSize [] gotSyms

/-- Allowed memory regions for a confined verification run. -/
def verifyRegions [Labels] (stackSize : Nat) (pkReg msgReg sigReg : Reg64) (gotSyms : List Label)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize + retAddrSize),
    (reg initState pkReg, pkSize), (reg initState msgReg, msgSize), (reg initState sigReg, sigSize),
    (roundConstsAddr, roundConstsSize) ] ++
  gotSyms.map fun sym => (gotAddr sym, gotSlotSize)

/-- Postcondition shared by `xmss_verify`, `xmss_verify_bool`, and valid `xmss_verify_checked`:
returns to `retAddr`, pops the return address, sets `RAX = expectedRet`, modifies no memory outside
the `stackSize`-byte stack frame, and preserves System V callee-saved registers, `zmms`, and `df`. -/
def VerifyPost (initState : MachineData) (retAddr : Int64) (stackSize : Nat)
    (expectedRet : BitVec 64) (finalState : MachineState) : Prop :=
  finalState.pc = retAddr ∧
  rspOf finalState.data = rspOf initState + 8#64 ∧
  reg finalState.data .rax = expectedRet ∧
  SameOutside initState.dmem finalState.data.dmem (InRange (stackBottom initState stackSize) stackSize) ∧
  Saved initState finalState.data ∧
  finalState.data.zmms = initState.zmms ∧
  finalState.data.df = initState.df

/-- Unmap every byte outside `allowedRegions` and run `entry` to a state satisfying `post`. -/
def RunConfined [Host] (entry : Label) (initState : MachineData)
    (allowedRegions : List (BitVec 64 × Nat))
    (post : MachineData → MachineState → Prop) : Prop :=
  let confinedState := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  (∀ addr, ¬ ReadRegions allowedRegions addr → confinedState.dmem.get? addr = none) ∧
  Eventually (step1 Host.exe) (post confinedState) ⟨confinedState, label entry⟩

/-! ## Per-host conclusions (shared by assembly and linked-ELF statements) -/

/-- Full-memory correctness of x86-64 `xmss_verify` on `Host`. -/
def VerifyCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    VerifyPre xmssStackSize .rdi .rsi .rdx ["memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))
      ⟨initState, label NativeRustcX64.Xmss.XmssVerify.entryLabel⟩

/-- Memory-confined correctness of x86-64 `xmss_verify` on `Host`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    VerifyPre xmssStackSize .rdi .rsi .rdx ["memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    RunConfined NativeRustcX64.Xmss.XmssVerify.entryLabel initState
      (verifyRegions xmssStackSize .rdi .rsi .rdx ["memcpy", "memset"] initState)
      (fun s => VerifyPost s retAddr xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))

/-- Full-memory correctness of x86-64 `xmss_verify_bool` on `Host`. -/
def WrapperBoolCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    VerifyPre wrapperStackSize .rdi .rsi .rdx ["xmss_verify", "memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))
      ⟨initState, label NativeRustcX64.Wrapper.XmssBool.entryLabel⟩

/-- Memory-confined correctness of x86-64 `xmss_verify_bool` on `Host`. -/
def WrapperBoolConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    VerifyPre wrapperStackSize .rdi .rsi .rdx ["xmss_verify", "memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    RunConfined NativeRustcX64.Wrapper.XmssBool.entryLabel initState
      (verifyRegions wrapperStackSize .rdi .rsi .rdx ["xmss_verify", "memcpy", "memset"] initState)
      (fun s => VerifyPost s retAddr wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 1 else 0))

/-- Invalid pointer/length rejection by x86-64 `xmss_verify_checked`, confined to the 8-byte return
address at RSP. -/
def WrapperCheckedInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode →
    RunConfined NativeRustcX64.Wrapper.XmssChecked.entryLabel initState
      [(rspOf initState, retAddrSize)]
      (fun s finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data ∧
        finalState.data.zmms = s.zmms ∧
        finalState.data.df = s.df)

/-- Full-memory invalid pointer/length rejection by x86-64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedInvalidCorrectOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode →
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-- Memory-confined valid execution of x86-64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    VerifyPre wrapperStackSize .rdi .rdx .r8 ["xmss_verify", "memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    RunConfined NativeRustcX64.Wrapper.XmssChecked.entryLabel initState
      (verifyRegions wrapperStackSize .rdi .rdx .r8 ["xmss_verify", "memcpy", "memset"] initState)
      (fun s => VerifyPost s retAddr wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))

/-- Full-memory valid execution of x86-64 `xmss_verify_checked` on `Host`. -/
def WrapperCheckedValidCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    VerifyPre wrapperStackSize .rdi .rdx .r8 ["xmss_verify", "memcpy", "memset"]
      pkBytes msgBytes sigBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr wrapperStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))
      ⟨initState, label NativeRustcX64.Wrapper.XmssChecked.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyCorrect : Prop :=
  ∀ [Host], CorePlaced → VerifyCorrectOn

def VerifyConfined : Prop :=
  ∀ [Host], CorePlaced → VerifyConfinedOn

def WrapperBoolConfined : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssBool.code k) → CorePlaced → WrapperBoolConfinedOn

def WrapperBoolCorrect : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssBool.code k) → CorePlaced → WrapperBoolCorrectOn

def WrapperCheckedInvalid : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssChecked.code k) → WrapperCheckedInvalidOn

def WrapperCheckedInvalidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssChecked.code k) → WrapperCheckedInvalidCorrectOn

def WrapperCheckedValidConfined : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssChecked.code k) → CorePlaced →
    WrapperCheckedValidConfinedOn

def WrapperCheckedValidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed NativeRustcX64.Wrapper.XmssChecked.code k) → CorePlaced →
    WrapperCheckedValidCorrectOn

/-- **The end theorems of the x86-64 leanXMSS machine-code verifier and bindings wrappers.** -/
structure Theorems : Prop where
  verifyCorrect : VerifyCorrect
  verifyConfined : VerifyConfined
  wrapperBoolConfined : WrapperBoolConfined
  wrapperBoolCorrect : WrapperBoolCorrect
  wrapperCheckedInvalid : WrapperCheckedInvalid
  wrapperCheckedInvalidCorrect : WrapperCheckedInvalidCorrect
  wrapperCheckedValidConfined : WrapperCheckedValidConfined
  wrapperCheckedValidCorrect : WrapperCheckedValidCorrect

end XmssAsm.Statement.X64

end

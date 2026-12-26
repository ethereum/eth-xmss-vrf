module

public import EthXmss.Spec.Schemes.LeanXmss
public import EthXmss.Statements.CAbi
public import EthXmss.Model.X64
public import EthXmss.Asm.X64.Memcmp
public import EthXmss.Asm.X64.Memcpy
public import EthXmss.Asm.X64.Memset
public import EthXmss.Asm.X64.KeccakF
public import EthXmss.Asm.X64.Update
public import EthXmss.Asm.X64.Finalize
public import EthXmss.Asm.X64.Hash
public import EthXmss.Asm.X64.VerifyBytes
public import EthXmss.Asm.X64.XmssVerify
public import EthXmss.Asm.X64.Rodata

/-!
# End-theorem statements for the x86-64 rustc-compiled leanXMSS verifier

Statement-only module defining the correctness and confinement statements for the single C-ABI
entry point `xmss_verify` over Kraken's x86-64 `Host`.
Proved in `EthXmss/Proofs/XmssAsm/X64.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace XmssAsm.Statement.X64

open EthXmss.Model EthXmss.Model.X64 EthXmss.Protocol.KeccakHash XmssAsm.Statement
open EthXmss.Asm.X64.Xmss

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthXmss.Asm.X64.Xmss.data1Label

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev roundConstsSize : Nat := roundConstsBytes.length
abbrev retAddrSize : Nat := 8
abbrev gotSlotSize : Nat := 8

/-- Stack bytes below entry RSP used by `xmss_verify` and its callees. -/
abbrev xmssStackSize : Nat := 3584

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label roundConstsLabel).toBitVec

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame
and the 8-byte return address at RSP. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) (stackSize + retAddrSize)

/-- All nine functions (`xmss_verify` and its eight callees) are placed in `Host.prog`. -/
structure CorePlaced [Host] : Prop where
  verify      : ∃ k, Placed XmssVerify.code k
  verifyBytes : ∃ k, Placed VerifyBytes.code k
  memcmp      : ∃ k, Placed Memcmp.code k
  memcpy      : ∃ k, Placed Memcpy.code k
  memset      : ∃ k, Placed Memset.code k
  keccakF     : ∃ k, Placed KeccakF.code k
  update      : ∃ k, Placed Update.code k
  finalize    : ∃ k, Placed Finalize.code k
  hash        : ∃ k, Placed Hash.code k

/-- Common precondition for valid-length/non-null `xmss_verify`. -/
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

/-- Postcondition for valid-length/non-null `xmss_verify`:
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

/-- Invalid pointer/length rejection by x86-64 `xmss_verify`, confined to the 8-byte return
address at RSP. -/
def VerifyInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = some errCode →
    RunConfined XmssVerify.entryLabel initState
      [(rspOf initState, retAddrSize)]
      (fun s finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data ∧
        finalState.data.zmms = s.zmms ∧
        finalState.data.df = s.df)

/-- Full-memory invalid pointer/length rejection by x86-64 `xmss_verify` on `Host`. -/
def VerifyInvalidCorrectOn [Host] : Prop :=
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
      ⟨initState, label XmssVerify.entryLabel⟩

/-- Memory-confined valid-argument execution of x86-64 `xmss_verify` on `Host`. -/
def VerifyValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    VerifyPre xmssStackSize .rdi .rdx .r8 ["memcpy", "memset", "memcmp"]
      pkBytes msgBytes sigBytes initState retAddr →
    RunConfined XmssVerify.entryLabel initState
      (verifyRegions xmssStackSize .rdi .rdx .r8 ["memcpy", "memset", "memcmp"] initState)
      (fun s => VerifyPost s retAddr xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))

/-- Full-memory valid-argument execution of x86-64 `xmss_verify` on `Host`. -/
def VerifyValidCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rdx) (reg initState .rcx) (reg initState .r8) (reg initState .r9) = none →
    VerifyPre xmssStackSize .rdi .rdx .r8 ["memcpy", "memset", "memcmp"]
      pkBytes msgBytes sigBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr xmssStackSize
        (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1))
      ⟨initState, label XmssVerify.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyInvalid : Prop :=
  ∀ [Host], (∃ k, Placed XmssVerify.code k) → VerifyInvalidOn

def VerifyInvalidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed XmssVerify.code k) → VerifyInvalidCorrectOn

def VerifyValidConfined : Prop :=
  ∀ [Host], CorePlaced → VerifyValidConfinedOn

def VerifyValidCorrect : Prop :=
  ∀ [Host], CorePlaced → VerifyValidCorrectOn

end XmssAsm.Statement.X64

end

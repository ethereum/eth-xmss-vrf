module

public import EthVRF.Spec.LeanVrf
public import EthVRF.Statements.CAbi
public import EthXmss.Model.X64
public import EthVRF.Asm.X64.Memcmp
public import EthVRF.Asm.X64.Memcpy
public import EthVRF.Asm.X64.Memset
public import EthVRF.Asm.X64.KeccakF
public import EthVRF.Asm.X64.Update
public import EthVRF.Asm.X64.Shake256
public import EthVRF.Asm.X64.VrfVerify
public import EthVRF.Asm.X64.VrfVerifyChecked
public import EthVRF.Asm.X64.Rodata

/-!
# End-theorem statements for the x86-64 rustc-compiled leanVRF verifier

Statement-only module defining the correctness and confinement statements for the C-ABI
`vrf_verify` entry point and its internal `vrf_verify_unchecked` core helper over Kraken's
x86-64 `Host`.
Proved in `EthVRF/Proofs/VrfAsm/X64.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace VrfAsm.Statement.X64

open NativeRustc NativeRustcX64 EthXmss.Protocol.KeccakHash VrfAsm.Statement
open EthVRF.Asm.X64.Vrf

/-- Label of the 8-byte `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainLabel : String := EthVRF.Asm.X64.Vrf.data0Label

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthVRF.Asm.X64.Vrf.data1Label

/-- Bytes rustc's assembly holds at the `"VRF_LEAF"` label. -/
abbrev leafDomainBytes : List UInt8 := tableAt leafDomainLabel rodata

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev leafDomainSize : Nat := leafDomainBytes.length
abbrev roundConstsSize : Nat := roundConstsBytes.length
abbrev retAddrSize : Nat := 8
abbrev gotSlotSize : Nat := 8

/-- Stack bytes below entry RSP used by `vrf_verify_unchecked` and its callees. -/
abbrev vrfStackSize : Nat := 2560

/-- Stack bytes below entry RSP used by `vrf_verify`. -/
abbrev checkedStackSize : Nat := 16 + vrfStackSize

/-- Address of the `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainAddr [Labels] : BitVec 64 := (label leafDomainLabel).toBitVec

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

/-- All seven core functions (`vrf_verify_unchecked` and its six callees) are placed in `Host.prog`. -/
structure CorePlaced [Host] : Prop where
  verify   : ∃ k, Placed VrfVerify.code k
  memcmp   : ∃ k, Placed Memcmp.code k
  memcpy   : ∃ k, Placed Memcpy.code k
  memset   : ∃ k, Placed Memset.code k
  keccakF  : ∃ k, Placed KeccakF.code k
  update   : ∃ k, Placed Update.code k
  shake256 : ∃ k, Placed Shake256.code k

/-- Common precondition for `vrf_verify_unchecked` and valid `vrf_verify`. -/
def VerifyPre [Labels] (stackSize : Nat) (pkReg proofReg : Reg64) (gotSyms : List Label)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64) : Prop :=
  StackOk initState stackSize ∧
  BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
  ReadOnlyBuf initState.dmem leafDomainAddr leafDomainBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState pkReg) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState proofReg) proofBytes.toList initState stackSize ∧
  GotAt initState stackSize [] gotSyms

/-- Allowed memory regions for a confined verification run. -/
def verifyRegions [Labels] (stackSize : Nat) (pkReg proofReg : Reg64) (gotSyms : List Label)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize + retAddrSize),
    (reg initState pkReg, pkSize), (reg initState proofReg, proofSize),
    (leafDomainAddr, leafDomainSize), (roundConstsAddr, roundConstsSize) ] ++
  gotSyms.map fun sym => (gotAddr sym, gotSlotSize)

/-- Postcondition shared by `vrf_verify_unchecked` and valid `vrf_verify`:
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

/-- Full-memory correctness of x86-64 `vrf_verify_unchecked` on `Host`. -/
def VerifyCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rsi)) ⟨proofBytes⟩ then 1 else 0))
      ⟨initState, label VrfVerify.entryLabel⟩

/-- Memory-confined correctness of x86-64 `vrf_verify_unchecked` on `Host`. -/
def VerifyConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    RunConfined VrfVerify.entryLabel initState
      (verifyRegions vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] initState)
      (fun s => VerifyPost s retAddr vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rsi)) ⟨proofBytes⟩ then 1 else 0))

/-- Invalid pointer/length rejection by x86-64 `vrf_verify`, confined to the 8-byte return
address at RSP. -/
def VerifyCheckedInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = some errCode →
    RunConfined VrfVerifyChecked.entryLabel initState
      [(rspOf initState, retAddrSize)]
      (fun s finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data ∧
        finalState.data.zmms = s.zmms ∧
        finalState.data.df = s.df)

/-- Full-memory invalid pointer/length rejection by x86-64 `vrf_verify` on `Host`. -/
def VerifyCheckedInvalidCorrectOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    (rspOf initState).toNat + 8 ≤ 2 ^ 64 →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = some errCode →
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf initState + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data ∧
        finalState.data.zmms = initState.zmms ∧
        finalState.data.df = initState.df)
      ⟨initState, label VrfVerifyChecked.entryLabel⟩

/-- Memory-confined valid execution of x86-64 `vrf_verify` on `Host`. -/
def VerifyCheckedValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = none →
    VerifyPre checkedStackSize .rdi .rcx ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    RunConfined VrfVerifyChecked.entryLabel initState
      (verifyRegions checkedStackSize .rdi .rcx ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"] initState)
      (fun s => VerifyPost s retAddr checkedStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rdx)) ⟨proofBytes⟩ then 0 else 1))

/-- Full-memory valid execution of x86-64 `vrf_verify` on `Host`. -/
def VerifyCheckedValidCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = none →
    VerifyPre checkedStackSize .rdi .rcx ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    Eventually (step1 Host.exe)
      (VerifyPost initState retAddr checkedStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rdx)) ⟨proofBytes⟩ then 0 else 1))
      ⟨initState, label VrfVerifyChecked.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyCorrect : Prop :=
  ∀ [Host], CorePlaced → VerifyCorrectOn

def VerifyConfined : Prop :=
  ∀ [Host], CorePlaced → VerifyConfinedOn

def VerifyCheckedInvalid : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerifyChecked.code k) → VerifyCheckedInvalidOn

def VerifyCheckedInvalidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerifyChecked.code k) → VerifyCheckedInvalidCorrectOn

def VerifyCheckedValidConfined : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerifyChecked.code k) → CorePlaced →
    VerifyCheckedValidConfinedOn

def VerifyCheckedValidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerifyChecked.code k) → CorePlaced →
    VerifyCheckedValidCorrectOn

end VrfAsm.Statement.X64

end

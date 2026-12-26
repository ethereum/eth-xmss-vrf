module

public import EthVRF.Spec.LeanVrf
public import EthVRF.Statements.CAbi
public import EthXmss.Model.Arm
public import EthVRF.Asm.Arm.Memcmp
public import EthVRF.Asm.Arm.Memcpy
public import EthVRF.Asm.Arm.Memset
public import EthVRF.Asm.Arm.KeccakF
public import EthVRF.Asm.Arm.Update
public import EthVRF.Asm.Arm.Shake256
public import EthVRF.Asm.Arm.VrfVerify
public import EthVRF.Asm.Arm.VrfVerifyChecked
public import EthVRF.Asm.Arm.Rodata

/-!
# End-theorem statements for the AArch64 rustc-compiled leanVRF verifier

Statement-only module defining the correctness and confinement statements for `vrf_verify` and
the C-ABI `vrf_verify_checked` entry point over `EthXmss.Model.Arm.Host`.
Proved in `EthVRF/Proofs/VrfAsm/Arm.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace VrfAsm.Statement.Arm

open EthXmss.Model EthXmss.Model.Arm VrfAsm.Statement
open EthVRF.Asm.Arm.Vrf

/-- Label of the 8-byte `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainLabel : String := EthVRF.Asm.Arm.Vrf.data0Label

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthVRF.Asm.Arm.Vrf.data1Label

/-- Bytes rustc's assembly holds at the `"VRF_LEAF"` label. -/
abbrev leafDomainBytes : List UInt8 := tableAt leafDomainLabel rodata

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev leafDomainSize : Nat := leafDomainBytes.length
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Stack bytes below entry SP used by `vrf_verify` and its callees. -/
abbrev vrfStackSize : Nat := 2144

/-- Stack bytes below entry SP used by `vrf_verify_checked`. -/
abbrev checkedStackSize : Nat := 16 + vrfStackSize

/-- Address of the `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainAddr [Labels] : BitVec 64 := (label leafDomainLabel).toBitVec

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

/-- All seven core functions (`vrf_verify` and its six callees) are placed in `Host.prog`. -/
structure CorePlaced [EthXmss.Model.Arm.Host] : Prop where
  verify   : ∃ k, Placed VrfVerify.code k
  memcmp   : ∃ k, Placed Memcmp.code k
  memcpy   : ∃ k, Placed Memcpy.code k
  memset   : ∃ k, Placed Memset.code k
  keccakF  : ∃ k, Placed KeccakF.code k
  update   : ∃ k, Placed Update.code k
  shake256 : ∃ k, Placed Shake256.code k

/-- Common precondition for AArch64 `vrf_verify` and valid `vrf_verify_checked`. -/
def VerifyPre [Labels] (stackSize : Nat)
    (pkAddr proofAddr : MachineData → BitVec 64)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) : Prop :=
  StackOk initState stackSize ∧
  ReadOnlyBuf initState.dmem leafDomainAddr leafDomainBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (pkAddr initState) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (proofAddr initState) proofBytes.toList initState stackSize

/-- Allowed memory regions for a confined AArch64 verification run. -/
def verifyRegions [Labels] (stackSize : Nat)
    (pkAddr proofAddr : MachineData → BitVec 64)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize),
    (pkAddr initState, pkSize), (proofAddr initState, proofSize),
    (leafDomainAddr, leafDomainSize), (roundConstsAddr, roundConstsSize) ]

/-- Postcondition shared by AArch64 `vrf_verify` and valid `vrf_verify_checked`:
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

/-- Full-memory correctness of AArch64 `vrf_verify` on `Host`. -/
def VerifyCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec)
      pkBytes proofBytes initState →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (VerifyPost initState vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X1 ⟨proofBytes⟩ then 1 else 0))
      ⟨initState, label VrfVerify.entryLabel⟩

/-- Memory-confined correctness of AArch64 `vrf_verify` on `Host`. -/
def VerifyConfinedOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec)
      pkBytes proofBytes initState →
    RunConfined VrfVerify.entryLabel initState
      (verifyRegions vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) initState)
      (fun s => VerifyPost s vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X1 ⟨proofBytes⟩ then 1 else 0))

/-- Invalid pointer/length rejection by AArch64 `vrf_verify_checked`, confined to empty data memory. -/
def VerifyCheckedInvalidOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = some errCode →
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label VrfVerifyChecked.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `vrf_verify_checked` on `Host`. -/
def VerifyCheckedInvalidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = some errCode →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label VrfVerifyChecked.entryLabel⟩

/-- Memory-confined valid execution of AArch64 `vrf_verify_checked` on `Host`. -/
def VerifyCheckedValidConfinedOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = none →
    VerifyPre checkedStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec)
      pkBytes proofBytes initState →
    RunConfined VrfVerifyChecked.entryLabel initState
      (verifyRegions checkedStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) initState)
      (fun s => VerifyPost s checkedStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X2 ⟨proofBytes⟩ then 0 else 1))

/-- Full-memory valid execution of AArch64 `vrf_verify_checked` on `Host`. -/
def VerifyCheckedValidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = none →
    VerifyPre checkedStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec)
      pkBytes proofBytes initState →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (VerifyPost initState checkedStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X2 ⟨proofBytes⟩ then 0 else 1))
      ⟨initState, label VrfVerifyChecked.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyCorrectOn

def VerifyConfined : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyConfinedOn

def VerifyCheckedInvalid : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerifyChecked.code k) →
    VerifyCheckedInvalidOn

def VerifyCheckedInvalidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerifyChecked.code k) →
    VerifyCheckedInvalidCorrectOn

def VerifyCheckedValidConfined : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerifyChecked.code k) → CorePlaced →
    VerifyCheckedValidConfinedOn

def VerifyCheckedValidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerifyChecked.code k) → CorePlaced →
    VerifyCheckedValidCorrectOn

end VrfAsm.Statement.Arm

end

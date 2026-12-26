module

public import Kraken.AArch64.OmniSemantics
public import Kraken.Data.List.Infix
public import EthXmss.Model.Memory

/-!
# AArch64 machine model for leanXMSS verification

Definitions-only model over Kraken's AArch64 semantics (`Kraken.AArch64.OmniSemantics`) and the
shared 64-bit memory predicates (`EthXmss.Model.Memory`): laid-out program host (`Host`), AAPCS64
register/stack preservation, read-only buffer / call postcondition / confined-execution helpers
(`ReadOnlyBuf`, `CallPost`, `RunConfined`), program placement (`Placed`), and `.rodata` table
lookup (`tableAt`).
-/

namespace EthXmss.Model.Arm

@[expose] public section

export EthXmss.Model (Kept Mapped BytesAt InRange SameOutside NoWrap Apart ReadRegions restrictMemory)

/-- A program and its layout, in which two directives at the same address are at the same offset.

Mirrors `Kraken.X64.WP.Host` (minus `gotSlot`, as AArch64 uses PC-relative addressing) because the
pinned Kraken revision does not yet provide `Kraken.AArch64.WP`; this class belongs upstream once
Kraken adds AArch64 WP support. -/
class Host where
  /-- The program. -/
  prog : Program
  /-- Its layout. -/
  layout : Layout
  /-- Two directives at the same address have the same offset in the executable. -/
  addr_determines_offset : ∀ j k, (layout.apply prog).addrOf j = (layout.apply prog).addrOf k →
    (layout.apply prog).sizeBefore j = (layout.apply prog).sizeBefore k

instance [Host] : Layout := Host.layout

/-- The laid-out executable. -/
def Host.exe [Host] : Executable := Host.layout.apply Host.prog

/-- Address of the program's `k`th directive. -/
def Host.addrOf [Host] (k : Nat) : Int64 := Host.exe.addrOf k

instance [Host] : Labels := Executable.labels Host.exe

/-- Return address in the link register `X30` (`RET X30`). -/
def retOf (m : MachineData) : Int64 := Int64.ofInt (m.regs.X30.toBitVec.toInt)

/-- Callee-saved registers under AAPCS64 (besides SP): X19–X29. -/
def calleeSaved : XReg → Bool
  | .X19 | .X20 | .X21 | .X22 | .X23 | .X24 | .X25 | .X26 | .X27 | .X28 | .X29 => true
  | _ => false

/-- AAPCS64 callee-saved registers, SP, and mapped memory domain are preserved from `m` to `m'`. -/
def Saved (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) ∧ m'.regs.SP = m.regs.SP ∧
    Kept m.dmem m'.dmem

/-- SP is 16-byte aligned and the `n` bytes below SP are mapped and do not wrap. -/
def StackOk (m : MachineData) (n : Nat) : Prop :=
  m.regs.SP.toNat % 16 = 0 ∧ n ≤ m.regs.SP.toNat ∧
    Mapped m.dmem (m.regs.SP.toBitVec - BitVec.ofNat 64 n) n

/-- Lowest address of the `stackSize`-byte stack frame below entry SP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  m.regs.SP.toBitVec - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) stackSize

/-- AAPCS64 C-ABI call postcondition:
returns to `X30`, sets `X0 = expectedRet`, modifies no memory outside the `stackSize`-byte stack
frame, and preserves AAPCS64 callee-saved registers and SP. -/
def CallPost (initState : MachineData) (stackSize : Nat)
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

section
variable [EthXmss.Model.Arm.Host]

/-- Directive `j` of a function placed at `k`: if a label, it is the first of that name in `Host.prog`. -/
def labelFirst (k j : Nat) : Directive → Prop
  | .label l => EthXmss.Model.Arm.Host.prog.findIdx? (· = .label l) = some (k + j)
  | _ => True

instance (k j : Nat) : (d : Directive) → Decidable (labelFirst k j d)
  | .label _ => inferInstanceAs (Decidable (_ = some (k + j)))
  | .instr _ => isTrue trivial
  | .byteArray _ => isTrue trivial
  | .word _ _ => isTrue trivial

/-- Function `F` sits in `Host.prog` at directive `k`, with each of its labels uniquely resolved there. -/
def Placed (F : List Directive) (k : Nat) : Prop :=
  F.IsInfixAt EthXmss.Model.Arm.Host.prog k ∧ ∀ j (h : j < F.length), labelFirst k j F[j]

instance (F : List Directive) (k : Nat) : Decidable (Placed F k) :=
  inferInstanceAs (Decidable (F.IsPrefix (EthXmss.Model.Arm.Host.prog.drop k) ∧
    ∀ j (h : j < F.length), labelFirst k j F[j]))

end

/-- Bytes of the leading `.byteArray` directives of `ds`. -/
def collect : List Directive → List UInt8
  | .byteArray b :: ds => b.data.toList ++ collect ds
  | _ => []

/-- Bytes immediately following the first `.label l` in `ds`. -/
def dataAt (l : Label) : List Directive → Option (List UInt8)
  | [] => none
  | .label l' :: ds => if l' = l then some (collect ds) else dataAt l ds
  | _ :: ds => dataAt l ds

/-- Bytes at data label `l` in `ds` (or `[]` if absent). -/
def tableAt (l : Label) (ds : List Directive) : List UInt8 := (dataAt l ds).getD []

end

end EthXmss.Model.Arm

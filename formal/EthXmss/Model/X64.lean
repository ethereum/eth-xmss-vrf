module

public import Kraken.X64.WP
public import EthXmss.Model.Memory

/-!
# x86-64 machine model for leanXMSS verification

Definitions-only model over Kraken's x86-64 `Host` (`Kraken.X64.WP`) and the shared 64-bit
memory predicates (`EthXmss.Model.Memory`): System V AMD64 ABI register/stack preservation,
read-only buffer / call postcondition / confined-execution helpers (`ReadOnlyBuf`, `CallPost`,
`RunConfined`), program placement (`Placed`), read-only GOT slots (`GotAt`), and `.rodata`
table lookup (`tableAt`).
-/

namespace EthXmss.Model.X64

@[expose] public section

export EthXmss.Model (Kept Mapped BytesAt InRange SameOutside NoWrap Apart ReadRegions restrictMemory)

/-- RSP's value. -/
def rspOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsp

/-- Return address at RSP (the 8 bytes `call` pushed), as Kraken's `ret` reads them. -/
def retOf (m : MachineData) : Int64 :=
  Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))

/-- Value of a 64-bit general-purpose register. -/
abbrev reg (m : MachineData) (r : Reg64) : BitVec 64 := m.regs.get64 r

/-- Callee-saved registers under the System V AMD64 ABI (besides RSP): RBX, RBP, R12–R15. -/
def calleeSaved : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- System V callee-saved registers and mapped memory domain are preserved from `m` to `m'`. -/
def Saved (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem

/-- The `n` bytes below RSP and the 8-byte return address at RSP are mapped and do not wrap. -/
def StackOk (m : MachineData) (n : Nat) : Prop :=
  n ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 n) (n + 8)

/-- Size in bytes of an x86-64 return address pushed by `call`. -/
abbrev retAddrSize : Nat := 8

/-- Size in bytes of an x86-64 GOT slot. -/
abbrev gotSlotSize : Nat := 8

/-- Lowest address of the `stackSize`-byte stack frame below entry RSP. -/
abbrev stackBottom (m : MachineData) (stackSize : Nat) : BitVec 64 :=
  rspOf m - BitVec.ofNat 64 stackSize

/-- Non-wrapping read-only byte buffer at `addr`, disjoint from the `stackSize`-byte stack frame
and the 8-byte return address at RSP. -/
def ReadOnlyBuf (dmem : DataMem) (addr : BitVec 64) (bytes : List UInt8)
    (initState : MachineData) (stackSize : Nat) : Prop :=
  BytesAt dmem addr bytes ∧ NoWrap addr bytes.length ∧
    Apart addr bytes.length (stackBottom initState stackSize) (stackSize + retAddrSize)

/-- System V AMD64 C-ABI call postcondition:
returns to `retAddr`, pops the return address, sets `RAX = expectedRet`, modifies no memory outside
the `stackSize`-byte stack frame, and preserves System V callee-saved registers, `zmms`, and `df`. -/
def CallPost (initState : MachineData) (retAddr : Int64) (stackSize : Nat)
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

section
variable [Host]

/-- Directive `j` of a function placed at `k`: if a label, it is the first of that name in `Host.prog`. -/
def labelFirst (k j : Nat) : Directive → Prop
  | .label l => Host.prog.findIdx? (· = .label l) = some (k + j)
  | _ => True

instance (k j : Nat) : (d : Directive) → Decidable (labelFirst k j d)
  | .label _ => inferInstanceAs (Decidable (_ = some (k + j)))
  | .instr _ => isTrue trivial
  | .byteArray _ => isTrue trivial
  | .word _ _ => isTrue trivial

/-- Function `F` sits in `Host.prog` at directive `k`, with each of its labels uniquely resolved there. -/
def Placed (F : List Directive) (k : Nat) : Prop :=
  F.IsInfixAt Host.prog k ∧ ∀ j (h : j < F.length), labelFirst k j F[j]

instance (F : List Directive) (k : Nat) : Decidable (Placed F k) :=
  inferInstanceAs (Decidable (F.IsPrefix (Host.prog.drop k) ∧
    ∀ j (h : j < F.length), labelFirst k j F[j]))

end

/-- Address of a symbol's 8-byte GOT slot in ordinary data memory. -/
def gotAddr [Labels] (l : Label) : BitVec 64 := (Labels.gotSlot l).toBitVec

/-- Read-only loader GOT slots: each symbol's slot holds its label address, does not wrap, is
pairwise `Apart` from the other slots, and is `Apart` from the stack and every listed area. -/
def GotAt [Labels] (m : MachineData) (n : Nat) (areas : List (BitVec 64 × Nat))
    (symbols : List Label) : Prop :=
  (∀ l ∈ symbols,
    BytesAt m.dmem (gotAddr l) (Int.toBytes 8 (Labels.label l).toBitVec.toInt) ∧
    NoWrap (gotAddr l) 8 ∧
    Apart (gotAddr l) 8 (rspOf m - BitVec.ofNat 64 n) (n + 8) ∧
    ∀ a ∈ areas, Apart (gotAddr l) 8 a.1 a.2) ∧
  symbols.Pairwise (fun l l' => Apart (gotAddr l) 8 (gotAddr l') 8)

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

end EthXmss.Model.X64

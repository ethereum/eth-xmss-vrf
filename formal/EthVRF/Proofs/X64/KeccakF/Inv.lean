module

public import EthVRF.Asm.X64.KeccakF
public import EthVRF.Asm.X64.Rodata
public import EthXmss.Proofs.Model.X64.KeccakF.Inv

/-!
# `keccak_f`'s contract and loop invariant for leanVRF (x86-64)
-/

namespace EthVRF.Proofs.X64.KeccakF

open EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF EthXmss.Model EthXmss.Model.Keccak
open EthXmss.Semantics EthVRF.Asm.X64.Vrf

@[expose] public section

/-- Stack bytes below entry RSP used by leanVRF's x86-64 `keccak_f`: 6 pushes (48) + 224 = 272. -/
def vrfKeccakFStack : Nat := 272

/-- Address of leanVRF's round-constant table in rodata. -/
def vrfRcAddr [Labels] : BitVec 64 := (Labels.label data1Label).toBitVec

/-- `keccak_f`'s precondition for leanVRF. -/
def VrfKeccakFPre [Labels] (m : MachineData) : Prop :=
  let s := m.regs.get64 .rdi
  StackOk m vrfKeccakFStack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 (stackBelow m vrfKeccakFStack) (vrfKeccakFStack + 8)) ∧
  Mapped m.dmem s 200 ∧ NoWrap s 200 ∧
  Apart s 200 (stackBelow m vrfKeccakFStack) (vrfKeccakFStack + 8)

/-- `keccak_f`'s postcondition for leanVRF. -/
def VrfKeccakFPost (m m' : MachineData) : Prop :=
  let s := m.regs.get64 .rdi
  BytesAt m'.dmem s (keccakF (EthXmss.Model.X64.bytesOf m.dmem s 200)) ∧
  SameOutside m.dmem m'.dmem
    (fun a => InRange s 200 a ∨ InRange (stackBelow m vrfKeccakFStack) vrfKeccakFStack a) ∧
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧
  Kept m.dmem m'.dmem

/-- The frame's base: 272 bytes below the entry's RSP. -/
def frame (m0 : MachineData) : BitVec 64 := stackBelow m0 vrfKeccakFStack

/-- The registers holding lanes at `.LKeccakF_1`, with their lane indices. -/
def laneRegs : List (Reg64 × Nat) :=
  [(.r10, 6), (.r9, 7), (.r11, 8), (.r15, 10), (.r12, 12), (.rbp, 13),
   (.r14, 15), (.rdx, 16), (.rbx, 18), (.rsi, 19), (.r13, 20)]

/-- The frame slots holding lanes at `.LKeccakF_1`, with their lane indices. -/
def laneSlots : List (Nat × Nat) :=
  [(16, 0), (104, 1), (96, 2), (40, 3), (8, 4), (48, 5), (112, 9),
   (56, 11), (0, 14), (64, 17), (80, 21), (72, 22), (88, 23), (24, 24)]

/-- Registers holding Theta-XORed lanes `t(j)` at the cut (instruction 92 of `b1`). -/
def midRegs : List (Reg64 × Nat) :=
  [(.rax, 24), (.rcx, 2), (.rsi, 4), (.rdi, 9), (.r8, 21), (.r9, 14),
   (.r10, 6), (.r11, 8), (.r12, 12), (.r13, 1), (.r14, 15)]

/-- Frame slots holding Theta-XORed lanes `t(j)` at the cut (instruction 92 of `b1`). -/
def midSlots : List (Nat × Nat) :=
  [(136, 0), (40, 3), (48, 5), (32, 7), (152, 10), (56, 11), (144, 13),
   (200, 16), (64, 17), (160, 19), (208, 20), (192, 22), (128, 23)]

/-- The frame slots holding the 6 pushed callee-saved registers. -/
def savedSlots : List (Nat × Reg64) :=
  [(224, .rbx), (232, .r12), (240, .r13), (248, .r14), (256, .r15), (264, .rbp)]

/-- Loop invariant at `.LKeccakF_1` after `i` rounds. -/
structure At (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = frame m0
  ctr : m.regs.get64 .rcx = BitVec.ofNat 64 (8 * i)
  ptr : WordAt m.dmem (frame m0 + BitVec.ofNat 64 168) (m0.regs.get64 .rdi)
  regs : AllOf (fun p : Reg64 × Nat =>
    m.regs.get64 p.1 = (Keccak.lane (stAfter m0 i) p.2).toBitVec) laneRegs
  slots : AllOf (fun p : Nat × Nat => WordAt m.dmem (frame m0 + BitVec.ofNat 64 p.1)
    (Keccak.lane (stAfter m0 i) p.2).toBitVec) laneSlots
  saved : AllOf (fun p : Nat × Reg64 => WordAt m.dmem (frame m0 + BitVec.ofNat 64 p.1)
    (m0.regs.get64 p.2)) savedSlots
  same : SameOutside m0.dmem m.dmem (InRange (frame m0) vrfKeccakFStack)
  kept : Kept m0.dmem m.dmem

/-- Intermediate invariant at instruction 92 of `b1` (after Theta and `rolq $21, %rbp`). -/
structure MidAt (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = frame m0
  ctr : WordAt m.dmem (frame m0 + BitVec.ofNat 64 216) (BitVec.ofNat 64 (8 * i))
  ptr : WordAt m.dmem (frame m0 + BitVec.ofNat 64 168) (m0.regs.get64 .rdi)
  regs : AllOf (fun p : Reg64 × Nat =>
    m.regs.get64 p.1 = (tC (Keccak.lane (stAfter m0 i)) (par (stAfter m0 i)) p.2).toBitVec) midRegs
  slots : AllOf (fun p : Nat × Nat => WordAt m.dmem (frame m0 + BitVec.ofNat 64 p.1)
    (tC (Keccak.lane (stAfter m0 i)) (par (stAfter m0 i)) p.2).toBitVec) midSlots
  b3 : m.regs.get64 .rbp =
    (tC (Keccak.lane (stAfter m0 i)) (par (stAfter m0 i)) 18).toBitVec.rotateLeft 21
  saved : AllOf (fun p : Nat × Reg64 => WordAt m.dmem (frame m0 + BitVec.ofNat 64 p.1)
    (m0.regs.get64 p.2)) savedSlots
  same : SameOutside m0.dmem m.dmem (InRange (frame m0) vrfKeccakFStack)
  kept : Kept m0.dmem m.dmem

end

public section

theorem rodata_rc_eq : tableAt data1Label rodata = rcBytes := by decide +kernel

theorem frame_toNat {m0 : MachineData} (h : StackOk m0 vrfKeccakFStack) :
    (frame m0).toNat = (rspOf m0).toNat - 272 := by
  have := h.1
  simp only [frame, stackBelow, vrfKeccakFStack] at this ⊢
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem frame_noWrap {m0 : MachineData} (h : StackOk m0 vrfKeccakFStack) :
    NoWrap (frame m0) (vrfKeccakFStack + 8) := by
  have h1 := h.1
  have h2 := h.2.1
  simp only [NoWrap, frame_toNat h, vrfKeccakFStack] at h1 ⊢
  omega

theorem frame_add (m0 : MachineData) :
    frame m0 + BitVec.ofNat 64 272 = rspOf m0 := by
  simp only [frame, stackBelow, vrfKeccakFStack]
  exact BitVec.sub_add_cancel _ _

end

end EthVRF.Proofs.X64.KeccakF

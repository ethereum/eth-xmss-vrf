module

public import EthXmss.Asm.Arm.KeccakF
public import EthXmss.Asm.Arm.Rodata
public import EthXmss.Proofs.Model.Arm.KeccakF.Inv

/-!
# `keccak_f`'s contract and loop invariant for leanXMSS (AArch64)
-/

namespace EthXmss.Proofs.Arm.KeccakF

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Semantics EthXmss.Asm.Arm.Xmss

@[expose] public section

/-- Stack bytes below entry SP used by leanXMSS's AArch64 `keccak_f`. -/
def xmssKeccakFStack : Nat := 192

/-- Address of leanXMSS's round-constant table in `.rodata`. -/
def xmssRcAddr [Labels] : BitVec 64 := (Labels.label data1Label).toBitVec

/-- `keccak_f`'s precondition for leanXMSS (AArch64). -/
def XmssKeccakFPre [Labels] (m : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  StackOk m xmssKeccakFStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 (stackBelow m xmssKeccakFStack) xmssKeccakFStack) ∧
  Mapped m.dmem a 200 ∧ NoWrap a 200 ∧
  Apart a 200 (stackBelow m xmssKeccakFStack) xmssKeccakFStack ∧
  Apart a 200 xmssRcAddr 192

/-- `keccak_f`'s postcondition for leanXMSS (AArch64). -/
def XmssKeccakFPost (m m' : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  BytesAt m'.dmem a (Keccak.keccakF (EthXmss.Model.Arm.bytesOf m.dmem a 200)) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange a 200 p ∨ InRange (stackBelow m xmssKeccakFStack) xmssKeccakFStack p) ∧
  Saved m m'

/-- The frame's base: SP in the loop (192 bytes below entry SP). -/
def xmssFrame (m0 : MachineData) : BitVec 64 := stackBelow m0 xmssKeccakFStack

/-- Registers holding the 20 register-resident lanes at `.LKeccakF_1`. -/
def laneRegs : List (XReg × Nat) :=
  [(.X27, 0), (.X30, 1), (.X3, 3), (.X4, 4), (.X29, 5), (.X17, 6), (.X14, 7),
   (.X26, 10), (.X2, 11), (.X28, 13), (.X6, 15), (.X20, 16), (.X5, 17),
   (.X18, 18), (.X19, 19), (.X21, 20), (.X7, 21), (.X23, 22), (.X12, 23), (.X11, 24)]

/-- Stack slots holding the 5 spilled lanes at `.LKeccakF_1`. -/
def laneSlots : List (Nat × Nat) :=
  [(64, 2), (80, 8), (56, 9), (72, 12), (88, 14)]

/-- Registers holding unrotated Theta lanes `t(j)` at index 75 of `b1`. -/
def midRegs : List (XReg × Nat) :=
  [(.X27, 0), (.X6, 1), (.X8, 6), (.X13, 7), (.X23, 8), (.X3, 9), (.X16, 10),
   (.X17, 12), (.X28, 13), (.X21, 14), (.X22, 17), (.X1, 18), (.X5, 19),
   (.X11, 20), (.X9, 22), (.X12, 23), (.X19, 24)]

/-- Registers holding pre-rotated Theta lanes `rotateRight(t(j), r)` at index 75 of `b1`. -/
def midRotRegs : List (XReg × Nat × Nat) :=
  [(.X0, 3, 36), (.X24, 4, 37), (.X7, 11, 54), (.X20, 16, 19)]

/-- Stack slots holding Theta lanes `t(j)` at index 75 of `b1`. -/
def midSlots : List (Nat × Nat) :=
  [(32, 2), (24, 5), (48, 15), (40, 21)]

/-- Frame slots holding the entry's saved registers (`X0` and `X19..X30`). -/
def savedSlots : List (Nat × XReg) :=
  [(0, .X0), (96, .X29), (104, .X30), (112, .X28), (120, .X27), (128, .X26),
   (136, .X25), (144, .X24), (152, .X23), (160, .X22), (168, .X21), (176, .X20), (184, .X19)]

/-- Loop invariant at `.LKeccakF_1` after `i` rounds. -/
structure At (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = xmssFrame m0
  ctr : (m.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (8 * i)
  regs : AllOf (fun p : XReg × Nat =>
    (m.regs.getXReg p.1).toBitVec = (Keccak.lane (stAfter m0 i) p.2).toBitVec) laneRegs
  slots : AllOf (fun p : Nat × Nat => WordAt m.dmem (xmssFrame m0 + BitVec.ofNat 64 p.1)
    (Keccak.lane (stAfter m0 i) p.2).toBitVec) laneSlots
  saved : AllOf (fun p : Nat × XReg => WordAt m.dmem (xmssFrame m0 + BitVec.ofNat 64 p.1)
    (m0.regs.getXReg p.2).toBitVec) savedSlots
  same : SameOutside m0.dmem m.dmem (InRange (xmssFrame m0) xmssKeccakFStack)
  kept : Kept m0.dmem m.dmem

end

public section

theorem rodata_rc_eq : tableAt data1Label rodata = rcBytes := by decide +kernel

end

end EthXmss.Proofs.Arm.KeccakF

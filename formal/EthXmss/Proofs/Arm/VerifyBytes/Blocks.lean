module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.VerifyBytes
meta import EthXmss.Asm.Arm.VerifyBytes

/-!
# Symbolic execution of AArch64 `verify_bytes` blocks

Every block is kept small enough to kernel-check in well under 150 ms, and never places two
read-only caller buffers in the same `Env`.
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

-- Sub-block splits for long straight-line blocks and two-stage pointer loads
def b0a : List Directive := VerifyBytes.b0.take 11
def b0b : List Directive := VerifyBytes.b0.drop 11

def b8a : List Directive := VerifyBytes.b8.take 48
def b8b : List Directive := (VerifyBytes.b8.drop 48).take 48
def b8c : List Directive := (VerifyBytes.b8.drop 96).take 48
def b8d : List Directive := VerifyBytes.b8.drop 144

def b9a : List Directive := VerifyBytes.b9.take 46
def b9b : List Directive := (VerifyBytes.b9.drop 46).take 46
def b9c : List Directive := VerifyBytes.b9.drop 92

def b37a : List Directive := VerifyBytes.b37.take 2
def b37b : List Directive := VerifyBytes.b37.drop 2

def b46a : List Directive := VerifyBytes.b46.take 2
def b46b : List Directive := VerifyBytes.b46.drop 2

def b48a : List Directive := VerifyBytes.b48.take 2
def b48b : List Directive := VerifyBytes.b48.drop 2

private theorem infix_take {xs ys : List Directive} {off : Nat}
    (h : xs.IsInfixAt ys off) (n : Nat) : (xs.take n).IsInfixAt ys off := by
  obtain ⟨t, ht⟩ := h
  exact ⟨xs.drop n ++ t, by rw [← List.append_assoc, List.take_append_drop, ht]⟩

private theorem infix_drop {xs ys : List Directive} {off : Nat}
    (h : xs.IsInfixAt ys off) {n : Nat} (hn : n ≤ xs.length) :
    (xs.drop n).IsInfixAt ys (off + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

theorem b0a_in_code : b0a.IsInfixAt VerifyBytes.code VerifyBytes.b0Offset :=
  infix_take VerifyBytes.b0_in_code 11
theorem b0b_in_code : b0b.IsInfixAt VerifyBytes.code (VerifyBytes.b0Offset + 11) :=
  infix_drop VerifyBytes.b0_in_code (by rw [VerifyBytes.b0_length]; decide)

theorem b8a_in_code : b8a.IsInfixAt VerifyBytes.code VerifyBytes.b8Offset :=
  infix_take VerifyBytes.b8_in_code 48
theorem b8b_in_code : b8b.IsInfixAt VerifyBytes.code (VerifyBytes.b8Offset + 48) :=
  infix_take (infix_drop VerifyBytes.b8_in_code (by rw [VerifyBytes.b8_length]; decide)) 48
theorem b8c_in_code : b8c.IsInfixAt VerifyBytes.code (VerifyBytes.b8Offset + 96) :=
  infix_take (infix_drop VerifyBytes.b8_in_code (by rw [VerifyBytes.b8_length]; decide)) 48
theorem b8d_in_code : b8d.IsInfixAt VerifyBytes.code (VerifyBytes.b8Offset + 144) :=
  infix_drop VerifyBytes.b8_in_code (by rw [VerifyBytes.b8_length]; decide)

theorem b9a_in_code : b9a.IsInfixAt VerifyBytes.code VerifyBytes.b9Offset :=
  infix_take VerifyBytes.b9_in_code 46
theorem b9b_in_code : b9b.IsInfixAt VerifyBytes.code (VerifyBytes.b9Offset + 46) :=
  infix_take (infix_drop VerifyBytes.b9_in_code (by rw [VerifyBytes.b9_length]; decide)) 46
theorem b9c_in_code : b9c.IsInfixAt VerifyBytes.code (VerifyBytes.b9Offset + 92) :=
  infix_drop VerifyBytes.b9_in_code (by rw [VerifyBytes.b9_length]; decide)

theorem b37a_in_code : b37a.IsInfixAt VerifyBytes.code VerifyBytes.b37Offset :=
  infix_take VerifyBytes.b37_in_code 2
theorem b37b_in_code : b37b.IsInfixAt VerifyBytes.code (VerifyBytes.b37Offset + 2) :=
  infix_drop VerifyBytes.b37_in_code (by rw [VerifyBytes.b37_length]; decide)

theorem b46a_in_code : b46a.IsInfixAt VerifyBytes.code VerifyBytes.b46Offset :=
  infix_take VerifyBytes.b46_in_code 2
theorem b46b_in_code : b46b.IsInfixAt VerifyBytes.code (VerifyBytes.b46Offset + 2) :=
  infix_drop VerifyBytes.b46_in_code (by rw [VerifyBytes.b46_length]; decide)

theorem b48a_in_code : b48a.IsInfixAt VerifyBytes.code VerifyBytes.b48Offset :=
  infix_take VerifyBytes.b48_in_code 2
theorem b48b_in_code : b48b.IsInfixAt VerifyBytes.code (VerifyBytes.b48Offset + 2) :=
  infix_drop VerifyBytes.b48_in_code (by rw [VerifyBytes.b48_length]; decide)

-- Symbolic initial states
def sNil   : SState := init [] .sp
def sProl  : SState := init [(2768, true)] (.ptr 0 2768)
def sFrm   : SState := init [(2768, true)] (.ptr 0 0)
def sB0b   : SState := init [(2768, true), (24, false)] (.ptr 0 0) [(.X8, .ptr 1 0), (.X3, .ptr 1 0)]
def sB7    : SState := init [(1, false), (4, false)] .sp [(.X21, .ptr 0 0)] [] []
  [(.bin .add .W64 (.reg .X19) (.reg .X8), (1, 0))]
def sB12   : SState := init [(20, true), (20, false), (1, false)] (.ptr 0 (-2272))
  [(.X27, .ptr 2 0)] [] [] [(.bin .add .W64 (.reg .X26) (.reg .X25), (1, 0))]
def sB24   : SState := init [(2768, true)] (.ptr 0 0) [(.X23, .ptr 0 560)]
def sB37Ev : SState := (init [(2768, true)] (.ptr 0 0) [(.X22, .ptr 0 2640)]).setFlags
  ⟨.flagN, .lit true, .flagC, .flagV⟩
def sB37Od : SState := (init [(2768, true), (20, false)] (.ptr 0 0)
  [(.X22, .ptr 0 2640), (.X21, .ptr 1 0)]).setFlags
  ⟨.flagN, .lit false, .flagC, .flagV⟩
def sB43   : SState := init [(2768, true)] (.ptr 0 0) [(.X23, .ptr 0 552)]
def sOut   : SState := init [(8, false)] .sp [(.X9, .ptr 0 0)]

sym_block vb_b0a  := exec b0a sProl
sym_block vb_b0b  := exec b0b sB0b
sym_block vb_b1   := exec VerifyBytes.b1 sNil
sym_block vb_b2   := exec VerifyBytes.b2 sNil
sym_block vb_b3   := exec VerifyBytes.b3 sNil
sym_block vb_b4   := exec VerifyBytes.b4 sNil
sym_block vb_b5   := exec VerifyBytes.b5 sFrm
sym_block vb_b6   := exec VerifyBytes.b6 sNil
sym_block vb_b7   := exec VerifyBytes.b7 sB7
sym_block vb_b8a  := exec b8a sFrm
sym_block vb_b8b  := exec b8b sFrm
sym_block vb_b8c  := exec b8c sFrm
sym_block vb_b8d  := exec b8d sFrm
sym_block vb_b9a  := exec b9a sFrm
sym_block vb_b9b  := exec b9b sFrm
sym_block vb_b9c  := exec b9c sFrm
sym_block vb_b10  := exec VerifyBytes.b10 sFrm
sym_block vb_b11  := exec VerifyBytes.b11 sNil
sym_block vb_b12  := exec VerifyBytes.b12 sB12
sym_block vb_b13  := exec VerifyBytes.b13 sFrm
sym_block vb_b14  := exec VerifyBytes.b14 sNil
sym_block vb_b15  := exec VerifyBytes.b15 sNil
sym_block vb_b16  := exec VerifyBytes.b16 sNil
sym_block vb_b17  := exec VerifyBytes.b17 sNil
sym_block vb_b18  := exec VerifyBytes.b18 sFrm
sym_block vb_b19  := exec VerifyBytes.b19 sFrm
sym_block vb_b20  := exec VerifyBytes.b20 sNil
sym_block vb_b21  := exec VerifyBytes.b21 sNil
sym_block vb_b22  := exec VerifyBytes.b22 sNil
sym_block vb_b23  := exec VerifyBytes.b23 sNil
sym_block vb_b24  := exec VerifyBytes.b24 sB24
sym_block vb_b25  := exec VerifyBytes.b25 sFrm
sym_block vb_b26  := exec VerifyBytes.b26 sNil
sym_block vb_b27  := exec VerifyBytes.b27 sNil
sym_block vb_b28  := exec VerifyBytes.b28 sNil
sym_block vb_b29  := exec VerifyBytes.b29 sNil
sym_block vb_b30  := exec VerifyBytes.b30 sFrm
sym_block vb_b31  := exec VerifyBytes.b31 sFrm
sym_block vb_b32  := exec VerifyBytes.b32 sNil
sym_block vb_b33  := exec VerifyBytes.b33 sNil
sym_block vb_b34  := exec VerifyBytes.b34 sNil
sym_block vb_b35  := exec VerifyBytes.b35 sNil
sym_block vb_b36  := exec VerifyBytes.b36 sFrm
sym_block vb_b37a := exec b37a sNil
sym_block vb_b37b_even := exec b37b sB37Ev
sym_block vb_b37b_odd  := exec b37b sB37Od
sym_block vb_b38  := exec VerifyBytes.b38 sFrm
sym_block vb_b39  := exec VerifyBytes.b39 sNil
sym_block vb_b40  := exec VerifyBytes.b40 sNil
sym_block vb_b41  := exec VerifyBytes.b41 sNil
sym_block vb_b42  := exec VerifyBytes.b42 sNil
sym_block vb_b43  := exec VerifyBytes.b43 sB43
sym_block vb_b44  := exec VerifyBytes.b44 sNil
sym_block vb_b45  := exec VerifyBytes.b45 sFrm
sym_block vb_b46a := exec b46a sFrm
sym_block vb_b46b := exec b46b sOut
sym_block vb_b47  := exec VerifyBytes.b47 sFrm
sym_block vb_b48a := exec b48a sFrm
sym_block vb_b48b := exec b48b sOut

end

end EthXmss.Proofs.Arm.VerifyBytes

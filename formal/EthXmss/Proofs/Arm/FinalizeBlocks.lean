module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.Finalize
meta import EthXmss.Asm.Arm.Finalize

/-!
# Symbolic execution of AArch64 `Hasher::finalize` blocks
-/

namespace EthXmss.Proofs.Arm.Finalize

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def b1a : List Directive := Finalize.b1.take 4
def b1b : List Directive := Finalize.b1.drop 4

def sB0 : SState := init [(32, true), (344, false)] (.ptr 0 32) [(.X1, .ptr 1 0)]
def sB1a : SState := init [(1, false)] .sp [(.X21, .ptr 0 (-200))]
def sB1b : SState := init [(344, false)] .sp [(.X19, .ptr 0 0)]
def sB2 : SState := init [(8, false), (8, false)] .sp [] [] []
  [(.bin .add .W64 (.reg .X19) (.reg .X8), (0, 0)),
   (.bin .add .W64 (.bin .add .W64 (.reg .X19) (.reg .X8)) (.lit 200), (1, 0))]
def sB3 : SState := init [] .sp
def sB4 : SState := init [(32, true)] (.ptr 0 0)

sym_block fin_b0 := exec Finalize.b0 sB0
sym_block fin_b1a := exec b1a sB1a
sym_block fin_b1b := exec b1b sB1b
sym_block fin_b2 := exec Finalize.b2 sB2
sym_block fin_b3 := exec Finalize.b3 sB3
sym_block fin_b4 := exec Finalize.b4 sB4

end

end EthXmss.Proofs.Arm.Finalize

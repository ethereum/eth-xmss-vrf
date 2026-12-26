module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.KeccakF
meta import EthXmss.Asm.Arm.KeccakF
public import EthXmss.Asm.Arm.Rodata
meta import EthXmss.Asm.Arm.Rodata

/-!
# Symbolic execution of AArch64 `keccak_f` blocks for leanXMSS

Splits the 159-directive round body `KeccakF.b1` at index 75 (right after the last Theta XOR)
into `thetaBody` and `restBody` so symbolic execution and algebraic lane verification stay fast.
-/

namespace EthXmss.Proofs.Arm.KeccakF

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def b1a := KeccakF.b1.take 75
def b1b := KeccakF.b1.drop 75

def startPro : SState := init [(192, true), (200, false)] (.ptr 0 192) [(.X0, .ptr 1 0)]
def startTheta : SState := init [(192, true)] (.ptr 0 0) [(.X8, .var 0)] [] [(.var 0, 185)]
def startRest : SState :=
  init [(192, true), (192, false)] (.ptr 0 0) [(.X10, .var 0)] [(data1Label, 1)] [(.var 0, 185)]
def startEpi : SState := init [(192, true), (200, false)] (.ptr 0 0) [] [] [] [(.load 0 0 8, 1, 0)]

sym_block prologue := exec KeccakF.b0 startPro
sym_block thetaBody := exec b1a startTheta
sym_block restBody := exec b1b startRest
sym_block epilogue := exec KeccakF.b2 startEpi

end

end EthXmss.Proofs.Arm.KeccakF

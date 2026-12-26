module

public import EthXmss.Asm.X64.KeccakF
public import EthXmss.Asm.X64.Rodata
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthXmss.Asm.X64.KeccakF
public meta import EthXmss.Asm.X64.Rodata

/-!
# Symbolic execution of leanXMSS's x86-64 `keccak_f` blocks

The round body `b1` is split at instruction 92 (right after Theta completes all 25 `t(j)` values
and rotates `t(18)` into `%rbp`) so Theta and Rho+Pi+Chi+Iota each execute symbolically on
tiny flat trees.
-/

namespace EthXmss.Proofs.X64.KeccakF

open EthXmss.Model.X64.Sym EthXmss.Asm.X64.Xmss

set_option Elab.async false

@[expose] public section

/-- Prologue start: region 0 is 280-byte frame (272 below RSP + 8 ret addr), region 1 is 200-byte state. -/
def startPro : SState := init [280, 200] [(.rsp, .ptr 0 272), (.rdi, .ptr 1 0)]

/-- Theta half start: region 0 is 280-byte frame. -/
def startTheta : SState := init [280] [(.rsp, .ptr 0 0)]

/-- Rho+Pi+Chi+Iota half start: region 0 is 280-byte frame, region 1 is 8-byte current round constant. -/
def startRest : SState :=
  init [280, 8] [(.rsp, .ptr 0 0)] [] []
    [(.bin .add .W64 (.load 0 216 8) (.label data1Label), 1, 0)]

/-- Epilogue start: region 0 is 280-byte frame, region 1 is 200-byte state via frame offset 168. -/
def startEpi : SState := init [280, 200] [(.rsp, .ptr 0 0)] [] [] [(.load 0 168 8, 1, 0)]

def thetaHalf : List Directive := KeccakF.b1.take 92
def restHalf  : List Directive := KeccakF.b1.drop 92

end

sym_block prologue := exec KeccakF.b0 startPro
sym_block thetaBody := exec thetaHalf startTheta
sym_block restBody := exec restHalf startRest
sym_block epilogue := exec KeccakF.b2 startEpi

end EthXmss.Proofs.X64.KeccakF

module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.Memcmp
meta import EthXmss.Asm.Arm.Memcmp
public import EthXmss.Asm.Arm.Memcpy
meta import EthXmss.Asm.Arm.Memcpy
public import EthXmss.Asm.Arm.Memset
meta import EthXmss.Asm.Arm.Memset

/-!
# Symbolic execution of AArch64 `memcmp`, `memcpy`, and `memset` blocks for leanXMSS
-/

namespace EthXmss.Proofs.Arm.Mem

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def sNone : SState := init [] .sp
def sCmpByte : SState := init [(1, false), (1, false)] .sp [(.X0, .ptr 0 0), (.X1, .ptr 1 0)]
def sCpyByte : SState := init [(1, false), (1, false)] .sp [(.X8, .ptr 0 0), (.X1, .ptr 1 0)]
def sSetByte : SState := init [(1, false)] .sp [(.X8, .ptr 0 0)]

sym_block cmp_e0 := exec Memcmp.b0 sNone
sym_block cmp_e1 := exec Memcmp.b1 sCmpByte
sym_block cmp_e2 := exec Memcmp.b2 sNone
sym_block cmp_e3 := exec Memcmp.b3 sNone
sym_block cmp_e4 := exec Memcmp.b4 sNone

sym_block cpy_e0 := exec Memcpy.b0 sNone
sym_block cpy_e1 := exec Memcpy.b1 sNone
sym_block cpy_e2 := exec Memcpy.b2 sCpyByte
sym_block cpy_e3 := exec Memcpy.b3 sNone

sym_block set_e0 := exec Memset.b0 sNone
sym_block set_e1 := exec Memset.b1 sNone
sym_block set_e2 := exec Memset.b2 sSetByte
sym_block set_e3 := exec Memset.b3 sNone

end

end EthXmss.Proofs.Arm.Mem

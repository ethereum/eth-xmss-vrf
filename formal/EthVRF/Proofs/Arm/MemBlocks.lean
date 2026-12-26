module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.Memcmp
meta import EthVRF.Asm.Arm.Memcmp
public import EthVRF.Asm.Arm.Memcpy
meta import EthVRF.Asm.Arm.Memcpy
public import EthVRF.Asm.Arm.Memset
meta import EthVRF.Asm.Arm.Memset

/-!
# Symbolic execution of AArch64 `memcmp`, `memcpy`, and `memset` blocks
-/

namespace EthVRF.Proofs.Arm.Mem

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sNone : SState := init [] .sp
def sCmpByte : SState := init [(1, false), (1, false)] .sp [(.X0, .ptr 0 0), (.X1, .ptr 1 0)]
def sCpyByte : SState := init [(1, false), (1, false)] .sp [(.X8, .ptr 0 0), (.X1, .ptr 1 0)]
def sSet4 : SState := init [(4, false)] .sp [(.X9, .ptr 0 3)]
def sSet1 : SState := init [(1, false)] .sp [(.X8, .ptr 0 0)]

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
sym_block set_e2 := exec Memset.b2 sNone
sym_block set_e3 := exec Memset.b3 sNone
sym_block set_e4 := exec Memset.b4 sSet4
sym_block set_e5 := exec Memset.b5 sNone
sym_block set_e6 := exec Memset.b6 sNone
sym_block set_e7 := exec Memset.b7 sSet1
sym_block set_e8 := exec Memset.b8 sNone

end

end EthVRF.Proofs.Arm.Mem

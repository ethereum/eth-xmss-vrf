module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.XmssVerify
meta import EthXmss.Asm.Arm.XmssVerify

/-!
# Symbolic execution of AArch64 `xmss_verify` blocks
-/

namespace EthXmss.Proofs.Arm.XmssVerify

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def sNil : SState := init [] .sp
def sB9  : SState := init [(48, true)] (.ptr 0 48)
def sB10 : SState := init [(48, true)] (.ptr 0 0)

sym_block xv_b0  := exec XmssVerify.b0  sNil
sym_block xv_b1  := exec XmssVerify.b1  sNil
sym_block xv_b2  := exec XmssVerify.b2  sNil
sym_block xv_b3  := exec XmssVerify.b3  sNil
sym_block xv_b4  := exec XmssVerify.b4  sNil
sym_block xv_b5  := exec XmssVerify.b5  sNil
sym_block xv_b6  := exec XmssVerify.b6  sNil
sym_block xv_b7  := exec XmssVerify.b7  sNil
sym_block xv_b8  := exec XmssVerify.b8  sNil
sym_block xv_b9  := exec XmssVerify.b9  sB9
sym_block xv_b10 := exec XmssVerify.b10 sB10
sym_block xv_b11 := exec XmssVerify.b11 sNil
sym_block xv_b12 := exec XmssVerify.b12 sNil
sym_block xv_b13 := exec XmssVerify.b13 sNil
sym_block xv_b14 := exec XmssVerify.b14 sNil
sym_block xv_b15 := exec XmssVerify.b15 sNil
sym_block xv_b16 := exec XmssVerify.b16 sNil

end

end EthXmss.Proofs.Arm.XmssVerify

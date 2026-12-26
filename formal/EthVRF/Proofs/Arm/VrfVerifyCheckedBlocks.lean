module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.VrfVerifyChecked
meta import EthVRF.Asm.Arm.VrfVerifyChecked

/-!
# Symbolic execution of AArch64 `vrf_verify_checked` blocks
-/

namespace EthVRF.Proofs.Arm.VrfVerifyChecked

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sNone : SState := init [] .sp
def sCall : SState := init [(16, true)] (.ptr 0 16)
def sPost : SState := init [(16, true)] (.ptr 0 0)

sym_block chk_b0 := exec VrfVerifyChecked.b0 sNone
sym_block chk_b1 := exec VrfVerifyChecked.b1 sNone
sym_block chk_b2 := exec VrfVerifyChecked.b2 sNone
sym_block chk_b3 := exec VrfVerifyChecked.b3 sNone
sym_block chk_b4 := exec VrfVerifyChecked.b4 sNone
sym_block chk_b5 := exec VrfVerifyChecked.b5 sNone
sym_block chk_b6 := exec VrfVerifyChecked.b6 sCall
sym_block chk_b7 := exec VrfVerifyChecked.b7 sPost
sym_block chk_b8 := exec VrfVerifyChecked.b8 sNone
sym_block chk_b9 := exec VrfVerifyChecked.b9 sNone
sym_block chk_b10 := exec VrfVerifyChecked.b10 sNone
sym_block chk_b11 := exec VrfVerifyChecked.b11 sNone

end

end EthVRF.Proofs.Arm.VrfVerifyChecked

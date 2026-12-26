module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.VrfVerify
meta import EthVRF.Asm.Arm.VrfVerify
public import EthVRF.Asm.Arm.Rodata
meta import EthVRF.Asm.Arm.Rodata

/-!
# Symbolic execution of AArch64 `vrf_verify` blocks
-/

namespace EthVRF.Proofs.Arm.VrfVerify

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sB0 : SState := init [(1552, true)] (.ptr 0 1552)
def sB1 : SState := init [(1552, true)] (.ptr 0 0)
def sB2 : SState := init [(1552, true)] (.ptr 0 0)
def sB3 : SState := init [(1552, true)] (.ptr 0 0)
def sB4 : SState := init [(1552, true)] (.ptr 0 0)
def sB5 : SState := init [(1552, true)] (.ptr 0 0)
def sB6 : SState := init [(1552, true)] (.ptr 0 0)
def sB7 : SState := init [] .sp
def sB8 : SState := init [(1552, true)] (.ptr 0 0)
def sB9 : SState := init [(1552, true)] (.ptr 0 0)

sym_block vrf_b0 := exec VrfVerify.b0 sB0
sym_block vrf_b1 := exec VrfVerify.b1 sB1
sym_block vrf_b2 := exec VrfVerify.b2 sB2
sym_block vrf_b3 := exec VrfVerify.b3 sB3
sym_block vrf_b4 := exec VrfVerify.b4 sB4
sym_block vrf_b5 := exec VrfVerify.b5 sB5
sym_block vrf_b6 := exec VrfVerify.b6 sB6
sym_block vrf_b7 := exec VrfVerify.b7 sB7
sym_block vrf_b8 := exec VrfVerify.b8 sB8
sym_block vrf_b9 := exec VrfVerify.b9 sB9

end

end EthVRF.Proofs.Arm.VrfVerify

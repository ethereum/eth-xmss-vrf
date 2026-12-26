module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.Update
meta import EthVRF.Asm.Arm.Update

/-!
# Symbolic execution of AArch64 `Hasher::update` short-input path blocks

For short inputs (`0 < len ∧ pos + len < 136`), execution follows the straight-line path:
`b0 → b1 → b3 → b6 (bl memcpy) → b7 → b2 → b12 → b13 (ret)`.
-/

namespace EthVRF.Proofs.Arm.Update

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sB0 : SState := init [(344, false)] .sp [(.X0, .ptr 0 0)]
def sB1 : SState := init [(64, true)] (.ptr 0 64)
def sB3 : SState := init [] .sp
def sB6 : SState := init [] .sp
def sB7 : SState := init [(344, false)] .sp [(.X20, .ptr 0 0)]
def sB2 : SState := init [] .sp
def sB12 : SState := init [(64, true)] (.ptr 0 0)
def sB13 : SState := init [] .sp

sym_block upd_b0 := exec Update.b0 sB0
sym_block upd_b1 := exec Update.b1 sB1
sym_block upd_b3 := exec Update.b3 sB3
sym_block upd_b6 := exec Update.b6 sB6
sym_block upd_b7 := exec Update.b7 sB7
sym_block upd_b2 := exec Update.b2 sB2
sym_block upd_b12 := exec Update.b12 sB12
sym_block upd_b13 := exec Update.b13 sB13

end

end EthVRF.Proofs.Arm.Update

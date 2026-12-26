module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.Update
meta import EthXmss.Asm.Arm.Update

/-!
# Symbolic execution of AArch64 `Hasher::update` blocks (full multi-block loop)
-/

namespace EthXmss.Proofs.Arm.Update

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def sB0 : SState := init [(344, false)] .sp [(.X0, .ptr 0 0)]
def sB1 : SState := init [(64, true)] (.ptr 0 64)
def sB2 : SState := init [] .sp
def sB3 : SState := init [] .sp
def sB6 : SState := init [] .sp
def sB7 : SState := init [(344, false)] .sp [(.X20, .ptr 0 0)]
def sB8 : SState := init [] .sp
def sB9 : SState := init [(8, false), (8, false)] .sp [] [] []
  [(.bin .add .W64 (.reg .X20) (.reg .X8), (0, 0)),
   (.bin .add .W64 (.bin .add .W64 (.reg .X20) (.reg .X8)) (.lit 200), (1, 0))]
def sB10 : SState := init [] .sp
def sB11 : SState := init [(344, false)] .sp [(.X20, .ptr 0 0)]
def sB12 : SState := init [(64, true)] (.ptr 0 0)
def sB13 : SState := init [] .sp

sym_block upd_b0 := exec Update.b0 sB0
sym_block upd_b1 := exec Update.b1 sB1
sym_block upd_b2 := exec Update.b2 sB2
sym_block upd_b3 := exec Update.b3 sB3
sym_block upd_b6 := exec Update.b6 sB6
sym_block upd_b7 := exec Update.b7 sB7
sym_block upd_b8 := exec Update.b8 sB8
sym_block upd_b9 := exec Update.b9 sB9
sym_block upd_b10 := exec Update.b10 sB10
sym_block upd_b11 := exec Update.b11 sB11
sym_block upd_b12 := exec Update.b12 sB12
sym_block upd_b13 := exec Update.b13 sB13

end

end EthXmss.Proofs.Arm.Update

module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.Hash
meta import EthXmss.Asm.Arm.Hash

/-!
# Symbolic execution of AArch64 `keccak::scalar::hash` blocks
-/

namespace EthXmss.Proofs.Arm.Hash

open EthXmss.Model.Arm.Sym EthXmss.Asm.Arm.Xmss

set_option Elab.async false

@[expose] public section

def sB0 : SState := init [(384, true)] (.ptr 0 384)
def sB1 : SState := init [(384, true)] (.ptr 0 0)
def sB2 : SState := init [(384, true)] (.ptr 0 0)
def sB3 : SState := init [(384, true)] (.ptr 0 0)

sym_block hash_b0 := exec Hash.b0 sB0
sym_block hash_b1 := exec Hash.b1 sB1
sym_block hash_b2 := exec Hash.b2 sB2
sym_block hash_b3 := exec Hash.b3 sB3

end

end EthXmss.Proofs.Arm.Hash

module

public import EthXmss.Asm.X64.Hash
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthXmss.Asm.X64.Hash

/-!
# Symbolic execution of leanXMSS's x86-64 `keccak::scalar::hash` blocks
-/

namespace EthXmss.Proofs.X64.Hash

open EthXmss.Model.X64.Sym EthXmss.Asm.X64.Xmss

set_option Elab.async false

@[expose] public section

/-- Frame is 392 bytes: 8 callee ret + 352 local (`[8..352)` is 344B hasher) + 24 saved + 8 ret addr. -/
def startB0 : SState :=
  (init [392, 8] [(.rsp, .ptr 0 384)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def startB1 : SState := init [392] [(.rsp, .ptr 0 8)]
def startB2 : SState := init [392] [(.rsp, .ptr 0 8)]
def startB3 : SState := init [384] [(.rsp, .ptr 0 0)]

end

sym_block hash_b0 := exec Hash.b0 startB0
sym_block hash_b1 := exec Hash.b1 startB1
sym_block hash_b2 := exec Hash.b2 startB2
sym_block hash_b3 := exec Hash.b3 startB3

end EthXmss.Proofs.X64.Hash

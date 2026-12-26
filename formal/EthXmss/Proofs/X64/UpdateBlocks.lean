module

public import EthXmss.Asm.X64.Update
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthXmss.Asm.X64.Update

/-!
# Symbolic execution of leanXMSS's x86-64 `Hasher::update` blocks (full multi-block loop)
-/

namespace EthXmss.Proofs.X64.Update

open EthXmss.Model.X64.Sym EthXmss.Asm.X64.Xmss

set_option Elab.async false

@[expose] public section

/-- Frame is 64 bytes: 56 bytes below entry RSP (7 pushes) + 8-byte return address. -/
def startB0 : SState := init [64, 344] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]
def startB1 : SState :=
  (init [8] [] [] [] [(.gotSlot "memcpy", 0, 0)]).withKnownBytes 0 0 8 (.label "memcpy")
def startB3 : SState := init []
def startB4 : SState := init []
def startB8 : SState := init [72] [(.rsp, .ptr 0 8), (.rbp, .label "memcpy")]
def startB9 : SState := init [344] [(.r15, .ptr 0 0)]
def startB10 : SState := init [72, 344] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
def startB11 : SState := init [344] [(.r15, .ptr 0 0)]
def startB12 : SState := init [64] [(.rsp, .ptr 0 0)]

end

sym_block upd_b0 := exec Update.b0 startB0
sym_block upd_b1 := exec Update.b1 startB1
sym_block upd_b3 := exec Update.b3 startB3
sym_block upd_b4 := exec Update.b4 startB4
sym_block upd_b8 := exec Update.b8 startB8
sym_block upd_b9 := exec Update.b9 startB9
sym_block upd_b10 := exec Update.b10 startB10
sym_block upd_b11 := exec Update.b11 startB11
sym_block upd_b12 := exec Update.b12 startB12

end EthXmss.Proofs.X64.Update

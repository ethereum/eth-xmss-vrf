module

public import EthVRF.Asm.X64.Update
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.Update

/-!
# Symbolic execution of leanVRF's x86-64 `Hasher::update` short-input blocks
-/

namespace EthVRF.Proofs.X64.Update

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

/-- Frame is 64 bytes: 56 bytes below entry RSP (7 pushes) + 8-byte return address.
Region 0: 64B frame; Region 1: 344B hasher; Region 2: 8B GOT slot for `memcpy`. -/
def startB0 : SState := init [64, 344] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]
def startB1 : SState :=
  (init [8] [] [] [] [(.gotSlot "memcpy", 0, 0)]).withKnownBytes 0 0 8 (.label "memcpy")
def startB4 : SState := init []
def startB8 : SState := init [72] [(.rsp, .ptr 0 8), (.rbp, .label "memcpy")]
def startB9 : SState := init [344] [(.r15, .ptr 0 0)]
def startB3 : SState := init []
def startB12 : SState := init [64] [(.rsp, .ptr 0 0)]

end

sym_block upd_b0 := exec Update.b0 startB0
sym_block upd_b1 := exec Update.b1 startB1
sym_block upd_b4 := exec Update.b4 startB4
sym_block upd_b8 := exec Update.b8 startB8
sym_block upd_b9 := exec Update.b9 startB9
sym_block upd_b3 := exec Update.b3 startB3
sym_block upd_b12 := exec Update.b12 startB12

end EthVRF.Proofs.X64.Update

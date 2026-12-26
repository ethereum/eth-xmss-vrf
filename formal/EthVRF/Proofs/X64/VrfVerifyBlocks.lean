module

public import EthVRF.Asm.X64.VrfVerify
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.VrfVerify

/-!
# Symbolic execution of leanVRF's x86-64 `vrf_verify` blocks
-/

namespace EthVRF.Proofs.X64.VrfVerify

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

/-- `b0` split before `callq *memcpy@GOTPCREL(%rip)` so `pk` and the GOT slot never share an `Env`. -/
def b0a : List Directive := VrfVerify.b0.take (VrfVerify.b0.length - 1)
def b0b : List Directive := VrfVerify.b0.drop (VrfVerify.b0.length - 1)

/-- Region 0 is 1560 bytes `[stackBelow m0 1552, rspOf m0 + 8)`:
offset 0 = callee return slot, offset 8 = local `rsp`, offset 1552 = entry `rsp`. -/
def startB0a : SState :=
  init [1560, 40] [(.rsp, .ptr 0 1552), (.rdi, .ptr 1 0)]

def startB0b : SState :=
  (init [1560, 8] [(.rsp, .ptr 0 8)] [] []
    [(.gotSlot "memcpy", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

/-- After `memcpy(184(%rsp), proof+40, 1280)`: region 0 is 1560B frame, region 1 is 40B `proof[0..40]` at `r14`. -/
def startB1 : SState := init [1560, 40] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

def startB2 : SState := init [1560] [(.rsp, .ptr 0 8)]

def startB3 : SState := init [1560] [(.rsp, .ptr 0 8)]

def startB4 : SState := init [1560] [(.rsp, .ptr 0 8)]

def startB5 : SState :=
  (init [1560, 8] [(.rsp, .ptr 0 8)] [] []
    [(.gotSlot "memcmp", 1, 0)]).withKnownBytes 1 0 8 (.label "memcmp")

def startB6 : SState := init [1560] [(.rsp, .ptr 0 8)]

end

sym_block vrf_b0a := exec b0a startB0a
sym_block vrf_b0b := exec b0b startB0b
sym_block vrf_b1 := exec VrfVerify.b1 startB1
sym_block vrf_b2 := exec VrfVerify.b2 startB2
sym_block vrf_b3 := exec VrfVerify.b3 startB3
sym_block vrf_b4 := exec VrfVerify.b4 startB4
sym_block vrf_b5 := exec VrfVerify.b5 startB5
sym_block vrf_b6 := exec VrfVerify.b6 startB6

end EthVRF.Proofs.X64.VrfVerify

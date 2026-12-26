module

public import EthVRF.Asm.X64.VrfVerifyChecked
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.VrfVerifyChecked

/-!
# Symbolic execution of leanVRF's x86-64 `vrf_verify_checked` blocks
-/

namespace EthVRF.Proofs.X64.VrfVerifyChecked

open NativeRustcX64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

def sNone : SState := init []
def sRetOnly : SState := init [8] [(.rsp, .ptr 0 0)]
def sCall : SState :=
  (init [24, 8] [(.rsp, .ptr 0 16)] [] []
    [(.gotSlot "vrf_verify_unchecked", 1, 0)]).withKnownBytes 1 0 8 (.label "vrf_verify_unchecked")
def sAfterCall : SState := init [24] [(.rsp, .ptr 0 8)]

end

sym_block chk_b0 := exec VrfVerifyChecked.b0 sNone
sym_block chk_b1 := exec VrfVerifyChecked.b1 sNone
sym_block chk_b2 := exec VrfVerifyChecked.b2 sNone
sym_block chk_b3 := exec VrfVerifyChecked.b3 sNone
sym_block chk_b4 := exec VrfVerifyChecked.b4 sNone
sym_block chk_b5 := exec VrfVerifyChecked.b5 sNone
sym_block chk_b6 := exec VrfVerifyChecked.b6 sCall
sym_block chk_b7 := exec VrfVerifyChecked.b7 sAfterCall
sym_block chk_b8 := exec VrfVerifyChecked.b8 sNone
sym_block chk_b9 := exec VrfVerifyChecked.b9 sRetOnly
sym_block chk_b10 := exec VrfVerifyChecked.b10 sRetOnly

end EthVRF.Proofs.X64.VrfVerifyChecked

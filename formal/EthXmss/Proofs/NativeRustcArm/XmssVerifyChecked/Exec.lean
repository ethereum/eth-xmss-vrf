module

public import EthXmss.Proofs.Elf.Arm.Sym
public import EthXmss.Asm.Arm.Code.Xmss.XmssVerifyChecked
public meta import EthXmss.Asm.Arm.Code.Xmss.XmssVerifyChecked

/-!
# Symbolic execution of AArch64 `xmss_verify_checked` `xmss_verify_checked` blocks
-/

namespace NativeRustcArm.XmssVerifyCheckedProof

open NativeRustcArm.Xmss

open NativeRustcArm.Sym

@[expose] public section

/-- Register-only symbolic state (no data-memory accesses). -/
def sNone : SState := init [] .sp

/-- Wrapper prologue/call state: 16-byte frame below entry SP. -/
def sCall : SState := init [(16, true)] (.ptr 0 16)

/-- Wrapper epilogue state: 16-byte frame at SP. -/
def sAfterCall : SState := init [(16, true)] (.ptr 0 0)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block chk_b0 := exec XmssVerifyChecked.b0 sNone
sym_block chk_b1 := exec XmssVerifyChecked.b1 sNone
sym_block chk_b2 := exec XmssVerifyChecked.b2 sNone
sym_block chk_b3 := exec XmssVerifyChecked.b3 sNone
sym_block chk_b4 := exec XmssVerifyChecked.b4 sNone
sym_block chk_b5 := exec XmssVerifyChecked.b5 sNone
sym_block chk_b6 := exec XmssVerifyChecked.b6 sNone
sym_block chk_b7 := exec XmssVerifyChecked.b7 sNone
sym_block chk_b8 := exec XmssVerifyChecked.b8 sNone
sym_block chk_b9 := exec XmssVerifyChecked.b9 sCall
sym_block chk_b10 := exec XmssVerifyChecked.b10 sAfterCall
sym_block chk_b11 := exec XmssVerifyChecked.b11 sNone
sym_block chk_b12 := exec XmssVerifyChecked.b12 sNone
sym_block chk_b13 := exec XmssVerifyChecked.b13 sNone
sym_block chk_b14 := exec XmssVerifyChecked.b14 sNone
sym_block chk_b15 := exec XmssVerifyChecked.b15 sNone
sym_block chk_b16 := exec XmssVerifyChecked.b16 sNone

end NativeRustcArm.XmssVerifyCheckedProof

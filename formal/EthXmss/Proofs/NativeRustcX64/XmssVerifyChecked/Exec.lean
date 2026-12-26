module

public import EthXmss.Proofs.Elf.X64.Sym
public import EthXmss.Asm.X64.Code.Xmss.XmssVerifyChecked
public meta import EthXmss.Asm.X64.Code.Xmss.XmssVerifyChecked

/-!
# Symbolic execution of x86-64 `xmss_verify_checked` `xmss_verify_checked` blocks
-/

namespace NativeRustcX64.XmssVerifyCheckedProof

open NativeRustcX64.Xmss

open NativeRustcX64.Sym

@[expose] public section

/-- Register-only symbolic state (no data-memory accesses). -/
def sNone : SState := init []

/-- Return-only symbolic state: 8-byte return address at entry RSP. -/
def sRet : SState := init [8] [(.rsp, .ptr 0 0)]

/-- Wrapper call-site state: 24-byte frame (`[rsp - 16, rsp + 8)`, with `rsp` at offset 16)
and the 8-byte `xmss_verify_unchecked` GOT slot. -/
def sCall : SState :=
  (init [24, 8] [(.rsp, .ptr 0 16)]
    (aliases := [(.gotSlot "xmss_verify_unchecked", 1, 0)])).withKnownBytes 1 0 8 (.label "xmss_verify_unchecked")

/-- Post-call state: 24-byte frame with `rsp` at offset 8 (return address popped by callee). -/
def sAfterCall : SState := init [24] [(.rsp, .ptr 0 8)]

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
sym_block chk_b12 := exec XmssVerifyChecked.b12 sRet
sym_block chk_b13 := exec XmssVerifyChecked.b13 sRet
sym_block chk_b14 := exec XmssVerifyChecked.b14 sRet

end NativeRustcX64.XmssVerifyCheckedProof

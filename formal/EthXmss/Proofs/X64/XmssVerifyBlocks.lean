module

public import EthXmss.Asm.X64.XmssVerify
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthXmss.Asm.X64.XmssVerify

/-!
# Symbolic execution of leanXMSS's x86-64 `xmss_verify` blocks
-/

namespace EthXmss.Proofs.X64.XmssVerify

open EthXmss.Model.X64.Sym EthXmss.Asm.X64.Xmss

set_option Elab.async false

@[expose] public section

def sNone : SState := init []
def sRetOnly : SState := init [8] [(.rsp, .ptr 0 0)]
/-- `b9`: `subq $24, %rsp`, setup args (`rdi = rsp`, `rsi = pk`, `rcx = sig`), `callq verify_bytes`.
Region 0 = `[rsp0 - 32 .. rsp0 + 8)` (size 40); entry `rsp = ptr 0 32`. -/
def sCall : SState := init [40] [(.rsp, .ptr 0 32)]
/-- `b10`: `xorl %eax, %eax; cmpb $-1, (%rsp); setne %al; addq $24, %rsp; retq`.
Region 0 = `[rsp0 - 24 .. rsp0 + 8)` (size 32); entry `rsp = ptr 0 0`. -/
def sAfterCall : SState := init [32] [(.rsp, .ptr 0 0)]

end

sym_block xv_b0 := exec XmssVerify.b0 sNone
sym_block xv_b1 := exec XmssVerify.b1 sNone
sym_block xv_b2 := exec XmssVerify.b2 sNone
sym_block xv_b3 := exec XmssVerify.b3 sNone
sym_block xv_b4 := exec XmssVerify.b4 sNone
sym_block xv_b5 := exec XmssVerify.b5 sNone
sym_block xv_b6 := exec XmssVerify.b6 sNone
sym_block xv_b7 := exec XmssVerify.b7 sNone
sym_block xv_b8 := exec XmssVerify.b8 sNone
sym_block xv_b9 := exec XmssVerify.b9 sCall
sym_block xv_b10 := exec XmssVerify.b10 sAfterCall
sym_block xv_b11 := exec XmssVerify.b11 sNone
sym_block xv_b12 := exec XmssVerify.b12 sRetOnly
sym_block xv_b13 := exec XmssVerify.b13 sRetOnly
sym_block xv_b14 := exec XmssVerify.b14 sRetOnly

end EthXmss.Proofs.X64.XmssVerify

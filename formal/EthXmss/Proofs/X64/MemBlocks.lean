module

public import EthXmss.Proofs.NativeRustcX64.Mem.Common
meta import EthXmss.Proofs.NativeRustcX64.Mem.Common
public import EthXmss.Asm.X64.Memcmp
meta import EthXmss.Asm.X64.Memcmp
public import EthXmss.Asm.X64.Memcpy
meta import EthXmss.Asm.X64.Memcpy
public import EthXmss.Asm.X64.Memset
meta import EthXmss.Asm.X64.Memset

/-!
# Symbolic execution of leanXMSS's x86-64 `memcmp`, `memcpy`, and `memset` blocks
-/

namespace EthXmss.Proofs.X64.Mem

open NativeRustcX64.Sym NativeRustcX64.Mem EthXmss.Asm.X64.Xmss

@[expose] public section

set_option Elab.async false

def sNone : SState := init []
def sPush8 : SState := init [16] [(.rsp, .ptr 0 8)]
def sPopRet : SState := init [16] [(.rsp, .ptr 0 0)]
def sCmpLoop : SState := init [1, 1] [] [] [] [(ix .rdi .rcx, (0, 0)), (ix .rsi .rcx, (1, 0))]
def sCpyLoop : SState := init [1, 1] [] [] [] [(ix .rax .rcx, (0, 0)), (ix .rsi .rcx, (1, 0))]
def sSetLoop : SState := init [1] [] [] [] [(ix .rax .rcx, (0, 0))]

sym_block cmp_e0 := exec Memcmp.b0 sNone
sym_block cmp_e1 := exec Memcmp.b1 sPush8
sym_block cmp_e2 := exec Memcmp.b2 sCmpLoop
sym_block cmp_e3 := exec Memcmp.b3 sNone
sym_block cmp_e4 := exec Memcmp.b4 sPopRet
sym_block cmp_e5 := exec Memcmp.b5 sRet
sym_block cmp_e6 := exec Memcmp.b6 sPopRet

sym_block cpy_e0 := exec Memcpy.b0 sNone
sym_block cpy_e1 := exec Memcpy.b1 sPush8
sym_block cpy_e2 := exec Memcpy.b2 sCpyLoop
sym_block cpy_e3 := exec Memcpy.b3 sNone
sym_block cpy_e4 := exec Memcpy.b4 sRet

sym_block set_e0 := exec Memset.b0 sNone
sym_block set_e1 := exec Memset.b1 sPush8
sym_block set_e2 := exec Memset.b2 sSetLoop
sym_block set_e3 := exec Memset.b3 sNone
sym_block set_e4 := exec Memset.b4 sRet

end

end EthXmss.Proofs.X64.Mem

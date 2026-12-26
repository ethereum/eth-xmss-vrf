module

public import EthXmss.Proofs.NativeRustcX64.Mem.Common
meta import EthXmss.Proofs.NativeRustcX64.Mem.Common
public import EthVRF.Asm.X64.Memcmp
meta import EthVRF.Asm.X64.Memcmp
public import EthVRF.Asm.X64.Memcpy
meta import EthVRF.Asm.X64.Memcpy
public import EthVRF.Asm.X64.Memset
meta import EthVRF.Asm.X64.Memset

/-!
# Symbolic execution of leanVRF's x86-64 `memcmp`, `memcpy`, and `memset` blocks
-/

namespace EthVRF.Proofs.X64.Mem

open NativeRustcX64.Sym NativeRustcX64.Mem EthVRF.Asm.X64.Vrf

@[expose] public section

set_option Elab.async false

/-- No regions, every register its atom. -/
def sNone : SState := init []

def sCmpLoop : SState := init [1, 1] [] [] [] [(ix .rdi .rcx, (0, 0)), (ix .rsi .rcx, (1, 0))]
def sCpy4 : SState := init [4, 4] [] [] [] [(ix .rax .rdi, (0, 0)), (ix .rsi .rdi, (1, 0))]
def sCpy1 : SState := init [1, 1] [] [] [] [(ix .rdx .rdi, (0, 0)), (ix .rsi .rdi, (1, 0))]
def sSet8 : SState := init [8] [] [] [] [(ix .rax .rdi, (0, 0))]
def sSet1 : SState := init [1] [] [] [] [(ix .rdi .rdx, (0, 0))]

sym_block cmp_e0 := exec Memcmp.b0 sNone
sym_block cmp_e1 := exec Memcmp.b1 sNone
sym_block cmp_e2 := exec Memcmp.b2 sCmpLoop
sym_block cmp_e3 := exec Memcmp.b3 sNone
sym_block cmp_e4 := exec Memcmp.b4 sRet
sym_block cmp_e5 := exec Memcmp.b5 sRet

sym_block cpy_e0 := exec Memcpy.b0 sNone
sym_block cpy_e1 := exec Memcpy.b1 sNone
sym_block cpy_e2 := exec Memcpy.b2 sNone
sym_block cpy_e3 := exec Memcpy.b3 sNone
sym_block cpy_e4 := exec Memcpy.b4 sCpy4
sym_block cpy_e5 := exec Memcpy.b5 sNone
sym_block cpy_e6 := exec Memcpy.b6 sNone
sym_block cpy_e7 := exec Memcpy.b7 sCpy1
sym_block cpy_e8 := exec Memcpy.b8 sRet

sym_block set_e0 := exec Memset.b0 sNone
sym_block set_e1 := exec Memset.b1 sNone
sym_block set_e2 := exec Memset.b2 sNone
sym_block set_e3 := exec Memset.b3 sNone
sym_block set_e4 := exec Memset.b4 sSet8
sym_block set_e5 := exec Memset.b5 sNone
sym_block set_e6 := exec Memset.b6 sNone
sym_block set_e7 := exec Memset.b7 sSet1
sym_block set_e8 := exec Memset.b8 sRet

end

end EthVRF.Proofs.X64.Mem

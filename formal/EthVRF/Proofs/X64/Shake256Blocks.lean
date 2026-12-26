module

public import EthVRF.Asm.X64.Shake256
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.Shake256

/-!
# Symbolic execution of leanVRF's x86-64 `shake256` blocks

`b6` (padding + 17-word XOR + `callq keccak_f`) is split into:
- `b6a`: `xorb $31, 200(%rsp,%r15)` (1 instruction at dynamic byte offset)
- `b6b`: `xorb $-128, 335(%rsp)` (1 instruction at fixed byte offset 343)
- `b6c`: 17 pure `xorq` instructions + `callq keccak_f` (all 17 writes uniform 8-byte XORs)
-/

namespace EthVRF.Proofs.X64.Shake256

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

def startB0 : SState :=
  (init [744, 8] [(.rsp, .ptr 0 736)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

def startB1 : SState := init []

def startB2 : SState := init [744, 16] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]

def startB3 : SState := init []

def startB4 : SState :=
  (init [744, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

def startB5 : SState :=
  (init [744, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes 1 0 8 (.label "memset")

def startB6a : SState :=
  init [1] [] [] [] [(.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r15)) (.lit 200), 0, 0)]

def startB6b : SState := init [744] [(.rsp, .ptr 0 8)]

def startB6c : SState := init [744] [(.rsp, .ptr 0 8)]

def startB7 : SState := init [744, 40] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

def b6a : List Directive := Shake256.b6.take 1
def b6b : List Directive := (Shake256.b6.drop 1).take 1
def b6c : List Directive := Shake256.b6.drop 2
def b7  : List Directive := Shake256.code.drop (Shake256.b6Offset + Shake256.b6.length)

end

sym_block shk_b0 := exec Shake256.b0 startB0
sym_block shk_b1 := exec Shake256.b1 startB1
sym_block shk_b2 := exec Shake256.b2 startB2
sym_block shk_b3 := exec Shake256.b3 startB3
sym_block shk_b4 := exec Shake256.b4 startB4
sym_block shk_b5 := exec Shake256.b5 startB5
sym_block shk_b6a := exec b6a startB6a
sym_block shk_b6b := exec b6b startB6b
sym_block shk_b6c := exec b6c startB6c
sym_block shk_b7 := exec b7 startB7

end EthVRF.Proofs.X64.Shake256

module

public import EthXmss.Asm.X64.VerifyBytes
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthXmss.Asm.X64.VerifyBytes

/-!
# Symbolic execution of leanXMSS's x86-64 `verify_bytes` blocks

Splits the long unrolled codeword blocks (`b4`, `b5`) and dynamic-pointer blocks (`b0`, `b7`, `b8`,
`b23`) into small straight-line chunks so every `sym_block` elaborates and kernel-checks fast.
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model.X64.Sym EthXmss.Asm.X64.Xmss

set_option Elab.async false

@[expose] public section

-- Split `b0` (len 52) so each read-only input (`sig`, `pk`, `msg`, `gotSlot "memcpy"`) appears
-- in its own `Env` alongside the stack frame (never requiring disjointness between read-only inputs):
-- `b0a` (0..19): frame setup + `sig[0..24]`
-- `b0b` (19..32): `pk[0..40]`
-- `b0c` (32..47): `FRAME` + `msg[0..40]`
-- `b0d` (47..52): `callq *memcpy@GOTPCREL(%rip)`
def b0a : List Directive := VerifyBytes.b0.take 19
def b0b : List Directive := (VerifyBytes.b0.drop 19).take 13
def b0c : List Directive := (VerifyBytes.b0.drop 32).take 15
def b0d : List Directive := VerifyBytes.b0.drop 47

-- Split `b4` (len 230, 80-digit sum + bswap + cmp 160) at single-accumulator boundaries.
def b4a : List Directive := VerifyBytes.b4.take 46
def b4b : List Directive := (VerifyBytes.b4.drop 46).take 49
def b4c : List Directive := (VerifyBytes.b4.drop 95).take 58
def b4d : List Directive := (VerifyBytes.b4.drop 153).take 32
def b4e : List Directive := VerifyBytes.b4.drop 185

-- Split `b5` (len 157, 80-digit spill to 8(%rsp..88) + loop setup).
def b5a : List Directive := VerifyBytes.b5.take 44
def b5b : List Directive := (VerifyBytes.b5.drop 44).take 44
def b5c : List Directive := (VerifyBytes.b5.drop 88).take 44
def b5d : List Directive := VerifyBytes.b5.drop 132

-- Split `b7` (`.LVerifyBytes_7`, len 14) so `%rsi` is loaded before indexed store.
def b7a : List Directive := VerifyBytes.b7.take 7
def b7b : List Directive := VerifyBytes.b7.drop 7

-- Split `b8` (`.LVerifyBytes_4`, len 14) into digit load (2), index/ptr setup (3), chain value copy (9).
def b8a : List Directive := VerifyBytes.b8.take 2
def b8b : List Directive := (VerifyBytes.b8.drop 2).take 3
def b8c : List Directive := VerifyBytes.b8.drop 5

-- Split `b23` (`.LVerifyBytes_9`, len 35) into cmov pointer select (8), 40B copy (13), adrs+memset (14).
def b23a : List Directive := VerifyBytes.b23.take 8
def b23b : List Directive := (VerifyBytes.b23.drop 8).take 13
def b23c : List Directive := VerifyBytes.b23.drop 21

/-! ## Start states -/

-- Frame layout: `[0..8)` callee ret slot, `[8..2784)` local (`rsp` = ptr 0 8),
-- `[2784..2832)` 6 saved regs, `[2832..2840)` entry ret addr (entry `rsp` = ptr 0 2832).
-- Region 0 size = 2840 (covers callee ret slot through entry ret addr).
def sB0a : SState :=
  init [2840, 2264] [(.rsp, .ptr 0 2832), (.rcx, .ptr 1 0)]
def sB0b : SState :=
  init [2840, 40] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
def sB0c : SState :=
  init [2840, 40] [(.rsp, .ptr 0 8), (.rdx, .ptr 1 0)]
def sB0d : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")
def sB1 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB2 : SState := init [] []

-- `b3` (`.LVerifyBytes_1`): region 0 = 1B at `rsp + 160 + (rsi >>> 2)`, region 1 = 2B at `rsp + 200 + rsi`.
def sB3 : SState :=
  init [1, 2] [] [] []
    [(.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .shr .W64 (.reg .rsi) (.lit 2))) (.lit 160), 0, 0),
     (.bin .add .W64 (.reg .rsp) (.reg .rsi), 1, -200)]

def sB4 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB5 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB5d : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def sB6 : SState := init [] []

def sB7a : SState := init [2840] [(.rsp, .ptr 0 8)]
-- In `b7b`, region 0 = `[frm..frm+1176)` (rsp = ptr 0 0), region 1 = 20B at `rsp + rsi*4 + 1176`.
def sB7b : SState :=
  init [1176, 20] [(.rsp, .ptr 0 0)] [] []
    [(.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.reg .rsi) (.lit 4)), 1, -1176)]

-- In `b8a`, region 0 = 1B at `rsp + rax + 8`.
def sB8a : SState :=
  init [1] [] [] [] [(.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .rax)) (.lit 8), 0, 0)]
def sB8b : SState := init [2840] [(.rsp, .ptr 0 8)]
-- In `b8c`, region 0 = `frm`, region 1 = 20B at `rdx + rsi*4`.
def sB8c : SState :=
  init [2840, 20] [(.rsp, .ptr 0 8)] [] []
    [(.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rsi) (.lit 4)), 1, 0)]
def sB9 : SState := init [2840] [(.rsp, .ptr 0 8)]

-- `b10` calls `*%r15` where `r15 = .label "memset"`.
def sB10 : SState := init [2840] [(.rsp, .ptr 0 8), (.r15, .label "memset")]
def sB11 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB12 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB13 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB14 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB15 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB16 : SState := init [] []

def sB17 : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def sB18 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB19 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB20 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB21 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB22 : SState := init [2840] [(.rsp, .ptr 0 8)]

def sB23a : SState := init [] []
-- `b23b`: region 0 = `[frm+200..frm+240)` (`rsp` = ptr 0 (-200)), region 1 = `rcx` (20B), region 2 = `rax` (20B).
def sB23b : SState := init [40, 20, 20] [(.rsp, .ptr 0 (-200)), (.rcx, .ptr 1 0), (.rax, .ptr 2 0)]
def sB23c : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
def sB24 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB25 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB26 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB27 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB28 : SState := init [2840] [(.rsp, .ptr 0 8)]
def sB29 : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcmp", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcmp")
def sB30 : SState := init [] []
-- `b31` (`.LVerifyBytes_11`): writes 1B at `out` and 4B at `out+4`; region 0 = `frm`, region 1 = `out` (8B).
def sB31 : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)]).withKnownBytes 0 200 8 (.ptr 1 0)
def sB32 : SState := init [2832] [(.rsp, .ptr 0 0)]
-- `b33` (`.LVerifyBytes_12`): writes 1B at `out`; region 0 = `frm`, region 1 = `out` (8B).
def sB33 : SState :=
  (init [2840, 8] [(.rsp, .ptr 0 8)]).withKnownBytes 0 200 8 (.ptr 1 0)

end

sym_block vb_b0a := exec b0a sB0a
sym_block vb_b0b := exec b0b sB0b
sym_block vb_b0c := exec b0c sB0c
sym_block vb_b0d := exec b0d sB0d
sym_block vb_b1 := exec VerifyBytes.b1 sB1
sym_block vb_b2 := exec VerifyBytes.b2 sB2
sym_block vb_b3 := exec VerifyBytes.b3 sB3
sym_block vb_b4a := exec b4a sB4
sym_block vb_b4b := exec b4b sB4
sym_block vb_b4c := exec b4c sB4
sym_block vb_b4d := exec b4d sB4
sym_block vb_b4e := exec b4e sB4
sym_block vb_b5a := exec b5a sB5
sym_block vb_b5b := exec b5b sB5
sym_block vb_b5c := exec b5c sB5
sym_block vb_b5d := exec b5d sB5d
sym_block vb_b6 := exec VerifyBytes.b6 sB6
sym_block vb_b7a := exec b7a sB7a
sym_block vb_b7b := exec b7b sB7b
sym_block vb_b8a := exec b8a sB8a
sym_block vb_b8b := exec b8b sB8b
sym_block vb_b8c := exec b8c sB8c
sym_block vb_b9 := exec VerifyBytes.b9 sB9
sym_block vb_b10 := exec VerifyBytes.b10 sB10
sym_block vb_b11 := exec VerifyBytes.b11 sB11
sym_block vb_b12 := exec VerifyBytes.b12 sB12
sym_block vb_b13 := exec VerifyBytes.b13 sB13
sym_block vb_b14 := exec VerifyBytes.b14 sB14
sym_block vb_b15 := exec VerifyBytes.b15 sB15
sym_block vb_b16 := exec VerifyBytes.b16 sB16
sym_block vb_b17 := exec VerifyBytes.b17 sB17
sym_block vb_b18 := exec VerifyBytes.b18 sB18
sym_block vb_b19 := exec VerifyBytes.b19 sB19
sym_block vb_b20 := exec VerifyBytes.b20 sB20
sym_block vb_b21 := exec VerifyBytes.b21 sB21
sym_block vb_b22 := exec VerifyBytes.b22 sB22
sym_block vb_b23a := exec b23a sB23a
sym_block vb_b23b := exec b23b sB23b
sym_block vb_b23c := exec b23c sB23c
sym_block vb_b24 := exec VerifyBytes.b24 sB24
sym_block vb_b25 := exec VerifyBytes.b25 sB25
sym_block vb_b26 := exec VerifyBytes.b26 sB26
sym_block vb_b27 := exec VerifyBytes.b27 sB27
sym_block vb_b28 := exec VerifyBytes.b28 sB28
sym_block vb_b29 := exec VerifyBytes.b29 sB29
sym_block vb_b30 := exec VerifyBytes.b30 sB30
sym_block vb_b31 := exec VerifyBytes.b31 sB31
sym_block vb_b32 := exec VerifyBytes.b32 sB32
sym_block vb_b33 := exec VerifyBytes.b33 sB33

end EthXmss.Proofs.X64.VerifyBytes

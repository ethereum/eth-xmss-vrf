module

import Kraken.X64.PrintATT
import EthXmss.Asm.X64.Memcmp
import EthXmss.Asm.X64.Memcpy
import EthXmss.Asm.X64.Memset
import EthXmss.Asm.X64.KeccakF
import EthXmss.Asm.X64.Update
import EthXmss.Asm.X64.Finalize
import EthXmss.Asm.X64.Hash
import EthXmss.Asm.X64.XmssVerify
import EthXmss.Asm.X64.VerifyBytes
import EthXmss.Asm.X64.Rodata

/-!
# `print-rustc-code-x64`

Writes the ingested x86-64 leanXMSS verifier program (all 9 functions plus `.rodata`) using
Kraken's AT&T printer (`Kraken.X64.ATT.directive`), so `formal/scripts/faithful.sh` can check
byte-for-byte + relocation identity against `formal/verified_asm/xmss-verify-x86_64.s`.
-/

open EthXmss.Asm.X64.Xmss

def printWithSections (ds : Program) (opens : String → Option String) : Except String String := do
  let mut out := ""
  let mut opened := false
  for d in ds do
    if let .label l := d then
      if let some s := opens l then
        out := out ++ s
        opened := true
    unless opened do throw "a directive before the first section"
    let indent := match d with | .label _ => "" | _ => "\t"
    out := out ++ indent ++ Kraken.X64.ATT.directive d ++ "\n"
  return out

def allCode : Program :=
  List.flatten [
    Memcmp.code, Memcpy.code, Memset.code,
    XmssVerify.code,
    Update.code, KeccakF.code, Hash.code, Finalize.code, VerifyBytes.code
  ]

def asmFile : Except String String := do
  let text ← printWithSections allCode fun l =>
    if l.startsWith ".L" then none else some s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 4\n"
  -- On x86-64, LLVM inlines `FRAME` (`data0Label`) as immediates, so only `data1Label` (Keccak RC) is reached.
  let reachedRodata := rodata.dropWhile (· != .label data1Label)
  let data ← printWithSections reachedRodata fun l =>
    some s!"\t.section .rodata.{l},\"a\",@progbits\n\t.p2align {dataAlign l}\n"
  return text ++ data

public def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match asmFile with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _ =>
    IO.eprintln "usage: print-rustc-code-x64 FILE.s"
    return 2

module

import Kraken.AArch64.Print
import EthXmss.Asm.Arm.Memcmp
import EthXmss.Asm.Arm.Memcpy
import EthXmss.Asm.Arm.Memset
import EthXmss.Asm.Arm.KeccakF
import EthXmss.Asm.Arm.Update
import EthXmss.Asm.Arm.Finalize
import EthXmss.Asm.Arm.Hash
import EthXmss.Asm.Arm.XmssVerify
import EthXmss.Asm.Arm.VerifyBytes
import EthXmss.Asm.Arm.Rodata

/-!
# `print-rustc-code-arm`

Writes the ingested AArch64 leanXMSS verifier program (all 9 functions plus `.rodata`) using
Kraken's AArch64 printer (`Kraken.AArch64.Print.directive`), so `formal/scripts/faithful.sh` can
check byte-for-byte + relocation identity against `formal/verified_asm/xmss-verify-aarch64.s`.
-/

open EthXmss.Asm.Arm.Xmss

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
    out := out ++ indent ++ Kraken.AArch64.Print.directive d ++ "\n"
  return out

def allCode : Program :=
  List.flatten [
    Memcmp.code, Memcpy.code, Memset.code,
    XmssVerify.code,
    Update.code, KeccakF.code, Hash.code, Finalize.code, VerifyBytes.code
  ]

def asmFile : Except String String := do
  let text ← printWithSections allCode fun l =>
    if l.startsWith ".L" then none else some s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 2\n"
  let data ← printWithSections rodata fun l =>
    some s!"\t.section .rodata.{l},\"a\",@progbits\n\t.p2align {dataAlign l}\n"
  return text ++ data

public def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match asmFile with
    | .ok s => IO.FS.writeFile path s; return 0
    | .error e => IO.eprintln e; return 1
  | _ =>
    IO.eprintln "usage: print-rustc-code-arm FILE.s"
    return 2

module

import Kraken.X64.PrintATT
import EthVRF.Asm.X64.Memcmp
import EthVRF.Asm.X64.Memcpy
import EthVRF.Asm.X64.Memset
import EthVRF.Asm.X64.KeccakF
import EthVRF.Asm.X64.Update
import EthVRF.Asm.X64.Shake256
import EthVRF.Asm.X64.VrfVerify
import EthVRF.Asm.X64.VrfVerifyChecked
import EthVRF.Asm.X64.Rodata

/-!
# `print-vrf-code-x64`

Writes the ingested x86-64 leanVRF verifier program (all 8 functions plus `.rodata`) using
Kraken's AT&T printer (`Kraken.X64.ATT.directive`), so `formal/scripts/faithful.sh` can check
byte-for-byte + relocation identity against `formal/verified_asm/vrf-verify-x86_64.s`.
-/

open EthVRF.Asm.X64.Vrf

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
    VrfVerify.code, VrfVerifyChecked.code,
    Shake256.code, Update.code, KeccakF.code
  ]

def asmFile : Except String String := do
  let text ← printWithSections allCode fun l =>
    if l.startsWith ".L" then none else some s!"\t.section .text.{l},\"ax\",@progbits\n\t.p2align 4\n"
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
    IO.eprintln "usage: print-vrf-code-x64 FILE.s"
    return 2

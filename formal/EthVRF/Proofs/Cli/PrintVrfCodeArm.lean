module

import Kraken.AArch64.Print
import EthVRF.Asm.Arm.Memcmp
import EthVRF.Asm.Arm.Memcpy
import EthVRF.Asm.Arm.Memset
import EthVRF.Asm.Arm.KeccakF
import EthVRF.Asm.Arm.Update
import EthVRF.Asm.Arm.Shake256
import EthVRF.Asm.Arm.VrfVerify
import EthVRF.Asm.Arm.VrfVerifyChecked
import EthVRF.Asm.Arm.Rodata

/-!
# `print-vrf-code-arm`

Writes the ingested AArch64 leanVRF verifier program (all 8 functions plus `.rodata`) using
Kraken's AArch64 printer (`Kraken.AArch64.Print.directive`), so `formal/scripts/faithful.sh` can
check byte-for-byte + relocation identity against `formal/verified_asm/vrf-verify-aarch64.s`.
-/

open EthVRF.Asm.Arm.Vrf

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
    VrfVerify.code, VrfVerifyChecked.code,
    Shake256.code, Update.code, KeccakF.code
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
    IO.eprintln "usage: print-vrf-code-arm FILE.s"
    return 2

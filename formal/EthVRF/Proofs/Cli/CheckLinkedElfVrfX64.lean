module

import EthVRF.Statements.BinaryX64
import EthXmss.Proofs.Elf.Binary.CliArgs
import EthXmss.Proofs.Elf.Binary.DiscoverX64

/-!
# Pure Lean linked-ELF verifier CLI for x86-64 leanVRF (`check-linked-elf-vrf-x64`)

Verifies linked x86-64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`EthXmss.Elf.Elf64`) and variable-length x86-64 decoder (`EthXmss.Elf.DecodeX64`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.
-/

namespace CheckLinkedElfVrfX64

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.X64.BinaryBridge
open VrfAsm.Statement VrfAsm.Statement.BinaryX64
open EthXmss.Proofs.Elf.Binary.CliArgs

def usage : String :=
  "usage: check-linked-elf-vrf-x64 [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
   The caller check (on by default) requires a call or jump from outside the proved code to\n\
   `vrf_verify_checked`; it is an accident gate, not a proof."

def checkBytes (elfBytes : ByteArray) (cli : ElfCliArgs) : Except String String := do
  let spec := vrfX64ElfSpec
  let lay ← checkLinkedElfX64 spec elfBytes cli.entryHints
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  -- Entry points: `vrf_verify` (index 0) and `vrf_verify_checked` (index 7).
  for (name, copies) in x64DuplicateCopies (spec.codeFns.take 1 ++ spec.codeFns.drop 7) elf
      [] none do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (lay.instrSizes.map fun szs => szs.foldl (· + ·) 0)
  let mut callerLines : List String := []
  if cli.requireCaller then
    for (name, _) in spec.codeFns.drop 7 do
      let some (_, va) := (spec.codeFns.map (·.1)).zip lay.codeAddrs |>.find? (·.1 == name)
        | throw s!"internal: no address for `{name}`"
      match x64CallersOf elf va proved with
      | [] => throw s!"no call or jump outside the proved code reaches `{name}` at {hexNat va} (caller check; --no-require-caller turns it off)"
      | callers => callerLines := callerLines ++ [s!"  caller {name}: {callers.map hexNat}"]
  let mut lines : List String := []
  for ((name, _), va) in spec.codeFns.zip lay.codeAddrs do
    lines := lines ++ [s!"  code   {name}: {hexNat va}"]
  for ((lbl, bs), va) in spec.rodataSecs.zip lay.rodataAddrs do
    lines := lines ++ [s!"  rodata {lbl}: {hexNat va} ({bs.length} B)"]
  for sym in spec.gotSyms do
    let slotStr := (lay.lookupGot sym).map hexNat |>.getD "<none>"
    lines := lines ++ [s!"  got    {sym}: {slotStr}"]
  let totalInsns := (lay.instrSizes.map List.length).foldl (· + ·) 0
  let header := s!"OK x86_64 VRF ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables, {spec.gotSyms.length} GOT slots)"
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfVrfX64

public def main (args : List String) : IO UInt32 :=
  EthXmss.Proofs.Elf.Binary.CliArgs.runElfCli false CheckLinkedElfVrfX64.usage CheckLinkedElfVrfX64.checkBytes args

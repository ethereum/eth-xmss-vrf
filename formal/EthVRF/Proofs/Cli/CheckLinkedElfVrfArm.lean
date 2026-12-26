module

import EthVRF.Statements.BinaryArm
import EthXmss.Proofs.Elf.Binary.CliArgs
import EthXmss.Proofs.Elf.Binary.DiscoverArm

/-!
# Pure Lean linked-ELF verifier CLI for AArch64 leanVRF (`check-linked-elf-vrf-arm`)

Verifies linked AArch64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`EthXmss.Elf.Elf64`) and 32-bit scalar AArch64 decoder (`EthXmss.Elf.DecodeArm`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.
-/

namespace CheckLinkedElfVrfArm

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.Binary.Arm
open EthXmss.Model.Arm.BinaryBridge
open VrfAsm.Statement VrfAsm.Statement.BinaryArm
open EthXmss.Proofs.Elf.Binary.CliArgs

def usage : String :=
  "usage: check-linked-elf-vrf-arm [--allow-aarch64-adrp-relax] [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
   The caller check (on by default) requires a call (`bl`, `b`, or `blr`/`br` through a read-only GOT slot)\n\
   from outside the proved code to `vrf_verify_checked`; it is an accident gate, not a proof."

def checkBytes (elfBytes : ByteArray) (cli : ElfCliArgs) : Except String String := do
  let spec := vrfArmElfSpec
  let lay ← checkLinkedElfArm spec elfBytes cli.entryHints cli.allowAdrpRelax
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  -- Entry points: `vrf_verify` (index 0) and `vrf_verify_checked` (index 7).
  for (name, copies) in armDuplicateCopies (spec.codeFns.take 1 ++ spec.codeFns.drop 7) elf
      [] none do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (spec.codeFns.map fun p => countArmInstrs p.2 * 4)
  let mut callerLines : List String := []
  if cli.requireCaller then
    for (name, _) in spec.codeFns.drop 7 do
      let some (_, va) := (spec.codeFns.map (·.1)).zip lay.codeAddrs |>.find? (·.1 == name)
        | throw s!"internal: no address for `{name}`"
      match armCallersOf elf va proved with
      | [] => throw s!"no call outside the proved code reaches `{name}` at {hexNat va} (caller check; --no-require-caller turns it off)"
      | callers => callerLines := callerLines ++ [s!"  caller {name}: {callers.map hexNat}"]
  let mut lines : List String := []
  for ((name, _), va) in spec.codeFns.zip lay.codeAddrs do
    lines := lines ++ [s!"  code   {name}: {hexNat va}"]
  for ((lbl, bs), va) in spec.rodataSecs.zip lay.rodataAddrs do
    lines := lines ++ [s!"  rodata {lbl}: {hexNat va} ({bs.length} B)"]
  let totalInsns := (spec.codeFns.map fun p => countArmInstrs p.2).foldl (· + ·) 0
  let relaxNote := if cli.allowAdrpRelax then ", adrp-relax" else ""
  let header := s!"OK aarch64 VRF ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables{relaxNote})"
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfVrfArm

public def main (args : List String) : IO UInt32 :=
  EthXmss.Proofs.Elf.Binary.CliArgs.runElfCli true CheckLinkedElfVrfArm.usage CheckLinkedElfVrfArm.checkBytes args

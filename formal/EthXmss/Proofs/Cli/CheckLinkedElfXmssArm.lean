module

import EthXmss.Statements.BinaryArm
import EthXmss.Proofs.Elf.Binary.CliArgs
import EthXmss.Proofs.Elf.Binary.DiscoverArm

/-!
# Pure Lean linked-ELF verifier CLI for AArch64 leanXMSS (`check-linked-elf-xmss-arm`)

Verifies linked AArch64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and 32-bit scalar AArch64 decoder (`Elf.Binary.DecodeArm`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.

Beyond `checkLinkedElfArm`, it rejects a binary that holds a second copy of a proved entry point
(`armDuplicateCopies`; a wrapper of leanSPHINCS that calls the `sphincs_verify` that a check of the
file against leanSPHINCS's specification finds is no copy) and, unless `--no-require-caller`, a
binary in which no call outside the proved code (`bl`, `b`, or `blr`/`br` through a GOT slot that is
read-only at run time) reaches each selected wrapper (`xmss_verify` when no wrapper is selected), by
`armCallersOf`. The caller check is an accident gate, not a proof: a binary can hold a call that
never runs.
-/

namespace CheckLinkedElfXmssArm

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.Binary.Arm
open EthXmss.Model.Arm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.BinaryArm
open EthXmss.Proofs.Elf.Binary.CliArgs

def usage : String :=
  "usage: check-linked-elf-xmss-arm [--allow-aarch64-adrp-relax] [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
   The caller check (on by default) requires a call (`bl`, `b`, or `blr`/`br` through a read-only GOT slot)\n\
   from outside the proved code to `xmss_verify`; it is an accident gate, not a proof."

def checkBytes (elfBytes : ByteArray) (cli : ElfCliArgs) : Except String String := do
  let spec := xmssArmElfSpec
  let lay ← checkLinkedElfArm spec elfBytes cli.entryHints cli.allowAdrpRelax
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  -- Entry point: `xmss_verify` (index 0).
  for (name, copies) in armDuplicateCopies (spec.codeFns.take 1) elf
      [] none do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (spec.codeFns.map fun p => countArmInstrs p.2 * 4)
  let mut callerLines : List String := []
  if cli.requireCaller then
    for (name, _) in spec.codeFns.take 1 do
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
  let header := s!"OK aarch64 ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables{relaxNote})"
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfXmssArm

public def main (args : List String) : IO UInt32 :=
  EthXmss.Proofs.Elf.Binary.CliArgs.runElfCli true CheckLinkedElfXmssArm.usage CheckLinkedElfXmssArm.checkBytes args

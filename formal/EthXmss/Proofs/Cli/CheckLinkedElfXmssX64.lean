module

import EthXmss.Statements.BinaryX64
import EthXmss.Proofs.Elf.Binary.CliArgs
import EthXmss.Proofs.Elf.Binary.DiscoverX64

/-!
# Pure Lean linked-ELF verifier CLI for x86-64 leanXMSS (`check-linked-elf-xmss-x64`)

Verifies linked x86-64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and variable-length x86-64 decoder (`Elf.Binary.DecodeX64`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.

Beyond `checkLinkedElfX64`, it rejects a binary that holds a second copy of a proved entry point
(`x64DuplicateCopies`; a wrapper of leanSPHINCS that calls the `sphincs_verify` that a check of the
file against leanSPHINCS's specification finds is no copy) and, unless `--no-require-caller`, a
binary in which no call or jump outside the proved code (direct, or through a GOT slot that is
read-only at run time) reaches each selected wrapper (`xmss_verify` when no wrapper is selected), by
`x64CallersOf`. The caller check is an accident gate, not a proof: a binary can hold a call that
never runs.
-/

namespace CheckLinkedElfXmssX64

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.X64.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.BinaryX64
open EthXmss.Proofs.Elf.Binary.CliArgs

def usage : String :=
  "usage: check-linked-elf-xmss-x64 [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
   The caller check (on by default) requires a call or jump from outside the proved code to\n\
   `xmss_verify`; it is an accident gate, not a proof."

def checkBytes (elfBytes : ByteArray) (cli : ElfCliArgs) : Except String String := do
  let spec := xmssX64ElfSpec
  let lay ← checkLinkedElfX64 spec elfBytes cli.entryHints
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  -- Entry point: `xmss_verify` (index 0).
  for (name, copies) in x64DuplicateCopies (spec.codeFns.take 1) elf
      [] none do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (lay.instrSizes.map fun szs => szs.foldl (· + ·) 0)
  let mut callerLines : List String := []
  if cli.requireCaller then
    for (name, _) in spec.codeFns.take 1 do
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
    let slotStr := match lay.lookupGot sym with
      | some va => hexNat va
      | none => "<none>"
    lines := lines ++ [s!"  got    {sym}: {slotStr}"]
  let totalInsns := (lay.instrSizes.map List.length).foldl (· + ·) 0
  let header := s!"OK x86_64 ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables, {spec.gotSyms.length} GOT slots)"
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfXmssX64

public def main (args : List String) : IO UInt32 :=
  EthXmss.Proofs.Elf.Binary.CliArgs.runElfCli false CheckLinkedElfXmssX64.usage CheckLinkedElfXmssX64.checkBytes args

module

/-!
# Shared CLI argument parsing and runner for `check-linked-elf-{xmss,vrf}-{x64,arm}`

Zero proof dependencies — pure Lean core helpers shared by `CheckLinkedElfXmssX64`,
`CheckLinkedElfXmssArm`, `CheckLinkedElfVrfX64`, and `CheckLinkedElfVrfArm`.
-/

namespace EthXmss.Proofs.Elf.Binary.CliArgs

@[expose] public section

def parseHexOrDec (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let digits := (s.drop 2).toString.toList
    if digits.isEmpty then none
    else digits.foldlM (fun acc c =>
      if '0' ≤ c ∧ c ≤ '9' then some (acc * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c ∧ c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
      else none) 0
  else
    s.toNat?

def parseHint (s : String) : Except String (String × Nat) :=
  match s.splitOn "=" with
  | [name, addrStr] =>
    match parseHexOrDec addrStr with
    | some va => pure (name, va)
    | none => throw s!"invalid address in --entry-hint `{s}`"
  | _ => throw s!"expected NAME=ADDR for --entry-hint, got `{s}`"

structure ElfCliArgs where
  allowAdrpRelax : Bool := false
  requireCaller : Bool := true
  entryHints : List (String × Nat) := []
  files : List String := []

def parseElfCliArgs (allowAdrpRelaxFlag : Bool) (usage : String) (args : List String) :
    Except String ElfCliArgs := do
  let rec go : List String → ElfCliArgs → Except String ElfCliArgs
    | [], acc => pure acc
    | "--no-require-caller" :: rest, acc => go rest { acc with requireCaller := false }
    | "--allow-aarch64-adrp-relax" :: rest, acc =>
      if allowAdrpRelaxFlag then go rest { acc with allowAdrpRelax := true }
      else throw "unknown option `--allow-aarch64-adrp-relax`"
    | "--entry-hint" :: h :: rest, acc => do
      let parsed ← parseHint h
      go rest { acc with entryHints := acc.entryHints ++ [parsed] }
    | arg :: rest, acc =>
      if arg.startsWith "-" then throw s!"unknown option `{arg}`"
      else go rest { acc with files := acc.files ++ [arg] }
  let parsed ← go args {}
  if parsed.files.isEmpty then throw usage
  pure parsed

def runElfCli (allowAdrpRelaxFlag : Bool) (usage : String)
    (check : ByteArray → ElfCliArgs → Except String String)
    (args : List String) : IO UInt32 := do
  let cli ← match parseElfCliArgs allowAdrpRelaxFlag usage args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  let mut failed := false
  for path in cli.files do
    let bytes ← try
        IO.FS.readBinFile path
      catch e =>
        IO.eprintln s!"FAIL {path}: {e}"
        failed := true
        continue
    match check bytes cli with
    | .ok summary => IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0

end

end EthXmss.Proofs.Elf.Binary.CliArgs

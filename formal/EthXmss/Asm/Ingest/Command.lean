module

public meta import EthXmss.Asm.Ingest.Core
public meta import Lean.Elab.Command
public meta import Lean.Parser.Module

namespace Ingest

open Lean Elab Command

public meta section

/-- Parse the generated module body in the importing module's environment. -/
def elaborateSource (path source : String) : CommandElabM Unit := do
  let input := Parser.mkInputContext source path
  let (_, initial, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    throwError "invalid generated module header: {path}"
  let mut state := initial
  repeat
    let (command, next, messages) := Parser.parseCommand input
      { env := ← getEnv, options := ← getOptions } state {}
    if messages.hasErrors then
      for message in messages.toList do
        logError (← message.data.toString)
      throwError "invalid generated command in {path}"
    if Parser.isTerminalCommand command then break
    withReader (fun context => { context with fileName := path, fileMap := input.fileMap }) do
      elabCommand command
    state := next

/-- Function modules parse only their function; aggregate modules check the whole program. -/
def filesForModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (arch : Arch I C) (env : Environment) (names : Std.HashMap String String)
    (inputs : Array (String × String)) (path : String) : IO (Array File) := do
  let pieces := (path.splitOn "/").toArray
  if pieces.size ≥ 4 then
    let dir := pieces[2]!
    let name := (pieces[3]!.splitOn ".").head!
    if name != "Names" && name != "Offsets" && name != "Labels" && !(dir == "Common" && name == "Program") then
      let mut selected : Option (Fn I C) := none
      for (scheme, text) in inputs do
        if dir != "Common" && dir != capitalize scheme then continue
        let functions ← IO.ofExcept (functions (text.splitOn "\n").toArray)
        let some function := functions.find? (fun f => (names[f.name]? <|> shortName f.name) == some name)
          | throw <| IO.userError s!"{scheme}: missing function {name}"
        let function ← ingestFunction arch env names function
        if let some previous := selected then
          unless previous.lines == function.lines && previous.prog == function.prog do
            throw <| IO.userError s!"{function.sym} differs between schemes"
        selected := some function
      let some function := selected | throw <| IO.userError s!"missing function for {path}"
      return (fnModules arch dir function).1
  let schemes ← inputs.mapM fun (scheme, text) => ingestScheme arch env names scheme text
  emit arch env schemes

/-- The file at `rel` in the package of the module being elaborated: the package directory is the
nearest directory above the module's source file that holds a Lake configuration, so that the read
does not depend on the working directory. -/
def packageFile (rel : System.FilePath) : CommandElabM System.FilePath := do
  let file : System.FilePath := (← read).fileName
  let parts := file.components
  for k in (List.range parts.length).reverse do
    if k == 0 && file.isAbsolute then break
    let dir : System.FilePath := if k == 0 then "." else System.mkFilePath (parts.take k)
    if (← (dir / "lakefile.toml").pathExists) || (← (dir / "lakefile.lean").pathExists) then
      return dir / rel
  throwError "no Lake package above {file}"

/-- The assembly is a Lake-tracked input of every reader module. -/
def elaborateModule {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (target ns path : String) : CommandElabM Unit := do
  let assembly ← IO.FS.readFile (← packageFile s!"verified_asm/signatures-{target}.s")
  let zeros ← IO.FS.readFile (← packageFile s!"verified_asm/signatures-{target}.aligns")
  let arch := { base with ns, labels := true, zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros)) }
  -- `signatures-{target}.s` is the pinned dual-scheme fat-LTO assembly artifact; passing both
  -- entries lets `Core.emit` classify the 6 shared Keccak/mem primitives into `Common/`.
  let inputs := #[("xmss", assembly), ("sphincs", assembly)]
  let files ← filesForModule arch (← getEnv) {} inputs path
  let some (_, source) := files.find? (fun file => file.1 == path)
    | throwError "assembly no longer produces module {path}"
  elaborateSource path source

/-- Ingest one function from `formal/verified_asm/{stem}-{target}.s` directly into the current module. -/
def elaborateSingleFn {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (stem target ns dir fnSym short : String) : CommandElabM Unit := do
  let assembly ← IO.FS.readFile (← packageFile s!"verified_asm/{stem}-{target}.s")
  let zeros ← IO.FS.readFile (← packageFile s!"verified_asm/{stem}-{target}.aligns")
  let arch := { base with ns, labels := true, zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros)) }
  let fns ← IO.ofExcept (functions (assembly.splitOn "\n").toArray)
  let some rawFn := fns.find? (fun f => f.name == fnSym)
    | throwError "{stem}-{target}.s: missing function {fnSym}"
  let names : Std.HashMap String String := ({} : Std.HashMap String String).insert fnSym short
  let fn ← ingestFunction arch (← getEnv) names rawFn
  let (files, _) := fnModules arch dir fn
  for (p, src) in files do
    elaborateSource p src

/-- Ingest all `.rodata` data items from `formal/verified_asm/{stem}-{target}.s` into the current
module, defining `rodata : List Directive`, `dataAlign : String → Nat`, and `data<i>Label`. -/
def elaborateRodata {I C : Type} [ToExpr I] [ToExpr C] [BEq I] [BEq C]
    (base : Arch I C) (stem target ns : String) : CommandElabM Unit := do
  let assembly ← IO.FS.readFile (← packageFile s!"verified_asm/{stem}-{target}.s")
  let ls := (assembly.splitOn "\n").toArray
  let data := dataItems ls
  let sorted := data.toArray.qsort fun a b => a.2.1 < b.2.1
  let mut rodata : Array (String × Array Datum) := #[]
  let mut alignments : Array (String × Nat) := #[]
  for (l, (pos, body)) in sorted do
    let items ← IO.ofExcept (parseData base.dataSize l body)
    rodata := rodata.push (l, items)
    alignments := alignments.push (l, ← IO.ofExcept (dataAlignment ls pos))
  let env ← getEnv
  let items ← dataItemsOf base env rodata
  let mut labelDefs := ""
  for h : i in [0:rodata.size] do
    labelDefs := labelDefs ++ s!"abbrev data{i}Label : String := {rodata[i].1.quote}\n\n"
  let alignCases := alignments.foldl (fun acc (l, a) => acc ++ s!"  | {l.quote} => {a}\n") ""
  let alignDef := s!"/-- Data section alignment exponents (log2). -/\ndef dataAlign : String → Nat\n" ++
    alignCases ++ "  | _ => 0\n\n"
  let src := header s!"Rodata ingested from {stem}-{target}.s." [base.syntaxModule] ++
    s!"namespace {ns}\n\n@[expose] public section\n\n" ++
    labelDefs ++ rodataSrc items ++ alignDef ++
    s!"end\n\nend {ns}\n"
  elaborateSource s!"{stem}-{target}-rodata.lean" src

end

end Ingest

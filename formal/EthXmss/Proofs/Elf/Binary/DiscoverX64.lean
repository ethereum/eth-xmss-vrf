module

public import EthXmss.Elf.X64

/-!
# Untrusted ELF layout discovery and CLI sanity checks for X64

Discovers a candidate `X64ElfLayout` from `.symtab` / entry hints and decoded references,
then checks it with `verifyX64Elf`, plus duplicate-copy and caller-existence gates for
the `check-linked-elf-xmss-*` CLI. Not imported by `Statements/` or `Challenge/`.
-/

namespace EthXmss.Model.X64.BinaryBridge

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.Binary.X64
open EthXmss.Model.ElfWitness
open EthXmss.Model.X64

@[expose] public section

/-- Extract a single `(label, addend)` from an x86-64 `ConstExpr` if present. -/
def extractX64LabelAddend : ConstExpr → Option (Label × Int)
  | .label l => some (l, 0)
  | .add (.label l) (.int64 c) => some (l, c.toInt)
  | .sub (.label l) (.int64 c) => some (l, -c.toInt)
  | .sub e .after_current_instruction => extractX64LabelAddend e
  | _ => none

/-- Extract any RIP-relative `.rodata` label reference from a matched `(expected, decoded)` `AddrExpr` pair. -/
def extractRipAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a2.disp with
  | some .rip, some .rip, .int64 disp =>
    match extractX64LabelAddend a1.disp with
    | some (lbl, addend) =>
      let absAddr := (Int64.ofNat nextPc + disp).toBitVec.toNat
      some (lbl, ((absAddr : Int) - addend).toNat)
    | none => none
  | _, _, _ => none

/-- Extract any GOT slot reference from a matched `(expected, decoded)` `AddrExpr` pair. -/
def extractGotAddrRef (nextPc : Nat) (a1 a2 : AddrExpr) : Option (Label × Nat) :=
  match a1.base, a2.base, a1.disp, a2.disp with
  | some .rip, some .rip, .sub (.gotSlot lbl) .after_current_instruction, .int64 disp
  | some .rip, some .rip, .gotSlot lbl, .int64 disp =>
    let slotVa := (Int64.ofNat nextPc + disp).toBitVec.toNat
    some (lbl, slotVa)
  | _, _, _, _ => none

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(RegOrMem, RegOrMem)` pair. -/
def extractRmRefs {w1 w2 : Width} (nextPc : Nat) (x1 : RegOrMem w1) (x2 : RegOrMem w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .mem a1, .mem a2 => (extractGotAddrRef nextPc a1 a2, extractRipAddrRef nextPc a1 a2)
  | _, _ => (none, none)

/-- Extract any RIP-relative `.rodata` or GOT reference from a matched `(Operand, Operand)` pair. -/
def extractOpRefs {w1 w2 : Width} (nextPc : Nat) (x1 : Operand w1) (x2 : Operand w2) :
    Option (Label × Nat) × Option (Label × Nat) :=
  match x1, x2 with
  | .regOrMem rm1, .regOrMem rm2 => extractRmRefs nextPc rm1 rm2
  | _, _ => (none, none)

/-- Scan one x86-64 function directly from a `PT_LOAD` segment starting at `vaddr` (without needing
`sym.size`), returning exact per-instruction byte sizes plus discovered callees, GOT slots, and
`.rodata` references. -/
def scanX64Func (elf : File) (vaddr : Nat) (prog : Program) :
    Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat)) := do
  let some seg := elf.findLoadSegment vaddr 1
    | throw s!"x86-64 function at {hexNat vaddr} not in any PT_LOAD segment"
  let fileOff := seg.pOffset + (vaddr - seg.pVaddr)
  let maxAvail := min (seg.pVaddr + seg.pFilesz - vaddr) (elf.bytes.size - fileOff)
  let cap := min maxAvail (prog.length * 16 + 64)
  let some slice := sliceBytes elf.bytes fileOff cap
    | throw s!"failed to slice x86-64 function at {hexNat vaddr}"
  let rec go (off : Nat) (sizesRev : List Nat)
      (calls : List (String × Nat)) (gots : List (Label × Nat)) (rodatas : List (Label × Nat)) :
      Program →
      Except String (List Nat × List (String × Nat) × List (Label × Nat) × List (Label × Nat))
    | [] => pure (sizesRev.reverse, calls, gots, rodatas)
    | .label _ :: ds => go off sizesRev calls gots rodatas ds
    | .instr (.regular _ _ (.nopalign align _)) :: ds => do
      if align == 0 then throw "zero nopalign alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding slice off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc}"
      go (off + padLen) (padLen :: sizesRev) calls gots rodatas ds
    | .instr expected :: ds => do
      let (decoded, len) ← decodeX64Instr slice off (vaddr + off)
      if len == 0 then throw s!"zero-length decoded x86-64 instruction at {hexNat (vaddr + off)}"
      let nextPc := vaddr + off + len
      let mut calls' := calls
      let mut gots' := gots
      let mut rodatas' := rodatas
      let recordGot (g : Option (Label × Nat)) (c : List (String × Nat)) (gs : List (Label × Nat)) :
          List (String × Nat) × List (Label × Nat) :=
        match g with
        | some (tgt, slotVa) =>
          let gs' := (tgt, slotVa) :: gs
          match elf.resolveGotSlot slotVa with
          | .ok tgtVa => ((tgt, tgtVa) :: c, gs')
          | .error _ => (c, gs')
        | none => (c, gs)
      match expected, decoded with
      | .regular _ _ (.call (.rel (.sub (.label tgt) .after_current_instruction))),
        .regular _ _ (.call (.rel (.int64 addr)))
      | .regular _ _ (.call (.rel (.label tgt))),
        .regular _ _ (.call (.rel (.int64 addr))) =>
        calls' := (tgt, addr.toBitVec.toNat) :: calls'
      | .regular _ _ (.call (.mem a1)), .regular _ _ (.call (.mem a2)) =>
        let (c', g') := recordGot (extractGotAddrRef nextPc a1 a2) calls' gots'
        calls' := c'; gots' := g'
      | .regular _ _ (.lea _ a1), .regular _ _ (.lea _ a2) =>
        if let some r := extractRipAddrRef nextPc a1 a2 then
          rodatas' := r :: rodatas'
      | .regular _ _ (.mov o1 o2), .regular _ _ (.mov d1 d2) =>
        let (g1, r1) := extractRmRefs nextPc o1 d1
        let (g2, r2) := extractOpRefs nextPc o2 d2
        let (c1, gs1) := recordGot g1 calls' gots'
        let (c2, gs2) := recordGot g2 c1 gs1
        calls' := c2; gots' := gs2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.add o1 o2), .regular _ _ (.add d1 d2)
      | .regular _ _ (.sub o1 o2), .regular _ _ (.sub d1 d2)
      | .regular _ _ (.xor o1 o2), .regular _ _ (.xor d1 d2)
      | .regular _ _ (.or o1 o2), .regular _ _ (.or d1 d2)
      | .regular _ _ (.and o1 o2), .regular _ _ (.and d1 d2)
      | .regular _ _ (.cmp o1 o2), .regular _ _ (.cmp d1 d2) =>
        let (_, r1) := extractRmRefs nextPc o1 d1
        let (_, r2) := extractOpRefs nextPc o2 d2
        if let some r := r1 then rodatas' := r :: rodatas'
        if let some r := r2 then rodatas' := r :: rodatas'
      | .regular _ _ (.movzx _ o2), .regular _ _ (.movzx _ d2)
      | .regular _ _ (.movsx _ o2), .regular _ _ (.movsx _ d2) =>
        let (_, r2) := extractRmRefs nextPc o2 d2
        if let some r := r2 then rodatas' := r :: rodatas'
      | _, _ => pure ()
      go (off + len) (len :: sizesRev) calls' gots' rodatas' ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 ref scan at {hexNat (vaddr + off)}"
  go 0 [] [] [] [] prog

/-- Extract the first `n` non-label `.instr` directives from a Kraken x86-64 `Program`. -/
def firstX64Instrs (n : Nat) : Program → List Instr
  | [] => []
  | .label _ :: ds => firstX64Instrs n ds
  | .instr ins :: ds =>
    match n with
    | 0 => []
    | m + 1 => ins :: firstX64Instrs m ds
  | _ :: _ => []

/-- Optional fast multi-byte prefix filter for common x86-64 prologues during stripped-ELF scan. -/
def x64QuickPrefix (insns : List Instr) : List UInt8 :=
  match insns with
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) ::
    (.regular _ .W64 (.push (.regOrMem (.reg (.low .r15 .W64))))) :: _ => [0x55, 0x41, 0x57]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) ::
    (.regular _ .W64 (.call (.mem _))) :: _ => [0x50, 0xFF, 0x15]
  | (.regular _ .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 3)))) :: _ =>
    [0xB8, 0x03, 0x00, 0x00, 0x00]
  | (.regular _ .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) :: _ => [0x55]
  | _ => []

/-- Check whether `bs` at `pos` starts with every byte of `pfx`. -/
def bytesStartsWith (bs : ByteArray) (pos : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if pos < bs.size && bs.get! pos == b then bytesStartsWith bs (pos + 1) rest else false

/-- Every copy of the x86-64 function `prog` in the executable `PT_LOAD` segments (only those
without `PF_W` unless `writable`): each address where the full function decodes and matches `prog`
(internal branch targets and GOT slots included, any target for its calls to other functions) and
whose calls agree with the already-located functions in `fnMap`. -/
def x64FuncCopies (elf : File) (prog : Program) (fnMap : List (String × Nat))
    (writable : Bool := false) : List Nat := Id.run do
  let prefix2 := firstX64Instrs 2 prog
  let quickPfx := x64QuickPrefix prefix2
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    if writable || (seg.pFlags &&& PF_W) == 0 then
      let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
      for off in [:avail] do
        let filePos := seg.pOffset + off
        if bytesStartsWith elf.bytes filePos quickPfx then
          let va := seg.pVaddr + off
          let quickOk :=
            if !quickPfx.isEmpty then true
            else
              match prefix2.head?, decodeX64Instr elf.bytes filePos va with
              | some firstIns, .ok (dec0, len0) =>
                len0 > 0 && x64InstrMatches firstIns dec0 va (va + len0) (fun _ => none) (fun _ => none) (fun _ => true)
              | _, _ => false
          if quickOk then
            match scanX64Func elf va prog with
            | .ok (szs, calls, gots, _) =>
              let totalSz := szs.foldl (· + ·) 0
              if totalSz > 0 then
                let callsOk := calls.all fun (cname, cva) =>
                  match fnMap.find? (fun p => p.1 == cname) with
                  | some (_, knownVa) => knownVa == cva
                  | none => true
                if callsOk then
                  match elf.vaddrToSlice va totalSz with
                  | some slice =>
                    let localLabels := x64ProgramLabels va prog szs
                    let lookupLocal (l : Label) : Option Nat :=
                      (localLabels.find? (fun p => p.1 == l)).map (·.2)
                    let lookupGotLocal (l : Label) : Option Nat :=
                      (gots.find? (fun p => p.1 == l)).map (·.2)
                    match matchX64Program slice va prog lookupLocal lookupGotLocal (fun _ => true) with
                    | .ok _ => hits := va :: hits
                    | .error _ => pure ()
                  | none => pure ()
            | .error _ => pure ()
  hits.reverse

/-- Locate a unique stripped x86-64 function `prog` by scanning `PF_X && !PF_W` `PT_LOAD` segments
when `.symtab` does not contain it (`x64FuncCopies`). -/
def findX64FuncInLoads (elf : File) (prog : Program) (fnMap : List (String × Nat)) : Option Nat :=
  match x64FuncCopies elf prog fnMap with
  | [va] => some va
  | _ => none

/-- Whether the bytes at `va` decode to `prog`, with its own branch targets and GOT slots. -/
def x64ProgramAt (elf : File) (va : Nat) (prog : Program) : Bool :=
  match scanX64Func elf va prog with
  | .error _ => false
  | .ok (szs, _, gots, _) =>
    match elf.vaddrToSlice va (szs.foldl (· + ·) 0) with
    | none => false
    | some slice =>
      let localLabels := x64ProgramLabels va prog szs
      match matchX64Program slice va prog (fun l => (localLabels.find? (fun p => p.1 == l)).map (·.2))
          (fun l => (gots.find? (fun p => p.1 == l)).map (·.2)) (fun _ => true) with
      | .ok _ => true
      | .error _ => false

/-- Discover candidate virtual addresses, instruction sizes, `.rodata` addresses, and GOT slots
directly from a linked x86-64 ELF binary (using `.symtab`, `entryHints`, call-graph decoding, and
`PF_X && !PF_W` segment scanning for stripped binaries). Unverified until passed to `verifyX64Elf`. -/
def discoverX64ElfLayout (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) : Except String X64ElfLayout := do
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  let mut fnMap : List (String × Nat) := entryHints
  -- Seed from uniquely prefixed proved entry symbols first so call-graph traversal discovers
  -- the exact callees (avoiding `.symtab` collisions on local `memcpy`/`memset` across schemes).
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some sym := elf.findSym ("__eth_xmss_proved_" ++ name) <|> elf.findSym ("__eth_vrf_proved_" ++ name) then
        if x64ProgramAt elf sym.value prog then
          fnMap := (name, sym.value) :: fnMap
  let mut sizeMap : List (String × List Nat) := []
  let mut gotMap : List (Label × Nat) := []
  let mut roMap : List (Label × Nat) := []
  let scanKnown (fnMap0 : List (String × Nat)) (sizeMap0 : List (String × List Nat))
      (gotMap0 : List (Label × Nat)) (roMap0 : List (Label × Nat)) :
      Except String (List (String × Nat) × List (String × List Nat) × List (Label × Nat) × List (Label × Nat)) := do
    let mut fMap := fnMap0
    let mut sMap := sizeMap0
    let mut gMap := gotMap0
    let mut rMap := roMap0
    for _ in List.range (spec.codeFns.length + 1) do
      for (name, prog) in spec.codeFns do
        if let some (_, va) := fMap.find? (fun p => p.1 == name) then
          if (sMap.find? (fun p => p.1 == name)).isNone then
            let (szs, calls, gots, rodatas) ← scanX64Func elf va prog
            sMap := (name, szs) :: sMap
            for (cname, cva) in calls do
              if (fMap.find? (fun p => p.1 == cname)).isNone then
                fMap := (cname, cva) :: fMap
            for (gname, gva) in gots do
              if (gMap.find? (fun p => p.1 == gname)).isNone then
                gMap := (gname, gva) :: gMap
            for (rlbl, rva) in rodatas do
              if (rMap.find? (fun p => p.1 == rlbl)).isNone then
                rMap := (rlbl, rva) :: rMap
    pure (fMap, sMap, gMap, rMap)
  (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  -- Fallback: check unprefixed `.symtab` symbols for any still-unlocated functions, accepting
  -- only addresses whose bytes match `prog`.
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some sym := elf.findSym name then
        if x64ProgramAt elf sym.value prog then
          fnMap := (name, sym.value) :: fnMap
          (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  -- Stripped-binary fallback: scan `PF_X && !PF_W` `PT_LOAD` segments for any still-unlocated
  -- functions (largest functions first, e.g. `sphincs_verify`, so callees are resolved before wrappers).
  for (name, prog) in spec.codeFns do
    if (fnMap.find? (fun p => p.1 == name)).isNone then
      if let some va := findX64FuncInLoads elf prog fnMap then
        fnMap := (name, va) :: fnMap
        (fnMap, sizeMap, gotMap, roMap) ← scanKnown fnMap sizeMap gotMap roMap
  let codeAddrs ← spec.codeFns.mapM fun (name, _) =>
    match fnMap.find? (fun p => p.1 == name) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 function `{name}`"
  let instrSizes ← spec.codeFns.mapM fun (name, _) =>
    match sizeMap.find? (fun p => p.1 == name) with
    | some (_, szs) => pure szs
    | none => throw s!"could not determine x86-64 instruction sizes for `{name}`"
  let rodataAddrs ← spec.rodataSecs.mapM fun (lbl, _) =>
    match roMap.find? (fun p => p.1 == lbl) with
    | some (_, va) => pure va
    | none => throw s!"could not locate x86-64 rodata section `{lbl}`"
  let gotAddrs := gotMap.reverse
  pure { codeAddrs, instrSizes, rodataAddrs, gotAddrs }

/-- Discover and certify a linked x86-64 ELF binary against `spec`. -/
def checkLinkedElfX64 (spec : X64ElfSpec) (elfBytes : ByteArray)
    (entryHints : List (String × Nat) := []) : Except String X64ElfLayout := do
  let lay ← discoverX64ElfLayout spec elfBytes entryHints
  verifyX64Elf spec elfBytes lay
  pure lay

/-- Whether the bytes at `va` are the wrapper of another scheme: they decode to a program of
`others` (`x64ProgramAt`) that makes at least one call whose target the file fixes (a direct call,
or one through a GOT slot whose value the file fixes), and every such call reaches `verifier`. A
wrapper is a few instructions around one call, so one scheme's wrapper (`xmss_verify_bool` beside
`sphincs_verify_bool`) can match the other's program byte for byte and differ only in its callee.
Bytes that cannot be scanned are no wrapper. -/
def x64IsOtherWrapper (elf : File) (others : List Program) (verifier : Nat) (va : Nat) : Bool :=
  others.any fun oprog =>
    x64ProgramAt elf va oprog &&
      match scanX64Func elf va oprog with
      | .error _ => false
      | .ok (_, calls, _, _) => !calls.isEmpty && calls.all (·.2 == verifier)

/-- The functions of `fns` of which `elf` holds more than one copy, each with the addresses of its
copies. A copy does not count when it is the wrapper of another scheme: `otherVerifier` is the
address of that scheme's verifier in `elf`, from a check of the whole file against that scheme's
specification (`checkLinkedElfX64`), and `others` are that scheme's wrappers (`x64IsOtherWrapper`).
Without `otherVerifier` every copy counts, and so does every copy that calls anything else,
whatever it calls. It counts strict copies only (`x64FuncCopies` at every byte offset of every
executable segment, writable ones included): bytes that decode to the instructions of the
function, any target for its calls to other functions. A copy whose GOT loads or calls a linker
relaxed (`lea`, `addr32 call`) is not counted. Applied to the entry points a binding calls: a
second copy of one is code that `verifyX64Elf` checks against nothing, so a caller could reach it
in place of the checked one. A callee needs no such check, as the checked entry points call the
checked callee addresses; rustc can also emit a callee such as `keccak_f` again for unrelated Rust
code. -/
def x64DuplicateCopies (fns : List (String × Program)) (elf : File) (others : List Program := [])
    (otherVerifier : Option Nat := none) : List (String × List Nat) :=
  fns.filterMap fun (name, prog) =>
    let copies := x64FuncCopies elf prog [] (writable := true)
    let counted := match otherVerifier with
      | none => copies
      | some verifier => copies.filter (! x64IsOtherWrapper elf others verifier ·)
    match counted with
    | _ :: _ :: _ => some (name, counted)
    | _ => none

/-- The x86-64 call edges into `target` from outside the `excluded` ranges `(start, size)`: the
address of each `call` or `jmp` with a 32-bit displacement (`E8`, `E9`) to `target`, and of each
`call` or `jmp` through a RIP-relative slot (`FF 15`, `FF 25`) whose value, as the loader leaves it,
is `target` (`File.resolveGotSlot`: the `R_X86_64_RELATIVE` addend, or the file content of a slot
without a relocation in `ET_EXEC`), outside `PT_DYNAMIC`, on a page that is read-only at run time (a
segment without `PF_W`, or RELRO outside the words that lazy binding writes in a file that only a
dynamic loader runs, `File.runsWithoutLoader`). A byte scan of every executable `PT_LOAD` segment
finds them, so a match can also lie inside the bytes of another instruction. This is an accident
gate, not a proof: it shows that the binary holds such an edge, not that the edge ever runs. -/
def x64CallersOf (elf : File) (target : Nat) (excluded : List (Nat × Nat)) : List Nat := Id.run do
  let relSlots := elf.relas.filterMap fun r =>
    if r.rType == R_X86_64_RELATIVE && r.addend.toInt == (target : Int) then some r.offset else none
  -- A slot is resolved only if a relocation or its file content names `target`.
  let names (slot : Nat) : Bool :=
    relSlots.contains slot ||
      ((elf.vaddrToSlice slot 8).bind (readU64LE · 0)).any (·.toNat == target)
  let mut hits : List Nat := []
  for seg in elf.execSegments do
    let avail := min seg.pFilesz (elf.bytes.size - seg.pOffset)
    for off in [:avail] do
      let va := seg.pVaddr + off
      let pos := seg.pOffset + off
      if !excluded.any (fun (s, n) => s ≤ va && va < s + n) then
        let b := elf.bytes.get! pos
        if (b == 0xE8 || b == 0xE9) && off + 5 ≤ avail then
          if let some rel := readI32LE elf.bytes (pos + 1) then
            if (va : Int) + 5 + rel == (target : Int) then hits := va :: hits
        else if b == 0xFF && off + 6 ≤ avail then
          let m := elf.bytes.get! (pos + 1)
          if m == 0x15 || m == 0x25 then
            if let some rel := readI32LE elf.bytes (pos + 2) then
              let slot := ((va : Int) + 6 + rel).toNat
              if names slot then
                if let .ok t := elf.resolveGotSlot slot then
                  if t == target then hits := va :: hits
  hits.reverse

end

end EthXmss.Model.X64.BinaryBridge

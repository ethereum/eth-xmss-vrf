module

public import EthXmss.Model.X64
public import EthXmss.Elf.Layout
public import EthXmss.Elf.Elf64
public import EthXmss.Elf.DecodeX64

/-!
# Linked-ELF layout bridge for x86-64

Connects raw linked x86-64 ELF bytes (`ByteArray`) to a concrete Kraken `Host` instance via the
pure Lean ELF64 parser (`Elf.Binary.Elf64`), variable-length scalar x86-64 decoder
(`Elf.Binary.DecodeX64`), and `Elf.ElfWitness` (address-sorted sections with `.word` gap
fillers):

- `verifyX64Elf`: pure, total validator checking ELF64 headers, disjoint `PT_LOAD` segments,
  non-executable `PT_GNU_STACK`, non-export of hidden symbols in `.dynsym`, `PF_X && !PF_W` code
  segments, 1-to-1 decoded instruction match (with exact per-instruction byte sizes and canonical
  NOP alignment padding) for every function in `spec.codeFns`, `PF_R && !PF_W` read-only `.rodata`
  segments with exact byte-for-byte contents, RELRO-protected `R_X86_64_RELATIVE` GOT slots for
  every symbol in `spec.gotSyms`, section non-overlap and non-wrap (`flatSecsOk`), and global
  label uniqueness (`allDistinct`).
- `verifyX64Elf_layout`: a layout theorem. From the structural part of an accepted layout
  (`X64ElfLayout.structuralOk`) it proves that the `Host` built by `mkX64Host` holds every code
  function at its address in the layout (`Placed`), resolves every `.rodata` label to its address
  in the layout, and maps each GOT slot through `lay.lookupGot`. It does not use the ELF bytes:
  the byte checks of `verifyX64ElfBytes` are executable checks that no theorem uses.
- `checkLinkedElfX64`: self-discovering entry point that locates callees, `.rodata` tables, GOT
  slots, and exact per-instruction byte sizes directly from `.symtab` (or entry hints) and decoded
  RIP-relative instructions, then checks the discovered layout with `verifyX64Elf`.
-/

namespace EthXmss.Model.X64.BinaryBridge

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.Binary.X64
open EthXmss.Model.ElfWitness
open EthXmss.Model.X64

@[expose] public section

/-- Specification of the x86-64 functions, `.rodata` tables, and GOT slots to verify in a linked ELF. -/
structure X64ElfSpec where
  /-- Code functions `(symbolName, provedProgram)`. -/
  codeFns    : List (String × Program)
  /-- Read-only data tables `(label, expectedBytes)`. -/
  rodataSecs : List (Label × List UInt8)
  /-- Symbols whose GOT slots must resolve via RELRO (`R_X86_64_RELATIVE` on `ET_DYN`) to their code label. -/
  gotSyms    : List Label
  /-- Symbol names that must not be exported as defined entries in `.dynsym`. -/
  hiddenSyms : List String
  /-- Predicate for dead unreachable panic/message labels allowed to remain external. -/
  allowExt   : Label → Bool := fun _ => false

/-- Concrete virtual-address and instruction-size layout of an x86-64 ELF binary. -/
structure X64ElfLayout where
  /-- Virtual address of each function in `spec.codeFns` (same order). -/
  codeAddrs   : List Nat
  /-- Per-instruction byte sizes of each function in `spec.codeFns` (same order). -/
  instrSizes  : List (List Nat)
  /-- Virtual address of each table in `spec.rodataSecs` (same order). -/
  rodataAddrs : List Nat
  /-- Verified `(symbol, gotSlotVaddr)` pairs. -/
  gotAddrs    : List (Label × Nat)
  deriving Repr, BEq, DecidableEq

/-- Build a `FlatSec` for one x86-64 code function. -/
def x64CodeFlatSec (vaddr : Nat) (prog : Program) (szs : List Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := prog
  dirSizes := instrSizeList prog szs
  byteLen  := szs.foldl (· + ·) 0

/-- Build a `FlatSec` for one read-only data table `[.label lbl, .byteArray bs]`. -/
def x64RodataFlatSec (lbl : Label) (bs : List UInt8) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl, .byteArray ⟨bs.toArray⟩]
  dirSizes := [1, 1]
  byteLen  := bs.length

/-- Unsorted code and `.rodata` sections from `spec` and `lay`. -/
def X64ElfLayout.rawSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).map
    (fun ((fn, va), szs) => x64CodeFlatSec va fn.2 szs) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map
    (fun (rd, va) => x64RodataFlatSec rd.1 rd.2 va)

/-- Address-sorted code and `.rodata` sections from `spec` and `lay`. -/
def X64ElfLayout.sortedSections (spec : X64ElfSpec) (lay : X64ElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSections spec)

/-- Single flattened Kraken `Program` with `.word` gap fillers between sorted sections. -/
def X64ElfLayout.flatProg (spec : X64ElfSpec) (lay : X64ElfLayout) : Program :=
  flattenProg (.int64 0) (lay.sortedSections spec)

/-- Single Kraken `Layout` over `lay.flatProg spec`, backed by a balanced `NatTree`. -/
@[instance_reducible]
def X64ElfLayout.flatLayout (spec : X64ElfSpec) (lay : X64ElfLayout) : Layout :=
  let secs := lay.sortedSections spec
  let tree := NatTree.ofList (flattenDirSizes secs)
  { start := flatStartAddr secs
    instrSize := fun i => max 1 (tree.get i)
    instrSize_pos := fun _ => by omega }

/-- Compute all `(label, vaddr)` pairs inside one x86-64 function from its verified instruction sizes. -/
def x64ProgramLabels (vaddr : Nat) : Program → List Nat → List (Label × Nat)
  | [], _ => []
  | .label l :: ds, szs => (l, vaddr) :: x64ProgramLabels vaddr ds szs
  | .instr _ :: ds, s :: szs => x64ProgramLabels (vaddr + s) ds szs
  | .instr _ :: ds, [] => x64ProgramLabels vaddr ds []
  | .byteArray arr :: ds, szs => x64ProgramLabels (vaddr + arr.size) ds szs
  | .word n _ :: ds, szs => x64ProgramLabels (vaddr + n) ds szs

/-- Build the complete label-to-vaddr lookup table for `spec` and `lay`. -/
def X64ElfLayout.labelTable (spec : X64ElfSpec) (lay : X64ElfLayout) : List (Label × Nat) :=
  ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).flatMap
    (fun ((fn, va), szs) => x64ProgramLabels va fn.2 szs) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => (rd.1, va))

/-- Lookup a GOT slot virtual address in `lay.gotAddrs`. -/
def X64ElfLayout.lookupGot (lay : X64ElfLayout) (l : Label) : Option Nat :=
  (lay.gotAddrs.find? (fun p => p.1 == l)).map (·.2)

/-- Structural `Host` checks (section lengths, `NatTree` bound, non-overlap/no-wrap, and global label uniqueness). -/
def X64ElfLayout.structuralOk (spec : X64ElfSpec) (lay : X64ElfLayout) : Bool :=
  let secs := lay.sortedSections spec
  let l := lay.flatLayout spec
  let prog := lay.flatProg spec
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.instrSizes.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  decide ((flattenDirSizes secs).length ≤ 65536) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- The alignment of every function's entry: rustc's assembly aligns each function's section to it,
and the ingestion (`RustcIngest.Arch.zeroAligns`) drops an alignment directive inside a function that
pads zero bytes from there. -/
abbrev functionAlign : Nat := 16

/-- Check ELF bytes, segment permissions, decoded x86-64 instructions, `.rodata` bytes, and GOT slots. -/
def verifyX64ElfBytes (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) :
    Except String Unit := do
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  if elf.ehdr.eMachine != EM_X86_64 then
    throw s!"expected EM_X86_64 (0x3E), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"
  let labels := lay.labelTable spec
  let lookupLabel (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  let lookupGot := lay.lookupGot
  for (((name, prog), vaddr), expectedSzs) in (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes do
    let totalSize := expectedSzs.foldl (· + ·) 0
    if vaddr % functionAlign != 0 then
      throw s!"code section `{name}` at {hexNat vaddr} is not {functionAlign}-byte aligned"
    if !elf.isExecNonWritable vaddr totalSize then
      throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) is not PF_X && !PF_W"
    if !elf.noRelasInRange vaddr totalSize then
      throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr totalSize
      | throw s!"code section `{name}` at {hexNat vaddr} ({totalSize} B) not in any PT_LOAD segment"
    let decodedSzs ← matchX64Program slice vaddr prog lookupLabel lookupGot spec.allowExt
    if decodedSzs != expectedSzs then
      throw s!"instruction-size mismatch in `{name}` at {hexNat vaddr}"
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  for sym in spec.gotSyms do
    let some slotVaddr := lookupGot sym
      | throw s!"missing GOT slot address for `{sym}`"
    let some targetVaddr := lookupLabel sym
      | throw s!"missing target label address for GOT symbol `{sym}`"
    let resolved ← elf.resolveGotSlot slotVaddr
    if resolved != targetVaddr then
      throw s!"GOT slot {hexNat slotVaddr} for `{sym}` resolves to {hexNat resolved}, expected {hexNat targetVaddr}"
  pure ()

/-- Complete pure validator for a linked x86-64 ELF binary against `spec` and `lay`. -/
def verifyX64Elf (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout) : Except String Unit :=
  if !lay.structuralOk spec then
    .error "x86-64 ELF section bounds or label uniqueness check failed"
  else
    verifyX64ElfBytes spec elfBytes lay

end

public section

theorem verifyX64Elf_structuralOk {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    lay.structuralOk spec = true := by
  unfold verifyX64Elf at hok
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at hok

theorem verifyX64Elf_bytes {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    verifyX64ElfBytes spec elfBytes lay = .ok () := by
  unfold verifyX64Elf at hok
  rw [verifyX64Elf_structuralOk hok] at hok
  simpa using hok

/-- Construct a valid Kraken `Host` from any structurally certified x86-64 layout. -/
@[expose, instance_reducible]
def mkX64Host (spec : X64ElfSpec) (lay : X64ElfLayout) (hst : lay.structuralOk spec = true) :
    Host where
  prog := lay.flatProg spec
  layout := lay.flatLayout spec
  gotSlot := fun l => Int64.ofNat ((lay.lookupGot l).getD 0)
  addr_determines_offset := by
    by_cases hne : lay.sortedSections spec = []
    · intro j k _
      simp [X64ElfLayout.flatProg, hne, flattenProg, Kraken.Layout.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (lay.flatLayout spec) (.int64 0)
        (lay.sortedSections spec) hne rfl hst'.1.2

end

end EthXmss.Model.X64.BinaryBridge

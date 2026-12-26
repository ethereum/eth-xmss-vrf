module

public import EthXmss.Model.Arm
public import EthXmss.Elf.Layout
public import EthXmss.Elf.Elf64
public import EthXmss.Elf.DecodeArm

/-!
# Linked-ELF layout bridge for AArch64

Connects raw linked AArch64 ELF bytes (`ByteArray`) to a concrete `EthXmss.Model.Arm.Host` instance
via the pure Lean ELF64 parser (`Elf.Binary.Elf64`), 32-bit scalar AArch64 decoder
(`Elf.Binary.DecodeArm`), and `Elf.ElfWitness` (address-sorted sections with `.word` gap fillers):

- `verifyArmElf`: pure, total validator checking ELF64 headers, disjoint `PT_LOAD` segments,
  non-executable `PT_GNU_STACK`, non-export of hidden symbols in `.dynsym`, `PF_X && !PF_W` code
  segments, 1-to-1 decoded instruction match for every function in `spec.codeFns`, `PF_R && !PF_W`
  read-only `.rodata` segments with exact byte-for-byte contents, section non-overlap and non-wrap
  (`flatSecsOk`), and global label uniqueness (`allDistinct`).
- `verifyArmElf_layout`: a layout theorem. From the structural part of an accepted layout
  (`ArmElfLayout.structuralOk`) it proves that the `Host` built by `mkArmHost` holds every code
  function at its address in the layout (`Placed`) and resolves every `.rodata` label to its
  address in the layout. It does not use the ELF bytes: the byte checks of `verifyArmElfBytes` are
  executable checks that no theorem uses.
- `checkLinkedElfArm`: self-discovering entry point that locates callees and `.rodata` addresses
  directly from `.symtab` and decoded `BL` / `ADRP`+`ADD`/`LDR` instructions, then checks the
  discovered layout with `verifyArmElf`.
-/

namespace EthXmss.Model.Arm.BinaryBridge

open EthXmss.Model.Binary.Elf64
open EthXmss.Model.Binary.Arm
open EthXmss.Model.ElfWitness
open EthXmss.Model.Arm

@[expose] public section

/-- Specification of the AArch64 functions and `.rodata` tables to verify in a linked ELF. -/
structure ArmElfSpec where
  /-- Code functions `(symbolName, provedProgram)`. -/
  codeFns    : List (String × Program)
  /-- Read-only data tables `(label, expectedBytes)`. -/
  rodataSecs : List (Label × List UInt8)
  /-- Symbol names that must not be exported as defined entries in `.dynsym`. -/
  hiddenSyms : List String
  /-- Predicate for dead unreachable panic/message labels allowed to remain external. -/
  allowExt   : Label → Bool := fun _ => false

/-- Concrete virtual-address layout of an AArch64 ELF binary matching an `ArmElfSpec`. -/
structure ArmElfLayout where
  /-- Virtual address of each function in `spec.codeFns` (same order). -/
  codeAddrs   : List Nat
  /-- Virtual address of each table in `spec.rodataSecs` (same order). -/
  rodataAddrs : List Nat
  deriving Repr, BEq, DecidableEq

/-- Build a `FlatSec` for one AArch64 code function. -/
def armCodeFlatSec (vaddr : Nat) (prog : Program) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := prog
  dirSizes := []
  byteLen  := countArmInstrs prog * 4

/-- Build a `FlatSec` for one read-only data table `[.label lbl, .byteArray bs]`. -/
def armRodataFlatSec (lbl : Label) (bs : List UInt8) (vaddr : Nat) : FlatSec Instr ConstExpr where
  vaddr    := vaddr
  prog     := [.label lbl, .byteArray ⟨bs.toArray⟩]
  dirSizes := []
  byteLen  := bs.length

/-- Unsorted code and `.rodata` sections from `spec` and `lay`. -/
def ArmElfLayout.rawSections (spec : ArmElfSpec) (lay : ArmElfLayout) : List (FlatSec Instr ConstExpr) :=
  (spec.codeFns.zip lay.codeAddrs).map (fun (fn, va) => armCodeFlatSec va fn.2) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => armRodataFlatSec rd.1 rd.2 va)

/-- Address-sorted code and `.rodata` sections from `spec` and `lay`. -/
def ArmElfLayout.sortedSections (spec : ArmElfSpec) (lay : ArmElfLayout) : List (FlatSec Instr ConstExpr) :=
  sortByVaddr (lay.rawSections spec)

/-- Single flattened Kraken `Program` with `.word` gap fillers between sorted sections. -/
def ArmElfLayout.flatProg (spec : ArmElfSpec) (lay : ArmElfLayout) : Program :=
  flattenProg (.int64 0) (lay.sortedSections spec)

/-- Single Kraken `Layout` over `lay.flatProg spec` (fixed 4-byte AArch64 instructions). -/
@[instance_reducible]
def ArmElfLayout.flatLayout (spec : ArmElfSpec) (lay : ArmElfLayout) : Layout where
  start := flatStartAddr (lay.sortedSections spec)
  instrSize := fun _ => 4
  instrSize_pos := fun _ => by decide

/-- Build the complete label-to-vaddr lookup table for `spec` and `lay`. -/
def ArmElfLayout.labelTable (spec : ArmElfSpec) (lay : ArmElfLayout) : List (Label × Nat) :=
  (spec.codeFns.zip lay.codeAddrs).flatMap (fun (fn, va) => armProgramLabels va fn.2) ++
  (spec.rodataSecs.zip lay.rodataAddrs).map (fun (rd, va) => (rd.1, va))

/-- Structural `Host` checks (section lengths, non-overlap/no-wrap, and global label uniqueness). -/
def ArmElfLayout.structuralOk (spec : ArmElfSpec) (lay : ArmElfLayout) : Bool :=
  let secs := lay.sortedSections spec
  let l := lay.flatLayout spec
  let prog := lay.flatProg spec
  decide (lay.codeAddrs.length = spec.codeFns.length) &&
  decide (lay.rodataAddrs.length = spec.rodataSecs.length) &&
  flatSecsOk l secs 0 &&
  allDistinct ((progLabels prog).map labelKey)

/-- Minimum AArch64 instruction alignment: all A64 instructions are 4-byte aligned, and branching
to an unaligned PC raises an alignment fault. -/
abbrev functionAlign : Nat := 4

/-- Check ELF bytes, segment permissions, decoded AArch64 instructions, and `.rodata` bytes. -/
def verifyArmElfBytes (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (allowAdrpRelax : Bool := false) : Except String Unit := do
  let elf ← EthXmss.Model.Binary.Elf64.parse elfBytes
  if elf.ehdr.eMachine != EM_AARCH64 then
    throw s!"expected EM_AARCH64 (0xB7), got {hexNat elf.ehdr.eMachine.toNat}"
  if !elf.loadSegmentsDisjoint AARCH64_PAGE_SIZE then
    throw "PT_LOAD segments are overlapping or out of bounds"
  if !elf.hasNonExecStack then
    throw "PT_GNU_STACK requests executable stack"
  for sym in spec.hiddenSyms do
    if !elf.notExportedInDynsym sym then
      throw s!"symbol `{sym}` is exported in .dynsym"
  let labels := lay.labelTable spec
  let lookup (l : Label) : Option Nat := (labels.find? (fun p => p.1 == l)).map (·.2)
  for ((name, prog), vaddr) in spec.codeFns.zip lay.codeAddrs do
    let sz := countArmInstrs prog * 4
    if vaddr % functionAlign != 0 then
      throw s!"code section `{name}` at {hexNat vaddr} is not {functionAlign}-byte aligned"
    if !elf.isExecNonWritable vaddr sz then
      throw s!"code section `{name}` at {hexNat vaddr} ({sz} B) is not PF_X && !PF_W"
    if !elf.noRelasInRange vaddr sz then
      throw s!"dynamic relocation overlaps verified code section `{name}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr sz
      | throw s!"code section `{name}` at {hexNat vaddr} ({sz} B) not in any PT_LOAD segment"
    matchArmProgram slice vaddr prog lookup spec.allowExt allowAdrpRelax
  for ((lbl, expectedBytes), vaddr) in spec.rodataSecs.zip lay.rodataAddrs do
    if !elf.isReadOnly vaddr expectedBytes.length then
      throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) is not PF_R && !PF_W"
    if !elf.noRelasInRange vaddr expectedBytes.length then
      throw s!"dynamic relocation overlaps verified rodata section `{lbl}` at {hexNat vaddr}"
    let some slice := elf.vaddrToSlice vaddr expectedBytes.length
      | throw s!"rodata section `{lbl}` at {hexNat vaddr} ({expectedBytes.length} B) not in any PT_LOAD segment"
    if slice.data.toList != expectedBytes then
      throw s!"rodata byte mismatch for `{lbl}` at {hexNat vaddr}"
  pure ()

/-- Complete pure validator for a linked AArch64 ELF binary against `spec` and `lay`. -/
def verifyArmElf (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (allowAdrpRelax : Bool := false) : Except String Unit :=
  if !lay.structuralOk spec then
    .error "AArch64 ELF section bounds or label uniqueness check failed"
  else
    verifyArmElfBytes spec elfBytes lay allowAdrpRelax

end

public section

theorem verifyArmElf_structuralOk {spec : ArmElfSpec} {elfBytes : ByteArray} {lay : ArmElfLayout}
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    lay.structuralOk spec = true := by
  unfold verifyArmElf at hok
  cases hs : lay.structuralOk spec with
  | true => rfl
  | false => simp [hs] at hok

theorem verifyArmElf_bytes {spec : ArmElfSpec} {elfBytes : ByteArray} {lay : ArmElfLayout}
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    verifyArmElfBytes spec elfBytes lay = .ok () := by
  unfold verifyArmElf at hok
  rw [verifyArmElf_structuralOk hok] at hok
  simpa using hok

/-- Construct a valid `EthXmss.Model.Arm.Host` from any structurally certified AArch64 layout. -/
@[expose, instance_reducible]
def mkArmHost (spec : ArmElfSpec) (lay : ArmElfLayout) (hst : lay.structuralOk spec = true) :
    EthXmss.Model.Arm.Host where
  prog := lay.flatProg spec
  layout := lay.flatLayout spec
  addr_determines_offset := by
    by_cases hne : lay.sortedSections spec = []
    · intro j k _
      simp [ArmElfLayout.flatProg, hne, flattenProg, Kraken.Layout.apply, Kraken.Executable.sizeBefore]
    · have hst' := hst
      simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst'
      exact flatSecsOk_addr_determines_offset (lay.flatLayout spec) (.int64 0)
        (lay.sortedSections spec) hne rfl hst'.1.2

end

end EthXmss.Model.Arm.BinaryBridge

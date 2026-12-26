module

public import EthXmss.Elf.X64
public import EthXmss.Proofs.Elf.Binary.DiscoverX64
public import EthXmss.Proofs.Elf.X64.Basic
public import EthXmss.Proofs.Elf.Binary.Layout

/-!
# Layout soundness proofs for linked x86-64 ELF binaries
-/

namespace EthXmss.Model.X64.BinaryBridge

open EthXmss.Model.ElfWitness
open EthXmss.Model.X64

public section

private theorem mkX64Host_nodup (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    (progLabels (lay.flatProg spec)).Nodup := by
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true] at hst
  exact nodup_of_labelKeys (allDistinct_sound hst.2)

private theorem isInfixAt_getElem {α : Type _} {f p : List α} {k j : Nat}
    (hinf : f.IsInfixAt p k) (hj : j < f.length) :
    ∃ (hkj : k + j < p.length), p[k + j] = f[j] := by
  obtain ⟨t, ht⟩ := hinf
  have hlen : (p.drop k).length = f.length + t.length := by rw [← ht, List.length_append]
  rw [List.length_drop] at hlen
  have hkj : k + j < p.length := by omega
  refine ⟨hkj, ?_⟩
  have h1 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = p[k + j] := List.getElem_drop
  rw [← h1]
  have h2 : (p.drop k)[j]'(by rw [List.length_drop]; omega) = (f ++ t)[j]'(by rw [List.length_append]; omega) := by
    grind
  rw [h2, List.getElem_append_left hj]

private theorem mem_rawSections_code (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenC : lay.codeAddrs.length = spec.codeFns.length)
    (hlenS : lay.instrSizes.length = spec.codeFns.length)
    {i : Nat} (hi : i < spec.codeFns.length) :
    x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ lay.rawSections spec := by
  apply List.mem_append_left
  have hi' : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
    simp [List.length_zip, hlenC, hlenS, hi]
  refine List.mem_map.mpr ⟨((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes)[i], List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_rodata (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ lay.rawSections spec := by
  apply List.mem_append_right
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

/-- **Layout theorem for a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns`
(`Placed`), resolves every `.rodata` label to its address in `lay.rodataAddrs`, and maps each GOT
slot through `lay.lookupGot`. -/
theorem X64ElfLayout.structuralOk_layout (spec : X64ElfSpec) (lay : X64ElfLayout)
    (hst : lay.structuralOk spec = true) :
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l, @Labels.gotSlot (@instLabelsOfHost host) l = Int64.ofNat ((lay.lookupGot l).getD 0)) := by
  dsimp only
  have hst' := hst
  simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨⟨⟨hlenC, hlenS⟩, hlenR⟩, _⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkX64Host_nodup spec lay hst
  let host := mkX64Host spec lay hst
  let secs := lay.sortedSections spec
  refine ⟨?_, ?_, fun _ => rfl⟩
  · intro i hi
    have hmem : x64CodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 lay.instrSizes[i] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hlenS hi)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨flatOffsetOf secs m, ?_, fun j hj => ?_⟩
    · have hinf := flat_isInfixAt (.int64 0) secs m hm
      rw [hsec_eq] at hinf
      exact hinf
    · have hinf : spec.codeFns[i].2.IsInfixAt host.prog (flatOffsetOf secs m) := by
        have h := flat_isInfixAt (.int64 0) secs m hm
        rw [hsec_eq] at h
        exact h
      cases hd : spec.codeFns[i].2[j] with
      | label l =>
        obtain ⟨hkj, hget⟩ := isInfixAt_getElem hinf hj
        exact findIdx?_label_of_nodup host.prog hnodup hkj (hget.trans hd)
      | instr _ => trivial
      | byteArray _ => trivial
      | word _ _ => trivial
  · intro j hj
    have hmem : x64RodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_rodata spec lay hlenR hj)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    have hinf : secs[m].prog.IsInfixAt host.prog (flatOffsetOf secs m) :=
      flat_isInfixAt (ConstExpr.int64 0) secs m hm
    have hlen0 : 0 < secs[m].prog.length := by rw [hsec_eq]; simp [x64RodataFlatSec]
    have hl0 : secs[m].prog[0] = .label spec.rodataSecs[j].1 := by grind [x64RodataFlatSec]
    obtain ⟨hk0, hget0⟩ := isInfixAt_getElem hinf hlen0
    have hfind : host.prog.findIdx? (· = .label spec.rodataSecs[j].1) = some (flatOffsetOf secs m) := by
      simpa [Nat.add_zero] using findIdx?_label_of_nodup host.prog hnodup hk0 (hget0.trans hl0)
    have hlbl : @Labels.label (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        @Host.addrOf host (flatOffsetOf secs m) :=
      @label_eq_addrOf host spec.rodataSecs[j].1 (flatOffsetOf secs m) hfind
    have haddr : @Host.addrOf host (flatOffsetOf secs m) = Int64.ofNat secs[m].vaddr :=
      flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) secs rfl hflatOk hm
    have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by
      have hj' : j < lay.rodataAddrs.length := by omega
      simp [List.getD, hj']
    rw [hlbl, haddr, hsec_eq, hgetD]
    rfl

/-- **Layout theorem for `verifyX64Elf`.** If `verifyX64Elf` accepts `lay`, the `Host` that
`mkX64Host` builds from `spec` and `lay` holds every code function of `spec.codeFns` (`Placed`),
resolves every `.rodata` label to its address in `lay.rodataAddrs`, and maps each GOT slot through
`lay.lookupGot`. -/
theorem verifyX64Elf_layout (spec : X64ElfSpec) (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    let hst := verifyX64Elf_structuralOk hok
    let host := mkX64Host spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) ∧
    (∀ l, @Labels.gotSlot (@instLabelsOfHost host) l = Int64.ofNat ((lay.lookupGot l).getD 0)) :=
  X64ElfLayout.structuralOk_layout spec lay (verifyX64Elf_structuralOk hok)

/-- Soundness of the self-discovering entry point `checkLinkedElfX64`. -/
theorem checkLinkedElfX64_verify {spec : X64ElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : X64ElfLayout}
    (hok : checkLinkedElfX64 spec elfBytes entryHints = .ok lay) :
    verifyX64Elf spec elfBytes lay = .ok () := by
  unfold checkLinkedElfX64 at hok
  cases hd : discoverX64ElfLayout spec elfBytes entryHints with
  | error e => simp [hd, bind, Except.bind] at hok
  | ok lay' =>
    simp only [hd, bind, Except.bind] at hok
    cases hv : verifyX64Elf spec elfBytes lay' with
    | error e => simp [hv] at hok
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      cases u
      exact hv

end

end EthXmss.Model.X64.BinaryBridge

module

public import EthXmss.Elf.Arm
public import EthXmss.Proofs.Elf.Binary.DiscoverArm
public import EthXmss.Proofs.Elf.Arm.Basic
public import EthXmss.Proofs.Elf.Binary.Layout

/-!
# Layout soundness proofs for linked AArch64 ELF binaries
-/

namespace EthXmss.Model.Arm.BinaryBridge

open EthXmss.Model.ElfWitness
open EthXmss.Model.Arm

public section

private theorem mkArmHost_nodup (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    (progLabels (lay.flatProg spec)).Nodup := by
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true] at hst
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

private theorem mem_rawSections_code (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hlenC : lay.codeAddrs.length = spec.codeFns.length)
    {i : Nat} (hi : i < spec.codeFns.length) :
    armCodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 ∈ lay.rawSections spec := by
  apply List.mem_append_left
  have hi' : i < (spec.codeFns.zip lay.codeAddrs).length := by
    simp [List.length_zip, hlenC, hi]
  refine List.mem_map.mpr ⟨(spec.codeFns.zip lay.codeAddrs)[i], List.getElem_mem hi', ?_⟩
  simp [List.getElem_zip]

private theorem mem_rawSections_rodata (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hlenR : lay.rodataAddrs.length = spec.rodataSecs.length)
    {j : Nat} (hj : j < spec.rodataSecs.length) :
    armRodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ lay.rawSections spec := by
  apply List.mem_append_right
  have hj' : j < (spec.rodataSecs.zip lay.rodataAddrs).length := by
    simp [List.length_zip, hlenR, hj]
  refine List.mem_map.mpr ⟨(spec.rodataSecs.zip lay.rodataAddrs)[j], List.getElem_mem hj', ?_⟩
  simp [List.getElem_zip]

/-- **Layout theorem for a structurally checked layout.** If `lay.structuralOk spec`, the `Host`
that `mkArmHost` builds from `spec` and `lay` holds every code function of `spec.codeFns`
(`Placed`) and resolves every `.rodata` label to its address in `lay.rodataAddrs`. -/
theorem ArmElfLayout.structuralOk_layout (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true) :
    let host := mkArmHost spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@EthXmss.Model.Arm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) := by
  dsimp only
  have hst' := hst
  simp only [ArmElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
  obtain ⟨⟨⟨hlenC, hlenR⟩, hflatOk⟩, _⟩ := hst'
  have hnodup := mkArmHost_nodup spec lay hst
  let host := mkArmHost spec lay hst
  let secs := lay.sortedSections spec
  constructor
  · intro i hi
    have hmem : armCodeFlatSec lay.codeAddrs[i] spec.codeFns[i].2 ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_code spec lay hlenC hi)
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
    have hmem : armRodataFlatSec spec.rodataSecs[j].1 spec.rodataSecs[j].2 lay.rodataAddrs[j] ∈ secs :=
      (mem_sortByVaddr _ _).mpr (mem_rawSections_rodata spec lay hlenR hj)
    obtain ⟨m, hm, hsec_eq⟩ := List.mem_iff_getElem.mp hmem
    have hinf : secs[m].prog.IsInfixAt host.prog (flatOffsetOf secs m) :=
      flat_isInfixAt (ConstExpr.int64 0) secs m hm
    have hlen0 : 0 < secs[m].prog.length := by rw [hsec_eq]; simp [armRodataFlatSec]
    have hl0 : secs[m].prog[0] = .label spec.rodataSecs[j].1 := by grind [armRodataFlatSec]
    obtain ⟨hk0, hget0⟩ := isInfixAt_getElem hinf hlen0
    have hfind : host.prog.findIdx? (· = .label spec.rodataSecs[j].1) = some (flatOffsetOf secs m) := by
      simpa [Nat.add_zero] using findIdx?_label_of_nodup host.prog hnodup hk0 (hget0.trans hl0)
    have hlbl : @Labels.label (@EthXmss.Model.Arm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        @EthXmss.Model.Arm.Host.addrOf host (flatOffsetOf secs m) :=
      @label_eq_addrOf host spec.rodataSecs[j].1 (flatOffsetOf secs m) hfind
    have haddr : @EthXmss.Model.Arm.Host.addrOf host (flatOffsetOf secs m) = Int64.ofNat secs[m].vaddr :=
      flatSecsOk_addrOf (lay.flatLayout spec) (.int64 0) secs rfl hflatOk hm
    have hgetD : lay.rodataAddrs.getD j 0 = lay.rodataAddrs[j] := by
      have hj' : j < lay.rodataAddrs.length := by omega
      simp [List.getD, hj']
    rw [hlbl, haddr, hsec_eq, hgetD]
    rfl

/-- **Layout theorem for `verifyArmElf`.** If `verifyArmElf` accepts `lay`, the `Host` that
`mkArmHost` builds from `spec` and `lay` holds every code function of `spec.codeFns` (`Placed`) and
resolves every `.rodata` label to its address in `lay.rodataAddrs`. -/
theorem verifyArmElf_layout (spec : ArmElfSpec) (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf spec elfBytes lay = .ok ()) :
    let hst := verifyArmElf_structuralOk hok
    let host := mkArmHost spec lay hst
    (∀ i (hi : i < spec.codeFns.length), ∃ k, @Placed host spec.codeFns[i].2 k) ∧
    (∀ j (hj : j < spec.rodataSecs.length),
      @Labels.label (@EthXmss.Model.Arm.instLabelsOfHost host) spec.rodataSecs[j].1 =
        Int64.ofNat (lay.rodataAddrs.getD j 0)) :=
  ArmElfLayout.structuralOk_layout spec lay (verifyArmElf_structuralOk hok)

/-- Soundness of the self-discovering entry point `checkLinkedElfArm`. -/
theorem checkLinkedElfArm_verify {spec : ArmElfSpec} {elfBytes : ByteArray}
    {entryHints : List (String × Nat)} {lay : ArmElfLayout}
    (hok : checkLinkedElfArm spec elfBytes entryHints = .ok lay) :
    verifyArmElf spec elfBytes lay = .ok () := by
  unfold checkLinkedElfArm at hok
  cases hd : discoverArmElfLayout spec elfBytes entryHints with
  | error e => simp [hd, bind, Except.bind] at hok
  | ok lay' =>
    simp only [hd, bind, Except.bind] at hok
    cases hv : verifyArmElf spec elfBytes lay' with
    | error e => simp [hv] at hok
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      cases u
      exact hv

end

end EthXmss.Model.Arm.BinaryBridge

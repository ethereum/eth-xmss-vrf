module

public import EthXmss.Elf.Layout

/-!
# Layout soundness proofs for flattened ELF sections

Proves section-infix placement (`flat_isInfixAt`), exact starting virtual address
(`flatSecsOk_addrOf`), and unique label resolution (`findIdx?_label_of_nodup`) for
`EthXmss.Model.ElfWitness`.
-/

namespace EthXmss.Model.ElfWitness

open Kraken

public section

theorem allDistinct_sound : ∀ {l : List Nat}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, allDistinct_sound h.2⟩

theorem encBytes_inj : ∀ {l l' : List UInt8}, encBytes l = encBytes l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [encBytes] at h; omega
  | _ :: _, [], h => by simp only [encBytes] at h; omega
  | b :: bs, b' :: bs', h => by
    simp only [encBytes] at h
    have hb := b.toNat_lt
    have hb' := b'.toNat_lt
    have h1 : b.toNat = b'.toNat := by omega
    have h2 : encBytes bs = encBytes bs' := by omega
    rw [UInt8.toNat_inj.mp h1, encBytes_inj h2]

theorem labelKey_inj {s t : Label} (h : labelKey s = labelKey t) : s = t := by
  have hd : s.toByteArray.data = t.toByteArray.data := Array.toList_inj.mp (encBytes_inj h)
  apply String.toByteArray_inj.mp
  calc s.toByteArray = ⟨s.toByteArray.data⟩ := rfl
    _ = ⟨t.toByteArray.data⟩ := by rw [hd]
    _ = t.toByteArray := rfl

theorem nodup_of_labelKeys {L : List Label} (h : (L.map labelKey).Nodup) : L.Nodup :=
  List.Pairwise.of_map labelKey (fun _ _ hk he => hk (congrArg labelKey he)) h

theorem mem_insertByVaddr {Instr Const : Type} (s : FlatSec Instr Const)
    (xs : List (FlatSec Instr Const)) (y : FlatSec Instr Const) :
    y ∈ insertByVaddr s xs ↔ y = s ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertByVaddr]
  | cons x rest ih =>
    unfold insertByVaddr
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      grind

theorem mem_sortByVaddr {Instr Const : Type} (xs : List (FlatSec Instr Const))
    (y : FlatSec Instr Const) :
    y ∈ sortByVaddr xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortByVaddr]
  | cons x rest ih =>
    simp only [sortByVaddr, mem_insertByVaddr, List.mem_cons, ih]

/-- Every section `secs[m]` sits as an infix of `flattenProg zeroConst secs` at `flatOffsetOf secs m`. -/
theorem flat_isInfixAt {Instr Const : Type} (zeroConst : Const) :
    ∀ (secs : List (FlatSec Instr Const)) (m : Nat) (hm : m < secs.length),
      secs[m].prog.IsInfixAt (flattenProg zeroConst secs) (flatOffsetOf secs m)
  | [], _, hm => by simp at hm
  | [s], 0, _ => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero]
    exact ⟨[], by simp⟩
  | [s], _ + 1, hm => by simp at hm
  | s₁ :: s₂ :: rest, 0, _ => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero, List.IsInfixAt, List.drop_zero,
      List.append_assoc]
    exact ⟨[.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++ flattenProg zeroConst (s₂ :: rest),
      rfl⟩
  | s₁ :: s₂ :: rest, m + 1, hm => by
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_succ, List.IsInfixAt]
    have hm' : m < (s₂ :: rest).length := by simp at hm; omega
    have ih := flat_isInfixAt zeroConst (s₂ :: rest) m hm'
    have hdrop : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        flattenProg zeroConst (s₂ :: rest)).drop (s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) m) =
        (flattenProg zeroConst (s₂ :: rest)).drop (flatOffsetOf (s₂ :: rest) m) := by
      have hlen : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
          s₁.prog.length + 1 := by simp
      rw [List.drop_append, List.drop_of_length_le (by rw [hlen]; omega), List.nil_append, hlen,
        Nat.add_sub_cancel_left]
    rw [hdrop]
    exact ih

private theorem flatSecsOk_spanSize_prefix {Instr Const : Type} (l : Layout Instr Const)
    (zeroConst : Const) :
    ∀ (secs : List (FlatSec Instr Const)) (k m : Nat) (hm : m < secs.length),
      flatSecsOk l secs k = true →
      secs[0].vaddr + spanSize l ((flattenProg zeroConst secs).take (flatOffsetOf secs m)) k =
        secs[m].vaddr
  | [], _, _, hm, _ => by simp at hm
  | [s], k, 0, _, _ => by
    simp [flattenProg, flatOffsetOf, spanSize]
  | [s], _, _ + 1, hm, _ => by simp at hm
  | s₁ :: s₂ :: rest, k, 0, _, _ => by
    simp [flattenProg, flatOffsetOf, spanSize]
  | s₁ :: s₂ :: rest, k, m + 1, hm, hok => by
    simp only [flatSecsOk, Bool.and_eq_true, decide_eq_true_eq, progByteSize_eq_spanSize] at hok
    obtain ⟨⟨hsz1, hle⟩, hrest⟩ := hok
    have hm' : m < (s₂ :: rest).length := by simp at hm; omega
    have ih := flatSecsOk_spanSize_prefix l zeroConst (s₂ :: rest) (k + s₁.prog.length + 1) m hm' hrest
    simp only [flattenProg, flatOffsetOf, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    have hpreLen : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
        s₁.prog.length + 1 := by simp
    have htake : (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        flattenProg zeroConst (s₂ :: rest)).take
        (s₁.prog.length + 1 + flatOffsetOf (s₂ :: rest) m) =
        s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst] ++
        (flattenProg zeroConst (s₂ :: rest)).take (flatOffsetOf (s₂ :: rest) m) := by
      rw [List.take_append, hpreLen, List.take_of_length_le (by rw [hpreLen]; omega),
        Nat.add_sub_cancel_left]
    rw [htake, spanSize_append, spanSize_append, spanSize_word, hsz1]
    have hidx : k + (s₁.prog ++ [Directive.word (s₂.vaddr - (s₁.vaddr + s₁.byteLen)) zeroConst]).length =
        k + s₁.prog.length + 1 := by simp [Nat.add_assoc]
    rw [hidx]
    omega

/-- Every section `secs[m]` starts at its exact virtual address `Int64.ofNat secs[m].vaddr`
in the flattened `Executable`. -/
theorem flatSecsOk_addrOf {Instr Const : Type} (l : Layout Instr Const) (zeroConst : Const)
    (secs : List (FlatSec Instr Const)) (hstart : l.start = flatStartAddr secs)
    (hok : flatSecsOk l secs 0 = true) {m : Nat} (hm : m < secs.length) :
    (l.apply (flattenProg zeroConst secs)).addrOf (flatOffsetOf secs m) =
      Int64.ofNat secs[m].vaddr := by
  have hpref := flatSecsOk_spanSize_prefix l zeroConst secs 0 m hm hok
  cases secs with
  | nil => simp at hm
  | cons s₀ rest =>
    simp only [flatStartAddr] at hstart
    unfold Executable.addrOf
    have hstartEq : (l.apply (flattenProg zeroConst (s₀ :: rest))).startAddr = Int64.ofNat s₀.vaddr :=
      hstart
    rw [hstartEq, sizeBefore_apply_eq_spanSize]
    have hadd : Int64.ofNat s₀.vaddr +
        Int64.ofNat (spanSize l ((flattenProg zeroConst (s₀ :: rest)).take (flatOffsetOf (s₀ :: rest) m)) 0) =
        Int64.ofNat (s₀.vaddr +
          spanSize l ((flattenProg zeroConst (s₀ :: rest)).take (flatOffsetOf (s₀ :: rest) m)) 0) := by
      apply Int64.toBitVec_inj.mp
      change BitVec.ofNat 64 s₀.vaddr + BitVec.ofNat 64 _ = BitVec.ofNat 64 _
      rw [← BitVec.ofNat_add]
    rw [hadd]
    exact congrArg Int64.ofNat hpref

/-- If all labels in `prog` are distinct (`Nodup`), then `.label l` at index `idx` is the first
occurrence of `.label l` in `prog` (`findIdx? = some idx`). -/
theorem findIdx?_label_of_nodup {Instr Const : Type} [DecidableEq Instr] [DecidableEq Const]
    (prog : Program Instr Const) (hnodup : (progLabels prog).Nodup)
    {idx : Nat} (hidx : idx < prog.length) {l : Label} (hl : prog[idx] = .label l) :
    prog.findIdx? (· = .label l) = some idx := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hidx, by simp [hl], fun j hj => ?_⟩
  simp only [decide_eq_true_eq]
  intro hjl
  have hsplit : prog = prog.take idx ++ [prog[idx]] ++ prog.drop (idx + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  have hnodup' : ((prog.take idx).filterMap labelOf ++ [l] ++
      (prog.drop (idx + 1)).filterMap labelOf).Nodup := by
    have h1 := congrArg (List.filterMap labelOf) hsplit
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      hl, labelOf] at h1
    simpa [progLabels, h1] using hnodup
  have hmem_take : prog[j] ∈ prog.take idx := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp only [List.length_take]; omega, by simp⟩
  have hl_in_take : l ∈ (prog.take idx).filterMap labelOf :=
    List.mem_filterMap.mpr ⟨prog[j], hmem_take, by rw [hjl]; rfl⟩
  have hdisj := List.nodup_append.mp (List.nodup_append.mp hnodup').1
  exact hdisj.2.2 l hl_in_take l List.mem_cons_self rfl

end

end EthXmss.Model.ElfWitness

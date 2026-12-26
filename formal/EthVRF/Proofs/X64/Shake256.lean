module

public import EthVRF.Proofs.X64.Shake256Blocks
public import EthVRF.Proofs.X64.Update
public import EthVRF.Proofs.X64.KeccakF.Spec
public import EthVRF.Proofs.Common.ShakeBridge

/-!
# Verified x86-64 `shake256` for leanVRF (short-input slices, total length < 136)

Proves `shake256_spec`: given a non-empty slice of `(ptr, len)` pairs with positive lengths and
total length `< 136`, `shake256(parts_ptr, count, out_ptr)` writes `LeanVrf.shake40 (parts.flatten)`
(40 bytes) to `out_ptr`, modifies no memory outside `[out_ptr, out_ptr + 40)` and its 1008-byte
stack frame below entry RSP, and preserves callee-saved registers.
-/

namespace EthVRF.Proofs.X64.Shake256

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.KeccakF EthVRF.Proofs.X64.Update
open EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry RSP used by `shake256`: 728 frame + 8 callee ret + 272 `keccak_f` stack. -/
abbrev shake256Stack : Nat := 1008

/-- Each slice entry `(ptr, bytes)` is readable, non-wrapping, non-empty, and disjoint from the
stack frame and output buffer. -/
def PartsOk (m : MachineData) (partsPtr outPtr : BitVec 64)
    (parts : List (BitVec 64 × List UInt8)) : Prop :=
  0 < parts.length ∧
  (parts.map (·.2.length)).sum < 136 ∧
  NoWrap partsPtr (16 * parts.length) ∧
  Apart partsPtr (16 * parts.length) (stackBelow m shake256Stack) (shake256Stack + 8) ∧
  Apart partsPtr (16 * parts.length) outPtr 40 ∧
  (∀ idx (h : idx < parts.length),
    let p := parts[idx]
    0 < p.2.length ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * idx)) p.1 ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * idx + 8)) (BitVec.ofNat 64 p.2.length) ∧
    BytesAt m.dmem p.1 p.2 ∧
    NoWrap p.1 p.2.length ∧
    Apart p.1 p.2.length (stackBelow m shake256Stack) (shake256Stack + 8) ∧
    Apart p.1 p.2.length outPtr 40)

/-- Precondition for `shake256(partsPtr, count, outPtr)`. -/
def Shake256Pre [Labels] (parts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop :=
  let partsPtr := m.regs.get64 .rdi
  let outPtr := m.regs.get64 .rdx
  m.regs.get64 .rsi = BitVec.ofNat 64 parts.length ∧
  StackOk m shake256Stack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 (stackBelow m shake256Stack) (shake256Stack + 8)) ∧
  GotAt m shake256Stack [] ["memcpy", "memset"] ∧
  Mapped m.dmem outPtr 40 ∧ NoWrap outPtr 40 ∧
  Apart outPtr 40 (stackBelow m shake256Stack) (shake256Stack + 8) ∧
  PartsOk m partsPtr outPtr parts

/-- Postcondition for `shake256(partsPtr, count, outPtr)`. -/
def Shake256Post (parts : List (BitVec 64 × List UInt8)) (m m' : MachineData) : Prop :=
  let outPtr := m.regs.get64 .rdx
  BytesAt m'.dmem outPtr (LeanVrf.shake40 (parts.map (·.2)).flatten) ∧
  SameOutside m.dmem m'.dmem
    (fun a => InRange outPtr 40 a ∨ InRange (stackBelow m shake256Stack) shake256Stack a) ∧
  Saved m m'

end

public section

private theorem list_sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
  omega

private theorem flatten_take_succ {α : Type} (l : List (List α)) {i : Nat} (hi : i < l.length) :
    (l.take (i + 1)).flatten = (l.take i).flatten ++ l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton]

private theorem length_flatten_eq_sum {α : Type} (l : List (List α)) :
    l.flatten.length = (l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatten_cons, ih]

private theorem parts_length_lt {parts : List (BitVec 64 × List UInt8)}
    (hsum : (parts.map (·.2.length)).sum < 136)
    (hpos : ∀ idx (h : idx < parts.length), 0 < parts[idx].2.length) :
    parts.length < 136 := by
  have hle : parts.length ≤ (parts.map (·.2.length)).sum := by
    clear hsum
    induction parts with
    | nil => simp
    | cons p ps ih =>
      have hp : 0 < p.2.length := hpos 0 (by simp)
      have hps : ps.length ≤ (ps.map (·.2.length)).sum :=
        ih (fun idx h => hpos (idx + 1) (by simpa using h))
      simp; omega
  omega

private theorem b6a_in_code : b6a.IsInfixAt Shake256.code Shake256.b6Offset := by
  have h : b6a ++ Shake256.b6.drop 1 = Shake256.b6 := List.take_append_drop 1 _
  have := Shake256.b6_in_code
  rw [← h] at this
  exact (List.IsInfixAt.append this).1

private theorem b6b_in_code : b6b.IsInfixAt Shake256.code (Shake256.b6Offset + 1) := by
  have h1 : b6a ++ Shake256.b6.drop 1 = Shake256.b6 := List.take_append_drop 1 _
  have h2 : b6b ++ b6c = Shake256.b6.drop 1 := List.take_append_drop 1 _
  have hinf := Shake256.b6_in_code
  rw [← h1] at hinf
  have hdrop := (List.IsInfixAt.append hinf).2
  rw [show b6a.length = 1 from rfl, ← h2] at hdrop
  exact (List.IsInfixAt.append hdrop).1

private theorem b6c_in_code : b6c.IsInfixAt Shake256.code (Shake256.b6Offset + 2) := by
  have h1 : b6a ++ Shake256.b6.drop 1 = Shake256.b6 := List.take_append_drop 1 _
  have h2 : b6b ++ b6c = Shake256.b6.drop 1 := List.take_append_drop 1 _
  have hinf := Shake256.b6_in_code
  rw [← h1] at hinf
  have hdrop := (List.IsInfixAt.append hinf).2
  rw [show b6a.length = 1 from rfl, ← h2] at hdrop
  have := (List.IsInfixAt.append hdrop).2
  rwa [show b6b.length = 1 from rfl, Nat.add_assoc] at this

private theorem b7_in_code : b7.IsInfixAt Shake256.code (Shake256.b6Offset + Shake256.b6.length) :=
  ⟨[], by simp [b7]⟩

private theorem list_getElem_le_sum : ∀ (l : List Nat) (i : Nat) (hi : i < l.length), l[i] ≤ l.sum
  | [], _, hi => absurd hi (by simp)
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, hi => by
    have := list_getElem_le_sum t i (by simpa using hi)
    simp; omega

private theorem b6c_next : Shake256.b6Offset + 2 + b6c.length = Shake256.b6Offset + Shake256.b6.length := by
  decide +kernel

private theorem retOf_of_wordAt {d : DataMem} {sp : BitVec 64} {r : Int64}
    (h : WordAt d sp r.toBitVec) :
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d sp 8).getD 0)) = r := by
  have hload := loadInt_of_get? d sp 8 (fun j => byteOf r.toBitVec j)
    (fun j hj => by
      have := h j (by simp [hj])
      simpa [List.getElem_map, List.getElem_range] using this)
  rw [hload, Option.getD_some]
  have hof := ofBytes_byteOf r.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hof
  rw [hof, Nat.mod_eq_of_lt r.toBitVec.isLt, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

private theorem xor_zero_word {env : Env} {r off : Nat}
    (hz : ∀ k < 8, (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + k))).getD 0 = 0) :
    env.load r off 8 = 0#64 := by
  have h := load_eq_of_bytes (env := env) (r := r) (off := off) (w := 0) (fun k hk => by
    rw [hz k hk]; interval_cases k <;> rfl)
  exact h

private theorem byteOf_xor_byte (x : UInt8) (imm : BitVec 64) (v : UInt8)
    (himm : (low .W8 imm).toNat = v.toNat) :
    byteOf (BinOp.apply .xor .W8 (BitVec.ofNat 64 x.toNat) imm) 0 = x ^^^ v := by
  apply UInt8.toNat_inj.mp
  rw [byteOf_mod]
  simp only [BinOp.apply, toNat_ext, toNat_low, BitVec.toNat_xor, BitVec.toNat_ofNat,
    UInt8.toNat_ofNat', UInt8.toNat_xor, Width.bits]
  have hx := x.toNat_lt
  have hv := v.toNat_lt
  have hi : imm.toNat % 256 = v.toNat := by
    have := himm; simp only [toNat_low, Width.bits] at this; exact this
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64), Nat.mod_eq_of_lt hx, hi]
  have hlt : (x.toNat ^^^ v.toNat) < 256 := by
    have := Nat.xor_lt_two_pow (n := 8) hx hv; simpa using this
  simp [Nat.mod_eq_of_lt hlt]

private theorem env_load1_eq (env : Env) (r off : Nat) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  unfold Env.load
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    Nat.add_zero, Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  have hlt : ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat < 256 := UInt8.toNat_lt _
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

variable [Host]

/-- Loop invariant at `.LShake256_1` (`b2`) after absorbing `idx` parts (`idx < parts.length`). -/
private structure LoopInv (m0 : MachineData) (k : Nat)
    (parts : List (BitVec 64 × List UInt8)) (idx : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b2Offset)
  lt : idx < parts.length
  rsp : st.data.regs.get64 .rsp = stackBelow m0 728
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx
  r12 : st.data.regs.get64 .r12 = m0.regs.get64 .rdi + BitVec.ofNat 64 (16 * idx)
  r14 : st.data.regs.get64 .r14 = m0.regs.get64 .rdi + BitVec.ofNat 64 (16 * parts.length)
  r15 : st.data.regs.get64 .r15 = stackBelow m0 728 + 344#64
  stateZero : BytesAt st.data.dmem (stackBelow m0 728 + 344#64) (List.replicate 200 0)
  bufBytes : BytesAt st.data.dmem (stackBelow m0 728 + 544#64) ((parts.take idx).map (·.2)).flatten
  posWord : WordAt st.data.dmem (stackBelow m0 728 + 680#64)
    (BitVec.ofNat 64 ((parts.take idx).map (·.2)).flatten.length)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 728 + 688#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 696#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 704#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 712#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 720#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

/-- Post-loop state at `b4` after absorbing all `parts.length` parts. -/
private structure AfterLoop (m0 : MachineData) (k : Nat)
    (parts : List (BitVec 64 × List UInt8)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b4Offset)
  rsp : st.data.regs.get64 .rsp = stackBelow m0 728
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx
  stateZero : BytesAt st.data.dmem (stackBelow m0 728 + 344#64) (List.replicate 200 0)
  bufBytes : BytesAt st.data.dmem (stackBelow m0 728 + 544#64) (parts.map (·.2)).flatten
  posWord : WordAt st.data.dmem (stackBelow m0 728 + 680#64)
    (BitVec.ofNat 64 (parts.map (·.2)).flatten.length)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 728 + 688#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 696#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 704#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 712#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 728 + 720#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

variable {k : Nat}

private theorem loop_step (hp : Placed Shake256.code k)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0)
    {idx : Nat} {st : MachineState} (hI : LoopInv m0 k parts idx st) :
    Eventually (step1 Host.exe) (fun st' => AfterLoop m0 k parts st' ∨ LoopInv m0 k parts (idx + 1) st') st := by
  obtain ⟨-, hstk, -, hgot, -, -, -, hparts⟩ := id hpre
  obtain ⟨-, hsumLt, hnwP, hapP, -, hpartAt⟩ := hparts
  have hsp1008 : 1008 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let partsPtr := m0.regs.get64 .rdi
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 736
  let frm := stackBelow m0 728
  have hspSb : (rspOf m0).toNat = sb.toNat + 1008 := by
    have := sub_toNat hsp1008; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 272 := by
    have := sub_toNat (a := rspOf m0) (n := 736) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 280 := by
    have := sub_toNat (a := rspOf m0) (n := 728) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 1016 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 744 := by unfold NoWrap; omega
  have hsbNw : NoWrap sb 1016 := by unfold NoWrap; omega
  have hsbNw1008 : NoWrap sb 1008 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hnwP' : partsPtr.toNat + 16 * parts.length ≤ 2 ^ 64 := hnwP
  have hapP' : partsPtr.toNat + 16 * parts.length ≤ sb.toNat ∨ sb.toNat + 1016 ≤ partsPtr.toNat := hapP
  have hb0Map : Mapped st.data.dmem b0 744 := fun i hi => by
    have := hstk.2.2 (272 + i) (by show 272 + i < 1008 + 8; omega)
    rw [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (272 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (272 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
    exact hI.kept _ this
  -- Current part slice entry
  have hidxLt := hI.lt
  obtain ⟨hpPos, hpPtrW, hpLenW, hpBytes, hpNw, hpApartS, hpApartO⟩ := hpartAt idx hidxLt
  let curP := parts[idx]
  have hplenLt : curP.2.length < 136 := by
    have hle := list_getElem_le_sum (parts.map (·.2.length)) idx (by simp [hidxLt])
    simp only [List.getElem_map] at hle
    exact Nat.lt_of_le_of_lt hle hsumLt
  have hentryNw : NoWrap (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  have hentryApart : Apart b0 744 (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := by
    unfold Apart; rw [add_toNat (by omega)]; omega
  have hentryUnch : ∀ i < 16,
      st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 i) =
      m0.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 i) := fun i hi => by
    apply hI.same
    rw [inRange_iff hsbNw1008, addr_add, add_toNat (by omega)]
    omega
  have hentryMap : Mapped st.data.dmem (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := fun i hi => by
    rw [hentryUnch i hi]
    by_cases h8 : i < 8
    · have := hpPtrW i (by simp [h8]); rw [this]; rfl
    · have := hpLenW (i - 8) (by simp; omega)
      rw [addr_add, show 16 * idx + 8 + (i - 8) = 16 * idx + i by omega, ← addr_add] at this
      rw [this]; rfl
  -- Step A: b2 (load (ptr, len), call update)
  let retAddr2 := Host.addrOf (k + Shake256.b2Offset + Shake256.b2.length)
  let env2 := Env.ofMachine st.data [(b0, 744), (partsPtr + BitVec.ofNat 64 (16 * idx), 16)]
    (fun _ => 0) retAddr2.toBitVec
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hb0Map, hb0Nw⟩, ⟨hentryMap, hentryNw⟩, trivial⟩
    (List.pairwise_pair.mpr hentryApart)
  have hm2 : Match env2 startB2 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hI.rsp.trans hb0Add8.symm, hI.r12.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hptrLoad : env2.load 1 0 8 = curP.1 := by
    apply load_of_wordAt (r := 1)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_zero, hentryUnch i (by omega)]
    exact hpPtrW i (by simp [hi])
  have hlenLoad : env2.load 1 8 8 = BitVec.ofNat 64 curP.2.length := by
    apply load_of_wordAt (r := 1)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 + BitVec.ofNat 64 i) = _
    rw [addr_add, hentryUnch (8 + i) (by omega), addr_add, ← Nat.add_assoc, ← addr_add]
    exact hpLenW i (by simp [hi])
  refine exec_at (infix_of Shake256.b2_in_code (by simp [Shake256.b2]) hp) shk_b2 hwf2 (fun _ _ => rfl)
    hI.pc hm2 fun st2 hm2' hpc2 => ?_
  have hb2_0 : env2.regions[0]? = some (b0, 744) := rfl
  have hsame2_1 : SameOutside st.data.dmem st2.data.dmem (InRange b0 8) :=
    same_region hm2' hwf2 hb2_0 (by decide) (by decide)
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame2_1 p (fun h8 => hp' (by
      have h8' := (inRange_iff (by unfold NoWrap at hb0Nw; omega)).mp h8
      rw [inRange_iff hsbNw1008]; omega)),
      hI.same p hp']
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hm2'.kept hwf2 p (hI.kept p hp')
  have hrsp2 : rspOf st2.data = b0 := (hm2'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi2 : st2.data.regs.get64 .rdi = frm + 344#64 := (hm2'.regs .rdi _ rfl).trans hI.r15
  have hrsi2 : st2.data.regs.get64 .rsi = curP.1 := (hm2'.regs .rsi _ rfl).trans hptrLoad
  have hrdx2 : st2.data.regs.get64 .rdx = BitVec.ofNat 64 curP.2.length := (hm2'.regs .rdx _ rfl).trans hlenLoad
  have hrdx2N : (st2.data.regs.get64 .rdx).toNat = curP.2.length := by
    rw [hrdx2]; show (BitVec.ofNat 64 curP.2.length).toNat = curP.2.length
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrbx2 := (keep hm2 hm2' .rbx rfl rfl).trans hI.rbx
  have hr14_2 := (keep hm2 hm2' .r14 rfl rfl).trans hI.r14
  have hr15_2 := (keep hm2 hm2' .r15 rfl rfl).trans hI.r15
  have hrbp2 := (keep hm2 hm2' .rbp rfl rfl).trans hI.rbp
  have hr13_2 : st2.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) := by
    have h' := hm2'.regs .r13 _ rfl
    change st2.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
    congr 2
  -- Call update_short_spec
  let prevFlat := ((parts.take idx).map (·.2)).flatten
  let pos := prevFlat.length
  have hposSum : pos = ((parts.map (·.2.length)).take idx).sum := by
    simp only [pos, prevFlat, length_flatten_eq_sum, List.map_map, List.map_take]; rfl
  have hsumNext : pos + curP.2.length < 136 := by
    have h1 : ((parts.map (·.2.length)).take (idx + 1)).sum = pos + curP.2.length := by
      rw [List.take_succ_eq_append_getElem (by simp [hidxLt]), List.sum_append, List.sum_singleton, hposSum]
      simp [curP]
    have h2 := list_sum_take_le (parts.map (·.2.length)) (idx + 1)
    omega
  have hsb2N : (stackBelow st2.data 64).toNat = sb.toNat + 208 := by
    unfold stackBelow; rw [hrsp2, sub_toNat (by omega)]; omega
  have hsb2Eq : stackBelow st2.data 64 = sb + 208#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hsb2N, add_toNat (by omega)]
  have hpApartS' : curP.1.toNat + curP.2.length ≤ sb.toNat ∨ sb.toNat + 1016 ≤ curP.1.toNat := hpApartS
  have hupdPre : UpdateShortPre pos st2.data := by
    unfold UpdateShortPre
    dsimp only [updateShortStack]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdx2N]; exact hpPos
    · rw [hrdx2N]; exact hsumNext
    · refine ⟨by rw [hrsp2]; omega, by rw [hrsp2]; omega, fun i hi => ?_⟩
      show (st2.data.dmem.get? (stackBelow st2.data 64 + BitVec.ofNat 64 i)).isSome = true
      rw [hsb2Eq, addr_add]
      exact hke2 _ (hstk.2.2 (208 + i) (by show 208 + i < 1008 + 8; omega))
    · have hgotMc := GotAt.symbols hgot (show ["memcpy"].Sublist ["memcpy", "memset"] by decide)
      refine GotAt.transport hgotMc (fun l hl i hi => ?_) (fun l hl => ?_) (fun l hl a ha => ?_)
      · apply hsame2
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgotMc.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        rw [inRange_iff hsbNw1008, add_toNat (by omega)]
        omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        unfold Apart
        rw [show rspOf st2.data - BitVec.ofNat 64 64 = stackBelow st2.data 64 from rfl, hsb2N]
        omega
      · simp only [List.mem_singleton] at ha
        subst ha
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        unfold Apart
        rw [hrdi2, add_toNat (by omega)]; omega
    · rw [hrdi2]; intro i hi
      rw [show frm + 344#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (352 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hm2'.kept hwf2 _ (hb0Map (352 + i) (by omega))
    · rw [hrdi2]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdi2]; unfold Apart; rw [add_toNat (by omega), hsb2N]; right; omega
    · rw [hrdi2, addr_add]
      intro i hi; simp only [List.length_map, List.length_range] at hi
      rw [hsame2_1 _ (fun h8 => by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)] at h8
        omega)]
      exact hI.posWord i (by simp [hi])
    · rw [hrsi2, hrdx2N]
      intro i hi; exact hke2 _ (by have := hpBytes i hi; rw [this]; rfl)
    · rw [hrsi2, hrdx2N]; exact hpNw
    · rw [hrsi2, hrdx2N]
      unfold Apart; rw [hsb2N]; omega
    · rw [hrdi2, hrsi2, hrdx2N]
      unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc2 (fun {m} hm => hupd hm) hupdPre fun st3 hpc3 hrsp3 hupdPost => ?_
  obtain ⟨hbufNew, hposNew, hsame3_2, hsav3⟩ := hupdPost
  dsimp only [updateShortStack] at hsame3_2
  rw [hrdi2, hrsi2, hrdx2N] at hbufNew
  rw [hrdi2, hrdx2N] at hposNew hsame3_2
  have hpc3' : st3.pc = Host.addrOf (k + Shake256.b3Offset) := by
    rw [hpc3, Nat.add_assoc, Shake256.b2_next]
  have hrsp3' : st3.data.regs.get64 .rsp = frm := by
    rw [show st3.data.regs.get64 .rsp = rspOf st3.data from rfl, hrsp3, hrsp2, hb0Add8]
  have hrbx3 : st3.data.regs.get64 .rbx = outPtr := (hsav3.1 .rbx (by decide)).trans hrbx2
  have hr13_3 : st3.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) :=
    (hsav3.1 .r13 (by decide)).trans hr13_2
  have hr14_3 : st3.data.regs.get64 .r14 = partsPtr + BitVec.ofNat 64 (16 * parts.length) :=
    (hsav3.1 .r14 (by decide)).trans hr14_2
  have hr15_3 : st3.data.regs.get64 .r15 = frm + 344#64 := (hsav3.1 .r15 (by decide)).trans hr15_2
  have hrbp3 : st3.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav3.1 .rbp (by decide)).trans hrbp2
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2 p (hke2 p hp')
  have hupdInSb : ∀ p,
      (InRange (frm + 344#64 + BitVec.ofNat 64 (200 + pos)) curP.2.length p ∨
       InRange (frm + 344#64 + 336#64) 8 p ∨
       InRange (stackBelow st2.data 64) 64 p) →
      InRange sb 1008 p := fun p hp' => by
    rw [inRange_iff hsbNw1008]
    rcases hp' with h1 | h2 | h3
    · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; omega
    · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h2; omega
    · rw [inRange_iff (by rw [hsb2N]; omega), hsb2N] at h3; omega
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame3_2 p (fun h' => hp' (hupdInSb p h')), hsame2 p hp']
  have hfrmUnch : ∀ off, (off < 544 + pos ∨ (688 ≤ off ∧ off < 728)) → 344 ≤ off →
      st3.data.dmem.get? (frm + BitVec.ofNat 64 off) = st.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off hoff1 hoff2 => by
    rw [hsame3_2 _ (by
      rintro (h1 | h2 | h3)
      · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)] at h1; omega
      · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)] at h2; omega
      · rw [inRange_iff (by rw [hsb2N]; omega), add_toNat (by omega), hsb2N] at h3; omega),
      hsame2_1 _ (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hstate3 : BytesAt st3.data.dmem (frm + 344#64) (List.replicate 200 0) := fun i hi => by
    rw [List.length_replicate] at hi
    rw [addr_add, hfrmUnch (344 + i) (.inl (by omega)) (by omega), ← addr_add]
    exact hI.stateZero i (by rw [List.length_replicate]; exact hi)
  have hpNw' : curP.1.toNat + curP.2.length ≤ 2 ^ 64 := hpNw
  have hcurUnch : EthXmss.Model.X64.bytesOf st2.data.dmem curP.1 curP.2.length = curP.2 := by
    apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf])
    intro i hi1 hi2
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hsame2 _ (fun hr => by
      rw [inRange_iff hsbNw1008, add_toNat (by omega)] at hr
      omega), hpBytes i hi2, Option.getD_some]
  rw [hcurUnch, addr_add] at hbufNew
  have hbuf3 : BytesAt st3.data.dmem (frm + 544#64) ((parts.take (idx + 1)).map (·.2)).flatten := by
    rw [List.map_take, flatten_take_succ _ (by simp [hidxLt])]
    have hpos' : ((parts.map (·.2)).take idx).flatten.length = pos := by rw [← List.map_take]
    have hbufI : BytesAt st.data.dmem (frm + 544#64) ((parts.map (·.2)).take idx).flatten := by
      rw [← List.map_take]; exact hI.bufBytes
    intro i hi
    have hi' : i < pos + curP.2.length := by simpa [List.length_append, hpos', curP] using hi
    by_cases hlt : i < pos
    · rw [addr_add, hfrmUnch (544 + i) (.inl (by omega)) (by omega), ← addr_add,
          List.getElem_append_left (by rw [hpos']; exact hlt)]
      exact hbufI i (by rw [hpos']; exact hlt)
    · rw [List.getElem_append_right (by rw [hpos']; omega)]
      have hsub : i - pos < curP.2.length := by omega
      have := hbufNew (i - pos) hsub
      rw [addr_add, show 344 + (200 + pos) + (i - pos) = 544 + i by omega, ← addr_add] at this
      simpa [curP, hpos'] using this
  have hpos3 : WordAt st3.data.dmem (frm + 680#64)
      (BitVec.ofNat 64 ((parts.take (idx + 1)).map (·.2)).flatten.length) := by
    rw [List.map_take, flatten_take_succ _ (by simp [hidxLt]), List.length_append]
    simpa [addr_add, pos, prevFlat, curP] using hposNew
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 688 ≤ o → o + 8 ≤ 728 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st3.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hfrmUnch (_ + i) (.inr ⟨by omega, by omega⟩) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  have hslots3 :
      WordAt st3.data.dmem (frm + 688#64) (m0.regs.get64 .rbx) ∧
      WordAt st3.data.dmem (frm + 696#64) (m0.regs.get64 .r12) ∧
      WordAt st3.data.dmem (frm + 704#64) (m0.regs.get64 .r13) ∧
      WordAt st3.data.dmem (frm + 712#64) (m0.regs.get64 .r14) ∧
      WordAt st3.data.dmem (frm + 720#64) (m0.regs.get64 .r15) :=
    ⟨hliftSlot (by decide) (by decide) hI.savedSlots.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.2⟩
  -- Step B: b3 (r12 = r13, cmp r14 r13, jne .LShake256_1)
  refine exec_at (infix_of Shake256.b3_in_code (by simp [Shake256.b3]) hp) shk_b3 (Env.wf_nil _)
    nofun hpc3' (match_nil _) fun st4 hm4' hpc4 => ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hm4'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp4 := (keep (match_nil _) hm4' .rsp rfl rfl).trans hrsp3'
  have hrbx4 := (keep (match_nil _) hm4' .rbx rfl rfl).trans hrbx3
  have hr14_4 := (keep (match_nil _) hm4' .r14 rfl rfl).trans hr14_3
  have hr15_4 := (keep (match_nil _) hm4' .r15 rfl rfl).trans hr15_3
  have hrbp4 := (keep (match_nil _) hm4' .rbp rfl rfl).trans hrbp3
  have hr12_4 : st4.data.regs.get64 .r12 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) :=
    (hm4'.regs .r12 _ rfl).trans hr13_3
  have hcmp : (SBool.not (.cmp .eq .W64 (.reg .r13) (.reg .r14))).eval (Env.ofMachine st3.data []) =
      !decide (idx + 1 = parts.length) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hr13_3, hr14_3]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro heq
      have hsub : BitVec.ofNat 64 (16 * (idx + 1)) = BitVec.ofNat 64 (16 * parts.length) := by
        have := congrArg (· - partsPtr) heq
        simpa [BitVec.add_comm partsPtr] using this
      have hcntLt' : parts.length < 136 := parts_length_lt hsumLt (fun i hi => (hpartAt i hi).1)
      have := congrArg BitVec.toNat hsub
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · intro heq; rw [heq]
  simp only [PcOk] at hpc4
  split at hpc4
  · rename_i hc
    rw [hcmp] at hc
    have hlt' : idx + 1 < parts.length := by simp at hc; omega
    exact .done _ (.inr ⟨hpc4.trans (hp.label Shake256.label_1_at), hlt', hrsp4, hrbx4, hr12_4, hr14_4,
      hr15_4, by rw [hd4]; exact hstate3, by rw [hd4]; exact hbuf3, by rw [hd4]; exact hpos3,
      by rw [hd4]; exact hslots3, fun p hp' => by rw [hd4]; exact hsame3 p hp',
      by rw [hd4]; exact hke3, hrbp4⟩)
  · rename_i hc
    rw [hcmp] at hc
    have heq : idx + 1 = parts.length := by simp at hc; omega
    have hpc4' : st4.pc = Host.addrOf (k + Shake256.b4Offset) := by
      rw [hpc4, Nat.add_assoc, Shake256.b3_next]
    rw [heq, List.take_length] at hbuf3 hpos3
    exact .done _ (.inl ⟨hpc4', hrsp4, hrbx4, by rw [hd4]; exact hstate3, by rw [hd4]; exact hbuf3,
      by rw [hd4]; exact hpos3, by rw [hd4]; exact hslots3, fun p hp' => by rw [hd4]; exact hsame3 p hp',
      by rw [hd4]; exact hke3, hrbp4⟩)

/-- Prologue (`b0`, `b1`) and parts absorption loop (`b2`, `b3`), reaching `AfterLoop` at `b4`. -/
private theorem prologue_and_loop (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0) :
    Eventually (step1 Host.exe) (AfterLoop m0 k parts)
      ⟨m0, Labels.label Shake256.entryLabel⟩ := by
  obtain ⟨hcnt, hstk, -, hgot, -, -, -, hparts⟩ := id hpre
  obtain ⟨hpartsPos, hsumLt, -, -, -, hpartAt⟩ := id hparts
  have hcntLt : parts.length < 136 := parts_length_lt hsumLt (fun i hi => (hpartAt i hi).1)
  have hsp1008 : 1008 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let partsPtr := m0.regs.get64 .rdi
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 736
  let frm := stackBelow m0 728
  have hspSb : (rspOf m0).toNat = sb.toNat + 1008 := by
    have := sub_toNat hsp1008; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 272 := by
    have := sub_toNat (a := rspOf m0) (n := 736) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 280 := by
    have := sub_toNat (a := rspOf m0) (n := 728) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 1016 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 744 := by unfold NoWrap; omega
  have hsbNw1008 : NoWrap sb 1008 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 744 := fun i hi => by
    have := hstk.2.2 (272 + i) (by show 272 + i < 1008 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (272 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (272 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hgotApartB0 : ∀ l ∈ (["memcpy", "memset"] : List Label), Apart b0 744 (gotAddr l) 8 := fun l hl => by
    have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
    unfold Apart; omega
  rw [hp.label Shake256.entry_at]
  -- Stage 1: b0 (prologue + memset(frm + 344, 0, 344))
  let retAddr0 := Host.addrOf (k + Shake256.entryOffset + Shake256.b0.length)
  let env0 := Env.ofMachine m0 [(b0, 744), (gotAddr "memset", 8)] (fun _ => 0) retAddr0.toBitVec
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hb0Map0, hb0Nw⟩,
    ⟨GotAt.mapped hgot (by simp), (hgot.1 "memset" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (hgotApartB0 "memset" (by simp)))
  have hm0 : Match env0 startB0 m0 := by
    have hm := match_ofMachine (m := m0) (regions := [(b0, 744), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := retAddr0.toBitVec) (sregions := [744, 8])
      (known := [(.rsp, .ptr 0 736)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = b0 + BitVec.ofInt 64 736 by
          rw [show BitVec.ofInt 64 736 = BitVec.ofNat 64 736 from rfl]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro i hi
    simpa [Env.base, Sym.eval] using GotAt.byte hgot (l := "memset") (by simp) hi
  refine exec_then (infix_of Shake256.b0_in_code (by simp [Shake256.b0]) hp) shk_b0 hwf0
    (fun _ _ => rfl) hm0 fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (b0, 744) := rfl
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange b0 736) :=
    same_region hm0' hwf0 hb0_0 (by decide) (by decide)
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hrsp0 : rspOf st0.data = b0 := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi0 : st0.data.regs.get64 .rdi = frm + 344#64 := by
    have h' := hm0'.regs .rdi _ rfl
    change st0.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 352 at h'
    rw [h', show BitVec.ofInt 64 352 = BitVec.ofNat 64 352 from rfl, ← hb0Add8, addr_add]
  have hrsi0 : st0.data.regs.get64 .rsi = 0#64 := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = 344#64 := hm0'.regs .rdx _ rfl
  have hrbx0 : st0.data.regs.get64 .rbx = outPtr := hm0'.regs .rbx _ rfl
  have hr12_0 : st0.data.regs.get64 .r12 = partsPtr := hm0'.regs .r12 _ rfl
  have hr15_0 : st0.data.regs.get64 .r15 = frm + 344#64 := by
    have h' := hm0'.regs .r15 _ rfl
    change st0.data.regs.get64 .r15 = b0 + BitVec.ofInt 64 352 at h'
    rw [h', show BitVec.ofInt 64 352 = BitVec.ofNat 64 352 from rfl, ← hb0Add8, addr_add]
  have hr14_0 : st0.data.regs.get64 .r14 = partsPtr + BitVec.ofNat 64 (16 * parts.length) := by
    have h' := hm0'.regs .r14 _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env0, hcnt,
      EthXmss.Model.X64.KeccakF.shiftCount_lit (by decide : 4 < 64)] at h'
    rw [h']
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : parts.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parts.length * 2 ^ 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * parts.length < 2 ^ 64)]
    omega
  have hrbp0 : st0.data.regs.get64 .rbp = m0.regs.get64 .rbp := hm0'.regs .rbp _ rfl
  have hslots0 :
      WordAt st0.data.dmem (frm + 688#64) (m0.regs.get64 .rbx) ∧
      WordAt st0.data.dmem (frm + 696#64) (m0.regs.get64 .r12) ∧
      WordAt st0.data.dmem (frm + 704#64) (m0.regs.get64 .r13) ∧
      WordAt st0.data.dmem (frm + 712#64) (m0.regs.get64 .r14) ∧
      WordAt st0.data.dmem (frm + 720#64) (m0.regs.get64 .r15) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← hb0Add8, addr_add]
      exact wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl
  have hret0 : retOf st0.data = retAddr0 := by
    rw [retOf, hrsp0]
    exact retOf_of_wordAt (by simpa [Sym.eval, env0] using wordAt_write (o := 0) hm0' hb0_0 (by decide) rfl)
  -- Call memset(frm + 344, 0, 344)
  have hms0Pre : MemsetPre st0.data := by
    refine ⟨⟨by rw [hrsp0, hb0N]; omega, by rw [hrsp0, hb0N]; omega, fun i hi => by
        rw [hrsp0, BitVec.sub_zero]; exact hke0 _ (hb0Map0 i (by omega))⟩, ?_, ?_, ?_⟩
    · show Mapped st0.data.dmem (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0, ← hb0Add8]; intro i hi; rw [addr_add, addr_add]; exact hke0 _ (hb0Map0 _ (by simp at hi; omega))
    · show NoWrap (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0]; unfold NoWrap; rw [add_toNat (by rw [hfrmN]; omega), hfrmN]; simp; omega
    · show Apart (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat (rspOf st0.data) 8
      rw [hrdi0, hrdx0, hrsp0]; unfold Apart; rw [add_toNat (by omega), hfrmN, hb0N]; simp
  refine call_then hpc0 hmemset hms0Pre fun st1 hpc1 hrsp1 hms0Post => ?_
  obtain ⟨-, hzero1, hsame1_0, hsav1⟩ := hms0Post
  dsimp only [EthXmss.Model.X64.reg] at hzero1 hsame1_0
  rw [hrdi0, hrsi0, hrdx0] at hzero1
  rw [hrdi0, hrdx0] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Shake256.b1Offset) := by
    rw [hpc1, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Shake256.entryOffset, Shake256.b0, Shake256.b1Offset])
  -- Execute b1 (nopalign 16)
  refine exec_at (infix_of Shake256.b1_in_code (by simp [Shake256.b1]) hp) shk_b1 (Env.wf_nil _)
    nofun hpc1' (match_nil _) fun st1b hm1b hpc1b => ?_
  have hd1b : st1b.data.dmem = st1.data.dmem := hm1b.dmem_eq (Env.wf_nil _) (by decide)
  have hpc2Init : st1b.pc = Host.addrOf (k + Shake256.b2Offset) := by
    simp only [PcOk] at hpc1b; rw [hpc1b, Nat.add_assoc, Shake256.b1_next]
  have hrsp1b : st1b.data.regs.get64 .rsp = frm := by
    rw [keep (match_nil _) hm1b .rsp rfl rfl, show st1.data.regs.get64 .rsp = rspOf st1.data from rfl,
        hrsp1, hrsp0, hb0Add8]
  have hrbx1b := (keep (match_nil _) hm1b .rbx rfl rfl).trans ((hsav1.1 .rbx (by decide)).trans hrbx0)
  have hr12_1b : st1b.data.regs.get64 .r12 = partsPtr + BitVec.ofNat 64 (16 * 0) := by
    rw [keep (match_nil _) hm1b .r12 rfl rfl, hsav1.1 .r12 (by decide), hr12_0]; simp
  have hr14_1b := (keep (match_nil _) hm1b .r14 rfl rfl).trans ((hsav1.1 .r14 (by decide)).trans hr14_0)
  have hr15_1b := (keep (match_nil _) hm1b .r15 rfl rfl).trans ((hsav1.1 .r15 (by decide)).trans hr15_0)
  have hrbp1b := (keep (match_nil _) hm1b .rbp rfl rfl).trans ((hsav1.1 .rbp (by decide)).trans hrbp0)
  have hsame1b : SameOutside m0.dmem st1b.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hd1b, hsame1_0 p (fun h1 => hp' (by
      rw [show (344#64).toNat = 344 from rfl] at h1
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)),
      hsame0 p (fun h0 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h0
        rw [inRange_iff hsbNw1008]; omega))]
  have hke1b : Kept m0.dmem st1b.data.dmem := fun p hp' => by rw [hd1b]; exact hsav1.2 p (hke0 p hp')
  have hzero1b : BytesAt st1b.data.dmem (frm + 344#64) (List.replicate 344 0) := by
    rw [show (344#64).toNat = 344 from rfl, show UInt8.ofNat (0#64).toNat = 0 from rfl] at hzero1
    rw [hd1b]; exact hzero1
  have hslots1b :
      WordAt st1b.data.dmem (frm + 688#64) (m0.regs.get64 .rbx) ∧
      WordAt st1b.data.dmem (frm + 696#64) (m0.regs.get64 .r12) ∧
      WordAt st1b.data.dmem (frm + 704#64) (m0.regs.get64 .r13) ∧
      WordAt st1b.data.dmem (frm + 712#64) (m0.regs.get64 .r14) ∧
      WordAt st1b.data.dmem (frm + 720#64) (m0.regs.get64 .r15) := by
    have lift : ∀ {o : Nat} {v : BitVec 64}, 688 ≤ o → o + 8 ≤ 728 →
        WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
        WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [hd1b, hsame1_0 _ (by
        rw [show (344#64).toNat = 344 from rfl,
            inRange_iff (by rw [add_toNat (by omega)]; omega),
            addr_add, add_toNat (by omega), add_toNat (by omega)]; omega)]
      exact hw i (by simp [hi])
    exact ⟨lift (by decide) (by decide) hslots0.1, lift (by decide) (by decide) hslots0.2.1,
      lift (by decide) (by decide) hslots0.2.2.1, lift (by decide) (by decide) hslots0.2.2.2.1,
      lift (by decide) (by decide) hslots0.2.2.2.2⟩
  have hpos0W : WordAt st1b.data.dmem (frm + 680#64) (BitVec.ofNat 64 0) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    have := hzero1b (336 + i) (by rw [List.length_replicate]; omega)
    rw [List.getElem_replicate, addr_add, show 344 + (336 + i) = 680 + i by omega, ← addr_add] at this
    rw [this]; congr 1
    simp only [List.getElem_map, List.getElem_range]
    interval_cases i <;> rfl
  -- Stage 2: Parts absorption loop
  have hloopInv0 : LoopInv m0 k parts 0 st1b :=
    ⟨hpc2Init, hpartsPos, hrsp1b, hrbx1b, hr12_1b, hr14_1b, hr15_1b,
     fun i hi => by
       rw [List.length_replicate] at hi
       have := hzero1b i (by rw [List.length_replicate]; omega)
       rw [List.getElem_replicate] at this
       rw [List.getElem_replicate]; exact this,
     fun _ hi => absurd hi (by simp), by simpa using hpos0W, hslots1b, hsame1b, hke1b, hrbp1b⟩
  exact Sym.loop (tr := step1 Host.exe) (Q := AfterLoop m0 k parts)
    (fun μ st => ∃ idx, μ = parts.length - idx ∧ LoopInv m0 k parts idx st)
    (fun _ _ ⟨idx, _, hI⟩ => Eventually.mono (loop_step hp hupd hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨parts.length - (idx + 1), by have := hI.lt; omega, idx + 1, rfl, h'⟩)
    ⟨0, rfl, hloopInv0⟩

/-- Post-loop finalization: from `AfterLoop` at `b4` through `memcpy`, padding `memset`, `0x1F`/`0x80`
XORs, 17-word rate XOR, `keccak_f`, 40-byte output copy, and `retq`. -/
private theorem finalize_step (hp : Placed Shake256.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0)
    {stL : MachineState} (hAL : AfterLoop m0 k parts stL) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Shake256Post parts m0 st.data)
      stL := by
  obtain ⟨-, hstk, ⟨hrcB, hrcNw, hrcAp⟩, hgot, houtMap, houtNw, houtAp, hparts⟩ := id hpre
  obtain ⟨-, hsumLt, -, -, -, -⟩ := id hparts
  have hsp1008 : 1008 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 736
  let frm := stackBelow m0 728
  let msg := (parts.map (·.2)).flatten
  have hmsgLen : msg.length = (parts.map (·.2.length)).sum := by
    simp only [msg, length_flatten_eq_sum, List.map_map]; rfl
  have hmsgLt : msg.length < 136 := by omega
  have hspSb : (rspOf m0).toNat = sb.toNat + 1008 := by
    have := sub_toNat hsp1008; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 272 := by
    have := sub_toNat (a := rspOf m0) (n := 736) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 280 := by
    have := sub_toNat (a := rspOf m0) (n := 728) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 1016 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 744 := by unfold NoWrap; omega
  have hsbNw1008 : NoWrap sb 1008 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 744 := fun i hi => by
    have := hstk.2.2 (272 + i) (by show 272 + i < 1008 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (272 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (272 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hgotApartB0 : ∀ l ∈ (["memcpy", "memset"] : List Label), Apart b0 744 (gotAddr l) 8 := fun l hl => by
    have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
    unfold Apart; omega
  -- Stage 3: b4 (memcpy(frm, frm + 344, 344))
  have hb0MapL : Mapped stL.data.dmem b0 744 := fun i hi => hAL.kept _ (hb0Map0 i hi)
  have hgotMcL : ∀ i < 8, stL.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) := fun i hi => by
    apply hAL.same
    have hnwG : (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 := (hgot.1 "memcpy" (by simp)).2.1
    have hapG : (gotAddr "memcpy").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr "memcpy").toNat :=
      (hgot.1 "memcpy" (by simp)).2.2.1
    rw [inRange_iff hsbNw1008, add_toNat (by omega)]
    omega
  let retAddr4 := Host.addrOf (k + Shake256.b4Offset + Shake256.b4.length)
  let env4 := Env.ofMachine stL.data [(b0, 744), (gotAddr "memcpy", 8)] (fun _ => 0) retAddr4.toBitVec
  have hwf4 : env4.WF := Env.wf_of ⟨⟨hb0MapL, hb0Nw⟩,
    ⟨fun i hi => by show (stL.data.dmem.get? _).isSome = true; rw [hgotMcL i hi]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "memcpy" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (hgotApartB0 "memcpy" (by simp)))
  have hm4 : Match env4 startB4 stL.data := by
    have hm := match_ofMachine (m := stL.data) (regions := [(b0, 744), (gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := retAddr4.toBitVec) (sregions := [744, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcpy", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hAL.rsp.trans hb0Add8.symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    show stL.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memcpy").toBitVec i)
    rw [Nat.zero_add, hgotMcL i hi]; exact GotAt.byte hgot (l := "memcpy") (by simp) hi
  refine exec_at (infix_of Shake256.b4_in_code (by simp [Shake256.b4]) hp) shk_b4 hwf4 (fun _ _ => rfl)
    hAL.pc hm4 fun st4 hm4' hpc4 => ?_
  have hb4_0 : env4.regions[0]? = some (b0, 744) := rfl
  have hsame4_L : SameOutside stL.data.dmem st4.data.dmem (InRange b0 8) :=
    same_region hm4' hwf4 hb4_0 (by decide) (by decide)
  have hsame4 : SameOutside m0.dmem st4.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame4_L p (fun h8 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h8
      rw [inRange_iff hsbNw1008]; omega)), hAL.same p hp']
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hm4'.kept hwf4 p (hAL.kept p hp')
  have hrsp4 : rspOf st4.data = b0 := (hm4'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi4 : st4.data.regs.get64 .rdi = frm := (hm4'.regs .rdi _ rfl).trans hb0Add8
  have hrsi4 : st4.data.regs.get64 .rsi = frm + 344#64 := by
    have h' := hm4'.regs .rsi _ rfl
    change st4.data.regs.get64 .rsi = b0 + BitVec.ofInt 64 352 at h'
    rw [h', show BitVec.ofInt 64 352 = BitVec.ofNat 64 352 from rfl, ← hb0Add8, addr_add]
  have hrdx4 : st4.data.regs.get64 .rdx = 344#64 := hm4'.regs .rdx _ rfl
  have hr14_4 : st4.data.regs.get64 .r14 = frm := (hm4'.regs .r14 _ rfl).trans hb0Add8
  have hrbx4 := (keep hm4 hm4' .rbx rfl rfl).trans hAL.rbx
  have hrbp4 := (keep hm4 hm4' .rbp rfl rfl).trans hAL.rbp
  have hmcPre4 : MemcpyPre st4.data := by
    refine ⟨⟨by rw [hrsp4]; omega, by rw [hrsp4]; omega, fun i hi => by
        rw [hrsp4, BitVec.sub_zero]; exact hke4 _ (hb0Map0 i (by omega))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st4.data.dmem (st4.data.regs.get64 .rdi) (st4.data.regs.get64 .rdx).toNat
      rw [hrdi4, hrdx4, show (344#64).toNat = 344 from rfl, ← hb0Add8]; intro i hi
      rw [addr_add]; exact hke4 _ (hb0Map0 (8 + i) (by omega))
    · show Mapped st4.data.dmem (st4.data.regs.get64 .rsi) (st4.data.regs.get64 .rdx).toNat
      rw [hrsi4, hrdx4, show (344#64).toNat = 344 from rfl]; intro i hi
      rw [show frm + 344#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (352 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke4 _ (hb0Map0 (352 + i) (by omega))
    · show NoWrap (st4.data.regs.get64 .rdi) (st4.data.regs.get64 .rdx).toNat
      rw [hrdi4, hrdx4, show (344#64).toNat = 344 from rfl]; unfold NoWrap; omega
    · show NoWrap (st4.data.regs.get64 .rsi) (st4.data.regs.get64 .rdx).toNat
      rw [hrsi4, hrdx4, show (344#64).toNat = 344 from rfl]; unfold NoWrap
      rw [add_toNat (by omega)]; omega
    · show Apart (st4.data.regs.get64 .rdi) (st4.data.regs.get64 .rdx).toNat
          (st4.data.regs.get64 .rsi) (st4.data.regs.get64 .rdx).toNat
      rw [hrdi4, hrsi4, hrdx4, show (344#64).toNat = 344 from rfl]; unfold Apart
      rw [add_toNat (by omega)]; omega
    · show Apart (st4.data.regs.get64 .rdi) (st4.data.regs.get64 .rdx).toNat (rspOf st4.data) 8
      rw [hrdi4, hrdx4, hrsp4, show (344#64).toNat = 344 from rfl]; unfold Apart; omega
  refine call_then hpc4 hmemcpy hmcPre4 fun st5 hpc5 hrsp5 hmcPost4 => ?_
  obtain ⟨-, hcop5, hsame5_4, hsav5⟩ := hmcPost4
  dsimp only [EthXmss.Model.X64.reg] at hcop5 hsame5_4
  rw [hrdi4, hrsi4, hrdx4, show (344#64).toNat = 344 from rfl] at hcop5
  rw [hrdi4, hrdx4, show (344#64).toNat = 344 from rfl] at hsame5_4
  have hpc5' : st5.pc = Host.addrOf (k + Shake256.b5Offset) := by
    rw [hpc5, Nat.add_assoc, Shake256.b4_next]
  have hrsp5' : st5.data.regs.get64 .rsp = frm := by
    rw [show st5.data.regs.get64 .rsp = rspOf st5.data from rfl, hrsp5, hrsp4, hb0Add8]
  have hr14_5 : st5.data.regs.get64 .r14 = frm := (hsav5.1 .r14 (by decide)).trans hr14_4
  have hrbx5 : st5.data.regs.get64 .rbx = outPtr := (hsav5.1 .rbx (by decide)).trans hrbx4
  have hrbp5 : st5.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav5.1 .rbp (by decide)).trans hrbp4
  have hke5 : Kept m0.dmem st5.data.dmem := fun p hp' => hsav5.2 p (hke4 p hp')
  have hsame5 : SameOutside m0.dmem st5.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame5_4 p (fun h1 => hp' (by
      rw [inRange_iff (by omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)), hsame4 p hp']
  -- What is now in [frm, frm + 344)?
  have hcopyByte5 : ∀ i < 344,
      st5.data.dmem.get? (frm + BitVec.ofNat 64 i) = stL.data.dmem.get? (frm + BitVec.ofNat 64 (344 + i)) := fun i hi => by
    have hc := hcop5 i (by simp [EthXmss.Model.X64.bytesOf, hi])
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range] at hc
    rw [hc, hsame4_L _ (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega),
      addr_add]
    have hmap := hb0MapL (8 + (344 + i)) (by omega)
    rw [show b0 + BitVec.ofNat 64 (8 + (344 + i)) = frm + BitVec.ofNat 64 (344 + i) by
      rw [← addr_add, hb0Add8]] at hmap
    revert hmap; cases stL.data.dmem.get? (frm + BitVec.ofNat 64 (344 + i)) <;> simp
  have hstate5 : BytesAt st5.data.dmem frm (List.replicate 200 0) := fun i hi => by
    rw [List.length_replicate] at hi
    rw [hcopyByte5 i (by omega), ← addr_add]
    exact hAL.stateZero i (by rw [List.length_replicate]; exact hi)
  have hbuf5 : BytesAt st5.data.dmem (frm + 200#64) msg := fun i hi => by
    rw [addr_add, hcopyByte5 (200 + i) (by omega), show 344 + (200 + i) = 544 + i by omega, ← addr_add]
    exact hAL.bufBytes i hi
  have hpos5 : WordAt st5.data.dmem (frm + 336#64) (BitVec.ofNat 64 msg.length) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hcopyByte5 (336 + i) (by omega), show 344 + (336 + i) = 680 + i by omega, ← addr_add]
    exact hAL.posWord i (by simp [hi])
  -- Stage 4: b5 (pos = min(336(%rsp), 135) = msg.length, call memset(frm + 200 + msg.length, 0, 136 - msg.length))
  have hgotMs5 : ∀ i < 8, st5.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame5
    have hnwG : (gotAddr "memset").toNat + 8 ≤ 2 ^ 64 := (hgot.1 "memset" (by simp)).2.1
    have hapG : (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ (gotAddr "memset").toNat :=
      (hgot.1 "memset" (by simp)).2.2.1
    rw [inRange_iff hsbNw1008, add_toNat (by omega)]
    omega
  let retAddr5 := Host.addrOf (k + Shake256.b5Offset + Shake256.b5.length)
  let env5 := Env.ofMachine st5.data [(b0, 744), (gotAddr "memset", 8)] (fun _ => 0) retAddr5.toBitVec
  have hwf5 : env5.WF := Env.wf_of ⟨⟨fun i hi => hke5 _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨fun i hi => by show (st5.data.dmem.get? _).isSome = true; rw [hgotMs5 i hi]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "memset" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (hgotApartB0 "memset" (by simp)))
  have hm5 : Match env5 startB5 st5.data := by
    have hm := match_ofMachine (m := st5.data) (regions := [(b0, 744), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := retAddr5.toBitVec) (sregions := [744, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp5'.trans hb0Add8.symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro i hi
    show st5.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memset").toBitVec i)
    rw [Nat.zero_add, hgotMs5 i hi]; exact GotAt.byte hgot (l := "memset") (by simp) hi
  have hposLoad5 : env5.load 0 344 8 = BitVec.ofNat 64 msg.length := by
    apply load_of_wordAt (r := 0)
    show WordAt st5.data.dmem (b0 + 344#64) (BitVec.ofNat 64 msg.length)
    rwa [show b0 + 344#64 = frm + 336#64 by rw [← hb0Add8, addr_add]]
  have hmin135 : (Sym.ite (.cmp .ult .W64 (.load 0 344 8) (.lit 135)) (.load 0 344 8) (.lit 135)).eval env5 =
      BitVec.ofNat 64 msg.length := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hposLoad5]
    have hltN : (BitVec.ofNat 64 msg.length).toNat = msg.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hltN, show (135#64).toNat = 135 from rfl]
    by_cases h135 : msg.length < 135
    · simp [h135]
    · have heq : msg.length = 135 := by omega
      simp [heq]
  refine exec_at (infix_of Shake256.b5_in_code (by simp [Shake256.b5]) hp) shk_b5 hwf5 (fun _ _ => rfl)
    hpc5' hm5 fun st5b hm5' hpc5b => ?_
  have hb5_0 : env5.regions[0]? = some (b0, 744) := rfl
  have hsame5b_5 : SameOutside st5.data.dmem st5b.data.dmem (InRange b0 8) :=
    same_region hm5' hwf5 hb5_0 (by decide) (by decide)
  have hsame5b : SameOutside m0.dmem st5b.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame5b_5 p (fun h8 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h8
      rw [inRange_iff hsbNw1008]; omega)), hsame5 p hp']
  have hke5b : Kept m0.dmem st5b.data.dmem := fun p hp' => hm5'.kept hwf5 p (hke5 p hp')
  have hrsp5b : rspOf st5b.data = b0 := (hm5'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hr15_5b : st5b.data.regs.get64 .r15 = BitVec.ofNat 64 msg.length := (hm5'.regs .r15 _ rfl).trans hmin135
  have hr14_5b := (keep hm5 hm5' .r14 rfl rfl).trans hr14_5
  have hrbx5b := (keep hm5 hm5' .rbx rfl rfl).trans hrbx5
  have hrbp5b := (keep hm5 hm5' .rbp rfl rfl).trans hrbp5
  have hrdi5b : st5b.data.regs.get64 .rdi = frm + BitVec.ofNat 64 (200 + msg.length) := by
    have h' := hm5'.regs .rdi _ rfl
    change st5b.data.regs.get64 .rdi =
      BinOp.apply .add .W64 200#64
        (BinOp.apply .add .W64 (b0 + 8#64)
          ((Sym.ite (.cmp .ult .W64 (.load 0 344 8) (.lit 135)) (.load 0 344 8) (.lit 135)).eval env5)) at h'
    rw [hmin135] at h'
    simp only [BinOp.apply, low_W64, ext_W64] at h'
    rw [h', hb0Add8, BitVec.add_comm 200#64, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 msg.length),
        show 200#64 + BitVec.ofNat 64 msg.length = BitVec.ofNat 64 (200 + msg.length) from (BitVec.ofNat_add _ _).symm]
  have hrsi5b : st5b.data.regs.get64 .rsi = 0#64 := hm5'.regs .rsi _ rfl
  have hrdx5b : st5b.data.regs.get64 .rdx = BitVec.ofNat 64 (136 - msg.length) := by
    have h' := hm5'.regs .rdx _ rfl
    change st5b.data.regs.get64 .rdx =
      BinOp.apply .sub .W64 136#64
        ((Sym.ite (.cmp .ult .W64 (.load 0 344 8) (.lit 135)) (.load 0 344 8) (.lit 135)).eval env5) at h'
    rw [hmin135] at h'
    simp only [BinOp.apply, low_W64, ext_W64] at h'
    rw [h']
    apply BitVec.eq_of_toNat_eq
    change (136#64 - BitVec.ofNat 64 msg.length).toNat = (BitVec.ofNat 64 (136 - msg.length)).toNat
    rw [sub_toNat (by rw [show (136#64).toNat = 136 from rfl]; omega),
        show (136#64).toNat = 136 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx5bN : (st5b.data.regs.get64 .rdx).toNat = 136 - msg.length := by
    rw [hrdx5b]; change (BitVec.ofNat 64 (136 - msg.length)).toNat = 136 - msg.length
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- Call memset(frm + 200 + msg.length, 0, 136 - msg.length)
  have hms5Pre : MemsetPre st5b.data := by
    refine ⟨⟨by rw [hrsp5b]; omega, by rw [hrsp5b]; omega, fun i hi => by
        rw [hrsp5b, BitVec.sub_zero]; exact hke5b _ (hb0Map0 i (by omega))⟩, ?_, ?_, ?_⟩
    · show Mapped st5b.data.dmem (st5b.data.regs.get64 .rdi) (st5b.data.regs.get64 .rdx).toNat
      rw [hrdi5b, hrdx5bN]; intro i hi
      rw [show frm + BitVec.ofNat 64 (200 + msg.length) + BitVec.ofNat 64 i =
            b0 + BitVec.ofNat 64 (8 + (200 + msg.length) + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke5b _ (hb0Map0 (8 + (200 + msg.length) + i) (by omega))
    · show NoWrap (st5b.data.regs.get64 .rdi) (st5b.data.regs.get64 .rdx).toNat
      rw [hrdi5b, hrdx5bN]; unfold NoWrap
      rw [add_toNat (by omega)]; omega
    · show Apart (st5b.data.regs.get64 .rdi) (st5b.data.regs.get64 .rdx).toNat (rspOf st5b.data) 8
      rw [hrdi5b, hrdx5bN, hrsp5b]; unfold Apart
      rw [add_toNat (by omega)]; omega
  refine call_then hpc5b hmemset hms5Pre fun st6 hpc6 hrsp6 hms5Post => ?_
  obtain ⟨-, hpadZ6, hsame6_5b, hsav6⟩ := hms5Post
  dsimp only [EthXmss.Model.X64.reg] at hpadZ6 hsame6_5b
  rw [hrdi5b, hrsi5b, hrdx5bN] at hpadZ6
  rw [hrdi5b, hrdx5bN] at hsame6_5b
  have hpc6' : st6.pc = Host.addrOf (k + Shake256.b6Offset) := by
    rw [hpc6, Nat.add_assoc, Shake256.b5_next]
  have hrsp6' : st6.data.regs.get64 .rsp = frm := by
    rw [show st6.data.regs.get64 .rsp = rspOf st6.data from rfl, hrsp6, hrsp5b, hb0Add8]
  have hr15_6 : st6.data.regs.get64 .r15 = BitVec.ofNat 64 msg.length := (hsav6.1 .r15 (by decide)).trans hr15_5b
  have hr14_6 : st6.data.regs.get64 .r14 = frm := (hsav6.1 .r14 (by decide)).trans hr14_5b
  have hrbx6 : st6.data.regs.get64 .rbx = outPtr := (hsav6.1 .rbx (by decide)).trans hrbx5b
  have hrbp6 : st6.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav6.1 .rbp (by decide)).trans hrbp5b
  have hke6 : Kept m0.dmem st6.data.dmem := fun p hp' => hsav6.2 p (hke5b p hp')
  have hsame6 : SameOutside m0.dmem st6.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame6_5b p (fun h1 => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)), hsame5b p hp']
  -- Before b6a: [frm, frm+200) is 0, [frm+200, frm+200+msg.length) is msg, [frm+200+msg.length, frm+336) is 0.
  have hst6Unch : ∀ off < 200 + msg.length,
      st6.data.dmem.get? (frm + BitVec.ofNat 64 off) = st5.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hsame6_5b _ (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame5b_5 _ (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  -- Stage 5a: b6a (xorb $31, 200(%rsp,%r15))
  let padAddr := frm + BitVec.ofNat 64 (200 + msg.length)
  have hpadNw : NoWrap padAddr 1 := by unfold NoWrap; rw [add_toNat (by omega)]; omega
  let env6a := Env.ofMachine st6.data [(padAddr, 1)]
  have hwf6a : env6a.WF := Env.wf_of ⟨⟨fun i hi => by
    rw [show padAddr + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (8 + (200 + msg.length) + i) by
      dsimp only [padAddr]; rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
    exact hke6 _ (hb0Map0 (8 + (200 + msg.length) + i) (by omega)), hpadNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6a : Match env6a startB6a st6.data :=
    match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, Env.base,
        hrsp6', hr15_6]
      change frm + BitVec.ofNat 64 msg.length + 200#64 = padAddr + 0#64
      rw [BitVec.add_zero, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 msg.length),
          show 200#64 + BitVec.ofNat 64 msg.length = BitVec.ofNat 64 (200 + msg.length) from (BitVec.ofNat_add _ _).symm], trivial⟩
  refine exec_at (infix_of b6a_in_code (by decide) hp) shk_b6a hwf6a nofun hpc6'
    hm6a fun st6a hm6a' hpc6a => ?_
  have hpc6b : st6a.pc = Host.addrOf (k + (Shake256.b6Offset + 1)) := by
    simp only [PcOk] at hpc6a; rw [hpc6a, Nat.add_assoc]; rfl
  have hrsp6a := (keep hm6a hm6a' .rsp rfl rfl).trans hrsp6'
  have hr14_6a := (keep hm6a hm6a' .r14 rfl rfl).trans hr14_6
  have hrbx6a := (keep hm6a hm6a' .rbx rfl rfl).trans hrbx6
  have hrbp6a := (keep hm6a hm6a' .rbp rfl rfl).trans hrbp6
  have hke6a : Kept m0.dmem st6a.data.dmem := fun p hp' => hm6a'.kept hwf6a p (hke6 p hp')
  have hsame6a_6 : SameOutside st6.data.dmem st6a.data.dmem (InRange padAddr 1) :=
    same_region hm6a' hwf6a (r := 0) rfl (by decide) (by decide)
  have hsame6a : SameOutside m0.dmem st6a.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame6a_6 p (fun h1 => hp' (by
      rw [inRange_iff hpadNw, add_toNat (by omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)), hsame6 p hp']
  have hbyte6a_pad : st6a.data.dmem.get? padAddr = some (0x1F : UInt8) := by
    have hm_0 := hm6a'.mem 0 padAddr 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hm_0
    rw [hm_0]
    change some (byteOf (BinOp.apply .xor .W8 (env6a.load 0 0 1) 31#64) 0) = some (0x1F : UInt8)
    rw [env_load1_eq]
    have hz0 : (env6a.mem0.get? (env6a.base 0 + 0#64)).getD 0 = 0 := by
      show (st6.data.dmem.get? (padAddr + 0#64)).getD 0 = 0
      rw [BitVec.add_zero]
      have := hpadZ6 0 (by rw [List.length_replicate]; omega)
      rw [BitVec.add_zero, List.getElem_replicate] at this
      rw [this]; rfl
    rw [hz0]; rfl
  -- Stage 5b: b6b (xorb $-128, 335(%rsp))
  let env6b := Env.ofMachine st6a.data [(b0, 744)]
  have hwf6b : env6b.WF := Env.wf_of ⟨⟨fun i hi => hke6a _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6b : Match env6b startB6b st6a.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp6a.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b6b_in_code (by decide) hp) shk_b6b hwf6b nofun hpc6b
    hm6b fun st6b hm6b' hpc6b' => ?_
  have hpc6c : st6b.pc = Host.addrOf (k + (Shake256.b6Offset + 2)) := by
    simp only [PcOk] at hpc6b'; rw [hpc6b', Nat.add_assoc]; rfl
  have hrsp6b : st6b.data.regs.get64 .rsp = frm := (hm6b'.regs .rsp _ rfl).trans hb0Add8
  have hr14_6b := (keep hm6b hm6b' .r14 rfl rfl).trans hr14_6a
  have hrbx6b := (keep hm6b hm6b' .rbx rfl rfl).trans hrbx6a
  have hrbp6b := (keep hm6b hm6b' .rbp rfl rfl).trans hrbp6a
  have hke6b : Kept m0.dmem st6b.data.dmem := fun p hp' => hm6b'.kept hwf6b p (hke6a p hp')
  have hsame6b_6a : SameOutside st6a.data.dmem st6b.data.dmem (InRange (frm + 335#64) 1) := fun p hp' =>
    hm6b'.get?_mem0 hwf6b fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head =>
        cases hb; dsimp only at h1 h2
        apply hp'
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
        omega
      | tail _ hw => cases hw
  have hsame6b : SameOutside m0.dmem st6b.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame6b_6a p (fun h1 => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)), hsame6a p hp']
  -- Now [frm + 200, frm + 336) holds EXACTLY `padBlock msg` and [frm, frm + 200) is all zeros!
  have hstate6b : ∀ j < 200, st6b.data.dmem.get? (frm + BitVec.ofNat 64 j) = some 0 := fun j hj => by
    rw [hsame6b_6a _ (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame6a_6 _ (by
        rw [inRange_iff hpadNw, add_toNat (by omega), add_toNat (by omega)]; omega),
      hst6Unch j (by omega)]
    have := hstate5 j (by rw [List.length_replicate]; exact hj)
    rwa [List.getElem_replicate] at this
  have hblock6b : ∀ j < 136, st6b.data.dmem.get? (frm + BitVec.ofNat 64 (200 + j)) = some (padByte msg j) := fun j hj => by
    by_cases h135 : j = 135
    · subst h135
      have hm_343 := hm6b'.mem 0 b0 744 rfl 343 (by decide)
      rw [show b0 + 343#64 = frm + 335#64 by rw [← hb0Add8, addr_add]] at hm_343
      rw [hm_343]
      change some (byteOf (BinOp.apply .xor .W8 (env6b.load 0 343 1) 18446744073709551488#64) 0) = some (padByte msg 135)
      rw [env_load1_eq]
      have hb343 : (env6b.mem0.get? (env6b.base 0 + 343#64)).getD 0 =
          if msg.length = 135 then (0x1F : UInt8) else 0 := by
        show (st6a.data.dmem.get? (b0 + 343#64)).getD 0 = _
        rw [show b0 + 343#64 = frm + 335#64 by rw [← hb0Add8, addr_add]]
        by_cases hm135 : msg.length = 135
        · simp only [hm135, ↓reduceIte]
          have : frm + 335#64 = padAddr := by simp [padAddr, hm135]
          rw [this, hbyte6a_pad]; rfl
        · simp only [hm135, ↓reduceIte]
          rw [hsame6a_6 _ (by
            rw [inRange_iff hpadNw, add_toNat (by omega), add_toNat (by omega)]; omega)]
          have := hpadZ6 (135 - msg.length) (by rw [List.length_replicate]; omega)
          rw [addr_add, show 200 + msg.length + (135 - msg.length) = 335 by omega,
              List.getElem_replicate] at this
          rw [this]; rfl
      rw [hb343]; congr 1
      rw [byteOf_xor_byte _ 18446744073709551488#64 0x80 (by decide)]
      unfold padByte
      by_cases hm135 : msg.length = 135
      · simp [hm135]
      · have hne : 135 ≠ msg.length := by omega
        have hlt : ¬(135 < msg.length) := by omega
        simp [hm135, hne, hlt]
    · rw [hsame6b_6a _ (by
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)]; omega)]
      by_cases hlt : j < msg.length
      · rw [hsame6a_6 _ (by
          rw [inRange_iff hpadNw, add_toNat (by omega), add_toNat (by omega)]; omega),
          hst6Unch (200 + j) (by omega), ← addr_add]
        have := hbuf5 j hlt
        rw [this]; congr 1
        unfold padByte
        have hne : j ≠ msg.length := by omega
        simp [hlt, hne, h135, List.getD_eq_getElem?_getD]
      · by_cases heq : j = msg.length
        · subst heq
          have : frm + BitVec.ofNat 64 (200 + msg.length) = padAddr := rfl
          rw [this, hbyte6a_pad]; congr 1; unfold padByte; simp [h135]
        · rw [hsame6a_6 _ (by
            rw [inRange_iff hpadNw, add_toNat (by omega), add_toNat (by omega)]; omega)]
          have := hpadZ6 (j - msg.length) (by rw [List.length_replicate]; omega)
          rw [addr_add, show 200 + msg.length + (j - msg.length) = 200 + j by omega,
              List.getElem_replicate] at this
          unfold padByte
          simpa [hlt, heq, h135] using this
  -- Stage 5c: b6c (17 word XORs into zero state + call keccak_f)
  let retAddr6c := Host.addrOf (k + (Shake256.b6Offset + 2) + b6c.length)
  let env6c := Env.ofMachine st6b.data [(b0, 744)] (fun _ => 0) retAddr6c.toBitVec
  have hwf6c : env6c.WF := Env.wf_of ⟨⟨fun i hi => hke6b _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6c : Match env6c startB6c st6b.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp6b.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b6c_in_code (by decide) hp) shk_b6c hwf6c (fun _ _ => rfl)
    hpc6c hm6c fun st6c hm6c' hpc6c => ?_
  have hb6c_0 : env6c.regions[0]? = some (b0, 744) := rfl
  have hsame6c_6b : SameOutside st6b.data.dmem st6c.data.dmem (InRange b0 144) :=
    same_region hm6c' hwf6c hb6c_0 (by decide) (by decide)
  have hsame6c : SameOutside m0.dmem st6c.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame6c_6b p (fun h1 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h1
      rw [inRange_iff hsbNw1008]; omega)), hsame6b p hp']
  have hke6c : Kept m0.dmem st6c.data.dmem := fun p hp' => hm6c'.kept hwf6c p (hke6b p hp')
  have hrsp6c : rspOf st6c.data = b0 := (hm6c'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi6c : st6c.data.regs.get64 .rdi = frm := (hm6c'.regs .rdi _ rfl).trans hr14_6b
  have hrbx6c := (keep hm6c hm6c' .rbx rfl rfl).trans hrbx6b
  have hrbp6c := (keep hm6c hm6c' .rbp rfl rfl).trans hrbp6b
  -- Show [frm, frm + 200) holds `padBlock msg ++ List.replicate 64 0`!
  have hzeroWord : ∀ j < 17, env6c.load 0 (8 + 8 * j) 8 = 0#64 := fun j hj =>
    xor_zero_word fun t ht => by
      show (st6b.data.dmem.get? (b0 + BitVec.ofNat 64 (8 + 8 * j + t))).getD 0 = 0
      rw [show b0 + BitVec.ofNat 64 (8 + 8 * j + t) = frm + BitVec.ofNat 64 (8 * j + t) by
        rw [← hb0Add8, addr_add]; congr 2; omega, hstate6b (8 * j + t) (by omega)]; rfl
  have hwordXor : ∀ j < 17, ∀ t < 8,
      st6c.data.dmem.get? (frm + BitVec.ofNat 64 (8 * j + t)) = some (padByte msg (8 * j + t)) := fun j hj t ht => by
    have hlo : 8 * j < 136 := by omega
    rw [← hb0Add8, addr_add, show 8 + (8 * j + t) = (8 + 8 * j) + t by omega]
    have hbyteEq : ∀ {S : SState} (_hm : Match env6c S st6c.data) (wOff bOff : Nat),
        firstOverlap 0 wOff 8 S.mem =
          some ⟨0, wOff, 8, .bin .xor .W64 (.load 0 wOff 8) (.load 0 bOff 8)⟩ →
        wOff = 8 + 8 * j → bOff = 208 + 8 * j →
        st6c.data.dmem.get? (b0 + BitVec.ofNat 64 (wOff + t)) = some (padByte msg (8 * j + t)) := by
      intro S hm wOff bOff hfo hwOff hbOff
      have hbw := wordAt_write hm hb6c_0 (o := wOff) (by omega) hfo t (by simp [ht])
      simp only [List.getElem_map, List.getElem_range] at hbw
      rw [addr_add] at hbw
      rw [hbw]; congr 1
      change byteOf (env6c.load 0 wOff 8 ^^^ env6c.load 0 bOff 8) t = padByte msg (8 * j + t)
      rw [hwOff, hzeroWord j hj, BitVec.zero_xor, byteOf_load ht (by decide), hbOff]
      show (st6b.data.dmem.get? (b0 + BitVec.ofNat 64 (208 + 8 * j + t))).getD 0 = padByte msg (8 * j + t)
      rw [show b0 + BitVec.ofNat 64 (208 + 8 * j + t) = frm + BitVec.ofNat 64 (200 + (8 * j + t)) by
        rw [← hb0Add8, addr_add]; congr 2; omega, hblock6b (8 * j + t) (by omega)]; rfl
    interval_cases j <;> exact hbyteEq hm6c' _ _ rfl rfl rfl
  have hkfInput : EthXmss.Model.X64.bytesOf st6c.data.dmem frm 200 = EthVRF.Shake.padBlock msg ++ List.replicate 64 0 := by
    apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf, padBlock_length hmsgLt])
    intro i hi1 hi2
    have hi200 : i < 200 := by simpa [EthXmss.Model.X64.bytesOf] using hi1
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
    by_cases h136 : i < 136
    · have hw := hwordXor (i / 8) (by omega) (i % 8) (by omega)
      rw [show 8 * (i / 8) + i % 8 = i by omega] at hw
      rw [hw, Option.getD_some, List.getElem_append_left (by rw [padBlock_length hmsgLt]; exact h136),
          padBlock_getElem hmsgLt]
    · rw [hsame6c_6b _ (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
        hstate6b i hi200, Option.getD_some,
        List.getElem_append_right (by rw [padBlock_length hmsgLt]; omega),
        List.getElem_replicate]
  -- Call keccak_f(frm)
  have hkfPre : VrfKeccakFPre st6c.data := by
    unfold VrfKeccakFPre
    dsimp only [vrfKeccakFStack]
    have hsbKf : stackBelow st6c.data 272 = sb := by
      apply BitVec.eq_of_toNat_eq
      unfold stackBelow; rw [hrsp6c, sub_toNat (by omega)]; omega
    refine ⟨⟨by rw [hrsp6c]; omega, by rw [hrsp6c]; omega, fun i hi => by
        show (st6c.data.dmem.get? (stackBelow st6c.data 272 + BitVec.ofNat 64 i)).isSome = true
        rw [hsbKf]; exact hke6c _ (hstk.2.2 i (by show i < 1008 + 8; omega))⟩,
      ⟨fun i hi => by
        rw [hsame6c _ (fun hr => by
          have hlen : rcBytes.length = 192 := by
            rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
                Native.Keccak.Proof.length_wordsBytes]; rfl
          rw [hlen] at hi
          rw [inRange_iff hsbNw1008, add_toNat (by unfold NoWrap at hrcNw; omega)] at hr
          have hrcAp' : vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ vrfRcAddr.toNat := hrcAp
          omega)]
        exact hrcB i hi,
       hrcNw,
       by rw [hsbKf]; have hrcAp' : vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ vrfRcAddr.toNat := hrcAp
          unfold Apart; omega⟩,
      by rw [hrdi6c, ← hb0Add8]; intro i hi; rw [addr_add]; exact hke6c _ (hb0Map0 (8 + i) (by omega)),
      by rw [hrdi6c]; unfold NoWrap; omega,
      by rw [hrdi6c, hsbKf]; unfold Apart; omega⟩
  refine call_then hpc6c hkf hkfPre fun st7 hpc7 hrsp7 hkfPost => ?_
  obtain ⟨hkfOut, hsame7_6c, hcal7, hke7_6c⟩ := hkfPost
  rw [hrdi6c, hkfInput] at hkfOut
  have hsbKf : stackBelow st6c.data vrfKeccakFStack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [vrfKeccakFStack]; rw [hrsp6c, sub_toNat (by omega)]; omega
  rw [hrdi6c, hsbKf] at hsame7_6c
  dsimp only [vrfKeccakFStack] at hsame7_6c
  have hpc7' : st7.pc = Host.addrOf (k + (Shake256.b6Offset + Shake256.b6.length)) := by
    rw [hpc7, Nat.add_assoc, b6c_next]
  have hrsp7' : st7.data.regs.get64 .rsp = frm := by
    rw [show st7.data.regs.get64 .rsp = rspOf st7.data from rfl, hrsp7, hrsp6c, hb0Add8]
  have hrbx7 : st7.data.regs.get64 .rbx = outPtr := (hcal7 .rbx (by decide)).trans hrbx6c
  have hrbp7 : st7.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hcal7 .rbp (by decide)).trans hrbp6c
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hke7_6c p (hke6c p hp')
  have hsame7 : SameOutside m0.dmem st7.data.dmem (InRange sb 1008) := fun p hp' => by
    rw [hsame7_6c p (by
      rintro (h1 | h2)
      · exact hp' (by
          rw [inRange_iff (by omega)] at h1
          rw [inRange_iff hsbNw1008]; omega)
      · exact hp' (by
          rw [inRange_iff (by omega)] at h2
          rw [inRange_iff hsbNw1008]; omega)),
      hsame6c p hp']
  -- Stage 6: b7 (copy 40 bytes from [frm, frm+40) to [outPtr, outPtr+40), pop 5 regs, retq)
  let env7 := Env.ofMachine st7.data [(b0, 744), (outPtr, 40)]
  have hapB0Out : Apart b0 744 outPtr 40 := by
    have houtAp' : outPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 1016 ≤ outPtr.toNat := houtAp
    unfold Apart; omega
  have hwf7 : env7.WF := Env.wf_of ⟨⟨fun i hi => hke7 _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨fun i hi => hke7 _ (houtMap i hi), houtNw⟩, trivial⟩ (List.pairwise_pair.mpr hapB0Out)
  have hm7 : Match env7 startB7 st7.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hrsp7'.trans hb0Add8.symm, hrbx7.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  -- Saved callee-saved slots [frm+688, frm+728) are untouched since stL!
  have hhi7 : ∀ off, 688 ≤ off → off < 728 →
      st7.data.dmem.get? (frm + BitVec.ofNat 64 off) = stL.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [hsame7_6c _ (by
      rintro (ha | hb)
      · rw [inRange_iff (by omega), add_toNat (by omega)] at ha; omega
      · rw [inRange_iff (by omega), add_toNat (by omega)] at hb; omega),
      hsame6c_6b _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
      hsame6b_6a _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame6a_6 _ (by rw [inRange_iff hpadNw, add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame6_5b _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame5b_5 _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
      hsame5_4 _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
      hsame4_L _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hloadSaved : ∀ (o : Nat) {v : BitVec 64}, 688 ≤ o → o + 8 ≤ 728 →
      WordAt stL.data.dmem (frm + BitVec.ofNat 64 o) v →
      env7.load 0 (8 + o) 8 = v := fun o _ h1 h2 hw => by
    apply load_of_wordAt (r := 0)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st7.data.dmem.get? (b0 + BitVec.ofNat 64 (8 + o) + BitVec.ofNat 64 i) = _
    rw [← addr_add, hb0Add8, addr_add, hhi7 (o + i) (by omega) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  have s696 : env7.load 0 696 8 = m0.regs.get64 .rbx := hloadSaved 688 (by decide) (by decide) hAL.savedSlots.1
  have s704 : env7.load 0 704 8 = m0.regs.get64 .r12 := hloadSaved 696 (by decide) (by decide) hAL.savedSlots.2.1
  have s712 : env7.load 0 712 8 = m0.regs.get64 .r13 := hloadSaved 704 (by decide) (by decide) hAL.savedSlots.2.2.1
  have s720 : env7.load 0 720 8 = m0.regs.get64 .r14 := hloadSaved 712 (by decide) (by decide) hAL.savedSlots.2.2.2.1
  have s728 : env7.load 0 728 8 = m0.regs.get64 .r15 := hloadSaved 720 (by decide) (by decide) hAL.savedSlots.2.2.2.2
  have hret7 : env7.load 0 736 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
    have haddr : ∀ j < 8, b0 + BitVec.ofNat 64 (736 + j) = rspOf m0 + BitVec.ofNat 64 j := fun j hj => by
      apply BitVec.eq_of_toNat_eq
      rw [add_toNat (by omega), add_toNat (by omega)]; omega
    have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
      have := hb0Map0 (736 + j) (by omega); rw [haddr j hj] at this
      revert this; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
    rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj
    show (st7.data.dmem.get? (b0 + BitVec.ofNat 64 (736 + j))).getD 0 = _
    rw [haddr j hj, hsame7 _ (by
      rw [inRange_iff hsbNw1008, add_toNat (by omega)]; omega)]
  refine exec_at (infix_of b7_in_code (by decide) hp)
    shk_b7 hwf7 nofun hpc7' hm7 fun st8 hm8' hpc8 => .done _ ?_
  have hb7_1 : env7.regions[1]? = some (outPtr, 40) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc8; rw [hpc8]; sym_simp; rw [retOf, hret7]
  · refine (hm8'.regs .rsp _ rfl).trans ?_
    show b0 + BitVec.ofInt 64 744 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 744 = 736#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · -- Output bytes = LeanVrf.shake40 msg!
    rw [shake40_short_pad hmsgLt]
    have hkfLen : (EthXmss.Model.Keccak.keccakF (EthVRF.Shake.padBlock msg ++ List.replicate 64 0)).length = 200 := by
      simp [EthXmss.Model.Keccak.keccakF, EthXmss.Model.Keccak.length_stateBytes]
    generalize EthXmss.Model.Keccak.keccakF (EthVRF.Shake.padBlock msg ++ List.replicate 64 0) = kfOut at hkfOut hkfLen ⊢
    intro i hi
    have hlen40 : (kfOut.take 40).length = 40 := by simp [hkfLen]
    rw [hlen40] at hi
    rw [List.getElem_take]
    have hbyteOut : ∀ (j : Nat) (hj : j < 5) (t : Nat) (ht : t < 8),
        st8.data.dmem.get? (outPtr + BitVec.ofNat 64 (8 * j + t)) =
        some (kfOut[8 * j + t]'(by omega)) := by
      intro j hj t ht
      have hbw : ∀ {S : SState} (_hm : Match env7 S st8.data) (o : Nat), firstOverlap 1 o 8 S.mem =
          some ⟨1, o, 8, .load 0 (8 + o) 8⟩ → o = 8 * j →
          st8.data.dmem.get? (outPtr + BitVec.ofNat 64 (o + t)) =
          some (kfOut[8 * j + t]'(by omega)) := by
        intro S hm o hfo ho
        have h := wordAt_write hm hb7_1 (o := o) (by omega) hfo t (by simp [ht])
        simp only [List.getElem_map, List.getElem_range] at h
        rw [addr_add] at h
        rw [h]; congr 1
        change byteOf (env7.load 0 (8 + o) 8) t = _
        rw [byteOf_load ht (by decide)]
        show (st7.data.dmem.get? (b0 + BitVec.ofNat 64 (8 + o + t))).getD 0 = _
        rw [show b0 + BitVec.ofNat 64 (8 + o + t) = frm + BitVec.ofNat 64 (8 * j + t) by
          rw [← hb0Add8, addr_add, ho]; congr 2; omega,
          hkfOut (8 * j + t) (by omega), Option.getD_some]
      interval_cases j <;> exact hbw hm8' _ rfl rfl
    have h := hbyteOut (i / 8) (by omega) (i % 8) (by omega)
    simpa [show 8 * (i / 8) + i % 8 = i by omega] using h
  · have hsame8_7 : SameOutside st7.data.dmem st8.data.dmem (InRange outPtr 40) :=
      same_region hm8' hwf7 hb7_1 (by decide) (by decide)
    intro p hp'
    rw [hsame8_7 p (fun h1 => hp' (.inl h1)), hsame7 p (fun h2 => hp' (.inr h2))]
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact (hm8'.regs .rbx _ rfl).trans (by sym_simp; exact s696)
    · exact (hm8'.regs .rbp _ rfl).trans hrbp7
    · exact (hm8'.regs .r12 _ rfl).trans (by sym_simp; exact s704)
    · exact (hm8'.regs .r13 _ rfl).trans (by sym_simp; exact s712)
    · exact (hm8'.regs .r14 _ rfl).trans (by sym_simp; exact s720)
    · exact (hm8'.regs .r15 _ rfl).trans (by sym_simp; exact s728)
  · exact fun p h => hm8'.kept hwf7 p (hke7 p h)

/-- **`shake256` meets its contract for leanVRF (x86-64).** -/
theorem shake256_spec (hp : Placed Shake256.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Shake256Post parts m0 st.data)
      ⟨m0, Labels.label Shake256.entryLabel⟩ :=
  Eventually.bind (prologue_and_loop hp hmemset hupd hpre)
    fun _ hAL => finalize_step hp hmemcpy hmemset hkf hpre hAL

end

end EthVRF.Proofs.X64.Shake256

module

public import EthVRF.Proofs.X64.UpdateBlocks
public import EthVRF.Proofs.X64.Mem
public import EthVRF.Proofs.X64.KeccakF.Inv
public import EthXmss.Proofs.Elf.X64.Spec.Got
public import EthXmss.Proofs.Elf.X64.Got

/-!
# Verified x86-64 `Hasher::update` (short-input path, `pos + len < 136 ∧ 0 < len`)

Proves `update_short_spec`: when `pos + len < 136` and `0 < len`, `Hasher::update` takes the
straight-line single-`memcpy` path without invoking `keccak_f`, copying `len` bytes into
`h + 200 + pos`, updating `h + 336` to `pos + len`, leaving all other memory outside the
64-byte stack frame untouched, and restoring all callee-saved registers.
-/

namespace EthVRF.Proofs.X64.Update

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry RSP used by `Hasher::update` on the short path: 56 frame + 8 (`memcpy` ret). -/
abbrev updateShortStack : Nat := 64

/-- Precondition for `Hasher::update(h, data, len)` on the short-input path (`pos + len < 136 ∧ 0 < len`). -/
def UpdateShortPre [Labels] (pos : Nat) (m : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  let len := (m.regs.get64 .rdx).toNat
  0 < len ∧ pos + len < 136 ∧
  StackOk m updateShortStack ∧
  GotAt m updateShortStack [(h, 344)] ["memcpy"] ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧ Apart h 344 (stackBelow m updateShortStack) (updateShortStack + 8) ∧
  WordAt m.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 pos) ∧
  Mapped m.dmem data len ∧ NoWrap data len ∧
  Apart data len (stackBelow m updateShortStack) (updateShortStack + 8) ∧
  Apart h 344 data len

/-- Postcondition for `Hasher::update(h, data, len)` on the short-input path. -/
def UpdateShortPost (pos : Nat) (m m' : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  let len := (m.regs.get64 .rdx).toNat
  BytesAt m'.dmem (h + BitVec.ofNat 64 (200 + pos)) (EthXmss.Model.X64.bytesOf m.dmem data len) ∧
  WordAt m'.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 (pos + len)) ∧
  SameOutside m.dmem m'.dmem (fun a =>
    InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨
    InRange (h + BitVec.ofNat 64 336) 8 a ∨
    InRange (stackBelow m updateShortStack) updateShortStack a) ∧
  Saved m m'

end

public section

private theorem low8_merge_zero (x : BitVec 64) :
    low .W8 (BinOp.apply .merge .W8 x 0#64) = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  simp only [hi8, decide_true, Bool.true_and]
  rw [decide_eq_true (by omega : i < 64), Bool.true_and]
  change (x.drop 8 ++ BitVec.setWidth 8 0#64).getLsbD i = false
  rw [BitVec.getLsbD_append]
  simp [hi8]

private theorem orb_zero_zero (x y : BitVec 64) :
    CmpOp.apply .eq .W8
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0#64) (BinOp.apply .merge .W8 y 0#64))
      0#64 = true := by
  simp only [CmpOp.apply]
  have h1 : low .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0#64)
      (BinOp.apply .merge .W8 y 0#64)) = 0#8 := by
    simp only [BinOp.apply]
    have hx := low8_merge_zero x
    have hy := low8_merge_zero y
    simp only [BinOp.apply] at hx hy
    rw [hx, hy]
    rfl
  rw [h1]
  rfl

private theorem eval_orb_merge_eq_zero [Labels] (env : Env) (a b : Sym) (p q : SBool)
    (hp : p.eval env = false) (hq : q.eval env = false) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 a (.ite p (.lit 1) (.lit 0)))
      (.bin .merge .W8 b (.ite q (.lit 1) (.lit 0)))) (.lit 0)).eval env = true := by
  change CmpOp.apply .eq .W8 (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (a.eval env) (if p.eval env = true then 1#64 else 0#64))
    (BinOp.apply .merge .W8 (b.eval env) (if q.eval env = true then 1#64 else 0#64))) 0#64 = true
  rw [hp, hq]
  exact orb_zero_zero _ _

private theorem frame_sub_add (sp : BitVec 64) :
    sp - 64#64 + 8#64 = sp - 56#64 := by
  apply BitVec.eq_of_toNat_eq; have := sp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem saved_from_slots [Labels] {m0 m1 m : MachineData} {frm : BitVec 64}
    (hs0 : WordAt m1.dmem (frm + 8#64) (m0.regs.get64 .rbx))
    (hs1 : WordAt m1.dmem (frm + 16#64) (m0.regs.get64 .r12))
    (hs2 : WordAt m1.dmem (frm + 24#64) (m0.regs.get64 .r13))
    (hs3 : WordAt m1.dmem (frm + 32#64) (m0.regs.get64 .r14))
    (hs4 : WordAt m1.dmem (frm + 40#64) (m0.regs.get64 .r15))
    (hs5 : WordAt m1.dmem (frm + 48#64) (m0.regs.get64 .rbp))
    (heq : ∀ i < 56, 8 ≤ i → m.dmem.get? (frm + BitVec.ofNat 64 i) = m1.dmem.get? (frm + BitVec.ofNat 64 i)) :
    WordAt m.dmem (frm + 8#64) (m0.regs.get64 .rbx) ∧
    WordAt m.dmem (frm + 16#64) (m0.regs.get64 .r12) ∧
    WordAt m.dmem (frm + 24#64) (m0.regs.get64 .r13) ∧
    WordAt m.dmem (frm + 32#64) (m0.regs.get64 .r14) ∧
    WordAt m.dmem (frm + 40#64) (m0.regs.get64 .r15) ∧
    WordAt m.dmem (frm + 48#64) (m0.regs.get64 .rbp) := by
  have lift : ∀ {o : Nat} {v : BitVec 64}, 8 ≤ o → o + 8 ≤ 56 →
      WordAt m1.dmem (frm + BitVec.ofNat 64 o) v → WordAt m.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v h1 h2 hw i hi
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, heq (o + i) (by omega) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  exact ⟨lift (by decide) (by decide) hs0, lift (by decide) (by decide) hs1,
    lift (by decide) (by decide) hs2, lift (by decide) (by decide) hs3,
    lift (by decide) (by decide) hs4, lift (by decide) (by decide) hs5⟩

variable [Host] {k : Nat}

/-- **`Hasher::update` on the short-input path (`pos + len < 136 ∧ 0 < len`).** -/
theorem update_short_spec (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} {pos : Nat} (hpre : UpdateShortPre pos m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ UpdateShortPost pos m0 st.data)
      ⟨m0, Labels.label Update.entryLabel⟩ := by
  obtain ⟨hlenPos, hsumLt, hstk, hgot, hmapH, hnwH, hapH, hposW,
          hmapD, hnwD, hapD, hapHD⟩ := id hpre
  set h := m0.regs.get64 .rdi
  set data := m0.regs.get64 .rsi
  set len := (m0.regs.get64 .rdx).toNat
  set frm := rspOf m0 - 56#64
  have hsp64 : 64 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  have hsbToNat : (stackBelow m0 64).toNat = (rspOf m0).toNat - 64 := sub_toNat hsp64
  have hfrmToNat : frm.toNat = (rspOf m0).toNat - 56 := sub_toNat (by omega)
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; rw [hfrmToNat]; omega
  have hsbNw : NoWrap (stackBelow m0 64) 72 := by unfold NoWrap; rw [hsbToNat]; omega
  have hfrmMap : Mapped m0.dmem frm 64 := fun i hi => by
    have := hstk.2.2 (8 + i) (by show 8 + i < 64 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 updateShortStack + BitVec.ofNat 64 (8 + i) =
          frm + BitVec.ofNat 64 i by
      rw [← addr_add, show rspOf m0 - BitVec.ofNat 64 updateShortStack + 8#64 = frm from frame_sub_add _]] at this
  have hapFrmH : Apart frm 64 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ (stackBelow m0 64).toNat ∨ (stackBelow m0 64).toNat + 72 ≤ h.toNat at hapH
    rw [hsbToNat] at hapH; rw [hfrmToNat]; omega
  rw [hp.label Update.entry_at]
  -- Step 1: b0 (prologue + bounds check)
  let env0 := Env.ofMachine m0 [(frm, 64), (h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap, hfrmNw⟩, ⟨hmapH, hnwH⟩, trivial⟩
    (List.pairwise_pair.mpr hapFrmH)
  have hm0 : Match env0 startB0 m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = frm + BitVec.ofInt 64 56 from (BitVec.sub_add_cancel _ _).symm,
       show m0.regs.get64 .rdi = h + BitVec.ofInt 64 0 from (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hposLoad0 : env0.load 1 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 1) hposW
  refine exec_then (infix_of Update.b0_in_code (by simp [Update.b0]) hp) upd_b0 hwf0 nofun hm0
    fun st0 hm0' hpc0 => ?_
  have hb0F : env0.regions[0]? = some (frm, 64) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange frm 56) :=
    same_region hm0' hwf0 hb0F (by decide) (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 8#64) (m0.regs.get64 .rbx) ∧
      WordAt st0.data.dmem (frm + 16#64) (m0.regs.get64 .r12) ∧
      WordAt st0.data.dmem (frm + 24#64) (m0.regs.get64 .r13) ∧
      WordAt st0.data.dmem (frm + 32#64) (m0.regs.get64 .r14) ∧
      WordAt st0.data.dmem (frm + 40#64) (m0.regs.get64 .r15) ∧
      WordAt st0.data.dmem (frm + 48#64) (m0.regs.get64 .rbp) :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0F (by decide) rfl) rfl⟩
  have hrsp0 : st0.data.regs.get64 .rsp = frm := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hr15_0 : st0.data.regs.get64 .r15 = h := (hm0'.regs .r15 _ rfl).trans (BitVec.add_zero _)
  have hrdi0 : st0.data.regs.get64 .rdi = BitVec.ofNat 64 pos := (hm0'.regs .rdi _ rfl).trans hposLoad0
  have hrsi0 : st0.data.regs.get64 .rsi = data := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = m0.regs.get64 .rdx := hm0'.regs .rdx _ rfl
  -- b0 branch is not taken (pos < 136 and len ≠ 0)
  have hpc0' : st0.pc = Host.addrOf (k + Update.b1Offset) := by
    simp only [PcOk] at hpc0
    split at hpc0
    · rename_i hne
      exfalso
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval env0 = false := by
        rw [EthXmss.Model.X64.Mem.eval_test_self]; simp only [Sym.eval, beq_eq_false_iff_ne]
        intro hz; have := congrArg BitVec.toNat hz; change len = 0 at this; omega
      have h2 : (SBool.not (.cmp .ult .W64 (.load 1 336 8) (.lit 136))).eval env0 = false := by
        simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hposLoad0]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64)]
        have : pos < 136 := by omega
        simp [this]
      have ht := eval_orb_merge_eq_zero env0 (.reg .rcx) (.reg .rax) _ _ h1 h2
      rw [SBool.eval, ht] at hne
      exact Bool.noConfusion hne
    · rw [hpc0, Nat.add_assoc]
      exact congrArg Host.addrOf (by simp [Update.entryOffset, Update.b0, Update.b1Offset])
  -- Step 2: b1 (load memcpy GOT slot, jump to .LUpdate_2 = b4)
  have hgot0 : ∀ i < 8, st0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame0
    have hnwG := (hgot.1 "memcpy" (by simp)).2.1
    have hapG := (hgot.1 "memcpy" (by simp)).2.2.1
    unfold NoWrap at hnwG; unfold Apart at hapG
    change (gotAddr "memcpy").toNat + 8 ≤ (stackBelow m0 64).toNat ∨
      (stackBelow m0 64).toNat + 72 ≤ (gotAddr "memcpy").toNat at hapG
    rw [hsbToNat] at hapG
    rw [inRange_iff (by unfold NoWrap at hfrmNw; omega), add_toNat (by omega), hfrmToNat]; omega
  let env1 := Env.ofMachine st0.data [(gotAddr "memcpy", 8)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st0.data.dmem.get? _).isSome = true
    rw [hgot0 i hi]; exact GotAt.mapped hgot (by simp) i hi, (hgot.1 "memcpy" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 startB1 st0.data := by
    have hm := match_ofMachine (m := st0.data) (regions := [(gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := 0) (sregions := [8]) (known := []) (labels := [])
      (bounds := []) (aliases := [(.gotSlot "memcpy", 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 0) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    show st0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memcpy").toBitVec i)
    rw [Nat.zero_add, hgot0 i hi]
    exact GotAt.byte hgot (l := "memcpy") (by simp) hi
  refine exec_at (infix_of Update.b1_in_code (by simp [Update.b1]) hp) upd_b1 hwf1 nofun hpc0' hm1
    fun st1 hm1' hpc1 => ?_
  have hd1 : st1.data.dmem = st0.data.dmem := hm1'.dmem_eq hwf1 (by decide)
  have hrsp1 := (keep hm1 hm1' .rsp rfl rfl).trans hrsp0
  have hr15_1 := (keep hm1 hm1' .r15 rfl rfl).trans hr15_0
  have hrdi1 := (keep hm1 hm1' .rdi rfl rfl).trans hrdi0
  have hrbx1 : st1.data.regs.get64 .rbx = m0.regs.get64 .rdx := (hm1'.regs .rbx _ rfl).trans hrdx0
  have hr14_1 : st1.data.regs.get64 .r14 = data := (hm1'.regs .r14 _ rfl).trans hrsi0
  have hrsi1 : st1.data.regs.get64 .rsi = 0#64 := hm1'.regs .rsi _ rfl
  have hrbp1 : st1.data.regs.get64 .rbp = (Labels.label "memcpy").toBitVec := hm1'.regs .rbp _ rfl
  have hpc1' : st1.pc = Host.addrOf (k + Update.b4Offset) := by
    simp only [PcOk] at hpc1; exact hpc1.trans (hp.label Update.label_2_at)
  -- Step 3: b4 (compute chunk = min(136 - pos, len) = len, jump to .LUpdate_4 = b8)
  refine exec_at (infix_of Update.b4_in_code (by simp [Update.b4]) hp) upd_b4 (Env.wf_nil _) nofun hpc1'
    (match_nil _) fun st4 hm4' hpc4 => ?_
  have hd4 : st4.data.dmem = st0.data.dmem := (hm4'.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
  have hrsp4 := (keep (match_nil _) hm4' .rsp rfl rfl).trans hrsp1
  have hr15_4 := (keep (match_nil _) hm4' .r15 rfl rfl).trans hr15_1
  have hrdi4 := (keep (match_nil _) hm4' .rdi rfl rfl).trans hrdi1
  have hrbx4 := (keep (match_nil _) hm4' .rbx rfl rfl).trans hrbx1
  have hr14_4 := (keep (match_nil _) hm4' .r14 rfl rfl).trans hr14_1
  have hrsi4 := (keep (match_nil _) hm4' .rsi rfl rfl).trans hrsi1
  have hrbp4 := (keep (match_nil _) hm4' .rbp rfl rfl).trans hrbp1
  have hcmov : (SBool.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
      (.bin .sub .W64 (.reg .rbx) (.reg .rsi))).eval (Env.ofMachine st1.data []) = false := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult,
      Env.ofMachine_regs, hrdi1, hrbx1, hrsi1, BitVec.sub_zero]
    rw [sub_toNat (by simp; omega)]
    change decide (136 - pos < len) = false
    exact decide_eq_false (by omega)
  have hr12_4 : st4.data.regs.get64 .r12 = m0.regs.get64 .rdx := by
    have h' := hm4'.regs .r12 _ rfl
    simp only [Sym.eval, hcmov, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
      Env.ofMachine_regs, hrbx1, hrsi1, BitVec.sub_zero] at h'
    exact h'
  have hr13_4 : st4.data.regs.get64 .r13 = m0.regs.get64 .rdx := by
    have h' := hm4'.regs .r13 _ rfl
    simp only [Sym.eval, hcmov, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
      Env.ofMachine_regs, hrbx1, hrsi1, BitVec.sub_zero, BitVec.zero_add] at h'
    exact h'
  have hpc4' : st4.pc = Host.addrOf (k + Update.b8Offset) := by
    simp only [PcOk] at hpc4
    split at hpc4
    · exact hpc4.trans (hp.label Update.label_4_at)
    · rename_i hne
      exfalso
      apply hne
      have hite : (Sym.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
          (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
          (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi))).eval
          (Env.ofMachine st1.data []) = m0.regs.get64 .rdx := by
        simp only [Sym.eval, hcmov, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64,
          Env.ofMachine_regs, hrbx1, hrsi1, BitVec.sub_zero]
      have ha1 : (SBool.and
          (SBool.not (.cmp .ult .W64
            (.bin .add .W64 (.reg .rsi) (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
              (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
              (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi))))
            (.reg .rbx)))
          (SBool.not (.cmp .eq .W64
            (.bin .add .W64 (.reg .rsi) (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
              (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
              (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi))))
            (.reg .rbx)))).eval
          (Env.ofMachine st1.data []) = false := by
        change (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (st1.data.regs.get64 .rsi) _) (st1.data.regs.get64 .rbx)) &&
                !(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st1.data.regs.get64 .rsi) _) (st1.data.regs.get64 .rbx))) = false
        rw [hite, hrbx1, hrsi1]
        simp [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
      have ha2 : (SBool.cmp .addC .W64 (.reg .rsi)
          (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
            (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
            (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))).eval
          (Env.ofMachine st1.data []) = false := by
        change CmpOp.apply .addC .W64 (st1.data.regs.get64 .rsi) _ = false
        rw [hite, hrsi1]
        simp [CmpOp.apply, low_W64, Width.bits, BitVec.unsigned]
      exact eval_orb_merge_eq_zero _ _ _ _ _ ha1 ha2
  -- Step 4: b8 (set up args & call memcpy)
  let retAddr8 := Host.addrOf (k + Update.b8Offset + Update.b8.length)
  let env8 := Env.ofMachine st4.data [(stackBelow m0 64, 72)] (fun _ => 0) retAddr8.toBitVec
  have hwf8 : env8.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st4.data.dmem.get? _).isSome = true
    rw [hd4]; exact hke0 _ (hstk.2.2 i hi), hsbNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm8 : Match env8 startB8 st4.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨show st4.data.regs.get64 .rsp = stackBelow m0 64 + BitVec.ofInt 64 8 by
          rw [hrsp4]; exact (frame_sub_add _).symm,
       hrbp4, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of Update.b8_in_code (by simp [Update.b8]) hp) upd_b8 hwf8 (fun _ _ => rfl)
    hpc4' hm8 fun st8 hm8' hpc8 => ?_
  have hb8S : env8.regions[0]? = some (stackBelow m0 64, 72) := rfl
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' =>
    hm8'.kept hwf8 p (by show (st4.data.dmem.get? p).isSome = true; rw [hd4]; exact hke0 p hp')
  have hsame8_4 : SameOutside st4.data.dmem st8.data.dmem (InRange (stackBelow m0 64) 8) :=
    same_region hm8' hwf8 hb8S (by decide) (by decide)
  have hsame8 : SameOutside m0.dmem st8.data.dmem (InRange (stackBelow m0 64) 64) := fun p hp' => by
    rw [hsame8_4 p (fun h8 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hsbNw; omega)] at h8 ⊢; omega)),
      hd4, hsame0 p (fun h56 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hfrmNw; omega)] at h56
        rw [inRange_iff (by unfold NoWrap at hsbNw; omega), hsbToNat]
        rw [hfrmToNat] at h56; omega))]
  have hrsp8 : rspOf st8.data = stackBelow m0 64 := (hm8'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi8 : st8.data.regs.get64 .rdi = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm8'.regs .rdi _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env8, hr15_4, hrdi4] at h'
    rw [h', BitVec.add_assoc, BitVec.ofNat_add]
  have hrsi8 : st8.data.regs.get64 .rsi = data := by
    have h' := hm8'.regs .rsi _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env8, hr14_4, hrsi4,
      BitVec.add_zero] at h'
    exact h'
  have hrdx8 : st8.data.regs.get64 .rdx = m0.regs.get64 .rdx := (hm8'.regs .rdx _ rfl).trans hr12_4
  have hr15_8 := (keep hm8 hm8' .r15 rfl rfl).trans hr15_4
  have hr12_8 := (keep hm8 hm8' .r12 rfl rfl).trans hr12_4
  have hr13_8 := (keep hm8 hm8' .r13 rfl rfl).trans hr13_4
  have hrbx8 := (keep hm8 hm8' .rbx rfl rfl).trans hrbx4
  -- Call memcpy
  have hdstNw : NoWrap (h + BitVec.ofNat 64 (200 + pos)) len := by
    unfold NoWrap at hnwH ⊢
    rw [add_toNat (by omega)]; omega
  have hdstMap : Mapped st8.data.dmem (h + BitVec.ofNat 64 (200 + pos)) len := fun i hi => by
    rw [addr_add]; exact hke8 _ (hmapH _ (by omega))
  have hdstApartD : Apart (h + BitVec.ofNat 64 (200 + pos)) len data len := by
    unfold Apart at hapHD ⊢; unfold NoWrap at hnwH
    rw [add_toNat (by omega)]; omega
  have hdstApartSp : Apart (h + BitVec.ofNat 64 (200 + pos)) len (stackBelow m0 64) 8 := by
    unfold Apart at hapH ⊢; unfold NoWrap at hnwH
    change h.toNat + 344 ≤ (stackBelow m0 64).toNat ∨ (stackBelow m0 64).toNat + 72 ≤ h.toNat at hapH
    rw [add_toNat (by omega)]; omega
  have hdstApartFrm : Apart (h + BitVec.ofNat 64 (200 + pos)) len (stackBelow m0 64) 72 := by
    unfold Apart at hapH ⊢; unfold NoWrap at hnwH
    change h.toNat + 344 ≤ (stackBelow m0 64).toNat ∨ (stackBelow m0 64).toNat + 72 ≤ h.toNat at hapH
    rw [add_toNat (by omega)]; omega
  have hmcPre : MemcpyPre st8.data := by
    refine ⟨⟨by rw [hrsp8, hsbToNat]; omega, by rw [hrsp8, hsbToNat]; omega, fun i hi => by
        rw [hrsp8, show stackBelow m0 64 - 0#64 = stackBelow m0 64 from BitVec.sub_zero _]
        exact hke8 _ (hstk.2.2 i (by show i < 64 + 8; omega))⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st8.data.dmem (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrdx8]; exact hdstMap
    · show Mapped st8.data.dmem (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrsi8, hrdx8]; exact fun i hi => hke8 _ (hmapD i hi)
    · show NoWrap (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrdx8]; exact hdstNw
    · show NoWrap (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrsi8, hrdx8]; exact hnwD
    · show Apart (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
          (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrsi8, hrdx8]; exact hdstApartD
    · show Apart (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat (rspOf st8.data) 8
      rw [hrdi8, hrdx8, hrsp8]; exact hdstApartSp
  have hret8 : retOf st8.data = retAddr8 := by
    have hw8 : WordAt st8.data.dmem (stackBelow m0 64) retAddr8.toBitVec := by
      simpa [Sym.eval, env8] using wordAt_write (o := 0) hm8' hb8S (by decide) rfl
    have hload := loadInt_of_get? st8.data.dmem (stackBelow m0 64) 8
      (fun j => byteOf retAddr8.toBitVec j)
      (fun j hj => by
        have := hw8 j (by simp [hj])
        simpa [List.getElem_map, List.getElem_range] using this)
    rw [retOf, hrsp8, hload, Option.getD_some]
    have hof := ofBytes_byteOf retAddr8.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hof
    rw [hof, Nat.mod_eq_of_lt retAddr8.toBitVec.isLt, BitVec.ofInt_natCast,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  refine call_then hpc8 hmemcpy hmcPre fun st9 hpc9 hrsp9 hmcPost => ?_
  obtain ⟨-, hcopied9, hsame9_8, hsav9⟩ := hmcPost
  dsimp only [EthXmss.Model.X64.reg] at hcopied9 hsame9_8
  rw [hrdi8, hrsi8, hrdx8] at hcopied9
  rw [hrdi8, hrdx8] at hsame9_8
  change BytesAt st9.data.dmem (h + BitVec.ofNat 64 (200 + pos)) (EthXmss.Model.X64.bytesOf st8.data.dmem data len) at hcopied9
  change SameOutside st8.data.dmem st9.data.dmem (InRange (h + BitVec.ofNat 64 (200 + pos)) len) at hsame9_8
  have hdataUnch : EthXmss.Model.X64.bytesOf st8.data.dmem data len = EthXmss.Model.X64.bytesOf m0.dmem data len := by
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    rw [hsame8 _ (fun hr => by
      rw [inRange_iff (by unfold NoWrap at hsbNw; omega), add_toNat (by unfold NoWrap at hnwD; omega)] at hr
      unfold Apart at hapD
      change data.toNat + len ≤ (stackBelow m0 64).toNat ∨ (stackBelow m0 64).toNat + 72 ≤ data.toNat at hapD
      omega)]
  rw [hdataUnch] at hcopied9
  have hpc9' : st9.pc = Host.addrOf (k + Update.b9Offset) := by
    rw [hpc9, Nat.add_assoc, Update.b8_next]
  have hrsp9' : st9.data.regs.get64 .rsp = frm := by
    rw [show st9.data.regs.get64 .rsp = rspOf st9.data from rfl, hrsp9, hrsp8]
    exact frame_sub_add _
  have hr15_9 : st9.data.regs.get64 .r15 = h := (hsav9.1 .r15 (by decide)).trans hr15_8
  have hr12_9 : st9.data.regs.get64 .r12 = m0.regs.get64 .rdx := (hsav9.1 .r12 (by decide)).trans hr12_8
  have hr13_9 : st9.data.regs.get64 .r13 = m0.regs.get64 .rdx := (hsav9.1 .r13 (by decide)).trans hr13_8
  have hrbx9 : st9.data.regs.get64 .rbx = m0.regs.get64 .rdx := (hsav9.1 .rbx (by decide)).trans hrbx8
  have hke9 : Kept m0.dmem st9.data.dmem := fun p hp' => hsav9.2 p (hke8 p hp')
  have hsame9 : SameOutside m0.dmem st9.data.dmem (fun a =>
      InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨ InRange (stackBelow m0 64) 64 a) := fun p hp' => by
    rw [hsame9_8 p (fun h1 => hp' (.inl h1)), hsame8 p (fun h2 => hp' (.inr h2))]
  -- Step 5: b9 (pos += len, store at h + 336, jb .LUpdate_7 = b3)
  let env9 := Env.ofMachine st9.data [(h, 344)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨fun i hi => hke9 _ (hmapH i hi), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm9 : Match env9 startB9 st9.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr15_9.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hpos9 : WordAt st9.data.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 pos) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [hsame9 _ (by
      rintro (h1 | h2)
      · rw [inRange_iff hdstNw, addr_add, add_toNat (by unfold NoWrap at hnwH; omega),
            add_toNat (by unfold NoWrap at hnwH; omega)] at h1
        omega
      · rw [inRange_iff (by unfold NoWrap at hsbNw; omega), addr_add,
            add_toNat (by unfold NoWrap at hnwH; omega)] at h2
        unfold Apart at hapH
        change h.toNat + 344 ≤ (stackBelow m0 64).toNat ∨ (stackBelow m0 64).toNat + 72 ≤ h.toNat at hapH
        omega)]
    exact hposW i (by simp [hi])
  have hposLoad9 : env9.load 0 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 0) hpos9
  refine exec_at (infix_of Update.b9_in_code (by simp [Update.b9]) hp) upd_b9 hwf9 nofun hpc9' hm9
    fun st10 hm10' hpc10 => ?_
  have hb9H : env9.regions[0]? = some (h, 344) := rfl
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf9 p (hke9 p hp')
  have hrsp10 := (keep hm9 hm10' .rsp rfl rfl).trans hrsp9'
  have hr13_10 := (keep hm9 hm10' .r13 rfl rfl).trans hr13_9
  have hrbx10 := (keep hm9 hm10' .rbx rfl rfl).trans hrbx9
  have hposW10 : WordAt st10.data.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 (pos + len)) := by
    have hw := wordAt_write hm10' hb9H (o := 336) (by decide) rfl
    refine wordAt_of_eq hw ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env9, hposLoad9, hr12_9]
    rw [BitVec.ofNat_add]
    congr 1; exact BitVec.eq_of_toNat_eq (by simp [len])
  have hsame10_9 : SameOutside st9.data.dmem st10.data.dmem (InRange (h + BitVec.ofNat 64 336) 8) := fun p hp' =>
    hm10'.get?_mem0 hwf9 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head =>
        cases hb; dsimp only at h1 h2
        apply hp'; rw [inRange_iff (by unfold NoWrap at hnwH; rw [add_toNat (by omega)]; omega),
          add_toNat (by unfold NoWrap at hnwH; omega)]; omega
      | tail _ hw => cases hw
  have hsame10 : SameOutside m0.dmem st10.data.dmem (fun a =>
      InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨
      InRange (h + BitVec.ofNat 64 336) 8 a ∨
      InRange (stackBelow m0 64) 64 a) := fun p hp' => by
    rw [hsame10_9 p (fun h2 => hp' (.inr (.inl h2))),
        hsame9 p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (.inr hb))))]
  have hcopied10 : BytesAt st10.data.dmem (h + BitVec.ofNat 64 (200 + pos)) (EthXmss.Model.X64.bytesOf m0.dmem data len) := fun i hi => by
    simp only [EthXmss.Model.X64.bytesOf, List.length_map, List.length_range] at hi
    rw [hsame10_9 _ (fun h2 => by
      rw [inRange_iff (by unfold NoWrap at hnwH; rw [add_toNat (by omega)]; omega),
          addr_add, add_toNat (by unfold NoWrap at hnwH; omega),
          add_toNat (by unfold NoWrap at hnwH; omega)] at h2
      omega)]
    exact hcopied9 i (by simp [EthXmss.Model.X64.bytesOf, hi])
  have hpc10' : st10.pc = Host.addrOf (k + Update.b3Offset) := by
    simp only [PcOk] at hpc10
    have hlt136 : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 336 8) (.reg .r12)) (.lit 136)).eval env9 = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult,
        Env.ofMachine_regs, env9, hposLoad9, hr12_9]
      rw [BitVec.add_comm, add_toNat (by omega)]
      change decide (len + pos < 136) = true
      exact decide_eq_true (by omega)
    simp only [hlt136, ↓reduceIte] at hpc10
    exact hpc10.trans (hp.label Update.label_7_at)
  -- Step 6: b3 (r13 >= rbx -> jump to .LUpdate_8 = b12)
  refine exec_at (infix_of Update.b3_in_code (by simp [Update.b3]) hp) upd_b3 (Env.wf_nil _) nofun
    hpc10' (match_nil _) fun st11 hm11' hpc11 => ?_
  have hd11 : st11.data.dmem = st10.data.dmem := hm11'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp11 := (keep (match_nil _) hm11' .rsp rfl rfl).trans hrsp10
  have hpc11' : st11.pc = Host.addrOf (k + Update.b12Offset) := by
    simp only [PcOk] at hpc11
    have hge : (SBool.not (.cmp .ult .W64 (.reg .r13) (.reg .rbx))).eval (Env.ofMachine st10.data []) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs, hr13_10, hrbx10]
      simp
    simp only [hge, ↓reduceIte] at hpc11
    exact hpc11.trans (hp.label Update.label_8_at)
  -- Step 7: b12 (epilogue + retq)
  let env12 := Env.ofMachine st11.data [(frm, 64)]
  have hwf12 : env12.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st11.data.dmem.get? _).isSome = true
    rw [hd11]; exact hke10 _ (hfrmMap i hi), hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm12 : Match env12 startB12 st11.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp11.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hslotsEq : ∀ i < 56, 8 ≤ i →
      st11.data.dmem.get? (frm + BitVec.ofNat 64 i) = st0.data.dmem.get? (frm + BitVec.ofNat 64 i) := fun i hi h8 => by
    rw [hd11]
    have hnot1 : ¬ InRange (h + BitVec.ofNat 64 (200 + pos)) len (frm + BitVec.ofNat 64 i) := by
      rw [inRange_iff hdstNw, add_toNat (by unfold NoWrap at hnwH; omega), add_toNat (by unfold NoWrap at hfrmNw; omega), hfrmToNat]
      unfold Apart at hapH; rw [hsbToNat] at hapH; omega
    have hnot2 : ¬ InRange (h + BitVec.ofNat 64 336) 8 (frm + BitVec.ofNat 64 i) := by
      rw [inRange_iff (by unfold NoWrap at hnwH; rw [add_toNat (by omega)]; omega),
          add_toNat (by unfold NoWrap at hnwH; omega), add_toNat (by unfold NoWrap at hfrmNw; omega), hfrmToNat]
      unfold Apart at hapH; rw [hsbToNat] at hapH; omega
    have hnot3 : ¬ InRange (stackBelow m0 64) 8 (frm + BitVec.ofNat 64 i) := by
      rw [inRange_iff (by unfold NoWrap at hsbNw; omega), add_toNat (by unfold NoWrap at hfrmNw; omega), hfrmToNat, hsbToNat]
      omega
    rw [hsame10_9 _ hnot2, hsame9_8 _ hnot1, hsame8_4 _ hnot3, hd4]
  obtain ⟨s8, s16, s24, s32, s40, s48⟩ :=
    saved_from_slots hslots0.1 hslots0.2.1 hslots0.2.2.1 hslots0.2.2.2.1 hslots0.2.2.2.2.1 hslots0.2.2.2.2.2 hslotsEq
  have t8 : env12.load 0 8 8 = m0.regs.get64 .rbx := load_of_wordAt (r := 0) s8
  have t16 : env12.load 0 16 8 = m0.regs.get64 .r12 := load_of_wordAt (r := 0) s16
  have t24 : env12.load 0 24 8 = m0.regs.get64 .r13 := load_of_wordAt (r := 0) s24
  have t32 : env12.load 0 32 8 = m0.regs.get64 .r14 := load_of_wordAt (r := 0) s32
  have t40 : env12.load 0 40 8 = m0.regs.get64 .r15 := load_of_wordAt (r := 0) s40
  have t48 : env12.load 0 48 8 = m0.regs.get64 .rbp := load_of_wordAt (r := 0) s48
  have hret12 : env12.load 0 56 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
    have haddr : ∀ j, frm + BitVec.ofNat 64 (56 + j) = rspOf m0 + BitVec.ofNat 64 j := fun j => by
      rw [← addr_add, BitVec.sub_add_cancel]
    have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
      have := hfrmMap (56 + j) (by omega); rw [haddr] at this
      revert this; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
    rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj
    show (st11.data.dmem.get? (frm + BitVec.ofNat 64 (56 + j))).getD 0 = _
    rw [haddr, hd11, hsame10]
    rintro (h1 | h2 | h3)
    · rw [inRange_iff hdstNw, add_toNat (by unfold NoWrap at hnwH; omega), add_toNat (by omega)] at h1
      unfold Apart at hapH; rw [hsbToNat] at hapH; omega
    · rw [inRange_iff (by unfold NoWrap at hnwH; rw [add_toNat (by omega)]; omega),
          add_toNat (by unfold NoWrap at hnwH; omega), add_toNat (by omega)] at h2
      unfold Apart at hapH; rw [hsbToNat] at hapH; omega
    · rw [inRange_iff (by unfold NoWrap at hsbNw; omega), add_toNat (by omega), hsbToNat] at h3
      omega
  refine exec_at (infix_of Update.b12_in_code (by simp [Update.b12]) hp) upd_b12 hwf12 nofun
    hpc11' hm12 fun st12 hm12' hpc12 => .done _ ?_
  have hd12 : st12.data.dmem = st10.data.dmem := (hm12'.dmem_eq hwf12 (by decide)).trans hd11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc12; rw [hpc12]; sym_simp; rw [retOf, hret12]
  · refine (hm12'.regs .rsp _ rfl).trans ?_
    show frm + BitVec.ofInt 64 64 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 64 = 56#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [hd12]; exact hcopied10
  · rw [hd12]; exact hposW10
  · intro p hp'; rw [hd12]; exact hsame10 p hp'
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (hm12'.regs _ _ rfl).trans (by sym_simp; simp only [t8, t16, t24, t32, t40, t48])
  · rw [hd12]; exact hke10

end

end EthVRF.Proofs.X64.Update

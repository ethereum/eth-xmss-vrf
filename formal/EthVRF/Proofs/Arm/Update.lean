module

public import EthVRF.Proofs.Arm.UpdateBlocks
public import EthVRF.Proofs.Arm.Mem
public import EthVRF.Proofs.Arm.KeccakF.Inv

/-!
# Verified AArch64 `Hasher::update` (short-input path, `pos + len < 136 ∧ 0 < len`)

Proves `update_short_spec`: when `pos + len < 136` and `0 < len`, AArch64 `Hasher::update` takes
the straight-line single-`memcpy` path (`b0 → b1 → b3 → b6 (bl memcpy) → b7 → b2 → b12 → b13`),
copying `len` bytes into `h + 200 + pos`, updating `h + 336` to `pos + len`, leaving all memory
outside `[h + 200 + pos, h + 200 + pos + len)`, `[h + 336, h + 344)`, and the 64-byte stack frame
untouched, and restoring all AAPCS64 callee-saved registers and SP.
-/

namespace EthVRF.Proofs.Arm.Update

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `Hasher::update` on the short path (`memcpy` uses 0). -/
abbrev updateShortStack : Nat := 64

/-- Precondition for AArch64 `Hasher::update(h, data, len)` on the short-input path. -/
def UpdateShortPre (pos : Nat) (m : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  let len := m.regs.X2.toNat
  0 < len ∧ pos + len < 136 ∧
  StackOk m updateShortStack ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧ Apart h 344 (stackBelow m updateShortStack) updateShortStack ∧
  WordAt m.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 pos) ∧
  Mapped m.dmem data len ∧ NoWrap data len ∧
  Apart data len (stackBelow m updateShortStack) updateShortStack ∧
  Apart h 344 data len

/-- Postcondition for AArch64 `Hasher::update(h, data, len)` on the short-input path. -/
def UpdateShortPost (pos : Nat) (m m' : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  let len := m.regs.X2.toNat
  BytesAt m'.dmem (h + BitVec.ofNat 64 (200 + pos)) (EthXmss.Model.Arm.bytesOf m.dmem data len) ∧
  WordAt m'.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 (pos + len)) ∧
  SameOutside m.dmem m'.dmem (fun a =>
    InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨
    InRange (h + BitVec.ofNat 64 336) 8 a ∨
    InRange (stackBelow m updateShortStack) updateShortStack a) ∧
  Saved m m'

end

public section

/-- **AArch64 `Hasher::update` on the short-input path (`pos + len < 136 ∧ 0 < len`).** -/
theorem update_short_spec [Host] {k : Nat} (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} {pos : Nat} (hpre : UpdateShortPre pos m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m0 ∧ UpdateShortPost pos m0 st.data)
      ⟨m0, Labels.label Update.entryLabel⟩ := by
  obtain ⟨hlenPos, hsumLt, hstk, hmapH, hnwH, hapH, hposW, hmapD, hnwD, hapD, hapHD⟩ := id hpre
  let h := m0.regs.X0.toBitVec
  let data := m0.regs.X1.toBitVec
  let len := m0.regs.X2.toNat
  let frm := stackBelow m0 updateShortStack
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp64 : 64 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hfrmToNat : frm.toNat = m0.regs.SP.toNat - 64 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 64) (by simpa [UInt64.toNat_toBitVec] using hsp64)
    simpa [frm, stackBelow, updateShortStack, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hnwH' : h.toNat + 344 ≤ 2 ^ 64 := hnwH
  have hnwD' : data.toNat + len ≤ 2 ^ 64 := hnwD
  have hapH' : h.toNat + 344 ≤ frm.toNat ∨ frm.toNat + 64 ≤ h.toNat := hapH
  have hapD' : data.toNat + len ≤ frm.toNat ∨ frm.toNat + 64 ≤ data.toNat := hapD
  have hapHD' : h.toNat + 344 ≤ data.toNat ∨ data.toNat + len ≤ h.toNat := hapHD
  rw [hp.label Update.entry_at, show Update.entryOffset = 0 from rfl, Nat.add_zero]
  -- Step 1: b0 (check len ≠ 0 and pos ≤ 135 -> fall through to b1)
  let env0 := Env.ofMachine m0 [(h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hmapH, hnwH⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨(BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  have hposLoad0 : env0.load 0 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 0) hposW
  refine exec_at (infix_of Update.b0_in_code (by decide) hp) upd_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hd0 : st0.data.dmem = m0.dmem := hm0'.dmem_eq hwf0 rfl
  have hsp0 : st0.data.regs.SP = m0.regs.SP := Match.sp_eq hm0 hm0' rfl
  have hx0_0 : st0.data.regs.X0 = m0.regs.X0 := Match.reg_eq (r := .X0) hm0 hm0' rfl rfl
  have hx1_0 : st0.data.regs.X1 = m0.regs.X1 := Match.reg_eq (r := .X1) hm0 hm0' rfl rfl
  have hx2_0 : st0.data.regs.X2 = m0.regs.X2 := Match.reg_eq (r := .X2) hm0 hm0' rfl rfl
  have hx30_0 : st0.data.regs.X30 = m0.regs.X30 := Match.reg_eq (r := .X30) hm0 hm0' rfl rfl
  have hx8_0 : st0.data.regs.X8.toBitVec = BitVec.ofNat 64 pos :=
    (hm0'.regs .X8 _ rfl).trans hposLoad0
  have hsav0 : Saved m0 st0.data := Match.saved hm0 hm0' hwf0 rfl rfl
  have hpc1 : st0.pc = Host.addrOf (k + Update.b1Offset) := by
    simp only [PcOk] at hpc0; sym_simp at hpc0
    rw [hposLoad0] at hpc0
    have hnz : (m0.regs.X2.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have := congrArg BitVec.toNat hz; simp [UInt64.toNat_toBitVec] at this; omega
    have hnotHi : (!(BitVec.ofNat 64 pos).ult 135#64 && !(BitVec.ofNat 64 pos == 135#64)) = false := by
      by_cases h135 : pos = 135
      · subst h135; decide
      · have : (BitVec.ofNat 64 pos).ult 135#64 = true := by
          simp [BitVec.ult, BitVec.toNat_ofNat]; omega
        simp [this]
    simp only [env0, Env.ofMachine_regs, Reg64s.getXReg, hnz, Bool.not_false, ↓reduceIte, hnotHi,
      Bool.false_eq_true] at hpc0
    rw [hpc0, Nat.add_assoc, show Update.b0Offset + Update.b0.length = Update.b1Offset by decide]
  -- Step 2: b1 (save X19..X25, X30 at [frm..frm+64), jump to .LUpdate_3 = b3)
  let env1 := Env.ofMachine st0.data [(frm, 64)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st0.data.dmem.get? _).isSome = true; rw [hd0]; exact hstk.2.2 i hi, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 sB1 st0.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show st0.data.regs.SP.toBitVec = frm + BitVec.ofInt 64 64 by
        rw [hsp0]; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Update.b1_in_code (by decide) hp) upd_b1 hwf1 hpc1 hm1
    fun st1 hm1' hpc1' => ?_
  have hb1 : env1.regions[0]? = some (frm, 64) := rfl
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hm1'.kept hwf1 p (by
    show (st0.data.dmem.get? p).isSome = true; rw [hd0]; exact hp')
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange frm 64) := fun p hp' => by
    rw [same_region hm1' hwf1 hb1 (by decide) p hp', show env1.mem0 = st0.data.dmem from rfl, hd0]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := (hm1'.sp).trans (BitVec.add_zero _)
  have hx8_1 : st1.data.regs.X8.toBitVec = BitVec.ofNat 64 pos := by
    have h' : st1.data.regs.X8 = st0.data.regs.X8 := Match.reg_eq (r := .X8) hm1 hm1' rfl rfl
    rw [h', hx8_0]
  have hx9_1 : st1.data.regs.X9.toBitVec = 0#64 := by
    have h' := hm1'.regs .X9 _ rfl; sym_simp at h'; exact h'
  have hx19_1 : st1.data.regs.X19.toBitVec = m0.regs.X2.toBitVec := by
    have h' := hm1'.regs .X19 _ rfl; sym_simp at h'
    show (st1.data.regs.getXReg .X19).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx2_0]
  have hx20_1 : st1.data.regs.X20.toBitVec = h := by
    have h' := hm1'.regs .X20 _ rfl; sym_simp at h'
    show (st1.data.regs.getXReg .X20).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx0_0]
  have hx21_1 : st1.data.regs.X21.toBitVec = data := by
    have h' := hm1'.regs .X21 _ rfl; sym_simp at h'
    show (st1.data.regs.getXReg .X21).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx1_0]
  have hx23_1 : st1.data.regs.X23.toBitVec = h + 200#64 := by
    have h' := hm1'.regs .X23 _ rfl; sym_simp at h'
    show (st1.data.regs.getXReg .X23).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx0_0]
  have hx24_1 : st1.data.regs.X24.toBitVec = 136#64 := by
    have h' := hm1'.regs .X24 _ rfl; sym_simp at h'; exact h'
  have hcalHigh1 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm1 hm1' rfl rfl).trans (hsav0.1 _ (by decide))
  have hslots1 :
      WordAt st1.data.dmem (frm + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st1.data.dmem (frm + 8#64) m0.regs.X25.toBitVec ∧
      WordAt st1.data.dmem (frm + 16#64) m0.regs.X24.toBitVec ∧
      WordAt st1.data.dmem (frm + 24#64) m0.regs.X23.toBitVec ∧
      WordAt st1.data.dmem (frm + 32#64) m0.regs.X22.toBitVec ∧
      WordAt st1.data.dmem (frm + 40#64) m0.regs.X21.toBitVec ∧
      WordAt st1.data.dmem (frm + 48#64) m0.regs.X20.toBitVec ∧
      WordAt st1.data.dmem (frm + 56#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, Reg64s.getXReg, hx30_0]),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X25 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X24 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X23 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X22 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X21 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X20 (by decide)]; rfl),
     wordAt_of_eq (wordAt_write hm1' hb1 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hsav0.1 .X19 (by decide)]; rfl)⟩
  have hpc3 : st1.pc = Host.addrOf (k + Update.b3Offset) := by
    simp only [PcOk] at hpc1'; exact hpc1'.trans (hp.label Update.label_3_at)
  -- Step 3: b3 (chunk = len, branch to .LUpdate_5 = b6)
  refine exec_at (infix_of Update.b3_in_code (by decide) hp) upd_b3 (Env.wf_nil _) hpc3 (match_nil _)
    fun st3 hm3' hpc3' => ?_
  have hd3 : st3.data.dmem = st1.data.dmem := hm3'.dmem_eq (Env.wf_nil _) rfl
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by
    have h' : st3.data.regs.SP = st1.data.regs.SP := Match.sp_eq (match_nil _) hm3' rfl
    rw [h', hsp1]
  have hx8_3 : st3.data.regs.X8.toBitVec = BitVec.ofNat 64 pos := by
    have h' : st3.data.regs.X8 = st1.data.regs.X8 := Match.reg_eq (r := .X8) (match_nil _) hm3' rfl rfl
    rw [h', hx8_1]
  have hx9_3 : st3.data.regs.X9.toBitVec = 0#64 := by
    have h' : st3.data.regs.X9 = st1.data.regs.X9 := Match.reg_eq (r := .X9) (match_nil _) hm3' rfl rfl
    rw [h', hx9_1]
  have hx19_3 : st3.data.regs.X19.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st3.data.regs.X19 = st1.data.regs.X19 := Match.reg_eq (r := .X19) (match_nil _) hm3' rfl rfl
    rw [h', hx19_1]
  have hx20_3 : st3.data.regs.X20.toBitVec = h := by
    have h' : st3.data.regs.X20 = st1.data.regs.X20 := Match.reg_eq (r := .X20) (match_nil _) hm3' rfl rfl
    rw [h', hx20_1]
  have hx21_3 : st3.data.regs.X21.toBitVec = data := by
    have h' : st3.data.regs.X21 = st1.data.regs.X21 := Match.reg_eq (r := .X21) (match_nil _) hm3' rfl rfl
    rw [h', hx21_1]
  have hx23_3 : st3.data.regs.X23.toBitVec = h + 200#64 := by
    have h' : st3.data.regs.X23 = st1.data.regs.X23 := Match.reg_eq (r := .X23) (match_nil _) hm3' rfl rfl
    rw [h', hx23_1]
  have hcalHigh3 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st3.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm3' rfl rfl).trans (hcalHigh1 _ (by simp))
  have hcsel : (136#64 - BitVec.ofNat 64 pos).ult m0.regs.X2.toBitVec = false := by
    rw [BitVec.ult]
    have h1 : (136#64 - BitVec.ofNat 64 pos).toNat = 136 - pos := by
      have := sub_toNat (a := 136#64) (n := pos) (by simp; omega)
      simpa using this
    rw [h1, UInt64.toNat_toBitVec]; exact decide_eq_false (by omega)
  have hx22_3 : st3.data.regs.X22.toBitVec = m0.regs.X2.toBitVec := by
    have h' := hm3'.regs .X22 _ rfl; sym_simp at h'
    show (st3.data.regs.getXReg .X22).toBitVec = _
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx24_1, hx8_1, hx19_1, hx9_1, BitVec.sub_zero,
      hcsel, Bool.false_eq_true, ↓reduceIte] at h'
    exact h'
  have hx25_3 : st3.data.regs.X25.toBitVec = m0.regs.X2.toBitVec := by
    have h' := hm3'.regs .X25 _ rfl; sym_simp at h'
    show (st3.data.regs.getXReg .X25).toBitVec = _
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx24_1, hx8_1, hx19_1, hx9_1, BitVec.sub_zero,
      hcsel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero] at h'
    exact h'
  have hpc6 : st3.pc = Host.addrOf (k + Update.b6Offset) := by
    simp only [PcOk] at hpc3'; sym_simp at hpc3'
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx24_1, hx8_1, hx19_1, hx9_1, BitVec.sub_zero,
      hcsel, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, beq_self_eq_true, Bool.or_true] at hpc3'
    simp [BitVec.unsigned] at hpc3'
    exact hpc3'.trans (hp.label Update.label_5_at)
  -- Step 4: b6 (set up args and bl memcpy)
  refine exec_at (infix_of Update.b6_in_code (by decide) hp) upd_b6 (Env.wf_nil _) hpc6 (match_nil _)
    fun st6 hm6' hpc6' => ?_
  have hd6 : st6.data.dmem = st1.data.dmem := (hm6'.dmem_eq (Env.wf_nil _) rfl).trans hd3
  have hsp6 : st6.data.regs.SP.toBitVec = frm := by
    have h' : st6.data.regs.SP = st3.data.regs.SP := Match.sp_eq (match_nil _) hm6' rfl
    rw [h', hsp3]
  have hx0_6 : st6.data.regs.X0.toBitVec = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm6'.regs .X0 _ rfl; sym_simp at h'
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx23_3, hx8_3] at h'
    change st6.data.regs.X0.toBitVec = _ at h'
    rw [h', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hx1_6 : st6.data.regs.X1.toBitVec = data := by
    have h' := hm6'.regs .X1 _ rfl; sym_simp at h'
    show (st6.data.regs.getXReg .X1).toBitVec = _
    simpa [Env.ofMachine_regs, Reg64s.getXReg, hx21_3, hx9_3] using h'
  have hx2_6 : st6.data.regs.X2.toBitVec = m0.regs.X2.toBitVec := by
    have h' := hm6'.regs .X2 _ rfl; sym_simp at h'
    show (st6.data.regs.getXReg .X2).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx22_3]
  have hx19_6 : st6.data.regs.X19.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st6.data.regs.X19 = st3.data.regs.X19 := Match.reg_eq (r := .X19) (match_nil _) hm6' rfl rfl
    rw [h', hx19_3]
  have hx20_6 : st6.data.regs.X20.toBitVec = h := by
    have h' : st6.data.regs.X20 = st3.data.regs.X20 := Match.reg_eq (r := .X20) (match_nil _) hm6' rfl rfl
    rw [h', hx20_3]
  have hx22_6 : st6.data.regs.X22.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st6.data.regs.X22 = st3.data.regs.X22 := Match.reg_eq (r := .X22) (match_nil _) hm6' rfl rfl
    rw [h', hx22_3]
  have hx25_6 : st6.data.regs.X25.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st6.data.regs.X25 = st3.data.regs.X25 := Match.reg_eq (r := .X25) (match_nil _) hm6' rfl rfl
    rw [h', hx25_3]
  have hcalHigh6 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st6.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm6' rfl rfl).trans (hcalHigh3 _ (by simp))
  -- Call memcpy(h + 200 + pos, data, len)
  have hdstNw : NoWrap (h + BitVec.ofNat 64 (200 + pos)) len := by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  have hmcPre : MemcpyPre st6.data := by
    have hx2Nat : st6.data.regs.X2.toNat = len := by
      show st6.data.regs.X2.toBitVec.toNat = len; rw [hx2_6]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st6.data.dmem st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx2Nat]; intro i hi; rw [addr_add, hd6]; exact hke1 _ (hmapH _ (by omega))
    · show Mapped st6.data.dmem st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx1_6, hx2Nat]; intro i hi; rw [hd6]; exact hke1 _ (hmapD i hi)
    · show NoWrap st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx2Nat]; exact hdstNw
    · show NoWrap st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx1_6, hx2Nat]; exact hnwD
    · show Apart st6.data.regs.X0.toBitVec st6.data.regs.X2.toNat st6.data.regs.X1.toBitVec st6.data.regs.X2.toNat
      rw [hx0_6, hx1_6, hx2Nat]; unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc6' hmemcpy hmcPre fun st7 hpc7 hmcPost => ?_
  obtain ⟨-, hcop7, hsame7_6, hsav7⟩ := hmcPost
  have hx2Nat6 : st6.data.regs.X2.toNat = len := by
    show st6.data.regs.X2.toBitVec.toNat = len; rw [hx2_6]; rfl
  rw [hx0_6, hx1_6, hx2Nat6] at hcop7
  rw [hx0_6, hx2Nat6] at hsame7_6
  have hdataUnch : EthXmss.Model.Arm.bytesOf st6.data.dmem data len = EthXmss.Model.Arm.bytesOf m0.dmem data len := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [hd6, hsame1 _ (by rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega)]
  rw [hdataUnch] at hcop7
  have hpc7' : st7.pc = Host.addrOf (k + Update.b7Offset) := by
    rw [hpc7, Nat.add_assoc, show Update.b6Offset + Update.b6.length = Update.b7Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hx19_7 : st7.data.regs.X19.toBitVec = m0.regs.X2.toBitVec := by
    show (st7.data.regs.getXReg .X19).toBitVec = _; rw [hsav7.1 .X19 (by decide)]; exact hx19_6
  have hx20_7 : st7.data.regs.X20.toBitVec = h := by
    show (st7.data.regs.getXReg .X20).toBitVec = _; rw [hsav7.1 .X20 (by decide)]; exact hx20_6
  have hx22_7 : st7.data.regs.X22.toBitVec = m0.regs.X2.toBitVec := by
    show (st7.data.regs.getXReg .X22).toBitVec = _; rw [hsav7.1 .X22 (by decide)]; exact hx22_6
  have hx25_7 : st7.data.regs.X25.toBitVec = m0.regs.X2.toBitVec := by
    show (st7.data.regs.getXReg .X25).toBitVec = _; rw [hsav7.1 .X25 (by decide)]; exact hx25_6
  have hcalHigh7 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st7.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hsav7.1 _ (by decide)).trans (hcalHigh6 _ (by simp))
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (by rw [hd6]; exact hke1 p hp')
  have hsame7 : SameOutside m0.dmem st7.data.dmem (fun a =>
      InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨ InRange frm 64 a) := fun p hp' => by
    rw [hsame7_6 p (fun h1 => hp' (.inl h1)), hd6, hsame1 p (fun h2 => hp' (.inr h2))]
  -- Step 5: b7 (pos += len, store at h + 336, b.lo .LUpdate_2 = b2)
  let env7 := Env.ofMachine st7.data [(h, 344)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨fun i hi => hke7 _ (hmapH i hi), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm7 : Match env7 sB7 st7.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨hx20_7.trans (BitVec.add_zero h).symm, trivial⟩
      trivial trivial trivial
  have hpos7 : WordAt st7.data.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 pos) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [hsame7 _ (by
      rintro (h1 | h2)
      · rw [inRange_iff hdstNw, addr_add, add_toNat (by omega), add_toNat (by omega)] at h1; omega
      · rw [inRange_iff hfrmNw, addr_add, add_toNat (by omega)] at h2; omega)]
    exact hposW i (by simp [hi])
  have hposLoad7 : env7.load 0 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 0) hpos7
  refine exec_at (infix_of Update.b7_in_code (by decide) hp) upd_b7 hwf7 hpc7' hm7
    fun st8 hm8' hpc8 => ?_
  have hb7H : env7.regions[0]? = some (h, 344) := rfl
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hm8'.kept hwf7 p (hke7 p hp')
  have hsp8 : st8.data.regs.SP.toBitVec = frm := by
    have h' : st8.data.regs.SP = st7.data.regs.SP := Match.sp_eq hm7 hm8' rfl
    rw [h', hsp7]
  have hx19_8 : st8.data.regs.X19.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st8.data.regs.X19 = st7.data.regs.X19 := Match.reg_eq (r := .X19) hm7 hm8' rfl rfl
    rw [h', hx19_7]
  have hx25_8 : st8.data.regs.X25.toBitVec = m0.regs.X2.toBitVec := by
    have h' : st8.data.regs.X25 = st7.data.regs.X25 := Match.reg_eq (r := .X25) hm7 hm8' rfl rfl
    rw [h', hx25_7]
  have hcalHigh8 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st8.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm7 hm8' rfl rfl).trans (hcalHigh7 _ (by simp))
  have hposW8 : WordAt st8.data.dmem (h + BitVec.ofNat 64 336) (BitVec.ofNat 64 (pos + len)) := by
    have hw := wordAt_write hm8' hb7H (o := 336) (by decide) rfl
    refine wordAt_of_eq hw ?_
    sym_simp; simp only [env7, Env.ofMachine_regs, Reg64s.getXReg, hposLoad7, hx22_7]
    rw [show m0.regs.X2.toBitVec = BitVec.ofNat 64 len from
      BitVec.eq_of_toNat_eq (by simp [len, UInt64.toNat_toBitVec]),
      BitVec.ofNat_add_ofNat]
  have hsame8_7 : SameOutside st7.data.dmem st8.data.dmem (InRange (h + BitVec.ofNat 64 336) 8) := fun p hp' =>
    hm8'.get?_mem0 hwf7 fun ⟨w, hw, b', sz', hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; simp only [env7, Env.ofMachine, List.getElem?_cons_zero] at hb'; cases hb'
      dsimp only at h1 h2; apply hp'
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame8 : SameOutside m0.dmem st8.data.dmem (fun a =>
      InRange (h + BitVec.ofNat 64 (200 + pos)) len a ∨
      InRange (h + BitVec.ofNat 64 336) 8 a ∨
      InRange frm 64 a) := fun p hp' => by
    rw [hsame8_7 p (fun h2 => hp' (.inr (.inl h2))),
        hsame7 p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (.inr hb))))]
  have hcop8 : BytesAt st8.data.dmem (h + BitVec.ofNat 64 (200 + pos)) (EthXmss.Model.Arm.bytesOf m0.dmem data len) := fun i hi => by
    simp only [EthXmss.Model.Arm.bytesOf, List.length_map, List.length_range] at hi
    rw [hsame8_7 _ (fun h2 => by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), addr_add, add_toNat (by omega), add_toNat (by omega)] at h2
      omega)]
    exact hcop7 i (by simp [EthXmss.Model.Arm.bytesOf, hi])
  have hpc2 : st8.pc = Host.addrOf (k + Update.b2Offset) := by
    simp only [PcOk] at hpc8; sym_simp at hpc8
    simp only [env7, Env.ofMachine_regs, Reg64s.getXReg, hposLoad7, hx22_7] at hpc8
    have hlt136 : (BitVec.ofNat 64 pos + m0.regs.X2.toBitVec).ult 136#64 = true := by
      rw [BitVec.ult, BitVec.add_comm, add_toNat (by simp [UInt64.toNat_toBitVec]; omega)]
      simp [UInt64.toNat_toBitVec]; omega
    simp only [hlt136, ↓reduceIte] at hpc8
    exact hpc8.trans (hp.label Update.label_2_at)
  -- Step 6: b2 (x25 >= x19 -> b.hs .LUpdate_9 = b12)
  refine exec_at (infix_of Update.b2_in_code (by decide) hp) upd_b2 (Env.wf_nil _) hpc2 (match_nil _)
    fun st9 hm9' hpc9 => ?_
  have hd9 : st9.data.dmem = st8.data.dmem := hm9'.dmem_eq (Env.wf_nil _) rfl
  have hsp9 : st9.data.regs.SP.toBitVec = frm := by
    have h' : st9.data.regs.SP = st8.data.regs.SP := Match.sp_eq (match_nil _) hm9' rfl
    rw [h', hsp8]
  have hcalHigh9 : ∀ r, r ∈ [XReg.X26, .X27, .X28, .X29] → st9.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm9' rfl rfl).trans (hcalHigh8 _ (by simp))
  have hpc12 : st9.pc = Host.addrOf (k + Update.b12Offset) := by
    simp only [PcOk] at hpc9; sym_simp at hpc9
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx25_8, hx19_8, BitVec.ult, Nat.lt_irrefl,
      decide_false, Bool.not_false, ↓reduceIte] at hpc9
    exact hpc9.trans (hp.label Update.label_9_at)
  -- Step 7: b12 (restore X19..X25, X30 and SP)
  have hfrmUnch : ∀ i < 64, st9.data.dmem.get? (frm + BitVec.ofNat 64 i) = st1.data.dmem.get? (frm + BitVec.ofNat 64 i) := fun i hi => by
    rw [hd9, hsame8_7 _ (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame7_6 _ (by
      rw [inRange_iff hdstNw, add_toNat (by omega), add_toNat (by omega)]; omega), hd6]
  have liftW : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 64 →
      WordAt st1.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st9.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw i hi
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hfrmUnch (o + i) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  let env12 := Env.ofMachine st9.data [(frm, 64)]
  have hwf12 : env12.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st9.data.dmem.get? _).isSome = true; rw [hd9]; exact hke8 _ (hstk.2.2 i hi), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm12 : Match env12 sB12 st9.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp9.trans (BitVec.add_zero frm).symm) trivial trivial trivial trivial
  refine exec_at (infix_of Update.b12_in_code (by decide) hp) upd_b12 hwf12 hpc12 hm12
    fun st12 hm12' hpc12' => ?_
  have hd12 : st12.data.dmem = st8.data.dmem := (hm12'.dmem_eq hwf12 rfl).trans hd9
  have hsp12 : st12.data.regs.SP = m0.regs.SP := by
    apply UInt64.eq_of_toBitVec_eq
    refine (hm12'.sp).trans ?_
    exact BitVec.sub_add_cancel _ _
  have hx30_12 : st12.data.regs.X30 = m0.regs.X30 := UInt64.eq_of_toBitVec_eq <|
    (hm12'.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.1))
  have hcal12 : ∀ r, calleeSaved r = true → st12.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    cases r <;> try exact absurd hr (by decide)
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.2.2.2.2.2)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.2.2.2.2.1)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.2.2.2.1)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X22 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.2.2.1)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X23 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.2.1)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X24 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.2.1)))
    · exact UInt64.eq_of_toBitVec_eq ((hm12'.regs .X25 _ rfl).trans (load_of_wordAt (r := 0) (liftW (by decide) hslots1.2.1)))
    · exact (Match.reg_eq (r := .X26) hm12 hm12' rfl rfl).trans (hcalHigh9 .X26 (by simp))
    · exact (Match.reg_eq (r := .X27) hm12 hm12' rfl rfl).trans (hcalHigh9 .X27 (by simp))
    · exact (Match.reg_eq (r := .X28) hm12 hm12' rfl rfl).trans (hcalHigh9 .X28 (by simp))
    · exact (Match.reg_eq (r := .X29) hm12 hm12' rfl rfl).trans (hcalHigh9 .X29 (by simp))
  have hpc13 : st12.pc = Host.addrOf (k + Update.b13Offset) := by
    simp only [PcOk] at hpc12'
    rw [hpc12', Nat.add_assoc, show Update.b12Offset + Update.b12.length = Update.b13Offset by decide]
  -- Step 8: b13 (ret)
  refine exec_at (infix_of Update.b13_in_code (by decide) hp) upd_b13 (Env.wf_nil _) hpc13 (match_nil _)
    fun st13 hm13' hpc13' => .done _ ?_
  have hd13 : st13.data.dmem = st8.data.dmem := (hm13'.dmem_eq (Env.wf_nil _) rfl).trans hd12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h30 : st13.data.regs.X30 = st12.data.regs.X30 := Match.reg_eq (r := .X30) (match_nil _) hm13' rfl rfl
    simp only [PcOk] at hpc13'; rw [hpc13']; simp only [retOf, h30, hx30_12]
  · rw [hd13]; exact hcop8
  · rw [hd13]; exact hposW8
  · intro p hp'; rw [hd13]; exact hsame8 p hp'
  · exact ⟨fun r hr => (Match.saved (match_nil _) hm13' (Env.wf_nil _) rfl rfl).1 r hr |>.trans (hcal12 r hr),
      (Match.saved (match_nil _) hm13' (Env.wf_nil _) rfl rfl).2.1.trans hsp12,
      fun p hp' => by rw [hd13]; exact hke8 p hp'⟩

end

end EthVRF.Proofs.Arm.Update

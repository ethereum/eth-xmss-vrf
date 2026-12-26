module

public import EthVRF.Proofs.Arm.VrfVerifyCheckedBlocks
public import EthVRF.Proofs.Arm.VrfVerify
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Verified AArch64 `vrf_verify_checked`

Proves:
- `verify_checked_invalid`: whenever `checkedErrorCode` returns `some code` (`2..5`),
  `vrf_verify_checked` returns `code` in `X0` confined to EMPTY data memory (zero reads/writes)
  with full AAPCS64 callee-saved register and SP preservation.
- `verify_checked_valid_confined`: whenever `checkedErrorCode` returns `none`,
  `vrf_verify_checked` calls `vrf_verify` and returns `0` iff `LeanVrf.verify` accepts else `1`,
  confined to its 2,160-byte stack, inputs, and `.rodata` tables.
-/

namespace EthVRF.Proofs.Arm.VrfVerifyChecked

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.VrfVerify EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.Arm

public section

private theorem eor1_bool (b : Bool) :
    ((if b then (1 : UInt64) else 0).toBitVec.setWidth 32 ^^^ 1#32).setWidth 64 =
    (if b then (0 : UInt64) else 1).toBitVec := by
  cases b <;> decide

private theorem ret_err [Host] {k blkOff code : Nat} (hp : Placed VrfVerifyChecked.code k)
    {blk : List Directive} {S' : SState}
    (hInfix : blk.IsInfixAt VrfVerifyChecked.code blkOff) (hne : blk ≠ [])
    (hExec : exec blk sNone = some (S', .ret))
    (hX0 : S'.reg .X0 = some (.lit code))
    (hMem : S'.mem = [])
    (hSp : S'.sp = .sp)
    (hCal : ∀ r, calleeSaved r = true → S'.reg r = some (.reg r))
    (hX30 : S'.reg .X30 = some (.reg .X30))
    {s m : MachineData}
    (hd : m.dmem = s.dmem) (hsp : m.regs.SP = s.regs.SP) (hx30 : m.regs.X30 = s.regs.X30)
    (hcal : ∀ r, calleeSaved r = true → m.regs.getXReg r = s.regs.getXReg r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf s ∧
        finalState.data.regs.X0 = UInt64.ofNat code ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + blkOff)⟩ := by
  refine exec_at (infix_of hInfix hne hp) hExec (Env.wf_nil _) rfl (match_nil _) fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = s.dmem := (hm'.dmem_eq (Env.wf_nil _) hMem).trans hd
  refine ⟨?_, ?_, hd', ?_, ?_, fun _ h => by rw [hd']; exact h⟩
  · have hx30' : st'.data.regs.X30 = s.regs.X30 :=
      (Match.reg_eq (r := .X30) (match_nil _) hm' rfl hX30).trans hx30
    simp only [PcOk] at hpc'; rw [hpc', retOf, retOf, hx30']
  · apply UInt64.eq_of_toBitVec_eq
    have h := hm'.regs .X0 _ hX0; sym_simp at h; exact h
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (Match.reg_eq (r := _) (match_nil _) hm' rfl (hCal _ hr)).trans (hcal _ hr)
  · exact (Match.sp_eq (match_nil _) hm' hSp).trans hsp

/-- **Invalid pointer/length rejection by AArch64 `vrf_verify_checked`**, confined to empty `dmem`. -/
theorem verify_checked_invalid : VerifyCheckedInvalid := by
  intro host ⟨k, hp⟩ initState errCode hErr
  let s : MachineData := { initState with dmem := restrictMemory initState.dmem [] }
  refine ⟨fun addr => restrictMemory_outside initState.dmem (by simp [ReadRegions]), ?_⟩
  rw [hp.label VrfVerifyChecked.entry_at, show VrfVerifyChecked.entryOffset = 0 from rfl, Nat.add_zero]
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  -- b0: cbz x1, .LVrfVerifyChecked_7 (3)
  refine exec_at (infix_of VrfVerifyChecked.b0_in_code (by decide) hp) chk_b0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  dsimp only [s] at hd0 hsp0 hregs0 hpc0
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hx1 : initState.regs.X1.toBitVec = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1] at hErr; exact hErr.symm
    subst hcode
    simp only [hx1, beq_self_eq_true, ↓reduceIte] at hpc0
    have hpc0' : st0.pc = Host.addrOf (k + VrfVerifyChecked.b8Offset) :=
      hpc0.trans (hp.label VrfVerifyChecked.label_7_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + VrfVerifyChecked.b8Offset)⟩ := by cases st0; congr
    rw [hst]
    exact ret_err hp VrfVerifyChecked.b8_in_code (by decide) chk_b8 rfl rfl rfl
      (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd0 hsp0 (hregs0 .X30) (fun r _ => hregs0 r)
  · have hx1b : (initState.regs.X1.toBitVec == 0#64) = false := beq_false_of_ne hx1
    simp only [hx1b, Bool.false_eq_true, ↓reduceIte] at hpc0
    have hpc1 : st0.pc = Host.addrOf (k + VrfVerifyChecked.b1Offset) := by
      rw [hpc0, Nat.add_assoc, show VrfVerifyChecked.b0Offset + VrfVerifyChecked.b0.length = VrfVerifyChecked.b1Offset by decide]
    -- b1: cbz x0, .LVrfVerifyChecked_8 (2)
    refine exec_at (infix_of VrfVerifyChecked.b1_in_code (by decide) hp) chk_b1 (Env.wf_nil _) hpc1 (match_nil _)
      fun st1 hm1 hpc1' => ?_
    have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
    have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
    simp only [PcOk] at hpc1'; sym_simp at hpc1'
    simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = initState.regs.X0 from hregs0 .X0] at hpc1'
    by_cases hx0 : initState.regs.X0.toBitVec = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [hx1, hx0] at hErr; exact hErr.symm
      subst hcode
      simp only [hx0, beq_self_eq_true, ↓reduceIte] at hpc1'
      have hpc1'' : st1.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) :=
        hpc1'.trans (hp.label VrfVerifyChecked.label_8_at)
      have hst : st1 = ⟨st1.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st1; congr
      rw [hst]
      exact ret_err hp VrfVerifyChecked.b9_in_code (by decide) chk_b9 rfl rfl rfl
        (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd1 hsp1 (hregs1 .X30) (fun r _ => hregs1 r)
    · have hx0b : (initState.regs.X0.toBitVec == 0#64) = false := beq_false_of_ne hx0
      simp only [hx0b, Bool.false_eq_true, ↓reduceIte] at hpc1'
      have hpc2 : st1.pc = Host.addrOf (k + VrfVerifyChecked.b2Offset) := by
        rw [hpc1', Nat.add_assoc, show VrfVerifyChecked.b1Offset + VrfVerifyChecked.b1.length = VrfVerifyChecked.b2Offset by decide]
      -- b2: cmp x1, #40; b.ne .LVrfVerifyChecked_7 (3)
      refine exec_at (infix_of VrfVerifyChecked.b2_in_code (by decide) hp) chk_b2 (Env.wf_nil _) hpc2 (match_nil _)
        fun st2 hm2 hpc2' => ?_
      have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
      have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
      simp only [PcOk] at hpc2'; sym_simp at hpc2'
      simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = initState.regs.X1 from hregs1 .X1] at hpc2'
      by_cases hpk40 : initState.regs.X1.toBitVec ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40] at hErr; exact hErr.symm
        subst hcode
        have hne : (!(initState.regs.X1.toBitVec == 40#64)) = true := by rw [beq_false_of_ne hpk40]; rfl
        simp only [hne, ↓reduceIte] at hpc2'
        have hpc2'' : st2.pc = Host.addrOf (k + VrfVerifyChecked.b8Offset) :=
          hpc2'.trans (hp.label VrfVerifyChecked.label_7_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + VrfVerifyChecked.b8Offset)⟩ := by cases st2; congr
        rw [hst]
        exact ret_err hp VrfVerifyChecked.b8_in_code (by decide) chk_b8 rfl rfl rfl
          (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd2 hsp2 (hregs2 .X30) (fun r _ => hregs2 r)
      · have hpk40Eq : initState.regs.X1.toBitVec = 40#64 := Classical.not_not.mp hpk40
        simp only [hpk40Eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2'
        have hpc3 : st2.pc = Host.addrOf (k + VrfVerifyChecked.b3Offset) := by
          rw [hpc2', Nat.add_assoc, show VrfVerifyChecked.b2Offset + VrfVerifyChecked.b2.length = VrfVerifyChecked.b3Offset by decide]
        -- b3: cbz x4, .LVrfVerifyChecked_9 (5)
        refine exec_at (infix_of VrfVerifyChecked.b3_in_code (by decide) hp) chk_b3 (Env.wf_nil _) hpc3 (match_nil _)
          fun st3 hm3 hpc3' => ?_
        have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
        have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
        simp only [PcOk] at hpc3'; sym_simp at hpc3'
        simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X4 = initState.regs.X4 from hregs2 .X4] at hpc3'
        by_cases hx4 : initState.regs.X4.toBitVec = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx4] at hErr; exact hErr.symm
          subst hcode
          simp only [hx4, beq_self_eq_true, ↓reduceIte] at hpc3'
          have hpc3'' : st3.pc = Host.addrOf (k + VrfVerifyChecked.b10Offset) :=
            hpc3'.trans (hp.label VrfVerifyChecked.label_9_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + VrfVerifyChecked.b10Offset)⟩ := by cases st3; congr
          rw [hst]
          exact ret_err hp VrfVerifyChecked.b10_in_code (by decide) chk_b10 rfl rfl rfl
            (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd3 hsp3 (hregs3 .X30) (fun r _ => hregs3 r)
        · have hx4b : (initState.regs.X4.toBitVec == 0#64) = false := beq_false_of_ne hx4
          simp only [hx4b, Bool.false_eq_true, ↓reduceIte] at hpc3'
          have hpc4 : st3.pc = Host.addrOf (k + VrfVerifyChecked.b4Offset) := by
            rw [hpc3', Nat.add_assoc, show VrfVerifyChecked.b3Offset + VrfVerifyChecked.b3.length = VrfVerifyChecked.b4Offset by decide]
          -- b4: cbz x3, .LVrfVerifyChecked_10 (4)
          refine exec_at (infix_of VrfVerifyChecked.b4_in_code (by decide) hp) chk_b4 (Env.wf_nil _) hpc4 (match_nil _)
            fun st4 hm4 hpc4' => ?_
          have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
          have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
          simp only [PcOk] at hpc4'; sym_simp at hpc4'
          simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X3 = initState.regs.X3 from hregs3 .X3] at hpc4'
          by_cases hx3 : initState.regs.X3.toBitVec = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx4, hx3] at hErr; exact hErr.symm
            subst hcode
            simp only [hx3, beq_self_eq_true, ↓reduceIte] at hpc4'
            have hpc4'' : st4.pc = Host.addrOf (k + VrfVerifyChecked.b11Offset) :=
              hpc4'.trans (hp.label VrfVerifyChecked.label_10_at)
            have hst : st4 = ⟨st4.data, Host.addrOf (k + VrfVerifyChecked.b11Offset)⟩ := by cases st4; congr
            rw [hst]
            exact ret_err hp VrfVerifyChecked.b11_in_code (by decide) chk_b11 rfl rfl rfl
              (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd4 hsp4 (hregs4 .X30) (fun r _ => hregs4 r)
          · have hx3b : (initState.regs.X3.toBitVec == 0#64) = false := beq_false_of_ne hx3
            simp only [hx3b, Bool.false_eq_true, ↓reduceIte] at hpc4'
            have hpc5 : st4.pc = Host.addrOf (k + VrfVerifyChecked.b5Offset) := by
              rw [hpc4', Nat.add_assoc, show VrfVerifyChecked.b4Offset + VrfVerifyChecked.b4.length = VrfVerifyChecked.b5Offset by decide]
            -- b5: cmp x4, #1320; b.ne .LVrfVerifyChecked_9 (5)
            have hpf1320 : initState.regs.X4.toBitVec ≠ 1320#64 := by
              intro heq; unfold checkedErrorCode at hErr
              simp [hx1, hx0, hpk40, hx3, heq] at hErr
            have hcode : errCode = 5 := by
              unfold checkedErrorCode at hErr
              simp [hx1, hx0, hpk40, hx4, hx3, hpf1320] at hErr
              exact hErr.symm
            subst hcode
            refine exec_at (infix_of VrfVerifyChecked.b5_in_code (by decide) hp) chk_b5 (Env.wf_nil _) hpc5 (match_nil _)
              fun st5 hm5 hpc5' => ?_
            have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
            have hd5 := hd5'.trans hd4; have hsp5 := hsp5'.trans hsp4; have hregs5 := fun r => (hregs5' r).trans (hregs4 r)
            simp only [PcOk] at hpc5'; sym_simp at hpc5'
            simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X4 = initState.regs.X4 from hregs4 .X4] at hpc5'
            have hne : (!(initState.regs.X4.toBitVec == 1320#64)) = true := by rw [beq_false_of_ne hpf1320]; rfl
            simp only [hne, ↓reduceIte] at hpc5'
            have hpc5'' : st5.pc = Host.addrOf (k + VrfVerifyChecked.b10Offset) :=
              hpc5'.trans (hp.label VrfVerifyChecked.label_9_at)
            have hst : st5 = ⟨st5.data, Host.addrOf (k + VrfVerifyChecked.b10Offset)⟩ := by cases st5; congr
            rw [hst]
            exact ret_err hp VrfVerifyChecked.b10_in_code (by decide) chk_b10 rfl rfl rfl
              (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd5 hsp5 (hregs5 .X30) (fun r _ => hregs5 r)

/-- Full-memory valid execution of AArch64 `vrf_verify_checked`. -/
private theorem valid_raw [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k) (hCore : CorePlaced)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (s : MachineData)
    (hValid : checkedErrorCode s.regs.X0.toBitVec s.regs.X1.toBitVec s.regs.X3.toBitVec s.regs.X4.toBitVec = none)
    (hpre : VerifyPre checkedStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) pkBytes proofBytes s) :
    Eventually (step1 Host.exe)
      (VerifyPost s checkedStackSize (if LeanVrf.verify ⟨pkBytes⟩ s.regs.X2 ⟨proofBytes⟩ then 0 else 1))
      ⟨s, Labels.label VrfVerifyChecked.entryLabel⟩ := by
  obtain ⟨hx1_40, hx0Ne, hx4_1320, hx3Ne⟩ := checkedErrorCode_none_spec hValid
  have hx1Ne : s.regs.X1.toBitVec ≠ 0#64 := by rw [hx1_40]; decide
  have hx4Ne : s.regs.X4.toBitVec ≠ 0#64 := by rw [hx4_1320]; decide
  obtain ⟨hstk, hLeafDom, hRoundConsts, hPkBuf, hProofBuf⟩ := id hpre
  dsimp only [checkedStackSize, vrfStackSize, stackBottom] at hstk hLeafDom hRoundConsts hPkBuf hProofBuf
  let sb := stackBelow s checkedStackSize
  let frm := stackBelow s 16
  have hspAl : s.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp2160 : 2160 ≤ s.regs.SP.toNat := hstk.2.1
  have hspLt : s.regs.SP.toNat < 2 ^ 64 := s.regs.SP.toNat_lt
  have hsbN : sb.toNat = s.regs.SP.toNat - 2160 := by
    have := sub_toNat (a := s.regs.SP.toBitVec) (n := 2160) (by simpa [UInt64.toNat_toBitVec] using hsp2160)
    simpa [sb, stackBelow, checkedStackSize, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 2144 := by
    have := sub_toNat (a := s.regs.SP.toBitVec) (n := 16) (by simpa [UInt64.toNat_toBitVec] using (show 16 ≤ s.regs.SP.toNat by omega))
    have : frm.toNat = s.regs.SP.toNat - 16 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 2160 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 16 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap : ∀ d, Kept s.dmem d → Mapped d frm 16 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (2144 + i) (by show 2144 + i < 2160; omega))
    change (d.get? (sb + BitVec.ofNat 64 (2144 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (2144 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  rw [hp.label VrfVerifyChecked.entry_at, show VrfVerifyChecked.entryOffset = 0 from rfl, Nat.add_zero]
  -- b0..b5: all checks pass
  refine exec_at (infix_of VrfVerifyChecked.b0_in_code (by decide) hp) chk_b0 (Env.wf_nil _) rfl (match_nil _) fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  dsimp only at hd0 hsp0 hregs0 hpc0
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg, beq_false_of_ne hx1Ne, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of VrfVerifyChecked.b1_in_code (by decide) hp) chk_b1 (Env.wf_nil _)
    (by rw [hpc0, Nat.add_assoc, show VrfVerifyChecked.b0Offset + VrfVerifyChecked.b0.length = VrfVerifyChecked.b1Offset by decide])
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
  have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
  simp only [PcOk] at hpc1; sym_simp at hpc1
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = s.regs.X0 from hregs0 .X0, beq_false_of_ne hx0Ne, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of VrfVerifyChecked.b2_in_code (by decide) hp) chk_b2 (Env.wf_nil _)
    (by rw [hpc1, Nat.add_assoc, show VrfVerifyChecked.b1Offset + VrfVerifyChecked.b1.length = VrfVerifyChecked.b2Offset by decide])
    (match_nil _) fun st2 hm2 hpc2 => ?_
  have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
  have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
  simp only [PcOk] at hpc2; sym_simp at hpc2
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = s.regs.X1 from hregs1 .X1, hx1_40, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of VrfVerifyChecked.b3_in_code (by decide) hp) chk_b3 (Env.wf_nil _)
    (by rw [hpc2, Nat.add_assoc, show VrfVerifyChecked.b2Offset + VrfVerifyChecked.b2.length = VrfVerifyChecked.b3Offset by decide])
    (match_nil _) fun st3 hm3 hpc3 => ?_
  have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
  have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
  simp only [PcOk] at hpc3; sym_simp at hpc3
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X4 = s.regs.X4 from hregs2 .X4, beq_false_of_ne hx4Ne, Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (infix_of VrfVerifyChecked.b4_in_code (by decide) hp) chk_b4 (Env.wf_nil _)
    (by rw [hpc3, Nat.add_assoc, show VrfVerifyChecked.b3Offset + VrfVerifyChecked.b3.length = VrfVerifyChecked.b4Offset by decide])
    (match_nil _) fun st4 hm4 hpc4 => ?_
  have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
  have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
  simp only [PcOk] at hpc4; sym_simp at hpc4
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X3 = s.regs.X3 from hregs3 .X3, beq_false_of_ne hx3Ne, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (infix_of VrfVerifyChecked.b5_in_code (by decide) hp) chk_b5 (Env.wf_nil _)
    (by rw [hpc4, Nat.add_assoc, show VrfVerifyChecked.b4Offset + VrfVerifyChecked.b4.length = VrfVerifyChecked.b5Offset by decide])
    (match_nil _) fun st5 hm5 hpc5 => ?_
  have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
  have hd5 := hd5'.trans hd4; have hsp5 := hsp5'.trans hsp4; have hregs5 := fun r => (hregs5' r).trans (hregs4 r)
  simp only [PcOk] at hpc5; sym_simp at hpc5
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X4 = s.regs.X4 from hregs4 .X4, hx4_1320, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
  -- b6: str x30, [sp, #-16]!; mov x1, x2; mov x2, x3; bl vrf_verify
  let env6 := Env.ofMachine st5.data [(frm, 16)]
  have hwf6 : env6.WF := Env.wf_of ⟨⟨fun i hi => by show (st5.data.dmem.get? _).isSome = true; rw [hd5]; exact hfrmMap s.dmem (fun _ h => h) i hi, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6 : Match env6 sCall st5.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (by rw [hsp5]; exact (BitVec.sub_add_cancel _ _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerifyChecked.b6_in_code (by decide) hp) chk_b6 hwf6
    (by rw [hpc5, Nat.add_assoc, show VrfVerifyChecked.b5Offset + VrfVerifyChecked.b5.length = VrfVerifyChecked.b6Offset by decide])
    hm6 fun st6 hm6' hpc6 => ?_
  have hb6_0 : env6.regions[0]? = some (frm, 16) := rfl
  have hsame6 : SameOutside s.dmem st6.data.dmem (InRange frm 16) := fun p hp' => by
    rw [← hd5]; exact same_region hm6' hwf6 hb6_0 (by decide) p hp'
  have hke6 : Kept s.dmem st6.data.dmem := fun p hp' => hm6'.kept hwf6 p (by
    show (env6.mem0.get? p).isSome = true
    rw [show env6.mem0 = st5.data.dmem from rfl, hd5]; exact hp')
  have hsp6 : st6.data.regs.SP.toBitVec = frm := (hm6'.sp).trans (BitVec.add_zero frm)
  have hx0_6 : st6.data.regs.X0 = s.regs.X0 := (Match.reg_eq (r := .X0) hm6 hm6' rfl rfl).trans (hregs5 .X0)
  have hx1_6 : st6.data.regs.X1 = s.regs.X2 := UInt64.eq_of_toBitVec_eq (by
    have h := hm6'.regs .X1 _ rfl; sym_simp at h
    simp only [env6, Env.ofMachine_regs, Reg64s.getXReg] at h
    rw [show st5.data.regs.X2 = s.regs.X2 from hregs5 .X2] at h; exact h)
  have hx2_6 : st6.data.regs.X2 = s.regs.X3 := UInt64.eq_of_toBitVec_eq (by
    have h := hm6'.regs .X2 _ rfl; sym_simp at h
    simp only [env6, Env.ofMachine_regs, Reg64s.getXReg] at h
    rw [show st5.data.regs.X3 = s.regs.X3 from hregs5 .X3] at h; exact h)
  have hcal6 : ∀ r, calleeSaved r = true → st6.data.regs.getXReg r = s.regs.getXReg r := fun r hr => by
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (Match.reg_eq (r := _) hm6 hm6' rfl rfl).trans (hregs5 _)
  have hsavedX30_6 : WordAt st6.data.dmem frm s.regs.X30.toBitVec := by
    have hw := wordAt_write hm6' hb6_0 (o := 0) (by decide) rfl
    rw [BitVec.add_zero] at hw
    exact wordAt_of_eq hw (by sym_simp; exact congrArg UInt64.toBitVec (hregs5 .X30))
  -- Call verify_correct
  have hsbV : stackBottom st6.data vrfStackSize = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st6.data.regs.SP.toBitVec - 2144#64).toNat = sb.toNat
    rw [hsp6, sub_toNat (by omega)]; omega
  have hliftRo : ∀ {a : BitVec 64} {bs : List UInt8},
      ReadOnlyBuf s.dmem a bs s 2160 → ReadOnlyBuf st6.data.dmem a bs st6.data vrfStackSize := fun {a bs} h => by
    obtain ⟨hb, hnw, hap⟩ := h
    have hnw' : a.toNat + bs.length ≤ 2 ^ 64 := hnw
    have hap' : a.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + 2160 ≤ a.toNat := hap
    refine ⟨fun i hi => ?_, hnw, by dsimp only [vrfStackSize]; rw [hsbV]; unfold Apart; omega⟩
    rw [hsame6 _ (by rw [inRange_iff (by omega), add_toNat (a := a) (by omega)]; omega)]
    exact hb i hi
  have hvvPre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) pkBytes proofBytes st6.data := by
    refine ⟨⟨by show st6.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp6]; exact hfrmAl,
        by show 2144 ≤ st6.data.regs.SP.toBitVec.toNat; rw [hsp6]; omega, fun i hi => by
          dsimp only [vrfStackSize] at hi
          show (st6.data.dmem.get? (stackBottom st6.data vrfStackSize + BitVec.ofNat 64 i)).isSome = true
          rw [hsbV]; exact hke6 _ (hstk.2.2 i (by show i < 2160; omega))⟩,
      hliftRo hLeafDom, hliftRo hRoundConsts,
      by show ReadOnlyBuf st6.data.dmem st6.data.regs.X0.toBitVec pkBytes.toList st6.data vrfStackSize
         rw [hx0_6]; exact hliftRo hPkBuf,
      by show ReadOnlyBuf st6.data.dmem st6.data.regs.X2.toBitVec proofBytes.toList st6.data vrfStackSize
         rw [hx2_6]; exact hliftRo hProofBuf⟩
  have hvvSpec : Spec (Labels.label VrfVerify.entryLabel)
      (VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) pkBytes proofBytes)
      (fun m m' =>
        m'.regs.X0 = (if LeanVrf.verify ⟨pkBytes⟩ m.regs.X1 ⟨proofBytes⟩ then 1 else 0) ∧
        SameOutside m.dmem m'.dmem (InRange (stackBottom m vrfStackSize) vrfStackSize) ∧
        Saved m m') := fun m hm =>
    Eventually.mono (verify_correct hCore pkBytes proofBytes m hm) fun st ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩
  refine call_then hpc6 hvvSpec hvvPre fun st7 hpc7 hpost7 => ?_
  obtain ⟨hx0_7, hsame7_6, hsav7⟩ := hpost7
  rw [hx1_6] at hx0_7
  generalize LeanVrf.verify ⟨pkBytes⟩ s.regs.X2 ⟨proofBytes⟩ = vrfOk at hx0_7 ⊢
  rw [hsbV] at hsame7_6
  dsimp only [vrfStackSize] at hsame7_6
  have hsame7 : SameOutside s.dmem st7.data.dmem (InRange sb 2160) := fun p hp' => by
    rw [hsame7_6 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame6 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega))]
  have hke7 : Kept s.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (hke6 p hp')
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hsavedX30_7 : WordAt st7.data.dmem frm s.regs.X30.toBitVec := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [hsame7_6 _ (by rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)]; omega)]
    exact hsavedX30_6 i (by simp [hi])
  have hpc7' : st7.pc = Host.addrOf (k + VrfVerifyChecked.b7Offset) := by
    rw [hpc7, Nat.add_assoc, show VrfVerifyChecked.b6Offset + VrfVerifyChecked.b6.length = VrfVerifyChecked.b7Offset by decide]
  -- b7: eor w0, w0, #1; ldr x30, [sp], #16; ret
  let env7 := Env.ofMachine st7.data [(frm, 16)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨hfrmMap st7.data.dmem hke7, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm7 : Match env7 sPost st7.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp7.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerifyChecked.b7_in_code (by decide) hp) chk_b7 hwf7 hpc7' hm7
    fun st8 hm8 hpc8 => .done _ ?_
  have hd8 : st8.data.dmem = st7.data.dmem := hm8.dmem_eq hwf7 rfl
  refine ⟨?_, ?_, fun p hp' => by rw [hd8]; exact hsame7 p hp', ?_, ?_, fun p hp' => by rw [hd8]; exact hke7 p hp'⟩
  · have hx30_8 : st8.data.regs.X30 = s.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm8.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) (by rwa [BitVec.add_zero])))
    simp only [PcOk] at hpc8; rw [hpc8, retOf, retOf, hx30_8]
  · apply UInt64.eq_of_toBitVec_eq
    have h := hm8.regs .X0 _ rfl; sym_simp at h
    change st8.data.regs.X0.toBitVec = _ at h
    rw [h]; simp only [env7, Env.ofMachine_regs, Reg64s.getXReg, hx0_7]
    exact eor1_bool vrfOk
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (Match.reg_eq (r := _) hm7 hm8 rfl rfl).trans ((hsav7.1 _ hr).trans (hcal6 _ hr))
  · apply UInt64.eq_of_toBitVec_eq
    refine (hm8.sp).trans ?_
    exact BitVec.sub_add_cancel _ _

/-- **Memory-confined valid execution of AArch64 `vrf_verify_checked`**. -/
theorem verify_checked_valid_confined : VerifyCheckedValidConfined := by
  intro _ ⟨_, hChk⟩ hCore pkBytes proofBytes initState hValid hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    valid_raw hChk hCore pkBytes proofBytes _ hValid
      (verifyPre_restrict (fun _ _ => rfl) (fun _ _ => rfl) hpre)⟩

end

end EthVRF.Proofs.Arm.VrfVerifyChecked

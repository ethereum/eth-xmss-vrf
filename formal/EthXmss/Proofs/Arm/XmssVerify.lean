module

public import EthXmss.Proofs.Arm.XmssVerifyBlocks
public import EthXmss.Proofs.Arm.VerifyBytes.Spec
public import EthXmss.Statements.Arm
public import EthXmss.Proofs.Elf.Arm.Restrict
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Verified AArch64 `xmss_verify` for leanXMSS

Proves all four host-polymorphic theorems for the single C-ABI entry point `xmss_verify`:
- `verify_invalid`: invalid pointer/length rejection (`2..7`), confined to empty data memory
  (zero reads/writes) with full AAPCS64 callee-saved register and SP preservation.
- `verify_valid_correct` & `verify_valid_confined`: valid-argument functional correctness (`0` iff
  `LeanXmss.verify` accepts, else `1`), write framing to the 3,456-byte stack frame, read/write
  confinement, and AAPCS64 ABI preservation.
-/

namespace EthXmss.Proofs.Arm.XmssVerify

open EthXmss.Model EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize EthXmss.Proofs.Arm.Hash
open EthXmss.Proofs.Arm.VerifyBytes EthXmss.Proofs.Common
open XmssAsm.Statement XmssAsm.Statement.Arm

public section

private theorem roundConstsBytes_eq : roundConstsBytes = rcBytes := by
  have : roundConstsBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC := by
    decide +kernel
  exact this

private theorem framedContextBytes_eq : framedContextBytes = Xmss.frame := by
  decide +kernel

private theorem ret_err [Host] {k blkOff code : Nat} (hp : Placed XmssVerify.code k)
    {blk : List Directive} {S' : SState}
    (hInfix : blk.IsInfixAt XmssVerify.code blkOff) (hne : blk ≠ [])
    (hExec : exec blk sNil = some (S', .ret))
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

/-- **Invalid pointer/length rejection by AArch64 `xmss_verify`**, confined to empty `dmem`. -/
theorem verify_invalid : VerifyInvalid := by
  intro host ⟨k, hp⟩ initState errCode hErr
  let s : MachineData := { initState with dmem := restrictMemory initState.dmem [] }
  refine ⟨fun addr => restrictMemory_outside initState.dmem (by simp [ReadRegions]), ?_⟩
  rw [hp.label XmssVerify.entry_at, show XmssVerify.entryOffset = 0 from rfl, Nat.add_zero]
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  -- b0: cbz x1, .LXmssVerify_10 (3)
  refine exec_at (infix_of XmssVerify.b0_in_code (by decide) hp) xv_b0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  dsimp only [s] at hd0 hsp0 hregs0 hpc0
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hx1 : initState.regs.X1.toBitVec = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1] at hErr; exact hErr.symm
    subst hcode; simp only [hx1, beq_self_eq_true, ↓reduceIte] at hpc0
    have hpc0' := hpc0.trans (hp.label XmssVerify.label_10_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + XmssVerify.b11Offset)⟩ := by cases st0; congr
    rw [hst]
    exact ret_err hp XmssVerify.b11_in_code (by decide) xv_b11 rfl rfl rfl
      (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd0 hsp0 (hregs0 .X30) (fun r _ => hregs0 r)
  · have hx1b : (initState.regs.X1.toBitVec == 0#64) = false := beq_false_of_ne hx1
    simp only [hx1b, Bool.false_eq_true, ↓reduceIte] at hpc0
    -- b1: cbz x0, .LXmssVerify_11 (2)
    refine exec_at (infix_of XmssVerify.b1_in_code (by decide) hp) xv_b1 (Env.wf_nil _)
      (by rw [hpc0, Nat.add_assoc, show XmssVerify.b0Offset + XmssVerify.b0.length = XmssVerify.b1Offset by decide])
      (match_nil _) fun st1 hm1 hpc1 => ?_
    have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
    have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
    simp only [PcOk] at hpc1; sym_simp at hpc1
    simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = initState.regs.X0 from hregs0 .X0] at hpc1
    by_cases hx0 : initState.regs.X0.toBitVec = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [hx1, hx0] at hErr; exact hErr.symm
      subst hcode; simp only [hx0, beq_self_eq_true, ↓reduceIte] at hpc1
      have hpc1' := hpc1.trans (hp.label XmssVerify.label_11_at)
      have hst : st1 = ⟨st1.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st1; congr
      rw [hst]
      exact ret_err hp XmssVerify.b12_in_code (by decide) xv_b12 rfl rfl rfl
        (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd1 hsp1 (hregs1 .X30) (fun r _ => hregs1 r)
    · have hx0b : (initState.regs.X0.toBitVec == 0#64) = false := beq_false_of_ne hx0
      simp only [hx0b, Bool.false_eq_true, ↓reduceIte] at hpc1
      -- b2: cmp x1, #40; b.ne .LXmssVerify_10 (3)
      refine exec_at (infix_of XmssVerify.b2_in_code (by decide) hp) xv_b2 (Env.wf_nil _)
        (by rw [hpc1, Nat.add_assoc, XmssVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
      have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
      have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
      simp only [PcOk] at hpc2; sym_simp at hpc2
      simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = initState.regs.X1 from hregs1 .X1] at hpc2
      by_cases hpk40 : initState.regs.X1.toBitVec ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40] at hErr; exact hErr.symm
        subst hcode; have hne : (!(initState.regs.X1.toBitVec == 40#64)) = true := by rw [beq_false_of_ne hpk40]; rfl
        simp only [hne, ↓reduceIte] at hpc2
        have hpc2' := hpc2.trans (hp.label XmssVerify.label_10_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + XmssVerify.b11Offset)⟩ := by cases st2; congr
        rw [hst]
        exact ret_err hp XmssVerify.b11_in_code (by decide) xv_b11 rfl rfl rfl
          (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd2 hsp2 (hregs2 .X30) (fun r _ => hregs2 r)
      · have hpk40Eq : initState.regs.X1.toBitVec = 40#64 := Classical.not_not.mp hpk40
        simp only [hpk40Eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
        -- b3: cbz x3, .LXmssVerify_12 (5)
        refine exec_at (infix_of XmssVerify.b3_in_code (by decide) hp) xv_b3 (Env.wf_nil _)
          (by rw [hpc2, Nat.add_assoc, XmssVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
        have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
        have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
        simp only [PcOk] at hpc3; sym_simp at hpc3
        simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X3 = initState.regs.X3 from hregs2 .X3] at hpc3
        by_cases hx3 : initState.regs.X3.toBitVec = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx3] at hErr; exact hErr.symm
          subst hcode; simp only [hx3, beq_self_eq_true, ↓reduceIte] at hpc3
          have hpc3' := hpc3.trans (hp.label XmssVerify.label_12_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + XmssVerify.b13Offset)⟩ := by cases st3; congr
          rw [hst]
          exact ret_err hp XmssVerify.b13_in_code (by decide) xv_b13 rfl rfl rfl
            (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd3 hsp3 (hregs3 .X30) (fun r _ => hregs3 r)
        · have hx3b : (initState.regs.X3.toBitVec == 0#64) = false := beq_false_of_ne hx3
          simp only [hx3b, Bool.false_eq_true, ↓reduceIte] at hpc3
          -- b4: cbz x2, .LXmssVerify_13 (4)
          refine exec_at (infix_of XmssVerify.b4_in_code (by decide) hp) xv_b4 (Env.wf_nil _)
            (by rw [hpc3, Nat.add_assoc, XmssVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
          have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
          have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
          simp only [PcOk] at hpc4; sym_simp at hpc4
          simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X2 = initState.regs.X2 from hregs3 .X2] at hpc4
          by_cases hx2 : initState.regs.X2.toBitVec = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx3, hx2] at hErr; exact hErr.symm
            subst hcode; simp only [hx2, beq_self_eq_true, ↓reduceIte] at hpc4
            have hpc4' := hpc4.trans (hp.label XmssVerify.label_13_at)
            have hst : st4 = ⟨st4.data, Host.addrOf (k + XmssVerify.b14Offset)⟩ := by cases st4; congr
            rw [hst]
            exact ret_err hp XmssVerify.b14_in_code (by decide) xv_b14 rfl rfl rfl
              (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd4 hsp4 (hregs4 .X30) (fun r _ => hregs4 r)
          · have hx2b : (initState.regs.X2.toBitVec == 0#64) = false := beq_false_of_ne hx2
            simp only [hx2b, Bool.false_eq_true, ↓reduceIte] at hpc4
            -- b5: cmp x3, #40; b.ne .LXmssVerify_12 (5)
            refine exec_at (infix_of XmssVerify.b5_in_code (by decide) hp) xv_b5 (Env.wf_nil _)
              (by rw [hpc4, Nat.add_assoc, XmssVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
            have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
            have hd5 := hd5'.trans hd4; have hsp5 := hsp5'.trans hsp4; have hregs5 := fun r => (hregs5' r).trans (hregs4 r)
            simp only [PcOk] at hpc5; sym_simp at hpc5
            simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X3 = initState.regs.X3 from hregs4 .X3] at hpc5
            by_cases hmsg40 : initState.regs.X3.toBitVec ≠ 40#64
            · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx3, hx2, hmsg40] at hErr; exact hErr.symm
              subst hcode; have hne : (!(initState.regs.X3.toBitVec == 40#64)) = true := by rw [beq_false_of_ne hmsg40]; rfl
              simp only [hne, ↓reduceIte] at hpc5
              have hpc5' := hpc5.trans (hp.label XmssVerify.label_12_at)
              have hst : st5 = ⟨st5.data, Host.addrOf (k + XmssVerify.b13Offset)⟩ := by cases st5; congr
              rw [hst]
              exact ret_err hp XmssVerify.b13_in_code (by decide) xv_b13 rfl rfl rfl
                (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd5 hsp5 (hregs5 .X30) (fun r _ => hregs5 r)
            · have hmsg40Eq : initState.regs.X3.toBitVec = 40#64 := Classical.not_not.mp hmsg40
              simp only [hmsg40Eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
              -- b6: cbz x5, .LXmssVerify_14 (7)
              refine exec_at (infix_of XmssVerify.b6_in_code (by decide) hp) xv_b6 (Env.wf_nil _)
                (by rw [hpc5, Nat.add_assoc, XmssVerify.b5_next]) (match_nil _) fun st6 hm6 hpc6 => ?_
              have ⟨hd6', hsp6', hregs6'⟩ := hkeepAll hm6 (fun r => by cases r <;> rfl) rfl rfl
              have hd6 := hd6'.trans hd5; have hsp6 := hsp6'.trans hsp5; have hregs6 := fun r => (hregs6' r).trans (hregs5 r)
              simp only [PcOk] at hpc6; sym_simp at hpc6
              simp only [Env.ofMachine_regs, Reg64s.getXReg, show st5.data.regs.X5 = initState.regs.X5 from hregs5 .X5] at hpc6
              by_cases hx5 : initState.regs.X5.toBitVec = 0#64
              · have hcode : errCode = 7 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx3, hx2, hmsg40, hx5] at hErr; exact hErr.symm
                subst hcode; simp only [hx5, beq_self_eq_true, ↓reduceIte] at hpc6
                have hpc6' := hpc6.trans (hp.label XmssVerify.label_14_at)
                have hst : st6 = ⟨st6.data, Host.addrOf (k + XmssVerify.b15Offset)⟩ := by cases st6; congr
                rw [hst]
                exact ret_err hp XmssVerify.b15_in_code (by decide) xv_b15 rfl rfl rfl
                  (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd6 hsp6 (hregs6 .X30) (fun r _ => hregs6 r)
              · have hx5b : (initState.regs.X5.toBitVec == 0#64) = false := beq_false_of_ne hx5
                simp only [hx5b, Bool.false_eq_true, ↓reduceIte] at hpc6
                -- b7: cbz x4, .LXmssVerify_15 (6)
                refine exec_at (infix_of XmssVerify.b7_in_code (by decide) hp) xv_b7 (Env.wf_nil _)
                  (by rw [hpc6, Nat.add_assoc, XmssVerify.b6_next]) (match_nil _) fun st7 hm7 hpc7 => ?_
                have ⟨hd7', hsp7', hregs7'⟩ := hkeepAll hm7 (fun r => by cases r <;> rfl) rfl rfl
                have hd7 := hd7'.trans hd6; have hsp7 := hsp7'.trans hsp6; have hregs7 := fun r => (hregs7' r).trans (hregs6 r)
                simp only [PcOk] at hpc7; sym_simp at hpc7
                simp only [Env.ofMachine_regs, Reg64s.getXReg, show st6.data.regs.X4 = initState.regs.X4 from hregs6 .X4] at hpc7
                by_cases hx4 : initState.regs.X4.toBitVec = 0#64
                · have hcode : errCode = 6 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx3, hx2, hmsg40, hx5, hx4] at hErr; exact hErr.symm
                  subst hcode; simp only [hx4, beq_self_eq_true, ↓reduceIte] at hpc7
                  have hpc7' := hpc7.trans (hp.label XmssVerify.label_15_at)
                  have hst : st7 = ⟨st7.data, Host.addrOf (k + XmssVerify.b16Offset)⟩ := by cases st7; congr
                  rw [hst]
                  exact ret_err hp XmssVerify.b16_in_code (by decide) xv_b16 rfl rfl rfl
                    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd7 hsp7 (hregs7 .X30) (fun r _ => hregs7 r)
                · have hx4b : (initState.regs.X4.toBitVec == 0#64) = false := beq_false_of_ne hx4
                  simp only [hx4b, Bool.false_eq_true, ↓reduceIte] at hpc7
                  -- b8: cmp x5, #2264; b.ne .LXmssVerify_14 (7)
                  have hsig2264 : initState.regs.X5.toBitVec ≠ 2264#64 := by
                    intro heq; unfold checkedErrorCode at hErr
                    simp [hx1, hx0, hpk40, hx3, hx2, hmsg40, hx4, heq] at hErr
                  have hcode : errCode = 7 := by
                    unfold checkedErrorCode at hErr
                    simp [hx1, hx0, hpk40, hx3, hx2, hmsg40, hx5, hx4, hsig2264] at hErr
                    exact hErr.symm
                  subst hcode
                  refine exec_at (infix_of XmssVerify.b8_in_code (by decide) hp) xv_b8 (Env.wf_nil _)
                    (by rw [hpc7, Nat.add_assoc, XmssVerify.b7_next]) (match_nil _) fun st8 hm8 hpc8 => ?_
                  have ⟨hd8', hsp8', hregs8'⟩ := hkeepAll hm8 (fun r => by cases r <;> rfl) rfl rfl
                  have hd8 := hd8'.trans hd7; have hsp8 := hsp8'.trans hsp7; have hregs8 := fun r => (hregs8' r).trans (hregs7 r)
                  simp only [PcOk] at hpc8; sym_simp at hpc8
                  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st7.data.regs.X5 = initState.regs.X5 from hregs7 .X5] at hpc8
                  have hne : (!(initState.regs.X5.toBitVec == 2264#64)) = true := by rw [beq_false_of_ne hsig2264]; rfl
                  simp only [hne, ↓reduceIte] at hpc8
                  have hpc8' := hpc8.trans (hp.label XmssVerify.label_14_at)
                  have hst : st8 = ⟨st8.data, Host.addrOf (k + XmssVerify.b15Offset)⟩ := by cases st8; congr
                  rw [hst]
                  exact ret_err hp XmssVerify.b15_in_code (by decide) xv_b15 rfl rfl rfl
                    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd8 hsp8 (hregs8 .X30) (fun r _ => hregs8 r)

/-- Full-memory valid-argument execution of AArch64 `xmss_verify`. -/
theorem verify_valid_correct : VerifyValidCorrect := by
  intro host hCore pkBytes msgBytes sigBytes s hValid hpre
  obtain ⟨⟨k, hp⟩, ⟨kvb, hpvb⟩, ⟨kmc, hpmc⟩, ⟨kmcp, hpmcp⟩, ⟨kms, hpms⟩,
    ⟨kkf, hpkf⟩, ⟨kup, hpup⟩, ⟨kfn, hpfn⟩, ⟨kha, hpha⟩⟩ := hCore
  -- Compose all eight callee specs
  have hmemcmp := memcmp_spec hpmc
  have hmemcpy := memcpy_spec hpmcp
  have hmemset := memset_spec hpms
  have hkeccak := keccakF_spec hpkf
  have hupdate := fun a => update_spec (a := a) hpup hmemcpy hkeccak
  have hfinalize := fun a => finalize_spec (a := a) hpfn hmemset hmemcpy hkeccak
  have hhash := hash_spec hpha hmemset hupdate hfinalize
  have hvb := verify_bytes_spec hpvb hmemcpy hmemset hmemcmp hhash hupdate hfinalize
    pkBytes.toList msgBytes.toList sigBytes.toList
  obtain ⟨hx1_40, hx0Ne, hx3_40, hx2Ne, hx5_2264, hx4Ne⟩ := checkedErrorCode_none_spec hValid
  have hx1Ne : s.regs.X1.toBitVec ≠ 0#64 := by rw [hx1_40]; decide
  have hx3Ne : s.regs.X3.toBitVec ≠ 0#64 := by rw [hx3_40]; decide
  have hx5Ne : s.regs.X5.toBitVec ≠ 0#64 := by rw [hx5_2264]; decide
  obtain ⟨hstk, hRcBuf, hFrBuf, hPkBuf, hMsgBuf, hSigBuf⟩ := id hpre
  dsimp only [xmssStackSize, stackBottom] at hstk hRcBuf hFrBuf hPkBuf hMsgBuf hSigBuf
  set sb := stackBelow s 3456
  set frm := stackBelow s 48
  have hspAl : s.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp3456 : 3456 ≤ s.regs.SP.toNat := hstk.2.1
  have hspLt : s.regs.SP.toNat < 2 ^ 64 := s.regs.SP.toNat_lt
  have hsbN : sb.toNat = s.regs.SP.toNat - 3456 := by
    have := sub_toNat (a := s.regs.SP.toBitVec) (n := 3456) (by simpa [UInt64.toNat_toBitVec] using hsp3456)
    simpa [sb, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 3408 := by
    have := sub_toNat (a := s.regs.SP.toBitVec) (n := 48) (by simpa [UInt64.toNat_toBitVec] using (show 48 ≤ s.regs.SP.toNat by omega))
    have : frm.toNat = s.regs.SP.toNat - 48 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 3456 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 48 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap : ∀ d, Kept s.dmem d → Mapped d frm 48 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (3408 + i) (by omega))
    change (d.get? (sb + BitVec.ofNat 64 (3408 + i))).isSome = true at this
    rw [show sb + BitVec.ofNat 64 (3408 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
    exact this
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  rw [hp.label XmssVerify.entry_at, show XmssVerify.entryOffset = 0 from rfl, Nat.add_zero]
  -- b0..b8: all 9 checks pass
  refine exec_at (infix_of XmssVerify.b0_in_code (by decide) hp) xv_b0 (Env.wf_nil _) rfl (match_nil _) fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg, beq_false_of_ne hx1Ne, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of XmssVerify.b1_in_code (by decide) hp) xv_b1 (Env.wf_nil _)
    (by rw [hpc0, Nat.add_assoc, show XmssVerify.b0Offset + XmssVerify.b0.length = XmssVerify.b1Offset by decide])
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
  have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
  simp only [PcOk] at hpc1; sym_simp at hpc1
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = s.regs.X0 from hregs0 .X0,
    beq_false_of_ne hx0Ne, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of XmssVerify.b2_in_code (by decide) hp) xv_b2 (Env.wf_nil _)
    (by rw [hpc1, Nat.add_assoc, XmssVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
  have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
  have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
  simp only [PcOk] at hpc2; sym_simp at hpc2
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = s.regs.X1 from hregs1 .X1,
    hx1_40, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of XmssVerify.b3_in_code (by decide) hp) xv_b3 (Env.wf_nil _)
    (by rw [hpc2, Nat.add_assoc, XmssVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
  have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
  have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
  simp only [PcOk] at hpc3; sym_simp at hpc3
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X3 = s.regs.X3 from hregs2 .X3,
    beq_false_of_ne hx3Ne, Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (infix_of XmssVerify.b4_in_code (by decide) hp) xv_b4 (Env.wf_nil _)
    (by rw [hpc3, Nat.add_assoc, XmssVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
  have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
  have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
  simp only [PcOk] at hpc4; sym_simp at hpc4
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X2 = s.regs.X2 from hregs3 .X2,
    beq_false_of_ne hx2Ne, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (infix_of XmssVerify.b5_in_code (by decide) hp) xv_b5 (Env.wf_nil _)
    (by rw [hpc4, Nat.add_assoc, XmssVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
  have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
  have hd5 := hd5'.trans hd4; have hsp5 := hsp5'.trans hsp4; have hregs5 := fun r => (hregs5' r).trans (hregs4 r)
  simp only [PcOk] at hpc5; sym_simp at hpc5
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X3 = s.regs.X3 from hregs4 .X3,
    hx3_40, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
  refine exec_at (infix_of XmssVerify.b6_in_code (by decide) hp) xv_b6 (Env.wf_nil _)
    (by rw [hpc5, Nat.add_assoc, XmssVerify.b5_next]) (match_nil _) fun st6 hm6 hpc6 => ?_
  have ⟨hd6', hsp6', hregs6'⟩ := hkeepAll hm6 (fun r => by cases r <;> rfl) rfl rfl
  have hd6 := hd6'.trans hd5; have hsp6 := hsp6'.trans hsp5; have hregs6 := fun r => (hregs6' r).trans (hregs5 r)
  simp only [PcOk] at hpc6; sym_simp at hpc6
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st5.data.regs.X5 = s.regs.X5 from hregs5 .X5,
    beq_false_of_ne hx5Ne, Bool.false_eq_true, ↓reduceIte] at hpc6
  refine exec_at (infix_of XmssVerify.b7_in_code (by decide) hp) xv_b7 (Env.wf_nil _)
    (by rw [hpc6, Nat.add_assoc, XmssVerify.b6_next]) (match_nil _) fun st7 hm7 hpc7 => ?_
  have ⟨hd7', hsp7', hregs7'⟩ := hkeepAll hm7 (fun r => by cases r <;> rfl) rfl rfl
  have hd7 := hd7'.trans hd6; have hsp7 := hsp7'.trans hsp6; have hregs7 := fun r => (hregs7' r).trans (hregs6 r)
  simp only [PcOk] at hpc7; sym_simp at hpc7
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st6.data.regs.X4 = s.regs.X4 from hregs6 .X4,
    beq_false_of_ne hx4Ne, Bool.false_eq_true, ↓reduceIte] at hpc7
  refine exec_at (infix_of XmssVerify.b8_in_code (by decide) hp) xv_b8 (Env.wf_nil _)
    (by rw [hpc7, Nat.add_assoc, XmssVerify.b7_next]) (match_nil _) fun st8 hm8 hpc8 => ?_
  have ⟨hd8', hsp8', hregs8'⟩ := hkeepAll hm8 (fun r => by cases r <;> rfl) rfl rfl
  have hd8 := hd8'.trans hd7; have hsp8 := hsp8'.trans hsp7; have hregs8 := fun r => (hregs8' r).trans (hregs7 r)
  simp only [PcOk] at hpc8; sym_simp at hpc8
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st7.data.regs.X5 = s.regs.X5 from hregs7 .X5,
    hx5_2264, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc8
  -- b9: `sub sp, sp, #48; str x30, [sp, #32]; mov x1, x0; add x0, sp, #8; mov x3, x4; bl verify_bytes`
  let env9 := Env.ofMachine st8.data [(frm, 48)]
  have hwf9 : env9.WF := Env.wf_of
    ⟨⟨fun j hj => by rw [show env9.mem0 = st8.data.dmem from rfl, hd8]; exact hfrmMap s.dmem (fun _ h => h) j hj, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm9 : Match env9 sB9 st8.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (by change st8.data.regs.SP.toBitVec = frm + BitVec.ofInt 64 48
        rw [hsp8, show BitVec.ofInt 64 48 = 48#64 from rfl]
        apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := frm) (by omega)]; simp [hfrmN, hsbN]; omega)
    trivial trivial trivial trivial
  refine exec_at (infix_of XmssVerify.b9_in_code (by decide) hp) xv_b9 hwf9
    (by rw [hpc8, Nat.add_assoc, XmssVerify.b8_next]) hm9 fun st9 hm9' hpc9 => ?_
  have hke9 : Kept s.dmem st9.data.dmem := fun p hp' => hm9'.kept hwf9 p (by rw [show env9.mem0 = st8.data.dmem from rfl, hd8]; exact hp')
  have hsp9 : st9.data.regs.SP.toBitVec = frm := hm9'.sp.trans (BitVec.add_zero _)
  have hsame9_s : SameOutside s.dmem st9.data.dmem (InRange (frm + 32#64) 8) := fun p hp' => by
    rw [← hd8]
    by_cases hIn : InRange frm 48 p
    · rw [inRange_iff hfrmNw] at hIn
      obtain ⟨j, hj, rfl⟩ : ∃ j < 48, p = frm + BitVec.ofNat 64 j :=
        ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
      have hne : j < 32 ∨ 40 ≤ j := by
        by_contra hc; push Not at hc
        exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
      exact mem_of_miss hm9' (r := 0) (i := j) rfl hj (by solve_fw_miss)
    · exact same_region hm9' hwf9 (r := 0) rfl (by decide) p hIn
  have hx30_w9 : WordAt st9.data.dmem (frm + 32#64) s.regs.X30.toBitVec := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, mem_of_hit hm9' (r := 0) (i := 32 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
    simp only [Sym.eval, List.getElem_map, List.getElem_range]
    change some (byteOf (st8.data.regs.getXReg .X30).toBitVec j) = _
    rw [congrArg UInt64.toBitVec (hregs8 .X30)]; rfl
  have hx0_9 : st9.data.regs.X0.toBitVec = frm + 8#64 := by
    change (st9.data.regs.getXReg .X0).toBitVec = _; rw [hm9'.regs .X0 _ rfl]; rfl
  have hx1_9 : st9.data.regs.X1.toBitVec = s.regs.X0.toBitVec := by
    change (st9.data.regs.getXReg .X1).toBitVec = _; rw [hm9'.regs .X1 _ rfl]
    exact congrArg UInt64.toBitVec (hregs8 .X0)
  have hx2_9 : st9.data.regs.X2.toBitVec = s.regs.X2.toBitVec := by
    change (st9.data.regs.getXReg .X2).toBitVec = _
    exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X2) hm9 hm9' rfl rfl)).trans (congrArg UInt64.toBitVec (hregs8 .X2))
  have hx3_9 : st9.data.regs.X3.toBitVec = s.regs.X4.toBitVec := by
    change (st9.data.regs.getXReg .X3).toBitVec = _; rw [hm9'.regs .X3 _ rfl]
    exact congrArg UInt64.toBitVec (hregs8 .X4)
  have hcal9 : ∀ r, calleeSaved r = true → st9.data.regs.getXReg r = s.regs.getXReg r := fun r hr => by
    refine (?_: st9.data.regs.getXReg r = st8.data.regs.getXReg r).trans (hregs8 r)
    cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq hm9 hm9' rfl rfl
  -- Establish `VerifyBytesPre` for `st9.data`
  have hsb9 : stackBelow st9.data verifyBytesStack = sb := by
    apply BitVec.eq_of_toNat_eq; unfold stackBelow
    rw [hsp9, sub_toNat (show verifyBytesStack ≤ frm.toNat by change 3408 ≤ frm.toNat; omega),
      hsbN, show verifyBytesStack = 3408 from rfl]; omega
  have hbufLift : ∀ {addr : BitVec 64} {bs : List UInt8},
      ReadOnlyBuf s.dmem addr bs s 3456 →
      BytesAt st9.data.dmem addr bs ∧ NoWrap addr bs.length ∧
      Apart addr bs.length (stackBelow st9.data verifyBytesStack) verifyBytesStack ∧
      Apart addr bs.length (frm + 8#64) 8 := fun {addr bs} ⟨hB, hNw, hAp⟩ => by
    have hNw' : addr.toNat + bs.length ≤ 2 ^ 64 := hNw
    unfold Apart at hAp
    have hAp' : addr.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + 3456 ≤ addr.toNat := hAp
    refine ⟨fun j hj => ?_, hNw, ?_, ?_⟩
    · rw [hsame9_s _ (by
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)]
      exact hB j hj
    · rw [hsb9]; unfold Apart; change addr.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + 3408 ≤ addr.toNat; omega
    · unfold Apart; rw [add_toNat (by omega)]; omega
  have hRc9 := hbufLift hRcBuf; rw [roundConstsBytes_eq] at hRc9
  have hFr9 := hbufLift hFrBuf; rw [framedContextBytes_eq] at hFr9
  have hPk9 := hbufLift hPkBuf
  have hMsg9 := hbufLift hMsgBuf
  have hSig9 := hbufLift hSigBuf
  have hvbPre : VerifyBytesPre pkBytes.toList msgBytes.toList sigBytes.toList st9.data := by
    unfold VerifyBytesPre; rw [hx0_9, hx1_9, hx2_9, hx3_9]
    have hrcL : rcBytes.length = 192 := by rw [← roundConstsBytes_eq]; decide +kernel
    have hfrL : Xmss.frame.length = 20 := by rw [← framedContextBytes_eq]; decide
    have hpkL : pkBytes.toList.length = 40 := by simp [pkSize]
    have hmsgL : msgBytes.toList.length = 40 := by simp [msgSize]
    have hsigL : sigBytes.toList.length = 2264 := by simp [sigSize]
    rw [hrcL] at hRc9; rw [hfrL] at hFr9; rw [hpkL] at hPk9; rw [hmsgL] at hMsg9; rw [hsigL] at hSig9
    refine ⟨hpkL, hmsgL, hsigL,
      ⟨by change st9.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp9]; exact hfrmAl,
       by change 3408 ≤ st9.data.regs.SP.toBitVec.toNat; rw [hsp9]; omega,
       fun j hj => by
         change (st9.data.dmem.get? (stackBelow st9.data verifyBytesStack + BitVec.ofNat 64 j)).isSome = true
         rw [hsb9]; exact hke9 _ (hstk.2.2 j (by change j < 3408 at hj; omega))⟩,
      ⟨hRc9.1, hRc9.2.1, hRc9.2.2.1, hRc9.2.2.2⟩,
      ⟨hFr9.1, hFr9.2.1, hFr9.2.2.1, hFr9.2.2.2⟩,
      fun j hj => by rw [addr_add]; exact hke9 _ (hfrmMap s.dmem (fun _ h => h) (8 + j) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hsb9]; unfold Apart; rw [add_toNat (by omega)]; change frm.toNat + 8 + 8 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ frm.toNat + 8; omega,
      hPk9.1, hPk9.2.1, hPk9.2.2.1, hPk9.2.2.2,
      hMsg9.1, hMsg9.2.1, hMsg9.2.2.1, hMsg9.2.2.2,
      hSig9.1, hSig9.2.1, hSig9.2.2.1, hSig9.2.2.2⟩
  refine call_then hpc9 hvb hvbPre fun st10 hpc10a ⟨hdisc, hsame10_9, hsav10⟩ => ?_
  rw [hx0_9] at hdisc hsame10_9; rw [hsb9] at hsame10_9
  have hke10 : Kept s.dmem st10.data.dmem := fun p hp' => hsav10.2.2 p (hke9 p hp')
  have hsp10 : st10.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav10.2.1).trans hsp9
  have hpc10 : st10.pc = Host.addrOf (k + XmssVerify.b10Offset) := by
    rw [hpc10a, Nat.add_assoc, XmssVerify.b9_next]
  have hsbNw3408 : NoWrap sb verifyBytesStack := by unfold NoWrap; change sb.toNat + 3408 ≤ 2 ^ 64; omega
  have hsame10_s : SameOutside s.dmem st10.data.dmem (InRange sb 3456) := fun p hp' => by
    rw [hsame10_9 p (by rintro (h8 | h3408)
                        · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h8
                                        rw [inRange_iff hsbNw]; omega)
                        · exact hp' (by rw [inRange_iff hsbNw3408] at h3408; change sb.toNat ≤ p.toNat ∧ p.toNat < sb.toNat + 3408 at h3408
                                        rw [inRange_iff hsbNw]; omega)),
        hsame9_s p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                     rw [inRange_iff hsbNw]; omega))]
  -- b10: `ldrb w8, [sp, #8]; ldr x30, [sp, #32]; cmp w8, #255; cset w0, ne; add sp, sp, #48; ret`
  let env10 := Env.ofMachine st10.data [(frm, 48)]
  have hwf10 : env10.WF := Env.wf_of ⟨⟨hfrmMap st10.data.dmem hke10, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm10 : Match env10 sB10 st10.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp10.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hlX30 : env10.load 0 32 8 = s.regs.X30.toBitVec := by
    have hw : WordAt env10.mem0 (frm + 32#64) s.regs.X30.toBitVec := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      change st10.data.dmem.get? _ = _
      rw [hsame10_9 _ (by
        rintro (h8 | h3408)
        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), addr_add, add_toNat (by omega), add_toNat (by omega)] at h8; omega
        · rw [inRange_iff hsbNw3408, addr_add, add_toNat (by omega)] at h3408
          change sb.toNat ≤ frm.toNat + (32 + j) ∧ frm.toNat + (32 + j) < sb.toNat + 3408 at h3408; omega)]
      exact hx30_w9 j (by simp [hj])
    exact load_of_wordAt (r := 0) hw
  have hlDisc : env10.load 0 8 1 = BitVec.ofNat 64 (if xmssVerifyBytes pkBytes.toList msgBytes.toList sigBytes.toList then 0xff else 6) := by
    rw [load1_eq env10 rfl]
    change BitVec.ofNat 64 ((st10.data.dmem.get? (frm + 8#64)).getD 0).toNat = _
    rw [hdisc, Option.getD_some]; split_ifs <;> rfl
  refine exec_at (infix_of XmssVerify.b10_in_code (by decide) hp) xv_b10 hwf10 hpc10 hm10
    fun st' hm10' hpc' => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have hx30' : st'.data.regs.X30 = s.regs.X30 :=
      UInt64.toBitVec_inj.mp ((hm10'.regs .X30 _ rfl).trans hlX30)
    simp only [PcOk] at hpc'; rw [hpc', retOf, retOf, hx30']
  · have hEq : xmssVerifyBytes pkBytes.toList msgBytes.toList sigBytes.toList =
        LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ :=
      xmssVerifyBytes_eq_verify pkBytes msgBytes sigBytes
    apply UInt64.eq_of_toBitVec_eq
    change (st'.data.regs.getXReg .X0).toBitVec = _; rw [hm10'.regs .X0 _ rfl]
    simp only [Sym.eval, SBool.eval, hlDisc, hEq]
    cases LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ <;> decide
  · rw [hm10'.dmem_eq hwf10 rfl]; exact hsame10_s
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      refine (?_: st'.data.regs.getXReg r = st10.data.regs.getXReg r).trans ((hsav10.1 r hr).trans (hcal9 r hr))
      cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq hm10 hm10' rfl rfl
    · apply UInt64.eq_of_toBitVec_eq
      rw [hm10'.sp]; change frm + BitVec.ofInt 64 48 = s.regs.SP.toBitVec
      rw [show BitVec.ofInt 64 48 = 48#64 from rfl]
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := frm) (by omega)]
      simp [hfrmN, hsbN]; omega
    · rw [hm10'.dmem_eq hwf10 rfl]; exact hke10

private theorem verifyPre_restrict [Labels]
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (s : MachineData)
    (hpre : VerifyPre xmssStackSize
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes s) :
    let regs := verifyRegions xmssStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec) s
    VerifyPre xmssStackSize
      (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) (·.regs.X4.toBitVec)
      pkBytes msgBytes sigBytes { s with dmem := restrictMemory s.dmem regs } := by
  intro regs
  obtain ⟨hstk, hRc, hFr, hPk, hMsg, hSig⟩ := id hpre
  have hsub : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ regs →
      ∀ j < n, (restrictMemory s.dmem regs).get? (a + BitVec.ofNat 64 j) = s.dmem.get? (a + BitVec.ofNat 64 j) :=
    fun hmem _ hj => restrictMemory_inside s.dmem hmem hj
  refine ⟨⟨hstk.1, hstk.2.1, fun j hj => ?_⟩,
    ⟨fun j hj => ?_, hRc.2.1, hRc.2.2⟩,
    ⟨fun j hj => ?_, hFr.2.1, hFr.2.2⟩,
    ⟨fun j hj => ?_, hPk.2.1, hPk.2.2⟩,
    ⟨fun j hj => ?_, hMsg.2.1, hMsg.2.2⟩,
    ⟨fun j hj => ?_, hSig.2.1, hSig.2.2⟩⟩
  · change ((restrictMemory s.dmem regs).get? (stackBottom s xmssStackSize + BitVec.ofNat 64 j)).isSome = true
    rw [hsub (by simp [regs, verifyRegions]) j hj]; exact hstk.2.2 j hj
  · rw [hsub (by simp [regs, verifyRegions]) j hj]; exact hRc.1 j hj
  · rw [hsub (by simp [regs, verifyRegions]) j hj]; exact hFr.1 j hj
  · rw [hsub (n := pkSize) (by simp [regs, verifyRegions]) j (by simpa using hj)]; exact hPk.1 j hj
  · rw [hsub (n := msgSize) (by simp [regs, verifyRegions]) j (by simpa using hj)]; exact hMsg.1 j hj
  · rw [hsub (n := sigSize) (by simp [regs, verifyRegions]) j (by simpa using hj)]; exact hSig.1 j hj

/-- **Memory-confined valid-argument verification of AArch64 `xmss_verify`.** -/
theorem verify_valid_confined : VerifyValidConfined := by
  intro host hCore pkBytes msgBytes sigBytes initState hValid hpre
  exact ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut,
    verify_valid_correct hCore pkBytes msgBytes sigBytes _ hValid
      (verifyPre_restrict pkBytes msgBytes sigBytes initState hpre)⟩

end

end EthXmss.Proofs.Arm.XmssVerify

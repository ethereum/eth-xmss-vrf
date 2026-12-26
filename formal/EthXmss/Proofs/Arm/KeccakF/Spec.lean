module

public import EthXmss.Proofs.Arm.KeccakF.RoundLanes
public import EthXmss.Proofs.Model.Arm.KeccakF.Round

/-!
# AArch64 `keccak_f` meets its contract (`keccakF_spec`) for leanXMSS
-/

namespace EthXmss.Proofs.Arm.KeccakF

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Semantics EthXmss.Parameters EthXmss.Asm.Arm.Xmss

public section

private theorem b1a_in_code : b1a.IsInfixAt KeccakF.code KeccakF.b1Offset := by
  have h : b1a ++ b1b = KeccakF.b1 := List.take_append_drop _ _
  have hinf := KeccakF.b1_in_code
  rw [← h] at hinf
  exact (List.IsInfixAt.append hinf).1

private theorem b1b_in_code : b1b.IsInfixAt KeccakF.code (KeccakF.b1Offset + b1a.length) := by
  have h : b1a ++ b1b = KeccakF.b1 := List.take_append_drop _ _
  have hinf := KeccakF.b1_in_code
  rw [← h] at hinf
  exact (List.IsInfixAt.append hinf).2

private theorem b1b_end : KeccakF.b1Offset + b1a.length + b1b.length = KeccakF.b2Offset := by
  decide

variable [Host]

private theorem infix_of {b : List Directive} {k j : Nat}
    (hb : b.IsInfixAt KeccakF.code j) (hne : b ≠ []) (hp : Placed KeccakF.code k) :
    b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

private theorem prologue_step {k : Nat} {m0 : MachineData}
    (hp : Placed KeccakF.code k) (hpre : XmssKeccakFPre m0) :
    Eventually (step1 Host.exe)
      (fun st => At m0 0 st.data ∧ st.pc = Host.addrOf (k + KeccakF.b1Offset))
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hstk, -, hmapA, hnwA, hapA, -⟩ := id hpre
  let b := xmssFrame m0
  have hnwF : NoWrap b 192 := frame_noWrap hstk
  let env := Env.ofMachine m0 [(b, 192), (m0.regs.X0.toBitVec, 200)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hstk.2.2, hnwF⟩, ⟨hmapA, hnwA⟩, trivial⟩ (List.pairwise_pair.mpr hapA.symm)
  have hm : Match env startPro m0 :=
    match_ofMachine ⟨rfl, fun _ => frame_aligned hstk, rfl, fun h => absurd h (by decide), trivial⟩
      (show m0.regs.SP.toBitVec = b + BitVec.ofInt 64 192 from (BitVec.sub_add_cancel _ _).symm)
      ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of KeccakF.b0_in_code (by decide) hp) prologue hwf
    rfl hm fun st hm' hpc => .done _ ⟨?_, ?_⟩
  · have hb : env.regions[0]? = some (b, 192) := rfl
    have hl : ∀ {off : Nat} (j : Nat), off = 8 * j → j < 25 →
        env.load 1 off 8 = (Keccak.lane (stAfter m0 0) j).toBitVec :=
      fun j hoff hj => load_lane' hoff hj
    refine ⟨(hm'.sp).trans (BitVec.add_zero _), hm'.regs .X8 _ rfl, ?_, ?_, ?_, ?_, hm'.kept hwf⟩
    · simp only [AllOf, laneRegs]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      all_goals exact (hm'.regs _ _ rfl).trans (by sym_simp; exact hl _ rfl (by decide))
    · simp only [AllOf, laneSlots]
      refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
      all_goals exact wordAt_of_eq (wordAt_write hm' hb (by decide) rfl) (by sym_simp; exact hl _ rfl (by decide))
    · simp only [AllOf, savedSlots]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · exact wordAt_of_eq (wordAt_write hm' hb (by decide) rfl) (by sym_simp; simp [Env.base]; rfl)
      all_goals exact wordAt_of_eq (wordAt_write hm' hb (by decide) rfl) rfl
    · exact same_region hm' hwf hb (by decide)
  · simp only [PcOk] at hpc
    rw [hpc, Nat.add_assoc, show KeccakF.b0Offset + KeccakF.b0.length = KeccakF.b1Offset by decide]

private theorem round_step {k i : Nat} {m0 m : MachineData}
    (hp : Placed KeccakF.code k) (hpre : XmssKeccakFPre m0) (hi : i < 24) (hA : At m0 i m) :
    Eventually (step1 Host.exe)
      (fun st => At m0 (i + 1) st.data ∧
        st.pc = if i + 1 = 24 then Host.addrOf (k + KeccakF.b2Offset) else Host.addrOf (k + KeccakF.b1Offset))
      ⟨m, Host.addrOf (k + KeccakF.b1Offset)⟩ := by
  obtain ⟨hstk, ⟨hrcB, hrcNw, hrcAp⟩, -, -, -, -⟩ := id hpre
  let b := xmssFrame m0
  have hnwF : NoWrap b 192 := frame_noWrap hstk
  -- Half 1: b1a (Theta)
  let env1 := Env.ofMachine m [(b, 192)] (fun _ => BitVec.ofNat 64 (8 * i))
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun j hj => hA.kept _ (hstk.2.2 j hj), hnwF⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 startTheta m :=
    match_ofMachine ⟨rfl, fun _ => frame_aligned hstk, trivial⟩ (hA.sp.trans (BitVec.add_zero _).symm)
      ⟨hA.ctr, trivial⟩ trivial
      ⟨by change (BitVec.ofNat 64 (8 * i)).toNat < 185; rw [BitVec.toNat_ofNat]; omega, trivial⟩
      trivial
  refine exec_at (infix_of b1a_in_code (by decide) hp) thetaBody hwf1 rfl hm1 fun st1 hm1' hpc1 => ?_
  have hb1 : env1.regions[0]? = some (b, 192) := rfl
  have hloads1 : AllOf (fun p : Nat × Nat =>
      env1.load 0 p.1 8 = (Keccak.lane (stAfter m0 i) p.2).toBitVec) laneSlots :=
    allOf_imp (fun _ _ hw => load_of_wordAt (r := 0) hw) hA.slots
  obtain ⟨hmidR, hmidRot, hmidS⟩ := theta_lanes thetaBody hm1' hb1 hA.regs hloads1
  have hsaved1 : AllOf (fun p : Nat × XReg =>
      WordAt st1.data.dmem (b + BitVec.ofNat 64 p.1) (m0.regs.getXReg p.2).toBitVec) savedSlots := by
    have hAs := hA.saved
    simp only [AllOf, savedSlots] at hAs ⊢
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := hAs
    refine ⟨wordAt_keep hm1' hb1 (by decide) rfl s0, wordAt_keep hm1' hb1 (by decide) rfl s1,
      wordAt_keep hm1' hb1 (by decide) rfl s2, wordAt_keep hm1' hb1 (by decide) rfl s3,
      wordAt_keep hm1' hb1 (by decide) rfl s4, wordAt_keep hm1' hb1 (by decide) rfl s5,
      wordAt_keep hm1' hb1 (by decide) rfl s6, wordAt_keep hm1' hb1 (by decide) rfl s7,
      wordAt_keep hm1' hb1 (by decide) rfl s8, wordAt_keep hm1' hb1 (by decide) rfl s9,
      wordAt_keep hm1' hb1 (by decide) rfl s10, wordAt_keep hm1' hb1 (by decide) rfl s11,
      wordAt_keep hm1' hb1 (by decide) rfl s12, trivial⟩
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange b xmssKeccakFStack) := fun p hp' =>
    (same_region hm1' hwf1 hb1 (by decide) p hp').trans (hA.same p hp')
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hm1'.kept hwf1 p (hA.kept p hp')
  have hsp1 : st1.data.regs.SP.toBitVec = b := (hm1'.sp).trans (BitVec.add_zero _)
  have hctr1 : (st1.data.regs.getXReg .X10).toBitVec = BitVec.ofNat 64 (8 * i) := hm1'.regs .X10 _ rfl
  have hpc1' : st1.pc = Host.addrOf (k + (KeccakF.b1Offset + b1a.length)) := by
    simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]
  -- Half 2: b1b (Rho + Pi + Chi + Iota)
  have hrcLen : rcBytes.length = 192 := by
    rw [show rcBytes = Native.Keccak.wordsBytes keccakRC from rfl, Native.Keccak.Proof.length_wordsBytes]; rfl
  have hrc1 : BytesAt st1.data.dmem xmssRcAddr rcBytes := fun j hj => by
    have hrcAp' : xmssRcAddr.toNat + 192 ≤ b.toNat ∨ b.toNat + 192 ≤ xmssRcAddr.toNat := hrcAp
    rw [hsame1 _ (by
      unfold NoWrap at hrcNw hnwF; dsimp only [xmssKeccakFStack]
      rw [inRange_iff hnwF, toNat_add_ofNat _ _ (by omega)]; omega)]
    exact hrcB j hj
  let env2 := Env.ofMachine st1.data [(b, 192), (xmssRcAddr, 192)] (fun _ => BitVec.ofNat 64 (8 * i))
  have hwf2 : env2.WF := Env.wf_of
    ⟨⟨fun j hj => hke1 _ (hstk.2.2 j hj), hnwF⟩,
     ⟨fun j hj => by show (st1.data.dmem.get? _).isSome = true; rw [hrc1 j (by omega)]; rfl, hrcNw⟩, trivial⟩
    (List.pairwise_pair.mpr hrcAp.symm)
  have hm2 : Match env2 startRest st1.data :=
    match_ofMachine ⟨rfl, fun _ => frame_aligned hstk, rfl, fun h => absurd h (by decide), trivial⟩
      (hsp1.trans (BitVec.add_zero _).symm) ⟨hctr1, trivial⟩ ⟨rfl, trivial⟩
      ⟨by change (BitVec.ofNat 64 (8 * i)).toNat < 185; rw [BitVec.toNat_ofNat]; omega, trivial⟩
      trivial
  refine exec_at (infix_of b1b_in_code (by decide) hp) restBody hwf2 hpc1' hm2 fun st2 hm2' hpc2 => .done _ ⟨?_, ?_⟩
  · have hb2 : env2.regions[0]? = some (b, 192) := rfl
    have hloads2 : AllOf (fun p : Nat × Nat =>
        env2.load 0 p.1 8 = (tC (Keccak.lane (stAfter m0 i)) (par (stAfter m0 i)) p.2).toBitVec) midSlots :=
      allOf_imp (fun _ _ hw => load_of_wordAt (r := 0) hw) hmidS
    have hrcVal : env2.load 1 (0 + (BitVec.ofInt 64
        ((env2.vars 0).apply_mem_extend { type := .UXTX, amount := .E0 })).toNat) 8 =
        (keccakRC.getD i 0).toBitVec := by
      rw [show env2.vars 0 = BitVec.ofNat 64 (8 * i) from rfl, rc_offset i hi]
      exact load_rc hrc1 hi
    obtain ⟨hregs2, hslots2⟩ := rest_lanes restBody hm2' hb2 hmidR hmidRot hloads2 hrcVal
    have hroundEq : ∀ j < 25,
        roundCL (Keccak.lane (stAfter m0 i)) (par (stAfter m0 i)) (keccakRC.getD i 0) j =
        Keccak.lane (stAfter m0 (i + 1)) j := fun j hj => by
      rw [stAfter_succ m0 hi, ← lane_round (hj := hj)]
    have hsaved2 : AllOf (fun p : Nat × XReg =>
        WordAt st2.data.dmem (b + BitVec.ofNat 64 p.1) (m0.regs.getXReg p.2).toBitVec) savedSlots := by
      simp only [AllOf, savedSlots] at hsaved1 ⊢
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, -⟩ := hsaved1
      refine ⟨wordAt_keep hm2' hb2 (by decide) rfl s0, wordAt_keep hm2' hb2 (by decide) rfl s1,
        wordAt_keep hm2' hb2 (by decide) rfl s2, wordAt_keep hm2' hb2 (by decide) rfl s3,
        wordAt_keep hm2' hb2 (by decide) rfl s4, wordAt_keep hm2' hb2 (by decide) rfl s5,
        wordAt_keep hm2' hb2 (by decide) rfl s6, wordAt_keep hm2' hb2 (by decide) rfl s7,
        wordAt_keep hm2' hb2 (by decide) rfl s8, wordAt_keep hm2' hb2 (by decide) rfl s9,
        wordAt_keep hm2' hb2 (by decide) rfl s10, wordAt_keep hm2' hb2 (by decide) rfl s11,
        wordAt_keep hm2' hb2 (by decide) rfl s12, trivial⟩
    refine ⟨(hm2'.sp).trans (BitVec.add_zero _), ?_, ?_, ?_, hsaved2, ?_,
      fun p hp' => hm2'.kept hwf2 p (hke1 p hp')⟩
    · rw [hm2'.regs .X8 _ rfl]; sym_simp
      rw [show env2.vars 0 = BitVec.ofNat 64 (8 * i) from rfl,
          show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat,
          show 8 * i + 8 = 8 * (i + 1) by omega]
    · have hl : ∀ p ∈ laneRegs, p.2 < 25 := by decide
      exact allOf_imp (fun p hp' heq => by rw [heq, hroundEq p.2 (hl p hp')]) hregs2
    · have hs : ∀ p ∈ laneSlots, p.2 < 25 := by decide
      exact allOf_imp (fun p hp' hw => wordAt_of_eq hw (congrArg UInt64.toBitVec (hroundEq p.2 (hs p hp')))) hslots2
    · exact fun p hp' => (same_region hm2' hwf2 hb2 (by decide) p hp').trans (hsame1 p hp')
  · simp only [PcOk] at hpc2; sym_simp at hpc2
    rw [show env2.vars 0 = BitVec.ofNat 64 (8 * i) from rfl] at hpc2
    have hcmp : ((BitVec.ofNat 64 (8 * i) + 8#64) == 192#64) = decide (i + 1 = 24) := by
      by_cases h24 : i + 1 = 24
      · simp only [h24, decide_true, beq_iff_eq]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · simp only [h24, decide_false, beq_eq_false_iff_ne]
        intro heq; have hn := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
    rw [hcmp] at hpc2
    by_cases h24 : i + 1 = 24
    · simp only [h24, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2 ⊢
      rw [hpc2, Nat.add_assoc, b1b_end]
    · simp only [h24, decide_false, Bool.not_false, ↓reduceIte] at hpc2 ⊢
      exact hpc2.trans (hp.label KeccakF.label_1_at)

private theorem epilogue_step {k : Nat} {m0 m : MachineData}
    (hp : Placed KeccakF.code k) (hpre : XmssKeccakFPre m0) (hA : At m0 24 m) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ XmssKeccakFPost m0 st.data)
      ⟨m, Host.addrOf (k + KeccakF.b2Offset)⟩ := by
  obtain ⟨hstk, -, hmapA, hnwA, hapA, -⟩ := id hpre
  let b := xmssFrame m0
  have hnwF : NoWrap b 192 := frame_noWrap hstk
  let env := Env.ofMachine m [(b, 192), (m0.regs.X0.toBitVec, 200)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => hA.kept _ (hstk.2.2 j hj), hnwF⟩,
     ⟨fun j hj => hA.kept _ (hmapA j hj), hnwA⟩, trivial⟩
    (List.pairwise_pair.mpr hapA.symm)
  have hb0 : env.regions[0]? = some (b, 192) := rfl
  have hb1 : env.regions[1]? = some (m0.regs.X0.toBitVec, 200) := rfl
  have hsaved := hA.saved
  simp only [AllOf, savedSlots] at hsaved
  obtain ⟨sx0, sx29, sx30, sx28, sx27, sx26, sx25, sx24, sx23, sx22, sx21, sx20, sx19, -⟩ := hsaved
  have hm : Match env startEpi m :=
    match_ofMachine ⟨rfl, fun _ => frame_aligned hstk, rfl, fun h => absurd h (by decide), trivial⟩
      (by rw [hA.sp]; simp [Sym.eval, Env.base]; rfl) trivial trivial trivial
      ⟨by show env.load 0 0 8 = _; rw [load_of_wordAt (r := 0) sx0]; simp [Env.base]; rfl, trivial⟩
  have hr := hA.regs; have hs := hA.slots
  simp only [AllOf, laneRegs, laneSlots] at hr hs
  obtain ⟨e0, e1, e3, e4, e5, e6, e7, e10, e11, e13, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, -⟩ := hr
  obtain ⟨h2, h8, h9, h12, h14, -⟩ := hs
  have e2 : env.load 0 64 8 = (Keccak.lane (stAfter m0 24) 2).toBitVec := load_of_wordAt (r := 0) h2
  have e8 : env.load 0 80 8 = (Keccak.lane (stAfter m0 24) 8).toBitVec := load_of_wordAt (r := 0) h8
  have e9 : env.load 0 56 8 = (Keccak.lane (stAfter m0 24) 9).toBitVec := load_of_wordAt (r := 0) h9
  have e12 : env.load 0 72 8 = (Keccak.lane (stAfter m0 24) 12).toBitVec := load_of_wordAt (r := 0) h12
  have e14 : env.load 0 88 8 = (Keccak.lane (stAfter m0 24) 14).toBitVec := load_of_wordAt (r := 0) h14
  have t29 : env.load 0 96 8 = (m0.regs.getXReg .X29).toBitVec := load_of_wordAt (r := 0) sx29
  have t30 : env.load 0 104 8 = (m0.regs.getXReg .X30).toBitVec := load_of_wordAt (r := 0) sx30
  have t28 : env.load 0 112 8 = (m0.regs.getXReg .X28).toBitVec := load_of_wordAt (r := 0) sx28
  have t27 : env.load 0 120 8 = (m0.regs.getXReg .X27).toBitVec := load_of_wordAt (r := 0) sx27
  have t26 : env.load 0 128 8 = (m0.regs.getXReg .X26).toBitVec := load_of_wordAt (r := 0) sx26
  have t25 : env.load 0 136 8 = (m0.regs.getXReg .X25).toBitVec := load_of_wordAt (r := 0) sx25
  have t24 : env.load 0 144 8 = (m0.regs.getXReg .X24).toBitVec := load_of_wordAt (r := 0) sx24
  have t23 : env.load 0 152 8 = (m0.regs.getXReg .X23).toBitVec := load_of_wordAt (r := 0) sx23
  have t22 : env.load 0 160 8 = (m0.regs.getXReg .X22).toBitVec := load_of_wordAt (r := 0) sx22
  have t21 : env.load 0 168 8 = (m0.regs.getXReg .X21).toBitVec := load_of_wordAt (r := 0) sx21
  have t20 : env.load 0 176 8 = (m0.regs.getXReg .X20).toBitVec := load_of_wordAt (r := 0) sx20
  have t19 : env.load 0 184 8 = (m0.regs.getXReg .X19).toBitVec := load_of_wordAt (r := 0) sx19
  refine exec_at (infix_of KeccakF.b2_in_code (by decide) hp) epilogue hwf rfl hm
    fun st hm' hpc => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have hx30 : st.data.regs.getXReg .X30 = m0.regs.getXReg .X30 :=
      UInt64.toBitVec_inj.mp ((hm'.regs .X30 _ rfl).trans (by sym_simp; exact t30))
    simp only [PcOk] at hpc; rw [hpc, retOf, retOf, show st.data.regs.X30 = m0.regs.X30 from hx30]
  · show BytesAt st.data.dmem m0.regs.X0.toBitVec (keccakF (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X0.toBitVec 200))
    rw [keccakF, ← roundsTo_24]
    refine bytesAt_stateBytes fun j hj => ?_
    show WordAt _ _ (Keccak.lane (stAfter m0 24) j).toBitVec
    generalize stAfter m0 24 = A at *
    match j, hj with
    | 0, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e0
    | 1, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e1
    | 2, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e2
    | 3, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e3
    | 4, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e4
    | 5, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e5
    | 6, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e6
    | 7, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e7
    | 8, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e8
    | 9, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e9
    | 10, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e10
    | 11, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e11
    | 12, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e12
    | 13, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e13
    | 14, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e14
    | 15, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e15
    | 16, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e16
    | 17, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e17
    | 18, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e18
    | 19, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e19
    | 20, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e20
    | 21, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e21
    | 22, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e22
    | 23, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e23
    | 24, _ => exact wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) e24
    | _ + 25, h => exact absurd h (by omega)
  · intro p hp'
    refine (same_region2 hm' hwf hb0 hb1 (by decide) p ?_).trans (hA.same p ?_)
    · rintro (h | h); exact hp' (.inr h); exact hp' (.inl h)
    · exact fun h => hp' (.inr h)
  · refine ⟨?_, ?_, fun p hp' => hm'.kept hwf p (hA.kept p hp')⟩
    · intro r hr
      cases r <;> try exact absurd hr (by decide)
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X19 _ rfl).trans (by sym_simp; exact t19))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X20 _ rfl).trans (by sym_simp; exact t20))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X21 _ rfl).trans (by sym_simp; exact t21))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X22 _ rfl).trans (by sym_simp; exact t22))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X23 _ rfl).trans (by sym_simp; exact t23))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X24 _ rfl).trans (by sym_simp; exact t24))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X25 _ rfl).trans (by sym_simp; exact t25))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X26 _ rfl).trans (by sym_simp; exact t26))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X27 _ rfl).trans (by sym_simp; exact t27))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X28 _ rfl).trans (by sym_simp; exact t28))
      · exact UInt64.toBitVec_inj.mp ((hm'.regs .X29 _ rfl).trans (by sym_simp; exact t29))
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      show m0.regs.SP.toBitVec - BitVec.ofNat 64 192 + BitVec.ofInt 64 192 = _
      exact BitVec.sub_add_cancel _ _

/-- **AArch64 `keccak_f` meets its contract for leanXMSS.** -/
theorem keccakF_spec {k : Nat} (hp : Placed KeccakF.code k) :
    Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost := by
  intro m0 hpre
  rw [hp.label KeccakF.entry_at, show KeccakF.entryOffset = 0 from rfl, Nat.add_zero]
  refine Eventually.bind (prologue_step hp hpre) fun st₁ ⟨hA₁, hpc₁⟩ => ?_
  have hloop := Sym.loop (tr := step1 Host.exe)
    (Q := fun st => At m0 24 st.data ∧ st.pc = Host.addrOf (k + KeccakF.b2Offset))
    (fun n st => ∃ i, n = 24 - i ∧ i < 24 ∧ st.pc = Host.addrOf (k + KeccakF.b1Offset) ∧ At m0 i st.data)
    (fun n st ⟨i, hn, hi, hpc, hA⟩ => by
      obtain ⟨m, pc⟩ := st; simp only at hpc; subst hpc
      refine Eventually.mono (round_step hp hpre hi hA) fun st' ⟨hA', hpc'⟩ => ?_
      by_cases h : i + 1 = 24
      · simp only [h, ↓reduceIte] at hpc'; exact .inl ⟨h ▸ hA', hpc'⟩
      · simp only [h, ↓reduceIte] at hpc'; exact .inr ⟨24 - (i + 1), by omega, i + 1, rfl, by omega, hpc', hA'⟩)
    (n := 24) ⟨0, rfl, by decide, hpc₁, hA₁⟩
  refine Eventually.bind hloop fun st₂ ⟨hA₂, hpc₂⟩ => ?_
  obtain ⟨m, pc⟩ := st₂; simp only at hpc₂; subst hpc₂
  exact epilogue_step hp hpre hA₂

end

end EthXmss.Proofs.Arm.KeccakF

module

public import EthXmss.Proofs.X64.KeccakF.RoundLanes

/-!
# Verified x86-64 `keccak_f` for leanXMSS
-/

namespace EthXmss.Proofs.X64.KeccakF

open EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF EthXmss.Model EthXmss.Model.Keccak
open EthXmss.Semantics EthXmss.Parameters EthXmss.Asm.X64.Xmss

public section

private theorem length_rcBytes : rcBytes.length = 192 := by
  rw [show rcBytes = Native.Keccak.wordsBytes keccakRC from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  rfl

private theorem load_xmss_rc_at [Labels] {env : Env} {r i off : Nat}
    (hb : BytesAt env.mem0 xmssRcAddr rcBytes)
    (ha : env.base r + BitVec.ofNat 64 off = xmssRcAddr + BitVec.ofNat 64 (8 * i))
    (hi : i < 24) : env.load r off 8 = (keccakRC.getD i 0).toBitVec := by
  apply load_eq_of_bytes
  intro k hk
  rw [← addr_add, ha, addr_add, hb (8 * i + k) (by rw [length_rcBytes]; omega), Option.getD_some,
    getElem_eq_getD', show rcBytes = Native.Keccak.wordsBytes keccakRC from rfl,
    Native.Keccak.Proof.getD_wordsBytes, show (8 * i + k) / 8 = i by omega,
    show (8 * i + k) % 8 = k by omega]

private theorem rcAt_of_same [Labels] {m0 m : MachineData} (hpre : XmssKeccakFPre m0)
    (hsame : SameOutside m0.dmem m.dmem (InRange (frame m0) xmssKeccakFStack)) :
    BytesAt m.dmem xmssRcAddr rcBytes := by
  obtain ⟨hstk, ⟨hrc, hnw, hap⟩, -⟩ := id hpre
  intro p hp
  rw [hsame _ ?_]
  · exact hrc p hp
  have hf := frame_noWrap hstk
  rw [length_rcBytes] at hp
  rw [inRange_iff (by unfold NoWrap at hf; omega),
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)]
  unfold Apart at hap
  unfold frame
  simp only [xmssKeccakFStack] at hap ⊢
  omega

private theorem load_ret {env : Env} {m0 m : MachineData} {i : Nat}
    (hstk : StackOk m0 xmssKeccakFStack) (hA : At m0 i m)
    (hb : env.base 0 = frame m0) (hd : env.mem0 = m.dmem) :
    env.load 0 272 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
  have haddr : ∀ j, frame m0 + BitVec.ofNat 64 (272 + j) = rspOf m0 + BitVec.ofNat 64 j :=
    fun j => by rw [← addr_add, frame_add]
  have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
    have := hstk.2.2 (272 + j) (by simp only [xmssKeccakFStack]; omega)
    rw [show rspOf m0 - BitVec.ofNat 64 xmssKeccakFStack = frame m0 from rfl, haddr] at this
    revert this
    cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
  rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hb, hd, haddr, hA.same]
  have hf := frame_noWrap hstk
  have h1 := hstk.1
  have h2 := hstk.2.1
  unfold NoWrap at hf
  rw [inRange_iff (by simp only [xmssKeccakFStack] at hf ⊢; omega),
    toNat_add_ofNat _ _ (by omega), frame_toNat hstk]
  simp only [xmssKeccakFStack] at h1 ⊢
  omega

private theorem rest_next : KeccakF.b1Offset + thetaHalf.length + restHalf.length =
    KeccakF.b2Offset := by decide +kernel

variable [Host]

private theorem halves_placed {k : Nat} (hp : Placed KeccakF.code k) :
    (thetaHalf ++ restHalf).IsInfixAt Host.prog (k + KeccakF.b1Offset) := by
  rw [thetaHalf, restHalf, List.take_append_drop]
  exact KeccakF.b1_in_code.trans hp.1 (List.cons_ne_nil _ _)

private theorem prologue_step {k : Nat} (hp : Placed KeccakF.code k) {m0 : MachineData}
    (hpre : XmssKeccakFPre m0) :
    Eventually (step1 Host.exe)
      (fun st => At m0 0 st.data ∧ st.pc = Host.addrOf (k + KeccakF.b1Offset))
      ⟨m0, Host.addrOf (k + KeccakF.b0Offset)⟩ := by
  obtain ⟨hstk, -, hmap, hnw, hap⟩ := id hpre
  have hk : KeccakF.b0.IsInfixAt Host.prog (k + KeccakF.b0Offset) :=
    KeccakF.b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  let env := Env.ofMachine m0 [(frame m0, 280), (m0.regs.get64 .rdi, 200)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨hstk.2.2, frame_noWrap hstk⟩, ⟨hmap, hnw⟩, trivial⟩
      (List.pairwise_pair.mpr hap.symm)
  have hm : Match env startPro m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = _ from (frame_add m0).symm.trans rfl,
       show m0.regs.get64 .rdi = _ from (BitVec.add_zero _).symm.trans rfl, trivial⟩
      trivial trivial trivial
  have hb0 : env.regions[0]? = some (frame m0, 280) := rfl
  have hl : ∀ {off : Nat} (j : Nat), off = 8 * j → j < 25 →
      env.load 1 off 8 = (Keccak.lane (stAfter m0 0) j).toBitVec :=
    fun j hoff hj => load_lane' hoff hj
  have hl0 := hl 0 rfl (by decide); have hl1 := hl 1 rfl (by decide)
  have hl2 := hl 2 rfl (by decide); have hl3 := hl 3 rfl (by decide)
  have hl4 := hl 4 rfl (by decide); have hl5 := hl 5 rfl (by decide)
  have hl6 := hl 6 rfl (by decide); have hl7 := hl 7 rfl (by decide)
  have hl8 := hl 8 rfl (by decide); have hl9 := hl 9 rfl (by decide)
  have hl10 := hl 10 rfl (by decide); have hl11 := hl 11 rfl (by decide)
  have hl12 := hl 12 rfl (by decide); have hl13 := hl 13 rfl (by decide)
  have hl14 := hl 14 rfl (by decide); have hl15 := hl 15 rfl (by decide)
  have hl16 := hl 16 rfl (by decide); have hl17 := hl 17 rfl (by decide)
  have hl18 := hl 18 rfl (by decide); have hl19 := hl 19 rfl (by decide)
  have hl20 := hl 20 rfl (by decide); have hl21 := hl 21 rfl (by decide)
  have hl22 := hl 22 rfl (by decide); have hl23 := hl 23 rfl (by decide)
  have hl24 := hl 24 rfl (by decide)
  refine exec_then hk prologue hwf nofun hm fun st hm' hpc => .done _ ⟨?_, ?_⟩
  · refine ⟨(hm'.regs .rsp _ rfl).trans (by simp [Sym.eval, env]),
            (hm'.regs .rcx _ rfl).trans rfl, ?_, ?_, ?_, ?_,
            same_region hm' hwf hb0 (by decide) (by decide), hm'.kept hwf⟩
    · refine wordAt_of_eq (wordAt_write hm' hb0 (by decide) rfl) ?_
      exact BitVec.add_zero _
    all_goals simp only [AllOf, laneRegs, laneSlots, savedSlots]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      · refine (hm'.regs _ _ rfl).trans ?_
        sym_simp
        simp only [hl6, hl7, hl8, hl10, hl12, hl13, hl15, hl16, hl18, hl19, hl20]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      · refine wordAt_of_eq (wordAt_write hm' hb0 (by decide) rfl) ?_
        sym_simp
        simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl9, hl11, hl14, hl17, hl21, hl22, hl23, hl24]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      exact wordAt_of_eq (wordAt_write hm' hb0 (by decide) rfl) rfl
  · simp only [PcOk] at hpc
    rw [hpc, Nat.add_assoc, KeccakF.b0_next]

private theorem theta_step {k : Nat} (hp : Placed KeccakF.code k) {m0 : MachineData}
    (hpre : XmssKeccakFPre m0) {i : Nat} {m : MachineData} (hA : At m0 i m) :
    Eventually (step1 Host.exe)
      (fun st => MidAt m0 i st.data ∧ st.pc = Host.addrOf (k + (KeccakF.b1Offset + thetaHalf.length)))
      ⟨m, Host.addrOf (k + KeccakF.b1Offset)⟩ := by
  have hstk := hpre.1
  let env := Env.ofMachine m [(frame m0, 280)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun j hj => hA.kept _ (hstk.2.2 j hj), frame_noWrap hstk⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (frame m0, 280) := rfl
  have hm : Match env startTheta m :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨show rspOf m = _ from hA.rsp.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  refine exec_then (List.IsInfixAt.append (halves_placed hp)).1 thetaBody hwf nofun hm
    fun st hm' hpc => .done _ ⟨?_, ?_⟩
  · obtain ⟨hregs, hslots, hb3⟩ := theta_lanes thetaBody hm' hb0 hA.regs
      (allOf_imp (fun p _ h => load_of_wordAt (r := 0) h) hA.slots)
    refine ⟨(hm'.regs .rsp _ rfl).trans (by simp [Sym.eval, env]), ?_, ?_, hregs, hslots, hb3, ?_, ?_, ?_⟩
    · refine wordAt_of_eq (wordAt_write hm' hb0 (by decide) rfl) ?_
      exact hA.ctr
    · exact wordAt_keep hm' hb0 (by decide) rfl hA.ptr
    · have hsv := hA.saved
      simp only [AllOf, savedSlots] at hsv ⊢
      obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := hsv
      exact ⟨wordAt_keep hm' hb0 (by decide) rfl s0, wordAt_keep hm' hb0 (by decide) rfl s1,
        wordAt_keep hm' hb0 (by decide) rfl s2, wordAt_keep hm' hb0 (by decide) rfl s3,
        wordAt_keep hm' hb0 (by decide) rfl s4, wordAt_keep hm' hb0 (by decide) rfl s5, trivial⟩
    · exact fun p hp => (same_region hm' hwf hb0 (by decide) (by decide) p hp).trans (hA.same p hp)
    · exact fun p h => hm'.kept hwf p (hA.kept p h)
  · simp only [PcOk] at hpc
    rw [hpc, Nat.add_assoc]

private theorem rest_step {k : Nat} (hp : Placed KeccakF.code k) {m0 : MachineData}
    (hpre : XmssKeccakFPre m0) {i : Nat} (hi : i < 24) {m : MachineData} (hM : MidAt m0 i m) :
    Eventually (step1 Host.exe)
      (fun st => At m0 (i + 1) st.data ∧
        st.pc = if i + 1 = 24 then Host.addrOf (k + KeccakF.b2Offset)
                else Host.addrOf (k + KeccakF.b1Offset))
      ⟨m, Host.addrOf (k + (KeccakF.b1Offset + thetaHalf.length))⟩ := by
  have hstk := hpre.1
  have hrc := rcAt_of_same hpre hM.same
  have hnw := hpre.2.1.2.1
  have hap := hpre.2.1.2.2
  let rcBase := xmssRcAddr + BitVec.ofNat 64 (8 * i)
  have hbase : rcBase.toNat = xmssRcAddr.toNat + 8 * i :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  have hnw' : NoWrap rcBase 8 := by unfold NoWrap at hnw ⊢; rw [hbase]; omega
  have hap' : Apart rcBase 8 (frame m0) 280 := by
    unfold Apart at hap ⊢; rw [hbase]
    change xmssRcAddr.toNat + 192 ≤ (frame m0).toNat ∨
      (frame m0).toNat + 280 ≤ xmssRcAddr.toNat at hap
    rcases hap with h | h
    · left; omega
    · right; omega
  let env := Env.ofMachine m [(frame m0, 280), (rcBase, 8)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj => hM.kept _ (hstk.2.2 j hj), frame_noWrap hstk⟩,
      ⟨fun j hj => ?_, hnw'⟩, trivial⟩ (List.pairwise_pair.mpr hap'.symm)
    have hbyte := hrc (8 * i + j) (by rw [length_rcBytes]; omega)
    change (m.dmem.get? ((xmssRcAddr + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 j)).isSome
    rw [addr_add, hbyte]; rfl
  have hctr : env.load 0 216 8 = BitVec.ofNat 64 (8 * i) := load_of_wordAt (r := 0) hM.ctr
  have hm : Match env startRest m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m = _ from hM.rsp.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial ⟨?_, trivial⟩
    sym_simp
    change env.load 0 216 8 + xmssRcAddr = rcBase + 0#64
    rw [hctr, BitVec.add_zero, BitVec.add_comm]
  have hb0 : env.regions[0]? = some (frame m0, 280) := rfl
  have hrcl : env.load 1 0 8 = (keccakRC.getD i 0).toBitVec :=
    load_xmss_rc_at hrc (BitVec.add_zero _) hi
  have hinf : restHalf.IsInfixAt Host.prog (k + (KeccakF.b1Offset + thetaHalf.length)) := by
    have := (List.IsInfixAt.append (halves_placed hp)).2
    rwa [Nat.add_assoc] at this
  refine exec_then hinf restBody hwf nofun hm fun st hm' hpc => .done _ ⟨?_, ?_⟩
  · obtain ⟨hregs, hslots⟩ := rest_lanes restBody hm' hb0 hM.regs
      (allOf_imp (fun p _ h => load_of_wordAt (r := 0) h) hM.slots) hM.b3 hrcl
    have hl : ∀ p ∈ laneRegs, p.2 < 25 := by decide
    have hs : ∀ p ∈ laneSlots, p.2 < 25 := by decide
    refine ⟨(hm'.regs .rsp _ rfl).trans (by simp [Sym.eval, env]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm'.regs .rcx _ rfl]
      sym_simp
      change 8#64 + env.load 0 216 8 = BitVec.ofNat 64 (8 * (i + 1))
      rw [hctr, BitVec.add_comm, BitVec.ofNat_add_ofNat]
      congr 1
    · exact wordAt_keep hm' hb0 (by decide) rfl hM.ptr
    · exact allOf_imp (fun p hp h => by
        unfold stAfter; rw [roundsTo_succ _ hi, lane_round _ _ (hl p hp)]
        exact h) hregs
    · exact allOf_imp (fun p hp h => by
        unfold stAfter; rw [roundsTo_succ _ hi, lane_round _ _ (hs p hp)]
        exact h) hslots
    · have hsv := hM.saved
      simp only [AllOf, savedSlots] at hsv ⊢
      obtain ⟨s0, s1, s2, s3, s4, s5, -⟩ := hsv
      exact ⟨wordAt_keep hm' hb0 (by decide) rfl s0, wordAt_keep hm' hb0 (by decide) rfl s1,
        wordAt_keep hm' hb0 (by decide) rfl s2, wordAt_keep hm' hb0 (by decide) rfl s3,
        wordAt_keep hm' hb0 (by decide) rfl s4, wordAt_keep hm' hb0 (by decide) rfl s5, trivial⟩
    · exact fun p hp => (same_region hm' hwf hb0 (by decide) (by decide) p hp).trans (hM.same p hp)
    · exact fun p h => hm'.kept hwf p (hM.kept p h)
  · simp only [PcOk] at hpc
    rw [hpc, hp.label KeccakF.label_1_at, Nat.add_assoc, rest_next]
    sym_simp
    change (if !(8#64 + env.load 0 216 8 == 192#64) = true
            then Host.addrOf (k + KeccakF.b1Offset)
            else Host.addrOf (k + KeccakF.b2Offset)) = _
    rw [hctr, BitVec.add_comm, BitVec.ofNat_add_ofNat]
    by_cases h24 : i + 1 = 24
    · obtain rfl : i = 23 := by omega
      rfl
    · have hne : (BitVec.ofNat 64 (8 * i + 8) == 192#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        simp at this
        omega
      simp [hne, h24]

private theorem round_step {k : Nat} (hp : Placed KeccakF.code k) {m0 : MachineData}
    (hpre : XmssKeccakFPre m0) {i : Nat} (hi : i < 24) {m : MachineData} (hA : At m0 i m) :
    Eventually (step1 Host.exe)
      (fun st => At m0 (i + 1) st.data ∧
        st.pc = if i + 1 = 24 then Host.addrOf (k + KeccakF.b2Offset)
                else Host.addrOf (k + KeccakF.b1Offset))
      ⟨m, Host.addrOf (k + KeccakF.b1Offset)⟩ :=
  Eventually.bind (theta_step hp hpre hA) fun st ⟨hM, hpc⟩ => by
    obtain ⟨m', pc'⟩ := st; simp only at hpc; subst hpc
    exact rest_step hp hpre hi hM

private theorem epilogue_step {k : Nat} (hp : Placed KeccakF.code k) {m0 : MachineData}
    (hpre : XmssKeccakFPre m0) {m : MachineData} (hA : At m0 24 m) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ XmssKeccakFPost m0 st.data)
      ⟨m, Host.addrOf (k + KeccakF.b2Offset)⟩ := by
  obtain ⟨hstk, -, hmap, hnw, hap⟩ := id hpre
  have hk : KeccakF.b2.IsInfixAt Host.prog (k + KeccakF.b2Offset) :=
    KeccakF.b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  let env := Env.ofMachine m [(frame m0, 280), (m0.regs.get64 .rdi, 200)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun j hj => hA.kept _ (hstk.2.2 j hj), frame_noWrap hstk⟩,
      ⟨fun j hj => hA.kept _ (hmap j hj), hnw⟩, trivial⟩ (List.pairwise_pair.mpr hap.symm)
  have hb0 : env.regions[0]? = some (frame m0, 280) := rfl
  have hb1 : env.regions[1]? = some (m0.regs.get64 .rdi, 200) := rfl
  have hsv := hA.saved
  simp only [AllOf, savedSlots] at hsv
  obtain ⟨s224, s232, s240, s248, s256, s264, -⟩ := hsv
  have hm : Match env startEpi m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m = _ from hA.rsp.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial
      ⟨show env.load 0 168 8 = _ from (load_of_wordAt (r := 0) hA.ptr).trans
        (BitVec.add_zero _).symm, trivial⟩
  have hregs := hA.regs
  have hslots := hA.slots
  simp only [AllOf, laneRegs, laneSlots] at hregs hslots
  obtain ⟨h6, h7, h8, h10, h12, h13, h15, h16, h18, h19, h20, -⟩ := hregs
  obtain ⟨h0, h1, h2, h3, h4, h5, h9, h11, h14, h17, h21, h22, h23, h24, -⟩ := hslots
  have e6 : env.regs .r10 = (Keccak.lane (stAfter m0 24) 6).toBitVec := h6
  have e7 : env.regs .r9 = (Keccak.lane (stAfter m0 24) 7).toBitVec := h7
  have e8 : env.regs .r11 = (Keccak.lane (stAfter m0 24) 8).toBitVec := h8
  have e10 : env.regs .r15 = (Keccak.lane (stAfter m0 24) 10).toBitVec := h10
  have e12 : env.regs .r12 = (Keccak.lane (stAfter m0 24) 12).toBitVec := h12
  have e13 : env.regs .rbp = (Keccak.lane (stAfter m0 24) 13).toBitVec := h13
  have e15 : env.regs .r14 = (Keccak.lane (stAfter m0 24) 15).toBitVec := h15
  have e16 : env.regs .rdx = (Keccak.lane (stAfter m0 24) 16).toBitVec := h16
  have e18 : env.regs .rbx = (Keccak.lane (stAfter m0 24) 18).toBitVec := h18
  have e19 : env.regs .rsi = (Keccak.lane (stAfter m0 24) 19).toBitVec := h19
  have e20 : env.regs .r13 = (Keccak.lane (stAfter m0 24) 20).toBitVec := h20
  have e0 : env.load 0 16 8 = (Keccak.lane (stAfter m0 24) 0).toBitVec := load_of_wordAt (r := 0) h0
  have e1 : env.load 0 104 8 = (Keccak.lane (stAfter m0 24) 1).toBitVec := load_of_wordAt (r := 0) h1
  have e2 : env.load 0 96 8 = (Keccak.lane (stAfter m0 24) 2).toBitVec := load_of_wordAt (r := 0) h2
  have e3 : env.load 0 40 8 = (Keccak.lane (stAfter m0 24) 3).toBitVec := load_of_wordAt (r := 0) h3
  have e4 : env.load 0 8 8 = (Keccak.lane (stAfter m0 24) 4).toBitVec := load_of_wordAt (r := 0) h4
  have e5 : env.load 0 48 8 = (Keccak.lane (stAfter m0 24) 5).toBitVec := load_of_wordAt (r := 0) h5
  have e9 : env.load 0 112 8 = (Keccak.lane (stAfter m0 24) 9).toBitVec := load_of_wordAt (r := 0) h9
  have e11 : env.load 0 56 8 = (Keccak.lane (stAfter m0 24) 11).toBitVec := load_of_wordAt (r := 0) h11
  have e14 : env.load 0 0 8 = (Keccak.lane (stAfter m0 24) 14).toBitVec := load_of_wordAt (r := 0) h14
  have e17 : env.load 0 64 8 = (Keccak.lane (stAfter m0 24) 17).toBitVec := load_of_wordAt (r := 0) h17
  have e21 : env.load 0 80 8 = (Keccak.lane (stAfter m0 24) 21).toBitVec := load_of_wordAt (r := 0) h21
  have e22 : env.load 0 72 8 = (Keccak.lane (stAfter m0 24) 22).toBitVec := load_of_wordAt (r := 0) h22
  have e23 : env.load 0 88 8 = (Keccak.lane (stAfter m0 24) 23).toBitVec := load_of_wordAt (r := 0) h23
  have e24 : env.load 0 24 8 = (Keccak.lane (stAfter m0 24) 24).toBitVec := load_of_wordAt (r := 0) h24
  have t224 : env.load 0 224 8 = m0.regs.get64 .rbx := load_of_wordAt (r := 0) s224
  have t232 : env.load 0 232 8 = m0.regs.get64 .r12 := load_of_wordAt (r := 0) s232
  have t240 : env.load 0 240 8 = m0.regs.get64 .r13 := load_of_wordAt (r := 0) s240
  have t248 : env.load 0 248 8 = m0.regs.get64 .r14 := load_of_wordAt (r := 0) s248
  have t256 : env.load 0 256 8 = m0.regs.get64 .r15 := load_of_wordAt (r := 0) s256
  have t264 : env.load 0 264 8 = m0.regs.get64 .rbp := load_of_wordAt (r := 0) s264
  refine exec_then hk epilogue hwf nofun hm fun st hm' hpc => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    sym_simp
    rw [retOf, load_ret hstk hA rfl rfl]
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show frame m0 + BitVec.ofInt 64 280 = _
    rw [← frame_add m0, BitVec.add_assoc]
    rfl
  · show BytesAt st.data.dmem (m0.regs.get64 .rdi)
      (keccakF (EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rdi) 200))
    rw [keccakF, ← roundsTo_24]
    refine bytesAt_stateBytes fun j hj => ?_
    show WordAt _ _ (Keccak.lane (stAfter m0 24) j).toBitVec
    generalize stAfter m0 24 = A at *
    interval_cases j <;>
    · refine wordAt_of_eq (wordAt_write hm' hb1 (by decide) rfl) ?_
      sym_simp
      simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
        e18, e19, e20, e21, e22, e23, e24]
  · intro p hp
    refine (same_region2 (lim := 272) hm' hwf hb0 hb1 (by decide) (by decide) p ?_).trans (hA.same p ?_)
    · rintro (h | h)
      · exact hp (.inr h)
      · exact hp (.inl h)
    · exact fun h => hp (.inr h)
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals
      exact (hm'.regs _ _ rfl).trans
        (by sym_simp; simp only [t224, t232, t240, t248, t256, t264])
  · exact fun p h => hm'.kept hwf p (hA.kept p h)

/-- **`keccak_f` meets its contract for leanXMSS (x86-64).** -/
theorem keccakF_spec {k : Nat} (hp : Placed KeccakF.code k) :
    Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost := by
  intro m0 hpre
  rw [hp.label KeccakF.entry_at]
  refine Eventually.bind (prologue_step hp hpre) fun st₁ ⟨hA₁, hpc₁⟩ => ?_
  have hloop := Sym.loop (tr := step1 Host.exe)
    (Q := fun st => At m0 24 st.data ∧ st.pc = Host.addrOf (k + KeccakF.b2Offset))
    (fun n st => ∃ i, n = 24 - i ∧ i < 24 ∧
      st.pc = Host.addrOf (k + KeccakF.b1Offset) ∧ At m0 i st.data)
    (fun n st ⟨i, hn, hi, hpc, hA⟩ => by
      obtain ⟨m, pc⟩ := st
      simp only at hpc
      subst hpc
      refine Eventually.mono (round_step hp hpre hi hA) fun st' ⟨hA', hpc'⟩ => ?_
      by_cases h : i + 1 = 24
      · simp only [h, ↓reduceIte] at hpc'
        exact .inl ⟨h ▸ hA', hpc'⟩
      · simp only [h, ↓reduceIte] at hpc'
        exact .inr ⟨24 - (i + 1), by omega, i + 1, rfl, by omega, hpc', hA'⟩)
    (n := 24) ⟨0, rfl, by decide, hpc₁, hA₁⟩
  refine Eventually.bind hloop fun st₂ ⟨hA₂, hpc₂⟩ => ?_
  obtain ⟨m, pc⟩ := st₂
  simp only at hpc₂
  subst hpc₂
  exact epilogue_step hp hpre hA₂

end

end EthXmss.Proofs.X64.KeccakF

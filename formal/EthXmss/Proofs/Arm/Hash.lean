module

public import EthXmss.Proofs.Arm.HashBlocks
public import EthXmss.Proofs.Arm.Update
public import EthXmss.Proofs.Arm.Finalize

/-!
# Verified AArch64 `keccak::scalar::hash` (124-byte input) for leanXMSS
-/

namespace EthXmss.Proofs.Arm.Hash

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `hash`: 384 frame + 256 `update`. -/
abbrev hashStack : Nat := 640

/-- Precondition for AArch64 `hash(out, data)` (124-byte input). -/
def HashPre [Labels] (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  let sb := stackBelow m hashStack
  StackOk m hashStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb hashStack) ∧
  Mapped m.dmem data 124 ∧ NoWrap data 124 ∧
  Apart data 124 sb hashStack ∧
  Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
  Apart out 32 sb hashStack

/-- Postcondition for AArch64 `hash(out, data)`. -/
def HashPost (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let data := m.regs.X1.toBitVec
  BytesAt m'.dmem out (hashBytes (EthXmss.Model.Arm.bytesOf m.dmem data 124)) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 32 p ∨ InRange (stackBelow m hashStack) hashStack p) ∧
  Saved m m'

end

public section

private theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : EthXmss.Model.Arm.bytesOf d a bs.length = bs :=
  ext_getD (by simp [EthXmss.Model.Arm.bytesOf]) fun i hi => by
    have hi' : i < bs.length := by simpa [EthXmss.Model.Arm.bytesOf] using hi
    simp only [EthXmss.Model.Arm.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi', Option.map_some, h i hi', Option.getD_some,
      List.getElem?_eq_getElem hi']

private theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EthXmss.Model.Arm.bytesOf d' a n = EthXmss.Model.Arm.bytesOf d a n := by
  unfold EthXmss.Model.Arm.bytesOf
  apply List.map_congr_left
  intro i hi; rw [h i (List.mem_range.mp hi)]

variable [Host] {k : Nat}

/-- **AArch64 `keccak::scalar::hash` (124-byte input) meets its specification.** -/
theorem hash_spec (hp : Placed Hash.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a)) :
    Spec (Labels.label Hash.entryLabel) HashPre HashPost := by
  intro m0 hpre
  obtain ⟨hstk, ⟨hrcB, hrcNw, hrcAp⟩, hmapD, hnwD, hapD, hmapO, hnwO, hapO⟩ := id hpre
  set out := m0.regs.X0.toBitVec
  set data := m0.regs.X1.toBitVec
  set sb := stackBelow m0 hashStack
  set frm := stackBelow m0 384
  set h := stackBelow m0 376
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp640 : 640 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 640 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 640) (by simpa [UInt64.toNat_toBitVec] using hsp640)
    simpa [sb, stackBelow, hashStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 384 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 384) (by
      have : 384 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hhN : h.toNat = m0.regs.SP.toNat - 376 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 376) (by
      have : 376 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [h, stackBelow, UInt64.toNat_toBitVec] using this
  have hsbNw640 : NoWrap sb 640 := by unfold NoWrap; omega
  have hsbNw608 : NoWrap sb 608 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 384 := by unfold NoWrap; omega
  have hhNw344 : NoWrap h 344 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmAdd8 : frm + 8#64 = h := frame_sub_eq _ (n := 384) (m := 376) (by decide)
  have hfrmMap0 : Mapped m0.dmem frm 384 := fun i hi => by
    have := hstk.2.2 (256 + i) (by show 256 + i < 640; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (256 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 640) (m := 384) (by decide)] at this
  have hhMap0 : Mapped m0.dmem h 344 := fun i hi => by
    have := hfrmMap0 (8 + i) (by omega)
    rwa [show frm + BitVec.ofNat 64 (8 + i) = h + BitVec.ofNat 64 i by
      rw [← addr_add, hfrmAdd8]] at this
  rw [hp.label Hash.entry_at, show Hash.entryOffset = 0 from rfl, Nat.add_zero]
  -- Step 1: b0 (sub sp, #384; save x29, x30, x20, x19 at [frm+352..384); bl memset(h, 0, 344))
  let env0 := Env.ofMachine m0 [(frm, 384)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap0, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 384 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Hash.b0_in_code (by decide) hp) hash_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (frm, 384) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange frm 384) :=
    same_region hm0' hwf0 hb0_0 (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 352#64) m0.regs.X29.toBitVec ∧
      WordAt st0.data.dmem (frm + 360#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 368#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 376#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 352) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 360) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 368) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 376) (by decide) rfl) (by sym_simp; rfl)⟩
  have hcalHigh0 : ∀ r, r ∈ [XReg.X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero _)
  have hx19_0 : st0.data.regs.X19 = m0.regs.X1 :=
    UInt64.toBitVec_inj.mp (by have h' := hm0'.regs .X19 _ rfl; sym_simp at h'; exact h')
  have hx20_0 : st0.data.regs.X20 = m0.regs.X0 :=
    UInt64.toBitVec_inj.mp (by have h' := hm0'.regs .X20 _ rfl; sym_simp at h'; exact h')
  have hx0_0 : st0.data.regs.X0.toBitVec = h := (hm0'.regs .X0 _ rfl).trans hfrmAdd8
  have hx1_0 : st0.data.regs.X1.toBitVec = 0#64 := by
    have h' := hm0'.regs .X1 _ rfl; sym_simp at h'; exact h'
  have hx2_0 : st0.data.regs.X2.toBitVec = 344#64 := by
    have h' := hm0'.regs .X2 _ rfl; sym_simp at h'; exact h'
  have hx2_0N : st0.data.regs.X2.toNat = 344 := by
    show st0.data.regs.X2.toBitVec.toNat = 344; rw [hx2_0]; rfl
  -- Call memset(h, 0, 344)
  have hmsPre : MemsetPre st0.data :=
    ⟨by show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
        rw [hx0_0, hx2_0N]; exact fun j hj => hke0 _ (hhMap0 j hj),
     by show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat; rw [hx0_0, hx2_0N]; exact hhNw344⟩
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  rw [hx0_0, hx2_0N, show st0.data.regs.X1.toUInt8 = 0 by
    show UInt8.ofNat st0.data.regs.X1.toBitVec.toNat = 0; rw [hx1_0]; rfl] at hfil1
  rw [hx0_0, hx2_0N] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Hash.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show Hash.b0Offset + Hash.b0.length = Hash.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx19_1 : st1.data.regs.X19 = m0.regs.X1 := (hsav1.1 .X19 (by decide)).trans hx19_0
  have hx20_1 : st1.data.regs.X20 = m0.regs.X0 := (hsav1.1 .X20 (by decide)).trans hx20_0
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  have hsame1_st0 : SameOutside st0.data.dmem st1.data.dmem (InRange sb 608) := fun p hp' =>
    hsame1_0 p (fun h1 => hp' (by rw [inRange_iff hhNw344] at h1; rw [inRange_iff (by omega)]; omega))
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange sb hashStack) := fun p hp' => by
    rw [hsame1_st0 p (fun h608 => hp' (by rw [inRange_iff (by omega)] at h608; rw [inRange_iff hsbNw640]; omega)),
      hsame0 p (fun h384 => hp' (by rw [inRange_iff hfrmNw] at h384; rw [inRange_iff hsbNw640]; omega))]
  -- Step 2: b1 (bl update(h, data, 124))
  let env1 := Env.ofMachine st1.data [(frm, 384)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun j hj => hke1 _ (hfrmMap0 j hj), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 sB1 st1.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp1.trans (BitVec.add_zero _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Hash.b1_in_code (by decide) hp) hash_b1 hwf1 hpc1' hm1
    fun st1' hm1' hpc1'' => ?_
  have hd1' : st1'.data.dmem = st1.data.dmem := hm1'.dmem_eq hwf1 rfl
  have hsav1' := Match.saved hm1 hm1' hwf1 rfl rfl
  have hsp1' : st1'.data.regs.SP.toBitVec = frm := by rw [hsav1'.2.1, hsp1]
  have hx0_1' : st1'.data.regs.X0.toBitVec = h := (hm1'.regs .X0 _ rfl).trans hfrmAdd8
  have hx1_1' : st1'.data.regs.X1 = m0.regs.X1 :=
    UInt64.toBitVec_inj.mp (by
      have h' := hm1'.regs .X1 _ rfl; sym_simp at h'
      show (st1'.data.regs.getXReg .X1).toBitVec = _
      rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx19_1])
  have hx2_1' : st1'.data.regs.X2.toBitVec = 124#64 := by
    have h' := hm1'.regs .X2 _ rfl; sym_simp at h'; exact h'
  have hx2_1'N : st1'.data.regs.X2.toNat = 124 := by
    show st1'.data.regs.X2.toBitVec.toNat = 124; rw [hx2_1']; rfl
  have hsbUpd : stackBelow st1'.data Update.updateStack = sb := by
    unfold stackBelow; rw [hsp1']; change (m0.regs.SP.toBitVec - 384#64) - 256#64 = m0.regs.SP.toBitVec - 640#64
    rw [BitVec.sub_sub]; rfl
  have hholdsInit : HasherHolds (EthXmss.Model.Arm.bytesOf st1'.data.dmem h 344) [] := by
    rw [hd1']
    have hbytesH : EthXmss.Model.Arm.bytesOf st1.data.dmem h 344 = new := by
      have := bytesOf_of_bytesAt hfil1; rw [List.length_replicate] at this; exact this
    rw [hbytesH]; exact holds_new
  have hupdPre : UpdatePre [] st1'.data := by
    refine ⟨by rw [hx2_1'N]; decide,
      ⟨by show st1'.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp1']; omega,
       by show 256 ≤ st1'.data.regs.SP.toBitVec.toNat; rw [hsp1']; omega, fun j hj => by
         rw [show st1'.data.regs.SP.toBitVec - BitVec.ofNat 64 Update.updateStack = sb from hsbUpd, hd1']
         exact hke1 _ (hstk.2.2 j (by change j < 256 at hj; show j < 640; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by
          rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
            Native.Keccak.Proof.length_wordsBytes]; rfl
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hd1', hsame1 _ (by
          unfold NoWrap at hrcNw; unfold Apart at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp
          rw [inRange_iff hsbNw640, add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbUpd]; unfold Apart at hrcAp ⊢
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 256 ≤ xmssRcAddr.toNat; omega⟩,
      by rw [hx0_1', hd1']; exact fun j hj => hke1 _ (hhMap0 j hj),
      by rw [hx0_1']; exact hhNw344,
      by rw [hx0_1', hsbUpd]; unfold Apart; change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 256 ≤ h.toNat; omega,
      by rw [hx0_1']; unfold Apart at hrcAp ⊢
         change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp; omega,
      by rw [hx0_1']; exact hholdsInit,
      by rw [hx1_1', hx2_1'N, hd1']; exact fun j hj => hke1 _ (hmapD j hj),
      by rw [hx1_1', hx2_1'N]; exact hnwD,
      by rw [hx1_1', hx2_1'N, hsbUpd]; unfold Apart at hapD ⊢
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + 640 ≤ data.toNat at hapD
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + 256 ≤ data.toNat; omega,
      by rw [hx0_1', hx1_1', hx2_1'N]; unfold Apart at hapD ⊢
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + 640 ≤ data.toNat at hapD
         change h.toNat + 344 ≤ data.toNat ∨ data.toNat + 124 ≤ h.toNat; omega⟩
  refine call_then hpc1'' (hupdate []) hupdPre fun st2 hpc2 hupdPost => ?_
  obtain ⟨hholds2, hsame2_1', hsav2⟩ := hupdPost
  rw [hx0_1', hx1_1', hx2_1'N, hd1', List.nil_append] at hholds2
  rw [hx0_1', hsbUpd, hd1'] at hsame2_1'
  have hdataUnch : EthXmss.Model.Arm.bytesOf st1.data.dmem data 124 = EthXmss.Model.Arm.bytesOf m0.dmem data 124 :=
    bytesOf_congr fun j hj => hsame1 _ (by
      unfold NoWrap at hnwD; unfold Apart at hapD
      change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + 640 ≤ data.toNat at hapD
      rw [inRange_iff hsbNw640, add_toNat (by omega)]; omega)
  rw [hdataUnch] at hholds2
  have hpc2' : st2.pc = Host.addrOf (k + Hash.b2Offset) := by
    rw [hpc2, Nat.add_assoc, show Hash.b1Offset + Hash.b1.length = Hash.b2Offset by decide]
  have hcal2_0 : ∀ r, calleeSaved r = true → st2.data.regs.getXReg r = st0.data.regs.getXReg r :=
    fun r hr => (hsav2.1 r hr).trans ((hsav1'.1 r hr).trans (hsav1.1 r hr))
  have hsp2 : st2.data.regs.SP.toBitVec = frm := by rw [hsav2.2.1, hsp1']
  have hx20_2 : st2.data.regs.X20 = m0.regs.X0 := (hcal2_0 .X20 (by decide)).trans hx20_0
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2.2 p (by rw [hd1']; exact hke1 p hp')
  have hsame2_st0 : SameOutside st0.data.dmem st2.data.dmem (InRange sb 608) := fun p hp' => by
    rw [hsame2_1' p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff hhNw344] at h1; rw [inRange_iff (by omega)]; omega)
      · exact hp' (by change InRange sb 256 p at h2; rw [inRange_iff (by omega)] at h2; rw [inRange_iff (by omega)]; omega)),
      hsame1_st0 p hp']
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb hashStack) := fun p hp' => by
    rw [hsame2_st0 p (fun h608 => hp' (by rw [inRange_iff (by omega)] at h608; rw [inRange_iff hsbNw640]; omega)),
      hsame0 p (fun h384 => hp' (by rw [inRange_iff hfrmNw] at h384; rw [inRange_iff hsbNw640]; omega))]
  -- Step 3: b2 (bl finalize(out, h))
  let env2 := Env.ofMachine st2.data [(frm, 384)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨fun j hj => hke2 _ (hfrmMap0 j hj), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env2 sB2 st2.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp2.trans (BitVec.add_zero _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Hash.b2_in_code (by decide) hp) hash_b2 hwf2 hpc2' hm2
    fun st2' hm2' hpc2'' => ?_
  have hd2' : st2'.data.dmem = st2.data.dmem := hm2'.dmem_eq hwf2 rfl
  have hsav2' := Match.saved hm2 hm2' hwf2 rfl rfl
  have hsp2' : st2'.data.regs.SP.toBitVec = frm := by rw [hsav2'.2.1, hsp2]
  have hx0_2' : st2'.data.regs.X0 = m0.regs.X0 :=
    UInt64.toBitVec_inj.mp (by
      have h' := hm2'.regs .X0 _ rfl; sym_simp at h'
      show (st2'.data.regs.getXReg .X0).toBitVec = _
      rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx20_2])
  have hx1_2' : st2'.data.regs.X1.toBitVec = h := (hm2'.regs .X1 _ rfl).trans hfrmAdd8
  have hsbFin : stackBelow st2'.data Finalize.finalizeStack = sb + 32#64 := by
    unfold stackBelow; rw [hsp2']
    change (m0.regs.SP.toBitVec - 384#64) - 224#64 = m0.regs.SP.toBitVec - 640#64 + 32#64
    rw [BitVec.sub_sub]; exact (frame_sub_eq _ (n := 640) (m := 608) (by decide)).symm
  have hsbFinN : (stackBelow st2'.data Finalize.finalizeStack).toNat = sb.toNat + 32 := by
    rw [hsbFin, add_toNat (by omega)]
  have hfinPre : FinalizePre (EthXmss.Model.Arm.bytesOf m0.dmem data 124) st2'.data := by
    refine ⟨⟨by show st2'.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp2']; omega,
       by show 224 ≤ st2'.data.regs.SP.toBitVec.toNat; rw [hsp2']; omega, fun j hj => by
         rw [show st2'.data.regs.SP.toBitVec - BitVec.ofNat 64 Finalize.finalizeStack = sb + 32#64 from hsbFin,
           addr_add, hd2']
         exact hke2 _ (hstk.2.2 (32 + j) (by change j < 224 at hj; show 32 + j < 640; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by
          rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
            Native.Keccak.Proof.length_wordsBytes]; rfl
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hd2', hsame2 _ (by
          unfold NoWrap at hrcNw; unfold Apart at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp
          rw [inRange_iff hsbNw640, add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          unfold Apart at hrcAp ⊢; rw [hsbFinN]
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + 224 ≤ xmssRcAddr.toNat; omega⟩,
      by rw [hx1_2', hd2']; exact fun j hj => hke2 _ (hhMap0 j hj),
      by rw [hx1_2']; exact hhNw344,
      by rw [hx1_2']; unfold Apart; rw [hsbFinN]
         change h.toNat + 344 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + 224 ≤ h.toNat; omega,
      by rw [hx1_2']; unfold Apart at hrcAp ⊢
         change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 640 ≤ xmssRcAddr.toNat at hrcAp; omega,
      by rw [hx1_2', hd2']; exact hholds2,
      by rw [hx0_2', hd2']; exact fun j hj => hke2 _ (hmapO j hj),
      by rw [hx0_2']; exact hnwO,
      by rw [hx0_2']; unfold Apart at hapO ⊢; rw [hsbFinN]
         change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + 640 ≤ out.toNat at hapO
         change out.toNat + 32 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + 224 ≤ out.toNat; omega,
      by rw [hx1_2', hx0_2']; unfold Apart at hapO ⊢
         change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + 640 ≤ out.toNat at hapO
         change h.toNat + 344 ≤ out.toNat ∨ out.toNat + 32 ≤ h.toNat; omega⟩
  refine call_then hpc2'' (hfinalize _) hfinPre fun st3 hpc3 hfinPost => ?_
  obtain ⟨hout3, hsame3_2', hsav3⟩ := hfinPost
  rw [hx0_2'] at hout3
  rw [hx0_2', hx1_2', hd2'] at hsame3_2'
  have hpc3' : st3.pc = Host.addrOf (k + Hash.b3Offset) := by
    rw [hpc3, Nat.add_assoc, show Hash.b2Offset + Hash.b2.length = Hash.b3Offset by decide]
  have hcal3_0 : ∀ r, calleeSaved r = true → st3.data.regs.getXReg r = st0.data.regs.getXReg r :=
    fun r hr => (hsav3.1 r hr).trans ((hsav2'.1 r hr).trans (hcal2_0 r hr))
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by rw [hsav3.2.1, hsp2']
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2.2 p (by rw [hd2']; exact hke2 p hp')
  have hsame3_st0 : SameOutside st0.data.dmem st3.data.dmem (fun p => InRange out 32 p ∨ InRange sb 608 p) := fun p hp' => by
    rw [hsame3_2' p (by
      rintro (h1 | h2 | h3)
      · exact hp' (.inl h1)
      · exact hp' (.inr (by rw [inRange_iff hhNw344] at h2; rw [inRange_iff (by omega)]; omega))
      · exact hp' (.inr (by change InRange (stackBelow st2'.data Finalize.finalizeStack) 224 p at h3
                            rw [inRange_iff (by rw [hsbFinN]; omega), hsbFinN] at h3; rw [inRange_iff (by omega)]; omega))),
      hsame2_st0 p (fun h608 => hp' (.inr h608))]
  have hsame3 : SameOutside m0.dmem st3.data.dmem (fun p => InRange out 32 p ∨ InRange sb hashStack p) := fun p hp' => by
    rw [hsame3_st0 p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff (by omega)] at hb; rw [inRange_iff hsbNw640]; omega)))),
      hsame0 p (fun h384 => hp' (.inr (by rw [inRange_iff hfrmNw] at h384; rw [inRange_iff hsbNw640]; omega)))]
  -- Step 4: b3 (restore x19, x20, x29, x30, sp += 384, ret)
  let env3 := Env.ofMachine st3.data [(frm, 384)]
  have hwf3 : env3.WF := Env.wf_of ⟨⟨fun j hj => hke3 _ (hfrmMap0 j hj), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm3 : Match env3 sB3 st3.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp3.trans (BitVec.add_zero _).symm)
      trivial trivial trivial trivial
  have htopUnch : ∀ j < 32, st3.data.dmem.get? (frm + BitVec.ofNat 64 (352 + j)) =
      st0.data.dmem.get? (frm + BitVec.ofNat 64 (352 + j)) := fun j hj =>
    hsame3_st0 _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwO; unfold Apart at hapO
        change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + 640 ≤ out.toNat at hapO
        rw [inRange_iff hnwO, add_toNat (by omega), hfrmN] at h1; omega
      · rw [inRange_iff (by omega), add_toNat (by omega), hfrmN, hsbN] at h2; omega)
  have liftSlot : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 384 →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st3.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v h1 h2 hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, show o + j = 352 + (o - 352 + j) by omega, htopUnch (o - 352 + j) (by omega),
      show 352 + (o - 352 + j) = o + j by omega, ← addr_add]; exact hw j (by simp [hj])
  have hl29 : env3.load 0 352 8 = m0.regs.X29.toBitVec := load_of_wordAt (r := 0) (liftSlot (by decide) (by decide) hslots0.1)
  have hl30 : env3.load 0 360 8 = m0.regs.X30.toBitVec := load_of_wordAt (r := 0) (liftSlot (by decide) (by decide) hslots0.2.1)
  have hl20 : env3.load 0 368 8 = m0.regs.X20.toBitVec := load_of_wordAt (r := 0) (liftSlot (by decide) (by decide) hslots0.2.2.1)
  have hl19 : env3.load 0 376 8 = m0.regs.X19.toBitVec := load_of_wordAt (r := 0) (liftSlot (by decide) (by decide) hslots0.2.2.2)
  refine exec_at (infix_of Hash.b3_in_code (by decide) hp) hash_b3 hwf3 hpc3' hm3
    fun st4 hm4 hpc4 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have h30 : st4.data.regs.X30 = m0.regs.X30 :=
      UInt64.toBitVec_inj.mp ((hm4.regs .X30 _ rfl).trans hl30)
    simp only [PcOk] at hpc4; rw [hpc4]; simp only [retOf, h30]
  · rw [hm4.dmem_eq hwf3 rfl]; exact hout3
  · intro p hp'; rw [hm4.dmem_eq hwf3 rfl]; exact hsame3 p hp'
  · refine ⟨fun r hr => ?_, UInt64.toBitVec_inj.mp ((hm4.sp).trans (BitVec.sub_add_cancel _ _)),
      fun p hp' => hm4.kept hwf3 p (hke3 p hp')⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact UInt64.toBitVec_inj.mp ((hm4.regs .X19 _ rfl).trans hl19)
    · exact UInt64.toBitVec_inj.mp ((hm4.regs .X20 _ rfl).trans hl20)
    · exact (Match.reg_eq (r := .X21) hm3 hm4 rfl rfl).trans ((hcal3_0 .X21 (by decide)).trans (hcalHigh0 .X21 (by simp)))
    · exact (Match.reg_eq (r := .X22) hm3 hm4 rfl rfl).trans ((hcal3_0 .X22 (by decide)).trans (hcalHigh0 .X22 (by simp)))
    · exact (Match.reg_eq (r := .X23) hm3 hm4 rfl rfl).trans ((hcal3_0 .X23 (by decide)).trans (hcalHigh0 .X23 (by simp)))
    · exact (Match.reg_eq (r := .X24) hm3 hm4 rfl rfl).trans ((hcal3_0 .X24 (by decide)).trans (hcalHigh0 .X24 (by simp)))
    · exact (Match.reg_eq (r := .X25) hm3 hm4 rfl rfl).trans ((hcal3_0 .X25 (by decide)).trans (hcalHigh0 .X25 (by simp)))
    · exact (Match.reg_eq (r := .X26) hm3 hm4 rfl rfl).trans ((hcal3_0 .X26 (by decide)).trans (hcalHigh0 .X26 (by simp)))
    · exact (Match.reg_eq (r := .X27) hm3 hm4 rfl rfl).trans ((hcal3_0 .X27 (by decide)).trans (hcalHigh0 .X27 (by simp)))
    · exact (Match.reg_eq (r := .X28) hm3 hm4 rfl rfl).trans ((hcal3_0 .X28 (by decide)).trans (hcalHigh0 .X28 (by simp)))
    · exact UInt64.toBitVec_inj.mp ((hm4.regs .X29 _ rfl).trans hl29)

end

end EthXmss.Proofs.Arm.Hash

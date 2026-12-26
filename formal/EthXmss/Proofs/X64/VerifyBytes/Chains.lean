module

public import EthXmss.Proofs.X64.VerifyBytes.Stage3

/-!
# Stage 4 of x86-64 `verify_bytes`: 80 WOTS chains (`.LVerifyBytes_4` / `.LVerifyBytes_6` / `.LVerifyBytes_7`)
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

public section

private theorem b7a_in_code : b7a.IsInfixAt VerifyBytes.code VerifyBytes.b7Offset := by
  have h : b7a ++ VerifyBytes.b7.drop 7 = VerifyBytes.b7 := List.take_append_drop 7 _
  have := VerifyBytes.b7_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b7b_in_code : b7b.IsInfixAt VerifyBytes.code (VerifyBytes.b7Offset + 7) := by
  have h1 : VerifyBytes.b7.take 7 ++ b7b = VerifyBytes.b7 := List.take_append_drop 7 _
  have := VerifyBytes.b7_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b7.take 7).length = 7 by decide] at hd

private theorem b8a_in_code : b8a.IsInfixAt VerifyBytes.code VerifyBytes.b8Offset := by
  have h : b8a ++ VerifyBytes.b8.drop 2 = VerifyBytes.b8 := List.take_append_drop 2 _
  have := VerifyBytes.b8_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b8b_in_code : b8b.IsInfixAt VerifyBytes.code (VerifyBytes.b8Offset + 2) := by
  have h1 : VerifyBytes.b8.take 2 ++ VerifyBytes.b8.drop 2 = VerifyBytes.b8 := List.take_append_drop 2 _
  have h2 : b8b ++ (VerifyBytes.b8.drop 2).drop 3 = VerifyBytes.b8.drop 2 := List.take_append_drop 3 _
  have := VerifyBytes.b8_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b8.take 2).length = 2 by decide] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b8c_in_code : b8c.IsInfixAt VerifyBytes.code (VerifyBytes.b8Offset + 5) := by
  have h1 : VerifyBytes.b8.take 5 ++ b8c = VerifyBytes.b8 := List.take_append_drop 5 _
  have := VerifyBytes.b8_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b8.take 5).length = 5 by decide] at hd

/-- Callee `StackOk` when `rspOf m' = stackBelow m0 (vbFrameSize + 8)` and `s ≤ 720`. -/
theorem stackOk_callee {m0 m' : MachineData} {s : Nat}
    (hstk : StackOk m0 verifyBytesStack) (hke : Kept m0.dmem m'.dmem)
    (hrsp : rspOf m' = stackBelow m0 (vbFrameSize + 8)) (hsLe : s ≤ 720) :
    StackOk m' s := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, _, hfrmM8N, _, _, _, _, _, _⟩ := frame_arith hstk
  refine ⟨by rw [hrsp, hfrmM8N]; omega, by rw [hrsp, hfrmM8N]; omega, fun j hj => ?_⟩
  rw [hrsp]
  have h := hstk.2.2 ((720 - s) + j) (by show (720 - s) + j < 3552 + 8; omega)
  have heq : rspOf m0 - BitVec.ofNat 64 verifyBytesStack + BitVec.ofNat 64 ((720 - s) + j) =
      stackBelow m0 (vbFrameSize + 8) - BitVec.ofNat 64 s + BitVec.ofNat 64 j := by
    rw [← addr_add]
    refine congrArg (· + BitVec.ofNat 64 j) ?_
    change rspOf m0 - BitVec.ofNat 64 3552 + BitVec.ofNat 64 (720 - s) =
      (rspOf m0 - BitVec.ofNat 64 2832) - BitVec.ofNat 64 s
    rw [BitVec.sub_sub, show (2832#64 : BitVec 64) + BitVec.ofNat 64 s = BitVec.ofNat 64 (2832 + s) by
      rw [← BitVec.ofNat_add], show 720 - s = 3552 - (2832 + s) by omega]
    exact frame_sub_eq _ (n := 3552) (m := 2832 + s) (by omega)
  rw [heq] at h; exact hke _ h

/-- `stackBelow m' s` lies inside `[sb, sb + 720)` when `rspOf m' = frmM8` and `s ≤ 720`. -/
theorem inRange_callee_sub {m0 m' : MachineData} {s : Nat}
    (hstk : StackOk m0 verifyBytesStack)
    (hrsp : rspOf m' = stackBelow m0 (vbFrameSize + 8)) (hsLe : s ≤ 720)
    {p : BitVec 64} (hp : InRange (stackBelow m' s) s p) :
    InRange (stackBelow m0 verifyBytesStack) 720 p := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, _, hfrmM8N, hsbNw, _, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw
  have hsubN : (stackBelow m' s).toNat = (rspOf m0).toNat - (2832 + s) := by
    unfold stackBelow; rw [hrsp, sub_toNat (by omega), hfrmM8N]; omega
  rw [inRange_iff (by omega), hsubN] at hp
  rw [inRange_iff (by omega)]; omega

/-- `stackBelow m' s` is `Apart` from any buffer `[a, a + n)` inside `frm = frmM8 + 8` (or `Apart` from `sb + 3560`). -/
theorem apart_frm_callee {m0 m' : MachineData} {s o n : Nat}
    (hstk : StackOk m0 verifyBytesStack)
    (hrsp : rspOf m' = stackBelow m0 (vbFrameSize + 8)) (hsLe : s ≤ 720) (ho : o + n ≤ 2824) :
    Apart (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) n (stackBelow m' s) (s + 8) := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨_, hfrmN, hfrmM8N, _, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hfrmNw
  have hsubN : (stackBelow m' s).toNat = (rspOf m0).toNat - (2832 + s) := by
    unfold stackBelow; rw [hrsp, sub_toNat (by omega), hfrmM8N]; omega
  unfold Apart; rw [add_toNat (by omega), hsubN]; omega

/-- `Apart` from `sb (verifyBytesStack + 8)` implies `Apart` from callee stack `[stackBelow m' s, + (s + 8))`. -/
theorem apart_sb_callee {m0 m' : MachineData} {a : BitVec 64} {n s : Nat}
    (hstk : StackOk m0 verifyBytesStack)
    (hrsp : rspOf m' = stackBelow m0 (vbFrameSize + 8)) (hsLe : s ≤ 720)
    (hap : Apart a n (stackBelow m0 verifyBytesStack) (verifyBytesStack + 8)) :
    Apart a n (stackBelow m' s) (s + 8) := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, _, hfrmM8N, _, _, _, _, _, _⟩ := frame_arith hstk
  have hsubN : (stackBelow m' s).toNat = (rspOf m0).toNat - (2832 + s) := by
    unfold stackBelow; rw [hrsp, sub_toNat (by omega), hfrmM8N]; omega
  unfold Apart at hap ⊢
  change a.toNat + n ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + (3552 + 8) ≤ a.toNat at hap
  rw [hsubN]; omega

/-- `Apart` from `sb (verifyBytesStack + 8)` implies `Apart` from any buffer `[frm + o, + n)` (`o + n ≤ 2824`). -/
theorem apart_sb_frm {m0 : MachineData} {a : BitVec 64} {m o n : Nat}
    (hstk : StackOk m0 verifyBytesStack) (ho : o + n ≤ 2824)
    (hap : Apart a m (stackBelow m0 verifyBytesStack) (verifyBytesStack + 8)) :
    Apart a m (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) n := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, _, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hfrmNw
  unfold Apart at hap ⊢
  change a.toNat + m ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + (3552 + 8) ≤ a.toNat at hap
  rw [add_toNat (by omega)]; omega

/-- Lift `rcBytes` at `xmssRcAddr` across `SameOutside m0.dmem d (InRange sb verifyBytesStack)`. -/
theorem rcBytes_lift [Labels] {m0 : MachineData} {d : DataMem}
    (hstk : StackOk m0 verifyBytesStack)
    (hrc : BytesAt m0.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
      Apart xmssRcAddr 192 (stackBelow m0 verifyBytesStack) (verifyBytesStack + 8))
    (hsame : SameOutside m0.dmem d (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack)) :
    BytesAt d xmssRcAddr rcBytes := fun j hj => by
  have hrcL : rcBytes.length = 192 := by
    rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
      Native.Keccak.Proof.length_wordsBytes]; rfl
  have hj192 : j < 192 := hrcL ▸ hj
  have ⟨_, _, _, hsbNw, _, _, _, _, _⟩ := frame_arith hstk
  obtain ⟨hB, hNw, hAp⟩ := hrc
  unfold NoWrap at hNw hsbNw; unfold Apart at hAp
  change xmssRcAddr.toNat + 192 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + (3552 + 8) ≤ xmssRcAddr.toNat at hAp
  rw [hsame _ (by
    change ¬ InRange (stackBelow m0 verifyBytesStack) 3552 (xmssRcAddr + BitVec.ofNat 64 j)
    rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
  exact hB j hj

/-- Bytes of `n <<< 24` (`n < 256`) match `be32 n.toUInt32` (`[0, 0, 0, n]`). -/
theorem byteOf_shl24 {n : Nat} (hn : n < 256) {j : Nat} (hj : j < 4) :
    byteOf (BitVec.ofNat 64 (n * 16777216)) j = (be32 n.toUInt32).getD j 0 := by
  rw [be32_small hn]
  apply UInt8.toNat_inj.mp
  interval_cases j <;> simp [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat'] <;> omega

/-- Region modified by the inner chain loop `.LVerifyBytes_6`:
`frm+136..192` (cur + adrs), `frm+200..576` (hasher + digest), and `[sb..frm)` (callee stack + ret slot). -/
def InnerMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 136#64) 56 p ∨ InRange (frm + 200#64) 376 p ∨ InRange sb 728 p

private theorem innerMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : InnerMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
    InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw hfrmNw
  change InRange (stackBelow m0 verifyBytesStack) 3552 p; rw [inRange_iff (by omega)]
  rcases h with h1 | h2 | h3
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega)] at h3; omega

private theorem innerMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : o < 136 ∨ (192 ≤ o ∧ o < 200) ∨ (576 ≤ o ∧ o < 2832)) :
    ¬ InnerMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw hfrmNw
  rintro (h1 | h2 | h3)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h3; omega

variable [Host] {k : Nat}

/-- One iteration of the inner chain loop `.LVerifyBytes_6` (`b10`..`b15`):
computes `cur' = th (pkB.take 20) (adrs 0 e i pos) cur` at `frm+136..156`, increments `r12` by
`16777216` (`(pos + 1) <<< 24`), and branches back to `b10Offset` if `pos + 1 < 3`, else falls
through to `b16Offset`. -/
private theorem inner_step_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st : MachineState} {i pos : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hi : i < 80) (hpos : pos < 3) (hcurL : cur.length = 20)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b10Offset))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hrbx : st.data.regs.get64 .rbx = stackBelow m0 vbFrameSize + 200#64)
    (hr15 : st.data.regs.get64 .r15 = (Labels.label "memset").toBitVec)
    (hr14 : st.data.regs.get64 .r14 = m0.regs.get64 .rsi)
    (hrbp : ∀ j < 4, byteOf (st.data.regs.get64 .rbp) j = sigB.getD j 0)
    (hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216))
    (hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216))
    (hcur : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 136#64) cur)
    (hsame0 : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (sigB.take 4).reverse
    let cur' := th (pkB.take 20) (adrs 0 e i.toUInt32 pos.toUInt32) cur
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + if pos + 1 < 3 then VerifyBytes.b10Offset else VerifyBytes.b16Offset) ∧
      rspOf st'.data = frm ∧
      st'.data.regs.get64 .rbx = frm + 200#64 ∧
      st'.data.regs.get64 .r15 = (Labels.label "memset").toBitVec ∧
      st'.data.regs.get64 .r14 = m0.regs.get64 .rsi ∧
      (∀ j < 4, byteOf (st'.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
      st'.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) ∧
      st'.data.regs.get64 .r12 = BitVec.ofNat 64 ((pos + 1) * 16777216) ∧
      BytesAt st'.data.dmem (frm + 136#64) cur' ∧
      SameOutside st.data.dmem st'.data.dmem (InnerMod frm sb) ∧
      Kept m0.dmem st'.data.dmem) st := by
  obtain ⟨hpkL, _, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, hgot, _, _, _, hpkB, hpkNw, hpkAp, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  unfold NoWrap at hsbNw hfrmNw hfrmM8Nw
  set pk := m0.regs.get64 .rsi
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  set e := u32Of (sigB.take 4).reverse
  set adrsB := adrs 0 e i.toUInt32 pos.toUInt32
  -- 1) b10 + memset(frm+200, 0, 344)
  let ret10 := Host.addrOf (k + VerifyBytes.b10Offset + VerifyBytes.b10.length)
  let env10 := Env.ofMachine st.data [(frmM8, 2840)] (fun _ => 0) ret10.toBitVec
  have hwf10 : env10.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm10 : Match env10 sB10 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, hr15, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b10_in_code (by decide) hp) vb_b10 hwf10 (fun _ _ => rfl) hpc hm10
    fun st10 hm10' hpc10 => ?_
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf10 p (hke p hp')
  have hsame10_0 : SameOutside st.data.dmem st10.data.dmem (InnerMod frm sb) := fun p hp' => by
    apply hm10'.get?_mem0 hwf10
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hb h1 h2; cases hb; apply hp')
    · right; right; rw [inRange_iff (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame10_sb : SameOutside m0.dmem st10.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame10_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hrsp10 : rspOf st10.data = frmM8 := (hm10'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx10 : st10.data.regs.get64 .rbx = frm + 200#64 := (keep hm10 hm10' .rbx rfl rfl).trans hrbx
  have hr15_10 : st10.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hm10'.regs .r15 _ rfl)
  have hr14_10 : st10.data.regs.get64 .r14 = pk := (keep hm10 hm10' .r14 rfl rfl).trans hr14
  have hrbp10 : ∀ j < 4, byteOf (st10.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [keep hm10 hm10' .rbp rfl rfl]; exact hrbp j hj
  have hr13_10 : st10.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (keep hm10 hm10' .r13 rfl rfl).trans hr13
  have hr12_10 : st10.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (keep hm10 hm10' .r12 rfl rfl).trans hr12
  have hadrs10 : BytesAt st10.data.dmem (frm + 160#64) adrsB := by
    apply bytesAt_of_get?; intro j hj
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [show frm + 160#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (168 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (160 + j) = 168 + j by omega]]
    rw [hm10'.mem 0 frmM8 2840 rfl (168 + j) (by omega)]
    have hflat : adrsB.getD j 0 =
        if j < 10 then 0
        else if j < 14 then sigB.getD (j - 10) 0
        else if j < 18 then (be32 i.toUInt32).getD (j - 14) 0
        else (be32 pos.toUInt32).getD (j - 18) 0 := by
      have hbeE : be32 e = sigB.take 4 := be32_u32Of_reverse (by simp [hsigL])
      have h10L : (List.replicate 9 (0 : UInt8) ++ [0]).length = 10 := rfl
      have h14L : (List.replicate 9 (0 : UInt8) ++ [0] ++ sigB.take 4).length = 14 := by simp [hsigL]
      have h18L : (List.replicate 9 (0 : UInt8) ++ [0] ++ sigB.take 4 ++ be32 i.toUInt32).length = 18 := by
        simp [hsigL, length_be32]
      simp only [adrsB, adrs, hbeE]
      by_cases h10 : j < 10
      · simp only [h10, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
        interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · simp only [h10, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), h10L, List.getElem?_take_of_lt (by omega)]
        · by_cases h18 : j < 18
          · simp only [h10, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h14L]
          · simp only [h10, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), h18L]
    rw [hflat]
    by_cases h8 : j < 8
    · rw [show memByte env10 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env10 (.lit 0)) j) by interval_cases j <;> rfl]
      simp only [show j < 10 by omega, ↓reduceIte]; sym_simp; interval_cases j <;> rfl
    · by_cases h10 : j < 10
      · rw [show memByte env10 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env10 (.lit 0)) (j - 8)) by interval_cases j <;> rfl]
        simp only [h10, ↓reduceIte]; sym_simp; interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · rw [show memByte env10 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .rbp))) (j - 10)) by interval_cases j <;> rfl]
          simp only [h10, h14, ↓reduceIte]
          have ht : byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .rbp))) (j - 10) = byteOf (env10.regs .rbp) (j - 10) := by
            sym_simp; apply UInt8.toNat_inj.mp; have := (env10.regs .rbp).isLt
            simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
            have : j - 10 < 4 := by omega
            interval_cases (j - 10) <;> omega
          rw [ht]; exact congrArg some (hrbp (j - 10) (by omega))
        · by_cases h18 : j < 18
          · rw [show memByte env10 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .r13))) (j - 14)) by interval_cases j <;> rfl]
            simp only [h10, h14, h18, ↓reduceIte]
            have ht : byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .r13))) (j - 14) = byteOf (env10.regs .r13) (j - 14) := by
              sym_simp; apply UInt8.toNat_inj.mp; have := (env10.regs .r13).isLt
              simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
              have : j - 14 < 4 := by omega
              interval_cases (j - 14) <;> omega
            rw [ht]; simp only [env10, Env.ofMachine_regs, hr13]
            exact congrArg some (byteOf_shl24 (by omega) (by omega))
          · rw [show memByte env10 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .r12))) (j - 18)) by interval_cases j <;> rfl]
            simp only [h10, h14, h18, ↓reduceIte]
            have ht : byteOf (Sym.eval env10 (.un .trunc .W32 (.reg .r12))) (j - 18) = byteOf (env10.regs .r12) (j - 18) := by
              sym_simp; apply UInt8.toNat_inj.mp; have := (env10.regs .r12).isLt
              simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
              have : j - 18 < 4 := by omega
              interval_cases (j - 18) <;> omega
            rw [ht]; simp only [env10, Env.ofMachine_regs, hr12]
            exact congrArg some (byteOf_shl24 (by omega) (by omega))
  have hcur10 : BytesAt st10.data.dmem (frm + 136#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [show frm + 136#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (144 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (136 + j) = 144 + j by omega]]
    rw [mem_unch_frm hm10' hwf10 rfl (by unfold NoWrap; omega) (by omega) (hall := by decide) (hno := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
    simp only [env10, Env.ofMachine_mem0,
      show frmM8 + BitVec.ofNat 64 (144 + j) = frm + 136#64 + BitVec.ofNat 64 j by
        rw [hfrmEq, addr_add, addr_add, show 8 + (136 + j) = 144 + j by omega]]
    exact hcur j hj
  have hrdi10 : st10.data.regs.get64 .rdi = frm + 200#64 := (hm10'.regs .rdi _ rfl).trans hrbx
  have hrsi10 : st10.data.regs.get64 .rsi = 0#64 := hm10'.regs .rsi _ rfl
  have hrdx10 : (st10.data.regs.get64 .rdx).toNat = 344 := by rw [hm10'.regs .rdx _ rfl]; rfl
  have hmsPre : XmssMemsetPre st10.data :=
    ⟨stackOk_callee hstk hke10 hrsp10 (by decide),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi10, hrdx10]; intro j hj; rw [addr_add]; exact hke10 _ (mapped_frm hstk _ (by omega)),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi10, hrdx10]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi10, hrdx10]; exact apart_frm_callee hstk hrsp10 (by decide) (by decide)⟩
  refine call_then hpc10 hmemset hmsPre fun st11a hpc11a hrsp11a hmsPost => ?_
  obtain ⟨_, hfil11a, hsame11a_10, hsav11a⟩ := hmsPost
  dsimp only [EthXmss.Model.X64.reg] at hfil11a hsame11a_10
  rw [hrdi10, hrdx10, hrsi10] at hfil11a; rw [hrdi10, hrdx10] at hsame11a_10
  have hke11a : Kept m0.dmem st11a.data.dmem := fun p hp' => hsav11a.2 p (hke10 p hp')
  have hsame11a_0 : SameOutside st.data.dmem st11a.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame11a_10 p (by
          rintro (h344 | h8)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp10 (by decide) h8
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame10_0 p hp']
  have hsame11a_sb : SameOutside m0.dmem st11a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame11a_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hpc11 : st11a.pc = Host.addrOf (k + VerifyBytes.b11Offset) := by
    rw [hpc11a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b10Offset + VerifyBytes.b10.length = VerifyBytes.b11Offset by decide]
  have hrsp11 : rspOf st11a.data = frm := by rw [hrsp11a, hrsp10, hfrmEq]
  have hrbx11 : st11a.data.regs.get64 .rbx = frm + 200#64 := (hsav11a.1 .rbx (by decide)).trans hrbx10
  have hr15_11 : st11a.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hsav11a.1 .r15 (by decide)).trans hr15_10
  have hr14_11 : st11a.data.regs.get64 .r14 = pk := (hsav11a.1 .r14 (by decide)).trans hr14_10
  have hrbp11 : ∀ j < 4, byteOf (st11a.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hsav11a.1 .rbp (by decide)]; exact hrbp10 j hj
  have hr13_11 : st11a.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (hsav11a.1 .r13 (by decide)).trans hr13_10
  have hr12_11 : st11a.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (hsav11a.1 .r12 (by decide)).trans hr12_10
  have hholds0 : HasherHolds (EthXmss.Model.X64.bytesOf st11a.data.dmem (frm + 200#64) 344) [] := by
    have := bytesOf_of_bytesAt hfil11a; rw [List.length_replicate] at this
    rw [this]; exact holds_new
  have hadrs11a : BytesAt st11a.data.dmem (frm + 160#64) adrsB := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame11a_10 _ (by
      rintro (h344 | h8)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
          addr_add, add_toNat (by omega)] at h344; omega
      · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp10 (by decide) h8
        rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega)]
    exact hadrs10 j hj
  have hcur11a : BytesAt st11a.data.dmem (frm + 136#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [hsame11a_10 _ (by
      rintro (h344 | h8)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
          addr_add, add_toNat (by omega)] at h344; omega
      · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp10 (by decide) h8
        rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega)]
    exact hcur10 j hj
  -- Helper: run one `b11/b12/b13` + `update` step preserving `InnerMod` and callee-saved regs.
  -- 2) b11 + update(frm+200, pk, 20)
  let ret11 := Host.addrOf (k + VerifyBytes.b11Offset + VerifyBytes.b11.length)
  let env11 := Env.ofMachine st11a.data [(frmM8, 2840)] (fun _ => 0) ret11.toBitVec
  have hwf11 : env11.WF := Env.wf_of ⟨⟨fun j hj => hke11a _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm11 : Match env11 sB11 st11a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp11.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b11_in_code (by decide) hp) vb_b11 hwf11 (fun _ _ => rfl) hpc11 hm11
    fun st11b hm11' hpc11b => ?_
  have hke11b : Kept m0.dmem st11b.data.dmem := fun p hp' => hm11'.kept hwf11 p (hke11a p hp')
  have hsame11b_a : SameOutside st11a.data.dmem st11b.data.dmem (InRange frmM8 8) :=
    same_region hm11' hwf11 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame11b_0 : SameOutside st.data.dmem st11b.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame11b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame11a_0 p hp']
  have hsame11b_sb : SameOutside m0.dmem st11b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame11b_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hrsp11b : rspOf st11b.data = frmM8 := (hm11'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi11b : st11b.data.regs.get64 .rdi = frm + 200#64 := (hm11'.regs .rdi _ rfl).trans hrbx11
  have hrsi11b : st11b.data.regs.get64 .rsi = pk := (hm11'.regs .rsi _ rfl).trans hr14_11
  have hrdx11b : (st11b.data.regs.get64 .rdx).toNat = 20 := by rw [hm11'.regs .rdx _ rfl]; rfl
  have hpk11b : BytesAt st11b.data.dmem pk (pkB.take 20) := fun j hj => by
    have hj20 : j < 20 := by simp [hpkL] at hj; exact hj
    rw [hsame11b_sb _ (by
      unfold NoWrap at hpkNw; unfold Apart at hpkAp
      change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3552 (pk + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact bytesAt_take 20 hpkB j hj
  have hupd1Pre : UpdatePre [] st11b.data := by
    refine ⟨by rw [hrdx11b]; decide, stackOk_callee hstk hke11b hrsp11b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame11b_sb, hrcNw, apart_sb_callee hstk hrsp11b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame11b_sb hgot hrsp11b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi11b]; intro j hj; rw [addr_add]; exact hke11b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi11b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi11b]; exact apart_frm_callee hstk hrsp11b (by decide) (by decide),
      by rw [hrdi11b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi11b, bytesOf_congr (d := st11a.data.dmem) fun j hj =>
            hsame11b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds0,
      by rw [hrsi11b, hrdx11b]; intro j hj; change (st11b.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true
         rw [hpk11b j (by simp [hpkL, hj])]; rfl,
      by rw [hrsi11b, hrdx11b]; unfold NoWrap at hpkNw ⊢; omega,
      by rw [hrsi11b, hrdx11b]
         have h := apart_sb_callee (s := Update.updateStack) hstk hrsp11b (by decide) hpkAp
         unfold Apart at h ⊢; omega,
      by rw [hrdi11b, hrsi11b, hrdx11b]
         have h : Apart pk 40 (frm + 200#64) 344 := apart_sb_frm hstk (o := 200) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc11b (hupdate []) hupd1Pre fun st12a hpc12a hrsp12a hupd1Post => ?_
  obtain ⟨hholds1, hsame12a_11b, hsav12a⟩ := hupd1Post
  rw [hrdi11b, hrsi11b, hrdx11b] at hholds1; rw [hrdi11b] at hsame12a_11b
  have hbytesPk : EthXmss.Model.X64.bytesOf st11b.data.dmem pk 20 = pkB.take 20 := by
    have := bytesOf_of_bytesAt hpk11b; rwa [show (pkB.take 20).length = 20 by simp [hpkL]] at this
  rw [hbytesPk, List.nil_append] at hholds1
  have hke12a : Kept m0.dmem st12a.data.dmem := fun p hp' => hsav12a.2 p (hke11b p hp')
  have hsame12a_0 : SameOutside st.data.dmem st12a.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame12a_11b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp11b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame11b_0 p hp']
  have hsame12a_sb : SameOutside m0.dmem st12a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame12a_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hpc12 : st12a.pc = Host.addrOf (k + VerifyBytes.b12Offset) := by
    rw [hpc12a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b11Offset + VerifyBytes.b11.length = VerifyBytes.b12Offset by decide]
  have hrsp12 : rspOf st12a.data = frm := by rw [hrsp12a, hrsp11b, hfrmEq]
  have hrbx12 : st12a.data.regs.get64 .rbx = frm + 200#64 := (hsav12a.1 .rbx (by decide)).trans ((keep hm11 hm11' .rbx rfl rfl).trans hrbx11)
  have hr15_12 : st12a.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hsav12a.1 .r15 (by decide)).trans ((keep hm11 hm11' .r15 rfl rfl).trans hr15_11)
  have hr14_12 : st12a.data.regs.get64 .r14 = pk := (hsav12a.1 .r14 (by decide)).trans ((keep hm11 hm11' .r14 rfl rfl).trans hr14_11)
  have hrbp12 : ∀ j < 4, byteOf (st12a.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hsav12a.1 .rbp (by decide), keep hm11 hm11' .rbp rfl rfl]; exact hrbp11 j hj
  have hr13_12 : st12a.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (hsav12a.1 .r13 (by decide)).trans ((keep hm11 hm11' .r13 rfl rfl).trans hr13_11)
  have hr12_12 : st12a.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (hsav12a.1 .r12 (by decide)).trans ((keep hm11 hm11' .r12 rfl rfl).trans hr12_11)
  -- 3) b12 + update(frm+200, frm+160, 22)
  let ret12 := Host.addrOf (k + VerifyBytes.b12Offset + VerifyBytes.b12.length)
  let env12 := Env.ofMachine st12a.data [(frmM8, 2840)] (fun _ => 0) ret12.toBitVec
  have hwf12 : env12.WF := Env.wf_of ⟨⟨fun j hj => hke12a _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm12 : Match env12 sB12 st12a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp12.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b12_in_code (by decide) hp) vb_b12 hwf12 (fun _ _ => rfl) hpc12 hm12
    fun st12b hm12' hpc12b => ?_
  have hke12b : Kept m0.dmem st12b.data.dmem := fun p hp' => hm12'.kept hwf12 p (hke12a p hp')
  have hsame12b_a : SameOutside st12a.data.dmem st12b.data.dmem (InRange frmM8 8) :=
    same_region hm12' hwf12 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame12b_0 : SameOutside st.data.dmem st12b.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame12b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame12a_0 p hp']
  have hsame12b_sb : SameOutside m0.dmem st12b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame12b_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hrsp12b : rspOf st12b.data = frmM8 := (hm12'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi12b : st12b.data.regs.get64 .rdi = frm + 200#64 := (hm12'.regs .rdi _ rfl).trans hrbx12
  have hrsi12b : st12b.data.regs.get64 .rsi = frm + 160#64 := by
    rw [hm12'.regs .rsi _ rfl]; sym_simp; rw [show env12.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdx12b : (st12b.data.regs.get64 .rdx).toNat = 22 := by rw [hm12'.regs .rdx _ rfl]; rfl
  have hadrs12b : BytesAt st12b.data.dmem (frm + 160#64) adrsB := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame12b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame12a_11b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
              addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp11b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame11b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hadrs11a j hj
  have hupd2Pre : UpdatePre (pkB.take 20) st12b.data := by
    refine ⟨by rw [hrdx12b]; decide, stackOk_callee hstk hke12b hrsp12b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame12b_sb, hrcNw, apart_sb_callee hstk hrsp12b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame12b_sb hgot hrsp12b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi12b]; intro j hj; rw [addr_add]; exact hke12b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi12b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi12b]; exact apart_frm_callee hstk hrsp12b (by decide) (by decide),
      by rw [hrdi12b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi12b, bytesOf_congr (d := st12a.data.dmem) fun j hj =>
            hsame12b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds1,
      by rw [hrsi12b, hrdx12b]; intro j hj; rw [addr_add]; exact hke12b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi12b, hrdx12b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi12b, hrdx12b]; exact apart_frm_callee hstk hrsp12b (by decide) (by decide),
      by rw [hrdi12b, hrsi12b, hrdx12b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc12b (hupdate (pkB.take 20)) hupd2Pre fun st13a hpc13a hrsp13a hupd2Post => ?_
  obtain ⟨hholds2, hsame13a_12b, hsav13a⟩ := hupd2Post
  rw [hrdi12b, hrsi12b, hrdx12b] at hholds2; rw [hrdi12b] at hsame13a_12b
  have hbytesAdrs : EthXmss.Model.X64.bytesOf st12b.data.dmem (frm + 160#64) 22 = adrsB := by
    have := bytesOf_of_bytesAt hadrs12b; rwa [length_adrs] at this
  rw [hbytesAdrs] at hholds2
  have hke13a : Kept m0.dmem st13a.data.dmem := fun p hp' => hsav13a.2 p (hke12b p hp')
  have hsame13a_0 : SameOutside st.data.dmem st13a.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame13a_12b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp12b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame12b_0 p hp']
  have hsame13a_sb : SameOutside m0.dmem st13a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame13a_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hpc13 : st13a.pc = Host.addrOf (k + VerifyBytes.b13Offset) := by
    rw [hpc13a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b12Offset + VerifyBytes.b12.length = VerifyBytes.b13Offset by decide]
  have hrsp13 : rspOf st13a.data = frm := by rw [hrsp13a, hrsp12b, hfrmEq]
  have hrbx13 : st13a.data.regs.get64 .rbx = frm + 200#64 := (hsav13a.1 .rbx (by decide)).trans ((keep hm12 hm12' .rbx rfl rfl).trans hrbx12)
  have hr15_13 : st13a.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hsav13a.1 .r15 (by decide)).trans ((keep hm12 hm12' .r15 rfl rfl).trans hr15_12)
  have hr14_13 : st13a.data.regs.get64 .r14 = pk := (hsav13a.1 .r14 (by decide)).trans ((keep hm12 hm12' .r14 rfl rfl).trans hr14_12)
  have hrbp13 : ∀ j < 4, byteOf (st13a.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hsav13a.1 .rbp (by decide), keep hm12 hm12' .rbp rfl rfl]; exact hrbp12 j hj
  have hr13_13 : st13a.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (hsav13a.1 .r13 (by decide)).trans ((keep hm12 hm12' .r13 rfl rfl).trans hr13_12)
  have hr12_13 : st13a.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (hsav13a.1 .r12 (by decide)).trans ((keep hm12 hm12' .r12 rfl rfl).trans hr12_12)
  -- 4) b13 + update(frm+200, frm+136, 20)
  let ret13 := Host.addrOf (k + VerifyBytes.b13Offset + VerifyBytes.b13.length)
  let env13 := Env.ofMachine st13a.data [(frmM8, 2840)] (fun _ => 0) ret13.toBitVec
  have hwf13 : env13.WF := Env.wf_of ⟨⟨fun j hj => hke13a _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm13 : Match env13 sB13 st13a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp13.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b13_in_code (by decide) hp) vb_b13 hwf13 (fun _ _ => rfl) hpc13 hm13
    fun st13b hm13' hpc13b => ?_
  have hke13b : Kept m0.dmem st13b.data.dmem := fun p hp' => hm13'.kept hwf13 p (hke13a p hp')
  have hsame13b_a : SameOutside st13a.data.dmem st13b.data.dmem (InRange frmM8 8) :=
    same_region hm13' hwf13 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame13b_0 : SameOutside st.data.dmem st13b.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame13b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame13a_0 p hp']
  have hsame13b_sb : SameOutside m0.dmem st13b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame13b_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hrsp13b : rspOf st13b.data = frmM8 := (hm13'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi13b : st13b.data.regs.get64 .rdi = frm + 200#64 := (hm13'.regs .rdi _ rfl).trans hrbx13
  have hrsi13b : st13b.data.regs.get64 .rsi = frm + 136#64 := by
    rw [hm13'.regs .rsi _ rfl]; sym_simp; rw [show env13.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdx13b : (st13b.data.regs.get64 .rdx).toNat = 20 := by rw [hm13'.regs .rdx _ rfl]; rfl
  have hcur13b : BytesAt st13b.data.dmem (frm + 136#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [hsame13b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame13a_12b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
              addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp12b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame12b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame12a_11b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
              addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp11b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame11b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hcur11a j hj
  have hupd3Pre : UpdatePre (pkB.take 20 ++ adrsB) st13b.data := by
    refine ⟨by rw [hrdx13b]; decide, stackOk_callee hstk hke13b hrsp13b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame13b_sb, hrcNw, apart_sb_callee hstk hrsp13b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame13b_sb hgot hrsp13b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi13b]; intro j hj; rw [addr_add]; exact hke13b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi13b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi13b]; exact apart_frm_callee hstk hrsp13b (by decide) (by decide),
      by rw [hrdi13b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi13b, bytesOf_congr (d := st13a.data.dmem) fun j hj =>
            hsame13b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds2,
      by rw [hrsi13b, hrdx13b]; intro j hj; rw [addr_add]; exact hke13b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi13b, hrdx13b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi13b, hrdx13b]; exact apart_frm_callee hstk hrsp13b (by decide) (by decide),
      by rw [hrdi13b, hrsi13b, hrdx13b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc13b (hupdate (pkB.take 20 ++ adrsB)) hupd3Pre fun st14a hpc14a hrsp14a hupd3Post => ?_
  obtain ⟨hholds3, hsame14a_13b, hsav14a⟩ := hupd3Post
  rw [hrdi13b, hrsi13b, hrdx13b] at hholds3; rw [hrdi13b] at hsame14a_13b
  have hbytesCur : EthXmss.Model.X64.bytesOf st13b.data.dmem (frm + 136#64) 20 = cur := by
    have := bytesOf_of_bytesAt hcur13b; rwa [hcurL] at this
  rw [hbytesCur] at hholds3
  have hke14a : Kept m0.dmem st14a.data.dmem := fun p hp' => hsav14a.2 p (hke13b p hp')
  have hsame14a_0 : SameOutside st.data.dmem st14a.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame14a_13b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp13b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame13b_0 p hp']
  have hsame14a_sb : SameOutside m0.dmem st14a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame14a_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hpc14 : st14a.pc = Host.addrOf (k + VerifyBytes.b14Offset) := by
    rw [hpc14a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b13Offset + VerifyBytes.b13.length = VerifyBytes.b14Offset by decide]
  have hrsp14 : rspOf st14a.data = frm := by rw [hrsp14a, hrsp13b, hfrmEq]
  have hrbx14 : st14a.data.regs.get64 .rbx = frm + 200#64 := (hsav14a.1 .rbx (by decide)).trans ((keep hm13 hm13' .rbx rfl rfl).trans hrbx13)
  have hr15_14 : st14a.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hsav14a.1 .r15 (by decide)).trans ((keep hm13 hm13' .r15 rfl rfl).trans hr15_13)
  have hr14_14 : st14a.data.regs.get64 .r14 = pk := (hsav14a.1 .r14 (by decide)).trans ((keep hm13 hm13' .r14 rfl rfl).trans hr14_13)
  have hrbp14 : ∀ j < 4, byteOf (st14a.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hsav14a.1 .rbp (by decide), keep hm13 hm13' .rbp rfl rfl]; exact hrbp13 j hj
  have hr13_14 : st14a.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (hsav14a.1 .r13 (by decide)).trans ((keep hm13 hm13' .r13 rfl rfl).trans hr13_13)
  have hr12_14 : st14a.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (hsav14a.1 .r12 (by decide)).trans ((keep hm13 hm13' .r12 rfl rfl).trans hr12_13)
  -- 5) b14 + finalize(frm+544, frm+200)
  let ret14 := Host.addrOf (k + VerifyBytes.b14Offset + VerifyBytes.b14.length)
  let env14 := Env.ofMachine st14a.data [(frmM8, 2840)] (fun _ => 0) ret14.toBitVec
  have hwf14 : env14.WF := Env.wf_of ⟨⟨fun j hj => hke14a _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm14 : Match env14 sB14 st14a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp14.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b14_in_code (by decide) hp) vb_b14 hwf14 (fun _ _ => rfl) hpc14 hm14
    fun st14b hm14' hpc14b => ?_
  have hke14b : Kept m0.dmem st14b.data.dmem := fun p hp' => hm14'.kept hwf14 p (hke14a p hp')
  have hsame14b_a : SameOutside st14a.data.dmem st14b.data.dmem (InRange frmM8 8) :=
    same_region hm14' hwf14 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame14b_0 : SameOutside st.data.dmem st14b.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame14b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame14a_0 p hp']
  have hsame14b_sb : SameOutside m0.dmem st14b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame14b_0 p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
  have hrsp14b : rspOf st14b.data = frmM8 := (hm14'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi14b : st14b.data.regs.get64 .rdi = frm + 544#64 := by
    rw [hm14'.regs .rdi _ rfl]; sym_simp; rw [show env14.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi14b : st14b.data.regs.get64 .rsi = frm + 200#64 := (hm14'.regs .rsi _ rfl).trans hrbx14
  have hfinPre : FinalizePre (pkB.take 20 ++ adrsB ++ cur) st14b.data := by
    refine ⟨stackOk_callee hstk hke14b hrsp14b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame14b_sb, hrcNw, apart_sb_callee hstk hrsp14b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame14b_sb hgot hrsp14b (by decide) (by decide) (fun l hl p hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hp'; subst hl; subst hp'
        dsimp only; rw [hrsi14b]; exact apart_sb_frm hstk (by decide) (hgot.1 "memset" (by simp)).2.2.1),
      by rw [hrsi14b]; intro j hj; rw [addr_add]; exact hke14b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi14b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi14b]; exact apart_frm_callee hstk hrsp14b (by decide) (by decide),
      by rw [hrsi14b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrsi14b, bytesOf_congr (d := st14a.data.dmem) fun j hj =>
            hsame14b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds3,
      by rw [hrdi14b]; intro j hj; rw [addr_add]; exact hke14b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi14b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi14b]; exact apart_frm_callee hstk hrsp14b (by decide) (by decide),
      by rw [hrsi14b, hrdi14b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc14b (hfinalize (pkB.take 20 ++ adrsB ++ cur)) hfinPre fun st15a hpc15a hrsp15a hfinPost => ?_
  obtain ⟨hdig15a, hsame15a_14b, hsav15a⟩ := hfinPost
  rw [hrdi14b] at hdig15a; rw [hrdi14b, hrsi14b] at hsame15a_14b
  have hke15a : Kept m0.dmem st15a.data.dmem := fun p hp' => hsav15a.2 p (hke14b p hp')
  have hsame15a_0 : SameOutside st.data.dmem st15a.data.dmem (InnerMod frm sb) := fun p hp' => by
    rw [hsame15a_14b p (by
          rintro (h32 | h344 | hstkF)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h32
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp14b (by decide) hstkF
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame14b_0 p hp']
  have hpc15 : st15a.pc = Host.addrOf (k + VerifyBytes.b15Offset) := by
    rw [hpc15a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b14Offset + VerifyBytes.b14.length = VerifyBytes.b15Offset by decide]
  have hrsp15 : rspOf st15a.data = frm := by rw [hrsp15a, hrsp14b, hfrmEq]
  have hrbx15 : st15a.data.regs.get64 .rbx = frm + 200#64 := (hsav15a.1 .rbx (by decide)).trans ((keep hm14 hm14' .rbx rfl rfl).trans hrbx14)
  have hr15_15 : st15a.data.regs.get64 .r15 = (Labels.label "memset").toBitVec := (hsav15a.1 .r15 (by decide)).trans ((keep hm14 hm14' .r15 rfl rfl).trans hr15_14)
  have hr14_15 : st15a.data.regs.get64 .r14 = pk := (hsav15a.1 .r14 (by decide)).trans ((keep hm14 hm14' .r14 rfl rfl).trans hr14_14)
  have hrbp15 : ∀ j < 4, byteOf (st15a.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hsav15a.1 .rbp (by decide), keep hm14 hm14' .rbp rfl rfl]; exact hrbp14 j hj
  have hr13_15 : st15a.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := (hsav15a.1 .r13 (by decide)).trans ((keep hm14 hm14' .r13 rfl rfl).trans hr13_14)
  have hr12_15 : st15a.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) := (hsav15a.1 .r12 (by decide)).trans ((keep hm14 hm14' .r12 rfl rfl).trans hr12_14)
  -- 6) b15: copy 20B from frm+544..564 to frm+136..156, add 16777216 to r12, cmp 50331648
  let env15 := Env.ofMachine st15a.data [(frmM8, 2840)]
  have hwf15 : env15.WF := Env.wf_of ⟨⟨fun j hj => hke15a _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm15 : Match env15 sB15 st15a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp15.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b15_in_code (by decide) hp) vb_b15 hwf15 nofun hpc15 hm15
    fun st15b hm15' hpc15b => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm15'.kept hwf15 p (hke15a p hp')⟩
  · have hcond : SBool.eval env15 (SBool.cmp CmpOp.eq Width.W64
        (Sym.bin BinOp.add Width.W64 (Sym.lit 16777216) (Sym.reg Reg64.r12)) (Sym.lit 50331648)).not =
        decide (pos + 1 < 3) := by
      sym_simp; rw [show env15.regs .r12 = BitVec.ofNat 64 (pos * 16777216) from hr12_15]
      interval_cases pos <;> decide
    simp only [PcOk] at hpc15b; rw [hcond] at hpc15b
    by_cases hlt : pos + 1 < 3
    · simp only [hlt, decide_true, ↓reduceIte] at hpc15b ⊢
      exact hpc15b.trans (hp.label VerifyBytes.label_6_at)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc15b ⊢
      rw [hpc15b, Nat.add_assoc, show VerifyBytes.b15Offset + VerifyBytes.b15.length = VerifyBytes.b16Offset by decide]
  · exact (hm15'.regs .rsp _ rfl).trans hfrmEq.symm
  · exact (keep hm15 hm15' .rbx rfl rfl).trans hrbx15
  · exact (keep hm15 hm15' .r15 rfl rfl).trans hr15_15
  · exact (keep hm15 hm15' .r14 rfl rfl).trans hr14_15
  · intro j hj; rw [keep hm15 hm15' .rbp rfl rfl]; exact hrbp15 j hj
  · exact (keep hm15 hm15' .r13 rfl rfl).trans hr13_15
  · rw [hm15'.regs .r12 _ rfl]; sym_simp
    rw [show env15.regs .r12 = BitVec.ofNat 64 (pos * 16777216) from hr12_15,
      ← BitVec.ofNat_add, show 16777216 + pos * 16777216 = (pos + 1) * 16777216 by omega]
  · apply bytesAt_of_get?; intro j hj
    have hj20 : j < 20 := by rw [length_th] at hj; exact hj
    rw [show frm + 136#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (144 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (136 + j) = 144 + j by omega]]
    rw [hm15'.mem 0 frmM8 2840 rfl (144 + j) (by omega)]
    have hth : (th (pkB.take 20) adrsB cur).getD j 0 = (hashBytes (pkB.take 20 ++ adrsB ++ cur)).getD j 0 := by
      simp only [th, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj20]
    rw [hth]
    have hget552 : ∀ t < 20, env15.mem0.get? (frmM8 + BitVec.ofNat 64 (552 + t)) =
        some ((hashBytes (pkB.take 20 ++ adrsB ++ cur)).getD t 0) := fun t ht => by
      simp only [env15, Env.ofMachine_mem0,
        show frmM8 + BitVec.ofNat 64 (552 + t) = frm + 544#64 + BitVec.ofNat 64 t by
          rw [hfrmEq, addr_add, addr_add, show 8 + (544 + t) = 552 + t by omega]]
      exact get?_of_bytesAt hdig15a (by rw [XmssModel.length_hashBytes]; omega)
    by_cases h8 : j < 8
    · rw [show memByte env15 _ 0 frmM8 (144 + j) = some (byteOf (Sym.eval env15 (.load 0 552 8)) j) by interval_cases j <;> rfl]
      sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env15) (r := 0) (off := 552) (n := 8) h8 (by decide),
        show env15.base 0 = frmM8 from rfl, hget552 j hj20, Option.getD_some]
    · by_cases h16 : j < 16
      · rw [show memByte env15 _ 0 frmM8 (144 + j) = some (byteOf (Sym.eval env15 (.load 0 560 8)) (j - 8)) by interval_cases j <;> rfl]
        sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env15) (r := 0) (off := 560) (n := 8) (by omega) (by decide),
          show env15.base 0 = frmM8 from rfl, show 560 + (j - 8) = 552 + j by omega, hget552 j hj20, Option.getD_some]
      · rw [show memByte env15 _ 0 frmM8 (144 + j) = some (byteOf (Sym.eval env15 (.load 0 568 4)) (j - 16)) by interval_cases j <;> rfl]
        sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env15) (r := 0) (off := 568) (n := 4) (by omega) (by decide),
          show env15.base 0 = frmM8 from rfl, show 568 + (j - 16) = 552 + j by omega, hget552 j hj20, Option.getD_some]
  · intro p hp'
    rw [hm15'.get?_mem0 hwf15 (by
          rintro ⟨w, hw, b, sz, hb, h1, h2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> (
            dsimp only at hb h1 h2; cases hb; apply hp'; left
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
    exact hsame15a_0 p hp'

/-- Full inner chain loop `.LVerifyBytes_6` + `b16`: walks `3 - start` steps from `start < 3`,
arriving at `.LVerifyBytes_7` (`b7Offset`) with `chain pp e i start (3 - start) v` at `frm+136`. -/
private theorem inner_loop_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB v : List UInt8} {m0 : MachineData} {st0 : MachineState} {i start : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hi : i < 80) (hstart : start < 3) (hvL : v.length = 20)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b10Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hrbx0 : st0.data.regs.get64 .rbx = stackBelow m0 vbFrameSize + 200#64)
    (hr15_0 : st0.data.regs.get64 .r15 = (Labels.label "memset").toBitVec)
    (hr14_0 : st0.data.regs.get64 .r14 = m0.regs.get64 .rsi)
    (hrbp0 : ∀ j < 4, byteOf (st0.data.regs.get64 .rbp) j = sigB.getD j 0)
    (hr13_0 : st0.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216))
    (hr12_0 : st0.data.regs.get64 .r12 = BitVec.ofNat 64 (start * 16777216))
    (hv0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 136#64) v)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (sigB.take 4).reverse
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b7Offset) ∧
      rspOf st.data = frm ∧
      st.data.regs.get64 .rbx = frm + 200#64 ∧
      st.data.regs.get64 .r15 = (Labels.label "memset").toBitVec ∧
      st.data.regs.get64 .r14 = m0.regs.get64 .rsi ∧
      (∀ j < 4, byteOf (st.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
      BytesAt st.data.dmem (frm + 136#64) (chain (pkB.take 20) e i start (3 - start) v) ∧
      SameOutside st0.data.dmem st.data.dmem (InnerMod frm sb) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  have hstk := hpre.2.2.2.1
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (sigB.take 4).reverse
  let Inv (pos : Nat) (st : MachineState) : Prop :=
    let cur := chain (pkB.take 20) e i start (pos - start) v
    start ≤ pos ∧ pos < 3 ∧ cur.length = 20 ∧
    st.pc = Host.addrOf (k + VerifyBytes.b10Offset) ∧
    rspOf st.data = frm ∧
    st.data.regs.get64 .rbx = frm + 200#64 ∧
    st.data.regs.get64 .r15 = (Labels.label "memset").toBitVec ∧
    st.data.regs.get64 .r14 = m0.regs.get64 .rsi ∧
    (∀ j < 4, byteOf (st.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
    st.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) ∧
    st.data.regs.get64 .r12 = BitVec.ofNat 64 (pos * 16777216) ∧
    BytesAt st.data.dmem (frm + 136#64) cur ∧
    SameOutside st0.data.dmem st.data.dmem (InnerMod frm sb) ∧
    Kept m0.dmem st.data.dmem
  have hchain_succ : ∀ pos, start ≤ pos →
      th (pkB.take 20) (adrs 0 e i.toUInt32 pos.toUInt32)
        (chain (pkB.take 20) e i start (pos - start) v) =
      chain (pkB.take 20) e i start (pos + 1 - start) v := fun pos hge => by
    unfold chain
    rw [show pos + 1 - start = (pos - start) + 1 by omega, List.range'_concat,
      List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul,
      show start + (pos - start) = pos by omega]
  have step : ∀ pos st, Inv pos st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + VerifyBytes.b7Offset) ∧ rspOf st'.data = frm ∧
          st'.data.regs.get64 .rbx = frm + 200#64 ∧
          st'.data.regs.get64 .r15 = (Labels.label "memset").toBitVec ∧
          st'.data.regs.get64 .r14 = m0.regs.get64 .rsi ∧
          (∀ j < 4, byteOf (st'.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
          BytesAt st'.data.dmem (frm + 136#64) (chain (pkB.take 20) e i start (3 - start) v) ∧
          SameOutside st0.data.dmem st'.data.dmem (InnerMod frm sb) ∧
          Kept m0.dmem st'.data.dmem) ∨ Inv (pos + 1) st') st := by
    intro pos st ⟨hge, hlt, hcurL, hpc, hrsp, hrbx, hr15, hr14, hrbp, hr13, hr12, hcur, hsame, hke⟩
    have hsame_m0 : SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame p (fun h => hp' (innerMod_in_sb hstk h)), hsame0 p hp']
    refine Eventually.bind (inner_step_spec hp hmemset hupdate hfinalize hpre hi hlt hcurL
        hpc hrsp hrbx hr15 hr14 hrbp hr13 hr12 hcur hsame_m0 hke)
      fun st1 ⟨hpc1, hrsp1, hrbx1, hr15_1, hr14_1, hrbp1, hr13_1, hr12_1, hcur1, hsame1, hke1⟩ => ?_
    rw [hchain_succ pos hge] at hcur1
    have hsame1_0 : SameOutside st0.data.dmem st1.data.dmem (InnerMod frm sb) := fun p hp' => by
      rw [hsame1 p hp', hsame p hp']
    by_cases hlt1 : pos + 1 < 3
    · simp only [hlt1, ↓reduceIte] at hpc1
      exact .done _ (.inr ⟨by omega, hlt1, by rw [← hchain_succ pos hge]; exact length_th _ _ _,
        hpc1, hrsp1, hrbx1, hr15_1, hr14_1, hrbp1, hr13_1, hr12_1, hcur1, hsame1_0, hke1⟩)
    · simp only [hlt1, ↓reduceIte] at hpc1
      have hpos3 : pos + 1 = 3 := by omega
      rw [hpos3] at hcur1
      refine exec_at (infix_of VerifyBytes.b16_in_code (by decide) hp) vb_b16 (Env.wf_nil _) nofun hpc1
        (match_nil _) fun st2 hm2 hpc2 => ?_
      have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (Env.wf_nil _) (by decide)
      refine .done _ (.inl ⟨by simp only [PcOk] at hpc2; exact hpc2.trans (hp.label VerifyBytes.label_7_at),
        (keep (match_nil _) hm2 .rsp rfl rfl).trans hrsp1,
        (keep (match_nil _) hm2 .rbx rfl rfl).trans hrbx1,
        (keep (match_nil _) hm2 .r15 rfl rfl).trans hr15_1,
        (keep (match_nil _) hm2 .r14 rfl rfl).trans hr14_1,
        fun j hj => by rw [keep (match_nil _) hm2 .rbp rfl rfl]; exact hrbp1 j hj,
        by rw [hd2]; exact hcur1, by rw [hd2]; exact hsame1_0, by rw [hd2]; exact hke1⟩)
  exact Sym.loop (fun μ st => ∃ pos, μ = 3 - pos ∧ Inv pos st)
    (fun _ _ ⟨pos, _, hI⟩ => Eventually.mono (step pos _ hI) fun st' h =>
      h.imp_right fun h' => ⟨3 - (pos + 1), by have := hI.2.1; omega, pos + 1, rfl, h'⟩)
    ⟨start, rfl, ⟨Nat.le_refl _, hstart, by simpa [chain_zero] using hvL,
      hpc0, hrsp0, hrbx0, hr15_0, hr14_0, hrbp0, hr13_0, hr12_0,
      by simpa [chain_zero] using hv0, fun _ _ => rfl, hke0⟩⟩

/-- Outer chain-loop invariant at `.LVerifyBytes_4` (`b8Offset`) for chain `i < 80`. -/
private def ChainOuterInv [Labels] (pkB sigB md : List UInt8) (m0 : MachineData)
    (i : Nat) (st : MachineState) : Prop :=
  let frm := stackBelow m0 vbFrameSize
  let sb := stackBelow m0 verifyBytesStack
  let e := u32Of (sigB.take 4).reverse
  let d := digits md
  st.pc = Host.addrOf (k + VerifyBytes.b8Offset) ∧ i < 80 ∧
  rspOf st.data = frm ∧
  st.data.regs.get64 .rax = BitVec.ofNat 64 i ∧
  st.data.regs.get64 .rbx = frm + 200#64 ∧
  st.data.regs.get64 .r15 = (Labels.label "memset").toBitVec ∧
  st.data.regs.get64 .r14 = m0.regs.get64 .rsi ∧
  (∀ j < 4, byteOf (st.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
  FrameSaved m0 st.data.dmem ∧
  BytesAt st.data.dmem (frm + 8#64) d ∧
  BytesAt st.data.dmem (frm + 88#64) (sigB.take 4) ∧
  BytesAt st.data.dmem (frm + 92#64) (sigB.take 4).reverse ∧
  WordAt st.data.dmem (frm + 104#64) (m0.regs.get64 .rcx + 1624#64) ∧
  WordAt st.data.dmem (frm + 112#64) (m0.regs.get64 .rcx + 24#64) ∧
  WordAt st.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
  WordAt st.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
  (∀ c < i, BytesAt st.data.dmem (frm + BitVec.ofNat 64 (1176 + 20 * c))
    (chain (pkB.take 20) e c (d.getD c 0).toNat (3 - (d.getD c 0).toNat) (slice sigB (24 + 20 * c) 20))) ∧
  SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
  Kept m0.dmem st.data.dmem

/-- Stage 4: executes all 80 WOTS chains (`.LVerifyBytes_4`..`.LVerifyBytes_7`), arriving at
`.LVerifyBytes_8` (`b17Offset`) with `(chainEnds pp e (digits md) sig.chainValues).flatten` at
`frm + 1176..2776`. -/
theorem stage4_chains_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b8Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hrax0 : st0.data.regs.get64 .rax = 0#64)
    (hrbx0 : st0.data.regs.get64 .rbx = stackBelow m0 vbFrameSize + 200#64)
    (hr15_0 : st0.data.regs.get64 .r15 = (Labels.label "memset").toBitVec)
    (hr14_0 : st0.data.regs.get64 .r14 = m0.regs.get64 .rsi)
    (hrbp0 : ∀ j < 4, byteOf (st0.data.regs.get64 .rbp) j = sigB.getD j 0)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hdig0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 8#64) (digits md))
    (hsig4_0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 88#64) (sigB.take 4))
    (hrev0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 92#64) (sigB.take 4).reverse)
    (hsig1624_0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 104#64) (m0.regs.get64 .rcx + 1624#64))
    (hsig24_0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 112#64) (m0.regs.get64 .rcx + 24#64))
    (hpkW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 128#64) (m0.regs.get64 .rsi))
    (hpk20W0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 1168#64) (m0.regs.get64 .rsi + 20#64))
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (sigB.take 4).reverse
    let ends := chainEnds (pkB.take 20) e (digits md) (Signature.fromBytes sigB).chainValues
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b17Offset) ∧
      rspOf st.data = frm ∧
      FrameSaved m0 st.data.dmem ∧
      BytesAt st.data.dmem (frm + 88#64) (sigB.take 4) ∧
      BytesAt st.data.dmem (frm + 92#64) (sigB.take 4).reverse ∧
      WordAt st.data.dmem (frm + 104#64) (m0.regs.get64 .rcx + 1624#64) ∧
      WordAt st.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
      WordAt st.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
      BytesAt st.data.dmem (frm + 1176#64) ends.flatten ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, _, _, _, _, _, _, _, _, _, _, _, _, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  unfold NoWrap at hsbNw hfrmNw hfrmM8Nw
  set pk := m0.regs.get64 .rsi
  set sig := m0.regs.get64 .rcx
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  set e := u32Of (sigB.take 4).reverse
  set d := digits md
  have hdL : d.length = 80 := length_digits md
  have hs4L : (sigB.take 4).length = 4 := by simp [hsigL]
  -- Helper: run `.LVerifyBytes_7` (`b7a` + `b7b`) from `b7Offset` to write chain end `i` and advance.
  have run_b7 : ∀ (i : Nat) (st : MachineState),
      i < 80 →
      st.pc = Host.addrOf (k + VerifyBytes.b7Offset) →
      rspOf st.data = frm →
      st.data.regs.get64 .rbx = frm + 200#64 →
      st.data.regs.get64 .r15 = (Labels.label "memset").toBitVec →
      st.data.regs.get64 .r14 = pk →
      (∀ j < 4, byteOf (st.data.regs.get64 .rbp) j = sigB.getD j 0) →
      FrameSaved m0 st.data.dmem →
      BytesAt st.data.dmem (frm + 8#64) d →
      BytesAt st.data.dmem (frm + 88#64) (sigB.take 4) →
      BytesAt st.data.dmem (frm + 92#64) (sigB.take 4).reverse →
      WordAt st.data.dmem (frm + 96#64) (BitVec.ofNat 64 i) →
      WordAt st.data.dmem (frm + 104#64) (sig + 1624#64) →
      WordAt st.data.dmem (frm + 112#64) (sig + 24#64) →
      WordAt st.data.dmem (frm + 120#64) (BitVec.ofNat 64 (5 * i)) →
      WordAt st.data.dmem (frm + 128#64) pk →
      WordAt st.data.dmem (frm + 1168#64) (pk + 20#64) →
      BytesAt st.data.dmem (frm + 136#64)
        (chain (pkB.take 20) e i (d.getD i 0).toNat (3 - (d.getD i 0).toNat) (slice sigB (24 + 20 * i) 20)) →
      (∀ c < i, BytesAt st.data.dmem (frm + BitVec.ofNat 64 (1176 + 20 * c))
        (chain (pkB.take 20) e c (d.getD c 0).toNat (3 - (d.getD c 0).toNat) (slice sigB (24 + 20 * c) 20))) →
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) →
      Kept m0.dmem st.data.dmem →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + VerifyBytes.b17Offset) ∧ rspOf st'.data = frm ∧
          FrameSaved m0 st'.data.dmem ∧
          BytesAt st'.data.dmem (frm + 88#64) (sigB.take 4) ∧
          BytesAt st'.data.dmem (frm + 92#64) (sigB.take 4).reverse ∧
          WordAt st'.data.dmem (frm + 104#64) (sig + 1624#64) ∧
          WordAt st'.data.dmem (frm + 128#64) pk ∧
          WordAt st'.data.dmem (frm + 1168#64) (pk + 20#64) ∧
          BytesAt st'.data.dmem (frm + 1176#64)
            (chainEnds (pkB.take 20) e d (Signature.fromBytes sigB).chainValues).flatten ∧
          SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
          Kept m0.dmem st'.data.dmem) ∨
        ChainOuterInv (k := k) pkB sigB md m0 (i + 1) st') st := by
    intro i st hi hpc hrsp hrbx hr15 hr14 hrbp hfs hdig hsig4 hrev hiW hsig1624 hsig24 h5iW hpkW hpk20W hcur hends hsame hke
    set val := chain (pkB.take 20) e i (d.getD i 0).toNat (3 - (d.getD i 0).toNat) (slice sigB (24 + 20 * i) 20)
    have hvalL : val.length = 20 := by
      have hlen_chain : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e i s st v).length = 20 := by
        intro s st; induction st generalizing s with
        | zero => intro v hv; simpa [chain_zero] using hv
        | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
      exact hlen_chain _ _ _ (by simp [slice, hsigL]; omega)
    -- b7a
    let env7a := Env.ofMachine st.data [(frmM8, 2840)]
    have hwf7a : env7a.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm7a : Match env7a sB7a st.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b7a_in_code (by decide) hp) vb_b7a hwf7a nofun hpc hm7a
      fun st7a hm7a' hpc7a => ?_
    have hke7a : Kept m0.dmem st7a.data.dmem := fun p hp' => hm7a'.kept hwf7a p (hke p hp')
    have hsame7a_0 : SameOutside st.data.dmem st7a.data.dmem (InRange (frmM8 + 216#64) 12) := fun p hp' => by
      apply hm7a'.get?_mem0 hwf7a
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (
        dsimp only at hb h1 h2; cases hb; apply hp'
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
    have hsame7a_sb : SameOutside m0.dmem st7a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame7a_0 p (fun h => hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsame p hp']
    have h7a_unch : ∀ {o : Nat}, (o < 208 ∨ (220 ≤ o ∧ o < 2832)) →
        st7a.data.dmem.get? (frm + BitVec.ofNat 64 o) = st.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun {o} ho =>
      hsame7a_0 _ (by
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
          show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (8 + o) by rw [hfrmEq, addr_add],
          add_toNat (by omega)]; omega)
    have hrsp7a : rspOf st7a.data = frm := (hm7a'.regs .rsp _ rfl).trans hfrmEq.symm
    have hrsi7a : st7a.data.regs.get64 .rsi = BitVec.ofNat 64 (5 * i) := by
      rw [hm7a'.regs .rsi _ rfl]; sym_simp
      have hw : WordAt env7a.mem0 (frmM8 + 128#64) (BitVec.ofNat 64 (5 * i)) := by
        simpa [env7a, Env.ofMachine_mem0, hfrmEq, addr_add] using h5iW
      exact load_of_wordAt (env := env7a) (r := 0) (off := 128) hw
    have hvalBytes : ∀ t < 20, env7a.mem0.get? (frmM8 + BitVec.ofNat 64 (144 + t)) = some (val.getD t 0) := fun t ht => by
      simp only [env7a, Env.ofMachine_mem0,
        show frmM8 + BitVec.ofNat 64 (144 + t) = frm + 136#64 + BitVec.ofNat 64 t by
          rw [hfrmEq, addr_add, addr_add, show 8 + (136 + t) = 144 + t by omega]]
      exact get?_of_bytesAt hcur (by omega)
    have hrcx7a : ∀ t < 8, byteOf (st7a.data.regs.get64 .rcx) t = val.getD t 0 := fun t ht => by
      rw [hm7a'.regs .rcx _ rfl]; sym_simp
      rw [EthXmss.Model.X64.Sym.byteOf_load (env := env7a) (r := 0) (off := 144) (n := 8) ht (by decide),
        show env7a.base 0 = frmM8 from rfl, hvalBytes t (by omega), Option.getD_some]
    have hrdx7a : ∀ t < 8, byteOf (st7a.data.regs.get64 .rdx) t = val.getD (8 + t) 0 := fun t ht => by
      rw [hm7a'.regs .rdx _ rfl]; sym_simp
      rw [EthXmss.Model.X64.Sym.byteOf_load (env := env7a) (r := 0) (off := 152) (n := 8) ht (by decide),
        show env7a.base 0 = frmM8 from rfl, show 152 + t = 144 + (8 + t) by omega,
        hvalBytes (8 + t) (by omega), Option.getD_some]
    have hrax7a : ∀ t < 4, byteOf (st7a.data.regs.get64 .rax) t = val.getD (16 + t) 0 := fun t ht => by
      rw [hm7a'.regs .rax _ rfl]; sym_simp
      rw [EthXmss.Model.X64.Sym.byteOf_load (env := env7a) (r := 0) (off := 160) (n := 4) ht (by decide),
        show env7a.base 0 = frmM8 from rfl, show 160 + t = 144 + (16 + t) by omega,
        hvalBytes (16 + t) (by omega), Option.getD_some]
    -- b7b
    let pSlot := frm + BitVec.ofNat 64 (1176 + 20 * i)
    have hpSlotN : pSlot.toNat = frm.toNat + (1176 + 20 * i) := add_toNat (by omega)
    let env7b := Env.ofMachine st7a.data [(frm, 1176), (pSlot, 20)]
    have hwf7b : env7b.WF := Env.wf_of
      ⟨⟨fun j hj => hke7a _ (mapped_frm hstk j (by omega)), by dsimp only; unfold NoWrap; omega⟩,
       ⟨fun j hj => by rw [addr_add]; exact hke7a _ (mapped_frm hstk _ (by omega)), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
    have hm7b : Match env7b sB7b st7a.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hrsp7a.trans (BitVec.add_zero frm).symm, trivial⟩ trivial trivial
      ⟨by sym_simp
          simp only [Env.ofMachine_regs, Env.ofMachine_regions, hrsi7a, Env.base,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some, pSlot]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
              show BitVec.ofNat 64 (5 * i) * 4#64 = BitVec.ofNat 64 (20 * i) by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega,
              BitVec.ofNat_add, BitVec.add_comm (1176#64 : BitVec 64), ← BitVec.add_assoc frm,
              BitVec.add_assoc (frm + BitVec.ofNat 64 (20 * i)),
              show (1176#64 : BitVec 64) + BitVec.ofInt 64 (-1176) = 0#64 by decide, BitVec.add_zero], trivial⟩
    have hpc7a' : st7a.pc = Host.addrOf (k + (VerifyBytes.b7Offset + 7)) := by
      simp only [PcOk] at hpc7a; rw [hpc7a, Nat.add_assoc]; rfl
    have hldI : env7b.load 0 96 8 = BitVec.ofNat 64 i := by
      have hw : WordAt env7b.mem0 (frm + 96#64) (BitVec.ofNat 64 i) := fun j hj => by
        simp only [List.length_map, List.length_range] at hj
        simp only [env7b, Env.ofMachine_mem0, addr_add]
        rw [h7a_unch (o := 96 + j) (by omega), ← addr_add]; exact hiW j (by simp [hj])
      exact load_of_wordAt (env := env7b) (r := 0) (off := 96) hw
    refine exec_at (infix_of b7b_in_code (by decide) hp) vb_b7b hwf7b nofun hpc7a' hm7b
      fun st7b hm7b' hpc7b => ?_
    have hke7b : Kept m0.dmem st7b.data.dmem := fun p hp' => hm7b'.kept hwf7b p (hke7a p hp')
    have hsame7b_a : SameOutside st7a.data.dmem st7b.data.dmem (InRange pSlot 20) :=
      same_region hm7b' hwf7b (r := 1) (lim := 20) rfl (by decide) (by decide)
    have hsame7b_sb : SameOutside m0.dmem st7b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame7b_a p (fun h => hp' (by
            rw [inRange_iff (by omega), hpSlotN] at h
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsame7a_sb p hp']
    have h7b_unch : ∀ {o : Nat}, (o < 208 ∨ (220 ≤ o ∧ o < 1176) ∨ (1176 + 20 * (i + 1) ≤ o ∧ o < 2832)) →
        st7b.data.dmem.get? (frm + BitVec.ofNat 64 o) = st.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun {o} ho => by
      rw [hsame7b_a _ (by rw [inRange_iff (by omega), hpSlotN, add_toNat (by omega)]; omega), h7a_unch (by omega)]
    have hslotI : BytesAt st7b.data.dmem pSlot val := by
      apply bytesAt_of_get?; intro t ht
      have ht20 : t < 20 := hvalL ▸ ht
      rw [hm7b'.mem 1 pSlot 20 rfl t ht20]
      by_cases h8 : t < 8
      · rw [show memByte env7b _ 1 pSlot t = some (byteOf (Sym.eval env7b (.reg .rcx)) t) by interval_cases t <;> rfl]
        exact congrArg some (hrcx7a t h8)
      · by_cases h16 : t < 16
        · rw [show memByte env7b _ 1 pSlot t = some (byteOf (Sym.eval env7b (.reg .rdx)) (t - 8)) by interval_cases t <;> rfl]
          exact congrArg some (by have := hrdx7a (t - 8) (by omega); rwa [show 8 + (t - 8) = t by omega] at this)
        · rw [show memByte env7b _ 1 pSlot t = some (byteOf (Sym.eval env7b (.un .trunc .W32 (.reg .rax))) (t - 16)) by interval_cases t <;> rfl]
          have ht4 : byteOf (Sym.eval env7b (.un .trunc .W32 (.reg .rax))) (t - 16) = byteOf (env7b.regs .rax) (t - 16) := by
            sym_simp; apply UInt8.toNat_inj.mp; have := (env7b.regs .rax).isLt
            simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
            have : t - 16 < 4 := by omega
            interval_cases (t - 16) <;> omega
          rw [ht4]; exact congrArg some (by have := hrax7a (t - 16) (by omega); rwa [show 16 + (t - 16) = t by omega] at this)
    have hends' : ∀ c < i + 1, BytesAt st7b.data.dmem (frm + BitVec.ofNat 64 (1176 + 20 * c))
        (chain (pkB.take 20) e c (d.getD c 0).toNat (3 - (d.getD c 0).toNat) (slice sigB (24 + 20 * c) 20)) := by
      intro c hc
      by_cases hci : c < i
      · intro t ht
        have ht20 : t < 20 := by
          have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e c s st v).length = 20 := by
            intro s st; induction st generalizing s with
            | zero => intro v hv; simpa [chain_zero] using hv
            | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
          rw [hl _ _ _ (by simp [slice, hsigL]; omega)] at ht; exact ht
        rw [hsame7b_a _ (by rw [inRange_iff (by omega), hpSlotN, addr_add, add_toNat (by omega)]; omega),
            hsame7a_0 _ (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
                addr_add, show frm + BitVec.ofNat 64 (1176 + 20 * c + t) = frmM8 + BitVec.ofNat 64 (8 + (1176 + 20 * c + t)) by
                  rw [hfrmEq, addr_add], add_toNat (by omega)]; omega)]
        exact hends c hci t ht
      · have hceq : c = i := by omega
        subst hceq; exact hslotI
    have liftW7 : ∀ (o : Nat) {v : BitVec 64}, (o < 200 ∨ o = 1168 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
        WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st7b.data.dmem (frm + BitVec.ofNat 64 o) v := by
      intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
      rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hw j (by simp [hj])
    have hfs7b : FrameSaved m0 st7b.data.dmem :=
      ⟨liftW7 2776 (by omega) hfs.1, liftW7 2784 (by omega) hfs.2.1, liftW7 2792 (by omega) hfs.2.2.1,
       liftW7 2800 (by omega) hfs.2.2.2.1, liftW7 2808 (by omega) hfs.2.2.2.2.1, liftW7 2816 (by omega) hfs.2.2.2.2.2.1,
       fun j hj => by rw [h7b_unch (by omega)]; exact hfs.2.2.2.2.2.2.1 j hj,
       liftW7 192 (by omega) hfs.2.2.2.2.2.2.2⟩
    have hcond : SBool.eval env7b (SBool.cmp CmpOp.eq Width.W64
        (Sym.bin BinOp.add Width.W64 (Sym.load 0 96 8) (Sym.lit 1)) (Sym.lit 80)) = decide (i + 1 = 80) := by
      sym_simp; rw [hldI, ← BitVec.ofNat_add]
      by_cases h80 : i + 1 = 80
      · rw [h80]; decide
      · simp only [h80, decide_false, beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
    simp only [PcOk] at hpc7b; rw [hcond] at hpc7b
    by_cases h80 : i + 1 = 80
    · simp only [h80, decide_true, ↓reduceIte] at hpc7b
      have hflat : BytesAt st7b.data.dmem (frm + 1176#64)
          (chainEnds (pkB.take 20) e d (Signature.fromBytes sigB).chainValues).flatten := by
        have hlen_each : ∀ x ∈ chainEnds (pkB.take 20) e d (Signature.fromBytes sigB).chainValues, x.length = 20 := by
          intro x hx; simp only [chainEnds, List.mem_map, List.mem_range] at hx
          obtain ⟨c, hc, rfl⟩ := hx
          have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e c s st v).length = 20 := by
            intro s st; induction st generalizing s with
            | zero => intro v hv; simpa [chain_zero] using hv
            | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
          refine hl _ _ _ ?_
          simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hc, Option.map_some, Option.getD_some, slice, List.length_take,
            List.length_drop, hsigL]; omega
        have hflatL : (chainEnds (pkB.take 20) e d (Signature.fromBytes sigB).chainValues).flatten.length = 1600 := by
          rw [List.length_flatten, List.map_congr_left (g := fun _ => 20) (fun x hx => hlen_each x hx),
            List.map_const', List.sum_replicate, smul_eq_mul]; simp [chainEnds]
        apply bytesAt_of_get?; intro p hp'
        have hp1600 : p < 1600 := hflatL ▸ hp'
        have hc : p / 20 < 80 := by omega
        have ht : p % 20 < 20 := by omega
        have hvalAt := hends' (p / 20) (by omega) (p % 20) (by
          have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e (p / 20) s st v).length = 20 := by
            intro s st; induction st generalizing s with
            | zero => intro v hv; simpa [chain_zero] using hv
            | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
          rw [hl _ _ _ (by simp [slice, hsigL]; omega)]; exact ht)
        rw [show frm + 1176#64 + BitVec.ofNat 64 p = frm + BitVec.ofNat 64 (1176 + 20 * (p / 20)) + BitVec.ofNat 64 (p % 20) by
          rw [addr_add, addr_add, show 1176 + p = 1176 + 20 * (p / 20) + p % 20 by omega]]
        rw [hvalAt]; congr 1
        have hflatGet : ∀ (ls : List (List UInt8)) (k : Nat), (∀ l ∈ ls, l.length = 20) → k < 20 * ls.length →
            ls.flatten.getD k 0 = (ls.getD (k / 20) []).getD (k % 20) 0 := by
          intro ls; induction ls with
          | nil => intro k _ hk; simp at hk
          | cons a t ih =>
            intro k hall hk
            have ha : a.length = 20 := hall a (by simp)
            by_cases hk20 : k < 20
            · simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (ha.symm ▸ hk20), show k / 20 = 0 by omega,
                show k % 20 = k by omega, List.getElem?_cons_zero, Option.getD_some]
            · simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (show a.length ≤ k by omega), ha]
              have hrec := ih (k - 20) (fun l hl => hall l (by simp [hl])) (by simp at hk; omega)
              simp only [List.getD_eq_getElem?_getD] at hrec
              rw [hrec, show k / 20 = (k - 20) / 20 + 1 by omega, List.getElem?_cons_succ,
                show k % 20 = (k - 20) % 20 by omega]
        rw [hflatGet _ p hlen_each (by simp [chainEnds]; omega)]
        simp only [chainEnds, Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hc, Option.map_some, Option.getD_some]
        have hcl : p % 20 < (chain (pkB.take 20) e (p / 20) (d[p / 20]?.getD 0).toNat
            (3 - (d[p / 20]?.getD 0).toNat) (slice sigB (24 + 20 * (p / 20)) 20)).length := by
          have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e (p / 20) s st v).length = 20 := by
            intro s st; induction st generalizing s with
            | zero => intro v hv; simpa [chain_zero] using hv
            | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
          rw [hl _ _ _ (by simp [slice, hsigL]; omega)]; exact ht
        rw [List.getElem?_eq_getElem hcl]; rfl
      refine .done _ (.inl ⟨hpc7b.trans (hp.label VerifyBytes.label_8_at),
        (hm7b'.regs .rsp _ rfl).trans (BitVec.add_zero frm), hfs7b,
        fun j hj => by have : j < 4 := hs4L ▸ hj; rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hsig4 j hj,
        fun j hj => by have : j < 4 := by simp [hs4L] at hj; exact hj
                       rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hrev j hj,
        liftW7 104 (by omega) hsig1624, liftW7 128 (by omega) hpkW, liftW7 1168 (by omega) hpk20W,
        hflat, hsame7b_sb, hke7b⟩)
    · simp only [h80, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc7b
      refine .done _ (.inr ⟨by rw [hpc7b, Nat.add_assoc, show VerifyBytes.b7Offset + 7 + b7b.length = VerifyBytes.b8Offset by decide],
        by omega, (hm7b'.regs .rsp _ rfl).trans (BitVec.add_zero frm),
        by rw [hm7b'.regs .rax _ rfl]; sym_simp; rw [hldI, ← BitVec.ofNat_add],
        (keep hm7b hm7b' .rbx rfl rfl).trans ((keep hm7a hm7a' .rbx rfl rfl).trans hrbx),
        (keep hm7b hm7b' .r15 rfl rfl).trans ((keep hm7a hm7a' .r15 rfl rfl).trans hr15),
        (keep hm7b hm7b' .r14 rfl rfl).trans ((keep hm7a hm7a' .r14 rfl rfl).trans hr14),
        fun j hj => by rw [keep hm7b hm7b' .rbp rfl rfl, keep hm7a hm7a' .rbp rfl rfl]; exact hrbp j hj,
        hfs7b,
        fun j hj => by have : j < 80 := hdL ▸ hj; rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hdig j hj,
        fun j hj => by have : j < 4 := hs4L ▸ hj; rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hsig4 j hj,
        fun j hj => by have : j < 4 := by simp [hs4L] at hj; exact hj
                       rw [addr_add, h7b_unch (by omega), ← addr_add]; exact hrev j hj,
        liftW7 104 (by omega) hsig1624, liftW7 112 (by omega) hsig24, liftW7 128 (by omega) hpkW,
        liftW7 1168 (by omega) hpk20W, hends', hsame7b_sb, hke7b⟩)
  -- Outer loop step: `b8a` -> `b8b` -> `b8c` -> (`d[i] = 3` ? `b7` : `b9` -> `inner_loop` -> `b7`).
  have step : ∀ i st, ChainOuterInv (k := k) pkB sigB md m0 i st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + VerifyBytes.b17Offset) ∧ rspOf st'.data = frm ∧
          FrameSaved m0 st'.data.dmem ∧
          BytesAt st'.data.dmem (frm + 88#64) (sigB.take 4) ∧
          BytesAt st'.data.dmem (frm + 92#64) (sigB.take 4).reverse ∧
          WordAt st'.data.dmem (frm + 104#64) (sig + 1624#64) ∧
          WordAt st'.data.dmem (frm + 128#64) pk ∧
          WordAt st'.data.dmem (frm + 1168#64) (pk + 20#64) ∧
          BytesAt st'.data.dmem (frm + 1176#64)
            (chainEnds (pkB.take 20) e d (Signature.fromBytes sigB).chainValues).flatten ∧
          SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
          Kept m0.dmem st'.data.dmem) ∨
        ChainOuterInv (k := k) pkB sigB md m0 (i + 1) st') st := by
    intro i st ⟨hpc, hi, hrsp, hrax, hrbx, hr15, hr14, hrbp, hfs, hdig, hsig4, hrev,
      hsig1624, hsig24, hpkW, hpk20W, hends, hsame, hke⟩
    -- 1) b8a: load d[i] into r12
    let pDig := frm + BitVec.ofNat 64 (8 + i)
    have hpDigN : pDig.toNat = frm.toNat + (8 + i) := add_toNat (by omega)
    let env8a := Env.ofMachine st.data [(pDig, 1)]
    have hwf8a : env8a.WF := Env.wf_of
      ⟨⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact hke _ (mapped_frm hstk _ (by omega)),
        by unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm8a : Match env8a sB8a st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
      ⟨by sym_simp
          simp only [Env.ofMachine_regs, Env.ofMachine_regions, hrax, Env.base,
            List.getElem?_cons_zero, Option.map_some, Option.getD_some, pDig]
          rw [show st.data.regs.get64 .rsp = frm from hrsp, BitVec.add_assoc,
            BitVec.add_comm (BitVec.ofNat 64 i) 8#64, ← BitVec.ofNat_add]
          exact (BitVec.add_zero _).symm, trivial⟩
    refine exec_at (infix_of b8a_in_code (by decide) hp) vb_b8a hwf8a nofun hpc hm8a
      fun st8a hm8a' hpc8a => ?_
    have hd8a : st8a.data.dmem = st.data.dmem := hm8a'.dmem_eq hwf8a (by decide)
    have hr12_8a : st8a.data.regs.get64 .r12 = BitVec.ofNat 64 (d.getD i 0).toNat := by
      rw [hm8a'.regs .r12 _ rfl]; sym_simp; rw [load1_eq env8a rfl]
      have hdig' : BytesAt st.data.dmem (frm + 8#64) d := hdig
      have hgi : st.data.dmem.get? (frm + 8#64 + BitVec.ofNat 64 i) = some (d.getD i 0) :=
        get?_of_bytesAt hdig' (by omega)
      simp only [env8a, Env.ofMachine_mem0, BitVec.add_zero, pDig,
        show frm + BitVec.ofNat 64 (8 + i) = frm + 8#64 + BitVec.ofNat 64 i by rw [addr_add],
        hgi, Option.getD_some]
      apply BitVec.eq_of_toNat_eq; have hlt := (d.getD i 0).toNat_lt
      simp only [ext, low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat, Nat.reducePow]; omega
    -- 2) b8b: store 96(%rsp)=i, rsi=5*i, rdx=sig+24
    let env8b := Env.ofMachine st8a.data [(frmM8, 2840)]
    have hwf8b : env8b.WF := Env.wf_of ⟨⟨fun j hj => by simp only [env8b, Env.ofMachine_mem0, hd8a]; exact hke _ (mapped_frmM8 hstk j hj),
      by dsimp only; unfold NoWrap; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm8b : Match env8b sB8b st8a.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨((keep hm8a hm8a' .rsp rfl rfl).trans hrsp).trans hfrmEq, trivial⟩ trivial trivial trivial
    have hpc8a' : st8a.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 2)) := by
      simp only [PcOk] at hpc8a; rw [hpc8a, Nat.add_assoc]; rfl
    have hldSig24 : env8b.load 0 120 8 = sig + 24#64 := by
      have hsig24' : WordAt st.data.dmem (frm + 112#64) (sig + 24#64) := hsig24
      have hw : WordAt env8b.mem0 (frmM8 + 120#64) (sig + 24#64) := by
        simpa [env8b, Env.ofMachine_mem0, hd8a, hfrmEq, addr_add] using hsig24'
      exact load_of_wordAt (env := env8b) (r := 0) (off := 120) hw
    refine exec_at (infix_of b8b_in_code (by decide) hp) vb_b8b hwf8b nofun hpc8a' hm8b
      fun st8b hm8b' hpc8b => ?_
    have hke8b : Kept m0.dmem st8b.data.dmem := fun p hp' => hm8b'.kept hwf8b p (by simp only [env8b, Env.ofMachine_mem0, hd8a]; exact hke p hp')
    have hsame8b_a : SameOutside st.data.dmem st8b.data.dmem (InRange (frmM8 + 104#64) 8) := fun p hp' => by
      rw [← hd8a]; apply hm8b'.get?_mem0 hwf8b
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      dsimp only at hb h1 h2; cases hb; apply hp'
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    have hsame8b_sb : SameOutside m0.dmem st8b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame8b_a p (fun h => hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsame p hp']
    have hrsp8b : rspOf st8b.data = frm := (hm8b'.regs .rsp _ rfl).trans hfrmEq.symm
    have hrsi8b : st8b.data.regs.get64 .rsi = BitVec.ofNat 64 (5 * i) := by
      rw [hm8b'.regs .rsi _ rfl]; sym_simp
      rw [show env8b.regs .rax = BitVec.ofNat 64 i from (keep hm8a hm8a' .rax rfl rfl).trans hrax]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrdx8b : st8b.data.regs.get64 .rdx = sig + 24#64 := (hm8b'.regs .rdx _ rfl).trans hldSig24
    have hr12_8b : st8b.data.regs.get64 .r12 = BitVec.ofNat 64 (d.getD i 0).toNat :=
      (keep hm8b hm8b' .r12 rfl rfl).trans hr12_8a
    have hiW_8b : WordAt st8b.data.dmem (frm + 96#64) (BitVec.ofNat 64 i) :=
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hm8b' (r := 0) (o := 104) rfl (by decide) rfl)
        ((keep hm8a hm8a' .rax rfl rfl).trans hrax))
    -- 3) b8c: copy 20B from sig+24+20*i to frm+136, store 120(%rsp)=5*i, branch if r12 > 2
    let pVal := sig + BitVec.ofNat 64 (24 + 20 * i)
    have hsigNw' : sig.toNat + 2264 ≤ 2 ^ 64 := hsigNw
    have hpValN : pVal.toNat = sig.toNat + (24 + 20 * i) := add_toNat (by omega)
    have hval8b : BytesAt st8b.data.dmem pVal (slice sigB (24 + 20 * i) 20) := fun j hj => by
      have hj20 : j < 20 := by simp [slice, hsigL] at hj; omega
      rw [hsame8b_sb _ (by
        unfold Apart at hsigAp
        change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp
        change ¬ InRange sb 3552 (pVal + BitVec.ofNat 64 j)
        rw [inRange_iff (by omega), add_toNat (by omega), hpValN]; omega)]
      simp only [pVal, addr_add, slice, List.getElem_take, List.getElem_drop]
      exact hsigB (24 + 20 * i + j) (by omega)
    let env8c := Env.ofMachine st8b.data [(frmM8, 2840), (pVal, 20)]
    have hapFmVal : Apart frmM8 2840 pVal 20 := by
      unfold Apart at hsigAp ⊢
      change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp; omega
    have hwf8c : env8c.WF := Env.wf_of
      ⟨⟨fun j hj => hke8b _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩,
       ⟨fun j hj => by change (st8b.data.dmem.get? (pVal + BitVec.ofNat 64 j)).isSome = true
                       rw [hval8b j (by simp [slice, hsigL]; omega)]; rfl,
        by dsimp only; unfold NoWrap; omega⟩, trivial⟩
      (List.pairwise_pair.mpr hapFmVal)
    have hm8c : Match env8c sB8c st8b.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hrsp8b.trans hfrmEq, trivial⟩ trivial trivial
      ⟨by sym_simp
          simp only [Env.ofMachine_regs, Env.ofMachine_regions, hrdx8b, hrsi8b, Env.base,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, pVal]
          rw [show BitVec.ofNat 64 (5 * i) * 4#64 = BitVec.ofNat 64 (20 * i) by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega,
              addr_add]
          exact (BitVec.add_zero _).symm, trivial⟩
    have hpc8b' : st8b.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 5)) := by
      simp only [PcOk] at hpc8b; rw [hpc8b, Nat.add_assoc]; rfl
    refine exec_at (infix_of b8c_in_code (by decide) hp) vb_b8c hwf8c nofun hpc8b' hm8c
      fun st8c hm8c' hpc8c => ?_
    have hke8c : Kept m0.dmem st8c.data.dmem := fun p hp' => hm8c'.kept hwf8c p (hke8b p hp')
    have hsame8c_b : SameOutside st8b.data.dmem st8c.data.dmem
        (fun p => InRange (frmM8 + 128#64) 8 p ∨ InRange (frmM8 + 144#64) 20 p) := fun p hp' => by
      apply hm8c'.get?_mem0 hwf8c
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> (
        dsimp only at hb h1 h2; cases hb; apply hp'
        first
        | (left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
        | (right; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))
    have hsame8c_sb : SameOutside m0.dmem st8c.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame8c_b p (by
            rintro (h | h) <;> (
              apply hp'; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
              change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsame8b_sb p hp']
    have h8c_unch : ∀ {o : Nat}, (o < 96 ∨ (104 ≤ o ∧ o < 120) ∨ (128 ≤ o ∧ o < 136) ∨ (156 ≤ o ∧ o < 2832)) →
        st8c.data.dmem.get? (frm + BitVec.ofNat 64 o) = st.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun {o} ho => by
      rw [show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (8 + o) by rw [hfrmEq, addr_add]]
      rw [hsame8c_b _ (by rintro (h | h) <;> (rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega)),
          hsame8b_a _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
          show frmM8 + BitVec.ofNat 64 (8 + o) = frm + BitVec.ofNat 64 o by rw [hfrmEq, addr_add]]
    have hcur8c : BytesAt st8c.data.dmem (frm + 136#64) (slice sigB (24 + 20 * i) 20) := by
      apply bytesAt_of_get?; intro t ht
      have ht20 : t < 20 := by simp [slice, hsigL] at ht; omega
      rw [show frm + 136#64 + BitVec.ofNat 64 t = frmM8 + BitVec.ofNat 64 (144 + t) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (136 + t) = 144 + t by omega]]
      rw [hm8c'.mem 0 frmM8 2840 rfl (144 + t) (by omega)]
      by_cases h8 : t < 8
      · rw [show memByte env8c _ 0 frmM8 (144 + t) = some (byteOf (Sym.eval env8c (.load 1 0 8)) t) by interval_cases t <;> rfl]
        exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hval8b (by decide) h8 (by simp [slice, hsigL]; omega), Nat.zero_add])
      · by_cases h16 : t < 16
        · rw [show memByte env8c _ 0 frmM8 (144 + t) = some (byteOf (Sym.eval env8c (.load 1 8 8)) (t - 8)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hval8b (by decide) (by omega) (by simp [slice, hsigL]; omega), show 8 + (t - 8) = t by omega])
        · rw [show memByte env8c _ 0 frmM8 (144 + t) = some (byteOf (Sym.eval env8c (.load 1 16 4)) (t - 16)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hval8b (by decide) (by omega) (by simp [slice, hsigL]; omega), show 16 + (t - 16) = t by omega])
    have hiW_8c : WordAt st8c.data.dmem (frm + 96#64) (BitVec.ofNat 64 i) := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [show frm + 96#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (104 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (96 + j) = 104 + j by omega]]
      rw [hsame8c_b _ (by rintro (h | h) <;> (rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega)),
          show frmM8 + BitVec.ofNat 64 (104 + j) = frm + 96#64 + BitVec.ofNat 64 j by
            rw [hfrmEq, addr_add, addr_add, show 8 + (96 + j) = 104 + j by omega]]
      exact hiW_8b j (by simp [hj])
    have h5iW_8c : WordAt st8c.data.dmem (frm + 120#64) (BitVec.ofNat 64 (5 * i)) :=
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hm8c' (r := 0) (o := 128) rfl (by decide) rfl) hrsi8b)
    have liftW8c : ∀ (o : Nat) {v : BitVec 64}, (o = 104 ∨ o = 112 ∨ o = 128 ∨ o = 192 ∨ o = 1168 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
        WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st8c.data.dmem (frm + BitVec.ofNat 64 o) v := by
      intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
      rw [addr_add, h8c_unch (by omega), ← addr_add]; exact hw j (by simp [hj])
    have hfs8c : FrameSaved m0 st8c.data.dmem :=
      ⟨liftW8c 2776 (by omega) hfs.1, liftW8c 2784 (by omega) hfs.2.1, liftW8c 2792 (by omega) hfs.2.2.1,
       liftW8c 2800 (by omega) hfs.2.2.2.1, liftW8c 2808 (by omega) hfs.2.2.2.2.1, liftW8c 2816 (by omega) hfs.2.2.2.2.2.1,
       fun j hj => by rw [h8c_unch (by omega)]; exact hfs.2.2.2.2.2.2.1 j hj,
       liftW8c 192 (by omega) hfs.2.2.2.2.2.2.2⟩
    have hrsp8c : rspOf st8c.data = frm := (hm8c'.regs .rsp _ rfl).trans hfrmEq.symm
    have hrbx8c : st8c.data.regs.get64 .rbx = frm + 200#64 :=
      (keep hm8c hm8c' .rbx rfl rfl).trans ((keep hm8b hm8b' .rbx rfl rfl).trans ((keep hm8a hm8a' .rbx rfl rfl).trans hrbx))
    have hr15_8c : st8c.data.regs.get64 .r15 = (Labels.label "memset").toBitVec :=
      (keep hm8c hm8c' .r15 rfl rfl).trans ((keep hm8b hm8b' .r15 rfl rfl).trans ((keep hm8a hm8a' .r15 rfl rfl).trans hr15))
    have hr14_8c : st8c.data.regs.get64 .r14 = pk :=
      (keep hm8c hm8c' .r14 rfl rfl).trans ((keep hm8b hm8b' .r14 rfl rfl).trans ((keep hm8a hm8a' .r14 rfl rfl).trans hr14))
    have hrbp8c : ∀ j < 4, byteOf (st8c.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
      rw [keep hm8c hm8c' .rbp rfl rfl, keep hm8b hm8b' .rbp rfl rfl, keep hm8a hm8a' .rbp rfl rfl]; exact hrbp j hj
    have hr12_8c : st8c.data.regs.get64 .r12 = BitVec.ofNat 64 (d.getD i 0).toNat :=
      (keep hm8c hm8c' .r12 rfl rfl).trans hr12_8b
    have hdiLt4 : (d.getD i 0).toNat < 4 := digits_getD_lt4 md hi
    have hcond : SBool.eval env8c ((SBool.cmp CmpOp.ult Width.W64 (Sym.reg Reg64.r12) (Sym.lit 2)).not.and
        (SBool.cmp CmpOp.eq Width.W64 (Sym.reg Reg64.r12) (Sym.lit 2)).not) = decide ((d.getD i 0).toNat = 3) := by
      sym_simp; rw [show env8c.regs .r12 = BitVec.ofNat 64 (d.getD i 0).toNat from hr12_8b]
      have h := hdiLt4; generalize (d.getD i 0).toNat = di at h ⊢
      interval_cases di <;> decide
    simp only [PcOk] at hpc8c; rw [hcond] at hpc8c
    by_cases hdi3 : (d.getD i 0).toNat = 3
    · simp only [hdi3, decide_true, ↓reduceIte] at hpc8c
      refine run_b7 i st8c hi (hpc8c.trans (hp.label VerifyBytes.label_7_at)) hrsp8c hrbx8c hr15_8c hr14_8c hrbp8c
        hfs8c
        (fun j hj => by have : j < 80 := hdL ▸ hj; rw [addr_add, h8c_unch (by omega), ← addr_add]; exact hdig j hj)
        (fun j hj => by have : j < 4 := hs4L ▸ hj; rw [addr_add, h8c_unch (by omega), ← addr_add]; exact hsig4 j hj)
        (fun j hj => by have : j < 4 := by simp [hs4L] at hj; exact hj
                        rw [addr_add, h8c_unch (by omega), ← addr_add]; exact hrev j hj)
        hiW_8c (liftW8c 104 (by omega) hsig1624) (liftW8c 112 (by omega) hsig24) h5iW_8c
        (liftW8c 128 (by omega) hpkW) (liftW8c 1168 (by omega) hpk20W)
        (by rw [hdi3, show 3 - 3 = 0 from rfl, chain_zero]; exact hcur8c)
        (fun c hc t ht => by
          have ht20 : t < 20 := by
            have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e c s st v).length = 20 := by
              intro s st; induction st generalizing s with
              | zero => intro v hv; simpa [chain_zero] using hv
              | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
            rw [hl _ _ _ (by simp [slice, hsigL]; omega)] at ht; exact ht
          rw [addr_add, h8c_unch (by omega), ← addr_add]; exact hends c hc t ht)
        hsame8c_sb hke8c
    · simp only [hdi3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc8c
      have hpc9 : st8c.pc = Host.addrOf (k + VerifyBytes.b9Offset) := by
        rw [hpc8c, Nat.add_assoc, show VerifyBytes.b8Offset + 5 + b8c.length = VerifyBytes.b9Offset by decide]
      -- Run b9 -> inner_loop_spec -> run_b7
      let env9 := Env.ofMachine st8c.data [(frmM8, 2840)]
      have hwf9 : env9.WF := Env.wf_of ⟨⟨fun j hj => hke8c _ (mapped_frmM8 hstk j hj), by unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_singleton _ _)
      have hm9 : Match env9 sB9 st8c.data := match_ofMachine ⟨rfl, trivial⟩
        ⟨hrsp8c.trans hfrmEq, trivial⟩ trivial trivial trivial
      have hldI9 : env9.load 0 104 8 = BitVec.ofNat 64 i := by
        have hw : WordAt env9.mem0 (frmM8 + 104#64) (BitVec.ofNat 64 i) := by
          simpa [env9, Env.ofMachine_mem0, hfrmEq, addr_add] using hiW_8c
        exact load_of_wordAt (env := env9) (r := 0) (off := 104) hw
      refine exec_at (infix_of VerifyBytes.b9_in_code (by decide) hp) vb_b9 hwf9 nofun hpc9 hm9
        fun st9 hm9' hpc9' => ?_
      have hd9 : st9.data.dmem = st8c.data.dmem := hm9'.dmem_eq hwf9 (by decide)
      have hshl24 : ∀ (x : Nat), x < 256 →
          ext .W32 (low .W32 (BitVec.ofNat 64 x) <<< shiftCount .W32 24#64) = BitVec.ofNat 64 (x * 16777216) := by
        intro x hx; apply BitVec.eq_of_toNat_eq
        simp [ext, low, shiftCount, shiftMask, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hr13_9 : st9.data.regs.get64 .r13 = BitVec.ofNat 64 (i * 16777216) := by
        rw [hm9'.regs .r13 _ rfl]; sym_simp; rw [hldI9]
        have htrunc : ext .W32 (low .W32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq; simp [ext, low, Width.bits, BitVec.toNat_ofNat]; omega
        rw [htrunc]; exact hshl24 i (by omega)
      have hr12_9 : st9.data.regs.get64 .r12 = BitVec.ofNat 64 ((d.getD i 0).toNat * 16777216) := by
        rw [hm9'.regs .r12 _ rfl]; sym_simp
        rw [show env9.regs .r12 = BitVec.ofNat 64 (d.getD i 0).toNat from hr12_8c]
        exact hshl24 _ (by omega)
      refine Eventually.bind (inner_loop_spec (v := slice sigB (24 + 20 * i) 20) hp hmemset hupdate hfinalize hpre hi (by omega)
          (by simp [slice, hsigL]; omega)
          (by simp only [PcOk] at hpc9'; rw [hpc9', Nat.add_assoc,
                show VerifyBytes.b9Offset + VerifyBytes.b9.length = VerifyBytes.b10Offset by decide])
          ((hm9'.regs .rsp _ rfl).trans hfrmEq.symm)
          ((keep hm9 hm9' .rbx rfl rfl).trans hrbx8c)
          ((keep hm9 hm9' .r15 rfl rfl).trans hr15_8c)
          ((keep hm9 hm9' .r14 rfl rfl).trans hr14_8c)
          (fun j hj => by rw [keep hm9 hm9' .rbp rfl rfl]; exact hrbp8c j hj)
          hr13_9 hr12_9 (by rw [hd9]; exact hcur8c) (by rw [hd9]; exact hsame8c_sb) (by rw [hd9]; exact hke8c))
        fun stL ⟨hpcL, hrspL, hrbxL, hr15L, hr14L, hrbpL, hcurL, hsameL, hkeL⟩ => ?_
      rw [hd9] at hsameL
      have hsameL_sb : SameOutside m0.dmem stL.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
        rw [hsameL p (fun h => hp' (innerMod_in_sb hstk h)), hsame8c_sb p hp']
      have liftWL : ∀ (o : Nat) {v : BitVec 64}, (o < 129 ∨ o = 192 ∨ (576 ≤ o ∧ o ≤ 2816)) →
          WordAt st8c.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt stL.data.dmem (frm + BitVec.ofNat 64 o) v := by
        intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
        rw [addr_add, hsameL _ (innerMod_disj_frm hstk (by omega)), ← addr_add]; exact hw j (by simp [hj])
      refine run_b7 i stL hi hpcL hrspL hrbxL hr15L hr14L hrbpL
        ⟨liftWL 2776 (by omega) hfs8c.1, liftWL 2784 (by omega) hfs8c.2.1, liftWL 2792 (by omega) hfs8c.2.2.1,
         liftWL 2800 (by omega) hfs8c.2.2.2.1, liftWL 2808 (by omega) hfs8c.2.2.2.2.1, liftWL 2816 (by omega) hfs8c.2.2.2.2.2.1,
         fun j hj => by rw [hsameL _ (innerMod_disj_frm hstk (by omega))]; exact hfs8c.2.2.2.2.2.2.1 j hj,
         liftWL 192 (by omega) hfs8c.2.2.2.2.2.2.2⟩
        (fun j hj => by have : j < 80 := hdL ▸ hj; rw [addr_add, hsameL _ (innerMod_disj_frm hstk (by omega)), h8c_unch (by omega), ← addr_add]; exact hdig j hj)
        (fun j hj => by have : j < 4 := hs4L ▸ hj; rw [addr_add, hsameL _ (innerMod_disj_frm hstk (by omega)), h8c_unch (by omega), ← addr_add]; exact hsig4 j hj)
        (fun j hj => by have : j < 4 := by simp [hs4L] at hj; exact hj
                        rw [addr_add, hsameL _ (innerMod_disj_frm hstk (by omega)), h8c_unch (by omega), ← addr_add]; exact hrev j hj)
        (liftWL 96 (by omega) hiW_8c) (liftWL 104 (by omega) (liftW8c 104 (by omega) hsig1624))
        (liftWL 112 (by omega) (liftW8c 112 (by omega) hsig24)) (liftWL 120 (by omega) h5iW_8c)
        (liftWL 128 (by omega) (liftW8c 128 (by omega) hpkW)) (liftWL 1168 (by omega) (liftW8c 1168 (by omega) hpk20W))
        hcurL
        (fun c hc t ht => by
          have ht20 : t < 20 := by
            have hl : ∀ s st v, v.length = 20 → (chain (pkB.take 20) e c s st v).length = 20 := by
              intro s st; induction st generalizing s with
              | zero => intro v hv; simpa [chain_zero] using hv
              | succ m ih => intro v hv; rw [chain_step]; exact ih (s + 1) _ (length_th _ _ _)
            rw [hl _ _ _ (by simp [slice, hsigL]; omega)] at ht; exact ht
          rw [addr_add, hsameL _ (innerMod_disj_frm hstk (by omega)), h8c_unch (by omega), ← addr_add]; exact hends c hc t ht)
        hsameL_sb hkeL
  exact Sym.loop (fun μ st => ∃ i, μ = 80 - i ∧ ChainOuterInv (k := k) pkB sigB md m0 i st)
    (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (step i _ hI) fun st' h =>
      h.imp_right fun h' => ⟨80 - (i + 1), by have := hI.2.1; omega, i + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc0, by decide, hrsp0, hrax0, hrbx0, hr15_0, hr14_0, hrbp0, hfs0, hdig0, hsig4_0, hrev0,
      hsig1624_0, hsig24_0, hpkW0, hpk20W0, fun _ hc => absurd hc (by omega), hsame0, hke0⟩⟩

end

end EthXmss.Proofs.X64.VerifyBytes

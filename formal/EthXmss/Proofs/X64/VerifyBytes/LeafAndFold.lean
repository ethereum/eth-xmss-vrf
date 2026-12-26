module

public import EthXmss.Proofs.X64.VerifyBytes.Chains

/-!
# Stages 5–6 of x86-64 `verify_bytes`: WOTS leaf hash (`.LVerifyBytes_8`), Merkle fold (`.LVerifyBytes_9`), and root `memcmp`
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

public section

private theorem b23a_in_code : b23a.IsInfixAt VerifyBytes.code VerifyBytes.b23Offset := by
  have h : b23a ++ VerifyBytes.b23.drop 8 = VerifyBytes.b23 := List.take_append_drop 8 _
  have := VerifyBytes.b23_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b23b_in_code : b23b.IsInfixAt VerifyBytes.code (VerifyBytes.b23Offset + 8) := by
  have h1 : VerifyBytes.b23.take 8 ++ VerifyBytes.b23.drop 8 = VerifyBytes.b23 := List.take_append_drop 8 _
  have h2 : b23b ++ (VerifyBytes.b23.drop 8).drop 13 = VerifyBytes.b23.drop 8 := List.take_append_drop 13 _
  have := VerifyBytes.b23_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b23.take 8).length = 8 by decide] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b23c_in_code : b23c.IsInfixAt VerifyBytes.code (VerifyBytes.b23Offset + 21) := by
  have h1 : VerifyBytes.b23.take 21 ++ b23c = VerifyBytes.b23 := List.take_append_drop 21 _
  have := VerifyBytes.b23_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b23.take 21).length = 21 by decide] at hd

private theorem byteOf_trunc32_bswap32 (v : BitVec 64) {j : Nat} (hj : j < 4) :
    byteOf (ext .W32 (low .W32 (bswapW .W32 v))) j = byteOf v (3 - j) := by
  have hbyte : ∀ (y : BitVec 64) (k : Nat), byteOf y k = UInt8.ofNat (y.extractLsb' (8 * k) 8).toNat := by
    intro y k; apply UInt8.toNat_inj.mp
    simp [byteOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  rw [hbyte, hbyte]; congr 1; apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 8 at hi
  interval_cases j <;> interval_cases i <;>
    (simp only [bswapW, bswap32, ext, low, Width.bits, BitVec.drop, BitVec.take,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceLT, decide_true, Bool.true_and];
     repeat rw [BitVec.getLsbD_append];
     simp)

private theorem byteOf_ofNat_eq_be32 {x : Nat} (hx : x < 2 ^ 32) {j : Nat} (hj : j < 4) :
    byteOf (BitVec.ofNat 64 x) (3 - j) = (be32 x.toUInt32).getD j 0 := by
  rw [getD_be32 _ hj]
  have hto : x.toUInt32.toNat = x := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]
  rw [hto]; apply UInt8.toNat_inj.mp
  simp only [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
  interval_cases j <;> simp only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow] <;> omega

/-- Region modified during Stage 5 (`b17..b22`): `frm+160..192`, `frm+200..576`, `[sb..frm)`. -/
private def LeafMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 160#64) 32 p ∨ InRange (frm + 200#64) 376 p ∨ InRange sb 728 p

private theorem leafMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : LeafMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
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

private theorem leafMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : o < 160 ∨ (192 ≤ o ∧ o < 200) ∨ (576 ≤ o ∧ o < 2832)) :
    ¬ LeafMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw hfrmNw
  rintro (h1 | h2 | h3)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h3; omega

/-- Region modified during one Merkle fold iteration (`b23a..b28`):
`frm+8..32`, `frm+160..180`, `frm+200..240`, `frm+544..576`, `frm+1176..1520`, `[sb..frm)`. -/
private def FoldMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 8#64) 24 p ∨ InRange (frm + 160#64) 20 p ∨ InRange (frm + 200#64) 40 p ∨
  InRange (frm + 544#64) 32 p ∨ InRange (frm + 1176#64) 344 p ∨ InRange sb 728 p

private theorem foldMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : FoldMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
    InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw hfrmNw
  change InRange (stackBelow m0 verifyBytesStack) 3552 p; rw [inRange_iff (by omega)]
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h3; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h4; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h5; omega
  · rw [inRange_iff (by omega)] at h6; omega

private theorem foldMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : (32 ≤ o ∧ o < 160) ∨ (180 ≤ o ∧ o < 200) ∨ (1168 ≤ o ∧ o < 1176) ∨ (2776 ≤ o ∧ o < 2832)) :
    ¬ FoldMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have ⟨hsbN, hfrmN, _, hsbNw, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hsbNw hfrmNw
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h3; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h4; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h5; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h6; omega

variable [Host] {k : Nat}

/-- Stage 5 (`.LVerifyBytes_8`: `b17..b22`): hashes `pkB.take 20 ++ adrs(1, e, 0, 0) ++ endsFlat`
into `leaf` at `frm+160..180`, and sets up registers for `.LVerifyBytes_9` (`b23Offset`). -/
theorem stage5_leaf_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB endsFlat : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hendsL : endsFlat.length = 1600)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b17Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hsig4_0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 88#64) (sigB.take 4))
    (hrev0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 92#64) (sigB.take 4).reverse)
    (hsig1624_0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 104#64) (m0.regs.get64 .rcx + 1624#64))
    (hpkW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 128#64) (m0.regs.get64 .rsi))
    (hpk20W0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 1168#64) (m0.regs.get64 .rsi + 20#64))
    (hends0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 1176#64) endsFlat)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (sigB.take 4).reverse
    let leaf := th (pkB.take 20) (adrs 1 e 0 0) endsFlat
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b23Offset) ∧
      rspOf st.data = frm ∧
      st.data.regs.get64 .r14 = 0#64 ∧
      st.data.regs.get64 .r15 = 1#64 ∧
      st.data.regs.get64 .rbp = BitVec.ofNat 64 e.toNat ∧
      st.data.regs.get64 .rbx = frm + 1176#64 ∧
      st.data.regs.get64 .r12 = m0.regs.get64 .rcx + 1624#64 ∧
      FrameSaved m0 st.data.dmem ∧
      WordAt st.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
      WordAt st.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
      BytesAt st.data.dmem (frm + 160#64) leaf ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, hgot, _, _, _, hpkB, hpkNw, hpkAp, _⟩ := id hpre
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
  set adrsL := adrs 1 e 0 0
  have hs4L : (sigB.take 4).length = 4 := by simp [hsigL]
  -- 1) b17 + memset(frm+200, 0, 344)
  have hgm := hgot.1 "memset" (by simp)
  have hgotMs : ∀ j < 8, st0.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j) =
      some (byteOf (Labels.label "memset").toBitVec j) := fun j hj => by
    rw [hsame0 _ (by
      have hAp := hgm.2.2.1; have hNw := hgm.2.1; unfold NoWrap at hNw; unfold Apart at hAp
      change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hAp
      change ¬ InRange sb 3552 (gotAddr "memset" + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact GotAt.byte hgot (l := "memset") (by simp) hj
  let ret17 := Host.addrOf (k + VerifyBytes.b17Offset + VerifyBytes.b17.length)
  let env17 := Env.ofMachine st0.data [(frmM8, 2840), (gotAddr "memset", 8)] (fun _ => 0) ret17.toBitVec
  have hapFmGm : Apart frmM8 2840 (gotAddr "memset") 8 := by
    have hAp := hgm.2.2.1; unfold Apart at hAp ⊢
    change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hAp; omega
  have hwf17 : env17.WF := Env.wf_of
    ⟨⟨fun j hj => hke0 _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩,
     ⟨fun j hj => by change (st0.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j)).isSome = true
                     rw [hgotMs j hj]; rfl, hgm.2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapFmGm)
  have hm17 : Match env17 sB17 st0.data := by
    have hm0 := match_ofMachine (m := st0.data) (regions := [(frmM8, 2840), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := ret17.toBitVec) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp0.trans hfrmEq, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro j hj
    show st0.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memset").toBitVec j)
    rw [Nat.zero_add]; exact hgotMs j hj
  refine exec_at (infix_of VerifyBytes.b17_in_code (by decide) hp) vb_b17 hwf17 (fun _ _ => rfl) hpc0 hm17
    fun st17 hm17' hpc17 => ?_
  have hke17 : Kept m0.dmem st17.data.dmem := fun p hp' => hm17'.kept hwf17 p (hke0 p hp')
  have hsame17_0 : SameOutside st0.data.dmem st17.data.dmem (LeafMod frm sb) := fun p hp' => by
    apply hm17'.get?_mem0 hwf17
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hb h1 h2; cases hb; apply hp')
    · right; right; rw [inRange_iff (by omega)]; omega
    · right; left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · right; left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · right; left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · right; left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame17_sb : SameOutside m0.dmem st17.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame17_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hrsp17 : rspOf st17.data = frmM8 := (hm17'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hr14_17 : st17.data.regs.get64 .r14 = 0#64 := hm17'.regs .r14 _ rfl
  have hr15_17 : st17.data.regs.get64 .r15 = frm + 200#64 := by
    rw [hm17'.regs .r15 _ rfl]; sym_simp; rw [show env17.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdi17 : st17.data.regs.get64 .rdi = frm + 200#64 := by
    rw [hm17'.regs .rdi _ rfl]; sym_simp; rw [show env17.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi17 : st17.data.regs.get64 .rsi = 0#64 := hm17'.regs .rsi _ rfl
  have hrdx17 : (st17.data.regs.get64 .rdx).toNat = 344 := by rw [hm17'.regs .rdx _ rfl]; rfl
  have hadrs17 : BytesAt st17.data.dmem (frm + 544#64) adrsL := by
    apply bytesAt_of_get?; intro j hj
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [show frm + 544#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (552 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (544 + j) = 552 + j by omega]]
    rw [hm17'.mem 0 frmM8 2840 rfl (552 + j) (by omega)]
    have hflat : adrsL.getD j 0 =
        if j < 9 then 0 else if j = 9 then 1 else if j < 14 then sigB.getD (j - 10) 0 else 0 := by
      have hbeE : be32 e = sigB.take 4 := be32_u32Of_reverse hs4L
      have h10L : (List.replicate 9 (0 : UInt8) ++ [1]).length = 10 := rfl
      have h14L : (List.replicate 9 (0 : UInt8) ++ [1] ++ sigB.take 4).length = 14 := by simp [hsigL]
      have h18L : (List.replicate 9 (0 : UInt8) ++ [1] ++ sigB.take 4 ++ be32 0).length = 18 := by simp [hsigL, length_be32]
      have hbe0 : be32 0 = [0, 0, 0, 0] := rfl
      simp only [adrsL, adrs, hbeE]
      by_cases h10 : j < 10
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), h10L, List.getElem?_take_of_lt (by omega)]
        · by_cases h18 : j < 18
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h14L, hbe0]
            interval_cases j <;> rfl
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), h18L, hbe0]
            interval_cases j <;> rfl
    rw [hflat]
    by_cases h8 : j < 8
    · rw [show memByte env17 _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval env17 (.lit 0)) j) by interval_cases j <;> rfl]
      simp only [show j < 9 by omega, ↓reduceIte]; sym_simp; interval_cases j <;> rfl
    · by_cases h10 : j < 10
      · rw [show memByte env17 _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval env17 (.lit 256)) (j - 8)) by interval_cases j <;> rfl]
        sym_simp; interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · rw [show memByte env17 _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval env17 (.load 0 96 4)) (j - 10)) by interval_cases j <;> rfl]
          simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]; sym_simp
          rw [EthXmss.Model.X64.Sym.byteOf_load (env := env17) (r := 0) (off := 96) (n := 4) (by omega) (by decide),
            show env17.base 0 = frmM8 from rfl]
          simp only [env17, Env.ofMachine_mem0,
            show frmM8 + BitVec.ofNat 64 (96 + (j - 10)) = frm + 88#64 + BitVec.ofNat 64 (j - 10) by
              rw [hfrmEq, addr_add, addr_add, show 8 + (88 + (j - 10)) = 96 + (j - 10) by omega]]
          rw [get?_of_bytesAt hsig4_0 (by omega), Option.getD_some]
          simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega)]
        · rw [show memByte env17 _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval env17 (.lit 0)) (j - 14)) by interval_cases j <;> rfl]
          simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, ↓reduceIte]; sym_simp
          interval_cases j <;> rfl
  have hmsPre : XmssMemsetPre st17.data :=
    ⟨stackOk_callee hstk hke17 hrsp17 (by decide),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi17, hrdx17]; intro j hj; rw [addr_add]; exact hke17 _ (mapped_frm hstk _ (by omega)),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi17, hrdx17]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi17, hrdx17]; exact apart_frm_callee hstk hrsp17 (by decide) (by decide)⟩
  refine call_then hpc17 hmemset hmsPre fun st18a hpc18a hrsp18a hmsPost => ?_
  obtain ⟨_, hfil18a, hsame18a_17, hsav18a⟩ := hmsPost
  dsimp only [EthXmss.Model.X64.reg] at hfil18a hsame18a_17
  rw [hrdi17, hrdx17, hrsi17] at hfil18a; rw [hrdi17, hrdx17] at hsame18a_17
  have hke18a : Kept m0.dmem st18a.data.dmem := fun p hp' => hsav18a.2 p (hke17 p hp')
  have hsame18a_0 : SameOutside st0.data.dmem st18a.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame18a_17 p (by
          rintro (h344 | h8)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp17 (by decide) h8
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame17_0 p hp']
  have hsame18a_sb : SameOutside m0.dmem st18a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame18a_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hpc18 : st18a.pc = Host.addrOf (k + VerifyBytes.b18Offset) := by
    rw [hpc18a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b17Offset + VerifyBytes.b17.length = VerifyBytes.b18Offset by decide]
  have hrsp18 : rspOf st18a.data = frm := by rw [hrsp18a, hrsp17, hfrmEq]
  have hr14_18 : st18a.data.regs.get64 .r14 = 0#64 := (hsav18a.1 .r14 (by decide)).trans hr14_17
  have hr15_18 : st18a.data.regs.get64 .r15 = frm + 200#64 := (hsav18a.1 .r15 (by decide)).trans hr15_17
  have hholds0 : HasherHolds (EthXmss.Model.X64.bytesOf st18a.data.dmem (frm + 200#64) 344) [] := by
    have := bytesOf_of_bytesAt hfil18a; rw [List.length_replicate] at this; rw [this]; exact holds_new
  have hadrs18a : BytesAt st18a.data.dmem (frm + 544#64) adrsL := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame18a_17 _ (by
      rintro (h344 | h8)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
      · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp17 (by decide) h8
        rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega)]
    exact hadrs17 j hj
  -- 2) b18 + update(frm+200, pk, 20)
  let ret18 := Host.addrOf (k + VerifyBytes.b18Offset + VerifyBytes.b18.length)
  let env18 := Env.ofMachine st18a.data [(frmM8, 2840)] (fun _ => 0) ret18.toBitVec
  have hwf18 : env18.WF := Env.wf_of ⟨⟨fun j hj => hke18a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm18 : Match env18 sB18 st18a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp18.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hldPk18 : env18.load 0 136 8 = pk := by
    have hw : WordAt env18.mem0 (frmM8 + 136#64) pk := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      simp only [env18, Env.ofMachine_mem0,
        show frmM8 + 136#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (128 + j) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (128 + j) = 136 + j by omega]]
      rw [hsame18a_0 _ (leafMod_disj_frm hstk (by omega)), ← addr_add]
      exact hpkW0 j (by simp [hj])
    exact load_of_wordAt (env := env18) (r := 0) (off := 136) hw
  refine exec_at (infix_of VerifyBytes.b18_in_code (by decide) hp) vb_b18 hwf18 (fun _ _ => rfl) hpc18 hm18
    fun st18b hm18' hpc18b => ?_
  have hke18b : Kept m0.dmem st18b.data.dmem := fun p hp' => hm18'.kept hwf18 p (hke18a p hp')
  have hsame18b_a : SameOutside st18a.data.dmem st18b.data.dmem (InRange frmM8 8) :=
    same_region hm18' hwf18 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame18b_0 : SameOutside st0.data.dmem st18b.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame18b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame18a_0 p hp']
  have hsame18b_sb : SameOutside m0.dmem st18b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame18b_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hrsp18b : rspOf st18b.data = frmM8 := (hm18'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi18b : st18b.data.regs.get64 .rdi = frm + 200#64 := (hm18'.regs .rdi _ rfl).trans hr15_18
  have hrsi18b : st18b.data.regs.get64 .rsi = pk := (hm18'.regs .rsi _ rfl).trans hldPk18
  have hrdx18b : (st18b.data.regs.get64 .rdx).toNat = 20 := by rw [hm18'.regs .rdx _ rfl]; rfl
  have hpk18b : BytesAt st18b.data.dmem pk (pkB.take 20) := fun j hj => by
    have hj20 : j < 20 := by simp [hpkL] at hj; exact hj
    rw [hsame18b_sb _ (by
      unfold NoWrap at hpkNw; unfold Apart at hpkAp
      change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3552 (pk + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact bytesAt_take 20 hpkB j hj
  have hupd1Pre : UpdatePre [] st18b.data := by
    refine ⟨by rw [hrdx18b]; decide, stackOk_callee hstk hke18b hrsp18b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame18b_sb, hrcNw, apart_sb_callee hstk hrsp18b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame18b_sb hgot hrsp18b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi18b]; intro j hj; rw [addr_add]; exact hke18b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi18b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi18b]; exact apart_frm_callee hstk hrsp18b (by decide) (by decide),
      by rw [hrdi18b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi18b, bytesOf_congr (d := st18a.data.dmem) fun j hj =>
            hsame18b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds0,
      by rw [hrsi18b, hrdx18b]; intro j hj; change (st18b.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true
         rw [hpk18b j (by simp [hpkL, hj])]; rfl,
      by rw [hrsi18b, hrdx18b]; unfold NoWrap at hpkNw ⊢; omega,
      by rw [hrsi18b, hrdx18b]
         have h := apart_sb_callee (s := Update.updateStack) hstk hrsp18b (by decide) hpkAp
         unfold Apart at h ⊢; omega,
      by rw [hrdi18b, hrsi18b, hrdx18b]
         have h : Apart pk 40 (frm + 200#64) 344 := apart_sb_frm hstk (o := 200) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc18b (hupdate []) hupd1Pre fun st19a hpc19a hrsp19a hupd1Post => ?_
  obtain ⟨hholds1, hsame19a_18b, hsav19a⟩ := hupd1Post
  rw [hrdi18b, hrsi18b, hrdx18b] at hholds1; rw [hrdi18b] at hsame19a_18b
  have hbytesPk : EthXmss.Model.X64.bytesOf st18b.data.dmem pk 20 = pkB.take 20 := by
    have := bytesOf_of_bytesAt hpk18b; rwa [show (pkB.take 20).length = 20 by simp [hpkL]] at this
  rw [hbytesPk, List.nil_append] at hholds1
  have hke19a : Kept m0.dmem st19a.data.dmem := fun p hp' => hsav19a.2 p (hke18b p hp')
  have hsame19a_0 : SameOutside st0.data.dmem st19a.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame19a_18b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp18b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame18b_0 p hp']
  have hsame19a_sb : SameOutside m0.dmem st19a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame19a_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hpc19 : st19a.pc = Host.addrOf (k + VerifyBytes.b19Offset) := by
    rw [hpc19a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b18Offset + VerifyBytes.b18.length = VerifyBytes.b19Offset by decide]
  have hrsp19 : rspOf st19a.data = frm := by rw [hrsp19a, hrsp18b, hfrmEq]
  have hr14_19 : st19a.data.regs.get64 .r14 = 0#64 := (hsav19a.1 .r14 (by decide)).trans ((keep hm18 hm18' .r14 rfl rfl).trans hr14_18)
  have hr15_19 : st19a.data.regs.get64 .r15 = frm + 200#64 := (hsav19a.1 .r15 (by decide)).trans ((keep hm18 hm18' .r15 rfl rfl).trans hr15_18)
  -- 3) b19 + update(frm+200, frm+544, 22)
  let ret19 := Host.addrOf (k + VerifyBytes.b19Offset + VerifyBytes.b19.length)
  let env19 := Env.ofMachine st19a.data [(frmM8, 2840)] (fun _ => 0) ret19.toBitVec
  have hwf19 : env19.WF := Env.wf_of ⟨⟨fun j hj => hke19a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm19 : Match env19 sB19 st19a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp19.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b19_in_code (by decide) hp) vb_b19 hwf19 (fun _ _ => rfl) hpc19 hm19
    fun st19b hm19' hpc19b => ?_
  have hke19b : Kept m0.dmem st19b.data.dmem := fun p hp' => hm19'.kept hwf19 p (hke19a p hp')
  have hsame19b_a : SameOutside st19a.data.dmem st19b.data.dmem (InRange frmM8 8) :=
    same_region hm19' hwf19 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame19b_0 : SameOutside st0.data.dmem st19b.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame19b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame19a_0 p hp']
  have hsame19b_sb : SameOutside m0.dmem st19b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame19b_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hrsp19b : rspOf st19b.data = frmM8 := (hm19'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi19b : st19b.data.regs.get64 .rdi = frm + 200#64 := (hm19'.regs .rdi _ rfl).trans hr15_19
  have hrsi19b : st19b.data.regs.get64 .rsi = frm + 544#64 := by
    rw [hm19'.regs .rsi _ rfl]; sym_simp; rw [show env19.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdx19b : (st19b.data.regs.get64 .rdx).toNat = 22 := by rw [hm19'.regs .rdx _ rfl]; rfl
  have hadrs19b : BytesAt st19b.data.dmem (frm + 544#64) adrsL := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame19b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame19a_18b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp18b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame18b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hadrs18a j hj
  have hupd2Pre : UpdatePre (pkB.take 20) st19b.data := by
    refine ⟨by rw [hrdx19b]; decide, stackOk_callee hstk hke19b hrsp19b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame19b_sb, hrcNw, apart_sb_callee hstk hrsp19b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame19b_sb hgot hrsp19b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi19b]; intro j hj; rw [addr_add]; exact hke19b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi19b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi19b]; exact apart_frm_callee hstk hrsp19b (by decide) (by decide),
      by rw [hrdi19b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi19b, bytesOf_congr (d := st19a.data.dmem) fun j hj =>
            hsame19b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds1,
      by rw [hrsi19b, hrdx19b]; intro j hj; rw [addr_add]; exact hke19b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi19b, hrdx19b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi19b, hrdx19b]; exact apart_frm_callee hstk hrsp19b (by decide) (by decide),
      by rw [hrdi19b, hrsi19b, hrdx19b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc19b (hupdate (pkB.take 20)) hupd2Pre fun st20a hpc20a hrsp20a hupd2Post => ?_
  obtain ⟨hholds2, hsame20a_19b, hsav20a⟩ := hupd2Post
  rw [hrdi19b, hrsi19b, hrdx19b] at hholds2; rw [hrdi19b] at hsame20a_19b
  have hbytesAdrs : EthXmss.Model.X64.bytesOf st19b.data.dmem (frm + 544#64) 22 = adrsL := by
    have := bytesOf_of_bytesAt hadrs19b; rwa [length_adrs] at this
  rw [hbytesAdrs] at hholds2
  have hke20a : Kept m0.dmem st20a.data.dmem := fun p hp' => hsav20a.2 p (hke19b p hp')
  have hsame20a_0 : SameOutside st0.data.dmem st20a.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame20a_19b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp19b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame19b_0 p hp']
  have hsame20a_sb : SameOutside m0.dmem st20a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame20a_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hpc20 : st20a.pc = Host.addrOf (k + VerifyBytes.b20Offset) := by
    rw [hpc20a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b19Offset + VerifyBytes.b19.length = VerifyBytes.b20Offset by decide]
  have hrsp20 : rspOf st20a.data = frm := by rw [hrsp20a, hrsp19b, hfrmEq]
  have hr14_20 : st20a.data.regs.get64 .r14 = 0#64 := (hsav20a.1 .r14 (by decide)).trans ((keep hm19 hm19' .r14 rfl rfl).trans hr14_19)
  have hr15_20 : st20a.data.regs.get64 .r15 = frm + 200#64 := (hsav20a.1 .r15 (by decide)).trans ((keep hm19 hm19' .r15 rfl rfl).trans hr15_19)
  -- 4) b20 + update(frm+200, frm+1176, 1600)
  let ret20 := Host.addrOf (k + VerifyBytes.b20Offset + VerifyBytes.b20.length)
  let env20 := Env.ofMachine st20a.data [(frmM8, 2840)] (fun _ => 0) ret20.toBitVec
  have hwf20 : env20.WF := Env.wf_of ⟨⟨fun j hj => hke20a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm20 : Match env20 sB20 st20a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp20.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b20_in_code (by decide) hp) vb_b20 hwf20 (fun _ _ => rfl) hpc20 hm20
    fun st20b hm20' hpc20b => ?_
  have hke20b : Kept m0.dmem st20b.data.dmem := fun p hp' => hm20'.kept hwf20 p (hke20a p hp')
  have hsame20b_a : SameOutside st20a.data.dmem st20b.data.dmem (InRange frmM8 8) :=
    same_region hm20' hwf20 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame20b_0 : SameOutside st0.data.dmem st20b.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame20b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame20a_0 p hp']
  have hsame20b_sb : SameOutside m0.dmem st20b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame20b_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hrsp20b : rspOf st20b.data = frmM8 := (hm20'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx20b : st20b.data.regs.get64 .rbx = frm + 1176#64 := by
    rw [hm20'.regs .rbx _ rfl]; sym_simp; rw [show env20.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdi20b : st20b.data.regs.get64 .rdi = frm + 200#64 := (hm20'.regs .rdi _ rfl).trans hr15_20
  have hrsi20b : st20b.data.regs.get64 .rsi = frm + 1176#64 := by
    rw [hm20'.regs .rsi _ rfl]; sym_simp; rw [show env20.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdx20b : (st20b.data.regs.get64 .rdx).toNat = 1600 := by rw [hm20'.regs .rdx _ rfl]; rfl
  have hends20b : BytesAt st20b.data.dmem (frm + 1176#64) endsFlat := fun j hj => by
    have hj1600 : j < 1600 := hendsL ▸ hj
    rw [addr_add, hsame20b_0 _ (leafMod_disj_frm hstk (by omega)), ← addr_add]; exact hends0 j hj
  have hupd3Pre : UpdatePre (pkB.take 20 ++ adrsL) st20b.data := by
    refine ⟨by rw [hrdx20b]; decide, stackOk_callee hstk hke20b hrsp20b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame20b_sb, hrcNw, apart_sb_callee hstk hrsp20b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame20b_sb hgot hrsp20b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi20b]; intro j hj; rw [addr_add]; exact hke20b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi20b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi20b]; exact apart_frm_callee hstk hrsp20b (by decide) (by decide),
      by rw [hrdi20b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi20b, bytesOf_congr (d := st20a.data.dmem) fun j hj =>
            hsame20b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds2,
      by rw [hrsi20b, hrdx20b]; intro j hj; rw [addr_add]; exact hke20b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi20b, hrdx20b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi20b, hrdx20b]; exact apart_frm_callee hstk hrsp20b (by decide) (by decide),
      by rw [hrdi20b, hrsi20b, hrdx20b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc20b (hupdate (pkB.take 20 ++ adrsL)) hupd3Pre fun st21a hpc21a hrsp21a hupd3Post => ?_
  obtain ⟨hholds3, hsame21a_20b, hsav21a⟩ := hupd3Post
  rw [hrdi20b, hrsi20b, hrdx20b] at hholds3; rw [hrdi20b] at hsame21a_20b
  have hbytesEnds : EthXmss.Model.X64.bytesOf st20b.data.dmem (frm + 1176#64) 1600 = endsFlat := by
    have := bytesOf_of_bytesAt hends20b; rwa [hendsL] at this
  rw [hbytesEnds] at hholds3
  have hke21a : Kept m0.dmem st21a.data.dmem := fun p hp' => hsav21a.2 p (hke20b p hp')
  have hsame21a_0 : SameOutside st0.data.dmem st21a.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame21a_20b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp20b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame20b_0 p hp']
  have hsame21a_sb : SameOutside m0.dmem st21a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame21a_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hpc21 : st21a.pc = Host.addrOf (k + VerifyBytes.b21Offset) := by
    rw [hpc21a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b20Offset + VerifyBytes.b20.length = VerifyBytes.b21Offset by decide]
  have hrsp21 : rspOf st21a.data = frm := by rw [hrsp21a, hrsp20b, hfrmEq]
  have hrbx21 : st21a.data.regs.get64 .rbx = frm + 1176#64 := (hsav21a.1 .rbx (by decide)).trans hrbx20b
  have hr14_21 : st21a.data.regs.get64 .r14 = 0#64 := (hsav21a.1 .r14 (by decide)).trans ((keep hm20 hm20' .r14 rfl rfl).trans hr14_20)
  have hr15_21 : st21a.data.regs.get64 .r15 = frm + 200#64 := (hsav21a.1 .r15 (by decide)).trans ((keep hm20 hm20' .r15 rfl rfl).trans hr15_20)
  -- 5) b21 + finalize(frm+160, frm+200)
  let ret21 := Host.addrOf (k + VerifyBytes.b21Offset + VerifyBytes.b21.length)
  let env21 := Env.ofMachine st21a.data [(frmM8, 2840)] (fun _ => 0) ret21.toBitVec
  have hwf21 : env21.WF := Env.wf_of ⟨⟨fun j hj => hke21a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm21 : Match env21 sB21 st21a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp21.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b21_in_code (by decide) hp) vb_b21 hwf21 (fun _ _ => rfl) hpc21 hm21
    fun st21b hm21' hpc21b => ?_
  have hke21b : Kept m0.dmem st21b.data.dmem := fun p hp' => hm21'.kept hwf21 p (hke21a p hp')
  have hsame21b_a : SameOutside st21a.data.dmem st21b.data.dmem (InRange frmM8 8) :=
    same_region hm21' hwf21 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame21b_0 : SameOutside st0.data.dmem st21b.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame21b_a p (fun h => hp' (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega)))),
        hsame21a_0 p hp']
  have hsame21b_sb : SameOutside m0.dmem st21b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame21b_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hrsp21b : rspOf st21b.data = frmM8 := (hm21'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi21b : st21b.data.regs.get64 .rdi = frm + 160#64 := by
    rw [hm21'.regs .rdi _ rfl]; sym_simp; rw [show env21.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi21b : st21b.data.regs.get64 .rsi = frm + 200#64 := (hm21'.regs .rsi _ rfl).trans hr15_21
  have hfinPre : FinalizePre (pkB.take 20 ++ adrsL ++ endsFlat) st21b.data := by
    refine ⟨stackOk_callee hstk hke21b hrsp21b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame21b_sb, hrcNw, apart_sb_callee hstk hrsp21b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame21b_sb hgot hrsp21b (by decide) (by decide) (fun l hl p hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hp'; subst hl; subst hp'
        dsimp only; rw [hrsi21b]; exact apart_sb_frm hstk (by decide) (hgot.1 "memset" (by simp)).2.2.1),
      by rw [hrsi21b]; intro j hj; rw [addr_add]; exact hke21b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi21b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi21b]; exact apart_frm_callee hstk hrsp21b (by decide) (by decide),
      by rw [hrsi21b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrsi21b, bytesOf_congr (d := st21a.data.dmem) fun j hj =>
            hsame21b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds3,
      by rw [hrdi21b]; intro j hj; rw [addr_add]; exact hke21b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi21b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi21b]; exact apart_frm_callee hstk hrsp21b (by decide) (by decide),
      by rw [hrsi21b, hrdi21b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc21b (hfinalize (pkB.take 20 ++ adrsL ++ endsFlat)) hfinPre fun st22a hpc22a hrsp22a hfinPost => ?_
  obtain ⟨hdig22a, hsame22a_21b, hsav22a⟩ := hfinPost
  rw [hrdi21b] at hdig22a; rw [hrdi21b, hrsi21b] at hsame22a_21b
  have hke22a : Kept m0.dmem st22a.data.dmem := fun p hp' => hsav22a.2 p (hke21b p hp')
  have hsame22a_0 : SameOutside st0.data.dmem st22a.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame22a_21b p (by
          rintro (h32 | h344 | hstkF)
          · exact hp' (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h32
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))
          · exact hp' (.inr (.inl (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
          · exact hp' (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp21b (by decide) hstkF
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)))),
        hsame21b_0 p hp']
  have hsame22a_sb : SameOutside m0.dmem st22a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame22a_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hpc22 : st22a.pc = Host.addrOf (k + VerifyBytes.b22Offset) := by
    rw [hpc22a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b21Offset + VerifyBytes.b21.length = VerifyBytes.b22Offset by decide]
  have hrsp22 : rspOf st22a.data = frm := by rw [hrsp22a, hrsp21b, hfrmEq]
  -- 6) b22: r15 = 1, rbp = e.toNat (from frm+92), r12 = sig+1624 (from frm+104)
  let env22 := Env.ofMachine st22a.data [(frmM8, 2840)]
  have hwf22 : env22.WF := Env.wf_of ⟨⟨fun j hj => hke22a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm22 : Match env22 sB22 st22a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp22.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hldE : env22.load 0 100 4 = BitVec.ofNat 64 e.toNat := by
    rw [load4_eq env22 rfl]
    have hget : ∀ t < 4, env22.mem0.get? (frmM8 + BitVec.ofNat 64 (100 + t)) =
        some ((sigB.take 4).reverse.getD t 0) := fun t ht => by
      simp only [env22, Env.ofMachine_mem0,
        show frmM8 + BitVec.ofNat 64 (100 + t) = frm + BitVec.ofNat 64 (92 + t) by
          rw [hfrmEq, addr_add, show 8 + (92 + t) = 100 + t by omega]]
      rw [hsame22a_0 _ (leafMod_disj_frm hstk (by omega)), ← addr_add]
      exact get?_of_bytesAt hrev0 (by simp [hs4L]; omega)
    rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
    simp only [Option.getD_some]
    match h4 : (sigB.take 4).reverse, show (sigB.take 4).reverse.length = 4 by simp [hs4L] with
    | [b0, b1, b2, b3], _ =>
      have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
      have heu : e.toNat = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
        simp only [e, u32Of, h4, leNat, List.take, List.foldr, UInt32.toNat_ofNat', Nat.mul_zero, Nat.add_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [heu]; rfl
  have hldSig1624 : env22.load 0 112 8 = sig + 1624#64 := by
    have hw : WordAt env22.mem0 (frmM8 + 112#64) (sig + 1624#64) := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      simp only [env22, Env.ofMachine_mem0,
        show frmM8 + 112#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (104 + j) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (104 + j) = 112 + j by omega]]
      rw [hsame22a_0 _ (leafMod_disj_frm hstk (by omega)), ← addr_add]
      exact hsig1624_0 j (by simp [hj])
    exact load_of_wordAt (env := env22) (r := 0) (off := 112) hw
  refine exec_at (infix_of VerifyBytes.b22_in_code (by decide) hp) vb_b22 hwf22 nofun hpc22 hm22
    fun st22b hm22' hpc22b => ?_
  have hd22b : st22b.data.dmem = st22a.data.dmem := hm22'.dmem_eq hwf22 (by decide)
  have liftW22 : ∀ (o : Nat) {v : BitVec 64}, (o < 152 ∨ o = 192 ∨ (1168 ≤ o ∧ o ≤ 2816)) →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st22b.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [hd22b, addr_add, hsame22a_0 _ (leafMod_disj_frm hstk (by omega)), ← addr_add]; exact hw j (by simp [hj])
  refine .done _ ⟨?_, (hm22'.regs .rsp _ rfl).trans hfrmEq.symm,
    (keep hm22 hm22' .r14 rfl rfl).trans ((hsav22a.1 .r14 (by decide)).trans ((keep hm21 hm21' .r14 rfl rfl).trans hr14_21)),
    hm22'.regs .r15 _ rfl,
    (hm22'.regs .rbp _ rfl).trans hldE,
    (keep hm22 hm22' .rbx rfl rfl).trans ((hsav22a.1 .rbx (by decide)).trans ((keep hm21 hm21' .rbx rfl rfl).trans hrbx21)),
    (hm22'.regs .r12 _ rfl).trans hldSig1624,
    ⟨liftW22 2776 (by omega) hfs0.1, liftW22 2784 (by omega) hfs0.2.1, liftW22 2792 (by omega) hfs0.2.2.1,
     liftW22 2800 (by omega) hfs0.2.2.2.1, liftW22 2808 (by omega) hfs0.2.2.2.2.1, liftW22 2816 (by omega) hfs0.2.2.2.2.2.1,
     fun j hj => by rw [hd22b, hsame22a_0 _ (leafMod_disj_frm hstk (by omega))]; exact hfs0.2.2.2.2.2.2.1 j hj,
     liftW22 192 (by omega) hfs0.2.2.2.2.2.2.2⟩,
    liftW22 128 (by omega) hpkW0, liftW22 1168 (by omega) hpk20W0,
    by rw [hd22b]; exact bytesAt_take 20 hdig22a,
    by rw [hd22b]; exact hsame22a_sb, by rw [hd22b]; exact hke22a⟩
  simp only [PcOk] at hpc22b
  rw [hpc22b, Nat.add_assoc, show VerifyBytes.b22Offset + VerifyBytes.b22.length = VerifyBytes.b23Offset by decide]

/-- One iteration of the Merkle fold loop `.LVerifyBytes_9` (`b23a..b28`) at level `z < 32`. -/
private theorem fold_step_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st0 : MachineState} {z : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hz : z < 32) (hcurL : cur.length = 20)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b23Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hr14_0 : st0.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * z))
    (hr15_0 : st0.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1))
    (hrbp0 : st0.data.regs.get64 .rbp = BitVec.ofNat 64 ((u32Of (sigB.take 4).reverse).toNat >>> z))
    (hrbx0 : st0.data.regs.get64 .rbx = stackBelow m0 vbFrameSize + 1176#64)
    (hr12_0 : st0.data.regs.get64 .r12 = m0.regs.get64 .rcx + 1624#64)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hpkW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 128#64) (m0.regs.get64 .rsi))
    (hpk20W0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 1168#64) (m0.regs.get64 .rsi + 20#64))
    (hcur0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 160#64) cur)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := (u32Of (sigB.take 4).reverse).toNat
    let sib := slice sigB (1624 + 20 * z) 20
    let cur' := node (pkB.take 20) (z + 1) (e >>> (z + 1)).toUInt32
      (if e >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur)
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + if z + 1 < 32 then VerifyBytes.b23Offset else VerifyBytes.b29Offset) ∧
      rspOf st.data = frm ∧
      st.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) ∧
      st.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 2) ∧
      st.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) ∧
      st.data.regs.get64 .rbx = frm + 1176#64 ∧
      st.data.regs.get64 .r12 = m0.regs.get64 .rcx + 1624#64 ∧
      FrameSaved m0 st.data.dmem ∧
      WordAt st.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
      WordAt st.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
      BytesAt st.data.dmem (frm + 160#64) cur' ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, hgot, _, _, _, hpkB, hpkNw, hpkAp, _,
    _, _, _, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  unfold NoWrap at hsbNw hfrmNw hfrmM8Nw
  set pk := m0.regs.get64 .rsi
  set sig := m0.regs.get64 .rcx
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  set e := (u32Of (sigB.take 4).reverse).toNat
  have heLt : e < 2 ^ 32 := (u32Of (sigB.take 4).reverse).toNat_lt
  set sib := slice sigB (1624 + 20 * z) 20
  have hsibL : sib.length = 20 := by simp [sib, slice, hsigL]; omega
  set children := if e >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur
  have hchL : children.length = 40 := by
    dsimp only [children]; split_ifs <;> simp [hcurL, hsibL]
  set adrsT := adrs 2 0 (z + 1).toUInt32 (e >>> (z + 1)).toUInt32
  -- 1) b23a: compute r14' = 20*(z+1), (rcx, rax) = (left, right)
  refine exec_at (infix_of b23a_in_code (by decide) hp) vb_b23a (Env.wf_nil _) nofun hpc0
    (match_nil _) fun st23a hm23a' hpc23a => ?_
  have hd23a : st23a.data.dmem = st0.data.dmem := hm23a'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp23a : rspOf st23a.data = frm := (keep (match_nil _) hm23a' .rsp rfl rfl).trans hrsp0
  have hr14_23a : st23a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := by
    rw [hm23a'.regs .r14 _ rfl]; sym_simp
    rw [show (Env.ofMachine st0.data []).regs .r14 = BitVec.ofNat 64 (20 * z) from hr14_0,
      ← BitVec.ofNat_add, show 20 + 20 * z = 20 * (z + 1) by omega]
  have hr15_23a : st23a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (keep (match_nil _) hm23a' .r15 rfl rfl).trans hr15_0
  have hrbp23a : st23a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> z) := (keep (match_nil _) hm23a' .rbp rfl rfl).trans hrbp0
  have hrbx23a : st23a.data.regs.get64 .rbx = frm + 1176#64 := (keep (match_nil _) hm23a' .rbx rfl rfl).trans hrbx0
  have hr12_23a : st23a.data.regs.get64 .r12 = sig + 1624#64 := (keep (match_nil _) hm23a' .r12 rfl rfl).trans hr12_0
  have hbitEq : SBool.eval (Env.ofMachine st0.data [])
      (SBool.cmp CmpOp.eq Width.W8 (Sym.bin BinOp.and Width.W8 (Sym.reg Reg64.rbp) (Sym.lit 1)) (Sym.lit 0)) =
      decide (e >>> z &&& 1 = 0) := by
    sym_simp; rw [show (Env.ofMachine st0.data []).regs .rbp = BitVec.ofNat 64 (e >>> z) from hrbp0]
    have hlow : (low .W8 (ext .W8 (low .W8 (BitVec.ofNat 64 (e >>> z)) &&& low .W8 1#64))).toNat = (e >>> z) &&& 1 := by
      have hlt64 : e >>> z < 18446744073709551616 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
      simp only [ext, low, BitVec.toNat_and, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [Nat.mod_eq_of_lt hlt64, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
    by_cases h0 : (e >>> z) &&& 1 = 0
    · simp only [h0, decide_true, beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hlow, h0]; rfl
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro heq; apply h0; rw [← hlow, heq]; rfl
  let pSib := sig + BitVec.ofNat 64 (1624 + 20 * z)
  have hsigNw' : sig.toNat + 2264 ≤ 2 ^ 64 := hsigNw
  have hpSibN : pSib.toNat = sig.toNat + (1624 + 20 * z) := add_toNat (by omega)
  have hSibEq : (sig + 1624#64) + BitVec.ofNat 64 (20 * z) = pSib := by rw [addr_add]
  have hrcx23a : st23a.data.regs.get64 .rcx = if e >>> z &&& 1 = 0 then frm + 160#64 else pSib := by
    rw [hm23a'.regs .rcx _ rfl]; simp only [Sym.eval, hbitEq]
    sym_simp
    rw [show (Env.ofMachine st0.data []).regs .rsp = frm from hrsp0,
        show (Env.ofMachine st0.data []).regs .r12 = sig + 1624#64 from hr12_0,
        show (Env.ofMachine st0.data []).regs .r14 = BitVec.ofNat 64 (20 * z) from hr14_0, hSibEq]
    by_cases h0 : (e >>> z) &&& 1 = 0 <;>
      simp only [h0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrax23a : st23a.data.regs.get64 .rax = if e >>> z &&& 1 = 0 then pSib else frm + 160#64 := by
    rw [hm23a'.regs .rax _ rfl]
    change (if !(SBool.eval (Env.ofMachine st0.data []) _) then _ else _) = _
    rw [hbitEq]; sym_simp
    rw [show (Env.ofMachine st0.data []).regs .rsp = frm from hrsp0,
        show (Env.ofMachine st0.data []).regs .r12 = sig + 1624#64 from hr12_0,
        show (Env.ofMachine st0.data []).regs .r14 = BitVec.ofNat 64 (20 * z) from hr14_0, hSibEq]
    by_cases h0 : (e >>> z) &&& 1 = 0 <;>
      simp only [h0, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  -- 2) b23b: copy 20B from rcx -> frm+200..220, 20B from rax -> frm+220..240, set r13 = frm+200
  have hsib0 : BytesAt st0.data.dmem pSib sib := fun j hj => by
    have hj20 : j < 20 := hsibL ▸ hj
    rw [hsame0 _ (by
      unfold Apart at hsigAp
      change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp
      change ¬ InRange sb 3552 (pSib + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega), hpSibN]; omega)]
    simp only [pSib, addr_add, sib, slice, List.getElem_take, List.getElem_drop]
    exact hsigB (1624 + 20 * z + j) (by omega)
  let pL := st23a.data.regs.get64 .rcx
  let pR := st23a.data.regs.get64 .rax
  let bL := if e >>> z &&& 1 = 0 then cur else sib
  let bR := if e >>> z &&& 1 = 0 then sib else cur
  have hbLL : bL.length = 20 := by dsimp only [bL]; split_ifs <;> assumption
  have hbRL : bR.length = 20 := by dsimp only [bR]; split_ifs <;> assumption
  have hchEq : children = bL ++ bR := by dsimp only [children, bL, bR]; split_ifs <;> rfl
  have hpLBytes : BytesAt st23a.data.dmem pL bL := by
    rw [hd23a]; dsimp only [pL, bL]; rw [hrcx23a]; split_ifs
    · exact hcur0
    · exact hsib0
  have hpRBytes : BytesAt st23a.data.dmem pR bR := by
    rw [hd23a]; dsimp only [pR, bR]; rw [hrax23a]; split_ifs
    · exact hsib0
    · exact hcur0
  have hapCurSib : Apart (frm + 160#64) 20 pSib 20 := by
    unfold Apart at hsigAp ⊢
    change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp
    rw [add_toNat (by omega), hpSibN]; omega
  have hapBufSib : Apart (frm + 200#64) 40 pSib 20 := by
    unfold Apart at hsigAp ⊢
    change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp
    rw [add_toNat (by omega), hpSibN]; omega
  have hapBufCur : Apart (frm + 200#64) 40 (frm + 160#64) 20 := by
    unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega
  let env23b := Env.ofMachine st23a.data [(frm + 200#64, 40), (pL, 20), (pR, 20)]
  have hwf23b : env23b.WF := Env.wf_of
    ⟨⟨fun j hj => by simp only [env23b, Env.ofMachine_mem0, hd23a]; rw [addr_add]; exact hke0 _ (mapped_frm hstk _ (by omega)),
      by dsimp only; unfold NoWrap; rw [add_toNat (by omega)]; omega⟩,
     ⟨fun j hj => by change (st23a.data.dmem.get? (pL + BitVec.ofNat 64 j)).isSome = true
                     rw [hpLBytes j (by omega)]; rfl,
      by dsimp only [pL]; rw [hrcx23a]; split_ifs <;> (unfold NoWrap; rw [add_toNat (by omega)]; omega)⟩,
     ⟨fun j hj => by change (st23a.data.dmem.get? (pR + BitVec.ofNat 64 j)).isSome = true
                     rw [hpRBytes j (by omega)]; rfl,
      by dsimp only [pR]; rw [hrax23a]; split_ifs <;> (unfold NoWrap; rw [add_toNat (by omega)]; omega)⟩,
     trivial⟩
    (by
      dsimp only [env23b, Env.ofMachine_regions]
      rw [List.pairwise_cons, List.pairwise_pair]; refine ⟨?_, ?_⟩
      · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · dsimp only [pL]; rw [hrcx23a]; split_ifs; exact hapBufCur; exact hapBufSib
        · dsimp only [pR]; rw [hrax23a]; split_ifs; exact hapBufSib; exact hapBufCur
      · dsimp only [pL, pR]; rw [hrcx23a, hrax23a]; split_ifs
        · exact hapCurSib
        · exact hapCurSib.symm)
  have hm23b : Match env23b sB23b st23a.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨by change rspOf st23a.data = (frm + 200#64) + BitVec.ofInt 64 (-200)
        rw [hrsp23a, BitVec.add_assoc, show (200#64 : BitVec 64) + BitVec.ofInt 64 (-200) = 0#64 by decide, BitVec.add_zero],
     (BitVec.add_zero pL).symm, (BitVec.add_zero pR).symm, trivial⟩ trivial trivial trivial
  have hpc23a' : st23a.pc = Host.addrOf (k + (VerifyBytes.b23Offset + 8)) := by
    simp only [PcOk] at hpc23a; rw [hpc23a, Nat.add_assoc]; rfl
  refine exec_at (infix_of b23b_in_code (by decide) hp) vb_b23b hwf23b nofun hpc23a' hm23b
    fun st23b hm23b' hpc23b => ?_
  have hke23b : Kept m0.dmem st23b.data.dmem := fun p hp' => hm23b'.kept hwf23b p (by simp only [env23b, Env.ofMachine_mem0, hd23a]; exact hke0 p hp')
  have hsame23b_0 : SameOutside st0.data.dmem st23b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [← hd23a]; exact same_region hm23b' hwf23b (r := 0) (lim := 40) rfl (by decide) (by decide) p
      (fun h => hp' (.inr (.inr (.inl h))))
  have hsame23b_sb : SameOutside m0.dmem st23b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame23b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp23b : rspOf st23b.data = frm := by
    change st23b.data.regs.get64 .rsp = frm
    rw [hm23b'.regs .rsp _ rfl]; sym_simp; rw [show env23b.base 0 = frm + 200#64 from rfl,
      BitVec.add_assoc, show (200#64 : BitVec 64) + BitVec.ofInt 64 (-200) = 0#64 by decide, BitVec.add_zero]
  have hr13_23b : st23b.data.regs.get64 .r13 = frm + 200#64 := (hm23b'.regs .r13 _ rfl).trans (BitVec.add_zero _)
  have hr14_23b : st23b.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (keep hm23b hm23b' .r14 rfl rfl).trans hr14_23a
  have hr15_23b : st23b.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (keep hm23b hm23b' .r15 rfl rfl).trans hr15_23a
  have hrbp23b : st23b.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> z) := (keep hm23b hm23b' .rbp rfl rfl).trans hrbp23a
  have hrbx23b : st23b.data.regs.get64 .rbx = frm + 1176#64 := (keep hm23b hm23b' .rbx rfl rfl).trans hrbx23a
  have hr12_23b : st23b.data.regs.get64 .r12 = sig + 1624#64 := (keep hm23b hm23b' .r12 rfl rfl).trans hr12_23a
  have hch23b : BytesAt st23b.data.dmem (frm + 200#64) children := by
    apply bytesAt_of_get?; intro t ht
    have ht40 : t < 40 := hchL ▸ ht
    rw [hm23b'.mem 0 (frm + 200#64) 40 rfl t ht40, hchEq]
    by_cases h20 : t < 20
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      by_cases h8 : t < 8
      · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 1 0 8)) t) by interval_cases t <;> rfl]
        exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpLBytes (by decide) h8 (by omega), Nat.zero_add, List.getD_eq_getElem?_getD])
      · by_cases h16 : t < 16
        · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 1 8 8)) (t - 8)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpLBytes (by decide) (by omega) (by omega), show 8 + (t - 8) = t by omega, List.getD_eq_getElem?_getD])
        · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 1 16 4)) (t - 16)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpLBytes (by decide) (by omega) (by omega), show 16 + (t - 16) = t by omega, List.getD_eq_getElem?_getD])
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbLL]
      by_cases h28 : t < 28
      · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 2 0 8)) (t - 20)) by interval_cases t <;> rfl]
        exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpRBytes (by decide) (by omega) (by omega), Nat.zero_add, List.getD_eq_getElem?_getD])
      · by_cases h36 : t < 36
        · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 2 8 8)) (t - 28)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpRBytes (by decide) (by omega) (by omega), show 8 + (t - 28) = t - 20 by omega, List.getD_eq_getElem?_getD])
        · rw [show memByte env23b _ 0 (frm + 200#64) t = some (byteOf (Sym.eval env23b (.load 2 16 4)) (t - 36)) by interval_cases t <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpRBytes (by decide) (by omega) (by omega), show 16 + (t - 36) = t - 20 by omega, List.getD_eq_getElem?_getD])
  -- 3) b23c + memset(frm+1176, 0, 344)
  have hgm := hgot.1 "memset" (by simp)
  have hgotMs : ∀ j < 8, st23b.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j) =
      some (byteOf (Labels.label "memset").toBitVec j) := fun j hj => by
    rw [hsame23b_sb _ (by
      have hAp := hgm.2.2.1; have hNw := hgm.2.1; unfold NoWrap at hNw; unfold Apart at hAp
      change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hAp
      change ¬ InRange sb 3552 (gotAddr "memset" + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact GotAt.byte hgot (l := "memset") (by simp) hj
  have hapFmGm : Apart frmM8 2840 (gotAddr "memset") 8 := by
    have hAp := hgm.2.2.1; unfold Apart at hAp ⊢
    change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hAp; omega
  let ret23c := Host.addrOf (k + (VerifyBytes.b23Offset + 21) + b23c.length)
  let env23c := Env.ofMachine st23b.data [(frmM8, 2840), (gotAddr "memset", 8)] (fun _ => 0) ret23c.toBitVec
  have hwf23c : env23c.WF := Env.wf_of
    ⟨⟨fun j hj => hke23b _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩,
     ⟨fun j hj => by change (st23b.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j)).isSome = true
                     rw [hgotMs j hj]; rfl, hgm.2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapFmGm)
  have hm23c : Match env23c sB23c st23b.data := by
    have hm0 := match_ofMachine (m := st23b.data) (regions := [(frmM8, 2840), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := ret23c.toBitVec) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp23b.trans hfrmEq, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro j hj
    show st23b.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memset").toBitVec j)
    rw [Nat.zero_add]; exact hgotMs j hj
  have hpc23b' : st23b.pc = Host.addrOf (k + (VerifyBytes.b23Offset + 21)) := by
    simp only [PcOk] at hpc23b; rw [hpc23b, Nat.add_assoc]; rfl
  refine exec_at (infix_of b23c_in_code (by decide) hp) vb_b23c hwf23c (fun _ _ => rfl) hpc23b' hm23c
    fun st23c hm23c' hpc23c => ?_
  have hke23c : Kept m0.dmem st23c.data.dmem := fun p hp' => hm23c'.kept hwf23c p (hke23b p hp')
  have hsame23c_b : SameOutside st23b.data.dmem st23c.data.dmem
      (fun p => InRange (frm + 8#64) 24 p ∨ InRange frmM8 8 p) := fun p hp' => by
    apply hm23c'.get?_mem0 hwf23c
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at hb h1 h2; cases hb; apply hp')
    · right; rw [inRange_iff (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
    · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame23c_0 : SameOutside st0.data.dmem st23c.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame23c_b p (by rintro (h | h); exact hp' (.inl h)
                         exact hp' (.inr (.inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))))))),
        hsame23b_0 p hp']
  have hsame23c_sb : SameOutside m0.dmem st23c.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame23c_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp23c : rspOf st23c.data = frmM8 := (hm23c'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hshr1 : ext .W32 (BitVec.ushiftRight (low .W32 (BitVec.ofNat 64 (e >>> z))) (shiftCount .W32 1#64)) =
      BitVec.ofNat 64 (e >>> (z + 1)) := by
    rw [show shiftCount .W32 1#64 = 1 by decide]
    apply BitVec.eq_of_toNat_eq
    have hlt32 : e >>> z < 4294967296 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) heLt
    have hlt32' : e >>> (z + 1) < 4294967296 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) heLt
    simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    rw [show ((BitVec.setWidth 32 (BitVec.ofNat 64 (e >>> z))).ushiftRight 1).toNat =
          (BitVec.setWidth 32 (BitVec.ofNat 64 (e >>> z))).toNat >>> 1 from BitVec.toNat_ushiftRight _ _,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (2 : Nat) ^ 64 = 18446744073709551616 from rfl, show (2 : Nat) ^ 32 = 4294967296 from rfl,
      Nat.mod_eq_of_lt (show e >>> z < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt hlt32, Nat.shiftRight_add]
  have hrbp23c : st23c.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := by
    rw [hm23c'.regs .rbp _ rfl]; sym_simp
    rw [show env23c.regs .rbp = BitVec.ofNat 64 (e >>> z) from hrbp23b]; exact hshr1
  have hr13_23c : st23c.data.regs.get64 .r13 = frm + 200#64 := (keep hm23c hm23c' .r13 rfl rfl).trans hr13_23b
  have hr14_23c : st23c.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (keep hm23c hm23c' .r14 rfl rfl).trans hr14_23b
  have hr15_23c : st23c.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (keep hm23c hm23c' .r15 rfl rfl).trans hr15_23b
  have hrbx23c : st23c.data.regs.get64 .rbx = frm + 1176#64 := (keep hm23c hm23c' .rbx rfl rfl).trans hrbx23b
  have hr12_23c : st23c.data.regs.get64 .r12 = sig + 1624#64 := (keep hm23c hm23c' .r12 rfl rfl).trans hr12_23b
  have hadrs23c : BytesAt st23c.data.dmem (frm + 8#64) adrsT := by
    apply bytesAt_of_get?; intro j hj
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [show frm + 8#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (16 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (8 + j) = 16 + j by omega]]
    rw [hm23c'.mem 0 frmM8 2840 rfl (16 + j) (by omega)]
    have hflat : adrsT.getD j 0 =
        if j < 9 then 0 else if j = 9 then 2 else if j < 14 then 0
        else if j < 18 then (be32 (z + 1).toUInt32).getD (j - 14) 0
        else (be32 (e >>> (z + 1)).toUInt32).getD (j - 18) 0 := by
      have h10L : (List.replicate 9 (0 : UInt8) ++ [2]).length = 10 := rfl
      have h14L : (List.replicate 9 (0 : UInt8) ++ [2] ++ be32 0).length = 14 := by simp [length_be32]
      have h18L : (List.replicate 9 (0 : UInt8) ++ [2] ++ be32 0 ++ be32 (z + 1).toUInt32).length = 18 := by simp [length_be32]
      have hbe0 : be32 0 = [0, 0, 0, 0] := rfl
      simp only [adrsT, adrs]
      by_cases h10 : j < 10
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), h10L, hbe0]
          interval_cases j <;> rfl
        · by_cases h18 : j < 18
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h14L]
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), h18L]
    rw [hflat]
    by_cases h8 : j < 8
    · rw [show memByte env23c _ 0 frmM8 (16 + j) = some (byteOf (Sym.eval env23c (.lit 0)) j) by interval_cases j <;> rfl]
      simp only [show j < 9 by omega, ↓reduceIte]; sym_simp; interval_cases j <;> rfl
    · by_cases h10 : j < 10
      · rw [show memByte env23c _ 0 frmM8 (16 + j) = some (byteOf (Sym.eval env23c (.lit 512)) (j - 8)) by interval_cases j <;> rfl]
        sym_simp; interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · rw [show memByte env23c _ 0 frmM8 (16 + j) = some (byteOf (Sym.eval env23c (.lit 0)) (j - 10)) by interval_cases j <;> rfl]
          simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]; sym_simp
          interval_cases j <;> rfl
        · by_cases h18 : j < 18
          · rw [show memByte env23c _ 0 frmM8 (16 + j) = some (byteOf (Sym.eval env23c
                (.un .trunc .W32 (.un .bswap .W32 (.un .trunc .W32 (.reg .r15))))) (j - 14)) by interval_cases j <;> rfl]
            simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte]; sym_simp
            rw [show env23c.regs .r15 = BitVec.ofNat 64 (z + 1) from hr15_23b]
            have htr : ext .W32 (low .W32 (BitVec.ofNat 64 (z + 1))) = BitVec.ofNat 64 (z + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [ext, low, Width.bits, BitVec.toNat_ofNat]; omega
            rw [htr, byteOf_trunc32_bswap32 _ (by omega), byteOf_ofNat_eq_be32 (by omega) (by omega)]
          · rw [show memByte env23c _ 0 frmM8 (16 + j) = some (byteOf (Sym.eval env23c
                (.un .trunc .W32 (.un .bswap .W32 (.bin .shr .W32 (.reg .rbp) (.lit 1))))) (j - 18)) by interval_cases j <;> rfl]
            simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte]; sym_simp
            rw [show env23c.regs .rbp = BitVec.ofNat 64 (e >>> z) from hrbp23b, hshr1,
              byteOf_trunc32_bswap32 _ (by omega),
              byteOf_ofNat_eq_be32 (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) heLt) (by omega)]
  have hrdi23c : st23c.data.regs.get64 .rdi = frm + 1176#64 := (hm23c'.regs .rdi _ rfl).trans hrbx23b
  have hrsi23c : st23c.data.regs.get64 .rsi = 0#64 := hm23c'.regs .rsi _ rfl
  have hrdx23c : (st23c.data.regs.get64 .rdx).toNat = 344 := by rw [hm23c'.regs .rdx _ rfl]; rfl
  have hmsPre : XmssMemsetPre st23c.data :=
    ⟨stackOk_callee hstk hke23c hrsp23c (by decide),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi23c, hrdx23c]; intro j hj; rw [addr_add]; exact hke23c _ (mapped_frm hstk _ (by omega)),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi23c, hrdx23c]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi23c, hrdx23c]; exact apart_frm_callee hstk hrsp23c (by decide) (by decide)⟩
  refine call_then hpc23c hmemset hmsPre fun st24a hpc24a hrsp24a hmsPost => ?_
  obtain ⟨_, hfil24a, hsame24a_23c, hsav24a⟩ := hmsPost
  dsimp only [EthXmss.Model.X64.reg] at hfil24a hsame24a_23c
  rw [hrdi23c, hrdx23c, hrsi23c] at hfil24a; rw [hrdi23c, hrdx23c] at hsame24a_23c
  have hke24a : Kept m0.dmem st24a.data.dmem := fun p hp' => hsav24a.2 p (hke23c p hp')
  have hsame24a_0 : SameOutside st0.data.dmem st24a.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame24a_23c p (by
          rintro (h344 | h8)
          · exact hp' (.inr (.inr (.inr (.inr (.inl h344)))))
          · exact hp' (.inr (.inr (.inr (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp23c (by decide) h8
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega))))))),
        hsame23c_0 p hp']
  have hsame24a_sb : SameOutside m0.dmem st24a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame24a_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hpc24 : st24a.pc = Host.addrOf (k + VerifyBytes.b24Offset) := by
    rw [hpc24a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b23Offset + (21 + b23c.length) = VerifyBytes.b24Offset by decide]
  have hrsp24 : rspOf st24a.data = frm := by rw [hrsp24a, hrsp23c, hfrmEq]
  have hrbx24 : st24a.data.regs.get64 .rbx = frm + 1176#64 := (hsav24a.1 .rbx (by decide)).trans hrbx23c
  have hr12_24 : st24a.data.regs.get64 .r12 = sig + 1624#64 := (hsav24a.1 .r12 (by decide)).trans hr12_23c
  have hr13_24 : st24a.data.regs.get64 .r13 = frm + 200#64 := (hsav24a.1 .r13 (by decide)).trans hr13_23c
  have hr14_24 : st24a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (hsav24a.1 .r14 (by decide)).trans hr14_23c
  have hr15_24 : st24a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (hsav24a.1 .r15 (by decide)).trans hr15_23c
  have hrbp24 : st24a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := (hsav24a.1 .rbp (by decide)).trans hrbp23c
  have hholds0 : HasherHolds (EthXmss.Model.X64.bytesOf st24a.data.dmem (frm + 1176#64) 344) [] := by
    have := bytesOf_of_bytesAt hfil24a; rw [List.length_replicate] at this; rw [this]; exact holds_new
  have hadrs24a : BytesAt st24a.data.dmem (frm + 8#64) adrsT := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame24a_23c _ (by
      rintro (h344 | h8)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
      · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp23c (by decide) h8
        rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega)]
    exact hadrs23c j hj
  have hch24a : BytesAt st24a.data.dmem (frm + 200#64) children := fun j hj => by
    have hj40 : j < 40 := hchL ▸ hj
    rw [hsame24a_23c _ (by
          rintro (h344 | h8)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp23c (by decide) h8
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame23c_b _ (by
          rintro (h | h)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h; omega
          · rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h; omega)]
    exact hch23b j hj
  -- 4) b24 + update(frm+1176, pk, 20)
  let ret24 := Host.addrOf (k + VerifyBytes.b24Offset + VerifyBytes.b24.length)
  let env24 := Env.ofMachine st24a.data [(frmM8, 2840)] (fun _ => 0) ret24.toBitVec
  have hwf24 : env24.WF := Env.wf_of ⟨⟨fun j hj => hke24a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm24 : Match env24 sB24 st24a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp24.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hldPk24 : env24.load 0 136 8 = pk := by
    have hw : WordAt env24.mem0 (frmM8 + 136#64) pk := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      simp only [env24, Env.ofMachine_mem0,
        show frmM8 + 136#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (128 + j) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (128 + j) = 136 + j by omega]]
      rw [hsame24a_0 _ (foldMod_disj_frm hstk (by omega)), ← addr_add]
      exact hpkW0 j (by simp [hj])
    exact load_of_wordAt (env := env24) (r := 0) (off := 136) hw
  refine exec_at (infix_of VerifyBytes.b24_in_code (by decide) hp) vb_b24 hwf24 (fun _ _ => rfl) hpc24 hm24
    fun st24b hm24' hpc24b => ?_
  have hke24b : Kept m0.dmem st24b.data.dmem := fun p hp' => hm24'.kept hwf24 p (hke24a p hp')
  have hsame24b_a : SameOutside st24a.data.dmem st24b.data.dmem (InRange frmM8 8) :=
    same_region hm24' hwf24 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame24b_0 : SameOutside st0.data.dmem st24b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame24b_a p (fun h => hp' (.inr (.inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))))))),
        hsame24a_0 p hp']
  have hsame24b_sb : SameOutside m0.dmem st24b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame24b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp24b : rspOf st24b.data = frmM8 := (hm24'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi24b : st24b.data.regs.get64 .rdi = frm + 1176#64 := (hm24'.regs .rdi _ rfl).trans hrbx24
  have hrsi24b : st24b.data.regs.get64 .rsi = pk := (hm24'.regs .rsi _ rfl).trans hldPk24
  have hrdx24b : (st24b.data.regs.get64 .rdx).toNat = 20 := by rw [hm24'.regs .rdx _ rfl]; rfl
  have hpk24b : BytesAt st24b.data.dmem pk (pkB.take 20) := fun j hj => by
    have hj20 : j < 20 := by simp [hpkL] at hj; exact hj
    rw [hsame24b_sb _ (by
      unfold NoWrap at hpkNw; unfold Apart at hpkAp
      change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3552 (pk + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact bytesAt_take 20 hpkB j hj
  have hupd1Pre : UpdatePre [] st24b.data := by
    refine ⟨by rw [hrdx24b]; decide, stackOk_callee hstk hke24b hrsp24b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame24b_sb, hrcNw, apart_sb_callee hstk hrsp24b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame24b_sb hgot hrsp24b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi24b]; intro j hj; rw [addr_add]; exact hke24b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi24b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi24b]; exact apart_frm_callee hstk hrsp24b (by decide) (by decide),
      by rw [hrdi24b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi24b, bytesOf_congr (d := st24a.data.dmem) fun j hj =>
            hsame24b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds0,
      by rw [hrsi24b, hrdx24b]; intro j hj; change (st24b.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true
         rw [hpk24b j (by simp [hpkL, hj])]; rfl,
      by rw [hrsi24b, hrdx24b]; unfold NoWrap at hpkNw ⊢; omega,
      by rw [hrsi24b, hrdx24b]
         have h := apart_sb_callee (s := Update.updateStack) hstk hrsp24b (by decide) hpkAp
         unfold Apart at h ⊢; omega,
      by rw [hrdi24b, hrsi24b, hrdx24b]
         have h : Apart pk 40 (frm + 1176#64) 344 := apart_sb_frm hstk (o := 1176) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc24b (hupdate []) hupd1Pre fun st25a hpc25a hrsp25a hupd1Post => ?_
  obtain ⟨hholds1, hsame25a_24b, hsav25a⟩ := hupd1Post
  rw [hrdi24b, hrsi24b, hrdx24b] at hholds1; rw [hrdi24b] at hsame25a_24b
  have hbytesPk : EthXmss.Model.X64.bytesOf st24b.data.dmem pk 20 = pkB.take 20 := by
    have := bytesOf_of_bytesAt hpk24b; rwa [show (pkB.take 20).length = 20 by simp [hpkL]] at this
  rw [hbytesPk, List.nil_append] at hholds1
  have hke25a : Kept m0.dmem st25a.data.dmem := fun p hp' => hsav25a.2 p (hke24b p hp')
  have hsame25a_0 : SameOutside st0.data.dmem st25a.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame25a_24b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inr (.inr (.inr (.inl h344)))))
          · exact hp' (.inr (.inr (.inr (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp24b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega))))))),
        hsame24b_0 p hp']
  have hsame25a_sb : SameOutside m0.dmem st25a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame25a_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hpc25 : st25a.pc = Host.addrOf (k + VerifyBytes.b25Offset) := by
    rw [hpc25a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b24Offset + VerifyBytes.b24.length = VerifyBytes.b25Offset by decide]
  have hrsp25 : rspOf st25a.data = frm := by rw [hrsp25a, hrsp24b, hfrmEq]
  have hrbx25 : st25a.data.regs.get64 .rbx = frm + 1176#64 := (hsav25a.1 .rbx (by decide)).trans ((keep hm24 hm24' .rbx rfl rfl).trans hrbx24)
  have hr12_25 : st25a.data.regs.get64 .r12 = sig + 1624#64 := (hsav25a.1 .r12 (by decide)).trans ((keep hm24 hm24' .r12 rfl rfl).trans hr12_24)
  have hr13_25 : st25a.data.regs.get64 .r13 = frm + 200#64 := (hsav25a.1 .r13 (by decide)).trans ((keep hm24 hm24' .r13 rfl rfl).trans hr13_24)
  have hr14_25 : st25a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (hsav25a.1 .r14 (by decide)).trans ((keep hm24 hm24' .r14 rfl rfl).trans hr14_24)
  have hr15_25 : st25a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (hsav25a.1 .r15 (by decide)).trans ((keep hm24 hm24' .r15 rfl rfl).trans hr15_24)
  have hrbp25 : st25a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := (hsav25a.1 .rbp (by decide)).trans ((keep hm24 hm24' .rbp rfl rfl).trans hrbp24)
  -- 5) b25 + update(frm+1176, frm+8, 22)
  let ret25 := Host.addrOf (k + VerifyBytes.b25Offset + VerifyBytes.b25.length)
  let env25 := Env.ofMachine st25a.data [(frmM8, 2840)] (fun _ => 0) ret25.toBitVec
  have hwf25 : env25.WF := Env.wf_of ⟨⟨fun j hj => hke25a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm25 : Match env25 sB25 st25a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp25.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b25_in_code (by decide) hp) vb_b25 hwf25 (fun _ _ => rfl) hpc25 hm25
    fun st25b hm25' hpc25b => ?_
  have hke25b : Kept m0.dmem st25b.data.dmem := fun p hp' => hm25'.kept hwf25 p (hke25a p hp')
  have hsame25b_a : SameOutside st25a.data.dmem st25b.data.dmem (InRange frmM8 8) :=
    same_region hm25' hwf25 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame25b_0 : SameOutside st0.data.dmem st25b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame25b_a p (fun h => hp' (.inr (.inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))))))),
        hsame25a_0 p hp']
  have hsame25b_sb : SameOutside m0.dmem st25b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame25b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp25b : rspOf st25b.data = frmM8 := (hm25'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi25b : st25b.data.regs.get64 .rdi = frm + 1176#64 := (hm25'.regs .rdi _ rfl).trans hrbx25
  have hrsi25b : st25b.data.regs.get64 .rsi = frm + 8#64 := by
    rw [hm25'.regs .rsi _ rfl]; sym_simp; rw [show env25.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdx25b : (st25b.data.regs.get64 .rdx).toNat = 22 := by rw [hm25'.regs .rdx _ rfl]; rfl
  have hadrs25b : BytesAt st25b.data.dmem (frm + 8#64) adrsT := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [hsame25b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame25a_24b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp24b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame24b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hadrs24a j hj
  have hupd2Pre : UpdatePre (pkB.take 20) st25b.data := by
    refine ⟨by rw [hrdx25b]; decide, stackOk_callee hstk hke25b hrsp25b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame25b_sb, hrcNw, apart_sb_callee hstk hrsp25b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame25b_sb hgot hrsp25b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi25b]; intro j hj; rw [addr_add]; exact hke25b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi25b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi25b]; exact apart_frm_callee hstk hrsp25b (by decide) (by decide),
      by rw [hrdi25b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi25b, bytesOf_congr (d := st25a.data.dmem) fun j hj =>
            hsame25b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds1,
      by rw [hrsi25b, hrdx25b]; intro j hj; rw [addr_add]; exact hke25b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi25b, hrdx25b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi25b, hrdx25b]; exact apart_frm_callee hstk hrsp25b (by decide) (by decide),
      by rw [hrdi25b, hrsi25b, hrdx25b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc25b (hupdate (pkB.take 20)) hupd2Pre fun st26a hpc26a hrsp26a hupd2Post => ?_
  obtain ⟨hholds2, hsame26a_25b, hsav26a⟩ := hupd2Post
  rw [hrdi25b, hrsi25b, hrdx25b] at hholds2; rw [hrdi25b] at hsame26a_25b
  have hbytesAdrs : EthXmss.Model.X64.bytesOf st25b.data.dmem (frm + 8#64) 22 = adrsT := by
    have := bytesOf_of_bytesAt hadrs25b; rwa [length_adrs] at this
  rw [hbytesAdrs] at hholds2
  have hke26a : Kept m0.dmem st26a.data.dmem := fun p hp' => hsav26a.2 p (hke25b p hp')
  have hsame26a_0 : SameOutside st0.data.dmem st26a.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame26a_25b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inr (.inr (.inr (.inl h344)))))
          · exact hp' (.inr (.inr (.inr (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp25b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega))))))),
        hsame25b_0 p hp']
  have hsame26a_sb : SameOutside m0.dmem st26a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame26a_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hpc26 : st26a.pc = Host.addrOf (k + VerifyBytes.b26Offset) := by
    rw [hpc26a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b25Offset + VerifyBytes.b25.length = VerifyBytes.b26Offset by decide]
  have hrsp26 : rspOf st26a.data = frm := by rw [hrsp26a, hrsp25b, hfrmEq]
  have hrbx26 : st26a.data.regs.get64 .rbx = frm + 1176#64 := (hsav26a.1 .rbx (by decide)).trans ((keep hm25 hm25' .rbx rfl rfl).trans hrbx25)
  have hr12_26 : st26a.data.regs.get64 .r12 = sig + 1624#64 := (hsav26a.1 .r12 (by decide)).trans ((keep hm25 hm25' .r12 rfl rfl).trans hr12_25)
  have hr13_26 : st26a.data.regs.get64 .r13 = frm + 200#64 := (hsav26a.1 .r13 (by decide)).trans ((keep hm25 hm25' .r13 rfl rfl).trans hr13_25)
  have hr14_26 : st26a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (hsav26a.1 .r14 (by decide)).trans ((keep hm25 hm25' .r14 rfl rfl).trans hr14_25)
  have hr15_26 : st26a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (hsav26a.1 .r15 (by decide)).trans ((keep hm25 hm25' .r15 rfl rfl).trans hr15_25)
  have hrbp26 : st26a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := (hsav26a.1 .rbp (by decide)).trans ((keep hm25 hm25' .rbp rfl rfl).trans hrbp25)
  -- 6) b26 + update(frm+1176, frm+200, 40)
  let ret26 := Host.addrOf (k + VerifyBytes.b26Offset + VerifyBytes.b26.length)
  let env26 := Env.ofMachine st26a.data [(frmM8, 2840)] (fun _ => 0) ret26.toBitVec
  have hwf26 : env26.WF := Env.wf_of ⟨⟨fun j hj => hke26a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm26 : Match env26 sB26 st26a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp26.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b26_in_code (by decide) hp) vb_b26 hwf26 (fun _ _ => rfl) hpc26 hm26
    fun st26b hm26' hpc26b => ?_
  have hke26b : Kept m0.dmem st26b.data.dmem := fun p hp' => hm26'.kept hwf26 p (hke26a p hp')
  have hsame26b_a : SameOutside st26a.data.dmem st26b.data.dmem (InRange frmM8 8) :=
    same_region hm26' hwf26 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame26b_0 : SameOutside st0.data.dmem st26b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame26b_a p (fun h => hp' (.inr (.inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))))))),
        hsame26a_0 p hp']
  have hsame26b_sb : SameOutside m0.dmem st26b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame26b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp26b : rspOf st26b.data = frmM8 := (hm26'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi26b : st26b.data.regs.get64 .rdi = frm + 1176#64 := (hm26'.regs .rdi _ rfl).trans hrbx26
  have hrsi26b : st26b.data.regs.get64 .rsi = frm + 200#64 := (hm26'.regs .rsi _ rfl).trans hr13_26
  have hrdx26b : (st26b.data.regs.get64 .rdx).toNat = 40 := by rw [hm26'.regs .rdx _ rfl]; rfl
  have hch26b : BytesAt st26b.data.dmem (frm + 200#64) children := fun j hj => by
    have hj40 : j < 40 := hchL ▸ hj
    rw [hsame26b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame26a_25b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp25b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame25b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega),
        hsame25a_24b _ (by
          rintro (h344 | hstkU)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), addr_add, add_toNat (by omega)] at h344; omega
          · have h720 : InRange sb 720 _ := inRange_callee_sub hstk hrsp24b (by decide) hstkU
            rw [inRange_iff (by omega), addr_add, add_toNat (by omega)] at h720; omega),
        hsame24b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hch24a j hj
  have hupd3Pre : UpdatePre (pkB.take 20 ++ adrsT) st26b.data := by
    refine ⟨by rw [hrdx26b]; decide, stackOk_callee hstk hke26b hrsp26b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame26b_sb, hrcNw, apart_sb_callee hstk hrsp26b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame26b_sb hgot hrsp26b (by decide) (by decide) (fun _ _ _ h => nomatch h),
      by rw [hrdi26b]; intro j hj; rw [addr_add]; exact hke26b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi26b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi26b]; exact apart_frm_callee hstk hrsp26b (by decide) (by decide),
      by rw [hrdi26b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrdi26b, bytesOf_congr (d := st26a.data.dmem) fun j hj =>
            hsame26b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds2,
      by rw [hrsi26b, hrdx26b]; intro j hj; rw [addr_add]; exact hke26b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi26b, hrdx26b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi26b, hrdx26b]; exact apart_frm_callee hstk hrsp26b (by decide) (by decide),
      by rw [hrdi26b, hrsi26b, hrdx26b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc26b (hupdate (pkB.take 20 ++ adrsT)) hupd3Pre fun st27a hpc27a hrsp27a hupd3Post => ?_
  obtain ⟨hholds3, hsame27a_26b, hsav27a⟩ := hupd3Post
  rw [hrdi26b, hrsi26b, hrdx26b] at hholds3; rw [hrdi26b] at hsame27a_26b
  have hbytesCh : EthXmss.Model.X64.bytesOf st26b.data.dmem (frm + 200#64) 40 = children := by
    have := bytesOf_of_bytesAt hch26b; rwa [hchL] at this
  rw [hbytesCh] at hholds3
  have hke27a : Kept m0.dmem st27a.data.dmem := fun p hp' => hsav27a.2 p (hke26b p hp')
  have hsame27a_0 : SameOutside st0.data.dmem st27a.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame27a_26b p (by
          rintro (h344 | hstkU)
          · exact hp' (.inr (.inr (.inr (.inr (.inl h344)))))
          · exact hp' (.inr (.inr (.inr (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp26b (by decide) hstkU
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega))))))),
        hsame26b_0 p hp']
  have hsame27a_sb : SameOutside m0.dmem st27a.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame27a_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hpc27 : st27a.pc = Host.addrOf (k + VerifyBytes.b27Offset) := by
    rw [hpc27a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b26Offset + VerifyBytes.b26.length = VerifyBytes.b27Offset by decide]
  have hrsp27 : rspOf st27a.data = frm := by rw [hrsp27a, hrsp26b, hfrmEq]
  have hrbx27 : st27a.data.regs.get64 .rbx = frm + 1176#64 := (hsav27a.1 .rbx (by decide)).trans ((keep hm26 hm26' .rbx rfl rfl).trans hrbx26)
  have hr12_27 : st27a.data.regs.get64 .r12 = sig + 1624#64 := (hsav27a.1 .r12 (by decide)).trans ((keep hm26 hm26' .r12 rfl rfl).trans hr12_26)
  have hr14_27 : st27a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (hsav27a.1 .r14 (by decide)).trans ((keep hm26 hm26' .r14 rfl rfl).trans hr14_26)
  have hr15_27 : st27a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (hsav27a.1 .r15 (by decide)).trans ((keep hm26 hm26' .r15 rfl rfl).trans hr15_26)
  have hrbp27 : st27a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := (hsav27a.1 .rbp (by decide)).trans ((keep hm26 hm26' .rbp rfl rfl).trans hrbp26)
  -- 7) b27 + finalize(frm+544, frm+1176)
  let ret27 := Host.addrOf (k + VerifyBytes.b27Offset + VerifyBytes.b27.length)
  let env27 := Env.ofMachine st27a.data [(frmM8, 2840)] (fun _ => 0) ret27.toBitVec
  have hwf27 : env27.WF := Env.wf_of ⟨⟨fun j hj => hke27a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm27 : Match env27 sB27 st27a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp27.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b27_in_code (by decide) hp) vb_b27 hwf27 (fun _ _ => rfl) hpc27 hm27
    fun st27b hm27' hpc27b => ?_
  have hke27b : Kept m0.dmem st27b.data.dmem := fun p hp' => hm27'.kept hwf27 p (hke27a p hp')
  have hsame27b_a : SameOutside st27a.data.dmem st27b.data.dmem (InRange frmM8 8) :=
    same_region hm27' hwf27 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame27b_0 : SameOutside st0.data.dmem st27b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame27b_a p (fun h => hp' (.inr (.inr (.inr (.inr (.inr (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))))))),
        hsame27a_0 p hp']
  have hsame27b_sb : SameOutside m0.dmem st27b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame27b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hrsp27b : rspOf st27b.data = frmM8 := (hm27'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi27b : st27b.data.regs.get64 .rdi = frm + 544#64 := by
    rw [hm27'.regs .rdi _ rfl]; sym_simp; rw [show env27.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi27b : st27b.data.regs.get64 .rsi = frm + 1176#64 := (hm27'.regs .rsi _ rfl).trans hrbx27
  have hfinPre : FinalizePre (pkB.take 20 ++ adrsT ++ children) st27b.data := by
    refine ⟨stackOk_callee hstk hke27b hrsp27b (by decide),
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame27b_sb, hrcNw, apart_sb_callee hstk hrsp27b (by decide) hrcAp⟩,
      gotAt_callee hstk hsame27b_sb hgot hrsp27b (by decide) (by decide) (fun l hl p hp' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hp'; subst hl; subst hp'
        dsimp only; rw [hrsi27b]; exact apart_sb_frm hstk (by decide) (hgot.1 "memset" (by simp)).2.2.1),
      by rw [hrsi27b]; intro j hj; rw [addr_add]; exact hke27b _ (mapped_frm hstk _ (by omega)),
      by rw [hrsi27b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi27b]; exact apart_frm_callee hstk hrsp27b (by decide) (by decide),
      by rw [hrsi27b]; exact apart_sb_frm hstk (by decide) hrcAp,
      by rw [hrsi27b, bytesOf_congr (d := st27a.data.dmem) fun j hj =>
            hsame27b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]; exact hholds3,
      by rw [hrdi27b]; intro j hj; rw [addr_add]; exact hke27b _ (mapped_frm hstk _ (by omega)),
      by rw [hrdi27b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi27b]; exact apart_frm_callee hstk hrsp27b (by decide) (by decide),
      by rw [hrsi27b, hrdi27b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc27b (hfinalize (pkB.take 20 ++ adrsT ++ children)) hfinPre fun st28a hpc28a hrsp28a hfinPost => ?_
  obtain ⟨hdig28a, hsame28a_27b, hsav28a⟩ := hfinPost
  rw [hrdi27b] at hdig28a; rw [hrdi27b, hrsi27b] at hsame28a_27b
  have hke28a : Kept m0.dmem st28a.data.dmem := fun p hp' => hsav28a.2 p (hke27b p hp')
  have hsame28a_0 : SameOutside st0.data.dmem st28a.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame28a_27b p (by
          rintro (h32 | h344 | hstkF)
          · exact hp' (.inr (.inr (.inr (.inl h32))))
          · exact hp' (.inr (.inr (.inr (.inr (.inl h344)))))
          · exact hp' (.inr (.inr (.inr (.inr (.inr (by
              have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp27b (by decide) hstkF
              rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega))))))),
        hsame27b_0 p hp']
  have hpc28 : st28a.pc = Host.addrOf (k + VerifyBytes.b28Offset) := by
    rw [hpc28a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b27Offset + VerifyBytes.b27.length = VerifyBytes.b28Offset by decide]
  have hrsp28 : rspOf st28a.data = frm := by rw [hrsp28a, hrsp27b, hfrmEq]
  have hrbx28 : st28a.data.regs.get64 .rbx = frm + 1176#64 := (hsav28a.1 .rbx (by decide)).trans ((keep hm27 hm27' .rbx rfl rfl).trans hrbx27)
  have hr12_28 : st28a.data.regs.get64 .r12 = sig + 1624#64 := (hsav28a.1 .r12 (by decide)).trans ((keep hm27 hm27' .r12 rfl rfl).trans hr12_27)
  have hr14_28 : st28a.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * (z + 1)) := (hsav28a.1 .r14 (by decide)).trans ((keep hm27 hm27' .r14 rfl rfl).trans hr14_27)
  have hr15_28 : st28a.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) := (hsav28a.1 .r15 (by decide)).trans ((keep hm27 hm27' .r15 rfl rfl).trans hr15_27)
  have hrbp28 : st28a.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> (z + 1)) := (hsav28a.1 .rbp (by decide)).trans ((keep hm27 hm27' .rbp rfl rfl).trans hrbp27)
  -- 8) b28: copy 20B frm+544..564 -> frm+160..180, r15 += 1, cmp r14 640
  let env28 := Env.ofMachine st28a.data [(frmM8, 2840)]
  have hwf28 : env28.WF := Env.wf_of ⟨⟨fun j hj => hke28a _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm28 : Match env28 sB28 st28a.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp28.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b28_in_code (by decide) hp) vb_b28 hwf28 nofun hpc28 hm28
    fun st28b hm28' hpc28b => ?_
  have hsame28b_0 : SameOutside st0.data.dmem st28b.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hm28'.get?_mem0 hwf28 (by
          rintro ⟨w, hw, b, sz, hb, h1, h2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> (
            dsimp only at hb h1 h2; cases hb; apply hp'; right; left
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
    exact hsame28a_0 p hp'
  have hsame28b_sb : SameOutside m0.dmem st28b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame28b_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have liftW28 : ∀ (o : Nat) {v : BitVec 64}, (o = 128 ∨ o = 192 ∨ o = 1168 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st28b.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame28b_0 _ (foldMod_disj_frm hstk (by omega)), ← addr_add]; exact hw j (by simp [hj])
  refine .done _ ⟨?_, (hm28'.regs .rsp _ rfl).trans hfrmEq.symm,
    (keep hm28 hm28' .r14 rfl rfl).trans hr14_28, ?_,
    (keep hm28 hm28' .rbp rfl rfl).trans hrbp28,
    (keep hm28 hm28' .rbx rfl rfl).trans hrbx28,
    (keep hm28 hm28' .r12 rfl rfl).trans hr12_28,
    ⟨liftW28 2776 (by omega) hfs0.1, liftW28 2784 (by omega) hfs0.2.1, liftW28 2792 (by omega) hfs0.2.2.1,
     liftW28 2800 (by omega) hfs0.2.2.2.1, liftW28 2808 (by omega) hfs0.2.2.2.2.1, liftW28 2816 (by omega) hfs0.2.2.2.2.2.1,
     fun j hj => by rw [hsame28b_0 _ (foldMod_disj_frm hstk (by omega))]; exact hfs0.2.2.2.2.2.2.1 j hj,
     liftW28 192 (by omega) hfs0.2.2.2.2.2.2.2⟩,
    liftW28 128 (by omega) hpkW0, liftW28 1168 (by omega) hpk20W0, ?_, hsame28b_sb,
    fun p hp' => hm28'.kept hwf28 p (hke28a p hp')⟩
  · have hcond : SBool.eval env28 (SBool.cmp CmpOp.eq Width.W64 (Sym.reg Reg64.r14) (Sym.lit 640)).not =
        decide (z + 1 < 32) := by
      sym_simp; rw [show env28.regs .r14 = BitVec.ofNat 64 (20 * (z + 1)) from hr14_28]
      by_cases hlt : z + 1 < 32
      · simp only [hlt, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
      · have hz31 : z + 1 = 32 := by omega
        simp only [hz31]; decide
    simp only [PcOk] at hpc28b; rw [hcond] at hpc28b
    by_cases hlt : z + 1 < 32
    · simp only [hlt, decide_true, ↓reduceIte] at hpc28b ⊢
      exact hpc28b.trans (hp.label VerifyBytes.label_9_at)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc28b ⊢
      rw [hpc28b, Nat.add_assoc, show VerifyBytes.b28Offset + VerifyBytes.b28.length = VerifyBytes.b29Offset by decide]
  · rw [hm28'.regs .r15 _ rfl]; sym_simp
    rw [show env28.regs .r15 = BitVec.ofNat 64 (z + 1) from hr15_28]
    apply BitVec.eq_of_toNat_eq
    simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  · apply bytesAt_of_get?; intro j hj
    have hj20 : j < 20 := by rw [node, length_th] at hj; exact hj
    rw [show frm + 160#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (168 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (160 + j) = 168 + j by omega]]
    rw [hm28'.mem 0 frmM8 2840 rfl (168 + j) (by omega)]
    have hnd : (node (pkB.take 20) (z + 1) (e >>> (z + 1)).toUInt32 children).getD j 0 =
        (hashBytes (pkB.take 20 ++ adrsT ++ children)).getD j 0 := by
      simp only [node, th, adrsT, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj20]
    rw [hnd]
    have hget552 : ∀ t < 20, env28.mem0.get? (frmM8 + BitVec.ofNat 64 (552 + t)) =
        some ((hashBytes (pkB.take 20 ++ adrsT ++ children)).getD t 0) := fun t ht => by
      simp only [env28, Env.ofMachine_mem0,
        show frmM8 + BitVec.ofNat 64 (552 + t) = frm + 544#64 + BitVec.ofNat 64 t by
          rw [hfrmEq, addr_add, addr_add, show 8 + (544 + t) = 552 + t by omega]]
      exact get?_of_bytesAt hdig28a (by rw [XmssModel.length_hashBytes]; omega)
    by_cases h8 : j < 8
    · rw [show memByte env28 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env28 (.load 0 552 8)) j) by interval_cases j <;> rfl]
      sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env28) (r := 0) (off := 552) (n := 8) h8 (by decide),
        show env28.base 0 = frmM8 from rfl, hget552 j hj20, Option.getD_some]
    · by_cases h16 : j < 16
      · rw [show memByte env28 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env28 (.load 0 560 8)) (j - 8)) by interval_cases j <;> rfl]
        sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env28) (r := 0) (off := 560) (n := 8) (by omega) (by decide),
          show env28.base 0 = frmM8 from rfl, show 560 + (j - 8) = 552 + j by omega, hget552 j hj20, Option.getD_some]
      · rw [show memByte env28 _ 0 frmM8 (168 + j) = some (byteOf (Sym.eval env28 (.load 0 568 4)) (j - 16)) by interval_cases j <;> rfl]
        sym_simp; rw [EthXmss.Model.X64.Sym.byteOf_load (env := env28) (r := 0) (off := 568) (n := 4) (by omega) (by decide),
          show env28.base 0 = frmM8 from rfl, show 568 + (j - 16) = 552 + j by omega, hget552 j hj20, Option.getD_some]

/-- Stage 6 (`.LVerifyBytes_9`..`retq`): executes all 32 Merkle fold levels, runs `memcmp` against
`pk.merkleRoot`, and returns via `epilogue_ok_spec` or `epilogue_err_spec`. -/
theorem stage6_fold_and_cmp_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a))
    {pkB msgB sigB leaf : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hleafL : leaf.length = 20)
    (hver : xmssVerifyBytes pkB msgB sigB =
      (root (pkB.take 20) (u32Of (sigB.take 4).reverse) (Signature.fromBytes sigB).path leaf == pkB.drop 20))
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b23Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hr14_0 : st0.data.regs.get64 .r14 = 0#64)
    (hr15_0 : st0.data.regs.get64 .r15 = 1#64)
    (hrbp0 : st0.data.regs.get64 .rbp = BitVec.ofNat 64 (u32Of (sigB.take 4).reverse).toNat)
    (hrbx0 : st0.data.regs.get64 .rbx = stackBelow m0 vbFrameSize + 1176#64)
    (hr12_0 : st0.data.regs.get64 .r12 = m0.regs.get64 .rcx + 1624#64)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hpkW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 128#64) (m0.regs.get64 .rsi))
    (hpk20W0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 1168#64) (m0.regs.get64 .rsi + 20#64))
    (hleaf0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 160#64) leaf)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      VerifyBytesPost pkB msgB sigB m0 st.data) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, _, hgot, _, _, _, hpkB, hpkNw, hpkAp, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  unfold NoWrap at hsbNw hfrmNw hfrmM8Nw
  set pk := m0.regs.get64 .rsi
  set sig := m0.regs.get64 .rcx
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  set eU := u32Of (sigB.take 4).reverse
  set e := eU.toNat
  set path := (Signature.fromBytes sigB).path
  let foldP (z : Nat) : List UInt8 :=
    (List.range z).foldl (fun cur i =>
      let sib := path.getD i []
      node (pkB.take 20) (i + 1) (e >>> (i + 1)).toUInt32
        (if e >>> i &&& 1 = 0 then cur ++ sib else sib ++ cur)) leaf
  have hpathL : path.length = 32 := by simp [path, Signature.fromBytes]
  have hfold32 : foldP 32 = root (pkB.take 20) eU path leaf := by
    simp only [foldP, root, pathFold, hpathL]; rfl
  have hfoldLen : ∀ z, (foldP z).length = 20 := by
    intro z; induction z with
    | zero => simpa [foldP] using hleafL
    | succ m _ =>
      dsimp only [foldP]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact length_th _ _ _
  let Inv (z : Nat) (st : MachineState) : Prop :=
    z < 32 ∧ st.pc = Host.addrOf (k + VerifyBytes.b23Offset) ∧
    rspOf st.data = frm ∧
    st.data.regs.get64 .r14 = BitVec.ofNat 64 (20 * z) ∧
    st.data.regs.get64 .r15 = BitVec.ofNat 64 (z + 1) ∧
    st.data.regs.get64 .rbp = BitVec.ofNat 64 (e >>> z) ∧
    st.data.regs.get64 .rbx = frm + 1176#64 ∧
    st.data.regs.get64 .r12 = sig + 1624#64 ∧
    FrameSaved m0 st.data.dmem ∧
    WordAt st.data.dmem (frm + 128#64) pk ∧
    WordAt st.data.dmem (frm + 1168#64) (pk + 20#64) ∧
    BytesAt st.data.dmem (frm + 160#64) (foldP z) ∧
    SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
    Kept m0.dmem st.data.dmem
  have hloop : Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b29Offset) ∧
      rspOf st.data = frm ∧
      FrameSaved m0 st.data.dmem ∧
      WordAt st.data.dmem (frm + 1168#64) (pk + 20#64) ∧
      BytesAt st.data.dmem (frm + 160#64) (root (pkB.take 20) eU path leaf) ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
    refine Sym.loop (fun μ st => ∃ z, μ = 32 - z ∧ Inv z st) ?_
      ⟨0, rfl, ⟨by decide, hpc0, hrsp0, hr14_0, hr15_0, by simpa [e, eU] using hrbp0, hrbx0, hr12_0,
        hfs0, hpkW0, hpk20W0, by simpa [foldP] using hleaf0, hsame0, hke0⟩⟩
    intro _ st ⟨z, _, hz, hpc, hrsp, hr14, hr15, hrbp, hrbx, hr12, hfs, hpkW, hpk20W, hcur, hsame, hke⟩
    refine Eventually.mono (fold_step_spec hp hmemset hupdate hfinalize hpre hz (hfoldLen z)
        hpc hrsp hr14 hr15 hrbp hrbx hr12 hfs hpkW hpk20W hcur hsame hke)
      fun st' ⟨hpc', hrsp', hr14', hr15', hrbp', hrbx', hr12', hfs', hpkW', hpk20W', hcur', hsame', hke'⟩ => ?_
    have hcurEq : foldP (z + 1) = node (pkB.take 20) (z + 1) (e >>> (z + 1)).toUInt32
        (if e >>> z &&& 1 = 0 then foldP z ++ slice sigB (1624 + 20 * z) 20
         else slice sigB (1624 + 20 * z) 20 ++ foldP z) := by
      dsimp only [foldP]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hsib : path.getD z [] = slice sigB (1624 + 20 * z) 20 := by
        simp [path, Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]
      rw [hsib]
    rw [← hcurEq] at hcur'
    by_cases hlt : z + 1 < 32
    · simp only [hlt, ↓reduceIte] at hpc'
      exact .inr ⟨32 - (z + 1), by omega, z + 1, rfl,
        ⟨hlt, hpc', hrsp', hr14', hr15', hrbp', hrbx', hr12', hfs', hpkW', hpk20W', hcur', hsame', hke'⟩⟩
    · simp only [hlt, ↓reduceIte] at hpc'
      have hz32 : z + 1 = 32 := by omega
      rw [hz32, hfold32] at hcur'
      exact .inl ⟨hpc', hrsp', hfs', hpk20W', hcur', hsame', hke'⟩
  refine Eventually.bind hloop fun st29 ⟨hpc29, hrsp29, hfs29, hpk20W29, hroot29, hsame29, hke29⟩ => ?_
  -- b29 + memcmp(frm+160, pk+20, 20)
  have hgc := hgot.1 "memcmp" (by simp)
  have hgotMc : ∀ j < 8, st29.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 j) =
      some (byteOf (Labels.label "memcmp").toBitVec j) := fun j hj => by
    rw [hsame29 _ (by
      have hAp := hgc.2.2.1; have hNw := hgc.2.1; unfold NoWrap at hNw; unfold Apart at hAp
      change (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memcmp").toNat at hAp
      change ¬ InRange sb 3552 (gotAddr "memcmp" + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact GotAt.byte hgot (l := "memcmp") (by simp) hj
  have hapFmGc : Apart frmM8 2840 (gotAddr "memcmp") 8 := by
    have hAp := hgc.2.2.1; unfold Apart at hAp ⊢
    change (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memcmp").toNat at hAp; omega
  let ret29 := Host.addrOf (k + VerifyBytes.b29Offset + VerifyBytes.b29.length)
  let env29 := Env.ofMachine st29.data [(frmM8, 2840), (gotAddr "memcmp", 8)] (fun _ => 0) ret29.toBitVec
  have hwf29 : env29.WF := Env.wf_of
    ⟨⟨fun j hj => hke29 _ (mapped_frmM8 hstk j hj), by dsimp only; unfold NoWrap; omega⟩,
     ⟨fun j hj => by change (st29.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 j)).isSome = true
                     rw [hgotMc j hj]; rfl, hgc.2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapFmGc)
  have hm29 : Match env29 sB29 st29.data := by
    have hm0 := match_ofMachine (m := st29.data) (regions := [(frmM8, 2840), (gotAddr "memcmp", 8)])
      (vars := fun _ => 0) (ret := ret29.toBitVec) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.gotSlot "memcmp", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp29.trans hfrmEq, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcmp")
    intro j hj
    show st29.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memcmp").toBitVec j)
    rw [Nat.zero_add]; exact hgotMc j hj
  have hldPk20 : env29.load 0 1176 8 = pk + 20#64 := by
    have hw : WordAt env29.mem0 (frmM8 + 1176#64) (pk + 20#64) := by
      simpa [env29, Env.ofMachine_mem0, hfrmEq, addr_add] using hpk20W29
    exact load_of_wordAt (env := env29) (r := 0) (off := 1176) hw
  refine exec_at (infix_of VerifyBytes.b29_in_code (by decide) hp) vb_b29 hwf29 (fun _ _ => rfl) hpc29 hm29
    fun st29b hm29' hpc29b => ?_
  have hke29b : Kept m0.dmem st29b.data.dmem := fun p hp' => hm29'.kept hwf29 p (hke29 p hp')
  have hsame29b_a : SameOutside st29.data.dmem st29b.data.dmem (InRange frmM8 8) :=
    same_region hm29' hwf29 (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsame29b_sb : SameOutside m0.dmem st29b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame29b_a p (fun h => hp' (by
          rw [inRange_iff (by omega)] at h
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsame29 p hp']
  have hrsp29b : rspOf st29b.data = frmM8 := (hm29'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi29b : st29b.data.regs.get64 .rdi = frm + 160#64 := by
    rw [hm29'.regs .rdi _ rfl]; sym_simp; rw [show env29.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi29b : st29b.data.regs.get64 .rsi = pk + 20#64 := (hm29'.regs .rsi _ rfl).trans hldPk20
  have hrdx29b : (st29b.data.regs.get64 .rdx).toNat = 20 := by rw [hm29'.regs .rdx _ rfl]; rfl
  have hpk20_29b : BytesAt st29b.data.dmem (pk + 20#64) (pkB.drop 20) := fun j hj => by
    have hj20 : j < 20 := by simp [hpkL] at hj; exact hj
    rw [hsame29b_sb _ (by
      unfold NoWrap at hpkNw; unfold Apart at hpkAp
      change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3552 (pk + 20#64 + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    simp only [addr_add, List.getElem_drop]; exact hpkB (20 + j) (by omega)
  have hroot29b : BytesAt st29b.data.dmem (frm + 160#64) (root (pkB.take 20) eU path leaf) := fun j hj => by
    have hj20 : j < 20 := by rw [← hfold32, hfoldLen] at hj; exact hj
    rw [hsame29b_a _ (by rw [inRange_iff (by omega), addr_add, add_toNat (by omega)]; omega)]
    exact hroot29 j hj
  have hmcPre : MemcmpPre st29b.data := by
    dsimp only [MemcmpPre, EthXmss.Model.X64.reg]
    rw [hrdi29b, hrsi29b, hrdx29b]
    refine ⟨stackOk_callee hstk hke29b hrsp29b (by decide),
      fun j hj => by rw [addr_add]; exact hke29b _ (mapped_frm hstk _ (by omega)),
      fun j hj => by change (st29b.data.dmem.get? (pk + 20#64 + BitVec.ofNat 64 j)).isSome = true
                     rw [hpk20_29b j (by simp [hpkL, hj])]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap at hpkNw ⊢; rw [add_toNat (by omega)]; omega,
      by have h : Apart pk 40 (frm + 160#64) 20 := apart_sb_frm hstk (o := 160) (n := 20) (by decide) hpkAp
         unfold NoWrap at hpkNw; unfold Apart at h ⊢; rw [add_toNat (a := pk) (by omega)]; omega,
      apart_frm_callee hstk hrsp29b (by decide) (by decide),
      by have h := apart_sb_callee (s := 8) hstk hrsp29b (by decide) hpkAp
         unfold NoWrap at hpkNw; unfold Apart at h ⊢; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc29b hmemcmp hmcPre fun st30 hpc30a hrsp30a hmcPost => ?_
  obtain ⟨hsame30_29b, hcmp, hsav30⟩ := hmcPost
  dsimp only [EthXmss.Model.X64.reg] at hcmp
  rw [hrdi29b, hrsi29b, hrdx29b] at hcmp
  have hbytesRoot : EthXmss.Model.X64.bytesOf st29b.data.dmem (frm + 160#64) 20 = root (pkB.take 20) eU path leaf := by
    have := bytesOf_of_bytesAt hroot29b; rwa [show (root (pkB.take 20) eU path leaf).length = 20 by rw [← hfold32, hfoldLen]] at this
  have hbytesPkRoot : EthXmss.Model.X64.bytesOf st29b.data.dmem (pk + 20#64) 20 = pkB.drop 20 := by
    have := bytesOf_of_bytesAt hpk20_29b; rwa [show (pkB.drop 20).length = 20 by simp [hpkL]] at this
  rw [hbytesRoot, hbytesPkRoot] at hcmp
  have hke30 : Kept m0.dmem st30.data.dmem := fun p hp' => hsav30.2 p (hke29b p hp')
  have hsame30_29 : SameOutside st29.data.dmem st30.data.dmem (InRange sb 728) := fun p hp' => by
    rw [hsame30_29b p (fun h8 => hp' (by
          have h720 : InRange sb 720 p := inRange_callee_sub hstk hrsp29b (by decide) h8
          rw [inRange_iff (by omega)] at h720; rw [inRange_iff (by omega)]; omega)),
        hsame29b_a p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))]
  have hsame30_sb : SameOutside m0.dmem st30.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame30_29 p (fun h => hp' (by
          rw [inRange_iff (by omega)] at h; change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsame29 p hp']
  have hfs30 : FrameSaved m0 st30.data.dmem := by
    have liftW30 : ∀ (o : Nat) {v : BitVec 64}, o ≤ 2824 →
        WordAt st29.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st30.data.dmem (frm + BitVec.ofNat 64 o) v := by
      intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
      rw [addr_add, hsame30_29 _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega), ← addr_add]
      exact hw j (by simp [hj])
    exact ⟨liftW30 2776 (by omega) hfs29.1, liftW30 2784 (by omega) hfs29.2.1, liftW30 2792 (by omega) hfs29.2.2.1,
      liftW30 2800 (by omega) hfs29.2.2.2.1, liftW30 2808 (by omega) hfs29.2.2.2.2.1, liftW30 2816 (by omega) hfs29.2.2.2.2.2.1,
      fun j hj => by
        show st30.data.dmem.get? (frm + BitVec.ofNat 64 (2824 + j)) = _
        rw [hsame30_29 _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]; exact hfs29.2.2.2.2.2.2.1 j hj,
      liftW30 192 (by omega) hfs29.2.2.2.2.2.2.2⟩
  have hpc30 : st30.pc = Host.addrOf (k + VerifyBytes.b30Offset) := by
    rw [hpc30a]; simp only [Nat.add_assoc]; rw [show VerifyBytes.b29Offset + VerifyBytes.b29.length = VerifyBytes.b30Offset by decide]
  have hrsp30 : rspOf st30.data = frm := by rw [hrsp30a, hrsp29b, hfrmEq]
  -- b30: testl %eax, %eax; je .LVerifyBytes_12
  refine exec_at (infix_of VerifyBytes.b30_in_code (by decide) hp) vb_b30 (Env.wf_nil _) nofun hpc30
    (match_nil _) fun st30b hm30' hpc30b => ?_
  have hd30b : st30b.data.dmem = st30.data.dmem := hm30'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp30b : rspOf st30b.data = frm := (keep (match_nil _) hm30' .rsp rfl rfl).trans hrsp30
  have hcond : SBool.eval (Env.ofMachine st30.data [])
      (SBool.cmp CmpOp.eq Width.W32
        (Sym.bin BinOp.and Width.W32 (Sym.reg Reg64.rax) (Sym.reg Reg64.rax)) (Sym.lit 0)) =
      (root (pkB.take 20) eU path leaf == pkB.drop 20) := by
    sym_simp
    have hsimp : low .W32 (ext .W32 (low .W32 (st30.data.regs.get64 .rax) &&& low .W32 (st30.data.regs.get64 .rax))) =
        low .W32 (st30.data.regs.get64 .rax) := by
      rw [BitVec.and_self]; apply BitVec.eq_of_toNat_eq
      simp only [ext, low, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]; omega
    show (low .W32 (ext .W32 (low .W32 (st30.data.regs.get64 .rax) &&& low .W32 (st30.data.regs.get64 .rax))) == 0#32) = _
    rw [hsimp]
    by_cases heq : root (pkB.take 20) eU path leaf = pkB.drop 20
    · rw [hcmp.mpr heq, heq]; simp
    · have hne : low .W32 (st30.data.regs.get64 .rax) ≠ 0#32 := fun h => heq (hcmp.mp h)
      simp [hne, heq]
  simp only [PcOk] at hpc30b; rw [hcond] at hpc30b
  by_cases heq : root (pkB.take 20) eU path leaf = pkB.drop 20
  · have htrue : (root (pkB.take 20) eU path leaf == pkB.drop 20) = true := beq_iff_eq.mpr heq
    rw [htrue] at hpc30b hver; simp only [↓reduceIte] at hpc30b
    exact epilogue_ok_spec hp hpre hver (hpc30b.trans (hp.label VerifyBytes.label_12_at))
      hrsp30b (by rw [hd30b]; exact hfs30) (by rw [hd30b]; exact hsame30_sb) (by rw [hd30b]; exact hke30)
  · have hfalse : (root (pkB.take 20) eU path leaf == pkB.drop 20) = false := beq_eq_false_iff_ne.mpr heq
    rw [hfalse] at hpc30b hver; simp only [Bool.false_eq_true, ↓reduceIte] at hpc30b
    exact epilogue_err_spec hp hpre hver
      (by rw [hpc30b, Nat.add_assoc, show VerifyBytes.b30Offset + VerifyBytes.b30.length = VerifyBytes.b31Offset by decide])
      hrsp30b (by rw [hd30b]; exact hfs30) (by rw [hd30b]; exact hsame30_sb) (by rw [hd30b]; exact hke30)

end

end EthXmss.Proofs.X64.VerifyBytes

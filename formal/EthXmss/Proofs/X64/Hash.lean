module

public import EthXmss.Proofs.X64.HashBlocks
public import EthXmss.Proofs.X64.Update
public import EthXmss.Proofs.X64.Finalize

/-!
# Verified x86-64 `keccak::scalar::hash` (124-byte input) for leanXMSS

Proves `hash_spec`: allocates a 344-byte `Hasher` on the stack, calls `memset(h, 0, 344)`,
`update(h, data, 124)`, and `finalize(out, h)`, writing `hashBytes (bytesOf m.dmem data 124)`
to `out`, leaving all memory outside `out` and `[rsp - 720, rsp)` untouched, and preserving
callee-saved registers.
-/

namespace EthXmss.Proofs.X64.Hash

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry RSP used by `hash`: 24 saved + 352 local + 8 callee ret + 336 `update`. -/
abbrev hashStack : Nat := 720

/-- Precondition for x86-64 `hash(out, data)` (124-byte input). -/
def HashPre [Labels] (m : MachineData) : Prop :=
  let out := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  let sb := stackBelow m hashStack
  StackOk m hashStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb (hashStack + 8)) ∧
  GotAt m hashStack [] ["memcpy", "memset"] ∧
  Mapped m.dmem data 124 ∧ NoWrap data 124 ∧
  Apart data 124 sb (hashStack + 8) ∧
  Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
  Apart out 32 sb (hashStack + 8)

/-- Postcondition for x86-64 `hash(out, data)`. -/
def HashPost (m m' : MachineData) : Prop :=
  let out := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  BytesAt m'.dmem out (hashBytes (EthXmss.Model.X64.bytesOf m.dmem data 124)) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 32 p ∨ InRange (stackBelow m hashStack) hashStack p) ∧
  Saved m m'

end

public section

private theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : EthXmss.Model.X64.bytesOf d a bs.length = bs :=
  ext_getD (by simp [EthXmss.Model.X64.bytesOf]) fun i hi => by
    have hi' : i < bs.length := by simpa [EthXmss.Model.X64.bytesOf] using hi
    simp only [EthXmss.Model.X64.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi', Option.map_some, h i hi', Option.getD_some,
      List.getElem?_eq_getElem hi']

private theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EthXmss.Model.X64.bytesOf d' a n = EthXmss.Model.X64.bytesOf d a n := by
  unfold EthXmss.Model.X64.bytesOf
  apply List.map_congr_left
  intro i hi; rw [h i (List.mem_range.mp hi)]

variable [Host] {k : Nat}

private theorem epilogue_spec (hp : Placed Hash.code k) {m0 : MachineData} (hpre : HashPre m0)
    {st3 : MachineState}
    (hpc3' : st3.pc = Host.addrOf (k + Hash.b3Offset))
    (hrsp3' : st3.data.regs.get64 .rsp = stackBelow m0 376)
    (hslots :
      WordAt st3.data.dmem (stackBelow m0 376 + 352#64) (m0.regs.get64 .rbx) ∧
      WordAt st3.data.dmem (stackBelow m0 376 + 360#64) (m0.regs.get64 .r14) ∧
      WordAt st3.data.dmem (stackBelow m0 376 + 368#64) (m0.regs.get64 .r15))
    (hret : ∀ j < 8, st3.data.dmem.get? (stackBelow m0 376 + BitVec.ofNat 64 (376 + j)) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hcal : st3.data.regs.get64 .rbp = m0.regs.get64 .rbp ∧
            st3.data.regs.get64 .r12 = m0.regs.get64 .r12 ∧
            st3.data.regs.get64 .r13 = m0.regs.get64 .r13)
    (hout3 : BytesAt st3.data.dmem (m0.regs.get64 .rdi)
      (hashBytes (EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) 124)))
    (hsame3 : SameOutside m0.dmem st3.data.dmem (fun p =>
      InRange (m0.regs.get64 .rdi) 32 p ∨ InRange (stackBelow m0 hashStack) hashStack p))
    (hke3 : Kept m0.dmem st3.data.dmem) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      HashPost m0 st.data) st3 := by
  obtain ⟨hstk, -⟩ := id hpre
  set frm := stackBelow m0 376
  have hsp720 : 720 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hfrmN : frm.toNat = (rspOf m0).toNat - 376 := sub_toNat (by omega)
  have hfrmNw384 : NoWrap frm 384 := by unfold NoWrap; omega
  have hfrmMap0 : Mapped m0.dmem frm 384 := fun i hi => by
    have := hstk.2.2 (344 + i) (by show 344 + i < 720 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (344 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 720) (m := 376) (by decide)] at this
  let env3 := Env.ofMachine st3.data [(frm, 384)]
  have hwf3 : env3.WF := Env.wf_of ⟨⟨fun j hj => hke3 _ (hfrmMap0 j hj), hfrmNw384⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm3 : Match env3 startB3 st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp3'.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hloadRbx : env3.load 0 352 8 = m0.regs.get64 .rbx := load_of_wordAt (r := 0) hslots.1
  have hloadR14 : env3.load 0 360 8 = m0.regs.get64 .r14 := load_of_wordAt (r := 0) hslots.2.1
  have hloadR15 : env3.load 0 368 8 = m0.regs.get64 .r15 := load_of_wordAt (r := 0) hslots.2.2
  have hloadRet : env3.load 0 376 8 = (retOf m0).toBitVec := by
    have hget : ∀ t < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t)).getD 0) := fun t ht => by
      have hmt := hfrmMap0 (376 + t) (by omega)
      rw [show frm + BitVec.ofNat 64 (376 + t) = rspOf m0 + BitVec.ofNat 64 t by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _] at hmt
      revert hmt; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) <;> simp
    have hretDef : (retOf m0).toBitVec = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
      simp [retOf]
    rw [hretDef, loadInt_of_get? m0.dmem (rspOf m0) 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    show (st3.data.dmem.get? (frm + BitVec.ofNat 64 (376 + j))).getD 0 = _
    rw [hret j hj]
  refine exec_at (infix_of Hash.b3_in_code (by simp [Hash.b3]) hp) hash_b3 hwf3 nofun hpc3' hm3
    fun st4 hm4 hpc4 => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc4; rw [hpc4, hloadRet, Int64.ofBitVec_toBitVec]
  · have h' := hm4.regs .rsp _ rfl
    change rspOf st4.data = frm + BitVec.ofInt 64 384 at h'
    rw [h', show BitVec.ofInt 64 384 = 376#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [frm, stackBelow]; rw [BitVec.sub_add_cancel]
  · rw [hm4.dmem_eq hwf3 (by decide)]; exact hout3
  · intro p hp'; rw [hm4.dmem_eq hwf3 (by decide)]; exact hsame3 p hp'
  · refine ⟨fun r hr => ?_, fun p hp' => hm4.kept hwf3 p (hke3 p hp')⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact (hm4.regs .rbx _ rfl).trans hloadRbx
    · exact (keep hm3 hm4 .rbp rfl rfl).trans hcal.1
    · exact (keep hm3 hm4 .r12 rfl rfl).trans hcal.2.1
    · exact (keep hm3 hm4 .r13 rfl rfl).trans hcal.2.2
    · exact (hm4.regs .r14 _ rfl).trans hloadR14
    · exact (hm4.regs .r15 _ rfl).trans hloadR15

/-- **x86-64 `keccak::scalar::hash` (124-byte input) meets its specification.** -/
theorem hash_spec (hp : Placed Hash.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) XmssMemsetPre XmssMemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (FinalizePre a) (FinalizePost a)) :
    Spec (Labels.label Hash.entryLabel) HashPre HashPost := by
  intro m0 hpre
  obtain ⟨hstk, ⟨hrcB, hrcNw, hrcAp⟩, hgot, hmapD, hnwD, hapD, hmapO, hnwO, hapO⟩ := id hpre
  set out := m0.regs.get64 .rdi
  set data := m0.regs.get64 .rsi
  set sb := stackBelow m0 hashStack
  set b0 := stackBelow m0 384
  set frm := stackBelow m0 376
  set h := stackBelow m0 368
  have hsp720 : 720 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : sb.toNat = (rspOf m0).toNat - 720 := sub_toNat hsp720
  have hb0N : b0.toNat = (rspOf m0).toNat - 384 := sub_toNat (by omega)
  have hfrmN : frm.toNat = (rspOf m0).toNat - 376 := sub_toNat (by omega)
  have hhN : h.toNat = (rspOf m0).toNat - 368 := sub_toNat (by omega)
  have hsbNw720 : NoWrap sb 720 := by unfold NoWrap; omega
  have hsbNw696 : NoWrap sb 696 := by unfold NoWrap; omega
  have hb0Nw392 : NoWrap b0 392 := by unfold NoWrap; omega
  have hfrmNw384 : NoWrap frm 384 := by unfold NoWrap; omega
  have hhNw344 : NoWrap h 344 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := frame_sub_eq _ (n := 384) (m := 376) (by decide)
  have hfrmAdd8 : frm + 8#64 = h := frame_sub_eq _ (n := 376) (m := 368) (by decide)
  have hb0Map0 : Mapped m0.dmem b0 392 := fun i hi => by
    have := hstk.2.2 (336 + i) (by show 336 + i < 720 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (336 + i) = b0 + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 720) (m := 384) (by decide)] at this
  have hfrmMap0 : Mapped m0.dmem frm 384 := fun i hi => by
    have := hb0Map0 (8 + i) (by omega)
    rwa [show b0 + BitVec.ofNat 64 (8 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add, hb0Add8]] at this
  have hhMap0 : Mapped m0.dmem h 344 := fun i hi => by
    have := hfrmMap0 (8 + i) (by omega)
    rwa [show frm + BitVec.ofNat 64 (8 + i) = h + BitVec.ofNat 64 i by
      rw [← addr_add, hfrmAdd8]] at this
  rw [hp.label Hash.entry_at]
  -- Step 1: b0 (push r15, r14, rbx; sub $352, %rsp; call memset(h, 0, 344))
  let retAddr0 := Host.addrOf (k + Hash.entryOffset + Hash.b0.length)
  have hnwMs : NoWrap (gotAddr "memset") 8 := (hgot.1 "memset" (by simp)).2.1
  have hapMs : Apart (gotAddr "memset") 8 sb (hashStack + 8) := (hgot.1 "memset" (by simp)).2.2.1
  have hapB0Ms : Apart b0 392 (gotAddr "memset") 8 := by
    unfold Apart at hapMs ⊢
    change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr "memset").toNat at hapMs; omega
  let env0 := Env.ofMachine m0 [(b0, 392), (gotAddr "memset", 8)] (fun _ => 0) retAddr0.toBitVec
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hb0Map0, hb0Nw392⟩, ⟨GotAt.mapped hgot (by simp), hnwMs⟩, trivial⟩
    (List.pairwise_pair.mpr hapB0Ms)
  have hm0 : Match env0 startB0 m0 := by
    have hm := match_ofMachine (m := m0) (regions := [(b0, 392), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := retAddr0.toBitVec) (sregions := [392, 8])
      (known := [(.rsp, .ptr 0 384)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = b0 + BitVec.ofInt 64 384 from (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro j hj
    show m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memset").toBitVec j)
    rw [Nat.zero_add]; exact GotAt.byte hgot (l := "memset") (by simp) hj
  refine exec_then (infix_of Hash.b0_in_code (by simp [Hash.b0]) hp) hash_b0 hwf0
    (fun _ _ => rfl) hm0 fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (b0, 392) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange b0 384) :=
    same_region hm0' hwf0 hb0_0 (by decide) (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 352#64) (m0.regs.get64 .rbx) ∧
      WordAt st0.data.dmem (frm + 360#64) (m0.regs.get64 .r14) ∧
      WordAt st0.data.dmem (frm + 368#64) (m0.regs.get64 .r15) :=
    ⟨by have hw : WordAt st0.data.dmem (b0 + 360#64) (m0.regs.get64 .rbx) :=
          wordAt_write hm0' hb0_0 (o := 360) (by decide) rfl
        rwa [show b0 + 360#64 = frm + 352#64 by rw [← hb0Add8, addr_add]] at hw,
     by have hw : WordAt st0.data.dmem (b0 + 368#64) (m0.regs.get64 .r14) :=
          wordAt_write hm0' hb0_0 (o := 368) (by decide) rfl
        rwa [show b0 + 368#64 = frm + 360#64 by rw [← hb0Add8, addr_add]] at hw,
     by have hw : WordAt st0.data.dmem (b0 + 376#64) (m0.regs.get64 .r15) :=
          wordAt_write hm0' hb0_0 (o := 376) (by decide) rfl
        rwa [show b0 + 376#64 = frm + 368#64 by rw [← hb0Add8, addr_add]] at hw⟩
  have hrsp0 : rspOf st0.data = b0 := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx0 : st0.data.regs.get64 .rbx = data := hm0'.regs .rbx _ rfl
  have hr14_0 : st0.data.regs.get64 .r14 = out := hm0'.regs .r14 _ rfl
  have hr15_0 : st0.data.regs.get64 .r15 = h := by
    have h' := hm0'.regs .r15 _ rfl
    change st0.data.regs.get64 .r15 = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, hb0Add8, hfrmAdd8]
  have hrdi0 : st0.data.regs.get64 .rdi = h := by
    have h' := hm0'.regs .rdi _ rfl
    change st0.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, hb0Add8, hfrmAdd8]
  have hrsi0 : st0.data.regs.get64 .rsi = 0#64 := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = 344#64 := hm0'.regs .rdx _ rfl
  -- Call memset(h, 0, 344)
  have hb0Sub8 : b0 - 8#64 = rspOf m0 - BitVec.ofNat 64 392 := by
    change (rspOf m0 - 384#64) - 8#64 = rspOf m0 - 392#64; rw [BitVec.sub_sub]; rfl
  have hmsPre : XmssMemsetPre st0.data := by
    refine ⟨⟨by rw [hrsp0]; omega, by rw [hrsp0]; omega, fun j hj => by
        rw [hrsp0]; have := hstk.2.2 (328 + j) (by show 328 + j < 720 + 8; omega)
        rw [show rspOf m0 - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (328 + j) = b0 - 8#64 + BitVec.ofNat 64 j by
          rw [← addr_add, hb0Sub8]; congr 1; exact frame_sub_eq _ (n := 720) (m := 392) (by decide)] at this
        exact hke0 _ this⟩,
      by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi0, hrdx0]; exact fun j hj => hke0 _ (hhMap0 j hj),
      by dsimp only [EthXmss.Model.X64.reg]; rw [hrdi0, hrdx0]; exact hhNw344,
      by dsimp only [EthXmss.Model.X64.reg]
         rw [hrdi0, hrdx0, show stackBelow st0.data 8 = b0 - 8#64 by unfold stackBelow; rw [hrsp0]]
         unfold Apart; rw [sub_toNat (by omega)]; change h.toNat + 344 ≤ b0.toNat - 8 ∨ b0.toNat - 8 + 16 ≤ h.toNat; omega⟩
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hrsp1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  dsimp only [EthXmss.Model.X64.reg] at hfil1 hsame1_0
  rw [hrdi0, hrsi0, hrdx0] at hfil1
  rw [hrdi0, hrdx0, show stackBelow st0.data 8 = b0 - 8#64 by unfold stackBelow; rw [hrsp0]] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Hash.b1Offset) := by
    rw [hpc1, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Hash.entryOffset, Hash.b0, Hash.b1Offset])
  have hrsp1' : st1.data.regs.get64 .rsp = frm := by
    rw [show st1.data.regs.get64 .rsp = rspOf st1.data from rfl, hrsp1, hrsp0, hb0Add8]
  have hrbx1 := (hsav1.1 .rbx (by decide)).trans hrbx0
  have hr14_1 := (hsav1.1 .r14 (by decide)).trans hr14_0
  have hr15_1 := (hsav1.1 .r15 (by decide)).trans hr15_0
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2 p (hke0 p hp')
  have hsame1_st0 : SameOutside st0.data.dmem st1.data.dmem (InRange sb 696) := fun p hp' =>
    hsame1_0 p (by
      rintro (h1 | h2)
      · change InRange h 344 p at h1
        exact hp' (by rw [inRange_iff hhNw344] at h1; rw [inRange_iff hsbNw696]; omega)
      · exact hp' (by
          rw [inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega)] at h2
          rw [inRange_iff hsbNw696]; omega))
  -- Step 2: b1 (call update(h, data, 124))
  let retAddr1 := Host.addrOf (k + Hash.b1Offset + Hash.b1.length)
  let env1 := Env.ofMachine st1.data [(b0, 392)] (fun _ => 0) retAddr1.toBitVec
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun j hj => hke1 _ (hb0Map0 j hj), hb0Nw392⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 startB1 st1.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp1'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of Hash.b1_in_code (by simp [Hash.b1]) hp) hash_b1 hwf1 (fun _ _ => rfl)
    hpc1' hm1 fun st1' hm1' hpc1'' => ?_
  have hb1_0 : env1.regions[0]? = some (b0, 392) := rfl
  have hsame1'_1 : SameOutside st1.data.dmem st1'.data.dmem (InRange b0 8) :=
    same_region hm1' hwf1 hb1_0 (by decide) (by decide)
  have hsame1'_st0 : SameOutside st0.data.dmem st1'.data.dmem (InRange sb 696) := fun p hp' => by
    rw [hsame1'_1 p (fun h8 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h8
      rw [inRange_iff hsbNw696]; omega)), hsame1_st0 p hp']
  have hsame1' : SameOutside m0.dmem st1'.data.dmem (InRange sb hashStack) := fun p hp' => by
    rw [hsame1'_st0 p (fun h696 => hp' (by rw [inRange_iff hsbNw696] at h696; rw [inRange_iff hsbNw720]; omega)),
      hsame0 p (fun h384 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h384
        rw [inRange_iff hsbNw720]; omega))]
  have hke1' : Kept m0.dmem st1'.data.dmem := fun p hp' => hm1'.kept hwf1 p (hke1 p hp')
  have hrsp1'' : rspOf st1'.data = b0 := (hm1'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi1' : st1'.data.regs.get64 .rdi = h := (hm1'.regs .rdi _ rfl).trans hr15_1
  have hrsi1' : st1'.data.regs.get64 .rsi = data := (hm1'.regs .rsi _ rfl).trans hrbx1
  have hrdx1' : st1'.data.regs.get64 .rdx = 124#64 := hm1'.regs .rdx _ rfl
  have hr14_1' := (keep hm1 hm1' .r14 rfl rfl).trans hr14_1
  have hr15_1' := (keep hm1 hm1' .r15 rfl rfl).trans hr15_1
  have hsbUpd : stackBelow st1'.data Update.updateStack = sb := by
    unfold stackBelow; rw [hrsp1'']; change (rspOf m0 - 384#64) - 336#64 = rspOf m0 - 720#64
    rw [BitVec.sub_sub]; rfl
  have hholdsInit : HasherHolds (EthXmss.Model.X64.bytesOf st1'.data.dmem h 344) [] := by
    have hbytesH : EthXmss.Model.X64.bytesOf st1'.data.dmem h 344 = new := by
      have hb1' : BytesAt st1'.data.dmem h (List.replicate 344 0) := fun j hj => by
        rw [List.length_replicate] at hj
        rw [hsame1'_1 _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega), add_toNat (by omega)]; omega)]
        exact hfil1 j (by rw [List.length_replicate]; exact hj)
      have := bytesOf_of_bytesAt hb1'
      rw [List.length_replicate] at this; exact this
    rw [hbytesH]; exact holds_new
  have hupdPre : UpdatePre [] st1'.data := by
    refine ⟨by rw [hrdx1']; decide,
      ⟨by rw [hrsp1'']; change 336 ≤ b0.toNat; omega, by rw [hrsp1'']; omega, fun j hj => by
        rw [show rspOf st1'.data - BitVec.ofNat 64 Update.updateStack = sb from hsbUpd]
        exact hke1' _ (hstk.2.2 j (by change j < 336 + 8 at hj; show j < 720 + 8; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by decide +kernel
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hsame1' _ (by
          unfold NoWrap at hrcNw; unfold Apart at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp
          rw [inRange_iff hsbNw720, add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbUpd]; unfold Apart at hrcAp ⊢
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ xmssRcAddr.toNat; omega⟩,
      ⟨fun l hl => by
        have hl' : l ∈ (["memcpy", "memset"] : List Label) := by simp at hl; simp [hl]
        have hg := hgot.1 l hl'
        refine ⟨fun j hj => by
          have hj8 : j < 8 := by simp [Int.toBytes] at hj; exact hj
          rw [hsame1' _ (by
            have hnwL := hg.2.1; have hapL := hg.2.2.1
            unfold NoWrap at hnwL; unfold Apart at hapL
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr l).toNat at hapL
            rw [inRange_iff hsbNw720, add_toNat (by omega)]; omega)]
          exact hg.1 j hj, hg.2.1, by
            rw [show rspOf st1'.data - BitVec.ofNat 64 Update.updateStack = sb from hsbUpd]
            have hapL := hg.2.2.1; unfold Apart at hapL ⊢
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr l).toNat at hapL
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ (gotAddr l).toNat; omega,
          by simp⟩, List.pairwise_singleton _ _⟩,
      by rw [hrdi1']; exact fun j hj => hke1' _ (hhMap0 j hj),
      by rw [hrdi1']; exact hhNw344,
      by rw [hrdi1', hsbUpd]; unfold Apart; change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat; omega,
      by rw [hrdi1']; unfold Apart at hrcAp ⊢
         change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp; omega,
      by rw [hrdi1']; exact hholdsInit,
      by rw [hrsi1', hrdx1']; exact fun j hj => hke1' _ (hmapD j hj),
      by rw [hrsi1', hrdx1']; exact hnwD,
      by rw [hrsi1', hrdx1', hsbUpd]; unfold Apart at hapD ⊢
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ data.toNat at hapD
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ data.toNat; omega,
      by rw [hrdi1', hrsi1', hrdx1']; unfold Apart at hapD ⊢
         change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ data.toNat at hapD
         change h.toNat + 344 ≤ data.toNat ∨ data.toNat + 124 ≤ h.toNat; omega⟩
  refine call_then hpc1'' (hupdate []) hupdPre fun st2 hpc2 hrsp2 hupdPost => ?_
  obtain ⟨hholds2, hsame2_1', hsav2⟩ := hupdPost
  rw [hrdi1', hrsi1', hrdx1', List.nil_append] at hholds2
  rw [hrdi1', hsbUpd] at hsame2_1'
  have hdataUnch : EthXmss.Model.X64.bytesOf st1'.data.dmem data (124#64).toNat =
      EthXmss.Model.X64.bytesOf m0.dmem data 124 :=
    bytesOf_congr fun j hj => hsame1' _ (by
      have hj124 : j < 124 := hj
      unfold NoWrap at hnwD; unfold Apart at hapD
      change data.toNat + 124 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ data.toNat at hapD
      rw [inRange_iff hsbNw720, add_toNat (by omega)]; omega)
  rw [hdataUnch] at hholds2
  have hpc2' : st2.pc = Host.addrOf (k + Hash.b2Offset) := by
    rw [hpc2, Nat.add_assoc, Hash.b1_next]
  have hrsp2' : st2.data.regs.get64 .rsp = frm := by
    rw [show st2.data.regs.get64 .rsp = rspOf st2.data from rfl, hrsp2, hrsp1'', hb0Add8]
  have hr14_2 := (hsav2.1 .r14 (by decide)).trans hr14_1'
  have hr15_2 := (hsav2.1 .r15 (by decide)).trans hr15_1'
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2 p (hke1' p hp')
  have hsame2_st0 : SameOutside st0.data.dmem st2.data.dmem (InRange sb 696) := fun p hp' => by
    rw [hsame2_1' p (by
      rintro (h1 | h2)
      · change InRange h 344 p at h1
        exact hp' (by rw [inRange_iff hhNw344] at h1; rw [inRange_iff hsbNw696]; omega)
      · change InRange sb 336 p at h2
        exact hp' (by rw [inRange_iff (by unfold NoWrap at hsbNw720; omega)] at h2; rw [inRange_iff hsbNw696]; omega)),
      hsame1'_st0 p hp']
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb hashStack) := fun p hp' => by
    rw [hsame2_st0 p (fun h696 => hp' (by rw [inRange_iff hsbNw696] at h696; rw [inRange_iff hsbNw720]; omega)),
      hsame0 p (fun h384 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h384
        rw [inRange_iff hsbNw720]; omega))]
  -- Step 3: b2 (call finalize(out, h))
  let retAddr2 := Host.addrOf (k + Hash.b2Offset + Hash.b2.length)
  let env2 := Env.ofMachine st2.data [(b0, 392)] (fun _ => 0) retAddr2.toBitVec
  have hwf2 : env2.WF := Env.wf_of ⟨⟨fun j hj => hke2 _ (hb0Map0 j hj), hb0Nw392⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env2 startB2 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of Hash.b2_in_code (by simp [Hash.b2]) hp) hash_b2 hwf2 (fun _ _ => rfl)
    hpc2' hm2 fun st2' hm2' hpc2'' => ?_
  have hb2_0 : env2.regions[0]? = some (b0, 392) := rfl
  have hsame2'_2 : SameOutside st2.data.dmem st2'.data.dmem (InRange b0 8) :=
    same_region hm2' hwf2 hb2_0 (by decide) (by decide)
  have hsame2'_st0 : SameOutside st0.data.dmem st2'.data.dmem (InRange sb 696) := fun p hp' => by
    rw [hsame2'_2 p (fun h8 => hp' (by
      rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h8
      rw [inRange_iff hsbNw696]; omega)), hsame2_st0 p hp']
  have hsame2' : SameOutside m0.dmem st2'.data.dmem (InRange sb hashStack) := fun p hp' => by
    rw [hsame2'_st0 p (fun h696 => hp' (by rw [inRange_iff hsbNw696] at h696; rw [inRange_iff hsbNw720]; omega)),
      hsame0 p (fun h384 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h384
        rw [inRange_iff hsbNw720]; omega))]
  have hke2' : Kept m0.dmem st2'.data.dmem := fun p hp' => hm2'.kept hwf2 p (hke2 p hp')
  have hrsp2'' : rspOf st2'.data = b0 := (hm2'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi2' : st2'.data.regs.get64 .rdi = out := (hm2'.regs .rdi _ rfl).trans hr14_2
  have hrsi2' : st2'.data.regs.get64 .rsi = h := (hm2'.regs .rsi _ rfl).trans hr15_2
  have hsbFin : stackBelow st2'.data Finalize.finalizeStack = sb + 32#64 := by
    unfold stackBelow; rw [hrsp2'']
    change (rspOf m0 - 384#64) - 304#64 = rspOf m0 - 720#64 + 32#64
    rw [BitVec.sub_sub]; exact (frame_sub_eq _ (n := 720) (m := 688) (by decide)).symm
  have hsbFinN : (stackBelow st2'.data Finalize.finalizeStack).toNat = sb.toNat + 32 := by
    rw [hsbFin, add_toNat (by omega)]
  have hholds2' : HasherHolds (EthXmss.Model.X64.bytesOf st2'.data.dmem h 344)
      (EthXmss.Model.X64.bytesOf m0.dmem data 124) := by
    have hcongr : EthXmss.Model.X64.bytesOf st2'.data.dmem h 344 =
        EthXmss.Model.X64.bytesOf st2.data.dmem h 344 :=
      bytesOf_congr fun j hj => hsame2'_2 _ (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega), add_toNat (by omega)]; omega)
    rw [hcongr]; exact hholds2
  have hfinPre : FinalizePre (EthXmss.Model.X64.bytesOf m0.dmem data 124) st2'.data := by
    refine ⟨⟨by rw [hrsp2'']; change 304 ≤ b0.toNat; omega, by rw [hrsp2'']; omega, fun j hj => by
        rw [show rspOf st2'.data - BitVec.ofNat 64 Finalize.finalizeStack = sb + 32#64 from hsbFin, addr_add]
        exact hke2' _ (hstk.2.2 (32 + j) (by change j < 304 + 8 at hj; show 32 + j < 720 + 8; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by decide +kernel
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hsame2' _ (by
          unfold NoWrap at hrcNw; unfold Apart at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp
          rw [inRange_iff hsbNw720, add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          unfold Apart at hrcAp ⊢; rw [hsbFinN]
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + (304 + 8) ≤ xmssRcAddr.toNat; omega⟩,
      ⟨fun l hl => by
        have hl' : l ∈ (["memcpy", "memset"] : List Label) := by simp at hl; simp [hl]
        have hg := hgot.1 l hl'
        refine ⟨fun j hj => by
          have hj8 : j < 8 := by simp [Int.toBytes] at hj; exact hj
          rw [hsame2' _ (by
            have hnwL := hg.2.1; have hapL := hg.2.2.1
            unfold NoWrap at hnwL; unfold Apart at hapL
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr l).toNat at hapL
            rw [inRange_iff hsbNw720, add_toNat (by omega)]; omega)]
          exact hg.1 j hj, hg.2.1, by
            rw [show rspOf st2'.data - BitVec.ofNat 64 Finalize.finalizeStack = sb + 32#64 from hsbFin]
            have hapL := hg.2.2.1; unfold Apart at hapL ⊢
            rw [add_toNat (by omega)]
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr l).toNat at hapL
            change (gotAddr l).toNat + 8 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + (304 + 8) ≤ (gotAddr l).toNat; omega,
          fun p hp' => by
            simp only [List.mem_singleton] at hp'; rw [hp', hrsi2']
            have hapL := hg.2.2.1; unfold Apart at hapL ⊢
            change (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ (gotAddr l).toNat at hapL
            change (gotAddr l).toNat + 8 ≤ h.toNat ∨ h.toNat + 344 ≤ (gotAddr l).toNat; omega⟩,
        List.pairwise_singleton _ _⟩,
      by rw [hrsi2']; exact fun j hj => hke2' _ (hhMap0 j hj),
      by rw [hrsi2']; exact hhNw344,
      by rw [hrsi2']; unfold Apart; rw [hsbFinN]
         change h.toNat + 344 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + (304 + 8) ≤ h.toNat; omega,
      by rw [hrsi2']; unfold Apart at hrcAp ⊢
         change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat at hrcAp; omega,
      by rw [hrsi2']; exact hholds2',
      by rw [hrdi2']; exact fun j hj => hke2' _ (hmapO j hj),
      by rw [hrdi2']; exact hnwO,
      by rw [hrdi2']; unfold Apart at hapO ⊢; rw [hsbFinN]
         change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ out.toNat at hapO
         change out.toNat + 32 ≤ sb.toNat + 32 ∨ sb.toNat + 32 + (304 + 8) ≤ out.toNat; omega,
      by rw [hrsi2', hrdi2']; unfold Apart at hapO ⊢
         change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ out.toNat at hapO; omega⟩
  refine call_then hpc2'' (hfinalize _) hfinPre fun st3 hpc3 hrsp3 hfinPost => ?_
  obtain ⟨hout3, hsame3_2', hsav3⟩ := hfinPost
  rw [hrdi2'] at hout3
  rw [hrdi2', hrsi2'] at hsame3_2'
  have hpc3' : st3.pc = Host.addrOf (k + Hash.b3Offset) := by
    rw [hpc3, Nat.add_assoc, Hash.b2_next]
  have hrsp3' : st3.data.regs.get64 .rsp = frm := by
    rw [show st3.data.regs.get64 .rsp = rspOf st3.data from rfl, hrsp3, hrsp2'', hb0Add8]
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2 p (hke2' p hp')
  have hsame3_st0 : SameOutside st0.data.dmem st3.data.dmem (fun p => InRange out 32 p ∨ InRange sb 696 p) := fun p hp' => by
    rw [hsame3_2' p (by
      rintro (h1 | h2 | h3)
      · exact hp' (.inl h1)
      · exact hp' (.inr (by rw [inRange_iff hhNw344] at h2; rw [inRange_iff hsbNw696]; omega))
      · change InRange (stackBelow st2'.data Finalize.finalizeStack) 304 p at h3
        exact hp' (.inr (by
          rw [inRange_iff (by rw [hsbFinN]; omega), hsbFinN] at h3
          rw [inRange_iff hsbNw696]; omega))),
      hsame2'_st0 p (fun h696 => hp' (.inr h696))]
  have hsame3 : SameOutside m0.dmem st3.data.dmem (fun p => InRange out 32 p ∨ InRange sb hashStack p) := fun p hp' => by
    rw [hsame3_st0 p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff hsbNw696] at hb; rw [inRange_iff hsbNw720]; omega)))),
      hsame0 p (fun h384 => hp' (.inr (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega)] at h384
        rw [inRange_iff hsbNw720]; omega)))]
  -- Step 4: b3 (epilogue)
  have htopUnch : ∀ j < 32, st3.data.dmem.get? (frm + BitVec.ofNat 64 (352 + j)) =
      st0.data.dmem.get? (frm + BitVec.ofNat 64 (352 + j)) := fun j hj =>
    hsame3_st0 _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwO; unfold Apart at hapO
        change out.toNat + 32 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ out.toNat at hapO
        rw [inRange_iff hnwO, add_toNat (by omega), hfrmN] at h1; omega
      · rw [inRange_iff hsbNw696, add_toNat (by omega), hfrmN, hsbN] at h2; omega)
  have liftSlot : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 376 →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st3.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v h1 h2 hw j hj
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, show o + j = 352 + (o - 352 + j) by omega, htopUnch (o - 352 + j) (by omega),
      show 352 + (o - 352 + j) = o + j by omega, ← addr_add]
    exact hw j (by simp [hj])
  have hret3 : ∀ j < 8, st3.data.dmem.get? (frm + BitVec.ofNat 64 (376 + j)) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj => by
    rw [show 376 + j = 352 + (24 + j) by omega, htopUnch (24 + j) (by omega),
      show 352 + (24 + j) = 376 + j by omega,
      hsame0 _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw392; omega), add_toNat (by omega), hfrmN, hb0N]; omega),
      show frm + BitVec.ofNat 64 (376 + j) = rspOf m0 + BitVec.ofNat 64 j by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _]
  have hcal3 : st3.data.regs.get64 .rbp = m0.regs.get64 .rbp ∧
      st3.data.regs.get64 .r12 = m0.regs.get64 .r12 ∧
      st3.data.regs.get64 .r13 = m0.regs.get64 .r13 :=
    ⟨(hsav3.1 .rbp (by decide)).trans ((keep hm2 hm2' .rbp rfl rfl).trans ((hsav2.1 .rbp (by decide)).trans
        ((keep hm1 hm1' .rbp rfl rfl).trans ((hsav1.1 .rbp (by decide)).trans (keep hm0 hm0' .rbp rfl rfl))))),
     (hsav3.1 .r12 (by decide)).trans ((keep hm2 hm2' .r12 rfl rfl).trans ((hsav2.1 .r12 (by decide)).trans
        ((keep hm1 hm1' .r12 rfl rfl).trans ((hsav1.1 .r12 (by decide)).trans (keep hm0 hm0' .r12 rfl rfl))))),
     (hsav3.1 .r13 (by decide)).trans ((keep hm2 hm2' .r13 rfl rfl).trans ((hsav2.1 .r13 (by decide)).trans
        ((keep hm1 hm1' .r13 rfl rfl).trans ((hsav1.1 .r13 (by decide)).trans (keep hm0 hm0' .r13 rfl rfl)))))⟩
  exact epilogue_spec hp hpre hpc3' hrsp3'
    ⟨liftSlot (by decide) (by decide) hslots0.1,
     liftSlot (by decide) (by decide) hslots0.2.1,
     liftSlot (by decide) (by decide) hslots0.2.2⟩
    hret3 hcal3 hout3 hsame3 hke3

end

end EthXmss.Proofs.X64.Hash

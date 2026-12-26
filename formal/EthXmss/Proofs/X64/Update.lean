module

public import EthXmss.Proofs.X64.UpdateBlocks
public import EthXmss.Proofs.X64.Mem
public import EthXmss.Proofs.X64.KeccakF.Spec
public import EthXmss.Proofs.Common.HasherBytes
public import EthXmss.Proofs.Elf.X64.Spec.Got
public import EthXmss.Proofs.Elf.X64.Got

/-!
# Verified x86-64 `Hasher::update` for leanXMSS (full multi-block loop)

Proves `update_spec`: for any non-empty input `data` (`0 < len`) and any hasher `h` satisfying
`HasherHolds (bytesOf m.dmem h 344) a`, `Hasher::update(h, data, len)` absorbs all `len` bytes
(invoking `memcpy` and `keccak_f` as many times as needed), leaves all memory outside
`[h, h + 344)` and `[rsp - 336, rsp)` untouched, and preserves callee-saved registers.
-/

namespace EthXmss.Proofs.X64.Update

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry RSP used by `Hasher::update`: 56 frame + 8 callee ret + 272 `keccak_f`. -/
abbrev updateStack : Nat := 336

/-- Precondition for x86-64 `Hasher::update(h, data, len)`. -/
def UpdatePre [Labels] (a : List UInt8) (m : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  let len := (m.regs.get64 .rdx).toNat
  let sb := stackBelow m updateStack
  0 < len ∧
  StackOk m updateStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb (updateStack + 8)) ∧
  GotAt m updateStack [] ["memcpy"] ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
  Apart h 344 sb (updateStack + 8) ∧
  Apart xmssRcAddr 192 h 344 ∧
  HasherHolds (EthXmss.Model.X64.bytesOf m.dmem h 344) a ∧
  Mapped m.dmem data len ∧ NoWrap data len ∧
  Apart data len sb (updateStack + 8) ∧
  Apart h 344 data len

/-- Postcondition for x86-64 `Hasher::update(h, data, len)`. -/
def UpdatePost (a : List UInt8) (m m' : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let data := m.regs.get64 .rsi
  let len := (m.regs.get64 .rdx).toNat
  HasherHolds (EthXmss.Model.X64.bytesOf m'.dmem h 344)
    (a ++ EthXmss.Model.X64.bytesOf m.dmem data len) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange h 344 p ∨ InRange (stackBelow m updateStack) updateStack p) ∧
  Saved m m'

end

public section

private theorem length_bytesOf (d : DataMem) (a : BitVec 64) (n : Nat) :
    (EthXmss.Model.X64.bytesOf d a n).length = n := by
  simp [EthXmss.Model.X64.bytesOf]

private theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n i : Nat} (hi : i < n) :
    (EthXmss.Model.X64.bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [EthXmss.Model.X64.bytesOf, List.getD_eq_getElem?_getD, hi]

private theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    EthXmss.Model.X64.bytesOf d' a n = EthXmss.Model.X64.bytesOf d a n := by
  unfold EthXmss.Model.X64.bytesOf
  apply List.map_congr_left
  intro i hi; rw [h i (List.mem_range.mp hi)]

private theorem wordAt_of_holds {d : DataMem} {h : BitVec 64} {a : List UInt8}
    (hmap : Mapped d h 344) (hh : HasherHolds (EthXmss.Model.X64.bytesOf d h 344) a) :
    WordAt d (h + 336#64) (BitVec.ofNat 64 (a.length % 136)) := by
  obtain ⟨rest, hr, hbytes⟩ := hh
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  have hget := congrArg (fun l => l.getD (336 + j) 0) hbytes
  rw [getD_bytesOf d h (by omega)] at hget
  have hlen1 : (stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ rest)).length = 336 := by
    simp only [List.length_append, length_stateBytes, List.length_drop, hr]; omega
  rw [show stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ (rest ++ EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64)) =
      (stateBytes (sponge a) ++ (a.drop (136 * (a.length / 136)) ++ rest)) ++ EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64 by
    simp only [List.append_assoc]] at hget
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left] at hget
  rw [show (EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64)[j]?.getD 0 =
      (EthXmss.Protocol.KeccakHash.wordBytes (a.length % 136).toUInt64).getD j 0 from rfl,
    wordBytes_toUInt64_getD _ (by omega) hj, ← byteOf_mod] at hget
  rw [addr_add]
  have hm := hmap (336 + j) (by omega)
  revert hm hget
  cases d.get? (h + BitVec.ofNat 64 (336 + j)) with
  | none => simp
  | some b =>
    intro hget _
    simp only [Option.getD_some, List.getElem_map, List.getElem_range] at hget ⊢
    exact congrArg some hget

private theorem low8_merge_zero (x : BitVec 64) :
    low .W8 (BinOp.apply .merge .W8 x 0#64) = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [BinOp.apply, BitVec.replaceLow, low, Width.bits, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero, hi8, decide_true, Bool.true_and]
  rw [decide_eq_true (by omega : i < 64), Bool.true_and]
  change (x.drop 8 ++ BitVec.setWidth 8 0#64).getLsbD i = false
  rw [BitVec.getLsbD_append]; simp [hi8]

private theorem orb_zero_zero (x y : BitVec 64) :
    CmpOp.apply .eq .W8
      (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0#64) (BinOp.apply .merge .W8 y 0#64))
      0#64 = true := by
  simp only [CmpOp.apply]
  have h1 : low .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0#64)
      (BinOp.apply .merge .W8 y 0#64)) = 0#8 := by
    simp only [BinOp.apply]
    have hx := low8_merge_zero x; have hy := low8_merge_zero y
    simp only [BinOp.apply] at hx hy; rw [hx, hy]; rfl
  rw [h1]; rfl

private theorem eval_orb_merge_eq_zero [Labels] (env : Env) (a b : Sym) (p q : SBool)
    (hp : p.eval env = false) (hq : q.eval env = false) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 a (.ite p (.lit 1) (.lit 0)))
      (.bin .merge .W8 b (.ite q (.lit 1) (.lit 0)))) (.lit 0)).eval env = true := by
  change CmpOp.apply .eq .W8 (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 (a.eval env) (if p.eval env = true then 1#64 else 0#64))
    (BinOp.apply .merge .W8 (b.eval env) (if q.eval env = true then 1#64 else 0#64))) 0#64 = true
  rw [hp, hq]; exact orb_zero_zero _ _

private theorem byteOf_xor_u64 (x y : BitVec 64) (k : Nat) :
    byteOf (x ^^^ y) k = byteOf x k ^^^ byteOf y k := by
  rw [byteOf_mod, byteOf_mod, byteOf_mod]; exact u64_xor_byte

private theorem retOf_of_wordAt {d : DataMem} {sp : BitVec 64} {r : Int64}
    (h : WordAt d sp r.toBitVec) :
    Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt d sp 8).getD 0)) = r := by
  have hload := loadInt_of_get? d sp 8 (fun j => byteOf r.toBitVec j)
    (fun j hj => by
      have := h j (by simp [hj])
      simpa [List.getElem_map, List.getElem_range] using this)
  rw [hload, Option.getD_some]
  have hof := ofBytes_byteOf r.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hof
  rw [hof, Nat.mod_eq_of_lt r.toBitVec.isLt, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

private theorem wordAt_of_bytesAt_wordBytes {d : DataMem} {p : BitVec 64} {v : Nat}
    (hv : v < 2 ^ 64) (h : WordAt d p (BitVec.ofNat 64 v)) :
    ∀ j < 8, d.get? (p + BitVec.ofNat 64 j) =
      some ((EthXmss.Protocol.KeccakHash.wordBytes v.toUInt64).getD j 0) := fun j hj => by
  have hw := h j (by simp [hj])
  simp only [List.getElem_map, List.getElem_range] at hw
  rw [hw, wordBytes_toUInt64_getD v hv hj, byteOf_mod]

/-- Saved callee registers written by `b0` at `[frm + 8, frm + 56)`. -/
private def SavedSlots (m0 : MachineData) (d : DataMem) : Prop :=
  let frm := stackBelow m0 56
  WordAt d (frm + 8#64) (m0.regs.get64 .rbx) ∧
  WordAt d (frm + 16#64) (m0.regs.get64 .r12) ∧
  WordAt d (frm + 24#64) (m0.regs.get64 .r13) ∧
  WordAt d (frm + 32#64) (m0.regs.get64 .r14) ∧
  WordAt d (frm + 40#64) (m0.regs.get64 .r15) ∧
  WordAt d (frm + 48#64) (m0.regs.get64 .rbp)

/-- Everything below `frm + 8` (`[rsp - 336, rsp - 48)` = 288 bytes) plus `[h, h + 344)` is the
ONLY memory touched by loop iterations (leaving `[frm + 8, rsp + 8)` = saved regs + ret addr untouched!). -/
private def LoopChg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (m0.regs.get64 .rdi) 344 p ∨ InRange (stackBelow m0 updateStack) 288 p

private structure LoopInv [Host] (m0 : MachineData) (a : List UInt8) (k off : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Update.b4Offset)
  lt : off < (m0.regs.get64 .rdx).toNat
  rsp : st.data.regs.get64 .rsp = stackBelow m0 56
  r15 : st.data.regs.get64 .r15 = m0.regs.get64 .rdi
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx
  r14 : st.data.regs.get64 .r14 = m0.regs.get64 .rsi
  rbp : st.data.regs.get64 .rbp = (Labels.label "memcpy").toBitVec
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 off
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 ((a.length + off) % 136)
  holds : HasherHolds (EthXmss.Model.X64.bytesOf st.data.dmem (m0.regs.get64 .rdi) 344)
    (a ++ (EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat).take off)
  slots : SavedSlots m0 st.data.dmem
  same : SameOutside m0.dmem st.data.dmem (fun p =>
    InRange (m0.regs.get64 .rdi) 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p)
  kept : Kept m0.dmem st.data.dmem

private abbrev UpdPost (a : List UInt8) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ UpdatePost a m0 st.data

variable [Host] {k : Nat}

/-- Epilogue `b12`: restores all 6 callee-saved regs from `[frm + 8..56)` and returns. -/
private theorem epilogue_spec (hp : Placed Update.code k) {a : List UInt8} {m0 : MachineData}
    (hpre : UpdatePre a m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Update.b12Offset))
    (hrsp : st.data.regs.get64 .rsp = stackBelow m0 56)
    (hholds : HasherHolds (EthXmss.Model.X64.bytesOf st.data.dmem (m0.regs.get64 .rdi) 344)
      (a ++ EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat))
    (hslots : SavedSlots m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange (m0.regs.get64 .rdi) 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p))
    (hkept : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (UpdPost a m0) st := by
  obtain ⟨-, hstk, -, -, -, hnwH, hapH, -, -, -, -, -, -⟩ := id hpre
  set h := m0.regs.get64 .rdi
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 56
  have hsp336 : 336 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : sb.toNat = (rspOf m0).toNat - 336 := sub_toNat hsp336
  have hfrmN : frm.toNat = (rspOf m0).toNat - 56 := sub_toNat (by omega)
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; omega
  have hfrmMap0 : Mapped m0.dmem frm 64 := fun i hi => by
    have := hstk.2.2 (280 + i) (by show 280 + i < 336 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (280 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 336) (m := 56) (by decide)] at this
  let env := Env.ofMachine st.data [(frm, 64)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => hkept _ (hfrmMap0 i hi), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env startB12 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hloadR : env.load 0 56 8 = (retOf m0).toBitVec := by
    have hret0 : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj => by
      apply hsame; rintro (h1 | h2)
      · unfold NoWrap at hnwH; unfold Apart at hapH
        change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
        rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
      · change InRange sb 336 (rspOf m0 + BitVec.ofNat 64 j) at h2
        rw [inRange_iff (by omega), add_toNat (by omega), hsbN] at h2; omega
    have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
      have hmt := hfrmMap0 (56 + j) (by omega)
      rw [show frm + BitVec.ofNat 64 (56 + j) = rspOf m0 + BitVec.ofNat 64 j by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _] at hmt
      revert hmt; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
    have hretDef : (retOf m0).toBitVec = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
      simp [retOf]
    rw [hretDef, loadInt_of_get? m0.dmem (rspOf m0) 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    show (st.data.dmem.get? (frm + BitVec.ofNat 64 (56 + j))).getD 0 = _
    rw [show frm + BitVec.ofNat 64 (56 + j) = rspOf m0 + BitVec.ofNat 64 j by
      rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _, hret0 j hj]
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hslots
  have hload0 : env.load 0 8 8 = m0.regs.get64 .rbx := load_of_wordAt (r := 0) hs0
  have hload1 : env.load 0 16 8 = m0.regs.get64 .r12 := load_of_wordAt (r := 0) hs1
  have hload2 : env.load 0 24 8 = m0.regs.get64 .r13 := load_of_wordAt (r := 0) hs2
  have hload3 : env.load 0 32 8 = m0.regs.get64 .r14 := load_of_wordAt (r := 0) hs3
  have hload4 : env.load 0 40 8 = m0.regs.get64 .r15 := load_of_wordAt (r := 0) hs4
  have hload5 : env.load 0 48 8 = m0.regs.get64 .rbp := load_of_wordAt (r := 0) hs5
  refine exec_at (infix_of Update.b12_in_code (by simp [Update.b12]) hp) upd_b12 hwf nofun hpc hm
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc'; rw [hpc', hloadR, Int64.ofBitVec_toBitVec]
  · have h' := hm'.regs .rsp _ rfl
    change rspOf st'.data = frm + BitVec.ofInt 64 64 at h'
    rw [h', show BitVec.ofInt 64 64 = 56#64 + 8#64 from rfl, ← BitVec.add_assoc]
    congr 1; exact BitVec.sub_add_cancel _ _
  · rw [hm'.dmem_eq hwf (by decide)]; exact hholds
  · intro p hp'; rw [hm'.dmem_eq hwf (by decide)]; exact hsame p hp'
  · refine ⟨fun r hr => ?_, fun p hp' => hm'.kept hwf p (hkept p hp')⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact (hm'.regs .rbx _ rfl).trans hload0
    · exact (hm'.regs .rbp _ rfl).trans hload5
    · exact (hm'.regs .r12 _ rfl).trans hload1
    · exact (hm'.regs .r13 _ rfl).trans hload2
    · exact (hm'.regs .r14 _ rfl).trans hload3
    · exact (hm'.regs .r15 _ rfl).trans hload4

/-- Block `b3` (`.LUpdate_7`): advances `rsi ← r13`, exits to `b12` if `off' = len`, else falls
through to `b4` (`LoopInv m0 a k off'`). -/
private theorem b3_step (hp : Placed Update.code k) {a : List UInt8} {m0 : MachineData}
    (hpre : UpdatePre a m0) {off' : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Update.b3Offset))
    (hle : off' ≤ (m0.regs.get64 .rdx).toNat)
    (hrsp : st.data.regs.get64 .rsp = stackBelow m0 56)
    (hr15 : st.data.regs.get64 .r15 = m0.regs.get64 .rdi)
    (hrbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx)
    (hr14 : st.data.regs.get64 .r14 = m0.regs.get64 .rsi)
    (hrbp : st.data.regs.get64 .rbp = (Labels.label "memcpy").toBitVec)
    (hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 off')
    (hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 ((a.length + off') % 136))
    (hholds : HasherHolds (EthXmss.Model.X64.bytesOf st.data.dmem (m0.regs.get64 .rdi) 344)
      (a ++ (EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat).take off'))
    (hslots : SavedSlots m0 st.data.dmem)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange (m0.regs.get64 .rdi) 344 p ∨ InRange (stackBelow m0 updateStack) updateStack p))
    (hkept : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => UpdPost a m0 st' ∨ LoopInv m0 a k off' st') st := by
  have hlenLt : (m0.regs.get64 .rdx).toNat < 2 ^ 64 := (m0.regs.get64 .rdx).isLt
  refine exec_at (infix_of Update.b3_in_code (by simp [Update.b3]) hp) upd_b3 (Env.wf_nil _)
    nofun hpc (match_nil _) fun st' hm' hpc' => ?_
  have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp' := (keep (match_nil _) hm' .rsp rfl rfl).trans hrsp
  have hr15' := (keep (match_nil _) hm' .r15 rfl rfl).trans hr15
  have hrbx' := (keep (match_nil _) hm' .rbx rfl rfl).trans hrbx
  have hr14' := (keep (match_nil _) hm' .r14 rfl rfl).trans hr14
  have hrbp' := (keep (match_nil _) hm' .rbp rfl rfl).trans hrbp
  have hrdi' := (keep (match_nil _) hm' .rdi rfl rfl).trans hrdi
  have hrsi' : st'.data.regs.get64 .rsi = BitVec.ofNat 64 off' := (hm'.regs .rsi _ rfl).trans hr13
  have hult : (SBool.not (.cmp .ult .W64 (.reg .r13) (.reg .rbx))).eval (Env.ofMachine st.data []) =
      decide (off' = (m0.regs.get64 .rdx).toNat) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs,
      hr13, hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off' < 2 ^ 64)]
    by_cases heq : off' = (m0.regs.get64 .rdx).toNat
    · simp [heq]
    · have : off' < (m0.regs.get64 .rdx).toNat := by omega
      simp [heq, this]
  simp only [PcOk] at hpc'; rw [hult] at hpc'
  by_cases heq : off' = (m0.regs.get64 .rdx).toNat
  · simp only [decide_eq_true heq, ↓reduceIte] at hpc'
    have hholds' : HasherHolds (EthXmss.Model.X64.bytesOf st'.data.dmem (m0.regs.get64 .rdi) 344)
        (a ++ EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat) := by
      rw [hd']
      have htk : (EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat).take off' =
          EthXmss.Model.X64.bytesOf m0.dmem (m0.regs.get64 .rsi) (m0.regs.get64 .rdx).toNat :=
        List.take_of_length_le (by rw [length_bytesOf]; omega)
      rwa [htk] at hholds
    exact Eventually.mono (epilogue_spec hp hpre (hpc'.trans (hp.label Update.label_8_at))
      hrsp' hholds' (by rw [hd']; exact hslots) (fun p hp' => by rw [hd']; exact hsame p hp')
      (fun p hp' => by rw [hd']; exact hkept p hp')) fun _ => Or.inl
  · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc4 : st'.pc = Host.addrOf (k + Update.b4Offset) := by
      rw [hpc', Nat.add_assoc, Update.b3_next]
    exact .done _ (Or.inr ⟨hpc4, by omega, hrsp', hr15', hrbx', hr14', hrbp', hrsi', hrdi',
      by rw [hd']; exact hholds, by rw [hd']; exact hslots,
      fun p hp' => by rw [hd']; exact hsame p hp', fun p hp' => by rw [hd']; exact hkept p hp'⟩)

/-- One full iteration of `Hasher::update`'s loop starting at `b4` (`.LUpdate_2`). -/
private theorem loop_step (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost)
    {a : List UInt8} {m0 : MachineData} (hpre : UpdatePre a m0)
    {off : Nat} {st : MachineState} (hI : LoopInv m0 a k off st) :
    Eventually (step1 Host.exe)
      (fun st' => UpdPost a m0 st' ∨ ∃ off', off < off' ∧ off' ≤ (m0.regs.get64 .rdx).toNat ∧
        LoopInv m0 a k off' st') st := by
  obtain ⟨hlenPos, hstk, ⟨hrcB, hrcNw, hrcAp⟩, -, hmapH, hnwH, hapH, hapRcH, -,
          hmapD, hnwD, hapD, hapHD⟩ := id hpre
  set h := m0.regs.get64 .rdi
  set data := m0.regs.get64 .rsi
  set len := (m0.regs.get64 .rdx).toNat
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 56
  set b8 := stackBelow m0 64
  set D := EthXmss.Model.X64.bytesOf m0.dmem data len
  set pos := (a.length + off) % 136
  set take := min (136 - pos) (len - off)
  have hlt := hI.lt
  have hlenLt : len < 2 ^ 64 := (m0.regs.get64 .rdx).isLt
  have hposLt : pos < 136 := Nat.mod_lt _ (by decide)
  have htakePos : 0 < take := by omega
  have htakeLe1 : pos + take ≤ 136 := by omega
  have htakeLe2 : off + take ≤ len := by omega
  have hsp336 : 336 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : sb.toNat = (rspOf m0).toNat - 336 := sub_toNat hsp336
  have hfrmN : frm.toNat = (rspOf m0).toNat - 56 := sub_toNat (by omega)
  have hb8N : b8.toNat = (rspOf m0).toNat - 64 := sub_toNat (by omega)
  have hsbNw336 : NoWrap sb 336 := by unfold NoWrap; omega
  have hsbNw288 : NoWrap sb 288 := by unfold NoWrap; omega
  have hb8Nw72 : NoWrap b8 72 := by unfold NoWrap; omega
  have hb8Add8 : b8 + 8#64 = frm := frame_sub_eq _ (n := 64) (m := 56) (by decide)
  have hb8Map0 : Mapped m0.dmem b8 72 := fun i hi => by
    have := hstk.2.2 (272 + i) (by show 272 + i < 336 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (272 + i) = b8 + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 336) (m := 64) (by decide)] at this
  have hDlen : D.length = len := length_bytesOf ..
  -- Lift SavedSlots across any SameOutside on LoopChg
  have liftSlots : ∀ {d1 d2 : DataMem}, SavedSlots m0 d1 →
      SameOutside d1 d2 (LoopChg m0) → SavedSlots m0 d2 := fun {d1 d2} hs hchg => by
    have lift1 : ∀ {o : Nat} {v : BitVec 64}, 8 ≤ o → o + 8 ≤ 56 →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v := by
      intro o v h1 h2 hw j hj
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add, hchg _ (by
        rintro (hc1 | hc2)
        · unfold NoWrap at hnwH; unfold Apart at hapH
          change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
          rw [inRange_iff hnwH, add_toNat (by omega), hfrmN] at hc1; omega
        · rw [inRange_iff hsbNw288, add_toNat (by omega), hfrmN, hsbN] at hc2; omega),
        ← addr_add]
      exact hw j (by simp [hj])
    exact ⟨lift1 (by decide) (by decide) hs.1, lift1 (by decide) (by decide) hs.2.1,
      lift1 (by decide) (by decide) hs.2.2.1, lift1 (by decide) (by decide) hs.2.2.2.1,
      lift1 (by decide) (by decide) hs.2.2.2.2.1, lift1 (by decide) (by decide) hs.2.2.2.2.2⟩
  -- Step 1: b4 (compute take = min(136 - pos, len - off), r13 = off + take, branch to b8)
  refine exec_at (infix_of Update.b4_in_code (by simp [Update.b4]) hp) upd_b4 (Env.wf_nil _)
    nofun hI.pc (match_nil _) fun st4 hm4 hpc4 => ?_
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp4 := (keep (match_nil _) hm4 .rsp rfl rfl).trans hI.rsp
  have hr15_4 := (keep (match_nil _) hm4 .r15 rfl rfl).trans hI.r15
  have hrbx4 := (keep (match_nil _) hm4 .rbx rfl rfl).trans hI.rbx
  have hr14_4 := (keep (match_nil _) hm4 .r14 rfl rfl).trans hI.r14
  have hrbp4 := (keep (match_nil _) hm4 .rbp rfl rfl).trans hI.rbp
  have hrsi4 := (keep (match_nil _) hm4 .rsi rfl rfl).trans hI.rsi
  have hrdi4 := (keep (match_nil _) hm4 .rdi rfl rfl).trans hI.rdi
  have hsubA : (136#64 - BitVec.ofNat 64 pos).toNat = 136 - pos := sub_toNat (by simp; omega)
  have hsubB : (m0.regs.get64 .rdx - BitVec.ofNat 64 off).toNat = len - off :=
    sub_toNat (by change off ≤ len; omega)
  have hiteVal : (Sym.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
      (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
      (.bin .sub .W64 (.lit 136) (.reg .rdi))
      (.bin .sub .W64 (.reg .rbx) (.reg .rsi))).eval (Env.ofMachine st.data []) =
      BitVec.ofNat 64 take := by
    change (if decide ((136#64 - st.data.regs.get64 .rdi).toNat <
        (st.data.regs.get64 .rbx - st.data.regs.get64 .rsi).toNat) = true
      then 136#64 - st.data.regs.get64 .rdi
      else st.data.regs.get64 .rbx - st.data.regs.get64 .rsi) = BitVec.ofNat 64 take
    rw [hI.rdi, hI.rbx, hI.rsi, hsubA, hsubB]
    by_cases hc : 136 - pos < len - off
    · rw [if_pos_eq (decide_eq_true hc)]
      apply BitVec.eq_of_toNat_eq; rw [hsubA, BitVec.toNat_ofNat]; omega
    · rw [if_neg_eq (by rw [decide_eq_false hc]; decide)]
      apply BitVec.eq_of_toNat_eq; rw [hsubB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : take < 2 ^ 64)]; omega
  have hr12_4 : st4.data.regs.get64 .r12 = BitVec.ofNat 64 take :=
    (hm4.regs .r12 _ rfl).trans hiteVal
  have hr13_4 : st4.data.regs.get64 .r13 = BitVec.ofNat 64 (off + take) := by
    have h' := hm4.regs .r13 _ rfl
    change st4.data.regs.get64 .r13 = st.data.regs.get64 .rsi +
      (Sym.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi))
        (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
        (.bin .sub .W64 (.lit 136) (.reg .rdi))
        (.bin .sub .W64 (.reg .rbx) (.reg .rsi))).eval (Env.ofMachine st.data []) at h'
    rw [h', hI.rsi, hiteVal, BitVec.ofNat_add]
  have hpc8 : st4.pc = Host.addrOf (k + Update.b8Offset) := by
    simp only [PcOk] at hpc4
    split at hpc4
    · exact hpc4.trans (hp.label Update.label_4_at)
    · rename_i hne; exfalso; apply hne
      have hp1 : (SBool.cmp .addC .W64 (.reg .rsi)
          (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
            (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))).eval
          (Env.ofMachine st.data []) = false := by
        simp only [SBool.eval, CmpOp.apply, low_W64, hiteVal]
        rw [show (Sym.reg .rsi).eval (Env.ofMachine st.data []) = BitVec.ofNat 64 off from hI.rsi,
          ← BitVec.ofNat_add]
        simp only [BitVec.unsigned, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : take < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : off + take < 2 ^ 64)]
        rw [Int.natCast_add, bne_self_eq_false]
      have hp2 : (SBool.and (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.reg .rsi)
            (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
              (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))) (.reg .rbx)))
          (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rsi)
            (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
              (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))) (.reg .rbx)))).eval
          (Env.ofMachine st.data []) = false := by
        have hadd : (Sym.bin .add .W64 (.reg .rsi)
            (.ite (.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))
              (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.bin .sub .W64 (.reg .rbx) (.reg .rsi)))).eval
            (Env.ofMachine st.data []) = BitVec.ofNat 64 (off + take) := by
          rw [Sym.eval, hiteVal]
          simp only [BinOp.apply, low_W64, ext_W64]
          exact (congrArg (· + BitVec.ofNat 64 take) hI.rsi).trans (BitVec.ofNat_add off take).symm
        have hrbxE : (Sym.reg .rbx).eval (Env.ofMachine st.data []) = m0.regs.get64 .rdx := hI.rbx
        simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
        rw [hadd, hrbxE]
        by_cases he : off + take = len
        · have hev : BitVec.ofNat 64 (off + take) = m0.regs.get64 .rdx :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact he)
          rw [hev]; simp
        · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + take < 2 ^ 64)]
          have hlt2 : off + take < (m0.regs.get64 .rdx).toNat := by change off + take < len; omega
          simp [hlt2]
      exact eval_orb_merge_eq_zero _ _ _ _ _ hp2 hp1
  -- Step 2: b8 (set up memcpy args & call *%rbp)
  let retAddr8 := Host.addrOf (k + Update.b8Offset + Update.b8.length)
  let env8 := Env.ofMachine st4.data [(b8, 72)] (fun _ => 0) retAddr8.toBitVec
  have hwf8 : env8.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st4.data.dmem.get? _).isSome = true; rw [hd4]; exact hI.kept _ (hb8Map0 i hi), hb8Nw72⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm8 : Match env8 startB8 st4.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp4.trans hb8Add8.symm, hrbp4, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of Update.b8_in_code (by simp [Update.b8]) hp) upd_b8 hwf8 (fun _ _ => rfl)
    hpc8 hm8 fun st8 hm8' hpc8' => ?_
  have hb8_0 : env8.regions[0]? = some (b8, 72) := rfl
  have hsame8_4 : SameOutside st4.data.dmem st8.data.dmem (InRange b8 8) :=
    same_region hm8' hwf8 hb8_0 (by decide) (by decide)
  have hsame8_st : SameOutside st.data.dmem st8.data.dmem (LoopChg m0) := fun p hp' => by
    rw [← hd4]; exact hsame8_4 p (fun h8 => hp' (.inr (by
      rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega)] at h8
      rw [inRange_iff hsbNw288]; omega)))
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hm8'.kept hwf8 p (by
    show (st4.data.dmem.get? p).isSome = true; rw [hd4]; exact hI.kept p hp')
  have hrsp8 : rspOf st8.data = b8 := (hm8'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hr15_8 := (keep hm8 hm8' .r15 rfl rfl).trans hr15_4
  have hrbx8 := (keep hm8 hm8' .rbx rfl rfl).trans hrbx4
  have hr14_8 := (keep hm8 hm8' .r14 rfl rfl).trans hr14_4
  have hrbp8 : st8.data.regs.get64 .rbp = (Labels.label "memcpy").toBitVec := hm8'.regs .rbp _ rfl
  have hr12_8 := (keep hm8 hm8' .r12 rfl rfl).trans hr12_4
  have hr13_8 := (keep hm8 hm8' .r13 rfl rfl).trans hr13_4
  have hrdi8 : st8.data.regs.get64 .rdi = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm8'.regs .rdi _ rfl
    change st8.data.regs.get64 .rdi = (st4.data.regs.get64 .r15 + 200#64) + st4.data.regs.get64 .rdi at h'
    rw [h', hr15_4, hrdi4, BitVec.add_assoc, BitVec.ofNat_add]
  have hrsi8 : st8.data.regs.get64 .rsi = data + BitVec.ofNat 64 off := by
    have h' := hm8'.regs .rsi _ rfl
    change st8.data.regs.get64 .rsi = st4.data.regs.get64 .r14 + st4.data.regs.get64 .rsi at h'
    rw [h', hr14_4, hrsi4]
  have hrdx8 : st8.data.regs.get64 .rdx = BitVec.ofNat 64 take := (hm8'.regs .rdx _ rfl).trans hr12_4
  -- Call memcpy(h + 200 + pos, data + off, take)
  have hrdx8N : (st8.data.regs.get64 .rdx).toNat = take := by
    rw [hrdx8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : take < 2 ^ 64)]
  have hb8Sub8 : b8 - 8#64 = rspOf m0 - BitVec.ofNat 64 72 := by
    have := frame_sub_eq (rspOf m0) (n := 72) (m := 64) (by decide)
    have heq := congrArg (· - 8#64) this.symm
    simpa [b8, stackBelow, BitVec.add_sub_cancel] using heq
  have hmcPre : XmssMemcpyPre st8.data := by
    refine ⟨⟨by rw [hrsp8]; omega, by rw [hrsp8]; omega, fun i hi => by
        rw [hrsp8]; have := hstk.2.2 (264 + i) (by show 264 + i < 336 + 8; omega)
        rwa [show rspOf m0 - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (264 + i) = b8 - 8#64 + BitVec.ofNat 64 i by
          rw [← addr_add, hb8Sub8]; congr 1; exact frame_sub_eq _ (n := 336) (m := 72) (by decide)] at this
        |> hke8 _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st8.data.dmem (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrdx8N]; intro j hj; rw [addr_add]; exact hke8 _ (hmapH _ (by omega))
    · show Mapped st8.data.dmem (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrsi8, hrdx8N]; intro j hj; rw [addr_add]; exact hke8 _ (hmapD _ (by omega))
    · show NoWrap (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrdx8N]; unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
    · show NoWrap (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrsi8, hrdx8N]; unfold NoWrap at hnwD ⊢; rw [add_toNat (by omega)]; omega
    · show Apart (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat
          (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat
      rw [hrdi8, hrsi8, hrdx8N]; unfold Apart at hapHD ⊢; unfold NoWrap at hnwH hnwD
      rw [add_toNat (by omega), add_toNat (by omega)]; omega
    · show Apart (st8.data.regs.get64 .rdi) (st8.data.regs.get64 .rdx).toNat (stackBelow st8.data 8) 16
      rw [hrdi8, hrdx8N, show stackBelow st8.data 8 = b8 - 8#64 by unfold stackBelow; rw [hrsp8]]
      unfold Apart at hapH ⊢; unfold NoWrap at hnwH
      change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
      rw [add_toNat (by omega), sub_toNat (by omega)]; omega
    · show Apart (st8.data.regs.get64 .rsi) (st8.data.regs.get64 .rdx).toNat (stackBelow st8.data 8) 16
      rw [hrsi8, hrdx8N, show stackBelow st8.data 8 = b8 - 8#64 by unfold stackBelow; rw [hrsp8]]
      unfold Apart at hapD ⊢; unfold NoWrap at hnwD
      change data.toNat + len ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ data.toNat at hapD
      rw [add_toNat (by omega), sub_toNat (by omega)]; omega
  refine call_then hpc8' hmemcpy hmcPre fun st9 hpc9 hrsp9 hmcPost => ?_
  obtain ⟨-, hcop9, hsame9_8, hsav9⟩ := hmcPost
  dsimp only [EthXmss.Model.X64.reg] at hcop9 hsame9_8
  rw [hrdi8, hrsi8, hrdx8N] at hcop9
  rw [hrdi8, hrdx8N, show stackBelow st8.data 8 = b8 - 8#64 by unfold stackBelow; rw [hrsp8]] at hsame9_8
  have hpc9' : st9.pc = Host.addrOf (k + Update.b9Offset) := by
    rw [hpc9, Nat.add_assoc, Update.b8_next]
  have hrsp9' : st9.data.regs.get64 .rsp = frm := by
    rw [show st9.data.regs.get64 .rsp = rspOf st9.data from rfl, hrsp9, hrsp8, hb8Add8]
  have hr15_9 := (hsav9.1 .r15 (by decide)).trans hr15_8
  have hrbx9 := (hsav9.1 .rbx (by decide)).trans hrbx8
  have hr14_9 := (hsav9.1 .r14 (by decide)).trans hr14_8
  have hrbp9 := (hsav9.1 .rbp (by decide)).trans hrbp8
  have hr12_9 := (hsav9.1 .r12 (by decide)).trans hr12_8
  have hr13_9 := (hsav9.1 .r13 (by decide)).trans hr13_8
  have hke9 : Kept m0.dmem st9.data.dmem := fun p hp' => hsav9.2 p (hke8 p hp')
  have hsame9_st : SameOutside st.data.dmem st9.data.dmem (LoopChg m0) := fun p hp' => by
    rw [hsame9_8 p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · exact hp' (.inr (by rw [inRange_iff (by rw [sub_toNat (by omega)]; omega),
          sub_toNat (by omega)] at h2; rw [inRange_iff hsbNw288]; omega))),
      hsame8_st p hp']
  have hsame9 : SameOutside m0.dmem st9.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
    rw [hsame9_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff hsbNw288] at hb; rw [inRange_iff hsbNw336]; omega)))), hI.same p hp']
  -- Step 3: b9 (pos' = pos + take, write 336(%r15), branch if pos' < 136)
  have hpos9W : WordAt st9.data.dmem (h + 336#64) (BitVec.ofNat 64 pos) := by
    have hposSt : WordAt st.data.dmem (h + 336#64) (BitVec.ofNat 64 pos) := by
      have hh := wordAt_of_holds (fun j hj => hI.kept _ (hmapH j hj)) hI.holds
      rw [List.length_append, List.length_take, length_bytesOf, Nat.min_eq_left (by omega : off ≤ len)] at hh
      exact hh
    intro j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame9_8 _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)] at h1; omega
      · unfold NoWrap at hnwH; unfold Apart at hapH
        rw [inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega),
          add_toNat (by omega)] at h2; omega),
      hsame8_4 _ (by
        unfold NoWrap at hnwH; unfold Apart at hapH
        change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
        rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega), add_toNat (by omega)]; omega),
      hd4, ← addr_add]
    exact hposSt j (by simp [hj])
  let env9 := Env.ofMachine st9.data [(h, 344)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨fun j hj => hke9 _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm9 : Match env9 startB9 st9.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hr15_9.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hposLoad9 : env9.load 0 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 0) hpos9W
  refine exec_at (infix_of Update.b9_in_code (by simp [Update.b9]) hp) upd_b9 hwf9 nofun hpc9' hm9
    fun st9' hm9' hpc9'' => ?_
  have hb9_0 : env9.regions[0]? = some (h, 344) := rfl
  have hsame9'_9 : SameOutside st9.data.dmem st9'.data.dmem (InRange (h + 336#64) 8) := fun p hp' =>
    hm9'.get?_mem0 hwf9 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head => cases hb; dsimp only at h1 h2; apply hp'
                unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
                  add_toNat (by omega)]; omega
      | tail _ hw => cases hw
  have hsame9'_st : SameOutside st.data.dmem st9'.data.dmem (LoopChg m0) := fun p hp' => by
    rw [hsame9'_9 p (fun h1 => hp' (.inl (by
      unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
        add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))), hsame9_st p hp']
  have hsame9' : SameOutside m0.dmem st9'.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
    rw [hsame9'_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff hsbNw288] at hb; rw [inRange_iff hsbNw336]; omega)))), hI.same p hp']
  have hke9' : Kept m0.dmem st9'.data.dmem := fun p hp' => hm9'.kept hwf9 p (hke9 p hp')
  have hrsp9'' := (keep hm9 hm9' .rsp rfl rfl).trans hrsp9'
  have hr15_9' : st9'.data.regs.get64 .r15 = h := (hm9'.regs .r15 _ rfl).trans (BitVec.add_zero _)
  have hrbx9' := (keep hm9 hm9' .rbx rfl rfl).trans hrbx9
  have hr14_9' := (keep hm9 hm9' .r14 rfl rfl).trans hr14_9
  have hrbp9' := (keep hm9 hm9' .rbp rfl rfl).trans hrbp9
  have hr13_9' := (keep hm9 hm9' .r13 rfl rfl).trans hr13_9
  have hsum9 : env9.load 0 336 8 + st9.data.regs.get64 .r12 = BitVec.ofNat 64 (pos + take) := by
    rw [hposLoad9, hr12_9, BitVec.ofNat_add]
  have hrdi9' : st9'.data.regs.get64 .rdi = BitVec.ofNat 64 (pos + take) := by
    have h' := hm9'.regs .rdi _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env9] at h'
    rw [h']; exact hsum9
  have hpos9'W : WordAt st9'.data.dmem (h + 336#64) (BitVec.ofNat 64 (pos + take)) := by
    have hw := wordAt_write hm9' hb9_0 (o := 336) (by decide) rfl
    refine wordAt_of_eq hw ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env9]
    exact hsum9
  -- Characterize the 344 bytes of `h` in `st9'` right after copy + pos update!
  set H := EthXmss.Model.X64.bytesOf st.data.dmem h 344
  set Hmid := writeAt (writeAt H (200 + pos) ((D.drop off).take take)) 336
    (EthXmss.Protocol.KeccakHash.wordBytes (pos + take).toUInt64)
  have hbufLenH : bufLen H = pos := by
    rw [bufLen_of_holds hI.holds, List.length_append, List.length_take, hDlen,
      Nat.min_eq_left (by omega : off ≤ len)]
  have hL1 : (writeAt H (200 + pos) ((D.drop off).take take)).length = 344 :=
    (length_writeAt (by simp [H, length_bytesOf, hDlen]; omega)).trans (length_bytesOf _ _ _)
  have hHmidLen : Hmid.length = 344 :=
    (length_writeAt (by rw [hL1]; simp [EthXmss.Protocol.KeccakHash.wordBytes])).trans hL1
  have hHmidEq : EthXmss.Model.X64.bytesOf st9'.data.dmem h 344 = Hmid := by
    apply ext_getD (by rw [length_bytesOf, hHmidLen])
    intro j hj
    rw [length_bytesOf] at hj
    rw [getD_bytesOf _ _ hj]
    dsimp only [Hmid]
    rw [getD_writeAt _ _ 336 j (by rw [hL1]; simp [EthXmss.Protocol.KeccakHash.wordBytes])]
    by_cases h336 : 336 ≤ j ∧ j < 336 + 8
    · rw [if_pos_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
      have hwb := wordAt_of_bytesAt_wordBytes (by omega) hpos9'W (j - 336) (by omega)
      rw [addr_add, show 336 + (j - 336) = j by omega] at hwb
      rw [hwb, Option.getD_some]
    · rw [if_neg_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
      rw [hsame9'_9 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
        add_toNat (by omega), add_toNat (by omega)]; omega)]
      rw [getD_writeAt H ((D.drop off).take take) (200 + pos) j (by simp [H, length_bytesOf, hDlen]; omega)]
      have htakeLen : ((D.drop off).take take).length = take := by simp [hDlen]; omega
      by_cases hcp : 200 + pos ≤ j ∧ j < 200 + pos + take
      · rw [if_pos_eq (by omega)]
        have hc := hcop9 (j - (200 + pos)) (by rw [length_bytesOf]; omega)
        rw [addr_add, show 200 + pos + (j - (200 + pos)) = j by omega] at hc
        rw [hc, Option.getD_some]
        simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
        rw [addr_add, hsame8_4 _ (by
            unfold NoWrap at hnwD; unfold Apart at hapD
            change data.toNat + len ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ data.toNat at hapD
            rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega), add_toNat (by omega)]; omega),
          hd4, hI.same _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH hnwD; unfold Apart at hapHD
              rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
            · unfold NoWrap at hnwD; unfold Apart at hapD
              change data.toNat + len ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ data.toNat at hapD
              rw [inRange_iff hsbNw336, add_toNat (by omega)] at h2; omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show D = EthXmss.Model.X64.bytesOf m0.dmem data len from rfl,
          ← List.getD_eq_getElem?_getD, getD_bytesOf m0.dmem data (by omega)]
      · rw [if_neg_eq (by omega)]
        rw [hsame9_8 _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
              add_toNat (by omega), add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hnwH; unfold Apart at hapH
            change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
            rw [inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega),
              add_toNat (by omega)] at h2; omega),
          hsame8_4 _ (by
            unfold NoWrap at hnwH; unfold Apart at hapH
            change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
            rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega), add_toNat (by omega)]; omega),
          hd4, getD_bytesOf st.data.dmem h hj]
  -- Apply the model updateStep theorem!
  have hholdsStep : HasherHolds (updateStep H (D.drop off)).1 (a ++ D.take (off + take)) := by
    obtain ⟨k', hk0, hkl, hrest, hh'⟩ := holds_updateStep (data := D.drop off) hI.holds
      (by rw [ne_eq, List.drop_eq_nil_iff, hDlen]; omega)
    have hk' : k' = take := by
      have h2 : (updateStep H (D.drop off)).2 =
          (D.drop off).drop (min (136 - bufLen H) (D.drop off).length) := by
        simp only [updateStep]; split <;> rfl
      rw [hrest] at h2
      have := congrArg List.length h2
      simp only [List.length_drop, hbufLenH, hDlen] at this hkl; omega
    rw [List.append_assoc, ← List.take_add, hk'] at hh'
    exact hh'
  -- Evaluate b9 branch condition: pos + take < 136
  have hult9 : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 336 8) (.reg .r12)) (.lit 136)).eval env9 =
      decide (pos + take < 136) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult,
      Env.ofMachine_regs, env9, hsum9,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos + take < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 136 < 2 ^ 64)]
  simp only [PcOk] at hpc9''; rw [hult9] at hpc9''
  by_cases hlt136 : pos + take < 136
  · -- Branch taken to .LUpdate_7 (`b3`): buffer not full!
    simp only [decide_eq_true hlt136, ↓reduceIte] at hpc9''
    have hupdEq : (updateStep H (D.drop off)).1 = Hmid := by
      dsimp only [updateStep, Hmid, take]
      rw [hbufLenH, List.length_drop, hDlen, if_neg_eq (by omega)]
    have hholds9' : HasherHolds (EthXmss.Model.X64.bytesOf st9'.data.dmem h 344) (a ++ D.take (off + take)) := by
      rw [hHmidEq, ← hupdEq]; exact hholdsStep
    have hmod9' : (a.length + (off + take)) % 136 = pos + take := by
      have : (a.length + (off + take)) % 136 = ((a.length + off) % 136 + take) % 136 := by omega
      rw [this, Nat.mod_eq_of_lt hlt136]
    rw [← hmod9'] at hrdi9'
    exact Eventually.mono (b3_step hp hpre (hpc9''.trans (hp.label Update.label_7_at)) htakeLe2
      hrsp9'' hr15_9' hrbx9' hr14_9' hrbp9' hr13_9' hrdi9' hholds9'
      (liftSlots hI.slots hsame9'_st) hsame9' hke9')
      fun _ h => h.imp_right fun hI' => ⟨off + take, by omega, htakeLe2, hI'⟩
  · -- Fall through to .LUpdate_6 (`b10`): buffer is full (`pos + take = 136`), absorb via XOR + keccak_f!
    have hfull : pos + take = 136 := by omega
    simp only [decide_eq_false hlt136, Bool.false_eq_true, ↓reduceIte] at hpc9''
    have hpc10 : st9'.pc = Host.addrOf (k + Update.b10Offset) := by
      rw [hpc9'', Nat.add_assoc, Update.b9_next]
    -- Step 4: b10 (17-word XOR + call keccak_f)
    let retAddr10 := Host.addrOf (k + Update.b10Offset + Update.b10.length)
    let env10 := Env.ofMachine st9'.data [(b8, 72), (h, 344)] (fun _ => 0) retAddr10.toBitVec
    have hapB8H : Apart b8 72 h 344 := by
      unfold Apart at hapH ⊢
      change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH; omega
    have hwf10 : env10.WF := Env.wf_of
      ⟨⟨fun j hj => hke9' _ (hb8Map0 j hj), hb8Nw72⟩,
       ⟨fun j hj => hke9' _ (hmapH j hj), hnwH⟩, trivial⟩
      (List.pairwise_pair.mpr hapB8H)
    have hm10 : Match env10 startB10 st9'.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨hrsp9''.trans hb8Add8.symm, hr15_9'.trans (BitVec.add_zero _).symm, trivial⟩
        trivial trivial trivial
    refine exec_at (infix_of Update.b10_in_code (by simp [Update.b10]) hp) upd_b10 hwf10
      (fun _ _ => rfl) hpc10 hm10 fun st10 hm10' hpc10' => ?_
    have hb10_0 : env10.regions[0]? = some (b8, 72) := rfl
    have hb10_1 : env10.regions[1]? = some (h, 344) := rfl
    have hsame10_9' : SameOutside st9'.data.dmem st10.data.dmem (fun p => InRange h 136 p ∨ InRange b8 8 p) :=
      fun p hp' => hm10'.get?_mem0 hwf10 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        have hbounds : (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ (w.r = 1 ∧ w.off + w.n ≤ 136) := by
          clear hb h1 h2; revert w hw; decide
        rcases hbounds with ⟨hwr, hwn⟩ | ⟨hwr, hwn⟩
        · rw [hwr, hb10_0] at hb; cases hb
          exact hp' (.inr ((inRange_iff (by unfold NoWrap at hb8Nw72; omega)).mpr (by omega)))
        · rw [hwr, hb10_1] at hb; cases hb
          exact hp' (.inl ((inRange_iff (by unfold NoWrap at hnwH; omega)).mpr (by omega)))
    have hsame10_st : SameOutside st.data.dmem st10.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame10_9' p (by
        rintro (h1 | h2)
        · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
        · exact hp' (.inr (by rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega)] at h2; rw [inRange_iff hsbNw288]; omega))),
        hsame9'_st p hp']
    have hsame10 : SameOutside m0.dmem st10.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
      rw [hsame10_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
        rw [inRange_iff hsbNw288] at hb; rw [inRange_iff hsbNw336]; omega)))), hI.same p hp']
    have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf10 p (hke9' p hp')
    have hrsp10 : rspOf st10.data = b8 := (hm10'.regs .rsp _ rfl).trans (BitVec.add_zero _)
    have hrdi10 : st10.data.regs.get64 .rdi = h := (hm10'.regs .rdi _ rfl).trans (BitVec.add_zero _)
    have hr15_10 : st10.data.regs.get64 .r15 = h := (hm10'.regs .r15 _ rfl).trans (BitVec.add_zero _)
    have hrbx10 := (keep hm10 hm10' .rbx rfl rfl).trans hrbx9'
    have hr14_10 := (keep hm10 hm10' .r14 rfl rfl).trans hr14_9'
    have hrbp10 := (keep hm10 hm10' .rbp rfl rfl).trans hrbp9'
    have hr13_10 := (keep hm10 hm10' .r13 rfl rfl).trans hr13_9'
    -- Prove `[h..h+200)` in `st10` equals `xorBlock (Hmid.take 200) ((Hmid.drop 200).take 136)`!
    have hxorWord : ∀ q < 17, ∀ t < 8,
        st10.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t)) =
          some ((st9'.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0 ^^^
                (st9'.data.dmem.get? (h + BitVec.ofNat 64 (200 + 8 * q + t))).getD 0) := fun q hq t ht => by
      have hbyteEq : ∀ {S : SState} (_hm : Match env10 S st10.data) (wOff bOff : Nat),
          firstOverlap 1 wOff 8 S.mem =
            some ⟨1, wOff, 8, .bin .xor .W64 (.load 1 wOff 8) (.load 1 bOff 8)⟩ →
          wOff = 8 * q → bOff = 200 + 8 * q →
          st10.data.dmem.get? (h + BitVec.ofNat 64 (wOff + t)) =
            some ((st9'.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0 ^^^
                  (st9'.data.dmem.get? (h + BitVec.ofNat 64 (200 + 8 * q + t))).getD 0) := by
        intro S hm wOff bOff hfo hwOff hbOff
        have hbw := wordAt_write hm hb10_1 (o := wOff) (by omega) hfo t (by simp [ht])
        simp only [List.getElem_map, List.getElem_range] at hbw
        rw [addr_add] at hbw
        rw [hbw]; congr 1
        change byteOf (env10.load 1 wOff 8 ^^^ env10.load 1 bOff 8) t = _
        rw [byteOf_xor_u64, byteOf_load ht (by decide), byteOf_load ht (by decide), hwOff, hbOff]
        rfl
      interval_cases q <;> exact hbyteEq hm10' _ _ rfl rfl rfl
    have hxor200 : EthXmss.Model.X64.bytesOf st10.data.dmem h 200 =
        xorBlock (Hmid.take 200) ((Hmid.drop 200).take 136) := by
      apply ext_getD (by simp [length_bytesOf, xorBlock, length_stateBytes])
      intro j hj
      rw [length_bytesOf] at hj
      rw [getD_bytesOf _ _ hj, getD_xorBlock _ _ hj]
      have hstGet : (Hmid.take 200).getD j 0 = (st9'.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 := by
        rw [← hHmidEq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
          ← List.getD_eq_getElem?_getD, getD_bytesOf _ _ (by omega)]
      by_cases h136 : j < 136
      · rw [if_pos_eq h136]
        have hblkGet : ((Hmid.drop 200).take 136).getD j 0 =
            (st9'.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0 := by
          rw [← hHmidEq, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h136,
            List.getElem?_drop, ← List.getD_eq_getElem?_getD, getD_bytesOf _ _ (by omega)]
        rw [hstGet, hblkGet]
        have hw := hxorWord (j / 8) (by omega) (j % 8) (by omega)
        rw [show 8 * (j / 8) + j % 8 = j by omega, show 200 + 8 * (j / 8) + j % 8 = 200 + j by omega] at hw
        rw [hw, Option.getD_some]
      · rw [if_neg_eq h136, hstGet]
        rw [hsame10_9' _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hnwH; unfold Apart at hapB8H
            rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega), add_toNat (by omega)] at h2; omega)]
    -- Call keccak_f(h)
    have hsbKf : stackBelow st10.data xmssKeccakFStack = sb := by
      unfold stackBelow; rw [hrsp10]; change (rspOf m0 - 64#64) - 272#64 = rspOf m0 - 336#64
      rw [BitVec.sub_sub]; rfl
    have hkfPre : XmssKeccakFPre st10.data := by
      refine ⟨⟨by rw [hrsp10]; change 272 ≤ b8.toNat; omega,
          by rw [hrsp10]; omega, fun j hj => by
          rw [show rspOf st10.data - BitVec.ofNat 64 xmssKeccakFStack = sb from hsbKf]
          exact hke10 _ (hstk.2.2 j (by change j < 272 + 8 at hj; show j < 336 + 8; omega))⟩,
        ⟨fun j hj => by
          have hrcL : rcBytes.length = 192 := by decide +kernel
          have hj192 : j < 192 := hrcL ▸ hj
          rw [hsame10 _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH hrcNw; unfold Apart at hapRcH
              rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
            · unfold NoWrap at hrcNw; unfold Apart at hrcAp
              change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ xmssRcAddr.toNat at hrcAp
              rw [inRange_iff hsbNw336, add_toNat (by omega)] at h2; omega)]
          exact hrcB j hj, hrcNw, by
            rw [hsbKf]; unfold Apart at hrcAp ⊢
            change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ xmssRcAddr.toNat at hrcAp
            change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (272 + 8) ≤ xmssRcAddr.toNat; omega⟩,
        by rw [hrdi10]; exact fun j hj => hke10 _ (hmapH j (by omega)),
        by rw [hrdi10]; unfold NoWrap at hnwH ⊢; omega,
        by rw [hrdi10, hsbKf]; unfold Apart at hapH ⊢
           change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
           change h.toNat + 200 ≤ sb.toNat ∨ sb.toNat + (272 + 8) ≤ h.toNat; omega⟩
    refine call_then hpc10' hkf hkfPre fun st11 hpc11 hrsp11 hkfPost => ?_
    obtain ⟨hkfOut, hsame11_10, hsav11⟩ := hkfPost
    rw [hrdi10] at hkfOut
    rw [hrdi10, hsbKf] at hsame11_10
    have hpc11' : st11.pc = Host.addrOf (k + Update.b11Offset) := by
      rw [hpc11, Nat.add_assoc, Update.b10_next]
    have hrsp11' : st11.data.regs.get64 .rsp = frm := by
      rw [show st11.data.regs.get64 .rsp = rspOf st11.data from rfl, hrsp11, hrsp10, hb8Add8]
    have hr15_11 := (hsav11.1 .r15 (by decide)).trans hr15_10
    have hrbx11 := (hsav11.1 .rbx (by decide)).trans hrbx10
    have hr14_11 := (hsav11.1 .r14 (by decide)).trans hr14_10
    have hrbp11 := (hsav11.1 .rbp (by decide)).trans hrbp10
    have hr13_11 := (hsav11.1 .r13 (by decide)).trans hr13_10
    have hke11 : Kept m0.dmem st11.data.dmem := fun p hp' => hsav11.2 p (hke10 p hp')
    have hsame11_st : SameOutside st.data.dmem st11.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame11_10 p (by
        rintro (h1 | h2)
        · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
        · change InRange sb 272 p at h2
          exact hp' (.inr (by rw [inRange_iff (by unfold NoWrap at hsbNw336; omega)] at h2; rw [inRange_iff hsbNw288]; omega))),
        hsame10_st p hp']
    -- Step 5: b11 (store 0 to 336(%r15), rdi = 0, jmp .LUpdate_7)
    let env11 := Env.ofMachine st11.data [(h, 344)]
    have hwf11 : env11.WF := Env.wf_of ⟨⟨fun j hj => hke11 _ (hmapH j hj), hnwH⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm11 : Match env11 startB11 st11.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hr15_11.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of Update.b11_in_code (by simp [Update.b11]) hp) upd_b11 hwf11 nofun
      hpc11' hm11 fun st12 hm12 hpc12 => ?_
    have hb11_0 : env11.regions[0]? = some (h, 344) := rfl
    have hsame12_11 : SameOutside st11.data.dmem st12.data.dmem (InRange (h + 336#64) 8) := fun p hp' =>
      hm12.get?_mem0 hwf11 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        cases hw with
        | head => cases hb; dsimp only at h1 h2; apply hp'
                  unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
                    add_toNat (by omega)]; omega
        | tail _ hw => cases hw
    have hsame12_st : SameOutside st.data.dmem st12.data.dmem (LoopChg m0) := fun p hp' => by
      rw [hsame12_11 p (fun h1 => hp' (.inl (by
        unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))), hsame11_st p hp']
    have hsame12 : SameOutside m0.dmem st12.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) := fun p hp' => by
      rw [hsame12_st p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
        rw [inRange_iff hsbNw288] at hb; rw [inRange_iff hsbNw336]; omega)))), hI.same p hp']
    have hke12 : Kept m0.dmem st12.data.dmem := fun p hp' => hm12.kept hwf11 p (hke11 p hp')
    have hrsp12 := (keep hm11 hm12 .rsp rfl rfl).trans hrsp11'
    have hr15_12 : st12.data.regs.get64 .r15 = h := (hm12.regs .r15 _ rfl).trans (BitVec.add_zero _)
    have hrbx12 := (keep hm11 hm12 .rbx rfl rfl).trans hrbx11
    have hr14_12 := (keep hm11 hm12 .r14 rfl rfl).trans hr14_11
    have hrbp12 := (keep hm11 hm12 .rbp rfl rfl).trans hrbp11
    have hr13_12 := (keep hm11 hm12 .r13 rfl rfl).trans hr13_11
    have hrdi12 : st12.data.regs.get64 .rdi = 0#64 := hm12.regs .rdi _ rfl
    have hmod12 : (a.length + (off + take)) % 136 = 0 := by omega
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 ((a.length + (off + take)) % 136) by rw [hmod12]] at hrdi12
    have hpos12W : WordAt st12.data.dmem (h + 336#64) (BitVec.ofNat 64 0) :=
      wordAt_of_eq (wordAt_write hm12 hb11_0 (o := 336) (by decide) rfl) rfl
    -- Show the 344 bytes of `h` in `st12` equal `(updateStep H (D.drop off)).1`!
    have hH12Eq : EthXmss.Model.X64.bytesOf st12.data.dmem h 344 = (updateStep H (D.drop off)).1 := by
      have hupdEq : (updateStep H (D.drop off)).1 =
          writeAt (writeAt Hmid 0 (absorb (Hmid.take 200) ((Hmid.drop 200).take 136))) 336
            (EthXmss.Protocol.KeccakHash.wordBytes 0) := by
        dsimp only [updateStep, Hmid, take]
        rw [hbufLenH, List.length_drop, hDlen, if_pos_eq hfull]
      rw [hupdEq]
      have habLen : (absorb (Hmid.take 200) ((Hmid.drop 200).take 136)).length = 200 := by
        rw [absorb, keccakF, length_stateBytes]
      have hW1Len : (writeAt Hmid 0 (absorb (Hmid.take 200) ((Hmid.drop 200).take 136))).length = 344 :=
        (length_writeAt (by omega)).trans hHmidLen
      apply ext_getD (by simp [length_bytesOf, length_writeAt, hW1Len, EthXmss.Protocol.KeccakHash.wordBytes])
      intro j hj
      rw [length_bytesOf] at hj
      rw [getD_bytesOf _ _ hj, getD_writeAt _ _ 336 j (by rw [hW1Len]; simp [EthXmss.Protocol.KeccakHash.wordBytes])]
      by_cases h336 : 336 ≤ j ∧ j < 336 + 8
      · rw [if_pos_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
        have hwb := wordAt_of_bytesAt_wordBytes (by decide) hpos12W (j - 336) (by omega)
        rw [addr_add, show 336 + (j - 336) = j by omega] at hwb
        rw [hwb, Option.getD_some]; rfl
      · rw [if_neg_eq (by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using h336)]
        rw [hsame12_11 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega)]
        rw [getD_writeAt Hmid _ 0 j (by omega)]
        by_cases h200 : j < 200
        · rw [if_pos_eq (by omega), Nat.sub_zero]
          have hkfByte := hkfOut j (by rw [keccakF, length_stateBytes]; exact h200)
          rw [hkfByte, Option.getD_some, hxor200]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [habLen]; exact h200),
            Option.getD_some]; rfl
        · rw [if_neg_eq (by omega)]
          rw [hsame11_10 _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)] at h1; omega
            · change InRange sb 272 _ at h2
              unfold NoWrap at hnwH; unfold Apart at hapH
              change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH
              rw [inRange_iff (by unfold NoWrap at hsbNw336; omega), add_toNat (by omega)] at h2; omega),
            hsame10_9' _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)] at h1; omega
            · unfold NoWrap at hnwH; unfold Apart at hapB8H
              rw [inRange_iff (by unfold NoWrap at hb8Nw72; omega), add_toNat (by omega)] at h2; omega),
            ← hHmidEq, getD_bytesOf _ _ hj]
    have hholds12 : HasherHolds (EthXmss.Model.X64.bytesOf st12.data.dmem h 344) (a ++ D.take (off + take)) := by
      rw [hH12Eq]; exact hholdsStep
    simp only [PcOk] at hpc12
    exact Eventually.mono (b3_step hp hpre (hpc12.trans (hp.label Update.label_7_at)) htakeLe2
      hrsp12 hr15_12 hrbx12 hr14_12 hrbp12 hr13_12 hrdi12 hholds12
      (liftSlots hI.slots hsame12_st) hsame12 hke12)
      fun _ h => h.imp_right fun hI' => ⟨off + take, by omega, htakeLe2, hI'⟩

/-- **x86-64 `Hasher::update` meets its full multi-block specification.** -/
theorem update_spec (hp : Placed Update.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) XmssKeccakFPre XmssKeccakFPost)
    {a : List UInt8} :
    Spec (Labels.label Update.entryLabel) (UpdatePre a) (UpdatePost a) := by
  intro m0 hpre
  obtain ⟨hlenPos, hstk, -, hgot, hmapH, hnwH, hapH, -, hholds0, -, -, -, -⟩ := id hpre
  set h := m0.regs.get64 .rdi
  set data := m0.regs.get64 .rsi
  set len := (m0.regs.get64 .rdx).toNat
  set sb := stackBelow m0 updateStack
  set frm := stackBelow m0 56
  set pos0 := a.length % 136
  have hpos0Lt : pos0 < 136 := Nat.mod_lt _ (by decide)
  have hsp336 : 336 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : sb.toNat = (rspOf m0).toNat - 336 := sub_toNat hsp336
  have hfrmN : frm.toNat = (rspOf m0).toNat - 56 := sub_toNat (by omega)
  have hfrmNw : NoWrap frm 64 := by unfold NoWrap; omega
  have hsbNw336 : NoWrap sb 336 := by unfold NoWrap; omega
  have hfrmMap : Mapped m0.dmem frm 64 := fun i hi => by
    have := hstk.2.2 (280 + i) (by show 280 + i < 336 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 updateStack + BitVec.ofNat 64 (280 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact frame_sub_eq _ (n := 336) (m := 56) (by decide)] at this
  have hapFrmH : Apart frm 64 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ h.toNat at hapH; omega
  rw [hp.label Update.entry_at]
  -- Step 1: b0 (prologue + check pos ≤ 135)
  let env0 := Env.ofMachine m0 [(frm, 64), (h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap, hfrmNw⟩, ⟨hmapH, hnwH⟩, trivial⟩
    (List.pairwise_pair.mpr hapFrmH)
  have hm0 : Match env0 startB0 m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = frm + BitVec.ofInt 64 56 from (BitVec.sub_add_cancel _ _).symm,
       show m0.regs.get64 .rdi = h + BitVec.ofInt 64 0 from (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hposW0 : WordAt m0.dmem (h + 336#64) (BitVec.ofNat 64 pos0) := wordAt_of_holds hmapH hholds0
  have hposLoad0 : env0.load 1 336 8 = BitVec.ofNat 64 pos0 := load_of_wordAt (r := 1) hposW0
  refine exec_then (infix_of Update.b0_in_code (by simp [Update.b0]) hp) upd_b0 hwf0 nofun hm0
    fun st0 hm0' hpc0 => ?_
  have hb0F : env0.regions[0]? = some (frm, 64) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange frm 56) :=
    same_region hm0' hwf0 hb0F (by decide) (by decide)
  have hsame0Full : SameOutside m0.dmem st0.data.dmem (fun p => InRange h 344 p ∨ InRange sb updateStack p) :=
    fun p hp' => hsame0 p (fun h56 => hp' (.inr (by
      rw [inRange_iff (by unfold NoWrap at hfrmNw; omega)] at h56
      rw [inRange_iff hsbNw336]; omega)))
  have hslots0 : SavedSlots m0 st0.data.dmem :=
    ⟨wordAt_write hm0' hb0F (o := 8) (by decide) rfl,
     wordAt_write hm0' hb0F (o := 16) (by decide) rfl,
     wordAt_write hm0' hb0F (o := 24) (by decide) rfl,
     wordAt_write hm0' hb0F (o := 32) (by decide) rfl,
     wordAt_write hm0' hb0F (o := 40) (by decide) rfl,
     wordAt_write hm0' hb0F (o := 48) (by decide) rfl⟩
  have hrsp0 : st0.data.regs.get64 .rsp = frm := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hr15_0 : st0.data.regs.get64 .r15 = h := (hm0'.regs .r15 _ rfl).trans (BitVec.add_zero _)
  have hrdi0 : st0.data.regs.get64 .rdi = BitVec.ofNat 64 pos0 := (hm0'.regs .rdi _ rfl).trans hposLoad0
  have hrsi0 : st0.data.regs.get64 .rsi = data := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = m0.regs.get64 .rdx := hm0'.regs .rdx _ rfl
  have hpc1 : st0.pc = Host.addrOf (k + Update.b1Offset) := by
    simp only [PcOk] at hpc0
    split at hpc0
    · rename_i hgt; exfalso
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hposLoad0,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos0 < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 135 < 2 ^ 64)] at hgt
      by_cases h135 : pos0 = 135
      · rw [h135] at hgt; simp at hgt
      · have : pos0 < 135 := by omega
        simp [this] at hgt
    · rw [hpc0, Nat.add_assoc]
      exact congrArg Host.addrOf (by simp [Update.entryOffset, Update.b0, Update.b1Offset])
  -- Step 2: b1 (load memcpy GOT slot, jmp .LUpdate_2 = b4)
  have hgot0 : ∀ j < 8, st0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) =
      m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) := fun j hj => by
    apply hsame0
    have hnwG := (hgot.1 "memcpy" (by simp)).2.1
    have hapG := (hgot.1 "memcpy" (by simp)).2.2.1
    unfold NoWrap at hnwG; unfold Apart at hapG
    change (gotAddr "memcpy").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (336 + 8) ≤ (gotAddr "memcpy").toNat at hapG
    rw [inRange_iff (by unfold NoWrap at hfrmNw; omega), add_toNat (by omega), hfrmN]; omega
  let env1 := Env.ofMachine st0.data [(gotAddr "memcpy", 8)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun j hj => by
    show (st0.data.dmem.get? _).isSome = true
    rw [hgot0 j hj]; exact GotAt.mapped hgot (by simp) j hj, (hgot.1 "memcpy" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 startB1 st0.data := by
    have hm := match_ofMachine (m := st0.data) (regions := [(gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := 0) (sregions := [8]) (known := []) (labels := [])
      (bounds := []) (aliases := [(.gotSlot "memcpy", 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 0) (off := 0) (n := 8) (v := .label "memcpy")
    intro j hj
    show st0.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memcpy").toBitVec j)
    rw [Nat.zero_add, hgot0 j hj]; exact GotAt.byte hgot (l := "memcpy") (by simp) hj
  refine exec_at (infix_of Update.b1_in_code (by simp [Update.b1]) hp) upd_b1 hwf1 nofun hpc1 hm1
    fun st1 hm1' hpc1' => ?_
  have hd1 : st1.data.dmem = st0.data.dmem := hm1'.dmem_eq hwf1 (by decide)
  have hH1 : EthXmss.Model.X64.bytesOf st1.data.dmem h 344 = EthXmss.Model.X64.bytesOf m0.dmem h 344 := by
    rw [hd1]; exact bytesOf_congr fun j hj => hsame0 _ (by
      unfold NoWrap at hnwH; unfold Apart at hapFrmH
      rw [inRange_iff (by unfold NoWrap at hfrmNw; omega), add_toNat (by omega)]; omega)
  have hI0 : LoopInv m0 a k 0 st1 := ⟨
    by simp only [PcOk] at hpc1'; exact hpc1'.trans (hp.label Update.label_2_at),
    hlenPos,
    (keep hm1 hm1' .rsp rfl rfl).trans hrsp0,
    (keep hm1 hm1' .r15 rfl rfl).trans hr15_0,
    (hm1'.regs .rbx _ rfl).trans hrdx0,
    (hm1'.regs .r14 _ rfl).trans hrsi0,
    hm1'.regs .rbp _ rfl,
    hm1'.regs .rsi _ rfl,
    by rw [Nat.add_zero]; exact (keep hm1 hm1' .rdi rfl rfl).trans hrdi0,
    by rw [hH1, List.take_zero, List.append_nil]; exact hholds0,
    by rw [hd1]; exact hslots0,
    fun p hp' => by rw [hd1]; exact hsame0Full p hp',
    fun p hp' => by rw [hd1]; exact hke0 p hp'⟩
  exact Sym.loop (fun μ st => ∃ off, μ = len - off ∧ LoopInv m0 a k off st)
    (fun _ _ ⟨off, _, hI⟩ => Eventually.mono (loop_step hp hmemcpy hkf hpre hI) fun st' h =>
      h.imp_right fun ⟨off', hgt, _, hI'⟩ => ⟨len - off', by have := hI.lt; omega, off', rfl, hI'⟩)
    ⟨0, rfl, hI0⟩

end

end EthXmss.Proofs.X64.Update

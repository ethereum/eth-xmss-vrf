module

public import EthXmss.Proofs.X64.VerifyBytes.Stage12

/-!
# Stage 3 of x86-64 `verify_bytes`: target-sum check (`b4a..b4e`) and digit spill (`b5a..b5d`)
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.Common
open EthXmss.Proofs.Common.XmssModel

public section

/-- Frame-relative offset of the 8-byte spill slot for digit `i < 66` written in `b4a..b4e`. -/
def spillOff (i : Nat) : Nat :=
  if i = 0 then 96
  else if i = 1 then 120
  else if i = 2 then 112
  else 1160 - 8 * (i - 3)

/-- Sum of `d[lo..hi)` as a `Nat`. -/
def sumSlice (d : List UInt8) (lo hi : Nat) : Nat :=
  ((List.range (hi - lo)).map fun i => (d.getD (lo + i) 0).toNat).sum

private theorem sumSlice_eq_sum {d : List UInt8} (hl : d.length = 80) :
    sumSlice d 0 80 = (d.map UInt8.toNat).sum := by
  unfold sumSlice; congr 1
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ h1), Option.getD_some]

private theorem sumSlice_split (d : List UInt8) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    sumSlice d a c = sumSlice d a b + sumSlice d b c := by
  unfold sumSlice
  have hr : List.range (c - a) = List.range (b - a) ++ (List.range (c - b)).map (fun i => (b - a) + i) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hlt1 hlt2
      simp only [List.length_range] at hlt1
      by_cases hi : i < b - a
      · rw [List.getElem_range, List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_range, List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  rw [hr, List.map_append, List.sum_append, List.map_map]
  congr 2; apply List.map_congr_left; intro i _; exact congrArg (fun k => (d.getD k 0).toNat) (by dsimp only; omega)

private theorem eval_bin_add [Labels] (env : Env) (a b : Sym) :
    Sym.eval env (.bin .add .W64 a b) = Sym.eval env a + Sym.eval env b := rfl

private theorem eval_zext8_load1 [Labels] {env : Env} {frmM8 : BitVec 64} {d : List UInt8}
    (hr0 : env.regions[0]? = some (frmM8, 2840))
    (hd : ∀ i < 80, env.mem0.get? (frmM8 + BitVec.ofNat 64 (208 + i)) = some (d.getD i 0))
    {off : Nat} (h1 : 208 ≤ off) (h2 : off < 288) :
    Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) = BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := by
  have hget := hd (off - 208) (by omega)
  rw [show 208 + (off - 208) = off by omega] at hget
  sym_simp; rw [load1_eq env hr0, hget, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  have hlt := (d.getD (off - 208) 0).toNat_lt
  simp only [ext, low, BitVec.toNat_setWidth, Width.bits, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem byteOf0_ofNat64 (n : Nat) :
    byteOf (BitVec.ofNat 64 n) 0 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp; simp [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']

private theorem byteOf0_trunc8_load8 [Labels] {env : Env} {frmM8 : BitVec 64} {off : Nat}
    (hr0 : env.regions[0]? = some (frmM8, 2840)) :
    byteOf (Sym.eval env (.un .trunc .W8 (.load 0 off 8))) 0 =
      (env.mem0.get? (frmM8 + BitVec.ofNat 64 off)).getD 0 := by
  have h := EthXmss.Model.X64.Sym.byteOf_load (env := env) (r := 0) (off := off) (n := 8) (t := 0)
    (by decide) (by decide)
  rw [show env.base 0 = frmM8 by simp [Env.base, hr0], Nat.add_zero] at h
  have ht : byteOf (Sym.eval env (.un .trunc .W8 (.load 0 off 8))) 0 = byteOf (env.load 0 off 8) 0 := by
    sym_simp; apply UInt8.toNat_inj.mp
    have hlt := (env.load 0 off 8).isLt
    simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']; omega
  exact ht.trans h

private theorem byteOf0_trunc8_reg [Labels] {env : Env} {r : Reg64} :
    byteOf (Sym.eval env (.un .trunc .W8 (.reg r))) 0 = byteOf (env.regs r) 0 := by
  sym_simp; apply UInt8.toNat_inj.mp
  have hlt := (env.regs r).isLt
  simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']; omega

private theorem byteOf_bswap32 (x : BitVec 64) {j : Nat} (hj : j < 4) :
    byteOf (ext .W32 (low .W32 (bswapW .W32 x))) j = byteOf x (3 - j) := by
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

private theorem b4a_in_code : b4a.IsInfixAt VerifyBytes.code VerifyBytes.b4Offset := by
  have h : b4a ++ VerifyBytes.b4.drop 46 = VerifyBytes.b4 := List.take_append_drop 46 _
  have := VerifyBytes.b4_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b4b_in_code : b4b.IsInfixAt VerifyBytes.code (VerifyBytes.b4Offset + 46) := by
  have h1 : VerifyBytes.b4.take 46 ++ VerifyBytes.b4.drop 46 = VerifyBytes.b4 := List.take_append_drop 46 _
  have h2 : b4b ++ (VerifyBytes.b4.drop 46).drop 49 = VerifyBytes.b4.drop 46 := List.take_append_drop 49 _
  have := VerifyBytes.b4_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b4.take 46).length = 46 by decide +kernel] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b4c_in_code : b4c.IsInfixAt VerifyBytes.code (VerifyBytes.b4Offset + 95) := by
  have h1 : VerifyBytes.b4.take 95 ++ VerifyBytes.b4.drop 95 = VerifyBytes.b4 := List.take_append_drop 95 _
  have h2 : b4c ++ (VerifyBytes.b4.drop 95).drop 58 = VerifyBytes.b4.drop 95 := List.take_append_drop 58 _
  have := VerifyBytes.b4_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b4.take 95).length = 95 by decide +kernel] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b4d_in_code : b4d.IsInfixAt VerifyBytes.code (VerifyBytes.b4Offset + 153) := by
  have h1 : VerifyBytes.b4.take 153 ++ VerifyBytes.b4.drop 153 = VerifyBytes.b4 := List.take_append_drop 153 _
  have h2 : b4d ++ (VerifyBytes.b4.drop 153).drop 32 = VerifyBytes.b4.drop 153 := List.take_append_drop 32 _
  have := VerifyBytes.b4_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b4.take 153).length = 153 by decide +kernel] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b4e_in_code : b4e.IsInfixAt VerifyBytes.code (VerifyBytes.b4Offset + 185) := by
  have h1 : VerifyBytes.b4.take 185 ++ b4e = VerifyBytes.b4 := List.take_append_drop 185 _
  have := VerifyBytes.b4_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b4.take 185).length = 185 by decide +kernel] at hd

private theorem b5a_in_code : b5a.IsInfixAt VerifyBytes.code VerifyBytes.b5Offset := by
  have h : b5a ++ VerifyBytes.b5.drop 44 = VerifyBytes.b5 := List.take_append_drop 44 _
  have := VerifyBytes.b5_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b5b_in_code : b5b.IsInfixAt VerifyBytes.code (VerifyBytes.b5Offset + 44) := by
  have h1 : VerifyBytes.b5.take 44 ++ VerifyBytes.b5.drop 44 = VerifyBytes.b5 := List.take_append_drop 44 _
  have h2 : b5b ++ (VerifyBytes.b5.drop 44).drop 44 = VerifyBytes.b5.drop 44 := List.take_append_drop 44 _
  have := VerifyBytes.b5_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b5.take 44).length = 44 by decide +kernel] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b5c_in_code : b5c.IsInfixAt VerifyBytes.code (VerifyBytes.b5Offset + 88) := by
  have h1 : VerifyBytes.b5.take 88 ++ VerifyBytes.b5.drop 88 = VerifyBytes.b5 := List.take_append_drop 88 _
  have h2 : b5c ++ (VerifyBytes.b5.drop 88).drop 44 = VerifyBytes.b5.drop 88 := List.take_append_drop 44 _
  have := VerifyBytes.b5_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b5.take 88).length = 88 by decide +kernel] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b5d_in_code : b5d.IsInfixAt VerifyBytes.code (VerifyBytes.b5Offset + 132) := by
  have h1 : VerifyBytes.b5.take 132 ++ b5d = VerifyBytes.b5 := List.take_append_drop 132 _
  have := VerifyBytes.b5_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b5.take 132).length = 132 by decide +kernel] at hd

/-- Memory outside the `b4` spill area (`92..104`, `112..128`, `664..1168` relative to `frm`) is
preserved by `b4a..b4e`. -/
def OutsideB4 (frmM8 : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frmM8 + 100#64) 12 p ∨ InRange (frmM8 + 120#64) 16 p ∨ InRange (frmM8 + 672#64) 504 p

/-- Convenience: `d` stored at `frmM8 + 208..288`. -/
private theorem dig_m8 {dmem : DataMem} {frm frmM8 : BitVec 64} {d : List UInt8}
    (hfrmEq : frm = frmM8 + 8#64) (hl : d.length = 80) (hb : BytesAt dmem (frm + 200#64) d) :
    ∀ i < 80, dmem.get? (frmM8 + BitVec.ofNat 64 (208 + i)) = some (d.getD i 0) := fun i hi => by
  rw [show frmM8 + BitVec.ofNat 64 (208 + i) = frm + 200#64 + BitVec.ofNat 64 i by
    rw [hfrmEq, addr_add, addr_add, show 8 + (200 + i) = 208 + i by omega]]
  exact get?_of_bytesAt hb (by omega)

/-- Convenience: `SameOutside` for any block writing only inside `OutsideB4 frmM8`. -/
private theorem same_b4_writes [Labels] {env : Env} {S : SState} {m : MachineData}
    {frmM8 : BitVec 64} (hm : Match env S m) (hwf : env.WF)
    (hr0 : env.regions[0]? = some (frmM8, 2840)) (hnw : NoWrap frmM8 2840)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧
      ((100 ≤ w.off ∧ w.off + w.n ≤ 112) ∨ (120 ≤ w.off ∧ w.off + w.n ≤ 136) ∨
       (672 ≤ w.off ∧ w.off + w.n ≤ 1176))) :
    SameOutside env.mem0 m.dmem (OutsideB4 frmM8) := fun p hp => by
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz, hb, h1, h2⟩
  obtain ⟨hr, hrng⟩ := hall w hw
  rw [hr, hr0] at hb; cases hb
  unfold NoWrap at hnw
  apply hp
  rcases hrng with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  · right; left; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  · right; right; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega

/-- Helper: any frame byte outside `[lo, hi)` is unchanged if all writes lie in `[lo, hi)`. -/
private theorem mem_unch_frm_range [Labels] {env : Env} {S : SState} {m : MachineData}
    {frmM8 : BitVec 64} {lo hi o : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr0 : env.regions[0]? = some (frmM8, 2840))
    (hnw : NoWrap frmM8 2840) (ho : o < 2840) (hdisj : o < lo ∨ hi ≤ o)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    m.dmem.get? (frmM8 + BitVec.ofNat 64 o) = env.mem0.get? (frmM8 + BitVec.ofNat 64 o) :=
  mem_unch_frm hm hwf hr0 hnw ho (fun w hw => (hall w hw).1)
    (fun w hw => by obtain ⟨_, h1, h2⟩ := hall w hw; omega)

variable [Host] {k : Nat}

private theorem step_b4a (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b4Offset))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 200#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 46)) ∧
      rspOf st1.data = frm ∧
      st1.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 0 11) ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 11 16) ∧
      (∀ i < 16, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) ∧
      SameOutside st.data.dmem st1.data.dmem (OutsideB4 frmM8) ∧
      Kept m0.dmem st1.data.dmem) st := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  let env := Env.ofMachine st.data [(frmM8, 2840)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB4 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hdm := dig_m8 hfrmEq hdL hd
  have hZ : ∀ off, 208 ≤ off → off < 288 → Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) =
      BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := fun _ h1 h2 => eval_zext8_load1 rfl hdm h1 h2
  refine exec_at (infix_of b4a_in_code (by decide) hp) vb_b4a hwf nofun hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact (hm1.regs .rsp _ rfl).trans hfrmEq.symm
  · rw [hm1.regs .rcx _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ, ← BitVec.ofNat_add, Nat.reduceSub]
    congr 1; simp only [sumSlice, show List.range (11 - 0) = [0,1,2,3,4,5,6,7,8,9,10] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · rw [hm1.regs .rax _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ, ← BitVec.ofNat_add, Nat.reduceSub]
    congr 1; simp only [sumSlice, show List.range (16 - 11) = [0,1,2,3,4] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · intro i hi
    have hmem := hm1.mem 0 frmM8 2840 rfl (8 + spillOff i) (by unfold spillOff; split_ifs <;> omega)
    rw [hmem]
    interval_cases i <;>
      (rw [show memByte env _ 0 frmM8 (8 + spillOff _) = some (byteOf (Sym.eval env (.un (.zext .W8) .W32 (.load 0 _ 1))) 0) from rfl];
       rw [hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · exact same_b4_writes hm1 hwf rfl hfrmM8Nw (by decide)

private theorem step_b4b (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 46)))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 0 11))
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 11 16))
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 200#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 95)) ∧
      rspOf st1.data = frm ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 0 29) ∧
      st1.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 29 32) ∧
      st1.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 32 0).toNat ∧
      (∀ i, 16 ≤ i → i < 32 → st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) ∧
      (∀ i < 16, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) =
        st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i))) ∧
      SameOutside st.data.dmem st1.data.dmem (OutsideB4 frmM8) ∧
      Kept m0.dmem st1.data.dmem) st := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  let env := Env.ofMachine st.data [(frmM8, 2840)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB4 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hdm := dig_m8 hfrmEq hdL hd
  have hZ : ∀ off, 208 ≤ off → off < 288 → Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) =
      BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := fun _ h1 h2 => eval_zext8_load1 rfl hdm h1 h2
  refine exec_at (infix_of b4b_in_code (by decide) hp) vb_b4b hwf nofun hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact (hm1.regs .rsp _ rfl).trans hfrmEq.symm
  · rw [hm1.regs .rax _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ,
      show Sym.eval env (.reg .rcx) = BitVec.ofNat 64 (sumSlice d 0 11) from hrcx,
      show Sym.eval env (.reg .rax) = BitVec.ofNat 64 (sumSlice d 11 16) from hrax,
      ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    rw [sumSlice_split d (a := 0) (b := 16) (c := 29) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 11) (c := 16) (by decide) (by decide),
      show sumSlice d 16 29 = (d.getD 16 0).toNat + (d.getD 17 0).toNat + (d.getD 18 0).toNat +
        (d.getD 19 0).toNat + (d.getD 20 0).toNat + (d.getD 21 0).toNat + (d.getD 22 0).toNat +
        (d.getD 23 0).toNat + (d.getD 24 0).toNat + (d.getD 25 0).toNat + (d.getD 26 0).toNat +
        (d.getD 27 0).toNat + (d.getD 28 0).toNat by
        simp only [sumSlice, show List.range (29 - 16) = [0,1,2,3,4,5,6,7,8,9,10,11,12] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
    generalize sumSlice d 0 11 = s0; generalize sumSlice d 11 16 = s1; ac_rfl
  · rw [hm1.regs .rcx _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ, ← BitVec.ofNat_add, Nat.reduceSub]
    congr 1; simp only [sumSlice, show List.range (32 - 29) = [0,1,2] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · rw [hm1.regs .rdx _ rfl]; exact hZ 240 (by decide) (by decide)
  · intro i hi1 hi2
    have hmem := hm1.mem 0 frmM8 2840 rfl (8 + spillOff i) (by unfold spillOff; split_ifs <;> omega)
    rw [hmem]
    interval_cases i <;>
      (rw [show memByte env _ 0 frmM8 (8 + spillOff _) = some (byteOf (Sym.eval env (.un (.zext .W8) .W32 (.load 0 _ 1))) 0) from rfl];
       rw [hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · intro i hi
    exact mem_unch_frm_range hm1 hwf rfl hfrmM8Nw (lo := 944) (hi := 1072)
      (by unfold spillOff; split_ifs <;> omega) (by unfold spillOff; split_ifs <;> omega) (by decide)
  · exact same_b4_writes hm1 hwf rfl hfrmM8Nw (by decide)

private theorem step_b4c (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 95)))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 0 29))
    (hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 29 32))
    (hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 32 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 200#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 153)) ∧
      rspOf st1.data = frm ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 0 46) ∧
      st1.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 46 51) ∧
      st1.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 51 0).toNat ∧
      (∀ i, 32 ≤ i → i < 52 → st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) ∧
      (∀ i < 32, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) =
        st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i))) ∧
      SameOutside st.data.dmem st1.data.dmem (OutsideB4 frmM8) ∧
      Kept m0.dmem st1.data.dmem) st := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  let env := Env.ofMachine st.data [(frmM8, 2840)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB4 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hdm := dig_m8 hfrmEq hdL hd
  have hZ : ∀ off, 208 ≤ off → off < 288 → Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) =
      BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := fun _ h1 h2 => eval_zext8_load1 rfl hdm h1 h2
  refine exec_at (infix_of b4c_in_code (by decide) hp) vb_b4c hwf nofun hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact (hm1.regs .rsp _ rfl).trans hfrmEq.symm
  · rw [hm1.regs .rax _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ,
      show Sym.eval env (.reg .rax) = BitVec.ofNat 64 (sumSlice d 0 29) from hrax,
      show Sym.eval env (.reg .rcx) = BitVec.ofNat 64 (sumSlice d 29 32) from hrcx,
      show Sym.eval env (.reg .rdx) = BitVec.ofNat 64 (d.getD 32 0).toNat from hrdx,
      ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    rw [sumSlice_split d (a := 0) (b := 32) (c := 46) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 29) (c := 32) (by decide) (by decide),
      show sumSlice d 32 46 = (d.getD 32 0).toNat + (d.getD 33 0).toNat + (d.getD 34 0).toNat +
        (d.getD 35 0).toNat + (d.getD 36 0).toNat + (d.getD 37 0).toNat + (d.getD 38 0).toNat +
        (d.getD 39 0).toNat + (d.getD 40 0).toNat + (d.getD 41 0).toNat + (d.getD 42 0).toNat +
        (d.getD 43 0).toNat + (d.getD 44 0).toNat + (d.getD 45 0).toNat by
        simp only [sumSlice, show List.range (46 - 32) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
    generalize sumSlice d 0 29 = s0; generalize sumSlice d 29 32 = s1; ac_rfl
  · rw [hm1.regs .rcx _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ, ← BitVec.ofNat_add, Nat.reduceSub]
    congr 1; simp only [sumSlice, show List.range (51 - 46) = [0,1,2,3,4] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · rw [hm1.regs .rdx _ rfl]; exact hZ 259 (by decide) (by decide)
  · intro i hi1 hi2
    have hmem := hm1.mem 0 frmM8 2840 rfl (8 + spillOff i) (by unfold spillOff; split_ifs <;> omega)
    rw [hmem]
    by_cases h32 : i = 32
    · subst h32
      rw [show memByte env _ 0 frmM8 (8 + spillOff 32) = some (byteOf (Sym.eval env (.reg .rdx)) 0) from rfl]
      rw [show Sym.eval env (.reg .rdx) = BitVec.ofNat 64 (d.getD 32 0).toNat from hrdx,
        byteOf0_ofNat64, UInt8.ofNat_toNat]
    · have : 33 ≤ i := by omega
      interval_cases i <;>
        (rw [show memByte env _ 0 frmM8 (8 + spillOff _) = some (byteOf (Sym.eval env (.un (.zext .W8) .W32 (.load 0 _ 1))) 0) from rfl];
         rw [hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · intro i hi
    exact mem_unch_frm_range hm1 hwf rfl hfrmM8Nw (lo := 784) (hi := 944)
      (by unfold spillOff; split_ifs <;> omega) (by unfold spillOff; split_ifs <;> omega) (by decide)
  · exact same_b4_writes hm1 hwf rfl hfrmM8Nw (by decide)

private theorem step_b4d (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 153)))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 0 46))
    (hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 46 51))
    (hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 51 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 200#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 185)) ∧
      rspOf st1.data = frm ∧
      st1.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 0 56) ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 56 62) ∧
      st1.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 62 0).toNat ∧
      (∀ i, 52 ≤ i → i < 62 → st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) ∧
      (∀ i < 52, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) =
        st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i))) ∧
      SameOutside st.data.dmem st1.data.dmem (OutsideB4 frmM8) ∧
      Kept m0.dmem st1.data.dmem) st := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  let env := Env.ofMachine st.data [(frmM8, 2840)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB4 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hdm := dig_m8 hfrmEq hdL hd
  have hZ : ∀ off, 208 ≤ off → off < 288 → Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) =
      BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := fun _ h1 h2 => eval_zext8_load1 rfl hdm h1 h2
  refine exec_at (infix_of b4d_in_code (by decide) hp) vb_b4d hwf nofun hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact (hm1.regs .rsp _ rfl).trans hfrmEq.symm
  · rw [hm1.regs .rcx _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ,
      show Sym.eval env (.reg .rax) = BitVec.ofNat 64 (sumSlice d 0 46) from hrax,
      show Sym.eval env (.reg .rcx) = BitVec.ofNat 64 (sumSlice d 46 51) from hrcx,
      show Sym.eval env (.reg .rdx) = BitVec.ofNat 64 (d.getD 51 0).toNat from hrdx,
      ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    rw [sumSlice_split d (a := 0) (b := 51) (c := 56) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 46) (c := 51) (by decide) (by decide),
      show sumSlice d 51 56 = (d.getD 51 0).toNat + (d.getD 52 0).toNat + (d.getD 53 0).toNat +
        (d.getD 54 0).toNat + (d.getD 55 0).toNat by
        simp only [sumSlice, show List.range (56 - 51) = [0,1,2,3,4] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
    generalize sumSlice d 0 46 = s0; generalize sumSlice d 46 51 = s1; ac_rfl
  · rw [hm1.regs .rax _ rfl]
    simp (discharger := decide) only [eval_bin_add, hZ, ← BitVec.ofNat_add, Nat.reduceSub]
    congr 1; simp only [sumSlice, show List.range (62 - 56) = [0,1,2,3,4,5] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · rw [hm1.regs .rdx _ rfl]; exact hZ 270 (by decide) (by decide)
  · intro i hi1 hi2
    have hmem := hm1.mem 0 frmM8 2840 rfl (8 + spillOff i) (by unfold spillOff; split_ifs <;> omega)
    rw [hmem]
    interval_cases i <;>
      (rw [show memByte env _ 0 frmM8 (8 + spillOff _) = some (byteOf (Sym.eval env (.un (.zext .W8) .W32 (.load 0 _ 1))) 0) from rfl];
       rw [hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · intro i hi
    exact mem_unch_frm_range hm1 hwf rfl hfrmM8Nw (lo := 704) (hi := 784)
      (by unfold spillOff; split_ifs <;> omega) (by unfold spillOff; split_ifs <;> omega) (by decide)
  · exact same_b4_writes hm1 hwf rfl hfrmM8Nw (by decide)

private theorem step_b4e (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d sig4 : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80) (hs4L : sig4.length = 4)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b4Offset + 185)))
    (hrsp : rspOf st.data = stackBelow m0 vbFrameSize)
    (hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (sumSlice d 0 56))
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sumSlice d 56 62))
    (hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (d.getD 62 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 200#64) d)
    (hsig4 : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 88#64) sig4)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    let ok := (d.map UInt8.toNat).sum = 160
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + if ok then VerifyBytes.b5Offset else VerifyBytes.b31Offset) ∧
      rspOf st1.data = frm ∧
      BytesAt st1.data.dmem (frm + 92#64) sig4.reverse ∧
      (∀ i, 62 ≤ i → i < 66 → st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) ∧
      (∀ i < 62, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) =
        st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i))) ∧
      (byteOf (st1.data.regs.get64 .r13) 0 = d.getD 66 0 ∧
       byteOf (st1.data.regs.get64 .rbp) 0 = d.getD 67 0 ∧
       byteOf (st1.data.regs.get64 .rcx) 0 = d.getD 68 0 ∧
       byteOf (st1.data.regs.get64 .rdx) 0 = d.getD 69 0 ∧
       byteOf (st1.data.regs.get64 .rsi) 0 = d.getD 70 0 ∧
       byteOf (st1.data.regs.get64 .rdi) 0 = d.getD 71 0 ∧
       byteOf (st1.data.regs.get64 .r12) 0 = d.getD 72 0 ∧
       byteOf (st1.data.regs.get64 .r8) 0 = d.getD 73 0 ∧
       byteOf (st1.data.regs.get64 .r9) 0 = d.getD 74 0 ∧
       byteOf (st1.data.regs.get64 .r10) 0 = d.getD 75 0 ∧
       byteOf (st1.data.regs.get64 .r11) 0 = d.getD 76 0 ∧
       byteOf (st1.data.regs.get64 .rbx) 0 = d.getD 77 0 ∧
       byteOf (st1.data.regs.get64 .r14) 0 = d.getD 78 0 ∧
       byteOf (st1.data.regs.get64 .rax) 0 = d.getD 79 0) ∧
      SameOutside st.data.dmem st1.data.dmem (OutsideB4 frmM8) ∧
      Kept m0.dmem st1.data.dmem) st := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  let env := Env.ofMachine st.data [(frmM8, 2840)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sB4 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
  have hdm := dig_m8 hfrmEq hdL hd
  have hZ : ∀ off, 208 ≤ off → off < 288 → Sym.eval env (.un (.zext .W8) .W32 (.load 0 off 1)) =
      BitVec.ofNat 64 (d.getD (off - 208) 0).toNat := fun _ h1 h2 => eval_zext8_load1 rfl hdm h1 h2
  have hsumLt : (d.map UInt8.toNat).sum < 2 ^ 64 := by
    have hle : ∀ l : List UInt8, (l.map UInt8.toNat).sum ≤ 256 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => have := a.toNat_lt; simp; omega
    have := hle d; omega
  refine exec_at (infix_of b4e_in_code (by decide) hp) vb_b4e hwf nofun hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1
    rw [show SBool.eval env _ = !decide ((d.map UInt8.toNat).sum = 160) by
      simp (discharger := decide) only [SBool.eval, CmpOp.apply, eval_bin_add, hZ,
        show Sym.eval env (.reg .rcx) = BitVec.ofNat 64 (sumSlice d 0 56) from hrcx,
        show Sym.eval env (.reg .rax) = BitVec.ofNat 64 (sumSlice d 56 62) from hrax,
        show Sym.eval env (.reg .rdx) = BitVec.ofNat 64 (d.getD 62 0).toNat from hrdx,
        show Sym.eval env (.lit 160) = 160#64 from rfl,
        ← BitVec.ofNat_add, Nat.reduceSub]
      rw [show (d.getD 79 0).toNat + (sumSlice d 0 56 + ((d.getD 66 0).toNat + ((d.getD 65 0).toNat +
          ((d.getD 64 0).toNat + ((d.getD 63 0).toNat + ((d.getD 62 0).toNat + sumSlice d 56 62))))) +
          ((d.getD 78 0).toNat + ((d.getD 77 0).toNat + ((d.getD 76 0).toNat + ((d.getD 75 0).toNat +
          ((d.getD 74 0).toNat + ((d.getD 73 0).toNat + ((d.getD 72 0).toNat + ((d.getD 71 0).toNat +
          ((d.getD 70 0).toNat + ((d.getD 69 0).toNat + ((d.getD 68 0).toNat + (d.getD 67 0).toNat)))))))))))) =
          (d.map UInt8.toNat).sum by
        rw [← sumSlice_eq_sum hdL, sumSlice_split d (a := 0) (b := 62) (c := 80) (by decide) (by decide),
          sumSlice_split d (a := 0) (b := 56) (c := 62) (by decide) (by decide),
          show sumSlice d 62 80 = (d.getD 62 0).toNat + (d.getD 63 0).toNat + (d.getD 64 0).toNat +
            (d.getD 65 0).toNat + (d.getD 66 0).toNat + (d.getD 67 0).toNat + (d.getD 68 0).toNat +
            (d.getD 69 0).toNat + (d.getD 70 0).toNat + (d.getD 71 0).toNat + (d.getD 72 0).toNat +
            (d.getD 73 0).toNat + (d.getD 74 0).toNat + (d.getD 75 0).toNat + (d.getD 76 0).toNat +
            (d.getD 77 0).toNat + (d.getD 78 0).toNat + (d.getD 79 0).toNat by
            simp only [sumSlice, show List.range (80 - 62) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from rfl,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
        generalize sumSlice d 0 56 = s0; generalize sumSlice d 56 62 = s1; ac_rfl]
      by_cases h160 : (d.map UInt8.toNat).sum = 160
      · rw [h160]; decide
      · simp only [h160, decide_false, Bool.not_false, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hsumLt] at this; exact h160 this] at hpc1
    by_cases h160 : (d.map UInt8.toNat).sum = 160
    · simp only [h160, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      rw [hpc1, Nat.add_assoc, show VerifyBytes.b4Offset + 185 + b4e.length = VerifyBytes.b5Offset by decide]
    · simp only [h160, decide_false, Bool.not_false, ↓reduceIte] at hpc1 ⊢
      exact hpc1.trans (hp.label VerifyBytes.label_11_at)
  · exact (hm1.regs .rsp _ rfl).trans hfrmEq.symm
  · apply bytesAt_of_get?; intro j hj
    have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
    rw [show frm + 92#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (100 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (92 + j) = 100 + j by omega]]
    rw [hm1.mem 0 frmM8 2840 rfl (100 + j) (by omega)]
    rw [show memByte env _ 0 frmM8 (100 + j) = some (byteOf (Sym.eval env (.un .trunc .W32 (.un .bswap .W32 (.load 0 96 4)))) j) by
      interval_cases j <;> rfl]
    sym_simp; rw [byteOf_bswap32 _ hj4]
    have hld := EthXmss.Model.X64.Sym.byteOf_load (env := env) (r := 0) (off := 96) (n := 4) (t := 3 - j)
      (by omega) (by decide)
    rw [hld, show env.base 0 = frmM8 from rfl,
      show frmM8 + BitVec.ofNat 64 (96 + (3 - j)) = frm + 88#64 + BitVec.ofNat 64 (3 - j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (88 + (3 - j)) = 96 + (3 - j) by omega]]
    simp only [env, Env.ofMachine_mem0]
    rw [get?_of_bytesAt hsig4 (by rw [hs4L]; omega), Option.getD_some]
    congr 1; simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (hs4L.symm ▸ hj4), hs4L, show 4 - 1 - j = 3 - j by omega]
  · intro i hi1 hi2
    have hmem := hm1.mem 0 frmM8 2840 rfl (8 + spillOff i) (by unfold spillOff; split_ifs <;> omega)
    rw [hmem]
    by_cases h62 : i = 62
    · subst h62
      rw [show memByte env _ 0 frmM8 (8 + spillOff 62) = some (byteOf (Sym.eval env (.reg .rdx)) 0) from rfl]
      rw [show Sym.eval env (.reg .rdx) = BitVec.ofNat 64 (d.getD 62 0).toNat from hrdx,
        byteOf0_ofNat64, UInt8.ofNat_toNat]
    · have : 63 ≤ i := by omega
      interval_cases i <;>
        (rw [show memByte env _ 0 frmM8 (8 + spillOff _) = some (byteOf (Sym.eval env (.un (.zext .W8) .W32 (.load 0 _ 1))) 0) from rfl];
         rw [hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · intro i hi
    exact mem_unch_frm hm1 hwf (hr0 := rfl) hfrmM8Nw (by unfold spillOff; split_ifs <;> omega) (hall := by decide)
      (hno := fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; unfold spillOff; split_ifs <;> omega))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hm1.regs _ _ rfl, hZ _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · exact same_b4_writes hm1 hwf rfl hfrmM8Nw (by decide)

/-- Memory written by `b5a..b5c` (`frm+8..frm+74` = `frmM8+16..frmM8+82`). -/
private theorem step_b5abc (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st0 : MachineState}
    (hstk : StackOk m0 verifyBytesStack)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b5Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hsp : ∀ i < 66, st0.data.dmem.get? (stackBelow m0 (vbFrameSize + 8) + BitVec.ofNat 64 (8 + spillOff i)) =
      some (d.getD i 0))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let frmM8 := stackBelow m0 (vbFrameSize + 8)
    Eventually (step1 Host.exe) (fun st3 =>
      st3.pc = Host.addrOf (k + (VerifyBytes.b5Offset + 132)) ∧
      rspOf st3.data = frm ∧
      (∀ r : Reg64, r ≠ .r15 → st3.data.regs.get64 r = st0.data.regs.get64 r) ∧
      (∀ i < 66, st3.data.dmem.get? (frm + BitVec.ofNat 64 (8 + i)) = some (d.getD i 0)) ∧
      SameOutside st0.data.dmem st3.data.dmem (InRange (frmM8 + 16#64) 66) ∧
      Kept m0.dmem st3.data.dmem) st0 := by
  have ⟨_, _, _, _, _, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  -- Helper for one chunk of `b5` writing 22 bytes `[base..base+22)`.
  have runChunk : ∀ {blk : List Directive} {off base : Nat} {S' : SState} {st : MachineState},
      blk.IsInfixAt VerifyBytes.code (VerifyBytes.b5Offset + off) →
      blk ≠ [] →
      exec blk sB5 = some (S', .fall) →
      (∀ w ∈ S'.mem, w.r = 0 ∧ 16 + base ≤ w.off ∧ w.off + w.n ≤ 16 + base + 22) →
      S'.reg .rsp = some (.ptr 0 8) →
      (∀ r : Reg64, r ≠ .r15 → S'.reg r = some (.reg r) ∨ (r = .rsp ∧ S'.reg r = some (.ptr 0 8))) →
      (∀ j < 22, findWrite 0 (16 + base + j) S'.mem = some (.un .trunc .W8 (.load 0 (8 + spillOff (base + j)) 8), 0)) →
      base + 22 ≤ 66 →
      st.pc = Host.addrOf (k + (VerifyBytes.b5Offset + off)) →
      rspOf st.data = frm →
      (∀ i < 66, st.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) →
      Kept m0.dmem st.data.dmem →
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + (VerifyBytes.b5Offset + off) + blk.length) ∧
        rspOf st'.data = frm ∧
        (∀ r : Reg64, r ≠ .r15 → st'.data.regs.get64 r = st.data.regs.get64 r) ∧
        (∀ j < 22, st'.data.dmem.get? (frm + BitVec.ofNat 64 (8 + (base + j))) = some (d.getD (base + j) 0)) ∧
        SameOutside st.data.dmem st'.data.dmem (InRange (frmM8 + BitVec.ofNat 64 (16 + base)) 22) ∧
        Kept m0.dmem st'.data.dmem) st := by
    intro blk off base S' st hinf hne hexec hmemB hrspS hregs hfw hle hpc hrsp hsp' hke
    let env := Env.ofMachine st.data [(frmM8, 2840)]
    have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => hke _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm : Match env sB5 st.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨hrsp.trans hfrmEq, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of hinf hne hp) hexec hwf nofun hpc hm
      fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, fun p hp' => hm'.kept hwf p (hke p hp')⟩
    · simp only [PcOk] at hpc'; exact hpc'
    · exact (hm'.regs .rsp _ hrspS).trans hfrmEq.symm
    · intro r hr
      rcases hregs r hr with hreg | ⟨rfl, hrsp'⟩
      · exact hm'.regs r _ hreg
      · exact ((hm'.regs .rsp _ hrsp').trans hfrmEq.symm).trans hrsp.symm
    · intro j hj
      rw [show frm + BitVec.ofNat 64 (8 + (base + j)) = frmM8 + BitVec.ofNat 64 (16 + base + j) by
        rw [hfrmEq, addr_add, show 8 + (8 + (base + j)) = 16 + base + j by omega]]
      rw [hm'.mem 0 frmM8 2840 rfl (16 + base + j) (by omega)]
      simp only [memByte, hfw j hj]
      rw [byteOf0_trunc8_load8 rfl]; simp only [env, Env.ofMachine_mem0, hsp' (base + j) (by omega), Option.getD_some]
    · intro p hp'; apply hm'.get?_mem0 hwf
      rintro ⟨w, hw, b, sz, hb, h1, h2⟩
      obtain ⟨hr0, hw1, hw2⟩ := hmemB w hw
      rw [hr0] at hb; cases hb; unfold NoWrap at hfrmM8Nw
      apply hp'; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsp_unch : ∀ {st1 st2 : MachineState} {base : Nat}, base + 22 ≤ 66 →
      SameOutside st1.data.dmem st2.data.dmem (InRange (frmM8 + BitVec.ofNat 64 (16 + base)) 22) →
      (∀ i < 66, st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) →
      (∀ i < 66, st2.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0)) := by
    intro st1 st2 base hle hs h1 i hi
    have hge : 104 ≤ 8 + spillOff i ∧ 8 + spillOff i < 2840 := by
      unfold spillOff; split_ifs <;> omega
    rw [hs _ (by
      unfold NoWrap at hfrmM8Nw
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)]
    exact h1 i hi
  -- Run b5a (base 0) → b5b (base 22) → b5c (base 44)
  refine Eventually.bind (runChunk (off := 0) (base := 0) (by simpa using b5a_in_code) (by decide) vb_b5a
    (by decide) rfl (fun r hr => by cases r <;> first | exact absurd rfl hr | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)
    (fun j hj => by interval_cases j <;> rfl) (by decide) (by simpa using hpc0) hrsp0 hsp hke0)
    fun st1 ⟨hpc1, hrsp1, hreg1, hdig1, hsame1, hke1⟩ => ?_
  have hpc1' : st1.pc = Host.addrOf (k + (VerifyBytes.b5Offset + 44)) := by
    rw [hpc1, Nat.add_assoc]; rfl
  refine Eventually.bind (runChunk (off := 44) (base := 22) b5b_in_code (by decide) vb_b5b
    (by decide) rfl (fun r hr => by cases r <;> first | exact absurd rfl hr | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)
    (fun j hj => by interval_cases j <;> rfl) (by decide) hpc1' hrsp1 (hsp_unch (by decide) hsame1 hsp) hke1)
    fun st2 ⟨hpc2, hrsp2, hreg2, hdig2, hsame2, hke2⟩ => ?_
  have hpc2' : st2.pc = Host.addrOf (k + (VerifyBytes.b5Offset + 88)) := by
    rw [hpc2, Nat.add_assoc]; rfl
  refine Eventually.mono (runChunk (off := 88) (base := 44) b5c_in_code (by decide) vb_b5c
    (by decide) rfl (fun r hr => by cases r <;> first | exact absurd rfl hr | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)
    (fun j hj => by interval_cases j <;> rfl) (by decide) hpc2' hrsp2
    (hsp_unch (by decide) hsame2 (hsp_unch (by decide) hsame1 hsp)) hke2)
    fun st3 ⟨hpc3, hrsp3, hreg3, hdig3, hsame3, hke3⟩ => ?_
  unfold NoWrap at hfrmM8Nw
  refine ⟨by rw [hpc3, Nat.add_assoc]; rfl, hrsp3,
    fun r hr => (hreg3 r hr).trans ((hreg2 r hr).trans (hreg1 r hr)),
    fun i hi => ?_,
    fun p hp' => by
      rw [hsame3 p (fun h => hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
          hsame2 p (fun h => hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
          hsame1 p (fun h => hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))],
    hke3⟩
  by_cases h22 : i < 22
  · rw [show frm + BitVec.ofNat 64 (8 + i) = frmM8 + BitVec.ofNat 64 (16 + i) by
      rw [hfrmEq, addr_add, show 8 + (8 + i) = 16 + i by omega]]
    rw [hsame3 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame2 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        show frmM8 + BitVec.ofNat 64 (16 + i) = frm + BitVec.ofNat 64 (8 + (0 + i)) by
          rw [hfrmEq, addr_add, show 8 + (8 + (0 + i)) = 16 + i by omega]]
    simpa using hdig1 i h22
  · by_cases h44 : i < 44
    · rw [show frm + BitVec.ofNat 64 (8 + i) = frmM8 + BitVec.ofNat 64 (16 + i) by
        rw [hfrmEq, addr_add, show 8 + (8 + i) = 16 + i by omega]]
      rw [hsame3 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
          show frmM8 + BitVec.ofNat 64 (16 + i) = frm + BitVec.ofNat 64 (8 + (22 + (i - 22))) by
            rw [hfrmEq, addr_add, show 8 + (8 + (22 + (i - 22))) = 16 + i by omega]]
      simpa [show 22 + (i - 22) = i by omega] using hdig2 (i - 22) (by omega)
    · simpa [show 44 + (i - 44) = i by omega] using hdig3 (i - 44) (by omega)

/-- Stage 3: runs `b4a..b4e` (80-digit sum + `bswap32(sig[0..4])` at `frm+92`) and either
branches to `.LVerifyBytes_11` (`b31Offset`) when `sum ≠ 160` or runs `b5a..b5d` and jumps to
`.LVerifyBytes_4` (`b8Offset`) ready for the 80 WOTS chains. -/
theorem stage3_codeword_spec (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b4Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hsigW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 104#64) (m0.regs.get64 .rcx))
    (hpkW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 128#64) (m0.regs.get64 .rsi))
    (hpk20W0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 1168#64) (m0.regs.get64 .rsi + 20#64))
    (hsig4_0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 88#64) (sigB.take 4))
    (hdig0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 200#64) (digits md))
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let d := digits md
    let ok := (d.map UInt8.toNat).sum = 160
    Eventually (step1 Host.exe) (fun st =>
      if ok then
        st.pc = Host.addrOf (k + VerifyBytes.b8Offset) ∧
        rspOf st.data = frm ∧
        st.data.regs.get64 .rax = 0#64 ∧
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
        SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st.data.dmem
      else
        st.pc = Host.addrOf (k + VerifyBytes.b31Offset) ∧
        rspOf st.data = frm ∧
        FrameSaved m0 st.data.dmem ∧
        SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨_, _, hsigL, hstk, _, hgot, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, _, _⟩ := frame_arith hstk
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  set pk := m0.regs.get64 .rsi
  set sig := m0.regs.get64 .rcx
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  set d := digits md
  have hdL : d.length = 80 := length_digits md
  have hs4L : (sigB.take 4).length = 4 := by simp [hsigL]
  have hOut_in_sb : ∀ p, OutsideB4 frmM8 p → InRange sb verifyBytesStack p := fun p hp => by
    unfold NoWrap at hsbNw hfrmM8Nw
    change InRange sb 3552 p; rw [inRange_iff (by omega)]
    rcases hp with h | h | h
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; omega
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; omega
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; omega
  have hOut_disj : ∀ {o : Nat}, (o < 92 ∨ (104 ≤ o ∧ o < 112) ∨ (128 ≤ o ∧ o < 664) ∨ (1168 ≤ o ∧ o < 2832)) →
      ¬ OutsideB4 frmM8 (frm + BitVec.ofNat 64 o) := fun {o} ho h => by
    unfold NoWrap at hfrmM8Nw
    rw [show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (8 + o) by
      rw [hfrmEq, addr_add]] at h
    rcases h with h | h | h
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega
  have liftDig : ∀ {d1 d2 : DataMem}, SameOutside d1 d2 (OutsideB4 frmM8) →
      BytesAt d1 (frm + 200#64) d → BytesAt d2 (frm + 200#64) d := fun hs hb j hj => by
    have hj80 : j < 80 := hdL ▸ hj
    rw [addr_add, hs _ (hOut_disj (by omega)), ← addr_add]; exact hb j hj
  -- Chain b4a → b4b → b4c → b4d → b4e
  refine Eventually.bind (step_b4a hp hstk hdL hpc0 hrsp0 hdig0 hke0)
    fun stA ⟨hpcA, hrspA, hrcxA, hraxA, hspA, hsameA, hkeA⟩ => ?_
  have hdA := liftDig hsameA hdig0
  refine Eventually.bind (step_b4b hp hstk hdL hpcA hrspA hrcxA hraxA hdA hkeA)
    fun stB ⟨hpcB, hrspB, hraxB, hrcxB, hrdxB, hspB1, hspB0, hsameB, hkeB⟩ => ?_
  have hdB := liftDig hsameB hdA
  refine Eventually.bind (step_b4c hp hstk hdL hpcB hrspB hraxB hrcxB hrdxB hdB hkeB)
    fun stC ⟨hpcC, hrspC, hraxC, hrcxC, hrdxC, hspC1, hspC0, hsameC, hkeC⟩ => ?_
  have hdC := liftDig hsameC hdB
  refine Eventually.bind (step_b4d hp hstk hdL hpcC hrspC hraxC hrcxC hrdxC hdC hkeC)
    fun stD ⟨hpcD, hrspD, hrcxD, hraxD, hrdxD, hspD1, hspD0, hsameD, hkeD⟩ => ?_
  have hdD := liftDig hsameD hdC
  have hsameD_0 : SameOutside st0.data.dmem stD.data.dmem (OutsideB4 frmM8) := fun p hp' => by
    rw [hsameD p hp', hsameC p hp', hsameB p hp', hsameA p hp']
  have hsig4_D : BytesAt stD.data.dmem (frm + 88#64) (sigB.take 4) := fun j hj => by
    have hj4 : j < 4 := hs4L ▸ hj
    rw [addr_add, hsameD_0 _ (hOut_disj (by omega)), ← addr_add]; exact hsig4_0 j hj
  refine Eventually.bind (step_b4e hp hstk hdL hs4L hpcD hrspD hrcxD hraxD hrdxD hdD hsig4_D hkeD)
    fun stE ⟨hpcE, hrspE, hrevE, hspE1, hspE0, hregsE, hsameE, hkeE⟩ => ?_
  have hsameE_0 : SameOutside st0.data.dmem stE.data.dmem (OutsideB4 frmM8) := fun p hp' => by
    rw [hsameE p hp', hsameD_0 p hp']
  have hsameE_sb : SameOutside m0.dmem stE.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsameE_0 p (fun h => hp' (hOut_in_sb p h)), hsame0 p hp']
  have hfsE : FrameSaved m0 stE.data.dmem :=
    lift_frameSaved hsameE_0 (fun o ho j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hOut_disj (by omega)) hfs0
  by_cases h160 : (d.map UInt8.toNat).sum = 160
  · simp only [h160, ↓reduceIte] at hpcE ⊢
    have hspE : ∀ i < 66, stE.data.dmem.get? (frmM8 + BitVec.ofNat 64 (8 + spillOff i)) = some (d.getD i 0) := by
      intro i hi
      by_cases h62 : i < 62
      · rw [hspE0 i h62]
        by_cases h52 : i < 52
        · rw [hspD0 i h52]
          by_cases h32 : i < 32
          · rw [hspC0 i h32]
            by_cases h16 : i < 16
            · rw [hspB0 i h16]; exact hspA i h16
            · exact hspB1 i (by omega) h32
          · exact hspC1 i (by omega) h52
        · exact hspD1 i (by omega) h62
      · exact hspE1 i (by omega) hi
    refine Eventually.bind (step_b5abc hp hstk hpcE hrspE hspE hkeE)
      fun st3 ⟨hpc3, hrsp3, hreg3, hdig66, hsame3_E, hke3⟩ => ?_
    change SameOutside stE.data.dmem st3.data.dmem (InRange (frmM8 + 16#64) 66) at hsame3_E
    -- Now run `b5d`
    have hnwMs : NoWrap (gotAddr "memset") 8 := (hgot.1 "memset" (by simp)).2.1
    have hapMs : Apart (gotAddr "memset") 8 sb (verifyBytesStack + 8) := (hgot.1 "memset" (by simp)).2.2.1
    have hapFmMs : Apart frmM8 2840 (gotAddr "memset") 8 := by
      unfold Apart at hapMs ⊢
      change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hapMs; omega
    have hsame3_sb : SameOutside m0.dmem st3.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame3_E p (fun h => hp' (by
            unfold NoWrap at hsbNw hfrmM8Nw
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsameE_sb p hp']
    have hgotMs_3 : ∀ j < 8, st3.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j) =
        some (byteOf (Labels.label "memset").toBitVec j) := fun j hj => by
      rw [hsame3_sb _ (by
        unfold NoWrap at hnwMs hsbNw; unfold Apart at hapMs
        change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memset").toNat at hapMs
        change ¬ InRange sb 3552 (gotAddr "memset" + BitVec.ofNat 64 j)
        rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
      exact GotAt.byte hgot (l := "memset") (by simp) hj
    let envD := Env.ofMachine st3.data [(frmM8, 2840), (gotAddr "memset", 8)]
    have hwfD : envD.WF := Env.wf_of
      ⟨⟨fun j hj => hke3 _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
       ⟨fun j hj => by change (st3.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 j)).isSome = true; rw [hgotMs_3 j hj]; rfl, hnwMs⟩, trivial⟩
      (List.pairwise_pair.mpr hapFmMs)
    have hmD : Match envD sB5d st3.data := by
      have hm0 := match_ofMachine (m := st3.data) (regions := [(frmM8, 2840), (gotAddr "memset", 8)])
        (vars := fun _ => 0) (ret := 0#64) (sregions := [2840, 8]) (known := [(.rsp, .ptr 0 8)])
        (labels := []) (bounds := []) (aliases := [(.gotSlot "memset", 1, 0)])
        ⟨rfl, rfl, trivial⟩ ⟨hrsp3.trans hfrmEq, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
      apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
      intro j hj
      show st3.data.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) =
        some (byteOf (Labels.label "memset").toBitVec j)
      rw [Nat.zero_add]; exact hgotMs_3 j hj
    have h3_unch_frm : ∀ {o : Nat}, (o < 8 ∨ 74 ≤ o) → o < 2832 →
        st3.data.dmem.get? (frm + BitVec.ofNat 64 o) = stE.data.dmem.get? (frm + BitVec.ofNat 64 o) := by
      intro o ho hlt; unfold NoWrap at hfrmM8Nw
      rw [show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (8 + o) by rw [hfrmEq, addr_add]]
      rw [hsame3_E _ (by
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)]
    have hsigW_3 : WordAt st3.data.dmem (frmM8 + 112#64) sig := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [show frmM8 + 112#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (104 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (104 + j) = 112 + j by omega]]
      rw [h3_unch_frm (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hsigW0 j (by simp [hj])
    have hpkW_3 : WordAt st3.data.dmem (frmM8 + 136#64) pk := fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [show frmM8 + 136#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (128 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (128 + j) = 136 + j by omega]]
      rw [h3_unch_frm (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hpkW0 j (by simp [hj])
    have hsig4_3 : BytesAt st3.data.dmem (frmM8 + 96#64) (sigB.take 4) := fun j hj => by
      have hj4 : j < 4 := hs4L ▸ hj
      rw [show frmM8 + 96#64 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (88 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (88 + j) = 96 + j by omega]]
      rw [h3_unch_frm (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hsig4_0 j hj
    have hldSig : envD.load 0 112 8 = sig := load_of_wordAt (env := envD) (r := 0) (off := 112) hsigW_3
    have hldPk  : envD.load 0 136 8 = pk  := load_of_wordAt (env := envD) (r := 0) (off := 136) hpkW_3
    refine exec_at (infix_of b5d_in_code (by decide) hp) vb_b5d hwfD nofun hpc3 hmD
      fun st4 hm4 hpc4 => ?_
    have hsame4_3 : SameOutside st3.data.dmem st4.data.dmem (InRange frmM8 128) :=
      same_region hm4 hwfD (r := 0) (lim := 128) rfl (by decide) (by decide)
    have hno4 : ∀ o < 2840, (o < 82 ∨ (96 ≤ o ∧ o < 112) ∨ 128 ≤ o) →
        st4.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = st3.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) :=
      fun o ho h1 => mem_unch_frm hm4 hwfD (hr0 := rfl) hfrmM8Nw ho (hall := by decide) (hno := fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only <;> omega)
    have h4_eq_E : ∀ o < 2832, (o < 8 ∨ (88 ≤ o ∧ o < 104) ∨ 120 ≤ o) →
        st4.data.dmem.get? (frm + BitVec.ofNat 64 o) = stE.data.dmem.get? (frm + BitVec.ofNat 64 o) := by
      intro o ho h1
      rw [show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (8 + o) by rw [hfrmEq, addr_add]]
      rw [hno4 (8 + o) (by omega) (by omega),
        show frmM8 + BitVec.ofNat 64 (8 + o) = frm + BitVec.ofNat 64 o by rw [hfrmEq, addr_add]]
      exact h3_unch_frm (by omega) ho
    refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun p hp' => hm4.kept hwfD p (hke3 p hp')⟩
    · simp only [PcOk] at hpc4; exact hpc4.trans (hp.label VerifyBytes.label_4_at)
    · exact (hm4.regs .rsp _ rfl).trans hfrmEq.symm
    · rw [hm4.regs .rax _ rfl]; sym_simp
    · rw [hm4.regs .rbx _ rfl]; sym_simp; rw [show envD.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
    · rw [hm4.regs .r15 _ rfl]; sym_simp
    · rw [hm4.regs .r14 _ rfl]; exact hldPk
    · intro j hj; rw [hm4.regs .rbp _ rfl]; sym_simp
      have hld := EthXmss.Model.X64.Sym.byteOf_load (env := envD) (r := 0) (off := 96) (n := 4) (t := j) hj (by decide)
      rw [hld, show envD.base 0 = frmM8 from rfl,
        show frmM8 + BitVec.ofNat 64 (96 + j) = frmM8 + 96#64 + BitVec.ofNat 64 j by rw [addr_add]]
      simp only [envD, Env.ofMachine_mem0, get?_of_bytesAt hsig4_3 (by rw [hs4L]; omega), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
    · have liftW_E : ∀ (o : Nat) {v : BitVec 64}, (o = 192 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
          WordAt stE.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st4.data.dmem (frm + BitVec.ofNat 64 o) v := by
        intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
        rw [addr_add, h4_eq_E (o + j) (by omega) (by omega), ← addr_add]; exact hw j (by simp [hj])
      exact ⟨liftW_E 2776 (by omega) hfsE.1, liftW_E 2784 (by omega) hfsE.2.1, liftW_E 2792 (by omega) hfsE.2.2.1,
        liftW_E 2800 (by omega) hfsE.2.2.2.1, liftW_E 2808 (by omega) hfsE.2.2.2.2.1, liftW_E 2816 (by omega) hfsE.2.2.2.2.2.1,
        fun j hj => by rw [h4_eq_E (2824 + j) (by omega) (by omega)]; exact hfsE.2.2.2.2.2.2.1 j hj,
        liftW_E 192 (by omega) hfsE.2.2.2.2.2.2.2⟩
    · apply bytesAt_of_get?; intro i hi
      have hi80 : i < 80 := hdL ▸ hi
      by_cases h66 : i < 66
      · rw [show frm + 8#64 + BitVec.ofNat 64 i = frmM8 + BitVec.ofNat 64 (16 + i) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (8 + i) = 16 + i by omega]]
        rw [hno4 (16 + i) (by omega) (by omega),
          show frmM8 + BitVec.ofNat 64 (16 + i) = frm + BitVec.ofNat 64 (8 + i) by
            rw [hfrmEq, addr_add, show 8 + (8 + i) = 16 + i by omega]]
        exact hdig66 i h66
      · rw [show frm + 8#64 + BitVec.ofNat 64 i = frmM8 + BitVec.ofNat 64 (16 + i) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (8 + i) = 16 + i by omega]]
        rw [hm4.mem 0 frmM8 2840 rfl (16 + i) (by omega)]
        obtain ⟨hr13, hrbp, hrcx, hrdx, hrsi, hrdi, hr12, hr8, hr9, hr10, hr11, hrbx, hr14, hrax⟩ := hregsE
        have hge : 66 ≤ i := by omega
        interval_cases i <;>
          (rw [show memByte envD _ 0 frmM8 _ = some (byteOf (Sym.eval envD (.un .trunc .W8 (.reg _))) 0) from rfl];
           rw [byteOf0_trunc8_reg]; dsimp only [envD, Env.ofMachine_regs]; rw [hreg3 _ (by decide)];
           first | exact congrArg some hr13 | exact congrArg some hrbp | exact congrArg some hrcx
                 | exact congrArg some hrdx | exact congrArg some hrsi | exact congrArg some hrdi
                 | exact congrArg some hr12 | exact congrArg some hr8  | exact congrArg some hr9
                 | exact congrArg some hr10 | exact congrArg some hr11 | exact congrArg some hrbx
                 | exact congrArg some hr14 | exact congrArg some hrax)
    · intro j hj; have hj4 : j < 4 := hs4L ▸ hj
      rw [addr_add, h4_eq_E (88 + j) (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hsig4_0 j hj
    · intro j hj; have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
      rw [addr_add, h4_eq_E (92 + j) (by omega) (by omega), ← addr_add]; exact hrevE j hj
    · exact wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hm4 (r := 0) (o := 112) rfl (by decide) rfl)
        (by sym_simp; rw [hldSig, BitVec.add_comm]))
    · exact wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hm4 (r := 0) (o := 120) rfl (by decide) rfl)
        (by sym_simp; rw [hldSig]))
    · intro j hj; simp only [List.length_map, List.length_range] at hj
      rw [addr_add, h4_eq_E (128 + j) (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hpkW0 j (by simp [hj])
    · intro j hj; simp only [List.length_map, List.length_range] at hj
      rw [addr_add, h4_eq_E (1168 + j) (by omega) (by omega), hsameE_0 _ (hOut_disj (by omega)), ← addr_add]
      exact hpk20W0 j (by simp [hj])
    · intro p hp'; unfold NoWrap at hsbNw hfrmM8Nw
      rw [hsame4_3 p (fun h => hp' (by
            rw [inRange_iff (by omega)] at h
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
          hsame3_sb p hp']
  · simp only [h160, ↓reduceIte] at hpcE ⊢
    exact .done _ ⟨hpcE, hrspE, hfsE, hsameE_sb, hkeE⟩

end

end EthXmss.Proofs.X64.VerifyBytes

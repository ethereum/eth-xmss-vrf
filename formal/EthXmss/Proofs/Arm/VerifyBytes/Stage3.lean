module

public import EthXmss.Proofs.Arm.VerifyBytes.Stage12

/-!
# Stage 3 of AArch64 `verify_bytes`: 80-digit sum check (`b8a..b8d`) and digit/epoch setup (`b9a..b9c`)
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym
open EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Common
open EthXmss.Proofs.Common.XmssModel

public section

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

private theorem eval_add [Labels] (env : Env) (a b : Sym) :
    Sym.eval env (.bin .add .W64 a b) = Sym.eval env a + Sym.eval env b := by
  simp [Sym.eval, add_w64_eq]

private theorem eval_load1_dig [Labels] {env : Env} {frm : BitVec 64} {d : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768))
    (hd : ∀ i < 80, env.mem0.get? (frm + BitVec.ofNat 64 (2296 + i)) = some (d.getD i 0))
    {off : Nat} (h1 : 2296 ≤ off) (h2 : off < 2376) :
    Sym.eval env (.load 0 off 1) = BitVec.ofNat 64 (d.getD (off - 2296) 0).toNat := by
  have hget := hd (off - 2296) (by omega)
  rw [show 2296 + (off - 2296) = off by omega] at hget
  simp only [Sym.eval, load1_eq env hr0, hget, Option.getD_some]

private theorem dig_of_bytesAt {dmem : DataMem} {frm : BitVec 64} {d : List UInt8}
    (hl : d.length = 80) (hb : BytesAt dmem (frm + 2296#64) d) :
    ∀ i < 80, dmem.get? (frm + BitVec.ofNat 64 (2296 + i)) = some (d.getD i 0) := fun i hi => by
  rw [show frm + BitVec.ofNat 64 (2296 + i) = frm + 2296#64 + BitVec.ofNat 64 i by rw [addr_add]]
  have h := hb i (by omega)
  rw [h]; congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < d.length by omega)]

private theorem byteOf0_ofNat64 (n : Nat) :
    byteOf (BitVec.ofNat 64 n) 0 = UInt8.ofNat n := by
  apply UInt8.toNat.inj; rw [byteOf_mod]; simp [BitVec.toNat_ofNat, UInt8.toNat_ofNat']

private theorem byteOf0_load8 {env : Env} {frm : BitVec 64} {off : Nat}
    (hr0 : env.regions[0]? = some (frm, 2768)) :
    byteOf (env.load 0 off 8) 0 = (env.mem0.get? (frm + BitVec.ofNat 64 off)).getD 0 := by
  unfold Env.load; simp only [Env.base, hr0, Option.map_some, Option.getD_some]
  set f := fun j => (env.mem0.get? (frm + BitVec.ofNat 64 (off + j))).getD 0
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [hrange]
  simp only [List.map_cons, List.map_nil, Int.ofBytes, List.foldr]
  have hf : ∀ k, (f k).toNat < 256 := fun k => (f k).toNat_lt
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  have h4 := hf 4; have h5 := hf 5; have h6 := hf 6; have h7 := hf 7
  apply UInt8.toNat.inj
  rw [byteOf_mod, BitVec.toNat_ofInt]
  have hval : ((((((((0 : Int) * 256 + ↑(f 7).toNat) * 256 + ↑(f 6).toNat) * 256 + ↑(f 5).toNat) * 256 +
      ↑(f 4).toNat) * 256 + ↑(f 3).toNat) * 256 + ↑(f 2).toNat) * 256 + ↑(f 1).toNat) * 256 + ↑(f 0).toNat =
      ↑((((((((f 7).toNat * 256 + (f 6).toNat) * 256 + (f 5).toNat) * 256 + (f 4).toNat) * 256 +
        (f 3).toNat) * 256 + (f 2).toNat) * 256 + (f 1).toNat) * 256 + (f 0).toNat) := by omega
  rw [hval, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  simp only [Nat.reduceMul, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  have hmod : ((((((((f 7).toNat * 256 + (f 6).toNat) * 256 + (f 5).toNat) * 256 + (f 4).toNat) * 256 +
      (f 3).toNat) * 256 + (f 2).toNat) * 256 + (f 1).toNat) * 256 + (f 0).toNat) % 256 = (f 0).toNat := by omega
  rw [hmod, Nat.mod_eq_of_lt h0]
  simp only [f, Nat.add_zero]

private theorem revW32_load4_byte {env : Env} {frm : BitVec 64} {bs : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768))
    (hl : bs.length = 4) (hb : BytesAt env.mem0 (frm + 468#64) bs) :
    UnOp.apply .rev .W32 (env.load 0 468 4) =
      BitVec.ofNat 64 ((bs.getD 0 0).toNat * 16777216 + (bs.getD 1 0).toNat * 65536 +
        (bs.getD 2 0).toNat * 256 + (bs.getD 3 0).toNat) := by
  have hbytes : ∀ j < 4, env.mem0.get? (frm + BitVec.ofNat 64 (468 + j)) = some (bs.getD j 0) := fun j hj => by
    rw [show frm + BitVec.ofNat 64 (468 + j) = frm + 468#64 + BitVec.ofNat 64 j by rw [addr_add]]
    rw [hb j (by omega)]; congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < bs.length by omega)]
  have hld := load4_of_bytesAt hr0 hbytes
  set b0 := bs.getD 0 0; set b1 := bs.getD 1 0; set b2 := bs.getD 2 0; set b3 := bs.getD 3 0
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hldN : env.load 0 468 4 =
      BitVec.ofNat 64 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) := by
    rw [hld]
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr4]; simp only [List.map_cons, List.map_nil, Int.ofBytes, List.foldr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hval : ((((0 : Int) * 256 + ↑(bs.getD 3 0).toNat) * 256 + ↑(bs.getD 2 0).toNat) * 256 +
        ↑(bs.getD 1 0).toNat) * 256 + ↑(bs.getD 0 0).toNat =
        ↑(b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) := by
      dsimp only [b0, b1, b2, b3]; omega
    rw [hval, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  have hp4 : pack4 b0 b1 b2 b3 =
      BitVec.ofNat 64 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) := by
    have hpLt : (pack4 b0 b1 b2 b3).toNat < 2 ^ 32 := by
      unfold pack4; simp only [BinOp.apply, ext, BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hlt : ∀ (x : BitVec 32), x.toNat % 2 ^ 64 < 2 ^ 32 := fun x => by
        have := x.isLt; rw [Nat.mod_eq_of_lt (by omega)]; exact this
      exact hlt _
    have hbp := byteOf_pack4 b0 b1 b2 b3
    have h0 := congrArg UInt8.toNat hbp.1; have h1 := congrArg UInt8.toNat hbp.2.1
    have h2 := congrArg UInt8.toNat hbp.2.2.1; have h3 := congrArg UInt8.toNat hbp.2.2.2
    simp only [byteOf_mod, UInt8.toNat_ofNat', Nat.reduceMul, Nat.reducePow, Nat.div_one] at h0 h1 h2 h3
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hldN, ← hp4, revW32_pack4]

/-- Frame-relative offset of the 8-byte spill slot for each of the 53 digits spilled in `b8a..b8c`. -/
def spillOff (i : Nat) : Nat :=
  match i with
  | 0 => 400 | 1 => 392 | 2 => 432 | 3 => 424 | 4 => 416 | 5 => 408 | 6 => 384 | 7 => 376
  | 8 => 368 | 9 => 360 | 10 => 352 | 11 => 344 | 12 => 336 | 13 => 328 | 14 => 320 | 15 => 312
  | 16 => 304 | 17 => 296 | 18 => 288 | 19 => 280 | 20 => 272 | 21 => 264
  | 22 => 256 | 23 => 248 | 24 => 240 | 25 => 232
  | 26 => 224 | 27 => 216 | 28 => 128 | 29 => 208 | 30 => 200 | 31 => 192 | 32 => 184 | 33 => 176
  | 34 => 152 | 35 => 120 | 36 => 88 | 37 => 168 | 38 => 160 | 39 => 144 | 40 => 136 | 41 => 112
  | 42 => 80 | 43 => 72 | 46 => 104 | 47 => 96 | 48 => 64 | 49 => 56 | 50 => 48 | 51 => 40
  | 52 => 32 | 56 => 24 | 57 => 16
  | _ => 0

/-- Whether digit `i` is spilled to the stack in `b8a..b8c` (the other 27 stay in registers). -/
def isSpilled (i : Nat) : Bool :=
  i < 44 || (46 ≤ i && i ≤ 52) || i = 56 || i = 57

/-- Helper: `SameOutside` for any `sFrm` block writing only inside `[frm + lo .. frm + hi)`. -/
private theorem same_frm_range [Labels] {env : Env} {S : SState} {m : MachineData}
    {frm : BitVec 64} {lo hi : Nat} (hm : Match env S m) (hwf : env.WF)
    (hr0 : env.regions[0]? = some (frm, 2768)) (hnw : NoWrap frm 2768) (hhi : hi ≤ 2768)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) :
    SameOutside env.mem0 m.dmem (InRange (frm + BitVec.ofNat 64 lo) (hi - lo)) := fun p hp => by
  have hnw' : frm.toNat + 2768 ≤ 2 ^ 64 := hnw
  by_cases hIn : InRange frm 2768 p
  · rw [inRange_iff hnw] at hIn
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
      ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
    have hmiss : j < lo ∨ hi ≤ j := by
      by_contra hc; push Not at hc
      exact hp (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
        add_toNat (by omega), add_toNat (by omega)]; omega)
    refine mem_of_miss hm hr0 hj ?_
    clear hp hIn; generalize S.mem = ws at hall ⊢
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hw := hall w (List.mem_cons_self ..)
      rw [findWrite_cons_ne (by omega)]
      exact ih (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
  · exact same_region hm hwf (r := 0) hr0 (fun w hw => ⟨(hall w hw).1, by have := (hall w hw).2.2; omega⟩) p hIn

/-- Helper: frame byte `o < 2768` is unchanged when all writes in `S.mem` avoid `o`. -/
private theorem mem_unch_off [Labels] {env : Env} {S : SState} {m : MachineData}
    {frm : BitVec 64} {o : Nat} (hm : Match env S m) (hr0 : env.regions[0]? = some (frm, 2768))
    (ho : o < 2768) (hmiss : ∀ w ∈ S.mem, w.r ≠ 0 ∨ o < w.off ∨ w.off + w.n ≤ o) :
    m.dmem.get? (frm + BitVec.ofNat 64 o) = env.mem0.get? (frm + BitVec.ofNat 64 o) := by
  refine mem_of_miss hm hr0 ho ?_
  generalize S.mem = ws at hmiss ⊢
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [findWrite_cons_ne (hmiss w (List.mem_cons_self ..))]
    exact ih (fun w' hw' => hmiss w' (List.mem_cons_of_mem _ hw'))

variable [Host] {k : Nat}

private theorem step_b8a (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b8Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2296#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 48)) ∧
      st1.data.regs.SP.toBitVec = frm ∧
      st1.data.regs.X20 = st.data.regs.X20 ∧
      st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 0 11) ∧
      st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (sumSlice d 11 16) ∧
      st1.data.regs.X11.toBitVec = BitVec.ofNat 64 (sumSlice d 16 19) ∧
      (st1.data.regs.X0.toBitVec = BitVec.ofNat 64 (d.getD 19 0).toNat ∧
       st1.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 23 0).toNat ∧
       st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 16 0).toNat ∧
       st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 20 0).toNat ∧
       st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 21 0).toNat ∧
       st1.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 22 0).toNat ∧
       st1.data.regs.X17.toBitVec = BitVec.ofNat 64 (d.getD 17 0).toNat ∧
       st1.data.regs.X18.toBitVec = BitVec.ofNat 64 (d.getD 18 0).toNat) ∧
      (∀ i < 16, st1.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0)) ∧
      SameOutside st.data.dmem st1.data.dmem (InRange (frm + 312#64) 128) ∧
      Kept m0.dmem st1.data.dmem) st := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2768)]
  have hwf : env.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hdm := dig_of_bytesAt hdL hd
  have hL : ∀ off, 2296 ≤ off → off < 2376 →
      Sym.eval env (.load 0 off 1) = BitVec.ofNat 64 (d.getD (off - 2296) 0).toNat :=
    fun _ h1 h2 => eval_load1_dig rfl hdm h1 h2
  refine exec_at (infix_of b8a_in_code (by decide) hp) vb_b8a hwf hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact hm1.sp.trans (BitVec.add_zero _)
  · exact Match.reg_eq (r := .X20) hm hm1 rfl rfl
  · change (st1.data.regs.getXReg .X8).toBitVec = _; rw [hm1.regs .X8 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (11 - 0) = [0,1,2,3,4,5,6,7,8,9,10] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · change (st1.data.regs.getXReg .X9).toBitVec = _; rw [hm1.regs .X9 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (16 - 11) = [0,1,2,3,4] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · change (st1.data.regs.getXReg .X11).toBitVec = _; rw [hm1.regs .X11 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (19 - 16) = [0,1,2] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (st1.data.regs.getXReg .X0).toBitVec = _; rw [hm1.regs .X0 _ rfl]; exact hL 2315 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X1).toBitVec = _; rw [hm1.regs .X1 _ rfl]; exact hL 2319 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X12).toBitVec = _; rw [hm1.regs .X12 _ rfl]; exact hL 2312 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X13).toBitVec = _; rw [hm1.regs .X13 _ rfl]; exact hL 2316 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X15).toBitVec = _; rw [hm1.regs .X15 _ rfl]; exact hL 2317 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X16).toBitVec = _; rw [hm1.regs .X16 _ rfl]; exact hL 2318 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X17).toBitVec = _; rw [hm1.regs .X17 _ rfl]; exact hL 2313 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X18).toBitVec = _; rw [hm1.regs .X18 _ rfl]; exact hL 2314 (by decide) (by decide)
  · intro i hi
    interval_cases i <;>
      (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
       rw [hL _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · exact same_frm_range (lo := 312) (hi := 440) hm1 hwf rfl hfrmNw (by decide) (by decide)

private theorem step_b8b (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 48)))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 0 11))
    (hx9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 (sumSlice d 11 16))
    (hx11 : st.data.regs.X11.toBitVec = BitVec.ofNat 64 (sumSlice d 16 19))
    (hregs : st.data.regs.X0.toBitVec = BitVec.ofNat 64 (d.getD 19 0).toNat ∧
             st.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 23 0).toNat ∧
             st.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 16 0).toNat ∧
             st.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 20 0).toNat ∧
             st.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 21 0).toNat ∧
             st.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 22 0).toNat ∧
             st.data.regs.X17.toBitVec = BitVec.ofNat 64 (d.getD 17 0).toNat ∧
             st.data.regs.X18.toBitVec = BitVec.ofNat 64 (d.getD 18 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2296#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 96)) ∧
      st1.data.regs.SP.toBitVec = frm ∧
      st1.data.regs.X20 = st.data.regs.X20 ∧
      st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 0 29) ∧
      st1.data.regs.X10.toBitVec = BitVec.ofNat 64 (sumSlice d 29 35) ∧
      st1.data.regs.X11.toBitVec = BitVec.ofNat 64 (sumSlice d 37 40) ∧
      (st1.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 23 0).toNat ∧
       st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (d.getD 24 0).toNat ∧
       st1.data.regs.X3.toBitVec = BitVec.ofNat 64 (d.getD 25 0).toNat ∧
       st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 41 0).toNat ∧
       st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 36 0).toNat ∧
       st1.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 40 0).toNat ∧
       st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 35 0).toNat ∧
       st1.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 22 0).toNat) ∧
      (∀ i, ((16 ≤ i ∧ i < 22) ∨ (26 ≤ i ∧ i < 35) ∨ (37 ≤ i ∧ i < 41)) →
        st1.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0)) ∧
      SameOutside st.data.dmem st1.data.dmem (InRange (frm + 128#64) 184) ∧
      Kept m0.dmem st1.data.dmem) st := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  obtain ⟨hx0, hx1, hx12, hx13, hx15, hx16, hx17, hx18⟩ := hregs
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2768)]
  have hwf : env.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hdm := dig_of_bytesAt hdL hd
  have hL : ∀ off, 2296 ≤ off → off < 2376 →
      Sym.eval env (.load 0 off 1) = BitVec.ofNat 64 (d.getD (off - 2296) 0).toNat :=
    fun _ h1 h2 => eval_load1_dig rfl hdm h1 h2
  refine exec_at (infix_of b8b_in_code (by decide) hp) vb_b8b hwf hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact hm1.sp.trans (BitVec.add_zero _)
  · exact Match.reg_eq (r := .X20) hm hm1 rfl rfl
  · change (st1.data.regs.getXReg .X8).toBitVec = _; rw [hm1.regs .X8 _ rfl]
    simp (discharger := decide) only [eval_add, hL,
      show Sym.eval env (.reg .X8) = BitVec.ofNat 64 (sumSlice d 0 11) from hx8,
      show Sym.eval env (.reg .X9) = BitVec.ofNat 64 (sumSlice d 11 16) from hx9,
      show Sym.eval env (.reg .X11) = BitVec.ofNat 64 (sumSlice d 16 19) from hx11,
      show Sym.eval env (.reg .X0) = BitVec.ofNat 64 (d.getD 19 0).toNat from hx0,
      show Sym.eval env (.reg .X1) = BitVec.ofNat 64 (d.getD 23 0).toNat from hx1,
      show Sym.eval env (.reg .X13) = BitVec.ofNat 64 (d.getD 20 0).toNat from hx13,
      show Sym.eval env (.reg .X15) = BitVec.ofNat 64 (d.getD 21 0).toNat from hx15,
      show Sym.eval env (.reg .X16) = BitVec.ofNat 64 (d.getD 22 0).toNat from hx16,
      ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    rw [sumSlice_split d (a := 0) (b := 19) (c := 29) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 16) (c := 19) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 11) (c := 16) (by decide) (by decide),
      show sumSlice d 19 29 = (d.getD 19 0).toNat + (d.getD 20 0).toNat + (d.getD 21 0).toNat +
        (d.getD 22 0).toNat + (d.getD 23 0).toNat + (d.getD 24 0).toNat + (d.getD 25 0).toNat +
        (d.getD 26 0).toNat + (d.getD 27 0).toNat + (d.getD 28 0).toNat by
        simp only [sumSlice, show List.range (29 - 19) = [0,1,2,3,4,5,6,7,8,9] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
    generalize sumSlice d 0 11 = s0; generalize sumSlice d 11 16 = s1; generalize sumSlice d 16 19 = s2; ac_rfl
  · change (st1.data.regs.getXReg .X10).toBitVec = _; rw [hm1.regs .X10 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (35 - 29) = [0,1,2,3,4,5] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · change (st1.data.regs.getXReg .X11).toBitVec = _; rw [hm1.regs .X11 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (40 - 37) = [0,1,2] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X1) hm hm1 rfl rfl)).trans hx1
    · change (st1.data.regs.getXReg .X2).toBitVec = _; rw [hm1.regs .X2 _ rfl]; exact hL 2320 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X3).toBitVec = _; rw [hm1.regs .X3 _ rfl]; exact hL 2321 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X12).toBitVec = _; rw [hm1.regs .X12 _ rfl]; exact hL 2337 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X13).toBitVec = _; rw [hm1.regs .X13 _ rfl]; exact hL 2332 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X14).toBitVec = _; rw [hm1.regs .X14 _ rfl]; exact hL 2336 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X15).toBitVec = _; rw [hm1.regs .X15 _ rfl]; exact hL 2331 (by decide) (by decide)
    · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X16) hm hm1 rfl rfl)).trans hx16
  · intro i hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         first | (change some (byteOf st.data.regs.X12.toBitVec 0) = _; rw [hx12])
               | (change some (byteOf st.data.regs.X17.toBitVec 0) = _; rw [hx17])
               | (change some (byteOf st.data.regs.X18.toBitVec 0) = _; rw [hx18])
               | (change some (byteOf st.data.regs.X0.toBitVec 0) = _; rw [hx0])
               | (change some (byteOf st.data.regs.X13.toBitVec 0) = _; rw [hx13])
               | (change some (byteOf st.data.regs.X15.toBitVec 0) = _; rw [hx15]);
         rw [byteOf0_ofNat64, UInt8.ofNat_toNat])
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         rw [hL _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         rw [hL _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · exact same_frm_range (lo := 128) (hi := 312) hm1 hwf rfl hfrmNw (by decide) (by decide)

private theorem step_b8c (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 96)))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 0 29))
    (hx10 : st.data.regs.X10.toBitVec = BitVec.ofNat 64 (sumSlice d 29 35))
    (hx11 : st.data.regs.X11.toBitVec = BitVec.ofNat 64 (sumSlice d 37 40))
    (hregs : st.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 23 0).toNat ∧
             st.data.regs.X2.toBitVec = BitVec.ofNat 64 (d.getD 24 0).toNat ∧
             st.data.regs.X3.toBitVec = BitVec.ofNat 64 (d.getD 25 0).toNat ∧
             st.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 41 0).toNat ∧
             st.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 36 0).toNat ∧
             st.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 40 0).toNat ∧
             st.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 35 0).toNat ∧
             st.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 22 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2296#64) d)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 144)) ∧
      st1.data.regs.SP.toBitVec = frm ∧
      st1.data.regs.X20 = st.data.regs.X20 ∧
      st1.data.regs.X3.toBitVec = BitVec.ofNat 64 (sumSlice d 0 46) ∧
      st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 46 55) ∧
      st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (sumSlice d 56 59) ∧
      (st1.data.regs.X10.toBitVec = BitVec.ofNat 64 (d.getD 53 0).toNat ∧
       st1.data.regs.X11.toBitVec = BitVec.ofNat 64 (d.getD 45 0).toNat ∧
       st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 58 0).toNat ∧
       st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 59 0).toNat ∧
       st1.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 54 0).toNat ∧
       st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 55 0).toNat ∧
       st1.data.regs.X30.toBitVec = BitVec.ofNat 64 (d.getD 44 0).toNat) ∧
      (∀ i, ((22 ≤ i ∧ i < 26) ∨ (35 ≤ i ∧ i < 37) ∨ (41 ≤ i ∧ i < 44) ∨
             (46 ≤ i ∧ i < 53) ∨ (56 ≤ i ∧ i < 58)) →
        st1.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0)) ∧
      (∀ i, ((i < 22) ∨ (26 ≤ i ∧ i < 35) ∨ (37 ≤ i ∧ i < 41)) →
        st1.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) =
          st.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i))) ∧
      SameOutside st.data.dmem st1.data.dmem (InRange (frm + 16#64) 248) ∧
      Kept m0.dmem st1.data.dmem) st := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  obtain ⟨hx1, hx2, hx3, hx12, hx13, hx14, hx15, hx16⟩ := hregs
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2768)]
  have hwf : env.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hdm := dig_of_bytesAt hdL hd
  have hL : ∀ off, 2296 ≤ off → off < 2376 →
      Sym.eval env (.load 0 off 1) = BitVec.ofNat 64 (d.getD (off - 2296) 0).toNat :=
    fun _ h1 h2 => eval_load1_dig rfl hdm h1 h2
  refine exec_at (infix_of b8c_in_code (by decide) hp) vb_b8c hwf hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact hm1.sp.trans (BitVec.add_zero _)
  · exact Match.reg_eq (r := .X20) hm hm1 rfl rfl
  · change (st1.data.regs.getXReg .X3).toBitVec = _; rw [hm1.regs .X3 _ rfl]
    simp (discharger := decide) only [eval_add, hL,
      show Sym.eval env (.reg .X8) = BitVec.ofNat 64 (sumSlice d 0 29) from hx8,
      show Sym.eval env (.reg .X10) = BitVec.ofNat 64 (sumSlice d 29 35) from hx10,
      show Sym.eval env (.reg .X11) = BitVec.ofNat 64 (sumSlice d 37 40) from hx11,
      show Sym.eval env (.reg .X12) = BitVec.ofNat 64 (d.getD 41 0).toNat from hx12,
      show Sym.eval env (.reg .X13) = BitVec.ofNat 64 (d.getD 36 0).toNat from hx13,
      show Sym.eval env (.reg .X14) = BitVec.ofNat 64 (d.getD 40 0).toNat from hx14,
      show Sym.eval env (.reg .X15) = BitVec.ofNat 64 (d.getD 35 0).toNat from hx15,
      ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    rw [sumSlice_split d (a := 0) (b := 40) (c := 46) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 37) (c := 40) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 35) (c := 37) (by decide) (by decide),
      sumSlice_split d (a := 0) (b := 29) (c := 35) (by decide) (by decide),
      show sumSlice d 35 37 = (d.getD 35 0).toNat + (d.getD 36 0).toNat by
        simp only [sumSlice, show List.range (37 - 35) = [0,1] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero],
      show sumSlice d 40 46 = (d.getD 40 0).toNat + (d.getD 41 0).toNat + (d.getD 42 0).toNat +
        (d.getD 43 0).toNat + (d.getD 44 0).toNat + (d.getD 45 0).toNat by
        simp only [sumSlice, show List.range (46 - 40) = [0,1,2,3,4,5] from rfl,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
    generalize sumSlice d 0 29 = s0; generalize sumSlice d 29 35 = s1; generalize sumSlice d 37 40 = s2; ac_rfl
  · change (st1.data.regs.getXReg .X8).toBitVec = _; rw [hm1.regs .X8 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (55 - 46) = [0,1,2,3,4,5,6,7,8] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · change (st1.data.regs.getXReg .X9).toBitVec = _; rw [hm1.regs .X9 _ rfl]
    simp (discharger := decide) only [eval_add, hL, ← BitVec.ofNat_add, Nat.reduceSub]
    apply congrArg (BitVec.ofNat 64)
    simp only [sumSlice, show List.range (59 - 56) = [0,1,2] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (st1.data.regs.getXReg .X10).toBitVec = _; rw [hm1.regs .X10 _ rfl]; exact hL 2349 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X11).toBitVec = _; rw [hm1.regs .X11 _ rfl]; exact hL 2341 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X12).toBitVec = _; rw [hm1.regs .X12 _ rfl]; exact hL 2354 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X13).toBitVec = _; rw [hm1.regs .X13 _ rfl]; exact hL 2355 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X14).toBitVec = _; rw [hm1.regs .X14 _ rfl]; exact hL 2350 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X15).toBitVec = _; rw [hm1.regs .X15 _ rfl]; exact hL 2351 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X30).toBitVec = _; rw [hm1.regs .X30 _ rfl]; exact hL 2340 (by decide) (by decide)
  · intro i hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         first | (change some (byteOf st.data.regs.X16.toBitVec 0) = _; rw [hx16])
               | (change some (byteOf st.data.regs.X1.toBitVec 0) = _; rw [hx1])
               | (change some (byteOf st.data.regs.X2.toBitVec 0) = _; rw [hx2])
               | (change some (byteOf st.data.regs.X3.toBitVec 0) = _; rw [hx3]);
         rw [byteOf0_ofNat64, UInt8.ofNat_toNat])
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         first | (change some (byteOf st.data.regs.X15.toBitVec 0) = _; rw [hx15])
               | (change some (byteOf st.data.regs.X13.toBitVec 0) = _; rw [hx13]);
         rw [byteOf0_ofNat64, UInt8.ofNat_toNat])
    · interval_cases i
      · dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X12.toBitVec 0) = _; rw [hx12, byteOf0_ofNat64, UInt8.ofNat_toNat]
      · dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)]
        rw [hL 2338 (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat]
      · dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)]
        rw [hL 2339 (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat]
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         rw [hL _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
    · interval_cases i <;>
        (dsimp only [spillOff]; rw [mem_of_hit hm1 (r := 0) (t := 0) rfl (by decide) (by solve_fw_hit)];
         rw [hL _ (by decide) (by decide), byteOf0_ofNat64, UInt8.ofNat_toNat])
  · intro i hi
    have hdisj : 128 ≤ spillOff i ∧ (spillOff i < 232 ∨ 264 ≤ spillOff i) ∧ spillOff i < 2768 := by
      rcases hi with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> interval_cases i <;> decide
    exact mem_unch_off hm1 rfl hdisj.2.2 (fun w hw => by
      have hw' : w.r = 0 ∧ ((16 ≤ w.off ∧ w.off + w.n ≤ 128) ∨ (232 ≤ w.off ∧ w.off + w.n ≤ 264)) := by
        revert w hw; decide
      omega)
  · exact same_frm_range (lo := 16) (hi := 264) hm1 hwf rfl hfrmNw (by decide) (by decide)

private theorem step_b8d (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d sig4 : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80) (hs4L : sig4.length = 4)
    (hpc : st.pc = Host.addrOf (k + (VerifyBytes.b8Offset + 144)))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx3 : st.data.regs.X3.toBitVec = BitVec.ofNat 64 (sumSlice d 0 46))
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (sumSlice d 46 55))
    (hx9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 (sumSlice d 56 59))
    (hregs : st.data.regs.X10.toBitVec = BitVec.ofNat 64 (d.getD 53 0).toNat ∧
             st.data.regs.X11.toBitVec = BitVec.ofNat 64 (d.getD 45 0).toNat ∧
             st.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 58 0).toNat ∧
             st.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 59 0).toNat ∧
             st.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 54 0).toNat ∧
             st.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 55 0).toNat ∧
             st.data.regs.X30.toBitVec = BitVec.ofNat 64 (d.getD 44 0).toNat)
    (hd : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2296#64) d)
    (hs4 : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) sig4)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = (if (d.map UInt8.toNat).sum = 160
        then Host.addrOf (k + VerifyBytes.b9Offset)
        else Host.addrOf (k + VerifyBytes.b46Offset)) ∧
      st1.data.regs.SP.toBitVec = frm ∧
      st1.data.regs.X20 = st.data.regs.X20 ∧
      st1.data.regs.X23.toBitVec = BitVec.ofNat 64
        ((sig4.getD 0 0).toNat * 16777216 + (sig4.getD 1 0).toNat * 65536 +
          (sig4.getD 2 0).toNat * 256 + (sig4.getD 3 0).toNat) ∧
      (st1.data.regs.X10.toBitVec = BitVec.ofNat 64 (d.getD 53 0).toNat ∧
       st1.data.regs.X11.toBitVec = BitVec.ofNat 64 (d.getD 45 0).toNat ∧
       st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 58 0).toNat ∧
       st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 59 0).toNat ∧
       st1.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 54 0).toNat ∧
       st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 55 0).toNat ∧
       st1.data.regs.X30.toBitVec = BitVec.ofNat 64 (d.getD 44 0).toNat) ∧
      (st1.data.regs.X0.toBitVec = BitVec.ofNat 64 (d.getD 70 0).toNat ∧
       st1.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 61 0).toNat ∧
       st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (d.getD 62 0).toNat ∧
       st1.data.regs.X3.toBitVec = BitVec.ofNat 64 (d.getD 79 0).toNat ∧
       st1.data.regs.X4.toBitVec = BitVec.ofNat 64 (d.getD 71 0).toNat ∧
       st1.data.regs.X5.toBitVec = BitVec.ofNat 64 (d.getD 72 0).toNat ∧
       st1.data.regs.X6.toBitVec = BitVec.ofNat 64 (d.getD 73 0).toNat ∧
       st1.data.regs.X7.toBitVec = BitVec.ofNat 64 (d.getD 74 0).toNat ∧
       st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (d.getD 65 0).toNat ∧
       st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (d.getD 66 0).toNat ∧
       st1.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 67 0).toNat ∧
       st1.data.regs.X17.toBitVec = BitVec.ofNat 64 (d.getD 68 0).toNat ∧
       st1.data.regs.X18.toBitVec = BitVec.ofNat 64 (d.getD 69 0).toNat ∧
       st1.data.regs.X19.toBitVec = BitVec.ofNat 64 (d.getD 75 0).toNat ∧
       st1.data.regs.X21.toBitVec = BitVec.ofNat 64 (d.getD 60 0).toNat ∧
       st1.data.regs.X22.toBitVec = BitVec.ofNat 64 (d.getD 63 0).toNat ∧
       st1.data.regs.X26.toBitVec = BitVec.ofNat 64 (d.getD 76 0).toNat ∧
       st1.data.regs.X27.toBitVec = BitVec.ofNat 64 (d.getD 77 0).toNat ∧
       st1.data.regs.X28.toBitVec = BitVec.ofNat 64 (d.getD 64 0).toNat ∧
       st1.data.regs.X29.toBitVec = BitVec.ofNat 64 (d.getD 78 0).toNat) ∧
      st1.data.dmem = st.data.dmem ∧
      Kept m0.dmem st1.data.dmem) st := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  obtain ⟨hx10, hx11, hx12, hx13, hx14, hx15, hx30⟩ := hregs
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2768)]
  have hwf : env.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hdm := dig_of_bytesAt hdL hd
  have hL : ∀ off, 2296 ≤ off → off < 2376 →
      Sym.eval env (.load 0 off 1) = BitVec.ofNat 64 (d.getD (off - 2296) 0).toNat :=
    fun _ h1 h2 => eval_load1_dig rfl hdm h1 h2
  refine exec_at (infix_of b8d_in_code (by decide) hp) vb_b8d hwf hpc hm
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwf p (hke p hp')⟩
  · -- Evaluate branch condition `!(sum80 == 160)` -> `.LVerifyBytes_12` (`b46Offset`) else `b9Offset`
    simp only [PcOk, SBool.eval] at hpc1
    have hsum80 : Sym.eval env
        (.bin .add .W64
          (.bin .add .W64
            (.bin .add .W64
              (.bin .add .W64 (.reg .X3) (.bin .add .W64 (.reg .X8) (.reg .X15)))
              (.bin .add .W64
                (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64
                  (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.reg .X9) (.reg .X13))
                    (.load 0 2356 1)) (.load 0 2357 1)) (.load 0 2358 1)) (.load 0 2359 1))
                  (.load 0 2360 1)) (.load 0 2361 1)) (.load 0 2362 1)))
            (.bin .add .W64
              (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64
                (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64
                  (.bin .add .W64 (.bin .add .W64 (.load 0 2363 1) (.load 0 2364 1))
                    (.load 0 2365 1)) (.load 0 2366 1)) (.load 0 2367 1)) (.load 0 2368 1))
                  (.load 0 2369 1)) (.load 0 2370 1)) (.load 0 2371 1)) (.load 0 2372 1))
                (.load 0 2373 1)) (.load 0 2374 1)))
          (.load 0 2375 1)) = BitVec.ofNat 64 (d.map UInt8.toNat).sum := by
      simp (discharger := decide) only [eval_add, hL,
        show Sym.eval env (.reg .X3) = BitVec.ofNat 64 (sumSlice d 0 46) from hx3,
        show Sym.eval env (.reg .X8) = BitVec.ofNat 64 (sumSlice d 46 55) from hx8,
        show Sym.eval env (.reg .X9) = BitVec.ofNat 64 (sumSlice d 56 59) from hx9,
        show Sym.eval env (.reg .X13) = BitVec.ofNat 64 (d.getD 59 0).toNat from hx13,
        show Sym.eval env (.reg .X15) = BitVec.ofNat 64 (d.getD 55 0).toNat from hx15,
        ← BitVec.ofNat_add, Nat.reduceSub]
      rw [← sumSlice_eq_sum hdL]
      apply congrArg (BitVec.ofNat 64)
      rw [sumSlice_split d (a := 0) (b := 59) (c := 80) (by decide) (by decide),
        sumSlice_split d (a := 0) (b := 56) (c := 59) (by decide) (by decide),
        sumSlice_split d (a := 0) (b := 55) (c := 56) (by decide) (by decide),
        sumSlice_split d (a := 0) (b := 46) (c := 55) (by decide) (by decide),
        show sumSlice d 55 56 = (d.getD 55 0).toNat by
          simp only [sumSlice, show List.range (56 - 55) = [0] from rfl,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero],
        show sumSlice d 59 80 =
          (d.getD 59 0).toNat + (d.getD 60 0).toNat + (d.getD 61 0).toNat + (d.getD 62 0).toNat +
          (d.getD 63 0).toNat + (d.getD 64 0).toNat + (d.getD 65 0).toNat + (d.getD 66 0).toNat +
          (d.getD 67 0).toNat + (d.getD 68 0).toNat + (d.getD 69 0).toNat + (d.getD 70 0).toNat +
          (d.getD 71 0).toNat + (d.getD 72 0).toNat + (d.getD 73 0).toNat + (d.getD 74 0).toNat +
          (d.getD 75 0).toNat + (d.getD 76 0).toNat + (d.getD 77 0).toNat + (d.getD 78 0).toNat +
          (d.getD 79 0).toNat by
          simp only [sumSlice, show List.range (80 - 59) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] from rfl,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.add_zero]; ac_rfl]
      generalize sumSlice d 0 46 = s0; generalize sumSlice d 46 55 = s1; generalize sumSlice d 56 59 = s2; ac_rfl
    have hsumLt : (d.map UInt8.toNat).sum < 2 ^ 64 := by
      have hle : ∀ (l : List UInt8), (l.map UInt8.toNat).sum ≤ l.length * 255 := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hx := x.toNat_lt; omega
      have := hle d; omega
    have hcmp : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (d.map UInt8.toNat).sum) 160#64 =
        decide ((d.map UInt8.toNat).sum = 160) := by
      simp only [CmpOp.apply, low, RegWidth.bits, MemWidth.bits, take64_eq]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt] at this; exact this
      · intro h; rw [h]
    change st1.pc = if (!CmpOp.apply .eq .W64 (Sym.eval env _) (Sym.eval env (.lit 160))) = true then _ else _ at hpc1
    rw [hsum80, show Sym.eval env (.lit 160) = 160#64 from rfl, hcmp] at hpc1
    by_cases h160 : (d.map UInt8.toNat).sum = 160
    · simp only [h160, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      rw [hpc1, Nat.add_assoc, show VerifyBytes.b8Offset + 144 + b8d.length = VerifyBytes.b9Offset by
        have := VerifyBytes.b8_next
        have h192 : VerifyBytes.b8.length = 192 := by rw [VerifyBytes.b8_length]; decide
        have hdl : b8d.length = VerifyBytes.b8.length - 144 := List.length_drop ..
        omega]
    · simp only [h160, decide_false, Bool.not_false, ↓reduceIte] at hpc1 ⊢
      exact hpc1.trans (hp.label VerifyBytes.label_12_at)
  · exact hm1.sp.trans (BitVec.add_zero _)
  · exact Match.reg_eq (r := .X20) hm hm1 rfl rfl
  · change (st1.data.regs.getXReg .X23).toBitVec = _; rw [hm1.regs .X23 _ rfl]
    exact revW32_load4_byte rfl hs4L hs4
  · refine ⟨(congrArg UInt64.toBitVec (Match.reg_eq (r := .X10) hm hm1 rfl rfl)).trans hx10,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X11) hm hm1 rfl rfl)).trans hx11,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X12) hm hm1 rfl rfl)).trans hx12,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X13) hm hm1 rfl rfl)).trans hx13,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X14) hm hm1 rfl rfl)).trans hx14,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X15) hm hm1 rfl rfl)).trans hx15,
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X30) hm hm1 rfl rfl)).trans hx30⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (st1.data.regs.getXReg .X0).toBitVec = _; rw [hm1.regs .X0 _ rfl]; exact hL 2366 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X1).toBitVec = _; rw [hm1.regs .X1 _ rfl]; exact hL 2357 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X2).toBitVec = _; rw [hm1.regs .X2 _ rfl]; exact hL 2358 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X3).toBitVec = _; rw [hm1.regs .X3 _ rfl]; exact hL 2375 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X4).toBitVec = _; rw [hm1.regs .X4 _ rfl]; exact hL 2367 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X5).toBitVec = _; rw [hm1.regs .X5 _ rfl]; exact hL 2368 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X6).toBitVec = _; rw [hm1.regs .X6 _ rfl]; exact hL 2369 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X7).toBitVec = _; rw [hm1.regs .X7 _ rfl]; exact hL 2370 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X8).toBitVec = _; rw [hm1.regs .X8 _ rfl]; exact hL 2361 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X9).toBitVec = _; rw [hm1.regs .X9 _ rfl]; exact hL 2362 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X16).toBitVec = _; rw [hm1.regs .X16 _ rfl]; exact hL 2363 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X17).toBitVec = _; rw [hm1.regs .X17 _ rfl]; exact hL 2364 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X18).toBitVec = _; rw [hm1.regs .X18 _ rfl]; exact hL 2365 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X19).toBitVec = _; rw [hm1.regs .X19 _ rfl]; exact hL 2371 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X21).toBitVec = _; rw [hm1.regs .X21 _ rfl]; exact hL 2356 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X22).toBitVec = _; rw [hm1.regs .X22 _ rfl]; exact hL 2359 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X26).toBitVec = _; rw [hm1.regs .X26 _ rfl]; exact hL 2372 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X27).toBitVec = _; rw [hm1.regs .X27 _ rfl]; exact hL 2373 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X28).toBitVec = _; rw [hm1.regs .X28 _ rfl]; exact hL 2360 (by decide) (by decide)
    · change (st1.data.regs.getXReg .X29).toBitVec = _; rw [hm1.regs .X29 _ rfl]; exact hL 2374 (by decide) (by decide)
  · exact hm1.dmem_eq hwf rfl

/-- Which sub-block of `b9` writes digit `i < 80` to `[frm + 472 + i]`. -/
private def inB9a (i : Nat) : Bool :=
  i ≤ 10 || (45 ≤ i && i ≤ 51) || i = 53 || i = 56 || i = 60 || i = 65

private def inB9b (i : Nat) : Bool :=
  (11 ≤ i && i ≤ 25) || i = 44 || i = 52 || i = 54 || i = 55 || (57 ≤ i && i ≤ 59) ||
  (61 ≤ i && i ≤ 64) || i = 66 || i = 67 || i = 76 || i = 77

private def inB9c (i : Nat) : Bool :=
  (26 ≤ i && i ≤ 43) || (68 ≤ i && i ≤ 75) || i = 78 || i = 79

private theorem step_b9a (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d sig4 : List UInt8} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hs4L : sig4.length = 4)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b9Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx23 : st.data.regs.X23.toBitVec = BitVec.ofNat 64
      ((sig4.getD 0 0).toNat * 16777216 + (sig4.getD 1 0).toNat * 65536 +
        (sig4.getD 2 0).toNat * 256 + (sig4.getD 3 0).toNat))
    (hspilled : ∀ i < 80, isSpilled i = true →
      st.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0))
    (hx8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (d.getD 65 0).toNat)
    (hx10 : st.data.regs.X10.toBitVec = BitVec.ofNat 64 (d.getD 53 0).toNat)
    (hx11 : st.data.regs.X11.toBitVec = BitVec.ofNat 64 (d.getD 45 0).toNat)
    (hx21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (d.getD 60 0).toNat)
    (hsigW : WordAt st.data.dmem (stackBelow m0 vbFrameSize + 440#64) m0.regs.X3.toBitVec)
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + (VerifyBytes.b9Offset + 46)) ∧
      st1.data.regs.SP.toBitVec = frm ∧
      st1.data.regs.X8.toBitVec = m0.regs.X3.toBitVec ∧
      byteOf st1.data.regs.X10.toBitVec 0 = d.getD 57 0 ∧
      byteOf st1.data.regs.X11.toBitVec 0 = d.getD 52 0 ∧
      st1.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
      st1.data.regs.X24.toBitVec = 0#64 ∧
      st1.data.regs.X25.toBitVec = 0#64 ∧
      (∀ r, r ∈ ([.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X9, .X12, .X13, .X14, .X15,
                  .X16, .X17, .X18, .X19, .X20, .X22, .X26, .X27, .X28, .X29, .X30] : List XReg) →
        st1.data.regs.getXReg r = st.data.regs.getXReg r) ∧
      BytesAt st1.data.dmem (frm + 452#64) sig4.reverse ∧
      (∀ i < 80, inB9a i = true →
        st1.data.dmem.get? (frm + BitVec.ofNat 64 (472 + i)) = some (d.getD i 0)) ∧
      (∀ i < 80, isSpilled i = true →
        st1.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0)) ∧
      SameOutside st.data.dmem st1.data.dmem (fun p =>
        InRange (frm + 452#64) 4 p ∨ InRange (frm + 472#64) 80 p) ∧
      Kept m0.dmem st1.data.dmem) st := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  set frm := stackBelow m0 vbFrameSize
  set sig := m0.regs.X3.toBitVec
  let envA := Env.ofMachine st.data [(frm, 2768)]
  have hwfA : envA.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmA : Match envA sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hldSig : envA.load 0 440 8 = sig := load_of_wordAt (r := 0) hsigW
  have hldSpillA : ∀ i < 80, isSpilled i = true →
      byteOf (envA.load 0 (spillOff i) 8) 0 = d.getD i 0 := fun i hi hs => by
    rw [byteOf0_load8 rfl, show envA.mem0 = st.data.dmem from rfl, hspilled i hi hs, Option.getD_some]
  refine exec_at (infix_of b9a_in_code (by decide) hp) vb_b9a hwfA hpc hmA
    fun st1 hm1 hpc1 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm1.kept hwfA p (hke p hp')⟩
  · simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc]; rfl
  · exact hm1.sp.trans (BitVec.add_zero _)
  · change (st1.data.regs.getXReg .X8).toBitVec = _; rw [hm1.regs .X8 _ rfl]; exact hldSig
  · change byteOf (st1.data.regs.getXReg .X10).toBitVec 0 = _; rw [hm1.regs .X10 _ rfl]
    exact hldSpillA 57 (by decide) (by decide)
  · change byteOf (st1.data.regs.getXReg .X11).toBitVec 0 = _; rw [hm1.regs .X11 _ rfl]
    exact hldSpillA 52 (by decide) (by decide)
  · change (st1.data.regs.getXReg .X21).toBitVec = _; rw [hm1.regs .X21 _ rfl]
    simp only [Sym.eval, add_w64_eq, hldSig]
  · change (st1.data.regs.getXReg .X24).toBitVec = _; rw [hm1.regs .X24 _ rfl]; rfl
  · change (st1.data.regs.getXReg .X25).toBitVec = _; rw [hm1.regs .X25 _ rfl]; rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq hmA hm1 rfl rfl
  · intro j hj
    have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
    rw [addr_add, mem_of_hit hm1 (r := 0) (i := 452 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
    change some (byteOf st.data.regs.X23.toBitVec j) = _
    rw [hx23]
    have hget : ∀ t (ht : t < 4), sig4.getD t 0 = sig4[t]'(by omega) := fun t ht => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < sig4.length by omega)]
    have hrev : sig4.reverse[j] = sig4[3 - j]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hb0 := (sig4.getD 0 0).toNat_lt; have hb1 := (sig4.getD 1 0).toNat_lt
    have hb2 := (sig4.getD 2 0).toNat_lt; have hb3 := (sig4.getD 3 0).toNat_lt
    rw [hrev]; congr 1; apply UInt8.toNat.inj
    rw [byteOf_mod, BitVec.toNat_ofNat]
    have hlt : (sig4.getD 0 0).toNat * 16777216 + (sig4.getD 1 0).toNat * 65536 +
        (sig4.getD 2 0).toNat * 256 + (sig4.getD 3 0).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    interval_cases j <;> (rw [← hget _ (by decide)]; simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub, UInt8.toNat_ofNat']; omega)
  · intro i hi hb
    by_cases hsp_i : isSpilled i = true
    · have hsp := hldSpillA i hi hsp_i
      interval_cases i <;>
        first | exact absurd hb (by decide) | exact absurd hsp_i (by decide) | (
          dsimp only [spillOff] at hsp
          rw [mem_of_hit hm1 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
          exact congrArg some hsp)
    · interval_cases i <;>
        first | exact absurd hb (by decide) | exact absurd rfl hsp_i | (
          rw [mem_of_hit hm1 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
          first
            | (change some (byteOf st.data.regs.X11.toBitVec 0) = _; rw [hx11, byteOf0_ofNat64, UInt8.ofNat_toNat])
            | (change some (byteOf st.data.regs.X10.toBitVec 0) = _; rw [hx10, byteOf0_ofNat64, UInt8.ofNat_toNat])
            | (change some (byteOf st.data.regs.X21.toBitVec 0) = _; rw [hx21, byteOf0_ofNat64, UInt8.ofNat_toNat])
            | (change some (byteOf st.data.regs.X8.toBitVec 0) = _; rw [hx8, byteOf0_ofNat64, UInt8.ofNat_toNat]))
  · intro i hi hs
    have hlt : spillOff i < 440 := by interval_cases i <;> simp [isSpilled] at hs <;> decide
    rw [mem_unch_off hm1 rfl (by omega) (fun w hw => by
      have hw' : w.r = 0 ∧ 452 ≤ w.off := by revert w hw; decide
      omega)]
    exact hspilled i hi hs
  · intro p hp
    by_cases hIn : InRange frm 2768 p
    · rw [inRange_iff hfrmNw] at hIn
      obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
        ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
      have hmiss : ¬ (452 ≤ j ∧ j < 456) ∧ ¬ (472 ≤ j ∧ j < 552) := ⟨
        fun h => hp (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)),
        fun h => hp (Or.inr (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega))⟩
      exact mem_unch_off hm1 rfl hj (fun w hw => by
        have hw' : w.r = 0 ∧ ((452 ≤ w.off ∧ w.off + w.n ≤ 456) ∨ (472 ≤ w.off ∧ w.off + w.n ≤ 552)) := by
          revert w hw; decide
        omega)
    · exact same_region hm1 hwfA (r := 0) rfl (by decide) p hIn

private theorem step_b9b (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st1 : MachineState}
    (hstk : StackOk m0 verifyBytesStack)
    (hpc1 : st1.pc = Host.addrOf (k + (VerifyBytes.b9Offset + 46)))
    (hsp1 : st1.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx8_1 : st1.data.regs.X8.toBitVec = m0.regs.X3.toBitVec)
    (hx10_1 : byteOf st1.data.regs.X10.toBitVec 0 = d.getD 57 0)
    (hx11_1 : byteOf st1.data.regs.X11.toBitVec 0 = d.getD 52 0)
    (hregs : st1.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 61 0).toNat ∧
             st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (d.getD 62 0).toNat ∧
             st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (d.getD 66 0).toNat ∧
             st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 58 0).toNat ∧
             st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 59 0).toNat ∧
             st1.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 54 0).toNat ∧
             st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 55 0).toNat ∧
             st1.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 67 0).toNat ∧
             st1.data.regs.X22.toBitVec = BitVec.ofNat 64 (d.getD 63 0).toNat ∧
             st1.data.regs.X26.toBitVec = BitVec.ofNat 64 (d.getD 76 0).toNat ∧
             st1.data.regs.X27.toBitVec = BitVec.ofNat 64 (d.getD 77 0).toNat ∧
             st1.data.regs.X28.toBitVec = BitVec.ofNat 64 (d.getD 64 0).toNat ∧
             st1.data.regs.X30.toBitVec = BitVec.ofNat 64 (d.getD 44 0).toNat)
    (hdig1 : ∀ i < 80, inB9a i = true →
      st1.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (472 + i)) = some (d.getD i 0))
    (hspilled1 : ∀ i < 80, isSpilled i = true →
      st1.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0))
    (hke1 : Kept m0.dmem st1.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st2 =>
      st2.pc = Host.addrOf (k + (VerifyBytes.b9Offset + 92)) ∧
      st2.data.regs.SP.toBitVec = frm ∧
      st2.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 ∧
      st2.data.regs.X27.toBitVec = frm + 472#64 ∧
      (∀ r, r ∈ ([.X0, .X3, .X4, .X5, .X6, .X7, .X17, .X18, .X19, .X20, .X21, .X24, .X25, .X29] : List XReg) →
        st2.data.regs.getXReg r = st1.data.regs.getXReg r) ∧
      (∀ i < 80, (inB9a i = true ∨ inB9b i = true) →
        st2.data.dmem.get? (frm + BitVec.ofNat 64 (472 + i)) = some (d.getD i 0)) ∧
      (∀ i < 80, isSpilled i = true →
        st2.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0)) ∧
      SameOutside st1.data.dmem st2.data.dmem (InRange (frm + 472#64) 80) ∧
      Kept m0.dmem st2.data.dmem) st1 := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  obtain ⟨hx1, hx2, hx9, hx12, hx13, hx14, hx15, hx16, hx22, hx26, hx27, hx28, hx30⟩ := hregs
  set frm := stackBelow m0 vbFrameSize
  let envB := Env.ofMachine st1.data [(frm, 2768)]
  have hwfB : envB.WF := Env.wf_of ⟨⟨mapped_frm hstk hke1, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match envB sFrm st1.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp1.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hldSpillB : ∀ i < 80, isSpilled i = true →
      byteOf (envB.load 0 (spillOff i) 8) 0 = d.getD i 0 := fun i hi hs => by
    rw [byteOf0_load8 rfl, show envB.mem0 = st1.data.dmem from rfl, hspilled1 i hi hs, Option.getD_some]
  refine exec_at (infix_of b9b_in_code (by decide) hp) vb_b9b hwfB hpc1 hmB
    fun st2 hm2 hpc2 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm2.kept hwfB p (hke1 p hp')⟩
  · simp only [PcOk] at hpc2; rw [hpc2, Nat.add_assoc]; rfl
  · exact hm2.sp.trans (BitVec.add_zero _)
  · change (st2.data.regs.getXReg .X26).toBitVec = _; rw [hm2.regs .X26 _ rfl]
    simp only [Sym.eval, add_w64_eq]; change st1.data.regs.X8.toBitVec + 24#64 = _; rw [hx8_1]
  · change (st2.data.regs.getXReg .X27).toBitVec = _; rw [hm2.regs .X27 _ rfl]; rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq hmB hm2 rfl rfl
  · intro i hi h
    rcases h with ha | hb
    · rw [mem_unch_off hm2 rfl (by omega) (fun w hw => by
        have hw' : w.r = 0 ∧ w.n = 1 ∧ 472 ≤ w.off ∧ inB9a (w.off - 472) = false := by
          revert w hw; decide
        by_contra hc; push Not at hc
        have heq : i = w.off - 472 := by omega
        rw [heq, hw'.2.2.2] at ha; exact Bool.false_ne_true ha)]
      exact hdig1 i hi ha
    · by_cases hsp_i : isSpilled i = true
      · have hsp := hldSpillB i hi hsp_i
        interval_cases i <;>
          first | exact absurd hb (by decide) | exact absurd hsp_i (by decide) | (
            dsimp only [spillOff] at hsp
            rw [mem_of_hit hm2 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
            first
              | exact congrArg some hsp
              | (change some (byteOf st1.data.regs.X10.toBitVec 0) = _; exact congrArg some hx10_1)
              | (change some (byteOf st1.data.regs.X11.toBitVec 0) = _; exact congrArg some hx11_1))
      · interval_cases i <;>
          first | exact absurd hb (by decide) | exact absurd rfl hsp_i | (
            rw [mem_of_hit hm2 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
            first
              | (change some (byteOf st1.data.regs.X30.toBitVec 0) = _; rw [hx30, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X14.toBitVec 0) = _; rw [hx14, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X15.toBitVec 0) = _; rw [hx15, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X12.toBitVec 0) = _; rw [hx12, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X13.toBitVec 0) = _; rw [hx13, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X1.toBitVec 0) = _; rw [hx1, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X2.toBitVec 0) = _; rw [hx2, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X22.toBitVec 0) = _; rw [hx22, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X28.toBitVec 0) = _; rw [hx28, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X9.toBitVec 0) = _; rw [hx9, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X16.toBitVec 0) = _; rw [hx16, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X26.toBitVec 0) = _; rw [hx26, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st1.data.regs.X27.toBitVec 0) = _; rw [hx27, byteOf0_ofNat64, UInt8.ofNat_toNat]))
  · intro i hi hs
    have hlt : spillOff i < 440 := by interval_cases i <;> simp [isSpilled] at hs <;> decide
    rw [mem_unch_off hm2 rfl (by omega) (fun w hw => by
      have hw' : w.r = 0 ∧ 472 ≤ w.off := by revert w hw; decide
      omega)]
    exact hspilled1 i hi hs
  · exact same_frm_range (lo := 472) (hi := 552) hm2 hwfB rfl hfrmNw (by decide) (by decide)

private theorem step_b9c (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {d : List UInt8} {st2 : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hdL : d.length = 80)
    (hpc2 : st2.pc = Host.addrOf (k + (VerifyBytes.b9Offset + 92)))
    (hsp2 : st2.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hregs : st2.data.regs.X0.toBitVec = BitVec.ofNat 64 (d.getD 70 0).toNat ∧
             st2.data.regs.X3.toBitVec = BitVec.ofNat 64 (d.getD 79 0).toNat ∧
             st2.data.regs.X4.toBitVec = BitVec.ofNat 64 (d.getD 71 0).toNat ∧
             st2.data.regs.X5.toBitVec = BitVec.ofNat 64 (d.getD 72 0).toNat ∧
             st2.data.regs.X6.toBitVec = BitVec.ofNat 64 (d.getD 73 0).toNat ∧
             st2.data.regs.X7.toBitVec = BitVec.ofNat 64 (d.getD 74 0).toNat ∧
             st2.data.regs.X17.toBitVec = BitVec.ofNat 64 (d.getD 68 0).toNat ∧
             st2.data.regs.X18.toBitVec = BitVec.ofNat 64 (d.getD 69 0).toNat ∧
             st2.data.regs.X19.toBitVec = BitVec.ofNat 64 (d.getD 75 0).toNat ∧
             st2.data.regs.X29.toBitVec = BitVec.ofNat 64 (d.getD 78 0).toNat)
    (hdig2 : ∀ i < 80, (inB9a i = true ∨ inB9b i = true) →
      st2.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (472 + i)) = some (d.getD i 0))
    (hspilled2 : ∀ i < 80, isSpilled i = true →
      st2.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0))
    (hke2 : Kept m0.dmem st2.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st3 =>
      st3.pc = Host.addrOf (k + VerifyBytes.b12Offset) ∧
      st3.data.regs.SP.toBitVec = frm ∧
      st3.data.regs.X20 = st2.data.regs.X20 ∧
      st3.data.regs.X21 = st2.data.regs.X21 ∧
      st3.data.regs.X24 = st2.data.regs.X24 ∧
      st3.data.regs.X25 = st2.data.regs.X25 ∧
      st3.data.regs.X26 = st2.data.regs.X26 ∧
      st3.data.regs.X27 = st2.data.regs.X27 ∧
      BytesAt st3.data.dmem (frm + 472#64) d ∧
      SameOutside st2.data.dmem st3.data.dmem (InRange (frm + 472#64) 80) ∧
      Kept m0.dmem st3.data.dmem) st2 := by
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  obtain ⟨hx0, hx3, hx4, hx5, hx6, hx7, hx17, hx18, hx19, hx29⟩ := hregs
  set frm := stackBelow m0 vbFrameSize
  let envC := Env.ofMachine st2.data [(frm, 2768)]
  have hwfC : envC.WF := Env.wf_of ⟨⟨mapped_frm hstk hke2, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmC : Match envC sFrm st2.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp2.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hldSpillC : ∀ i < 80, isSpilled i = true →
      byteOf (envC.load 0 (spillOff i) 8) 0 = d.getD i 0 := fun i hi hs => by
    rw [byteOf0_load8 rfl, show envC.mem0 = st2.data.dmem from rfl, hspilled2 i hi hs, Option.getD_some]
  refine exec_at (infix_of b9c_in_code (by decide) hp) vb_b9c hwfC hpc2 hmC
    fun st3 hm3 hpc3 => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm3.kept hwfC p (hke2 p hp')⟩
  · simp only [PcOk] at hpc3; exact hpc3.trans (hp.label VerifyBytes.label_5_at)
  · exact hm3.sp.trans (BitVec.add_zero _)
  · exact Match.reg_eq (r := .X20) hmC hm3 rfl rfl
  · exact Match.reg_eq (r := .X21) hmC hm3 rfl rfl
  · exact Match.reg_eq (r := .X24) hmC hm3 rfl rfl
  · exact Match.reg_eq (r := .X25) hmC hm3 rfl rfl
  · exact Match.reg_eq (r := .X26) hmC hm3 rfl rfl
  · exact Match.reg_eq (r := .X27) hmC hm3 rfl rfl
  · intro i hi
    have hi80 : i < 80 := hdL ▸ hi
    rw [addr_add, show d[i] = d.getD i 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]]
    by_cases hc : inB9c i = true
    · by_cases hsp_i : isSpilled i = true
      · have hsp := hldSpillC i hi80 hsp_i
        interval_cases i <;>
          first | exact absurd hc (by decide) | exact absurd hsp_i (by decide) | (
            dsimp only [spillOff] at hsp
            rw [mem_of_hit hm3 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
            exact congrArg some hsp)
      · interval_cases i <;>
          first | exact absurd hc (by decide) | exact absurd rfl hsp_i | (
            rw [mem_of_hit hm3 (r := 0) (i := 472 + _) (t := 0) rfl (by decide) rfl]
            first
              | (change some (byteOf st2.data.regs.X17.toBitVec 0) = _; rw [hx17, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X18.toBitVec 0) = _; rw [hx18, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X0.toBitVec 0) = _; rw [hx0, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X4.toBitVec 0) = _; rw [hx4, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X5.toBitVec 0) = _; rw [hx5, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X6.toBitVec 0) = _; rw [hx6, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X7.toBitVec 0) = _; rw [hx7, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X19.toBitVec 0) = _; rw [hx19, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X29.toBitVec 0) = _; rw [hx29, byteOf0_ofNat64, UInt8.ofNat_toNat])
              | (change some (byteOf st2.data.regs.X3.toBitVec 0) = _; rw [hx3, byteOf0_ofNat64, UInt8.ofNat_toNat]))
    · have hab : inB9a i = true ∨ inB9b i = true := by
        interval_cases i <;> first | exact absurd rfl hc | decide
      rw [mem_unch_off hm3 rfl (by omega) (fun w hw => by
        have hw' : w.r = 0 ∧ w.n = 1 ∧ 472 ≤ w.off ∧ inB9c (w.off - 472) = true := by
          revert w hw; decide
        by_contra hc'; push Not at hc'
        have heq : i = w.off - 472 := by omega
        rw [heq] at hc; exact hc hw'.2.2.2)]
      exact hdig2 i hi80 hab
  · exact same_frm_range (lo := 472) (hi := 552) hm3 hwfC rfl hfrmNw (by decide) (by decide)

/-- **Stage 3**: from `b8Offset` (after unpacking 80 digits) to either `.LVerifyBytes_12` (`b46Offset`,
when the digit sum ≠ 160) or `.LVerifyBytes_5` (`b12Offset`, when the digit sum = 160, with `epoch`
stored at `frm+452`, `sig[0..4]` preserved at `frm+468`, the 80 digits at `frm+472..552`, and chain
loop pointers initialized). -/
theorem stage3_spec (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b8Offset))
    (hsp0 : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx20_0 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hsigW0 : WordAt st0.data.dmem (stackBelow m0 vbFrameSize + 440#64) m0.regs.X3.toBitVec)
    (hidxB0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hdig0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2296#64) (digits md))
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let d := digits md
    Eventually (step1 Host.exe) (fun st =>
      if (d.map UInt8.toNat).sum = 160 then
        st.pc = Host.addrOf (k + VerifyBytes.b12Offset) ∧
        st.data.regs.SP.toBitVec = frm ∧
        st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
        st.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
        st.data.regs.X24.toBitVec = 0#64 ∧
        st.data.regs.X25.toBitVec = 0#64 ∧
        st.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 ∧
        st.data.regs.X27.toBitVec = frm + 472#64 ∧
        FrameSaved m0 st.data.dmem ∧
        BytesAt st.data.dmem (frm + 452#64) (slice sigB 0 4).reverse ∧
        BytesAt st.data.dmem (frm + 468#64) (slice sigB 0 4) ∧
        BytesAt st.data.dmem (frm + 472#64) d ∧
        SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st.data.dmem
      else
        st.pc = Host.addrOf (k + VerifyBytes.b46Offset) ∧
        st.data.regs.SP.toBitVec = frm ∧
        FrameSaved m0 st.data.dmem ∧
        SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨_, _, hsigL, hstk, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set d := digits md
  have hdL : d.length = 80 := length_digits md
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  have hfrmNw' : frm.toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : sb.toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hFrmAdd : ∀ {o : Nat}, o < 2768 → (frm + BitVec.ofNat 64 o).toNat = frm.toNat + o :=
    fun {o} ho => add_toNat (by omega)
  have hInFrmDisj : ∀ {lo n o : Nat}, lo < 2768 → lo + n ≤ 2768 → o < 2768 → (o < lo ∨ lo + n ≤ o) →
      ¬ InRange (frm + BitVec.ofNat 64 lo) n (frm + BitVec.ofNat 64 o) := fun {lo n o} hlo hln ho hdisj hIn => by
    rw [inRange_iff (by rw [hFrmAdd hlo]; omega), hFrmAdd hlo, hFrmAdd ho] at hIn; omega
  have hOut_in_sb : ∀ {lo n : Nat}, lo < 2768 → lo + n ≤ 2768 → ∀ p, InRange (frm + BitVec.ofNat 64 lo) n p →
      InRange sb verifyBytesStack p := fun {lo n} hlo hln p hp => by
    rw [inRange_iff (by rw [hFrmAdd hlo]; omega), hFrmAdd hlo] at hp
    change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega
  -- b8a
  refine Eventually.bind (step_b8a hp hstk hdL hpc0 hsp0 hdig0 hke0)
    fun stA ⟨hpcA, hspA, hx20A, hx8A, hx9A, hx11A, hregA, hspA_d, hsameA, hkeA⟩ => ?_
  have hdigA : BytesAt stA.data.dmem (frm + 2296#64) d :=
    bytesAt_preserve_range hsameA hdig0 fun j hj => by
      have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]
      exact hInFrmDisj (lo := 312) (n := 128) (by decide) (by decide) (by omega) (by omega)
  -- b8b
  refine Eventually.bind (step_b8b hp hstk hdL hpcA hspA hx8A hx9A hx11A hregA hdigA hkeA)
    fun stB ⟨hpcB, hspB, hx20B, hx8B, hx10B, hx11B, hregB, hspB_d, hsameB, hkeB⟩ => ?_
  have hdigB : BytesAt stB.data.dmem (frm + 2296#64) d :=
    bytesAt_preserve_range hsameB hdigA fun j hj => by
      have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]
      exact hInFrmDisj (lo := 128) (n := 184) (by decide) (by decide) (by omega) (by omega)
  -- b8c
  refine Eventually.bind (step_b8c hp hstk hdL hpcB hspB hx8B hx10B hx11B hregB hdigB hkeB)
    fun stC ⟨hpcC, hspC, hx20C, hx3C, hx8C, hx9C, hregC, hspC_d, hspC_prev, hsameC, hkeC⟩ => ?_
  have hsameC_0 : SameOutside st0.data.dmem stC.data.dmem (InRange (frm + 16#64) 424) := fun p hp' => by
    have hSub : ∀ {lo n : Nat}, 16 ≤ lo → lo + n ≤ 440 → ¬ InRange (frm + BitVec.ofNat 64 lo) n p :=
      fun {lo n} h1 h2 h => hp' (by
        rw [inRange_iff (by rw [hFrmAdd (by omega)]; omega), hFrmAdd (by omega)] at h
        rw [inRange_iff (by rw [hFrmAdd (by omega)]; omega), hFrmAdd (by omega)]; omega)
    rw [hsameC p (hSub (lo := 16) (n := 248) (by decide) (by decide)),
        hsameB p (hSub (lo := 128) (n := 184) (by decide) (by decide)),
        hsameA p (hSub (lo := 312) (n := 128) (by decide) (by decide))]
  have hdigC : BytesAt stC.data.dmem (frm + 2296#64) d :=
    bytesAt_preserve_range hsameC_0 hdig0 fun j hj => by
      have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]
      exact hInFrmDisj (lo := 16) (n := 424) (by decide) (by decide) (by omega) (by omega)
  have hidxC : BytesAt stC.data.dmem (frm + 468#64) (slice sigB 0 4) :=
    bytesAt_preserve_range hsameC_0 hidxB0 fun j hj => by
      have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]
      exact hInFrmDisj (lo := 16) (n := 424) (by decide) (by decide) (by omega) (by omega)
  -- b8d
  refine Eventually.bind (step_b8d hp hstk hdL hs4L hpcC hspC hx3C hx8C hx9C hregC hdigC hidxC hkeC)
    fun stD ⟨hpcD, hspD, hx20D, hx23D, hregD1, hregD2, hdD, hkeD⟩ => ?_
  have hsameD_sb : SameOutside m0.dmem stD.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hdD, hsameC_0 p (fun h => hp' (hOut_in_sb (lo := 16) (n := 424) (by decide) (by decide) p h)), hsame0 p hp']
  have hfsD : FrameSaved m0 stD.data.dmem := by
    rw [hdD]
    exact frameSaved_preserve hsameC_0 hfs0
      (fun j hj => hInFrmDisj (lo := 16) (n := 424) (by decide) (by decide) (by omega) (by omega))
      (fun j hj => hInFrmDisj (lo := 16) (n := 424) (by decide) (by decide) (by omega) (by omega))
  by_cases h160 : (d.map UInt8.toNat).sum = 160
  · simp only [h160, ↓reduceIte] at hpcD ⊢
    have hspilledD : ∀ i < 80, isSpilled i = true →
        stD.data.dmem.get? (frm + BitVec.ofNat 64 (spillOff i)) = some (d.getD i 0) := by
      intro i hi hs; rw [hdD]
      by_cases hC : (22 ≤ i ∧ i < 26) ∨ (35 ≤ i ∧ i < 37) ∨ (41 ≤ i ∧ i < 44) ∨
                    (46 ≤ i ∧ i < 53) ∨ (56 ≤ i ∧ i < 58)
      · exact hspC_d i hC
      · have hAB : i < 22 ∨ (26 ≤ i ∧ i < 35) ∨ (37 ≤ i ∧ i < 41) := by
          unfold isSpilled at hs; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs; omega
        rw [hspC_prev i hAB]
        by_cases h16 : i < 16
        · have hge : 312 ≤ spillOff i ∧ spillOff i < 440 := by interval_cases i <;> decide
          rw [hsameB _ (hInFrmDisj (lo := 128) (n := 184) (by decide) (by decide) (by omega) (by omega))]
          exact hspA_d i h16
        · exact hspB_d i (by omega)
    have hsigWD : WordAt stD.data.dmem (frm + 440#64) m0.regs.X3.toBitVec := by
      rw [hdD]
      exact wordAt_preserve hsameC_0 hsigW0
        (fun j hj => hInFrmDisj (lo := 16) (n := 424) (by decide) (by decide) (by omega) (by omega))
    have hx20D' : stD.data.regs.X20.toBitVec = m0.regs.X1.toBitVec := by
      rw [hx20D, hx20C, hx20B, hx20A]; exact hx20_0
    obtain ⟨hx10D, hx11D, hx12D, hx13D, hx14D, hx15D, hx30D⟩ := hregD1
    obtain ⟨hx0D, hx1D, hx2D, hx3D, hx4D, hx5D, hx6D, hx7D, hx8D, hx9D,
      hx16D, hx17D, hx18D, hx19D, hx21D, hx22D, hx26D, hx27D, hx28D, hx29D⟩ := hregD2
    -- b9a
    refine Eventually.bind (step_b9a hp hstk hs4L hpcD hspD hx23D hspilledD hx8D hx10D hx11D hx21D hsigWD hkeD)
      fun st1 ⟨hpc1, hsp1, hx8_1, hx10_1, hx11_1, hx21_1, hx24_1, hx25_1, hpr1, hepoch1, hdig1, hsp1_d, hsame1_D, hke1⟩ => ?_
    have hregB : st1.data.regs.X1.toBitVec = BitVec.ofNat 64 (d.getD 61 0).toNat ∧
                 st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (d.getD 62 0).toNat ∧
                 st1.data.regs.X9.toBitVec = BitVec.ofNat 64 (d.getD 66 0).toNat ∧
                 st1.data.regs.X12.toBitVec = BitVec.ofNat 64 (d.getD 58 0).toNat ∧
                 st1.data.regs.X13.toBitVec = BitVec.ofNat 64 (d.getD 59 0).toNat ∧
                 st1.data.regs.X14.toBitVec = BitVec.ofNat 64 (d.getD 54 0).toNat ∧
                 st1.data.regs.X15.toBitVec = BitVec.ofNat 64 (d.getD 55 0).toNat ∧
                 st1.data.regs.X16.toBitVec = BitVec.ofNat 64 (d.getD 67 0).toNat ∧
                 st1.data.regs.X22.toBitVec = BitVec.ofNat 64 (d.getD 63 0).toNat ∧
                 st1.data.regs.X26.toBitVec = BitVec.ofNat 64 (d.getD 76 0).toNat ∧
                 st1.data.regs.X27.toBitVec = BitVec.ofNat 64 (d.getD 77 0).toNat ∧
                 st1.data.regs.X28.toBitVec = BitVec.ofNat 64 (d.getD 64 0).toNat ∧
                 st1.data.regs.X30.toBitVec = BitVec.ofNat 64 (d.getD 44 0).toNat :=
      ⟨(congrArg UInt64.toBitVec (hpr1 .X1 (by simp))).trans hx1D,
       (congrArg UInt64.toBitVec (hpr1 .X2 (by simp))).trans hx2D,
       (congrArg UInt64.toBitVec (hpr1 .X9 (by simp))).trans hx9D,
       (congrArg UInt64.toBitVec (hpr1 .X12 (by simp))).trans hx12D,
       (congrArg UInt64.toBitVec (hpr1 .X13 (by simp))).trans hx13D,
       (congrArg UInt64.toBitVec (hpr1 .X14 (by simp))).trans hx14D,
       (congrArg UInt64.toBitVec (hpr1 .X15 (by simp))).trans hx15D,
       (congrArg UInt64.toBitVec (hpr1 .X16 (by simp))).trans hx16D,
       (congrArg UInt64.toBitVec (hpr1 .X22 (by simp))).trans hx22D,
       (congrArg UInt64.toBitVec (hpr1 .X26 (by simp))).trans hx26D,
       (congrArg UInt64.toBitVec (hpr1 .X27 (by simp))).trans hx27D,
       (congrArg UInt64.toBitVec (hpr1 .X28 (by simp))).trans hx28D,
       (congrArg UInt64.toBitVec (hpr1 .X30 (by simp))).trans hx30D⟩
    -- b9b
    refine Eventually.bind (step_b9b hp hstk hpc1 hsp1 hx8_1 hx10_1 hx11_1 hregB hdig1 hsp1_d hke1)
      fun st2 ⟨hpc2, hsp2, hx26_2, hx27_2, hpr2, hdig2, hsp2_d, hsame2_1, hke2⟩ => ?_
    have hregC' : st2.data.regs.X0.toBitVec = BitVec.ofNat 64 (d.getD 70 0).toNat ∧
                  st2.data.regs.X3.toBitVec = BitVec.ofNat 64 (d.getD 79 0).toNat ∧
                  st2.data.regs.X4.toBitVec = BitVec.ofNat 64 (d.getD 71 0).toNat ∧
                  st2.data.regs.X5.toBitVec = BitVec.ofNat 64 (d.getD 72 0).toNat ∧
                  st2.data.regs.X6.toBitVec = BitVec.ofNat 64 (d.getD 73 0).toNat ∧
                  st2.data.regs.X7.toBitVec = BitVec.ofNat 64 (d.getD 74 0).toNat ∧
                  st2.data.regs.X17.toBitVec = BitVec.ofNat 64 (d.getD 68 0).toNat ∧
                  st2.data.regs.X18.toBitVec = BitVec.ofNat 64 (d.getD 69 0).toNat ∧
                  st2.data.regs.X19.toBitVec = BitVec.ofNat 64 (d.getD 75 0).toNat ∧
                  st2.data.regs.X29.toBitVec = BitVec.ofNat 64 (d.getD 78 0).toNat :=
      ⟨(congrArg UInt64.toBitVec ((hpr2 .X0 (by simp)).trans (hpr1 .X0 (by simp)))).trans hx0D,
       (congrArg UInt64.toBitVec ((hpr2 .X3 (by simp)).trans (hpr1 .X3 (by simp)))).trans hx3D,
       (congrArg UInt64.toBitVec ((hpr2 .X4 (by simp)).trans (hpr1 .X4 (by simp)))).trans hx4D,
       (congrArg UInt64.toBitVec ((hpr2 .X5 (by simp)).trans (hpr1 .X5 (by simp)))).trans hx5D,
       (congrArg UInt64.toBitVec ((hpr2 .X6 (by simp)).trans (hpr1 .X6 (by simp)))).trans hx6D,
       (congrArg UInt64.toBitVec ((hpr2 .X7 (by simp)).trans (hpr1 .X7 (by simp)))).trans hx7D,
       (congrArg UInt64.toBitVec ((hpr2 .X17 (by simp)).trans (hpr1 .X17 (by simp)))).trans hx17D,
       (congrArg UInt64.toBitVec ((hpr2 .X18 (by simp)).trans (hpr1 .X18 (by simp)))).trans hx18D,
       (congrArg UInt64.toBitVec ((hpr2 .X19 (by simp)).trans (hpr1 .X19 (by simp)))).trans hx19D,
       (congrArg UInt64.toBitVec ((hpr2 .X29 (by simp)).trans (hpr1 .X29 (by simp)))).trans hx29D⟩
    -- b9c
    refine Eventually.bind (step_b9c hp hstk hdL hpc2 hsp2 hregC' hdig2 hsp2_d hke2)
      fun st3 ⟨hpc3, hsp3, hx20_3, hx21_3, hx24_3, hx25_3, hx26_3, hx27_3, hdig3, hsame3_2, hke3⟩ => ?_
    have hsame3_D : SameOutside stD.data.dmem st3.data.dmem (fun p =>
        InRange (frm + 452#64) 4 p ∨ InRange (frm + 472#64) 80 p) := fun p hp => by
      rw [hsame3_2 p (fun h => hp (Or.inr h)), hsame2_1 p (fun h => hp (Or.inr h)), hsame1_D p hp]
    have hfs3 : FrameSaved m0 st3.data.dmem :=
      frameSaved_preserve hsame3_D hfsD
        (fun j hj => by rintro (h4 | h80)
                        · exact hInFrmDisj (lo := 452) (n := 4) (by decide) (by decide) (by omega) (by omega) h4
                        · exact hInFrmDisj (lo := 472) (n := 80) (by decide) (by decide) (by omega) (by omega) h80)
        (fun j hj => by rintro (h4 | h80)
                        · exact hInFrmDisj (lo := 452) (n := 4) (by decide) (by decide) (by omega) (by omega) h4
                        · exact hInFrmDisj (lo := 472) (n := 80) (by decide) (by decide) (by omega) (by omega) h80)
    have hepoch3 : BytesAt st3.data.dmem (frm + 452#64) (slice sigB 0 4).reverse :=
      bytesAt_preserve_range (fun p hp => (hsame3_2 p hp).trans (hsame2_1 p hp)) hepoch1 fun j hj => by
        have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
        rw [addr_add]; exact hInFrmDisj (lo := 472) (n := 80) (by decide) (by decide) (by omega) (by omega)
    have hidx3 : BytesAt st3.data.dmem (frm + 468#64) (slice sigB 0 4) :=
      bytesAt_preserve_range hsame3_D (hdD ▸ hidxC) fun j hj => by
        have hj4 : j < 4 := hs4L ▸ hj
        rw [addr_add]; rintro (h4 | h80)
        · exact hInFrmDisj (lo := 452) (n := 4) (by decide) (by decide) (by omega) (by omega) h4
        · exact hInFrmDisj (lo := 472) (n := 80) (by decide) (by decide) (by omega) (by omega) h80
    have hsame3_sb : SameOutside m0.dmem st3.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame3_D p (by rintro (h4 | h80)
                         · exact hp' (hOut_in_sb (lo := 452) (n := 4) (by decide) (by decide) p h4)
                         · exact hp' (hOut_in_sb (lo := 472) (n := 80) (by decide) (by decide) p h80)),
          hsameD_sb p hp']
    exact .done _ ⟨hpc3, hsp3,
      (congrArg UInt64.toBitVec (hx20_3.trans ((hpr2 .X20 (by simp)).trans (hpr1 .X20 (by simp))))).trans hx20D',
      (congrArg UInt64.toBitVec (hx21_3.trans (hpr2 .X21 (by simp)))).trans hx21_1,
      (congrArg UInt64.toBitVec (hx24_3.trans (hpr2 .X24 (by simp)))).trans hx24_1,
      (congrArg UInt64.toBitVec (hx25_3.trans (hpr2 .X25 (by simp)))).trans hx25_1,
      (congrArg UInt64.toBitVec hx26_3).trans hx26_2,
      (congrArg UInt64.toBitVec hx27_3).trans hx27_2,
      hfs3, hepoch3, hidx3, hdig3, hsame3_sb, hke3⟩
  · simp only [h160, ↓reduceIte] at hpcD ⊢
    exact .done _ ⟨hpcD, hspD, hfsD, hsameD_sb, hkeD⟩

end

end EthXmss.Proofs.Arm.VerifyBytes

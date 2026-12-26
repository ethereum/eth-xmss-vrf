module

public import EthXmss.Proofs.X64.VerifyBytes.Frame

/-!
# Stages 1–2 of x86-64 `verify_bytes`: message digest (`hash`) and digit unpacking (`.LVerifyBytes_1`)
-/

namespace EthXmss.Proofs.X64.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym
open EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize EthXmss.Proofs.X64.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

public section

private theorem b0a_in_code : b0a.IsInfixAt VerifyBytes.code VerifyBytes.b0Offset := by
  have h : b0a ++ VerifyBytes.b0.drop 19 = VerifyBytes.b0 := List.take_append_drop 19 _
  have := VerifyBytes.b0_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b0b_in_code : b0b.IsInfixAt VerifyBytes.code (VerifyBytes.b0Offset + 19) := by
  have h1 : VerifyBytes.b0.take 19 ++ VerifyBytes.b0.drop 19 = VerifyBytes.b0 := List.take_append_drop 19 _
  have h2 : b0b ++ (VerifyBytes.b0.drop 19).drop 13 = VerifyBytes.b0.drop 19 := List.take_append_drop 13 _
  have := VerifyBytes.b0_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b0.take 19).length = 19 by decide] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b0c_in_code : b0c.IsInfixAt VerifyBytes.code (VerifyBytes.b0Offset + 32) := by
  have h1 : VerifyBytes.b0.take 32 ++ VerifyBytes.b0.drop 32 = VerifyBytes.b0 := List.take_append_drop 32 _
  have h2 : b0c ++ (VerifyBytes.b0.drop 32).drop 15 = VerifyBytes.b0.drop 32 := List.take_append_drop 15 _
  have := VerifyBytes.b0_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rw [show (VerifyBytes.b0.take 32).length = 32 by decide] at hd
  rw [← h2] at hd; exact (List.IsInfixAt.append hd).1

private theorem b0d_in_code : b0d.IsInfixAt VerifyBytes.code (VerifyBytes.b0Offset + 47) := by
  have h1 : VerifyBytes.b0.take 47 ++ b0d = VerifyBytes.b0 := List.take_append_drop 47 _
  have := VerifyBytes.b0_in_code; rw [← h1] at this
  have hd := (List.IsInfixAt.append this).2; rwa [show (VerifyBytes.b0.take 47).length = 47 by decide] at hd

/-- Truncating an `n`-byte load to 32 bits preserves bytes `k < 4`. -/
theorem byteOf_trunc32_load [Labels] {env : Env} {r off n k : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) (hn : n ≤ 8) (hk : k < 4) (hkn : k < n) :
    byteOf (Sym.eval env (.un .trunc .W32 (.load r off n))) k =
      (env.mem0.get? (a + BitVec.ofNat 64 (off + k))).getD 0 := by
  have h := EthXmss.Model.X64.Sym.byteOf_load (env := env) (r := r) (off := off) (n := n) (t := k) hkn hn
  rw [show env.base r = a by simp [Env.base, hr]] at h
  have ht : byteOf (Sym.eval env (.un .trunc .W32 (.load r off n))) k = byteOf (env.load r off n) k := by
    sym_simp; apply UInt8.toNat_inj.mp
    have hlt := (env.load r off n).isLt
    simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
    interval_cases k <;> omega
  exact ht.trans h

private theorem byteOf_trunc32_reg [Labels] {env : Env} {r : Reg64} {k : Nat} (hk : k < 4) :
    byteOf (Sym.eval env (.un .trunc .W32 (.reg r))) k = byteOf (env.regs r) k := by
  sym_simp; apply UInt8.toNat_inj.mp
  have hlt := (env.regs r).isLt
  simp only [byteOf, ext, low, BitVec.toNat_setWidth, Width.bits, UInt8.toNat_ofNat']
  interval_cases k <;> omega

private theorem byteOf_lit64 (v : Nat) {k : Nat} (hk : k < 8) :
    byteOf (BitVec.ofNat 64 v) k = (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofNat v)).getD k 0 := by
  apply UInt8.toNat_inj.mp
  have h1 : (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofNat v)).getD k 0 = UInt8.ofNat (v % 2 ^ 64 / 2 ^ (8 * k) % 256) := by
    have := wordBytes_toUInt64_getD (v % 2 ^ 64) (Nat.mod_lt _ (by decide)) hk
    rw [show UInt64.ofNat v = (v % 2 ^ 64).toUInt64 by apply UInt64.toNat_inj.mp; simp]
    simpa [BitVec.toNat_ofNat] using this
  rw [h1]; simp [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']

private theorem byteOf_lit32 (v : Nat) {k : Nat} (hk : k < 4) :
    byteOf (BitVec.ofNat 64 v) k = (u32Bytes (UInt32.ofNat v)).getD k 0 := by
  have hv : u32Bytes (UInt32.ofNat v) = [UInt8.ofNat (v % 2 ^ 32 / 256 ^ 0),
      UInt8.ofNat (v % 2 ^ 32 / 256 ^ 1), UInt8.ofNat (v % 2 ^ 32 / 256 ^ 2),
      UInt8.ofNat (v % 2 ^ 32 / 256 ^ 3)] := by
    simp [u32Bytes, leBytes, show List.range 4 = [0, 1, 2, 3] from rfl, UInt32.toNat_ofNat']
  rw [hv]
  interval_cases k <;> apply UInt8.toNat_inj.mp <;>
    simp [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat'] <;> omega

/-- General helper: any byte in `frmM8` at offset `o < 2840` not touched by `S.mem` is unchanged. -/
theorem mem_unch_frm [Labels] {env : Env} {S : SState} {m : MachineData} {frmM8 : BitVec 64}
    (hm : Match env S m) (hwf : env.WF) (hr0 : env.regions[0]? = some (frmM8, 2840))
    (hnw : NoWrap frmM8 2840) {o : Nat} (ho : o < 2840)
    (hall : ∀ w ∈ S.mem, w.r = 0)
    (hno : ∀ w ∈ S.mem, o < w.off ∨ w.off + w.n ≤ o) :
    m.dmem.get? (frmM8 + BitVec.ofNat 64 o) = env.mem0.get? (frmM8 + BitVec.ofNat 64 o) := by
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz, hb, h1, h2⟩
  have hr := hall w hw; rw [hr, hr0] at hb; cases hb
  have hdisj := hno w hw
  unfold NoWrap at hnw
  rw [add_toNat (by omega)] at h1 h2; omega

/-- Extract `WordAt d (frm + o) v` from `WordAt d (frmM8 + (o + 8)) v`. -/
theorem wordAt_frm_of_m8 {d : DataMem} {frm frmM8 v : BitVec 64} {o : Nat}
    (hfrmEq : frm = frmM8 + 8#64) (hw : WordAt d (frmM8 + BitVec.ofNat 64 (o + 8)) v) :
    WordAt d (frm + BitVec.ofNat 64 o) v := by
  rwa [show frm + BitVec.ofNat 64 o = frmM8 + BitVec.ofNat 64 (o + 8) by
    rw [hfrmEq, addr_add, Nat.add_comm]]

/-- `bytesOf` of a region satisfying `BytesAt` equals that byte list. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : EthXmss.Model.X64.bytesOf d a bs.length = bs :=
  ext_getD (by simp [EthXmss.Model.X64.bytesOf]) fun i hi => by
    have hi' : i < bs.length := by simpa [EthXmss.Model.X64.bytesOf] using hi
    simp only [EthXmss.Model.X64.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi', Option.map_some, h i hi', Option.getD_some,
      List.getElem?_eq_getElem hi']

theorem bytesOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) :
    EthXmss.Model.X64.bytesOf d' a n = EthXmss.Model.X64.bytesOf d a n := by
  unfold EthXmss.Model.X64.bytesOf
  exact List.map_congr_left fun j hj => by rw [List.mem_range] at hj; rw [h j hj]

/-- Low-byte extraction helpers for `merge` / `ext` / `low` (used by `.LVerifyBytes_1`). -/
private theorem low8_replaceLow (x : BitVec 64) (v : BitVec 8) :
    low .W8 (x.replaceLow v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 8 at hi
  rw [low, BitVec.replaceLow, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, show i < 64 by omega]
  change (x.drop 8 ++ v).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_append]; simp [hi]

private theorem setWidth8_low32_replaceLow (x : BitVec 64) (v : BitVec 8) :
    (low .W32 (x.replaceLow v)).setWidth 8 = v := by
  rw [show (low .W32 (x.replaceLow v)).setWidth 8 = low .W8 (x.replaceLow v) by
    apply BitVec.eq_of_toNat_eq; simp [low], low8_replaceLow]

private theorem low8_ext8 (v : BitVec 8) : low .W8 (ext .W8 v) = v := by
  apply BitVec.eq_of_toNat_eq; simp [low, ext]

private theorem low8_ext32 (v : BitVec 32) : low .W8 (ext .W32 v) = v.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq; simp [low, ext]

private theorem byteOf0_eq_low8 (x : BitVec 64) :
    byteOf x 0 = UInt8.ofNat (low .W8 x).toNat := by
  apply UInt8.toNat_inj.mp; simp [byteOf, low, BitVec.toNat_setWidth, UInt8.toNat_ofNat']

/-- Pure byte-shift helper for `.LVerifyBytes_1` (`b3`). -/
private theorem unpack_pair_byte (b : UInt8) (q : Nat) (hq : q < 40) :
    let d8 : BitVec 8 := BitVec.ofNat 8 (4 * q)
    let b8 : BitVec 8 := BitVec.ofNat 8 b.toNat
    UInt8.ofNat ((b8.ushiftRight (((d8 &&& 4#8) ^^^ 6#8).toNat &&& 0x1f)) &&& 3#8).toNat =
      (b >>> (6 - 2 * ((2 * q) % 4)).toUInt8) &&& 3 ∧
    UInt8.ofNat ((b8.ushiftRight (((d8 &&& 4#8) ^^^ 4#8).toNat &&& 0x1f)) &&& 3#8).toNat =
      (b >>> (6 - 2 * ((2 * q + 1) % 4)).toUInt8) &&& 3 := by
  have hsh : ((((BitVec.ofNat 8 (4 * q) &&& 4#8) ^^^ 6#8).toNat &&& 0x1f) =
      if q % 2 = 0 then 6 else 2) ∧
      ((((BitVec.ofNat 8 (4 * q) &&& 4#8) ^^^ 4#8).toNat &&& 0x1f) =
      if q % 2 = 0 then 4 else 0) := by
    interval_cases q <;> decide
  dsimp only; rw [hsh.1, hsh.2]
  have hb := b.toNat_lt
  have hshr : ∀ (s : Nat), s < 8 →
      UInt8.ofNat (((BitVec.ofNat 8 b.toNat).ushiftRight s &&& 3#8).toNat) =
        (b >>> s.toUInt8) &&& 3 := fun s hs => by
    apply UInt8.toNat_inj.mp
    have hlt3 : (b.toNat >>> s) &&& 3 < 256 := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 2]; have := Nat.mod_lt (b.toNat >>> s) (by decide : 0 < 2 ^ 2); omega
    have hshrNat : ((BitVec.ofNat 8 b.toNat).ushiftRight s).toNat = b.toNat >>> s := by
      simp [BitVec.ushiftRight]
    have hmod8 : (s.toUInt8 % 8).toNat = s := by
      simp [Nat.toUInt8, UInt8.toNat_mod, UInt8.toNat_ofNat']; omega
    have hrhs : (b >>> s.toUInt8).toNat = b.toNat >>> s := by
      rw [UInt8.toNat_shiftRight, show (s.toUInt8.toNat % 8) = s by
        simp [Nat.toUInt8, UInt8.toNat_ofNat']; omega]
    simp only [UInt8.toNat_ofNat', UInt8.toNat_and, hrhs,
      BitVec.toNat_and, hshrNat, show (3 : UInt8).toNat = 3 from rfl,
      show (3#8 : BitVec 8).toNat = 3 from rfl, Nat.mod_eq_of_lt hlt3]
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have h4a : (2 * q) % 4 = 0 := by omega
    have h4b : (2 * q + 1) % 4 = 1 := by omega
    simp only [h, ↓reduceIte, h4a, h4b]
    exact ⟨hshr 6 (by decide), hshr 4 (by decide)⟩
  · have h4a : (2 * q) % 4 = 2 := by omega
    have h4b : (2 * q + 1) % 4 = 3 := by omega
    simp only [h, show ¬(1 = 0) by decide, ↓reduceIte, h4a, h4b]
    exact ⟨hshr 2 (by decide), hshr 0 (by decide)⟩

variable [Host] {k : Nat}

/-- Stage 1a: `b0a` + `b0b` + `b0c` + `b0d` + `memcpy(120)` builds `digestInput[0..120)` at
`frm+200..frm+320`, saves `FrameSaved` and `sig`/`pk`/`pk+20`, and keeps `sig[0..4]` in `ebp`. -/
private theorem stage1a_spec (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost)
    {pkB msgB sigB : List UInt8} (m0 : MachineData) (hpre : VerifyBytesPre pkB msgB sigB m0) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let dig120 := (sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB
    Eventually (step1 Host.exe) (fun st1 =>
      st1.pc = Host.addrOf (k + VerifyBytes.b1Offset) ∧
      rspOf st1.data = frm ∧
      st1.data.regs.get64 .rbx = frm + 200#64 ∧
      (∀ j < 4, byteOf (st1.data.regs.get64 .rbp) j = sigB.getD j 0) ∧
      FrameSaved m0 st1.data.dmem ∧
      WordAt st1.data.dmem (frm + 104#64) (m0.regs.get64 .rcx) ∧
      WordAt st1.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
      WordAt st1.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
      BytesAt st1.data.dmem (frm + 200#64) dig120 ∧
      SameOutside m0.dmem st1.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st1.data.dmem)
      { pc := Host.addrOf (k + VerifyBytes.entryOffset), data := m0 } := by
  obtain ⟨hpkL, hmsgL, hsigL, hstk, _, hgot, _, _, _,
          hpkB, hpkNw, hpkAp, _, hmsgB, hmsgNw, hmsgAp, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, hspM8, hspEq⟩ := frame_arith hstk
  set pk := m0.regs.get64 .rsi
  set msg := m0.regs.get64 .rdx
  set sig := m0.regs.get64 .rcx
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hapFmSig : Apart frmM8 2840 sig 2264 := by
    unfold Apart at hsigAp ⊢
    change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ sig.toNat at hsigAp; omega
  have hapFmPk : Apart frmM8 2840 pk 40 := by
    unfold Apart at hpkAp ⊢
    change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp; omega
  have hapFmMsg : Apart frmM8 2840 msg 40 := by
    unfold Apart at hmsgAp ⊢
    change msg.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ msg.toNat at hmsgAp; omega
  -- 1) b0a
  let envA := Env.ofMachine m0 [(frmM8, 2840), (sig, 2264)]
  have hwfA : envA.WF := Env.wf_of
    ⟨⟨mapped_frmM8 hstk, hfrmM8Nw⟩, ⟨fun j hj => by change (m0.dmem.get? (sig + BitVec.ofNat 64 j)).isSome = true; rw [hsigB j (by omega)]; rfl, hsigNw⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmSig)
  have hmA : Match envA sB0a m0 := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hspM8, (BitVec.add_zero sig).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b0a_in_code (by decide) hp) vb_b0a hwfA nofun rfl hmA
    fun stA hmA' hpcA => ?_
  have hkeA : Kept m0.dmem stA.data.dmem := hmA'.kept hwfA
  have hsameA : SameOutside m0.dmem stA.data.dmem (InRange frmM8 2832) :=
    same_region hmA' hwfA (r := 0) (lim := 2832) rfl (by decide) (by decide)
  have hsameA_sb : SameOutside m0.dmem stA.data.dmem (InRange sb verifyBytesStack) := fun p hp' =>
    hsameA p (fun hf => hp' (by
      rw [inRange_iff (by omega)] at hf
      change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega))
  have hrspA : rspOf stA.data = frm := (hmA'.regs .rsp _ rfl).trans hfrmEq.symm
  have hpkRegA : stA.data.regs.get64 .rsi = pk := keep hmA hmA' .rsi rfl rfl
  have hmsgRegA : stA.data.regs.get64 .rdx = msg := keep hmA hmA' .rdx rfl rfl
  have hebpA : ∀ j < 4, byteOf (stA.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [hmA'.regs .rbp _ rfl]; sym_simp
    have hld := byteOf_load_bytesAt (env := envA) (r := 1) (off := 0) (n := 4) rfl hsigB (by decide) hj (by omega)
    simpa [Nat.zero_add] using hld
  have hfsA : FrameSaved m0 stA.data.dmem := by
    refine ⟨wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2784) rfl (by decide) rfl) (by sym_simp; rfl)),
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2792) rfl (by decide) rfl) (by sym_simp; rfl)),
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2800) rfl (by decide) rfl) (by sym_simp; rfl)),
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2808) rfl (by decide) rfl) (by sym_simp; rfl)),
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2816) rfl (by decide) rfl) (by sym_simp; rfl)),
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 2824) rfl (by decide) rfl) (by sym_simp; rfl)),
      fun j hj => by
        rw [show frm + BitVec.ofNat 64 (2824 + j) = frmM8 + BitVec.ofNat 64 (2832 + j) by
          rw [hfrmEq, addr_add, show 8 + (2824 + j) = 2832 + j by omega]]
        rw [mem_unch_frm hmA' hwfA (hr0 := rfl) hfrmM8Nw (by omega) (hall := by decide) (hno := fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)]
        simp only [envA, Env.ofMachine_mem0, hspM8, addr_add],
      wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 200) rfl (by decide) rfl) (by sym_simp; rfl))⟩
  have hsigW_A : WordAt stA.data.dmem (frm + 104#64) sig :=
    wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 112) rfl (by decide) rfl)
      (by sym_simp; exact BitVec.add_zero sig))
  have hpk20W_A : WordAt stA.data.dmem (frm + 1168#64) (pk + 20#64) :=
    wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmA' (r := 0) (o := 1176) rfl (by decide) rfl)
      (by sym_simp; rfl))
  have hrandA : ∀ j < 20, stA.data.dmem.get? (frmM8 + BitVec.ofNat 64 (552 + j)) =
      some (sigB.getD (4 + j) 0) := fun j hj => by
    have hmem := hmA'.mem 0 frmM8 2840 rfl (552 + j) (by omega)
    rw [hmem]
    by_cases h8 : j < 8
    · rw [show memByte envA _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envA (.load 1 4 8)) j) by interval_cases j <;> rfl]
      exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hsigB (by decide) h8 (by omega)])
    · by_cases h16 : j < 16
      · rw [show memByte envA _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envA (.load 1 12 8)) (j - 8)) by interval_cases j <;> rfl]
        exact congrArg some (by
          sym_simp; rw [byteOf_load_bytesAt rfl hsigB (by decide) (by omega) (by omega),
            show 12 + (j - 8) = 4 + j by omega])
      · rw [show memByte envA _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envA (.load 1 20 4)) (j - 16)) by interval_cases j <;> rfl]
        exact congrArg some (by
          sym_simp; rw [byteOf_load_bytesAt rfl hsigB (by decide) (by omega) (by omega),
            show 20 + (j - 16) = 4 + j by omega])
  -- 2) b0b
  let envB := Env.ofMachine stA.data [(frmM8, 2840), (pk, 40)]
  have hpkB_A : BytesAt stA.data.dmem pk pkB := fun j hj => by
    rw [hsameA_sb _ (by
      unfold NoWrap at hpkNw; unfold Apart at hpkAp
      change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3552 (pk + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact hpkB j hj
  have hwfB : envB.WF := Env.wf_of
    ⟨⟨fun j hj => hkeA _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
     ⟨fun j hj => by change (stA.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true; rw [hpkB_A j (by omega)]; rfl, hpkNw⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmPk)
  have hmB : Match envB sB0b stA.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrspA.trans hfrmEq, hpkRegA.trans (BitVec.add_zero pk).symm, trivial⟩ trivial trivial trivial
  have hpcA' : stA.pc = Host.addrOf (k + (VerifyBytes.b0Offset + 19)) := by
    simp only [PcOk] at hpcA; rw [hpcA, Nat.add_assoc]; rfl
  refine exec_at (infix_of b0b_in_code (by decide) hp) vb_b0b hwfB nofun hpcA' hmB
    fun stB hmB' hpcB => ?_
  have hkeB : Kept m0.dmem stB.data.dmem := fun p hp' => hmB'.kept hwfB p (hkeA p hp')
  have hsameB_A : SameOutside stA.data.dmem stB.data.dmem (InRange frmM8 612) :=
    same_region hmB' hwfB (r := 0) (lim := 612) rfl (by decide) (by decide)
  have hsameB_sb : SameOutside m0.dmem stB.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsameB_A p (fun hf => hp' (by
          rw [inRange_iff (by omega)] at hf
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsameA_sb p hp']
  have hnoB : ∀ o < 2840, (o < 136 ∨ 144 ≤ o) → (o < 572 ∨ 612 ≤ o) →
      stB.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = stA.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => mem_unch_frm hmB' hwfB (hr0 := rfl) hfrmM8Nw ho (hall := by decide) (hno := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  have hrspB : rspOf stB.data = frm := (hmB'.regs .rsp _ rfl).trans hfrmEq.symm
  have hmsgRegB : stB.data.regs.get64 .rdx = msg := (keep hmB hmB' .rdx rfl rfl).trans hmsgRegA
  have hebpB : ∀ j < 4, byteOf (stB.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [keep hmB hmB' .rbp rfl rfl]; exact hebpA j hj
  have hpkW_B : WordAt stB.data.dmem (frm + 128#64) pk :=
    wordAt_frm_of_m8 hfrmEq (wordAt_of_eq (wordAt_write hmB' (r := 0) (o := 136) rfl (by decide) rfl)
      (by sym_simp; exact BitVec.add_zero pk))
  have hpkCopyB : ∀ j < 40, stB.data.dmem.get? (frmM8 + BitVec.ofNat 64 (572 + j)) =
      some (pkB.getD j 0) := fun j hj => by
    have hmem := hmB'.mem 0 frmM8 2840 rfl (572 + j) (by omega)
    rw [hmem]
    by_cases h8 : j < 8
    · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 0 8)) j) by interval_cases j <;> rfl]
      exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) h8 (by omega), Nat.zero_add])
    · by_cases h16 : j < 16
      · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 8 8)) (j - 8)) by interval_cases j <;> rfl]
        exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) (by omega) (by omega), show 8 + (j - 8) = j by omega])
      · by_cases h20 : j < 20
        · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 16 4)) (j - 16)) by interval_cases j <;> rfl]
          exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) (by omega) (by omega), show 16 + (j - 16) = j by omega])
        · by_cases h28 : j < 28
          · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 20 8)) (j - 20)) by interval_cases j <;> rfl]
            exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) (by omega) (by omega), show 20 + (j - 20) = j by omega])
          · by_cases h36 : j < 36
            · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 28 8)) (j - 28)) by interval_cases j <;> rfl]
              exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) (by omega) (by omega), show 28 + (j - 28) = j by omega])
            · rw [show memByte envB _ 0 frmM8 (572 + j) = some (byteOf (Sym.eval envB (.load 1 36 4)) (j - 36)) by interval_cases j <;> rfl]
              exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hpkB_A (by decide) (by omega) (by omega), show 36 + (j - 36) = j by omega])
  -- 3) b0c
  let envC := Env.ofMachine stB.data [(frmM8, 2840), (msg, 40)]
  have hmsgB_B : BytesAt stB.data.dmem msg msgB := fun j hj => by
    rw [hsameB_sb _ (by
      unfold NoWrap at hmsgNw; unfold Apart at hmsgAp
      change msg.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ msg.toNat at hmsgAp
      change ¬ InRange sb 3552 (msg + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact hmsgB j hj
  have hwfC : envC.WF := Env.wf_of
    ⟨⟨fun j hj => hkeB _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
     ⟨fun j hj => by change (stB.data.dmem.get? (msg + BitVec.ofNat 64 j)).isSome = true; rw [hmsgB_B j (by omega)]; rfl, hmsgNw⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmMsg)
  have hmC : Match envC sB0c stB.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrspB.trans hfrmEq, hmsgRegB.trans (BitVec.add_zero msg).symm, trivial⟩ trivial trivial trivial
  have hpcB' : stB.pc = Host.addrOf (k + (VerifyBytes.b0Offset + 32)) := by
    simp only [PcOk] at hpcB; rw [hpcB, Nat.add_assoc]; rfl
  refine exec_at (infix_of b0c_in_code (by decide) hp) vb_b0c hwfC nofun hpcB' hmC
    fun stC hmC' hpcC => ?_
  have hkeC : Kept m0.dmem stC.data.dmem := fun p hp' => hmC'.kept hwfC p (hkeB p hp')
  have hsameC_B : SameOutside stB.data.dmem stC.data.dmem (InRange frmM8 672) :=
    same_region hmC' hwfC (r := 0) (lim := 672) rfl (by decide) (by decide)
  have hsameC_sb : SameOutside m0.dmem stC.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsameC_B p (fun hf => hp' (by
          rw [inRange_iff (by omega)] at hf
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsameB_sb p hp']
  have hnoC : ∀ o < 2840, (o < 612 ∨ 672 ≤ o) →
      stC.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = stB.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) :=
    fun o ho h1 => mem_unch_frm hmC' hwfC (hr0 := rfl) hfrmM8Nw ho (hall := by decide) (hno := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  have hrspC : rspOf stC.data = frm := (hmC'.regs .rsp _ rfl).trans hfrmEq.symm
  have hebpC : ∀ j < 4, byteOf (stC.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [keep hmC hmC' .rbp rfl rfl]; exact hebpB j hj
  have hbuf120_C : BytesAt stC.data.dmem (frm + 544#64)
      ((sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB) := by
    apply bytesAt_of_get?
    intro j hj
    have hlen : ((sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB).length = 120 := by
      simp [EthXmss.Model.Xmss.frame, EthXmss.Model.Xmss.context, hpkL, hmsgL, hsigL]
    have hj120 : j < 120 := hlen ▸ hj
    rw [show frm + 544#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (552 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (544 + j) = 552 + j by omega]]
    have hflat : ((sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB).getD j 0 =
        if j < 20 then sigB.getD (4 + j) 0
        else if j < 60 then pkB.getD (j - 20) 0
        else if j < 80 then EthXmss.Model.Xmss.frame.getD (j - 60) 0
        else msgB.getD (j - 80) 0 := by
      have hpkSplit : pkB.take 20 ++ pkB.drop 20 = pkB := List.take_append_drop 20 pkB
      rw [List.append_assoc ((sigB.drop 4).take 20), hpkSplit]
      have h1 : ((sigB.drop 4).take 20).length = 20 := by simp [hsigL]
      have h2 : (EthXmss.Model.Xmss.frame).length = 20 := rfl
      by_cases h20 : j < 20
      · simp only [h20, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [h1, hpkL, h2]; omega),
            List.getElem?_append_left (by simp [h1, hpkL]; omega),
            List.getElem?_append_left (by omega), List.getElem?_take_of_lt h20, List.getElem?_drop]
      · by_cases h60 : j < 60
        · simp only [h20, h60, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by simp [h1, hpkL, h2]; omega),
              List.getElem?_append_left (by simp [h1, hpkL]; omega),
              List.getElem?_append_right (by omega), h1]
        · by_cases h80 : j < 80
          · simp only [h20, h60, h80, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by simp [h1, hpkL, h2]; omega),
                List.getElem?_append_right (by simp [h1, hpkL]; omega)]
            simp [h1, hpkL]
          · simp only [h20, h60, h80, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp [h1, hpkL, h2]; omega)]
            simp [h1, hpkL, h2]
    rw [hflat]
    by_cases h20 : j < 20
    · simp only [h20, ↓reduceIte]
      rw [hnoC (552 + j) (by omega) (by omega), hnoB (552 + j) (by omega) (by omega) (by omega)]
      exact hrandA j h20
    · by_cases h60 : j < 60
      · simp only [h20, h60, ↓reduceIte]
        rw [hnoC (552 + j) (by omega) (by omega), show 552 + j = 572 + (j - 20) by omega]
        exact hpkCopyB (j - 20) (by omega)
      · by_cases h80 : j < 80
        · simp only [h20, h60, h80, ↓reduceIte]
          have hmem := hmC'.mem 0 frmM8 2840 rfl (552 + j) (by omega)
          rw [hmem, ← frame_bytes_x64]
          by_cases h8 : j < 68
          · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.lit 5573325903463453184)) (j - 60)) by interval_cases j <;> rfl]
            exact congrArg some (by
              sym_simp; rw [byteOf_lit64 _ (by omega)]
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_left (by simp [EthXmss.Protocol.KeccakHash.wordBytes]; omega),
                List.getElem?_append_left (by simp [EthXmss.Protocol.KeccakHash.wordBytes]; omega)]; rfl)
          · by_cases h16 : j < 76
            · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.lit 8515515479739749203)) (j - 68)) by interval_cases j <;> rfl]
              exact congrArg some (by
                sym_simp; rw [byteOf_lit64 _ (by omega)]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by simp [EthXmss.Protocol.KeccakHash.wordBytes]; omega),
                  List.getElem?_append_right (by simp [EthXmss.Protocol.KeccakHash.wordBytes]; omega)]
                simp [EthXmss.Protocol.KeccakHash.wordBytes, show j - 60 - 8 = j - 68 by omega])
            · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.lit 49)) (j - 76)) by interval_cases j <;> rfl]
              exact congrArg some (by
                sym_simp; rw [byteOf_lit32 _ (by omega)]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by simp [EthXmss.Protocol.KeccakHash.wordBytes]; omega)]
                simp [EthXmss.Protocol.KeccakHash.wordBytes, show j - 60 - 16 = j - 76 by omega])
        · simp only [h20, h60, h80, ↓reduceIte]
          have hmem := hmC'.mem 0 frmM8 2840 rfl (552 + j) (by omega)
          rw [hmem]
          by_cases h88 : j < 88
          · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.load 1 0 8)) (j - 80)) by interval_cases j <;> rfl]
            exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hmsgB_B (by decide) (by omega) (by omega), Nat.zero_add])
          · by_cases h96 : j < 96
            · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.load 1 8 8)) (j - 88)) by interval_cases j <;> rfl]
              exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hmsgB_B (by decide) (by omega) (by omega), show 8 + (j - 88) = j - 80 by omega])
            · by_cases h104 : j < 104
              · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.load 1 16 8)) (j - 96)) by interval_cases j <;> rfl]
                exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hmsgB_B (by decide) (by omega) (by omega), show 16 + (j - 96) = j - 80 by omega])
              · by_cases h112 : j < 112
                · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.load 1 24 8)) (j - 104)) by interval_cases j <;> rfl]
                  exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hmsgB_B (by decide) (by omega) (by omega), show 24 + (j - 104) = j - 80 by omega])
                · rw [show memByte envC _ 0 frmM8 (552 + j) = some (byteOf (Sym.eval envC (.load 1 32 8)) (j - 112)) by interval_cases j <;> rfl]
                  exact congrArg some (by sym_simp; rw [byteOf_load_bytesAt rfl hmsgB_B (by decide) (by omega) (by omega), show 32 + (j - 112) = j - 80 by omega])
  -- 4) b0d + memcpy
  let retAddrD := Host.addrOf (k + (VerifyBytes.b0Offset + 47) + b0d.length)
  have hnwMc : NoWrap (gotAddr "memcpy") 8 := (hgot.1 "memcpy" (by simp)).2.1
  have hapMc : Apart (gotAddr "memcpy") 8 sb (verifyBytesStack + 8) := (hgot.1 "memcpy" (by simp)).2.2.1
  have hapFmMc : Apart frmM8 2840 (gotAddr "memcpy") 8 := by
    unfold Apart at hapMc ⊢
    change (gotAddr "memcpy").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memcpy").toNat at hapMc; omega
  have hgotMc_C : ∀ j < 8, stC.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j) =
      some (byteOf (Labels.label "memcpy").toBitVec j) := fun j hj => by
    rw [hsameC_sb _ (by
      unfold NoWrap at hnwMc; unfold Apart at hapMc
      change (gotAddr "memcpy").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ (gotAddr "memcpy").toNat at hapMc
      change ¬ InRange sb 3552 (gotAddr "memcpy" + BitVec.ofNat 64 j)
      rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
    exact GotAt.byte hgot (l := "memcpy") (by simp) hj
  let envD := Env.ofMachine stC.data [(frmM8, 2840), (gotAddr "memcpy", 8)] (fun _ => 0) retAddrD.toBitVec
  have hwfD : envD.WF := Env.wf_of
    ⟨⟨fun j hj => hkeC _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩,
     ⟨fun j hj => by change (stC.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 j)).isSome = true; rw [hgotMc_C j hj]; rfl, hnwMc⟩, trivial⟩
    (List.pairwise_pair.mpr hapFmMc)
  have hmD : Match envD sB0d stC.data := by
    have hm0 := match_ofMachine (m := stC.data) (regions := [(frmM8, 2840), (gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := retAddrD.toBitVec) (sregions := [2840, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcpy", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrspC.trans hfrmEq, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
    intro j hj
    show stC.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memcpy").toBitVec j)
    rw [Nat.zero_add]; exact hgotMc_C j hj
  have hpcC' : stC.pc = Host.addrOf (k + (VerifyBytes.b0Offset + 47)) := by
    simp only [PcOk] at hpcC; rw [hpcC, Nat.add_assoc]; rfl
  refine exec_at (infix_of b0d_in_code (by decide) hp) vb_b0d hwfD (fun _ _ => rfl) hpcC' hmD
    fun stD hmD' hpcD => ?_
  have hkeD : Kept m0.dmem stD.data.dmem := fun p hp' => hmD'.kept hwfD p (hkeC p hp')
  have hsameD_C : SameOutside stC.data.dmem stD.data.dmem (InRange frmM8 8) :=
    same_region hmD' hwfD (r := 0) (lim := 8) rfl (by decide) (by decide)
  have hsameD_sb : SameOutside m0.dmem stD.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsameD_C p (fun hf => hp' (by
          rw [inRange_iff (by omega)] at hf
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsameC_sb p hp']
  have hrspD : rspOf stD.data = frmM8 := (hmD'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbxD : stD.data.regs.get64 .rbx = frm + 200#64 := by
    rw [hmD'.regs .rbx _ rfl]; sym_simp; rw [show envD.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdiD : stD.data.regs.get64 .rdi = frm + 200#64 := by
    rw [hmD'.regs .rdi _ rfl]; sym_simp; rw [show envD.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsiD : stD.data.regs.get64 .rsi = frm + 544#64 := by
    rw [hmD'.regs .rsi _ rfl]; sym_simp; rw [show envD.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrdxD : (stD.data.regs.get64 .rdx).toNat = 120 := by
    rw [hmD'.regs .rdx _ rfl]; sym_simp; rfl
  have hebpD : ∀ j < 4, byteOf (stD.data.regs.get64 .rbp) j = sigB.getD j 0 := fun j hj => by
    rw [keep hmD hmD' .rbp rfl rfl]; exact hebpC j hj
  have hfrmM8Sub8 : frmM8 - 8#64 = rspOf m0 - BitVec.ofNat 64 2840 := by
    change (rspOf m0 - 2832#64) - 8#64 = rspOf m0 - 2840#64; rw [BitVec.sub_sub]; rfl
  have hmcPre : XmssMemcpyPre stD.data :=
    ⟨⟨by rw [hrspD, hfrmM8N]; omega, by rw [hrspD, hfrmM8N]; omega, fun j hj => by
        rw [hrspD]; have := hstk.2.2 (712 + j) (by show 712 + j < 3552 + 8; omega)
        have heq : rspOf m0 - BitVec.ofNat 64 verifyBytesStack + BitVec.ofNat 64 (712 + j) =
            frmM8 - 8#64 + BitVec.ofNat 64 j := by
          rw [← addr_add, hfrmM8Sub8]; exact congrArg (· + BitVec.ofNat 64 j) (frame_sub_eq _ (n := 3552) (m := 2840) (by decide))
        rw [heq] at this; exact hkeD _ this⟩,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdiD, hrdxD]; intro j hj; rw [hfrmEq, addr_add, addr_add]; exact hkeD _ (mapped_frmM8 hstk _ (by omega)),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrsiD, hrdxD]; intro j hj; rw [hfrmEq, addr_add, addr_add]; exact hkeD _ (mapped_frmM8 hstk _ (by omega)),
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdiD, hrdxD]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrsiD, hrdxD]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdiD, hrsiD, hrdxD]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrdiD, hrdxD, show stackBelow stD.data 8 = frmM8 - 8#64 by unfold stackBelow; rw [hrspD]]
        unfold Apart; rw [add_toNat (by omega), sub_toNat (by omega)]; omega,
     by dsimp only [EthXmss.Model.X64.reg]; rw [hrsiD, hrdxD, show stackBelow stD.data 8 = frmM8 - 8#64 by unfold stackBelow; rw [hrspD]]
        unfold Apart; rw [add_toNat (by omega), sub_toNat (by omega)]; omega⟩
  refine call_then hpcD hmemcpy hmcPre fun st1 hpc1 hrsp1 hmcPost => ?_
  obtain ⟨_, hcop1, hsame1_D, hsav1⟩ := hmcPost
  dsimp only [EthXmss.Model.X64.reg] at hcop1 hsame1_D
  rw [hrdiD, hrsiD, hrdxD] at hcop1
  rw [hrdiD, hrdxD, show stackBelow stD.data 8 = frmM8 - 8#64 by unfold stackBelow; rw [hrspD]] at hsame1_D
  have hpc1' : st1.pc = Host.addrOf (k + VerifyBytes.b1Offset) := by
    rw [hpc1]; simp only [Nat.add_assoc]
    rw [show VerifyBytes.b0Offset + (47 + b0d.length) = VerifyBytes.b1Offset by decide]
  have hrsp1' : rspOf st1.data = frm := by rw [hrsp1, hrspD, hfrmEq]
  have hsame1_A : ∀ o < 2840, (o < 8 ∨ (8 ≤ o ∧ o < 136) ∨ (144 ≤ o ∧ o < 208) ∨ (328 ≤ o ∧ o < 572) ∨ 672 ≤ o) →
      (o ≥ 8) → st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = stA.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) := by
    intro o ho hrange hge8
    rw [hsame1_D _ (by
          rintro (h120 | h8)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
              add_toNat (by omega), add_toNat (by omega)] at h120; omega
          · rw [inRange_iff (by rw [sub_toNat (by omega)]; omega),
              sub_toNat (by omega), add_toNat (by omega)] at h8; omega),
        hsameD_C _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
        hnoC o ho (by omega), hnoB o ho (by omega) (by omega)]
  have hsame1_B : ∀ o < 2840, (o ≥ 8 ∧ (o < 208 ∨ 328 ≤ o) ∧ (o < 612 ∨ 672 ≤ o)) →
      st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = stB.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) := by
    intro o ho hrange
    rw [hsame1_D _ (by
          rintro (h120 | h8)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
              add_toNat (by omega), add_toNat (by omega)] at h120; omega
          · rw [inRange_iff (by rw [sub_toNat (by omega)]; omega),
              sub_toNat (by omega), add_toNat (by omega)] at h8; omega),
        hsameD_C _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
        hnoC o ho (by omega)]
  have liftW_A : ∀ {o : Nat} {v : BitVec 64}, (o = 104 ∨ o = 192 ∨ o = 1168 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
      WordAt stA.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st1.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [show frm + BitVec.ofNat 64 o + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (8 + o + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (o + j) = 8 + o + j by omega]]
    rw [hsame1_A (8 + o + j) (by omega) (by omega) (by omega),
      show frmM8 + BitVec.ofNat 64 (8 + o + j) = frm + BitVec.ofNat 64 o + BitVec.ofNat 64 j by
        rw [hfrmEq, addr_add, addr_add, show 8 + (o + j) = 8 + o + j by omega]]
    exact hw j (by simp [hj])
  refine .done _ ⟨hpc1', hrsp1', (hsav1.1 .rbx (by decide)).trans hrbxD,
    fun j hj => by rw [hsav1.1 .rbp (by decide)]; exact hebpD j hj,
    ⟨liftW_A (by omega) hfsA.1, liftW_A (by omega) hfsA.2.1, liftW_A (by omega) hfsA.2.2.1,
     liftW_A (by omega) hfsA.2.2.2.1, liftW_A (by omega) hfsA.2.2.2.2.1,
     liftW_A (by omega) hfsA.2.2.2.2.2.1,
     fun j hj => by
       rw [show frm + BitVec.ofNat 64 (2824 + j) = frmM8 + BitVec.ofNat 64 (2832 + j) by
         rw [hfrmEq, addr_add, show 8 + (2824 + j) = 2832 + j by omega]]
       rw [hsame1_A (2832 + j) (by omega) (by omega) (by omega),
         show frmM8 + BitVec.ofNat 64 (2832 + j) = frm + BitVec.ofNat 64 (2824 + j) by
           rw [hfrmEq, addr_add, show 8 + (2824 + j) = 2832 + j by omega]]
       exact hfsA.2.2.2.2.2.2.1 j hj,
     liftW_A (by omega) hfsA.2.2.2.2.2.2.2⟩,
    liftW_A (by omega) hsigW_A,
    fun j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [show frm + 128#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (136 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (128 + j) = 136 + j by omega]]
      rw [hsame1_B (136 + j) (by omega) (by omega),
        show frmM8 + BitVec.ofNat 64 (136 + j) = frm + 128#64 + BitVec.ofNat 64 j by
          rw [hfrmEq, addr_add, addr_add, show 8 + (128 + j) = 136 + j by omega]]
      exact hpkW_B j (by simp [hj]),
    liftW_A (by omega) hpk20W_A, ?_, ?_, fun p hp' => hsav1.2 p (hkeD p hp')⟩
  · have hlen120 : ((sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB).length = 120 := by
      simp [EthXmss.Model.Xmss.frame, EthXmss.Model.Xmss.context, hpkL, hmsgL, hsigL]
    intro j hj
    have hj120 : j < 120 := hlen120 ▸ hj
    have hc := hcop1 j (by simp [EthXmss.Model.X64.bytesOf, hj120])
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range] at hc
    rw [hc, hsameD_C _ (by
      rw [inRange_iff (by omega),
        show frm + 544#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (552 + j) by
          rw [hfrmEq, addr_add, addr_add, show 8 + (544 + j) = 552 + j by omega],
        add_toNat (by omega)]; omega)]
    rw [hbuf120_C j hj, Option.getD_some]
  · intro p hp'
    rw [hsame1_D p (by
          rintro (h120 | h8)
          · exact hp' (by
              rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
                add_toNat (by omega)] at h120
              change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)
          · exact hp' (by
              rw [inRange_iff (by rw [sub_toNat (by omega)]; omega),
                sub_toNat (by omega)] at h8
              change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsameD_sb p hp']

/-- Stage 1: runs `b0` + `memcpy(120)` + `b1` + `hash(124)` + `b2`, reaching `.LVerifyBytes_1`
with `messageDigest` at `frm+160..frm+192` and `sig[0..4]` at `frm+88..frm+92`. -/
theorem stage1_digest_spec (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost)
    (hhash : Spec (Labels.label Hash.entryLabel) Hash.HashPre Hash.HashPost)
    {pkB msgB sigB : List UInt8} (m0 : MachineData) (hpre : VerifyBytesPre pkB msgB sigB m0) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (sigB.take 4).reverse
    let md := messageDigest ((sigB.drop 4).take 20) (pkB.take 20) (pkB.drop 20) e msgB
    Eventually (step1 Host.exe) (fun st2 =>
      st2.pc = Host.addrOf (k + VerifyBytes.b3Offset) ∧
      rspOf st2.data = frm ∧
      st2.data.regs.get64 .rdx = 0#64 ∧
      st2.data.regs.get64 .rsi = 0#64 ∧
      FrameSaved m0 st2.data.dmem ∧
      WordAt st2.data.dmem (frm + 104#64) (m0.regs.get64 .rcx) ∧
      WordAt st2.data.dmem (frm + 128#64) (m0.regs.get64 .rsi) ∧
      WordAt st2.data.dmem (frm + 1168#64) (m0.regs.get64 .rsi + 20#64) ∧
      BytesAt st2.data.dmem (frm + 88#64) (sigB.take 4) ∧
      BytesAt st2.data.dmem (frm + 160#64) md ∧
      SameOutside m0.dmem st2.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st2.data.dmem)
      { pc := Host.addrOf (k + VerifyBytes.entryOffset), data := m0 } := by
  obtain ⟨hpkL, hmsgL, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, hgot, _⟩ := id hpre
  have ⟨hsbN, hfrmN, hfrmM8N, hsbNw, hfrmNw, hfrmM8Nw, hfrmEq, hspM8, hspEq⟩ := frame_arith hstk
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  set frmM8 := stackBelow m0 (vbFrameSize + 8)
  have hsp3552 : 3552 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  refine Eventually.bind (stage1a_spec hp hmemcpy m0 hpre)
    fun st1 ⟨hpc1, hrsp1, hrbx1, hebp1, hfs1, hsigW1, hpkW1, hpk20W1, hdig120_1, hsame1, hke1⟩ => ?_
  let retAddr1 := Host.addrOf (k + VerifyBytes.b1Offset + VerifyBytes.b1.length)
  let env1 := Env.ofMachine st1.data [(frmM8, 2840)] (fun _ => 0) retAddr1.toBitVec
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun j hj => hke1 _ (mapped_frmM8 hstk j hj), hfrmM8Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1 : Match env1 sB1 st1.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp1.trans hfrmEq, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b1_in_code (by decide) hp) vb_b1 hwf1 (fun _ _ => rfl) hpc1 hm1
    fun st1b hm1b hpc1b => ?_
  have hke1b : Kept m0.dmem st1b.data.dmem := fun p hp' => hm1b.kept hwf1 p (hke1 p hp')
  have hsame1b_1 : SameOutside st1.data.dmem st1b.data.dmem (InRange frmM8 332) :=
    same_region hm1b hwf1 (r := 0) (lim := 332) rfl (by decide) (by decide)
  have hno1b : ∀ o < 2840, (8 ≤ o) → (o < 96 ∨ 100 ≤ o) → (o < 328 ∨ 332 ≤ o) →
      st1b.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 h3 => mem_unch_frm hm1b hwf1 (hr0 := rfl) hfrmM8Nw ho (hall := by decide) (hno := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> dsimp only <;> omega)
  have hsame1b_sb : SameOutside m0.dmem st1b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame1b_1 p (fun hf => hp' (by
          rw [inRange_iff (by omega)] at hf
          change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsame1 p hp']
  have hrsp1b : rspOf st1b.data = frmM8 := (hm1b.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi1b : st1b.data.regs.get64 .rdi = frm + 160#64 := by
    rw [hm1b.regs .rdi _ rfl]; sym_simp; rw [show env1.base 0 = frmM8 from rfl, hfrmEq, BitVec.add_assoc]; rfl
  have hrsi1b : st1b.data.regs.get64 .rsi = frm + 200#64 :=
    (hm1b.regs .rsi _ rfl).trans (by sym_simp; exact hrbx1)
  have hsig4_88 : BytesAt st1b.data.dmem (frm + 88#64) (sigB.take 4) := by
    apply bytesAt_of_get?; intro j hj
    have hj4 : j < 4 := by simp [hsigL] at hj; exact hj
    rw [show frm + 88#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (96 + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (88 + j) = 96 + j by omega]]
    rw [hm1b.mem 0 frmM8 2840 rfl (96 + j) (by omega)]
    rw [show memByte env1 _ 0 frmM8 (96 + j) = some (byteOf (Sym.eval env1 (.un .trunc .W32 (.reg .rbp))) j) by interval_cases j <;> rfl]
    rw [byteOf_trunc32_reg hj4]
    simp only [env1, Env.ofMachine_regs, hebp1 j hj4, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj4]
  have hdig124_1b : BytesAt st1b.data.dmem (frm + 200#64)
      (digestInput ((sigB.drop 4).take 20) (pkB.take 20) (pkB.drop 20) (u32Of (sigB.take 4).reverse) msgB) := by
    unfold digestInput
    rw [be32_u32Of_reverse (by simp [hsigL])]
    have hlen120 : ((sigB.drop 4).take 20 ++ pkB.take 20 ++ pkB.drop 20 ++ EthXmss.Model.Xmss.frame ++ msgB).length = 120 := by
      simp [EthXmss.Model.Xmss.frame, EthXmss.Model.Xmss.context, hpkL, hmsgL, hsigL]
    apply bytesAt_append
    · intro j hj
      have hj120 : j < 120 := hlen120 ▸ hj
      rw [show frm + 200#64 + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (208 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (200 + j) = 208 + j by omega]]
      rw [hno1b (208 + j) (by omega) (by omega) (by omega) (by omega),
        show frmM8 + BitVec.ofNat 64 (208 + j) = frm + 200#64 + BitVec.ofNat 64 j by
          rw [hfrmEq, addr_add, addr_add, show 8 + (200 + j) = 208 + j by omega]]
      exact hdig120_1 j hj
    · rw [hlen120, addr_add]; apply bytesAt_of_get?; intro j hj
      have hj4 : j < 4 := by simp [hsigL] at hj; exact hj
      rw [show frm + BitVec.ofNat 64 (200 + 120) + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (328 + j) by
        rw [hfrmEq, addr_add, addr_add, show 8 + (200 + 120 + j) = 328 + j by omega]]
      rw [hm1b.mem 0 frmM8 2840 rfl (328 + j) (by omega)]
      rw [show memByte env1 _ 0 frmM8 (328 + j) = some (byteOf (Sym.eval env1 (.un .trunc .W32 (.reg .rbp))) j) by interval_cases j <;> rfl]
      rw [byteOf_trunc32_reg hj4]
      simp only [env1, Env.ofMachine_regs, hebp1 j hj4, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj4]
  have hsbHash : stackBelow st1b.data Hash.hashStack = sb := by
    unfold stackBelow; rw [hrsp1b]
    change (rspOf m0 - 2832#64) - 720#64 = rspOf m0 - 3552#64; rw [BitVec.sub_sub]; rfl
  have hhashPre : Hash.HashPre st1b.data := by
    refine ⟨⟨by show 720 ≤ (rspOf st1b.data).toNat; rw [hrsp1b, hfrmM8N]; omega, by rw [hrsp1b, hfrmM8N]; omega, fun j hj => by
        rw [show rspOf st1b.data - BitVec.ofNat 64 Hash.hashStack = sb from hsbHash]
        exact hke1b _ (hstk.2.2 j (by change j < 720 + 8 at hj; show j < 3552 + 8; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by
          rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
            Native.Keccak.Proof.length_wordsBytes]; rfl
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hsame1b_sb _ (by
          unfold NoWrap at hrcNw; unfold Apart at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ xmssRcAddr.toNat at hrcAp
          change ¬ InRange sb 3552 (xmssRcAddr + BitVec.ofNat 64 j)
          rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbHash]; unfold Apart at hrcAp ⊢
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ xmssRcAddr.toNat at hrcAp
          change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ xmssRcAddr.toNat; omega⟩,
      gotAt_callee hstk hsame1b_sb hgot hrsp1b (by decide) (by decide) (fun _ _ _ hp => nomatch hp),
      by rw [hrsi1b]; intro j hj; rw [hfrmEq, addr_add, addr_add]; exact hke1b _ (mapped_frmM8 hstk _ (by omega)),
      by rw [hrsi1b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrsi1b, hsbHash]; unfold Apart; rw [add_toNat (by omega)]
         change frm.toNat + 200 + 124 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ frm.toNat + 200; omega,
      by rw [hrdi1b]; intro j hj; rw [hfrmEq, addr_add, addr_add]; exact hke1b _ (mapped_frmM8 hstk _ (by omega)),
      by rw [hrdi1b]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hrdi1b, hsbHash]; unfold Apart; rw [add_toNat (by omega)]
         change frm.toNat + 160 + 32 ≤ sb.toNat ∨ sb.toNat + (720 + 8) ≤ frm.toNat + 160; omega⟩
  refine call_then hpc1b hhash hhashPre fun st1c hpc1c hrsp1c hhashPost => ?_
  obtain ⟨hmd1c, hsame1c_1b, hsav1c⟩ := hhashPost
  rw [hrdi1b, hrsi1b] at hmd1c; rw [hrdi1b, hsbHash] at hsame1c_1b
  have hbytes124 : EthXmss.Model.X64.bytesOf st1b.data.dmem (frm + 200#64) 124 =
      digestInput ((sigB.drop 4).take 20) (pkB.take 20) (pkB.drop 20) (u32Of (sigB.take 4).reverse) msgB := by
    have hlen : (digestInput ((sigB.drop 4).take 20) (pkB.take 20) (pkB.drop 20) (u32Of (sigB.take 4).reverse) msgB).length = 124 := by
      simp [digestInput, EthXmss.Model.Xmss.frame, EthXmss.Model.Xmss.context, length_be32, hpkL, hmsgL, hsigL]
    have := bytesOf_of_bytesAt hdig124_1b; rwa [hlen] at this
  rw [hbytes124] at hmd1c
  have hpc2 : st1c.pc = Host.addrOf (k + VerifyBytes.b2Offset) := by
    rw [hpc1c]; simp only [Nat.add_assoc]
    rw [show VerifyBytes.b1Offset + VerifyBytes.b1.length = VerifyBytes.b2Offset by decide]
  refine exec_at (infix_of VerifyBytes.b2_in_code (by decide) hp) vb_b2 (Env.wf_nil _) nofun hpc2
    (match_nil _) fun st2 hm2 hpc2' => ?_
  have hd2 : st2.data.dmem = st1c.data.dmem := hm2.dmem_eq (Env.wf_nil _) (by decide)
  have hsame1c_1 : ∀ o < 2840, (8 ≤ o) → (o < 96 ∨ 100 ≤ o) → (o < 168 ∨ 200 ≤ o) → (o < 328 ∨ 332 ≤ o) →
      st1c.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) = st1.data.dmem.get? (frmM8 + BitVec.ofNat 64 o) := by
    intro o ho h1 h2 h3 h4
    rw [hsame1c_1b _ (by
          rintro (h160 | hsb)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
              add_toNat (by omega), add_toNat (by omega)] at h160; omega
          · change InRange sb 720 _ at hsb
            rw [inRange_iff (by omega), add_toNat (by omega)] at hsb; omega),
        hno1b o ho h1 h2 h4]
  have liftW_1 : ∀ {o : Nat} {v : BitVec 64}, (o = 104 ∨ o = 128 ∨ o = 192 ∨ o = 1168 ∨ (2776 ≤ o ∧ o ≤ 2816)) →
      WordAt st1.data.dmem (frm + BitVec.ofNat 64 o) v → WordAt st2.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj; rw [hd2]
    rw [show frm + BitVec.ofNat 64 o + BitVec.ofNat 64 j = frmM8 + BitVec.ofNat 64 (8 + o + j) by
      rw [hfrmEq, addr_add, addr_add, show 8 + (o + j) = 8 + o + j by omega]]
    rw [hsame1c_1 (8 + o + j) (by omega) (by omega) (by omega) (by omega) (by omega),
      show frmM8 + BitVec.ofNat 64 (8 + o + j) = frm + BitVec.ofNat 64 o + BitVec.ofNat 64 j by
        rw [hfrmEq, addr_add, addr_add, show 8 + (o + j) = 8 + o + j by omega]]
    exact hw j (by simp [hj])
  refine .done _ ⟨by simp only [PcOk] at hpc2'; rw [hpc2', Nat.add_assoc,
        show VerifyBytes.b2Offset + VerifyBytes.b2.length = VerifyBytes.b3Offset by decide],
    (keep (match_nil _) hm2 .rsp rfl rfl).trans (by change rspOf st1c.data = frm; rw [hrsp1c, hrsp1b, hfrmEq]),
    by rw [hm2.regs .rdx _ rfl]; sym_simp,
    by rw [hm2.regs .rsi _ rfl]; sym_simp,
    ⟨liftW_1 (by omega) hfs1.1, liftW_1 (by omega) hfs1.2.1, liftW_1 (by omega) hfs1.2.2.1,
     liftW_1 (by omega) hfs1.2.2.2.1, liftW_1 (by omega) hfs1.2.2.2.2.1,
     liftW_1 (by omega) hfs1.2.2.2.2.2.1,
     fun j hj => by
       rw [hd2, show frm + BitVec.ofNat 64 (2824 + j) = frmM8 + BitVec.ofNat 64 (2832 + j) by
         rw [hfrmEq, addr_add, show 8 + (2824 + j) = 2832 + j by omega]]
       rw [hsame1c_1 (2832 + j) (by omega) (by omega) (by omega) (by omega) (by omega),
         show frmM8 + BitVec.ofNat 64 (2832 + j) = frm + BitVec.ofNat 64 (2824 + j) by
           rw [hfrmEq, addr_add, show 8 + (2824 + j) = 2832 + j by omega]]
       exact hfs1.2.2.2.2.2.2.1 j hj,
     liftW_1 (by omega) hfs1.2.2.2.2.2.2.2⟩,
    liftW_1 (by omega) hsigW1, liftW_1 (by omega) hpkW1, liftW_1 (by omega) hpk20W1,
    fun j hj => by
      have hj4 : j < 4 := by simp [hsigL] at hj; exact hj
      unfold NoWrap at hsbNw hfrmNw
      have h88N : (frm + 88#64).toNat = frm.toNat + 88 := add_toNat (by omega)
      rw [hd2, hsame1c_1b _ (by
        rintro (h160 | hsb)
        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega), h88N] at h160; omega
        · change InRange sb 720 _ at hsb
          rw [inRange_iff (by omega), add_toNat (by omega), h88N] at hsb; omega)]
      exact hsig4_88 j hj,
    by rw [hd2]; exact hmd1c,
    fun p hp' => by
      rw [hd2, hsame1c_1b p (by
        rintro (h160 | hsb)
        · exact hp' (by
            rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
              add_toNat (by omega)] at h160
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)
        · exact hp' (by
            change InRange sb 720 p at hsb
            rw [inRange_iff (by omega)] at hsb
            change InRange sb 3552 p; rw [inRange_iff (by omega)]; omega)),
        hsame1b_sb p hp'],
    fun p hp' => by rw [hd2]; exact hsav1c.2 p (hke1b p hp')⟩

/-- Stage 2: `.LVerifyBytes_1` (`b3`, 40 iterations) unpacks the first 20 bytes of `md` at `frm+160`
into the 80 digits `digits md` at `frm+200..frm+280`, arriving at `b4Offset`. -/
theorem stage2_digits_spec (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {md : List UInt8} {st0 : MachineState}
    (hstk : StackOk m0 verifyBytesStack) (hmdL : md.length = 32)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b3Offset))
    (hrsp0 : rspOf st0.data = stackBelow m0 vbFrameSize)
    (hrdx0 : st0.data.regs.get64 .rdx = 0#64)
    (hrsi0 : st0.data.regs.get64 .rsi = 0#64)
    (hmd0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 160#64) md)
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b4Offset) ∧
      rspOf st.data = frm ∧
      BytesAt st.data.dmem (frm + 200#64) (digits md) ∧
      SameOutside st0.data.dmem st.data.dmem (InRange (frm + 200#64) 80) ∧
      Kept st0.data.dmem st.data.dmem) st0 := by
  have ⟨_, hfrmN, _, _, hfrmNw, _, _, _, _⟩ := frame_arith hstk
  unfold NoWrap at hfrmNw
  set frm := stackBelow m0 vbFrameSize
  have h200Nw : NoWrap (frm + 200#64) 80 := by unfold NoWrap; rw [add_toNat (by omega)]; omega
  let Inv (q : Nat) (st : MachineState) : Prop :=
    st.pc = Host.addrOf (k + VerifyBytes.b3Offset) ∧ q < 40 ∧
    rspOf st.data = frm ∧
    st.data.regs.get64 .rsi = BitVec.ofNat 64 (2 * q) ∧
    low .W8 (st.data.regs.get64 .rdx) = BitVec.ofNat 8 (4 * q) ∧
    (∀ j < 2 * q, st.data.dmem.get? (frm + 200#64 + BitVec.ofNat 64 j) = some ((digits md).getD j 0)) ∧
    SameOutside st0.data.dmem st.data.dmem (InRange (frm + 200#64) (2 * q)) ∧
    Kept st0.data.dmem st.data.dmem
  have step : ∀ q st, Inv q st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + VerifyBytes.b4Offset) ∧ rspOf st'.data = frm ∧
          BytesAt st'.data.dmem (frm + 200#64) (digits md) ∧
          SameOutside st0.data.dmem st'.data.dmem (InRange (frm + 200#64) 80) ∧
          Kept st0.data.dmem st'.data.dmem) ∨ Inv (q + 1) st') st := by
    intro q st ⟨hpc, hlt, hrsp, hrsi, hrdx, hdig, hsame, hkept⟩
    let pSrc := frm + BitVec.ofNat 64 (160 + q / 2)
    let pDst := frm + BitVec.ofNat 64 (200 + 2 * q)
    have hpSrcN : pSrc.toNat = frm.toNat + (160 + q / 2) := add_toNat (by omega)
    have hpDstN : pDst.toNat = frm.toNat + (200 + 2 * q) := add_toNat (by omega)
    have hsrcNw : NoWrap pSrc 1 := by unfold NoWrap; omega
    have hdstNw : NoWrap pDst 2 := by unfold NoWrap; omega
    let env := Env.ofMachine st.data [(pSrc, 1), (pDst, 2)]
    have hwf : env.WF := Env.wf_of
      ⟨⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact hkept _ (hke0 _ (mapped_frm hstk _ (by omega))), hsrcNw⟩,
       ⟨fun j hj => by rw [addr_add]; exact hkept _ (hke0 _ (mapped_frm hstk _ (by omega))), hdstNw⟩, trivial⟩
      (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
    have hm : Match env sB3 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨by sym_simp
          simp only [Env.ofMachine_regs, Env.ofMachine_regions, hrsi, Env.base,
            List.getElem?_cons_zero, Option.map_some, Option.getD_some, pSrc]
          rw [show st.data.regs.get64 .rsp = frm from hrsp, show shiftCount Width.W64 2#64 = 2 from rfl]
          rw [show (BitVec.ofNat 64 (2 * q)).ushiftRight 2 = BitVec.ofNat 64 (q / 2) by
            apply BitVec.eq_of_toNat_eq
            change ((2 * q) % 2 ^ 64) >>> 2 = (q / 2) % 2 ^ 64
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega]
          rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (q / 2)), ← BitVec.ofNat_add]
          exact (BitVec.add_zero _).symm,
       by sym_simp
          simp only [Env.ofMachine_regs, Env.ofMachine_regions, hrsi, Env.base,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some, pDst]
          rw [show st.data.regs.get64 .rsp = frm from hrsp, BitVec.ofNat_add,
            BitVec.add_comm (200#64 : BitVec 64), ← BitVec.add_assoc frm,
            BitVec.add_assoc (frm + BitVec.ofNat 64 (2 * q)),
            show (200#64 : BitVec 64) + BitVec.ofInt 64 (-200) = 0#64 by decide, BitVec.add_zero], trivial⟩
    refine exec_at (infix_of VerifyBytes.b3_in_code (by decide) hp) vb_b3 hwf nofun hpc hm
      fun st' hm' hpc' => ?_
    have hrsp' : rspOf st'.data = frm := (keep hm hm' .rsp rfl rfl).trans hrsp
    have hrsi' : st'.data.regs.get64 .rsi = BitVec.ofNat 64 (2 * (q + 1)) := by
      rw [hm'.regs .rsi _ rfl]; sym_simp
      rw [show env.regs .rsi = BitVec.ofNat 64 (2 * q) from hrsi,
        BitVec.add_comm, ← BitVec.ofNat_add, show 2 * q + 2 = 2 * (q + 1) by omega]
    have hrdx' : low .W8 (st'.data.regs.get64 .rdx) = BitVec.ofNat 8 (4 * (q + 1)) := by
      have h' := hm'.regs .rdx _ rfl; rw [h']
      simp only [Sym.eval, BinOp.apply, low8_replaceLow, low8_ext8]
      change low .W8 4#64 + low .W8 (st.data.regs.get64 .rdx) = BitVec.ofNat 8 (4 * (q + 1))
      rw [hrdx, show low .W8 4#64 = 4#8 from rfl, BitVec.add_comm, ← BitVec.ofNat_add,
        show 4 * q + 4 = 4 * (q + 1) by omega]
    have hkept' : Kept st0.data.dmem st'.data.dmem := fun p hp' => hm'.kept hwf p (hkept p hp')
    have hsame'_s : SameOutside st.data.dmem st'.data.dmem (InRange pDst 2) :=
      same_region hm' hwf (r := 1) (lim := 2) rfl (by decide) (by decide)
    have h200N : (frm + 200#64).toNat = frm.toNat + 200 := add_toNat (by omega)
    have hsame' : SameOutside st0.data.dmem st'.data.dmem (InRange (frm + 200#64) (2 * (q + 1))) := fun p hp' => by
      rw [hsame'_s p (fun h2 => hp' (by
            rw [inRange_iff hdstNw, hpDstN] at h2
            rw [inRange_iff (by omega), h200N]; omega)),
          hsame p (fun hq => hp' (by
            rw [inRange_iff (by omega)] at hq
            rw [inRange_iff (by omega)]; omega))]
    have hsrcByte : env.load 0 0 1 = BitVec.ofNat 64 (md.getD (q / 2) 0).toNat := by
      rw [load1_eq env rfl]; simp only [env, Env.ofMachine_mem0, BitVec.add_zero]
      rw [hsame _ (by
        rw [inRange_iff (by omega), hpSrcN, h200N]; omega)]
      rw [show pSrc = frm + 160#64 + BitVec.ofNat 64 (q / 2) by simp [pSrc, addr_add],
        get?_of_bytesAt hmd0 (by omega), Option.getD_some]
    have hpair := unpack_pair_byte (md.getD (q / 2) 0) q hlt
    have hdig0 : st'.data.dmem.get? pDst = some ((digits md).getD (2 * q) 0) := by
      have hm0 := hm'.mem 1 pDst 2 rfl 0 (by decide)
      rw [BitVec.add_zero] at hm0; rw [hm0]
      simp only [memByte, findWrite, Nat.zero_le, show (0 : Nat) < 0 + 1 by decide, and_self,
        ↓reduceIte, Nat.sub_zero, show ¬(1 ≤ 0) by decide, false_and, and_false]
      congr 1; rw [byteOf0_eq_low8]
      simp only [Sym.eval, UnOp.apply, BinOp.apply, shiftCount, shiftMask, low8_ext8,
        low8_ext32, low8_replaceLow, setWidth8_low32_replaceLow, hsrcByte,
        show env.regs .rdx = st.data.regs.get64 .rdx from rfl]
      rw [show (low .W32 (st.data.regs.get64 .rdx)).setWidth 8 = low .W8 (st.data.regs.get64 .rdx) by
            apply BitVec.eq_of_toNat_eq; simp [low],
        hrdx, show ((low .W8 (BitVec.ofNat 64 (md.getD (q / 2) 0).toNat)).setWidth 32).setWidth 8 =
            BitVec.ofNat 8 (md.getD (q / 2) 0).toNat by
            apply BitVec.eq_of_toNat_eq; simp [low]]
      rw [show low .W8 4#64 = 4#8 from rfl, show low .W8 6#64 = 6#8 from rfl,
        show low .W8 3#64 = 3#8 from rfl, getD_digits md (by omega), show 2 * q / 4 = q / 2 by omega]
      exact hpair.1
    have hdig1 : st'.data.dmem.get? (pDst + 1#64) = some ((digits md).getD (2 * q + 1) 0) := by
      have hm1 := hm'.mem 1 pDst 2 rfl 1 (by decide)
      rw [hm1]
      simp only [memByte, findWrite, Nat.le_refl, show (1 : Nat) < 1 + 1 by decide, and_self,
        ↓reduceIte, Nat.sub_self]
      congr 1; rw [byteOf0_eq_low8]
      simp only [Sym.eval, UnOp.apply, BinOp.apply, shiftCount, shiftMask, low8_ext8,
        low8_ext32, low8_replaceLow, setWidth8_low32_replaceLow, hsrcByte,
        show env.regs .rdx = st.data.regs.get64 .rdx from rfl]
      rw [show (low .W32 (st.data.regs.get64 .rdx)).setWidth 8 = low .W8 (st.data.regs.get64 .rdx) by
            apply BitVec.eq_of_toNat_eq; simp [low],
        hrdx, show ((low .W8 (BitVec.ofNat 64 (md.getD (q / 2) 0).toNat)).setWidth 32).setWidth 8 =
            BitVec.ofNat 8 (md.getD (q / 2) 0).toNat by
            apply BitVec.eq_of_toNat_eq; simp [low]]
      rw [show low .W8 4#64 = 4#8 from rfl, show low .W8 3#64 = 3#8 from rfl,
        getD_digits md (by omega), show (2 * q + 1) / 4 = q / 2 by omega]
      exact hpair.2
    have hdig' : ∀ j < 2 * (q + 1), st'.data.dmem.get? (frm + 200#64 + BitVec.ofNat 64 j) =
        some ((digits md).getD j 0) := fun j hj => by
      by_cases hj1 : j < 2 * q
      · rw [hsame'_s _ (by
          rw [inRange_iff hdstNw, hpDstN, addr_add, add_toNat (by omega)]; omega)]
        exact hdig j hj1
      · by_cases heq : j = 2 * q
        · subst heq; rwa [addr_add]
        · have hj2 : j = 2 * q + 1 := by omega
          subst hj2; rwa [addr_add, show 200 + (2 * q + 1) = (200 + 2 * q) + 1 by omega, ← addr_add]
    have hcond : SBool.eval env (SBool.cmp CmpOp.eq Width.W64 (Sym.bin BinOp.add Width.W64 (Sym.lit 2) (Sym.reg Reg64.rsi)) (Sym.lit 80)).not =
        !decide (q + 1 = 40) := by
      sym_simp; rw [show env.regs .rsi = BitVec.ofNat 64 (2 * q) from hrsi,
        BitVec.add_comm, ← BitVec.ofNat_add, show 2 * q + 2 = 2 * (q + 1) by omega]
      by_cases h40 : q + 1 = 40
      · rw [h40]; decide
      · simp only [h40, decide_false, Bool.not_false, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
    simp only [PcOk] at hpc'; rw [hcond] at hpc'
    by_cases h40 : q + 1 = 40
    · simp only [h40, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
      rw [h40] at hdig' hsame'
      exact .done _ (.inl ⟨by rw [hpc', Nat.add_assoc,
          show VerifyBytes.b3Offset + VerifyBytes.b3.length = VerifyBytes.b4Offset by decide],
        hrsp', bytesAt_of_get? (fun j hj => hdig' j (by simpa [length_digits] using hj)), hsame', hkept'⟩)
    · simp only [h40, decide_false, Bool.not_false, ↓reduceIte] at hpc'
      exact .done _ (.inr ⟨hpc'.trans (hp.label VerifyBytes.label_1_at), by omega,
        hrsp', hrsi', hrdx', hdig', hsame', hkept'⟩)
  exact Sym.loop (fun μ st => ∃ q, μ = 40 - q ∧ Inv q st)
    (fun _ _ ⟨q, _, hI⟩ => Eventually.mono (step q _ hI) fun st' h =>
      h.imp_right fun h' => ⟨40 - (q + 1), by have := hI.2.1; omega, q + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc0, by decide, hrsp0, hrsi0, by rw [hrdx0]; rfl,
      fun _ hj => absurd hj (by omega), fun _ _ => rfl, fun _ h => h⟩⟩

end

end EthXmss.Proofs.X64.VerifyBytes

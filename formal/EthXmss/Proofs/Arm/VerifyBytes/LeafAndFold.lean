module

public import EthXmss.Proofs.Arm.VerifyBytes.Chains

/-!
# Stages 5–6 of AArch64 `verify_bytes`: WOTS leaf hash (`b31..b36`), Merkle fold (`b37..b43`), and root `memcmp` (`b44..b45`)
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym
open EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

public section

private theorem toNat_take_eq {w n : Nat} (x : BitVec n) : (x.take w).toNat = x.toNat % 2 ^ w := by
  simp [BitVec.take]

/-- `ubfm 1 31` (`lsr #1` in W32) shifts a 32-bit natural right by 1. -/
private theorem ubfm1_31_nat {x : Nat} (hx : x < 2 ^ 32) :
    UnOp.apply (.ubfm 1 31) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x >>> 1) := by
  have h1 : x < 4294967296 := hx
  have h2 : x < 18446744073709551616 := lt_trans h1 (by decide)
  have h3 : x / 2 < 2147483648 := by omega
  have h4 : x / 2 < 4294967296 := by omega
  have h5 : x / 2 < 18446744073709551616 := lt_trans h4 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, evalUBFM, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth,
    toNat_take_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, RegWidth.bits,
    MemWidth.bits, Nat.reducePow, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, ge_iff_le,
    show (1 : Nat) ≤ 31 from by decide, ↓reduceIte, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5]

private theorem add_w32_one {z : Nat} (hz : z < 64) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 z) 1#64 = BitVec.ofNat 64 (z + 1) := by
  have h1 : z < 4294967296 := by omega
  have h2 : z < 18446744073709551616 := lt_trans h1 (by decide)
  have h3 : z + 1 < 4294967296 := by omega
  have h4 : z + 1 < 18446744073709551616 := lt_trans h3 (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth,
    toNat_take_eq, BitVec.toNat_add, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits,
    Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]

private theorem sub_w64_20 {z : Nat} (hz : z < 32) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (640 - 20 * z)) 20#64 =
      BitVec.ofNat 64 (640 - 20 * (z + 1)) := by
  have h1 : 640 - 20 * z < 18446744073709551616 := lt_trans (show 640 - 20 * z < 1000 by omega) (by decide)
  have h2 : 640 - 20 * (z + 1) < 18446744073709551616 := lt_trans (show 640 - 20 * (z + 1) < 1000 by omega) (by decide)
  have h3 : (18446744073709551616 - 20 + (640 - 20 * z)) % 18446744073709551616 =
      640 - 20 * (z + 1) := by
    have heq : 18446744073709551616 - 20 + (640 - 20 * z) =
        18446744073709551616 + (640 - 20 * (z + 1)) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, toNat_take_eq, BitVec.toNat_sub, BitVec.toNat_ofNat,
    RegWidth.bits, MemWidth.bits, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1, h3, Nat.mod_eq_of_lt h2]

private theorem and1_eq0_flag {v : Nat} (hv : v < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 v) 1#64) 0#64 =
      decide (v &&& 1 = 0) := by
  have hv32 : v < 4294967296 := hv
  have hv64 : v < 18446744073709551616 := lt_trans hv32 (by decide)
  have hval : BinOp.apply .and .W32 (BitVec.ofNat 64 v) 1#64 = BitVec.ofNat 64 (v % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_take_eq,
      BitVec.toNat_and, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt hv64, Nat.mod_eq_of_lt hv32, Nat.and_two_pow_sub_one_eq_mod (n := 1)]
  rw [hval, Nat.and_two_pow_sub_one_eq_mod (n := 1)]
  have hcases : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hcases with h | h <;> rw [h] <;> decide

/-- `byteOf (UnOp.apply .rev .W32 (BitVec.ofNat 64 x)) j` equals `(be32 x.toUInt32).getD j 0` for `x < 2^32`, `j < 4`. -/
private theorem byteOf_rev32_ofNat {x : Nat} (hx : x < 2 ^ 32) {j : Nat} (hj : j < 4) :
    byteOf (UnOp.apply .rev .W32 (BitVec.ofNat 64 x)) j = (be32 x.toUInt32).getD j 0 := by
  let b0 := UInt8.ofNat (x % 256)
  let b1 := UInt8.ofNat (x / 256 % 256)
  let b2 := UInt8.ofNat (x / 65536 % 256)
  let b3 := UInt8.ofNat (x / 16777216 % 256)
  have hb0 : b0.toNat = x % 256 := by simp [b0, UInt8.toNat_ofNat']
  have hb1 : b1.toNat = x / 256 % 256 := by simp [b1, UInt8.toNat_ofNat']
  have hb2 : b2.toNat = x / 65536 % 256 := by simp [b2, UInt8.toNat_ofNat']
  have hb3 : b3.toNat = x / 16777216 % 256 := by simp [b3, UInt8.toNat_ofNat']
  have hp4 : pack4 b0 b1 b2 b3 = BitVec.ofNat 64 x := by
    have hbp := byteOf_pack4 b0 b1 b2 b3
    have h0 := congrArg UInt8.toNat hbp.1; have h1 := congrArg UInt8.toNat hbp.2.1
    have h2 := congrArg UInt8.toNat hbp.2.2.1; have h3 := congrArg UInt8.toNat hbp.2.2.2
    simp only [byteOf_mod, UInt8.toNat_ofNat', Nat.reduceMul, Nat.reducePow, Nat.div_one] at h0 h1 h2 h3
    have hpLt : (pack4 b0 b1 b2 b3).toNat < 2 ^ 32 := by
      unfold pack4; simp only [BinOp.apply, ext, BitVec.zeroExtend, BitVec.toNat_setWidth]
      have hlt : ∀ (v : BitVec 32), v.toNat % 2 ^ 64 < 2 ^ 32 := fun v => by
        have := v.isLt; rw [Nat.mod_eq_of_lt (by omega)]; exact this
      exact hlt _
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [← hp4, revW32_pack4, getD_be32 _ hj]
  have hto : x.toUInt32.toNat = x := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]
  rw [hto]
  apply UInt8.toNat.inj
  have h0lt := b0.toNat_lt; have h1lt := b1.toNat_lt; have h2lt := b2.toNat_lt; have h3lt := b3.toNat_lt
  have hlt : b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat < 2 ^ 64 := by omega
  rw [byteOf_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h4 : ∀ (n0 n1 n2 n3 : Nat), n0 < 256 → n1 < 256 → n2 < 256 → n3 < 256 →
      (n0 * 16777216 + n1 * 65536 + n2 * 256 + n3) % 256 = n3 ∧
      (n0 * 16777216 + n1 * 65536 + n2 * 256 + n3) / 256 % 256 = n2 ∧
      (n0 * 16777216 + n1 * 65536 + n2 * 256 + n3) / 65536 % 256 = n1 ∧
      (n0 * 16777216 + n1 * 65536 + n2 * 256 + n3) / 16777216 % 256 = n0 := by
    intro n0 n1 n2 n3 _ _ _ _; omega
  have ⟨hq0, hq1, hq2, hq3⟩ := h4 b0.toNat b1.toNat b2.toNat b3.toNat h0lt h1lt h2lt h3lt
  interval_cases j <;>
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.div_one,
      Nat.sub_zero, Nat.reduceSub, Nat.sub_self, UInt8.toNat_ofNat']
  · rw [hq0, hb3]
  · rw [hq1, hb2]
  · rw [hq2, hb1]
  · rw [hq3, hb0]

/-- Load 4 bytes from `[frm+452..456)` when it holds `(slice sigB 0 4).reverse` yields `u32Of (slice sigB 0 4).reverse`. -/
private theorem load4_epoch {env : Env} {frm : BitVec 64} {bs : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768)) (hl : bs.length = 4)
    (hb : BytesAt env.mem0 (frm + 452#64) bs.reverse) :
    env.load 0 452 4 = BitVec.ofNat 64 (u32Of bs.reverse).toNat := by
  have hrevL : bs.reverse.length = 4 := by simp [hl]
  have hbytes : ∀ t < 4, env.mem0.get? (frm + BitVec.ofNat 64 (452 + t)) = some (bs.reverse.getD t 0) := fun t ht => by
    rw [show frm + BitVec.ofNat 64 (452 + t) = frm + 452#64 + BitVec.ofNat 64 t by rw [addr_add],
      hb t (by omega)]
    congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < bs.reverse.length by omega)]
  unfold Env.load; simp only [Env.base, hr0, Option.map_some, Option.getD_some]
  have hmap : ((List.range 4).map fun u => (env.mem0.get? (frm + BitVec.ofNat 64 (452 + u))).getD 0) =
      [bs.reverse.getD 0 0, bs.reverse.getD 1 0, bs.reverse.getD 2 0, bs.reverse.getD 3 0] := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, hbytes 0 (by decide), hbytes 1 (by decide),
      hbytes 2 (by decide), hbytes 3 (by decide), Option.getD_some]
  rw [hmap]
  have h0 := (bs.reverse.getD 0 0).toNat_lt; have h1 := (bs.reverse.getD 1 0).toNat_lt
  have h2 := (bs.reverse.getD 2 0).toNat_lt; have h3 := (bs.reverse.getD 3 0).toNat_lt
  have hu32 : (u32Of bs.reverse).toNat =
      (bs.reverse.getD 0 0).toNat + (bs.reverse.getD 1 0).toNat * 256 +
      (bs.reverse.getD 2 0).toNat * 65536 + (bs.reverse.getD 3 0).toNat * 16777216 := by
    obtain ⟨a, b, c, d, heq⟩ : ∃ a b c d, bs.reverse = [a, b, c, d] := by
      rcases hrev : bs.reverse with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp [hrev] at hrevL
      exact ⟨a, b, c, d, rfl⟩
    rw [heq]; simp only [u32Of, leNat, List.take_succ_cons, List.take_zero, List.foldr_cons,
      List.foldr_nil, List.getD_cons_zero, List.getD_cons_succ, UInt32.toNat_ofNat']
    have ha := a.toNat_lt; have hb' := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32]
  simp only [Int.ofBytes, List.foldr]
  have hval : ((((0 : Int) * 256 + ↑(bs.reverse.getD 3 0).toNat) * 256 + ↑(bs.reverse.getD 2 0).toNat) * 256 +
      ↑(bs.reverse.getD 1 0).toNat) * 256 + ↑(bs.reverse.getD 0 0).toNat =
      ↑((bs.reverse.getD 0 0).toNat + (bs.reverse.getD 1 0).toNat * 256 +
        (bs.reverse.getD 2 0).toNat * 65536 + (bs.reverse.getD 3 0).toNat * 16777216) := by omega
  rw [hval, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Memory modified during Stage 5 (`b31..b36`):
`[frm+552..574)` (leaf ADRS), `[frm+2296..2672)` (hasher + leaf finalize output), `[sb..sb+640)`. -/
private def LeafMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 552#64) 22 p ∨ InRange (frm + 2296#64) 376 p ∨ InRange sb 640 p

private theorem leafMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : LeafMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
    InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  change InRange (stackBelow m0 verifyBytesStack) 3408 p; rw [inRange_iff hsbNw]
  rcases h with h1 | h2 | h3
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega)] at h3; omega

private theorem leafMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : o < 552 ∨ (574 ≤ o ∧ o < 2296) ∨ (2672 ≤ o ∧ o < 2768)) :
    ¬ LeafMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  rintro (h1 | h2 | h3)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h3; omega

/-- Memory modified during one Merkle fold iteration (`b37..b43`):
`[frm+472..494)` (tree ADRS), `[frm+552..584)` (finalize output), `[frm+672..1016)` (hasher),
`[frm+2296..2336)` (pair buffer), `[frm+2640..2660)` (updated node), `[sb..sb+640)`. -/
private def FoldMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 472#64) 22 p ∨ InRange (frm + 552#64) 32 p ∨ InRange (frm + 672#64) 344 p ∨
  InRange (frm + 2296#64) 40 p ∨ InRange (frm + 2640#64) 20 p ∨ InRange sb 640 p

private theorem foldMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : FoldMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
    InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  change InRange (stackBelow m0 verifyBytesStack) 3408 p; rw [inRange_iff hsbNw]
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h3; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h4; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h5; omega
  · rw [inRange_iff (by omega)] at h6; omega

private theorem foldMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : o < 472 ∨ (2672 ≤ o ∧ o < 2768)) :
    ¬ FoldMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h3; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h4; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h5; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h6; omega

/-- Helper: `BytesAt d (frm + 552#64) out32` (`out32.length = 32`) -> `env.load 0 (552 + t) 1 = (out32.take 20).getD t 0` for `t < 20`. -/
private theorem load1_out552' [Labels] {env : Env} {frm : BitVec 64} {out32 : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768)) (hl : out32.length = 32)
    (hb : BytesAt env.mem0 (frm + 552#64) out32) {t : Nat} (ht : t < 20) :
    env.load 0 (552 + t) 1 = BitVec.ofNat 64 ((out32.take 20).getD t 0).toNat := by
  rw [load1_eq env hr0, show frm + BitVec.ofNat 64 (552 + t) = frm + 552#64 + BitVec.ofNat 64 t by rw [addr_add],
    hb t (by omega), Option.getD_some]
  congr 2; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_eq_getElem (show t < out32.length by omega)]

/-- Helper: prove `SameOutside env.mem0 m.dmem (InRange (frm + lo) len)` for an `sFrm` block whose writes all lie in `[lo, lo+len)`. -/
private theorem same_frm_writes [Labels] {env : Env} {S : SState} {m : MachineData}
    {frm : BitVec 64} {lo len : Nat} (hm : Match env S m) (hwf : env.WF)
    (hr0 : env.regions[0]? = some (frm, 2768)) (hnw : NoWrap frm 2768) (hlen : lo + len ≤ 2768)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ lo + len) :
    SameOutside env.mem0 m.dmem (InRange (frm + BitVec.ofNat 64 lo) len) := fun p hp => by
  have hnw' : frm.toNat + 2768 ≤ 2 ^ 64 := hnw
  by_cases hIn : InRange frm 2768 p
  · rw [inRange_iff hnw] at hIn
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
      ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
    have hmiss : j < lo ∨ lo + len ≤ j := by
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

variable [Host] {k : Nat}

/-- Stage 5 (`.LVerifyBytes_9`: `b31..b36`): computes WOTS leaf
`th (slice pkB 0 20) (adrs 1 e 0 0) endsFlat` at `[frm+2640..2660)` and initializes
the Merkle fold loop registers for `.LVerifyBytes_10` (`b37Offset`). -/
theorem stage5_leaf_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB endsFlat : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0) (hendsL : endsFlat.length = 1600)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b31Offset))
    (hsp0 : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx20_0 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx21_0 : st0.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hepoch0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 452#64) (slice sigB 0 4).reverse)
    (hidx0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hends0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 672#64) endsFlat)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    let leaf := th (slice pkB 0 20) (adrs 1 e 0 0) endsFlat
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VerifyBytes.b37Offset) ∧
      st.data.regs.SP.toBitVec = frm ∧
      st.data.regs.X19.toBitVec = frm + 2296#64 ∧
      st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
      st.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
      st.data.regs.X22.toBitVec = frm + 2640#64 ∧
      st.data.regs.X23.toBitVec = frm + 552#64 ∧
      st.data.regs.X24.toBitVec = 1#64 ∧
      st.data.regs.X25.toBitVec = 640#64 ∧
      st.data.regs.X26.toBitVec = 512#64 ∧
      st.data.regs.X27.toBitVec = BitVec.ofNat 64 e.toNat ∧
      FrameSaved m0 st.data.dmem ∧
      BytesAt st.data.dmem (frm + 2640#64) leaf ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, _, _, _, _, hpkB, hpkNw, hpkAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hpkNw' : m0.regs.X1.toBitVec.toNat + 40 ≤ 2 ^ 64 := hpkNw
  set pk := m0.regs.X1.toBitVec
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set adrsL := adrs 1 e 0 0
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  have hmapFrm : ∀ {d : DataMem} (o n : Nat), o + n ≤ 2768 → Kept m0.dmem d →
      Mapped d (frm + BitVec.ofNat 64 o) n := fun {d} o n hon hke j hj => by
    rw [addr_add]; exact hke _ (mapped_frm hstk (fun _ h => h) (o + j) (by omega))
  have hnoFrm : ∀ (o n : Nat), o + n ≤ 2768 → NoWrap (frm + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  -- 1) b31 + memset(frm+2296, 0, 344)
  let env31 := Env.ofMachine st0.data [(frm, 2768)]
  have hwf31 : env31.WF := Env.wf_of ⟨⟨mapped_frm hstk hke0, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm31 : Match env31 sFrm st0.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp0.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b31_in_code (by decide) hp) vb_b31 hwf31 hpc0 hm31
    fun st31 hm31' hpc31 => ?_
  have hke31 : Kept m0.dmem st31.data.dmem := fun p hp' => hm31'.kept hwf31 p (hke0 p hp')
  have hsp31 : st31.data.regs.SP.toBitVec = frm := hm31'.sp.trans (BitVec.add_zero _)
  have hsame31_0 : SameOutside st0.data.dmem st31.data.dmem (InRange (frm + 552#64) 22) :=
    same_frm_writes hm31' hwf31 rfl hfrmNw (by decide) (by decide)
  have hadrs31 : BytesAt st31.data.dmem (frm + 552#64) adrsL := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [addr_add, show adrsL[j] = adrsL.getD j 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl]
    have hflat : adrsL.getD j 0 =
        if j < 9 then 0 else if j = 9 then 1 else if j < 14 then (slice sigB 0 4).getD (j - 10) 0 else 0 := by
      have hbeE : be32 e = slice sigB 0 4 := be32_u32Of_reverse hs4L
      have h10L : (List.replicate 9 (0 : UInt8) ++ [1]).length = 10 := rfl
      have h14L : (List.replicate 9 (0 : UInt8) ++ [1] ++ slice sigB 0 4).length = 14 := by simp [hs4L]
      have h18L : (List.replicate 9 (0 : UInt8) ++ [1] ++ slice sigB 0 4 ++ be32 0).length = 18 := by simp [hs4L, length_be32]
      have hbe0 : be32 0 = [0, 0, 0, 0] := rfl
      simp only [adrsL, adrs, hbeE]
      by_cases h10 : j < 10
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          show List.replicate 9 (0 : UInt8) ++ [1] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1] from rfl]
        interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), h10L]
        · by_cases h18 : j < 18
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h14L, hbe0]
            interval_cases j <;> rfl
          · simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), h18L, hbe0]
            interval_cases j <;> rfl
    rw [hflat]
    by_cases h8 : j < 8
    · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [show j < 9 by omega, ↓reduceIte]; show some (byteOf 0#64 j) = some 0; interval_cases j <;> rfl
    · by_cases h10 : j < 10
      · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 256#64 (j - 8)) = _; interval_cases j <;> rfl
      · by_cases h12 : j < 12
        · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 10) rfl (by omega) (by solve_fw_hit)]
          simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, show j < 14 by omega, ↓reduceIte]
          exact congrArg some (byteOf_load4_468 (env := env31) rfl hs4L hidx0 (by omega))
        · by_cases h14 : j < 14
          · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 12) rfl (by omega) (by solve_fw_hit)]
            simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
            change some (byteOf (UnOp.apply (.ubfm 16 31) .W32 (env31.load 0 468 4)) (j - 12)) = _
            rw [ubfm16_31_byte _ (by omega), byteOf_load4_468 (env := env31) rfl hs4L hidx0 (by omega),
              show 2 + (j - 12) = j - 10 by omega]
          · by_cases h16 : j < 16
            · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 14) rfl (by omega) (by solve_fw_hit)]
              simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
              show some (byteOf 0#64 (j - 14)) = some 0; interval_cases j <;> rfl
            · by_cases h18 : j < 18
              · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 16) rfl (by omega) (by solve_fw_hit)]
                simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
                show some (byteOf 0#64 (j - 16)) = some 0; interval_cases j <;> rfl
              · by_cases h20 : j < 20
                · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 18) rfl (by omega) (by solve_fw_hit)]
                  simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
                  show some (byteOf 0#64 (j - 18)) = some 0; interval_cases j <;> rfl
                · rw [mem_of_hit hm31' (r := 0) (i := 552 + j) (t := j - 20) rfl (by omega) (by solve_fw_hit)]
                  simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
                  show some (byteOf 0#64 (j - 20)) = some 0; interval_cases j <;> rfl
  have hx0_31 : st31.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st31.data.regs.getXReg .X0).toBitVec = _; rw [hm31'.regs .X0 _ rfl]; rfl
  have hx1_31 : st31.data.regs.X1.toBitVec = 0#64 := by
    change (st31.data.regs.getXReg .X1).toBitVec = _; rw [hm31'.regs .X1 _ rfl]; rfl
  have hx2_31 : st31.data.regs.X2.toNat = 344 := by
    have h : st31.data.regs.X2.toBitVec = 344#64 := hm31'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hx19_31 : st31.data.regs.X19.toBitVec = frm + 2296#64 := by
    change (st31.data.regs.getXReg .X19).toBitVec = _; rw [hm31'.regs .X19 _ rfl]; rfl
  have hx20_31 : st31.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm31 hm31' rfl rfl)).trans hx20_0
  have hx21_31 : st31.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X21) hm31 hm31' rfl rfl)).trans hx21_0
  have hmsPre : MemsetPre st31.data := by
    unfold MemsetPre; rw [hx0_31, hx2_31]
    exact ⟨hmapFrm 2296 344 (by decide) hke31, hnoFrm 2296 344 (by decide)⟩
  refine call_then hpc31 hmemset hmsPre fun st32 hpc32a ⟨_, hfil32, hsame32_31, hsav32⟩ => ?_
  rw [hx0_31, hx2_31, show st31.data.regs.X1.toUInt8 = 0 by
    rw [show st31.data.regs.X1 = 0 from UInt64.toBitVec_inj.mp hx1_31]; rfl] at hfil32
  rw [hx0_31, hx2_31] at hsame32_31
  have hsame32_0 : SameOutside st0.data.dmem st32.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame32_31 p (fun h => hp' (.inr (.inl (by
          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))),
        hsame31_0 p (fun h => hp' (.inl h))]
  have hsame32_sb : SameOutside m0.dmem st32.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame32_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hke32 : Kept m0.dmem st32.data.dmem := fun p hp' => hsav32.2.2 p (hke31 p hp')
  have hsp32 : st32.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav32.2.1).trans hsp31
  have hpc32 : st32.pc = Host.addrOf (k + VerifyBytes.b32Offset) := by
    rw [hpc32a, Nat.add_assoc, VerifyBytes.b31_next]
  have hx19_32 : st32.data.regs.X19.toBitVec = frm + 2296#64 := (congrArg UInt64.toBitVec (hsav32.1 .X19 (by decide))).trans hx19_31
  have hx20_32 : st32.data.regs.X20.toBitVec = pk := (congrArg UInt64.toBitVec (hsav32.1 .X20 (by decide))).trans hx20_31
  have hx21_32 : st32.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 := (congrArg UInt64.toBitVec (hsav32.1 .X21 (by decide))).trans hx21_31
  -- 2) b32 + update(frm+2296, pk, 20)
  refine exec_at (infix_of VerifyBytes.b32_in_code (by decide) hp) vb_b32 (Env.wf_nil _) hpc32 (match_nil _)
    fun st32b hm32b hpc32b => ?_
  have hd32b : st32b.data.dmem = st32.data.dmem := hm32b.dmem_eq (Env.wf_nil _) rfl
  have hsp32b : st32b.data.regs.SP.toBitVec = frm := hm32b.sp.trans hsp32
  have hx0_32b : st32b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st32b.data.regs.getXReg .X0).toBitVec = _; rw [hm32b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st32.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp32]
  have hx1_32b : st32b.data.regs.X1.toBitVec = pk := by
    change (st32b.data.regs.getXReg .X1).toBitVec = _; rw [hm32b.regs .X1 _ rfl]; exact hx20_32
  have hx2_32b : st32b.data.regs.X2.toNat = 20 := by
    have h : st32b.data.regs.X2.toBitVec = 20#64 := hm32b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hholds0 : HasherHolds (EthXmss.Model.Arm.bytesOf st32.data.dmem (frm + 2296#64) 344) [] := by
    have hb := bytesOf_of_bytesAt hfil32; rw [List.length_replicate] at hb; rw [hb]; exact holds_new
  have hpkAt32 : BytesAt st32.data.dmem pk (slice pkB 0 20) := fun j hj => by
    have hj20 : j < 20 := by rw [slice_len pkB (by omega)] at hj; exact hj
    rw [hsame32_sb _ (by unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
                         change ¬ InRange sb 3408 (pk + BitVec.ofNat 64 j); rw [inRange_iff hsbNw, add_toNat (by omega)]; omega)]
    simpa [slice] using hpkB j (by omega)
  have hupd1Pre : Update.UpdatePre [] st32b.data := by
    unfold Update.UpdatePre; rw [hd32b, hx0_32b, hx1_32b, hx2_32b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd32b ▸ hke32) hsp32b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame32_sb, hrcNw, apart_sb_callee hstk hsp32b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke32, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp32b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds0,
      fun j hj => by change (st32.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true
                     rw [hpkAt32 j (by rw [slice_len pkB (by omega)]; exact hj)]; rfl,
      by unfold NoWrap; omega,
      by have := apart_sb_callee hstk hsp32b (s := Update.updateStack) (by decide) hpkAp
         unfold Apart at this ⊢; omega,
      by have h : Apart pk 40 (frm + 2296#64) 344 := apart_sb_frm hstk (o := 2296) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc32b (hupdate []) hupd1Pre fun st33 hpc33a ⟨hholds1, hsame33_32b, hsav33⟩ => ?_
  rw [hd32b, hx0_32b, hx1_32b, hx2_32b] at hholds1; rw [hd32b, hx0_32b] at hsame33_32b
  have hpkBytes : EthXmss.Model.Arm.bytesOf st32.data.dmem pk 20 = slice pkB 0 20 := by
    have hb := bytesOf_of_bytesAt hpkAt32; rw [slice_len pkB (by omega)] at hb; exact hb
  rw [hpkBytes, List.nil_append] at hholds1
  have hsame33_0 : SameOutside st0.data.dmem st33.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame33_32b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                          · exact hp' (.inr (.inr (inRange_callee_640 hstk hsp32b (by decide) hst)))),
        hsame32_0 p hp']
  have hsame33_sb : SameOutside m0.dmem st33.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame33_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hke33 : Kept m0.dmem st33.data.dmem := fun p hp' => hsav33.2.2 p (by rw [hd32b]; exact hke32 p hp')
  have hsp33 : st33.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav33.2.1).trans hsp32b
  have hpc33 : st33.pc = Host.addrOf (k + VerifyBytes.b33Offset) := by rw [hpc33a, Nat.add_assoc, VerifyBytes.b32_next]
  have hx19_33 : st33.data.regs.X19.toBitVec = frm + 2296#64 :=
    (congrArg UInt64.toBitVec ((hsav33.1 .X19 (by decide)).trans (Match.reg_eq (r := .X19) (match_nil _) hm32b rfl rfl))).trans hx19_32
  have hx20_33 : st33.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec ((hsav33.1 .X20 (by decide)).trans (Match.reg_eq (r := .X20) (match_nil _) hm32b rfl rfl))).trans hx20_32
  have hx21_33 : st33.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec ((hsav33.1 .X21 (by decide)).trans (Match.reg_eq (r := .X21) (match_nil _) hm32b rfl rfl))).trans hx21_32
  -- 3) b33 + update(frm+2296, frm+552, 22), sets X23 = frm+552
  refine exec_at (infix_of VerifyBytes.b33_in_code (by decide) hp) vb_b33 (Env.wf_nil _) hpc33 (match_nil _)
    fun st33b hm33b hpc33b => ?_
  have hd33b : st33b.data.dmem = st33.data.dmem := hm33b.dmem_eq (Env.wf_nil _) rfl
  have hsp33b : st33b.data.regs.SP.toBitVec = frm := hm33b.sp.trans hsp33
  have hx0_33b : st33b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st33b.data.regs.getXReg .X0).toBitVec = _; rw [hm33b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st33.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp33]
  have hx1_33b : st33b.data.regs.X1.toBitVec = frm + 552#64 := by
    change (st33b.data.regs.getXReg .X1).toBitVec = _; rw [hm33b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st33.data.regs.SP.toBitVec 552#64 = _; rw [add_w64_eq, hsp33]
  have hx2_33b : st33b.data.regs.X2.toNat = 22 := by
    have h : st33b.data.regs.X2.toBitVec = 22#64 := hm33b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hx23_33b : st33b.data.regs.X23.toBitVec = frm + 552#64 := by
    change (st33b.data.regs.getXReg .X23).toBitVec = _; rw [hm33b.regs .X23 _ rfl]
    change BinOp.apply .add .W64 st33.data.regs.SP.toBitVec 552#64 = _; rw [add_w64_eq, hsp33]
  have hupd2Pre : Update.UpdatePre (slice pkB 0 20) st33b.data := by
    unfold Update.UpdatePre; rw [hd33b, hx0_33b, hx1_33b, hx2_33b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd33b ▸ hke33) hsp33b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame33_sb, hrcNw, apart_sb_callee hstk hsp33b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke33, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp33b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds1,
      hmapFrm 552 22 (by decide) hke33, hnoFrm 552 22 (by decide),
      apart_frm_callee hstk hsp33b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc33b (hupdate (slice pkB 0 20)) hupd2Pre fun st34 hpc34a ⟨hholds2, hsame34_33b, hsav34⟩ => ?_
  rw [hd33b, hx0_33b, hx1_33b, hx2_33b] at hholds2; rw [hd33b, hx0_33b] at hsame34_33b
  have hadrs33 : BytesAt st33.data.dmem (frm + 552#64) adrsL :=
    bytesAt_preserve_range hsame33_32b (bytesAt_preserve_range hsame32_31 hadrs31 fun j hj hIn => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega)
    fun j hj => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add]; rintro (h344 | hst)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
      · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (552 + j)) := inRange_callee_640 hstk hsp32b (by decide) hst
        rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
  have hadrsBytes : EthXmss.Model.Arm.bytesOf st33.data.dmem (frm + 552#64) 22 = adrsL := by
    have hb := bytesOf_of_bytesAt hadrs33; rw [length_adrs] at hb; exact hb
  rw [hadrsBytes] at hholds2
  have hsame34_0 : SameOutside st0.data.dmem st34.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame34_33b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                          · exact hp' (.inr (.inr (inRange_callee_640 hstk hsp33b (by decide) hst)))),
        hsame33_0 p hp']
  have hsame34_sb : SameOutside m0.dmem st34.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame34_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hke34 : Kept m0.dmem st34.data.dmem := fun p hp' => hsav34.2.2 p (by rw [hd33b]; exact hke33 p hp')
  have hsp34 : st34.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav34.2.1).trans hsp33b
  have hpc34 : st34.pc = Host.addrOf (k + VerifyBytes.b34Offset) := by rw [hpc34a, Nat.add_assoc, VerifyBytes.b33_next]
  have hx19_34 : st34.data.regs.X19.toBitVec = frm + 2296#64 :=
    (congrArg UInt64.toBitVec ((hsav34.1 .X19 (by decide)).trans (Match.reg_eq (r := .X19) (match_nil _) hm33b rfl rfl))).trans hx19_33
  have hx20_34 : st34.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec ((hsav34.1 .X20 (by decide)).trans (Match.reg_eq (r := .X20) (match_nil _) hm33b rfl rfl))).trans hx20_33
  have hx21_34 : st34.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec ((hsav34.1 .X21 (by decide)).trans (Match.reg_eq (r := .X21) (match_nil _) hm33b rfl rfl))).trans hx21_33
  have hx23_34 : st34.data.regs.X23.toBitVec = frm + 552#64 :=
    (congrArg UInt64.toBitVec (hsav34.1 .X23 (by decide))).trans hx23_33b
  -- 4) b34 + update(frm+2296, frm+672, 1600)
  refine exec_at (infix_of VerifyBytes.b34_in_code (by decide) hp) vb_b34 (Env.wf_nil _) hpc34 (match_nil _)
    fun st34b hm34b hpc34b => ?_
  have hd34b : st34b.data.dmem = st34.data.dmem := hm34b.dmem_eq (Env.wf_nil _) rfl
  have hsp34b : st34b.data.regs.SP.toBitVec = frm := hm34b.sp.trans hsp34
  have hx0_34b : st34b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st34b.data.regs.getXReg .X0).toBitVec = _; rw [hm34b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st34.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp34]
  have hx1_34b : st34b.data.regs.X1.toBitVec = frm + 672#64 := by
    change (st34b.data.regs.getXReg .X1).toBitVec = _; rw [hm34b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st34.data.regs.SP.toBitVec 672#64 = _; rw [add_w64_eq, hsp34]
  have hx2_34b : st34b.data.regs.X2.toNat = 1600 := by
    have h : st34b.data.regs.X2.toBitVec = 1600#64 := hm34b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hupd3Pre : Update.UpdatePre (slice pkB 0 20 ++ adrsL) st34b.data := by
    unfold Update.UpdatePre; rw [hd34b, hx0_34b, hx1_34b, hx2_34b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd34b ▸ hke34) hsp34b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame34_sb, hrcNw, apart_sb_callee hstk hsp34b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke34, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp34b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds2,
      hmapFrm 672 1600 (by decide) hke34, hnoFrm 672 1600 (by decide),
      apart_frm_callee hstk hsp34b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc34b (hupdate (slice pkB 0 20 ++ adrsL)) hupd3Pre fun st35 hpc35a ⟨hholds3, hsame35_34b, hsav35⟩ => ?_
  rw [hd34b, hx0_34b, hx1_34b, hx2_34b] at hholds3; rw [hd34b, hx0_34b] at hsame35_34b
  have hends34 : BytesAt st34.data.dmem (frm + 672#64) endsFlat :=
    bytesAt_preserve_range hsame34_0 hends0 fun j hj => by
      have hj1600 : j < 1600 := hendsL ▸ hj; rw [addr_add]; exact leafMod_disj_frm hstk (by omega)
  have hendsBytes : EthXmss.Model.Arm.bytesOf st34.data.dmem (frm + 672#64) 1600 = endsFlat := by
    have hb := bytesOf_of_bytesAt hends34; rw [hendsL] at hb; exact hb
  rw [hendsBytes] at hholds3
  have hsame35_0 : SameOutside st0.data.dmem st35.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame35_34b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                          · exact hp' (.inr (.inr (inRange_callee_640 hstk hsp34b (by decide) hst)))),
        hsame34_0 p hp']
  have hsame35_sb : SameOutside m0.dmem st35.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame35_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hke35 : Kept m0.dmem st35.data.dmem := fun p hp' => hsav35.2.2 p (by rw [hd34b]; exact hke34 p hp')
  have hsp35 : st35.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav35.2.1).trans hsp34b
  have hpc35 : st35.pc = Host.addrOf (k + VerifyBytes.b35Offset) := by rw [hpc35a, Nat.add_assoc, VerifyBytes.b34_next]
  have hx19_35 : st35.data.regs.X19.toBitVec = frm + 2296#64 :=
    (congrArg UInt64.toBitVec ((hsav35.1 .X19 (by decide)).trans (Match.reg_eq (r := .X19) (match_nil _) hm34b rfl rfl))).trans hx19_34
  have hx20_35 : st35.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec ((hsav35.1 .X20 (by decide)).trans (Match.reg_eq (r := .X20) (match_nil _) hm34b rfl rfl))).trans hx20_34
  have hx21_35 : st35.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec ((hsav35.1 .X21 (by decide)).trans (Match.reg_eq (r := .X21) (match_nil _) hm34b rfl rfl))).trans hx21_34
  have hx23_35 : st35.data.regs.X23.toBitVec = frm + 552#64 :=
    (congrArg UInt64.toBitVec ((hsav35.1 .X23 (by decide)).trans (Match.reg_eq (r := .X23) (match_nil _) hm34b rfl rfl))).trans hx23_34
  -- 5) b35 + finalize(frm+2640, frm+2296), sets X22 = frm+2640
  refine exec_at (infix_of VerifyBytes.b35_in_code (by decide) hp) vb_b35 (Env.wf_nil _) hpc35 (match_nil _)
    fun st35b hm35b hpc35b => ?_
  have hd35b : st35b.data.dmem = st35.data.dmem := hm35b.dmem_eq (Env.wf_nil _) rfl
  have hsp35b : st35b.data.regs.SP.toBitVec = frm := hm35b.sp.trans hsp35
  have hx0_35b : st35b.data.regs.X0.toBitVec = frm + 2640#64 := by
    change (st35b.data.regs.getXReg .X0).toBitVec = _; rw [hm35b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st35.data.regs.SP.toBitVec 2640#64 = _; rw [add_w64_eq, hsp35]
  have hx1_35b : st35b.data.regs.X1.toBitVec = frm + 2296#64 := by
    change (st35b.data.regs.getXReg .X1).toBitVec = _; rw [hm35b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st35.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp35]
  have hx22_35b : st35b.data.regs.X22.toBitVec = frm + 2640#64 := by
    change (st35b.data.regs.getXReg .X22).toBitVec = _; rw [hm35b.regs .X22 _ rfl]
    change BinOp.apply .add .W64 st35.data.regs.SP.toBitVec 2640#64 = _; rw [add_w64_eq, hsp35]
  have hfinPre : Finalize.FinalizePre (slice pkB 0 20 ++ adrsL ++ endsFlat) st35b.data := by
    unfold Finalize.FinalizePre; rw [hd35b, hx0_35b, hx1_35b]
    refine ⟨stackOk_at_frm (by decide) hstk (hd35b ▸ hke35) hsp35b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame35_sb, hrcNw, apart_sb_callee hstk hsp35b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke35, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp35b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds3,
      hmapFrm 2640 32 (by decide) hke35, hnoFrm 2640 32 (by decide),
      apart_frm_callee hstk hsp35b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc35b (hfinalize (slice pkB 0 20 ++ adrsL ++ endsFlat)) hfinPre
    fun st36 hpc36a ⟨hout36, hsame36_35b, hsav36⟩ => ?_
  rw [hx0_35b] at hout36; rw [hd35b, hx0_35b, hx1_35b] at hsame36_35b
  have hsame36_0 : SameOutside st0.data.dmem st36.data.dmem (LeafMod frm sb) := fun p hp' => by
    rw [hsame36_35b p (by rintro (h32 | h344 | hst)
                          · exact hp' (.inr (.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h32
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                          · exact hp' (.inr (.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                          · exact hp' (.inr (.inr (inRange_callee_640 hstk hsp35b (by decide) hst)))),
        hsame35_0 p hp']
  have hsame36_sb : SameOutside m0.dmem st36.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame36_0 p (fun h => hp' (leafMod_in_sb hstk h)), hsame0 p hp']
  have hke36 : Kept m0.dmem st36.data.dmem := fun p hp' => hsav36.2.2 p (by rw [hd35b]; exact hke35 p hp')
  have hsp36 : st36.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav36.2.1).trans hsp35b
  have hpc36 : st36.pc = Host.addrOf (k + VerifyBytes.b36Offset) := by rw [hpc36a, Nat.add_assoc, VerifyBytes.b35_next]
  have hx19_36 : st36.data.regs.X19.toBitVec = frm + 2296#64 :=
    (congrArg UInt64.toBitVec ((hsav36.1 .X19 (by decide)).trans (Match.reg_eq (r := .X19) (match_nil _) hm35b rfl rfl))).trans hx19_35
  have hx20_36 : st36.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec ((hsav36.1 .X20 (by decide)).trans (Match.reg_eq (r := .X20) (match_nil _) hm35b rfl rfl))).trans hx20_35
  have hx21_36 : st36.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec ((hsav36.1 .X21 (by decide)).trans (Match.reg_eq (r := .X21) (match_nil _) hm35b rfl rfl))).trans hx21_35
  have hx22_36 : st36.data.regs.X22.toBitVec = frm + 2640#64 :=
    (congrArg UInt64.toBitVec (hsav36.1 .X22 (by decide))).trans hx22_35b
  have hx23_36 : st36.data.regs.X23.toBitVec = frm + 552#64 :=
    (congrArg UInt64.toBitVec ((hsav36.1 .X23 (by decide)).trans (Match.reg_eq (r := .X23) (match_nil _) hm35b rfl rfl))).trans hx23_35
  -- 6) b36: load epoch into W27, set X24=1, X25=640, X26=512
  let env36 := Env.ofMachine st36.data [(frm, 2768)]
  have hwf36 : env36.WF := Env.wf_of ⟨⟨mapped_frm hstk hke36, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm36 : Match env36 sFrm st36.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp36.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hepoch36 : BytesAt env36.mem0 (frm + 452#64) (slice sigB 0 4).reverse :=
    bytesAt_preserve_range hsame36_0 hepoch0 fun j hj => by
      have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
      rw [addr_add]; exact leafMod_disj_frm hstk (by omega)
  refine exec_at (infix_of VerifyBytes.b36_in_code (by decide) hp) vb_b36 hwf36 hpc36 hm36
    fun st' hm36' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc'; rw [hpc', Nat.add_assoc, VerifyBytes.b36_next]
  · exact hm36'.sp.trans (BitVec.add_zero _)
  · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X19) hm36 hm36' rfl rfl)).trans hx19_36
  · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm36 hm36' rfl rfl)).trans hx20_36
  · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X21) hm36 hm36' rfl rfl)).trans hx21_36
  · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X22) hm36 hm36' rfl rfl)).trans hx22_36
  · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X23) hm36 hm36' rfl rfl)).trans hx23_36
  · change (st'.data.regs.getXReg .X24).toBitVec = _; rw [hm36'.regs .X24 _ rfl]; rfl
  · change (st'.data.regs.getXReg .X25).toBitVec = _; rw [hm36'.regs .X25 _ rfl]; rfl
  · change (st'.data.regs.getXReg .X26).toBitVec = _; rw [hm36'.regs .X26 _ rfl]; rfl
  · change (st'.data.regs.getXReg .X27).toBitVec = _; rw [hm36'.regs .X27 _ rfl]
    exact load4_epoch rfl hs4L hepoch36
  · rw [hm36'.dmem_eq hwf36 rfl]
    exact frameSaved_preserve hsame36_0 hfs0
      (fun j hj => leafMod_disj_frm hstk (by omega)) (fun j hj => leafMod_disj_frm hstk (by omega))
  · rw [hm36'.dmem_eq hwf36 rfl]
    intro j hj
    have hj20 : j < 20 := by rw [length_th] at hj; exact hj
    rw [show (th (slice pkB 0 20) adrsL endsFlat)[j] = (hashBytes (slice pkB 0 20 ++ adrsL ++ endsFlat))[j]'(by rw [XmssModel.length_hashBytes]; omega) by
      simp only [th, List.getElem_take, List.append_assoc]]
    exact hout36 j (by rw [XmssModel.length_hashBytes]; omega)
  · rw [hm36'.dmem_eq hwf36 rfl]; exact hsame36_sb
  · rw [hm36'.dmem_eq hwf36 rfl]; exact hke36

/-- One Merkle fold iteration (`b37a` -> `b37b` + `memcpy` -> `b38..b43`). -/
private theorem fold_step_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st0 : MachineState} {z : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0) (hz : z < 32) (hcurL : cur.length = 20)
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b37Offset))
    (hsp0 : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx19_0 : st0.data.regs.X19.toBitVec = stackBelow m0 vbFrameSize + 2296#64)
    (hx20_0 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx21_0 : st0.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (1624 + 20 * z))
    (hx22_0 : st0.data.regs.X22.toBitVec = stackBelow m0 vbFrameSize + 2640#64)
    (hx23_0 : st0.data.regs.X23.toBitVec = stackBelow m0 vbFrameSize + 552#64)
    (hx24_0 : st0.data.regs.X24.toBitVec = BitVec.ofNat 64 (z + 1))
    (hx25_0 : st0.data.regs.X25.toBitVec = BitVec.ofNat 64 (640 - 20 * z))
    (hx26_0 : st0.data.regs.X26.toBitVec = 512#64)
    (hx27_0 : st0.data.regs.X27.toBitVec = BitVec.ofNat 64 ((u32Of (slice sigB 0 4).reverse).toNat >>> z))
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hcur0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2640#64) cur)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := (u32Of (slice sigB 0 4).reverse).toNat
    let sib := slice sigB (1624 + 20 * z) 20
    let nxt := node (slice pkB 0 20) (z + 1) (e >>> (z + 1)).toUInt32
      (if e >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur)
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + if z + 1 < 32 then VerifyBytes.b37Offset else VerifyBytes.b44Offset) ∧
      st.data.regs.SP.toBitVec = frm ∧
      st.data.regs.X19.toBitVec = frm + 2296#64 ∧
      st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
      st.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (1624 + 20 * (z + 1)) ∧
      st.data.regs.X22.toBitVec = frm + 2640#64 ∧
      st.data.regs.X23.toBitVec = frm + 552#64 ∧
      st.data.regs.X24.toBitVec = BitVec.ofNat 64 (z + 2) ∧
      st.data.regs.X25.toBitVec = BitVec.ofNat 64 (640 - 20 * (z + 1)) ∧
      st.data.regs.X26.toBitVec = 512#64 ∧
      st.data.regs.X27.toBitVec = BitVec.ofNat 64 (e >>> (z + 1)) ∧
      FrameSaved m0 st.data.dmem ∧
      BytesAt st.data.dmem (frm + 2640#64) nxt ∧
      SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st.data.dmem) st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, _, _, _, _, hpkB, hpkNw, hpkAp, _,
    _, _, _, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hpkNw' : m0.regs.X1.toBitVec.toNat + 40 ≤ 2 ^ 64 := hpkNw
  have hsigNw' : m0.regs.X3.toBitVec.toNat + 2264 ≤ 2 ^ 64 := hsigNw
  set pk := m0.regs.X1.toBitVec
  set sig := m0.regs.X3.toBitVec
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := (u32Of (slice sigB 0 4).reverse).toNat
  set sib := slice sigB (1624 + 20 * z) 20
  set pair := if e >>> z &&& 1 = 0 then cur ++ sib else sib ++ cur
  have heLt : e < 2 ^ 32 := (u32Of (slice sigB 0 4).reverse).toNat_lt
  have hezLt : e >>> z < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) heLt
  have hez1Lt : e >>> (z + 1) < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) heLt
  have hsibL : sib.length = 20 := slice_len sigB (by omega)
  have hpairL : pair.length = 40 := by dsimp only [pair]; split_ifs <;> simp [hcurL, hsibL]
  have hmapFrm : ∀ {d : DataMem} (o n : Nat), o + n ≤ 2768 → Kept m0.dmem d →
      Mapped d (frm + BitVec.ofNat 64 o) n := fun {d} o n hon hke j hj => by
    rw [addr_add]; exact hke _ (mapped_frm hstk (fun _ h => h) (o + j) (by omega))
  have hnoFrm : ∀ (o n : Nat), o + n ≤ 2768 → NoWrap (frm + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  let pSib := sig + BitVec.ofNat 64 (1624 + 20 * z)
  have hpSibN : pSib.toNat = sig.toNat + (1624 + 20 * z) := add_toNat (by omega)
  have hsibAt0 : BytesAt st0.data.dmem pSib sib := fun j hj => by
    have hj20 : j < 20 := hsibL ▸ hj
    rw [hsame0 _ (by
      unfold Apart at hsigAp; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp
      change ¬ InRange sb 3408 (pSib + BitVec.ofNat 64 j)
      rw [inRange_iff hsbNw, add_toNat (by omega), hpSibN]; omega)]
    simp only [pSib, addr_add, sib, slice, List.getElem_take, List.getElem_drop]
    exact hsigB (1624 + 20 * z + j) (by omega)
  -- Phase A: `b37a` (`tst w27, #1`) + `b37b` (`even`/`odd`) + `memcpy` -> `b38Offset` with `[frm+2296..2336) = pair`
  have hphaseA : Eventually (step1 Host.exe) (fun st38 =>
      st38.pc = Host.addrOf (k + VerifyBytes.b38Offset) ∧
      st38.data.regs.SP.toBitVec = frm ∧
      (∀ r, calleeSaved r = true → st38.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
      BytesAt st38.data.dmem (frm + 2296#64) pair ∧
      SameOutside st0.data.dmem st38.data.dmem (InRange (frm + 2296#64) 40) ∧
      Kept m0.dmem st38.data.dmem) st0 := by
    refine exec_at (infix_of b37a_in_code (by decide) hp) vb_b37a (Env.wf_nil _) hpc0 (match_nil _)
      fun stA hmA hpcA => ?_
    have hdA : stA.data.dmem = st0.data.dmem := hmA.dmem_eq (Env.wf_nil _) rfl
    have hspA : stA.data.regs.SP.toBitVec = frm := hmA.sp.trans hsp0
    have hpcA' : stA.pc = Host.addrOf (k + (VerifyBytes.b37Offset + 2)) := by
      simp only [PcOk] at hpcA; rw [hpcA, Nat.add_assoc]; rfl
    have hcalA : ∀ r, calleeSaved r = true → stA.data.regs.getXReg r = st0.data.regs.getXReg r := fun r hr => by
      cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq (match_nil _) hmA rfl rfl
    have hflagZ : stA.data.status.z = decide (e >>> z &&& 1 = 0) := by
      have hzEq := congrArg StatusFlags.z (hmA.flags _ rfl)
      dsimp only [SFlags.eval, SBool.eval, Sym.eval] at hzEq
      change stA.data.status.z = CmpOp.apply .eq .W32 (BinOp.apply .and .W32 st0.data.regs.X27.toBitVec 1#64) 0#64 at hzEq
      rw [hzEq, hx27_0]; exact and1_eq0_flag hezLt
    have hpc38_eq : VerifyBytes.b37Offset + 2 + b37b.length = VerifyBytes.b38Offset := by
      have := VerifyBytes.b37_next
      have hlen : 2 ≤ VerifyBytes.b37.length := by rw [VerifyBytes.b37_length]; decide
      have hdl : b37b.length = VerifyBytes.b37.length - 2 := List.length_drop ..
      omega
    by_cases hev : e >>> z &&& 1 = 0
    · -- Even: pack `cur` (`frm+2640`) -> `frm+2296`, `memcpy(frm+2316, pSib, 20)`
      have hzT : stA.data.status.z = true := by rw [hflagZ, hev]; rfl
      let envEv := Env.ofMachine stA.data [(frm, 2768)]
      have hwfEv : envEv.WF := Env.wf_of ⟨⟨fun j hj => by rw [show envEv.mem0 = stA.data.dmem from rfl, hdA]; exact mapped_frm hstk hke0 j hj, hfrmNw⟩, trivial⟩
        (List.pairwise_singleton _ _)
      have hx22A : stA.data.regs.X22.toBitVec = frm + 2640#64 :=
        (congrArg UInt64.toBitVec (hcalA .X22 (by decide))).trans hx22_0
      have hmEv : Match envEv sB37Ev stA.data :=
        { (match_ofMachine (regions := [(frm, 2768)]) (sregions := [(2768, true)]) (sp₀ := .ptr 0 0)
            (known := [(.X22, .ptr 0 2640)]) (labels := []) (bounds := []) (aliases := [])
            ⟨rfl, fun _ => hfrmAl, trivial⟩ (hspA.trans (BitVec.add_zero _).symm)
            ⟨hx22A, trivial⟩ trivial trivial trivial) with
          flags := fun _ h => by
            cases h; cases hs : stA.data.status with
            | mk n z c v =>
              dsimp only [SFlags.eval, SBool.eval, envEv, Env.ofMachine]
              rw [hs] at hzT ⊢; dsimp only at hzT ⊢; rw [hzT] }
      refine exec_at (infix_of b37b_in_code (by decide) hp) vb_b37b_even hwfEv hpcA' hmEv
        fun stB hmB hpcB => ?_
      have hkeB : Kept m0.dmem stB.data.dmem := fun p hp' => hmB.kept hwfEv p (by rw [show envEv.mem0 = stA.data.dmem from rfl, hdA]; exact hke0 p hp')
      have hspB : stB.data.regs.SP.toBitVec = frm := hmB.sp.trans (BitVec.add_zero _)
      have hsameB_0 : SameOutside st0.data.dmem stB.data.dmem (InRange (frm + 2296#64) 20) := fun p hp' => by
        rw [← hdA]; exact same_frm_writes hmB hwfEv rfl hfrmNw (by decide) (by decide) p hp'
      have hldCur : ∀ t < 20, envEv.load 0 (2640 + t) 1 = BitVec.ofNat 64 (cur.getD t 0).toNat := fun t ht => by
        rw [load1_eq envEv (a := frm) (sz := 2768) rfl, show envEv.mem0 = stA.data.dmem from rfl, hdA,
          show frm + BitVec.ofNat 64 (2640 + t) = frm + 2640#64 + BitVec.ofNat 64 t by rw [addr_add],
          hcur0 t (by omega), Option.getD_some]
        apply congrArg (BitVec.ofNat 64); apply congrArg UInt8.toNat
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < cur.length by omega)]
      have hlo20 : BytesAt stB.data.dmem (frm + 2296#64) cur := by
        refine bytesAt_20_of_packs hcurL ?_ ?_ ?_
        · intro j hj
          rw [addr_add, mem_of_hit hmB (r := 0) (i := 2296 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldCur 0 (by decide), hldCur 1 (by decide), hldCur 2 (by decide), hldCur 3 (by decide),
            hldCur 4 (by decide), hldCur 5 (by decide), hldCur 6 (by decide), hldCur 7 (by decide)]; rfl
        · intro j hj
          rw [addr_add, show 2296 + (8 + j) = 2304 + j by omega,
            mem_of_hit hmB (r := 0) (i := 2304 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldCur 8 (by decide), hldCur 9 (by decide), hldCur 10 (by decide), hldCur 11 (by decide),
            hldCur 12 (by decide), hldCur 13 (by decide), hldCur 14 (by decide), hldCur 15 (by decide)]; rfl
        · intro j hj
          rw [addr_add, show 2296 + (16 + j) = 2312 + j by omega,
            mem_of_hit hmB (r := 0) (i := 2312 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldCur 16 (by decide), hldCur 17 (by decide), hldCur 18 (by decide), hldCur 19 (by decide)]; rfl
      have hx0B : stB.data.regs.X0.toBitVec = frm + 2316#64 := by
        change (stB.data.regs.getXReg .X0).toBitVec = _; rw [hmB.regs .X0 _ rfl]
        change BinOp.apply .add .W64 (stA.data.regs.getXReg .X19).toBitVec 20#64 = _
        rw [add_w64_eq, (congrArg UInt64.toBitVec (hcalA .X19 (by decide))).trans hx19_0, addr_add]
      have hx1B : stB.data.regs.X1.toBitVec = pSib := by
        change (stB.data.regs.getXReg .X1).toBitVec = _; rw [hmB.regs .X1 _ rfl]
        exact (congrArg UInt64.toBitVec (hcalA .X21 (by decide))).trans hx21_0
      have hx2B : stB.data.regs.X2.toNat = 20 := by
        have h : stB.data.regs.X2.toBitVec = 20#64 := hmB.regs .X2 _ rfl
        have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
      have hsibB : BytesAt stB.data.dmem pSib sib :=
        bytesAt_preserve_range hsameB_0 hsibAt0 fun j hj hIn => by
          have hj20 : j < 20 := hsibL ▸ hj
          unfold Apart at hsigAp; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp
          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega),
            add_toNat (by omega), hpSibN] at hIn; omega
      have hmcPre : MemcpyPre stB.data := by
        unfold MemcpyPre; rw [hx0B, hx1B, hx2B]
        refine ⟨hmapFrm 2316 20 (by decide) hkeB,
          fun j hj => by change (stB.data.dmem.get? (pSib + BitVec.ofNat 64 j)).isSome = true
                         rw [hsibB j (by omega)]; rfl,
          hnoFrm 2316 20 (by decide), by unfold NoWrap; omega,
          by unfold Apart at hsigAp ⊢; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp
             rw [add_toNat (by omega), hpSibN]; omega⟩
      refine call_then hpcB hmemcpy hmcPre fun st38 hpc38a ⟨_, hcpy38, hsame38_B, hsav38⟩ => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpc38a, Nat.add_assoc, hpc38_eq]
      · exact (congrArg UInt64.toBitVec hsav38.2.1).trans hspB
      · intro r hr
        have hB : stB.data.regs.getXReg r = stA.data.regs.getXReg r := by
          cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq hmEv hmB rfl rfl
        exact (hsav38.1 r hr).trans (hB.trans (hcalA r hr))
      · rw [hx0B, hx1B, hx2B] at hcpy38; rw [hx0B, hx2B] at hsame38_B
        have hsib38 : BytesAt st38.data.dmem (frm + 2316#64) sib := by
          have hb := bytesOf_of_bytesAt hsibB; rw [hsibL] at hb; rw [hb] at hcpy38; exact hcpy38
        have hcur38 : BytesAt st38.data.dmem (frm + 2296#64) cur :=
          bytesAt_preserve_range hsame38_B hlo20 fun j hj hIn => by
            have hj20 : j < 20 := hcurL ▸ hj
            rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
        intro j hj
        have hj40 : j < 40 := hpairL ▸ hj
        have hpeq : pair = cur ++ sib := by simp [pair, hev]
        by_cases hj20 : j < 20
        · rw [show pair[j] = cur[j]'(by omega) by simp only [hpeq]; exact List.getElem_append_left (by omega)]
          exact hcur38 j (by omega)
        · rw [show pair[j] = sib[j - 20]'(by omega) by
            simp only [hpeq, List.getElem_append_right (show cur.length ≤ j by omega), hcurL],
            show frm + 2296#64 + BitVec.ofNat 64 j = frm + 2316#64 + BitVec.ofNat 64 (j - 20) by
              rw [addr_add, addr_add, show 2296 + j = 2316 + (j - 20) by omega]]
          exact hsib38 (j - 20) (by omega)
      · rw [hx0B, hx2B] at hsame38_B
        intro p hp'
        rw [hsame38_B p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
            hsameB_0 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                         rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
      · exact fun p hp' => hsav38.2.2 p (hkeB p hp')
    · -- Odd: pack `sib` (`pSib`) -> `frm+2296`, `memcpy(frm+2316, frm+2640, 20)`
      have hzF : stA.data.status.z = false := by rw [hflagZ, decide_eq_false hev]
      let envOd := Env.ofMachine stA.data [(frm, 2768), (pSib, 20)]
      have hapFrmSib : Apart frm 2768 pSib 20 := by
        unfold Apart at hsigAp ⊢; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp; omega
      have hwfOd : envOd.WF := Env.wf_of
        ⟨⟨fun j hj => by rw [show envOd.mem0 = stA.data.dmem from rfl, hdA]; exact mapped_frm hstk hke0 j hj, hfrmNw⟩,
         ⟨fun j hj => by change (stA.data.dmem.get? (pSib + BitVec.ofNat 64 j)).isSome = true
                         rw [hdA, hsibAt0 j (by omega)]; rfl, by dsimp only; unfold NoWrap; omega⟩, trivial⟩
        (List.pairwise_pair.mpr hapFrmSib)
      have hx21A : stA.data.regs.X21.toBitVec = pSib :=
        (congrArg UInt64.toBitVec (hcalA .X21 (by decide))).trans hx21_0
      have hx22A : stA.data.regs.X22.toBitVec = frm + 2640#64 :=
        (congrArg UInt64.toBitVec (hcalA .X22 (by decide))).trans hx22_0
      have hmOd : Match envOd sB37Od stA.data :=
        { (match_ofMachine (regions := [(frm, 2768), (pSib, 20)]) (sregions := [(2768, true), (20, false)]) (sp₀ := .ptr 0 0)
            (known := [(.X22, .ptr 0 2640), (.X21, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
            ⟨rfl, fun _ => hfrmAl, rfl, (fun h => by cases h), trivial⟩
            (hspA.trans (BitVec.add_zero _).symm)
            ⟨hx22A, by change stA.data.regs.X21.toBitVec = pSib + BitVec.ofInt 64 0
                       rw [hx21A, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
            trivial trivial trivial) with
          flags := fun _ h => by
            cases h; cases hs : stA.data.status with
            | mk n z c v =>
              dsimp only [SFlags.eval, SBool.eval, envOd, Env.ofMachine]
              rw [hs] at hzF ⊢; dsimp only at hzF ⊢; rw [hzF] }
      refine exec_at (infix_of b37b_in_code (by decide) hp) vb_b37b_odd hwfOd hpcA' hmOd
        fun stB hmB hpcB => ?_
      have hkeB : Kept m0.dmem stB.data.dmem := fun p hp' => hmB.kept hwfOd p (by rw [show envOd.mem0 = stA.data.dmem from rfl, hdA]; exact hke0 p hp')
      have hspB : stB.data.regs.SP.toBitVec = frm := hmB.sp.trans (BitVec.add_zero _)
      have hsameB_0 : SameOutside st0.data.dmem stB.data.dmem (InRange (frm + 2296#64) 20) := fun p hp' => by
        rw [← hdA]
        by_cases hIn0 : InRange frm 2768 p
        · rw [inRange_iff hfrmNw] at hIn0
          obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
            ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
          have hne : j < 2296 ∨ 2316 ≤ j := by
            by_contra hc; push Not at hc
            exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
          exact mem_of_miss hmB (r := 0) (i := j) rfl hj (by solve_fw_miss)
        · exact same_region hmB hwfOd (r := 0) rfl (by decide) p hIn0
      have hldSib : ∀ t < 20, envOd.load 1 t 1 = BitVec.ofNat 64 (sib.getD t 0).toNat := fun t ht => by
        rw [load1_eq envOd (r := 1) (off := t) (a := pSib) (sz := 20) rfl,
          show envOd.mem0 = stA.data.dmem from rfl, hdA, hsibAt0 t (by omega), Option.getD_some]
        apply congrArg (BitVec.ofNat 64); apply congrArg UInt8.toNat
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < sib.length by omega)]
      have hlo20 : BytesAt stB.data.dmem (frm + 2296#64) sib := by
        refine bytesAt_20_of_packs hsibL ?_ ?_ ?_
        · intro j hj
          rw [addr_add, mem_of_hit hmB (r := 0) (i := 2296 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldSib 0 (by decide), hldSib 1 (by decide), hldSib 2 (by decide), hldSib 3 (by decide),
            hldSib 4 (by decide), hldSib 5 (by decide), hldSib 6 (by decide), hldSib 7 (by decide)]; rfl
        · intro j hj
          rw [addr_add, show 2296 + (8 + j) = 2304 + j by omega,
            mem_of_hit hmB (r := 0) (i := 2304 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldSib 8 (by decide), hldSib 9 (by decide), hldSib 10 (by decide), hldSib 11 (by decide),
            hldSib 12 (by decide), hldSib 13 (by decide), hldSib 14 (by decide), hldSib 15 (by decide)]; rfl
        · intro j hj
          rw [addr_add, show 2296 + (16 + j) = 2312 + j by omega,
            mem_of_hit hmB (r := 0) (i := 2312 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
          simp only [Sym.eval, hldSib 16 (by decide), hldSib 17 (by decide), hldSib 18 (by decide), hldSib 19 (by decide)]; rfl
      have hx0B : stB.data.regs.X0.toBitVec = frm + 2316#64 := by
        change (stB.data.regs.getXReg .X0).toBitVec = _; rw [hmB.regs .X0 _ rfl]
        change BinOp.apply .add .W64 (stA.data.regs.getXReg .X19).toBitVec 20#64 = _
        rw [add_w64_eq, (congrArg UInt64.toBitVec (hcalA .X19 (by decide))).trans hx19_0, addr_add]
      have hx1B : stB.data.regs.X1.toBitVec = frm + 2640#64 := by
        change (stB.data.regs.getXReg .X1).toBitVec = _; rw [hmB.regs .X1 _ rfl]; rfl
      have hx2B : stB.data.regs.X2.toNat = 20 := by
        have h : stB.data.regs.X2.toBitVec = 20#64 := hmB.regs .X2 _ rfl
        have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
      have hcurB : BytesAt stB.data.dmem (frm + 2640#64) cur :=
        bytesAt_preserve_range hsameB_0 hcur0 fun j hj hIn => by
          have hj20 : j < 20 := hcurL ▸ hj
          rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
      have hmcPre : MemcpyPre stB.data := by
        unfold MemcpyPre; rw [hx0B, hx1B, hx2B]
        exact ⟨hmapFrm 2316 20 (by decide) hkeB, hmapFrm 2640 20 (by decide) hkeB,
          hnoFrm 2316 20 (by decide), hnoFrm 2640 20 (by decide),
          by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
      refine call_then hpcB hmemcpy hmcPre fun st38 hpc38a ⟨_, hcpy38, hsame38_B, hsav38⟩ => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpc38a, Nat.add_assoc, hpc38_eq]
      · exact (congrArg UInt64.toBitVec hsav38.2.1).trans hspB
      · intro r hr
        have hB : stB.data.regs.getXReg r = stA.data.regs.getXReg r := by
          cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq hmOd hmB rfl rfl
        exact (hsav38.1 r hr).trans (hB.trans (hcalA r hr))
      · rw [hx0B, hx1B, hx2B] at hcpy38; rw [hx0B, hx2B] at hsame38_B
        have hcur38 : BytesAt st38.data.dmem (frm + 2316#64) cur := by
          have hb := bytesOf_of_bytesAt hcurB; rw [hcurL] at hb; rw [hb] at hcpy38; exact hcpy38
        have hsib38 : BytesAt st38.data.dmem (frm + 2296#64) sib :=
          bytesAt_preserve_range hsame38_B hlo20 fun j hj hIn => by
            have hj20 : j < 20 := hsibL ▸ hj
            rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
        intro j hj
        have hj40 : j < 40 := hpairL ▸ hj
        have hpeq : pair = sib ++ cur := by simp only [pair, hev, ↓reduceIte]
        by_cases hj20 : j < 20
        · rw [show pair[j] = sib[j]'(by omega) by simp only [hpeq]; exact List.getElem_append_left (by omega)]
          exact hsib38 j (by omega)
        · rw [show pair[j] = cur[j - 20]'(by omega) by
            simp only [hpeq, List.getElem_append_right (show sib.length ≤ j by omega), hsibL],
            show frm + 2296#64 + BitVec.ofNat 64 j = frm + 2316#64 + BitVec.ofNat 64 (j - 20) by
              rw [addr_add, addr_add, show 2296 + j = 2316 + (j - 20) by omega]]
          exact hcur38 (j - 20) (by omega)
      · rw [hx0B, hx2B] at hsame38_B
        intro p hp'
        rw [hsame38_B p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                          rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
            hsameB_0 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                         rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
      · exact fun p hp' => hsav38.2.2 p (hkeB p hp')
  -- Phase B: `b38` (tree ADRS + memset) + `b39..b42` (3×update + finalize) + `b43` (repack + loop branch)
  refine Eventually.bind hphaseA fun st38 ⟨hpc38, hsp38, hcal38, hpair38, hsame38_0, hke38⟩ => ?_
  have hx19_38 : st38.data.regs.X19.toBitVec = frm + 2296#64 := (congrArg UInt64.toBitVec (hcal38 .X19 (by decide))).trans hx19_0
  have hx20_38 : st38.data.regs.X20.toBitVec = pk := (congrArg UInt64.toBitVec (hcal38 .X20 (by decide))).trans hx20_0
  have hx21_38 : st38.data.regs.X21.toBitVec = pSib := (congrArg UInt64.toBitVec (hcal38 .X21 (by decide))).trans hx21_0
  have hx22_38 : st38.data.regs.X22.toBitVec = frm + 2640#64 := (congrArg UInt64.toBitVec (hcal38 .X22 (by decide))).trans hx22_0
  have hx23_38 : st38.data.regs.X23.toBitVec = frm + 552#64 := (congrArg UInt64.toBitVec (hcal38 .X23 (by decide))).trans hx23_0
  have hx24_38 : st38.data.regs.X24.toBitVec = BitVec.ofNat 64 (z + 1) := (congrArg UInt64.toBitVec (hcal38 .X24 (by decide))).trans hx24_0
  have hx25_38 : st38.data.regs.X25.toBitVec = BitVec.ofNat 64 (640 - 20 * z) := (congrArg UInt64.toBitVec (hcal38 .X25 (by decide))).trans hx25_0
  have hx26_38 : st38.data.regs.X26.toBitVec = 512#64 := (congrArg UInt64.toBitVec (hcal38 .X26 (by decide))).trans hx26_0
  have hx27_38 : st38.data.regs.X27.toBitVec = BitVec.ofNat 64 (e >>> z) := (congrArg UInt64.toBitVec (hcal38 .X27 (by decide))).trans hx27_0
  -- 1) b38 + memset(frm+672, 0, 344)
  set adrsT := adrs 2 0 (z + 1).toUInt32 (e >>> (z + 1)).toUInt32
  let env38 := Env.ofMachine st38.data [(frm, 2768)]
  have hwf38 : env38.WF := Env.wf_of ⟨⟨mapped_frm hstk hke38, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm38 : Match env38 sFrm st38.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp38.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b38_in_code (by decide) hp) vb_b38 hwf38 hpc38 hm38
    fun st38b hm38' hpc38b => ?_
  have hke38b : Kept m0.dmem st38b.data.dmem := fun p hp' => hm38'.kept hwf38 p (hke38 p hp')
  have hsp38b : st38b.data.regs.SP.toBitVec = frm := hm38'.sp.trans (BitVec.add_zero _)
  have hsame38b_38 : SameOutside st38.data.dmem st38b.data.dmem (InRange (frm + 472#64) 22) :=
    same_frm_writes hm38' hwf38 rfl hfrmNw (by decide) (by decide)
  have hx27_38b : st38b.data.regs.X27.toBitVec = BitVec.ofNat 64 (e >>> (z + 1)) := by
    change (st38b.data.regs.getXReg .X27).toBitVec = _; rw [hm38'.regs .X27 _ rfl]
    change UnOp.apply (.ubfm 1 31) .W32 st38.data.regs.X27.toBitVec = _
    rw [hx27_38, ubfm1_31_nat hezLt, show (e >>> z) >>> 1 = e >>> (z + 1) by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]]
  have hadrs38b : BytesAt st38b.data.dmem (frm + 472#64) adrsT := fun j hj => by
    have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
    rw [addr_add, show adrsT[j] = adrsT.getD j 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl]
    have hflat : adrsT.getD j 0 =
        if j < 9 then 0 else if j = 9 then 2 else if j < 14 then 0
        else if j < 18 then (be32 (z + 1).toUInt32).getD (j - 14) 0
        else (be32 (e >>> (z + 1)).toUInt32).getD (j - 18) 0 := by
      have h10L : (List.replicate 9 (0 : UInt8) ++ [2]).length = 10 := rfl
      have h14L : (List.replicate 9 (0 : UInt8) ++ [2] ++ be32 0).length = 14 := rfl
      have h18L : (List.replicate 9 (0 : UInt8) ++ [2] ++ be32 0 ++ be32 (z + 1).toUInt32).length = 18 := by
        simp [length_be32]
      have hbe0 : be32 0 = [0, 0, 0, 0] := rfl
      simp only [adrsT, adrs]
      by_cases h10 : j < 10
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          show List.replicate 9 (0 : UInt8) ++ [2] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 2] from rfl]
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
    · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [show j < 9 by omega, ↓reduceIte]; show some (byteOf 0#64 j) = some 0; interval_cases j <;> rfl
    · by_cases h12 : j < 12
      · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st38.data.regs.X26.toBitVec (j - 8)) = _
        rw [hx26_38]; interval_cases j <;> rfl
      · by_cases h14 : j < 14
        · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 12) rfl (by omega) (by solve_fw_hit)]
          simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, ↓reduceIte]
          show some (byteOf 0#64 (j - 12)) = some 0; interval_cases j <;> rfl
        · by_cases h16 : j < 16
          · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 14) rfl (by omega) (by solve_fw_hit)]
            simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, show j < 18 by omega, ↓reduceIte]
            change some (byteOf (UnOp.apply .rev .W32 st38.data.regs.X24.toBitVec) (j - 14)) = _
            rw [hx24_38, byteOf_rev32_ofNat (by omega) (by omega)]
          · by_cases h18 : j < 18
            · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 16) rfl (by omega) (by solve_fw_hit)]
              simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte]
              change some (byteOf (UnOp.apply (.ubfm 16 31) .W32 (UnOp.apply .rev .W32 st38.data.regs.X24.toBitVec)) (j - 16)) = _
              rw [ubfm16_31_byte _ (by omega), hx24_38, byteOf_rev32_ofNat (by omega) (by omega),
                show 2 + (j - 16) = j - 14 by omega]
            · by_cases h20 : j < 20
              · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 18) rfl (by omega) (by solve_fw_hit)]
                simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte]
                change some (byteOf (UnOp.apply .rev .W32 (UnOp.apply (.ubfm 1 31) .W32 st38.data.regs.X27.toBitVec)) (j - 18)) = _
                rw [hx27_38, ubfm1_31_nat hezLt,
                  show (e >>> z) >>> 1 = e >>> (z + 1) by
                    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                      Nat.div_div_eq_div_mul, ← Nat.pow_add],
                  byteOf_rev32_ofNat hez1Lt (by omega)]
              · rw [mem_of_hit hm38' (r := 0) (i := 472 + j) (t := j - 20) rfl (by omega) (by solve_fw_hit)]
                simp only [show ¬ j < 9 by omega, show ¬ j = 9 by omega, h14, h18, ↓reduceIte]
                change some (byteOf (UnOp.apply (.ubfm 16 31) .W32 (UnOp.apply .rev .W32
                  (UnOp.apply (.ubfm 1 31) .W32 st38.data.regs.X27.toBitVec))) (j - 20)) = _
                rw [ubfm16_31_byte _ (by omega), hx27_38, ubfm1_31_nat hezLt,
                  show (e >>> z) >>> 1 = e >>> (z + 1) by
                    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                      Nat.div_div_eq_div_mul, ← Nat.pow_add],
                  byteOf_rev32_ofNat hez1Lt (by omega), show 2 + (j - 20) = j - 18 by omega]
  have hx0_38b : st38b.data.regs.X0.toBitVec = frm + 672#64 := by
    change (st38b.data.regs.getXReg .X0).toBitVec = _; rw [hm38'.regs .X0 _ rfl]; rfl
  have hx1_38b : st38b.data.regs.X1.toBitVec = 0#64 := by
    change (st38b.data.regs.getXReg .X1).toBitVec = _; rw [hm38'.regs .X1 _ rfl]; rfl
  have hx2_38b : st38b.data.regs.X2.toNat = 344 := by
    have h : st38b.data.regs.X2.toBitVec = 344#64 := hm38'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hmsPre : MemsetPre st38b.data := by
    unfold MemsetPre; rw [hx0_38b, hx2_38b]
    exact ⟨hmapFrm 672 344 (by decide) hke38b, hnoFrm 672 344 (by decide)⟩
  refine call_then hpc38b hmemset hmsPre fun st39 hpc39a ⟨_, hfil39, hsame39_38b, hsav39⟩ => ?_
  rw [hx0_38b, hx2_38b, show st38b.data.regs.X1.toUInt8 = 0 by
    rw [show st38b.data.regs.X1 = 0 from UInt64.toBitVec_inj.mp hx1_38b]; rfl] at hfil39
  rw [hx0_38b, hx2_38b] at hsame39_38b
  have hsame39_0 : SameOutside st0.data.dmem st39.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame39_38b p (fun h => hp' (.inr (.inr (.inl h)))),
        hsame38b_38 p (fun h => hp' (.inl h)),
        hsame38_0 p (fun h => hp' (.inr (.inr (.inr (.inl h)))))]
  have hsame39_sb : SameOutside m0.dmem st39.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame39_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hke39 : Kept m0.dmem st39.data.dmem := fun p hp' => hsav39.2.2 p (hke38b p hp')
  have hsp39 : st39.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav39.2.1).trans hsp38b
  have hpc39 : st39.pc = Host.addrOf (k + VerifyBytes.b39Offset) := by rw [hpc39a, Nat.add_assoc, VerifyBytes.b38_next]
  have hcal39 : ∀ r, r ∈ ([.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26] : List XReg) →
      st39.data.regs.getXReg r = st38.data.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav39.1 _ (by decide)).trans (Match.reg_eq hm38 hm38' rfl rfl)
  have hx27_39 : st39.data.regs.X27.toBitVec = BitVec.ofNat 64 (e >>> (z + 1)) :=
    (congrArg UInt64.toBitVec (hsav39.1 .X27 (by decide))).trans hx27_38b
  -- 2) b39 + update(frm+672, pk, 20)
  refine exec_at (infix_of VerifyBytes.b39_in_code (by decide) hp) vb_b39 (Env.wf_nil _) hpc39 (match_nil _)
    fun st39b hm39b hpc39b => ?_
  have hd39b : st39b.data.dmem = st39.data.dmem := hm39b.dmem_eq (Env.wf_nil _) rfl
  have hsp39b : st39b.data.regs.SP.toBitVec = frm := hm39b.sp.trans hsp39
  have hx0_39b : st39b.data.regs.X0.toBitVec = frm + 672#64 := by
    change (st39b.data.regs.getXReg .X0).toBitVec = _; rw [hm39b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st39.data.regs.SP.toBitVec 672#64 = _; rw [add_w64_eq, hsp39]
  have hx1_39b : st39b.data.regs.X1.toBitVec = pk := by
    change (st39b.data.regs.getXReg .X1).toBitVec = _; rw [hm39b.regs .X1 _ rfl]
    exact (congrArg UInt64.toBitVec (hcal39 .X20 (by simp))).trans hx20_38
  have hx2_39b : st39b.data.regs.X2.toNat = 20 := by
    have h : st39b.data.regs.X2.toBitVec = 20#64 := hm39b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hholds0 : HasherHolds (EthXmss.Model.Arm.bytesOf st39.data.dmem (frm + 672#64) 344) [] := by
    have hb := bytesOf_of_bytesAt hfil39; rw [List.length_replicate] at hb; rw [hb]; exact holds_new
  have hpkAt39 : BytesAt st39.data.dmem pk (slice pkB 0 20) := fun j hj => by
    have hj20 : j < 20 := by rw [slice_len pkB (by omega)] at hj; exact hj
    rw [hsame39_sb _ (by unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
                         change ¬ InRange sb 3408 (pk + BitVec.ofNat 64 j); rw [inRange_iff hsbNw, add_toNat (by omega)]; omega)]
    simpa [slice] using hpkB j (by omega)
  have hupd1Pre : Update.UpdatePre [] st39b.data := by
    unfold Update.UpdatePre; rw [hd39b, hx0_39b, hx1_39b, hx2_39b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd39b ▸ hke39) hsp39b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame39_sb, hrcNw, apart_sb_callee hstk hsp39b (by decide) hrcAp⟩,
      hmapFrm 672 344 (by decide) hke39, hnoFrm 672 344 (by decide),
      apart_frm_callee hstk hsp39b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds0,
      fun j hj => by change (st39.data.dmem.get? (pk + BitVec.ofNat 64 j)).isSome = true
                     rw [hpkAt39 j (by rw [slice_len pkB (by omega)]; exact hj)]; rfl,
      by unfold NoWrap; omega,
      by have := apart_sb_callee hstk hsp39b (s := Update.updateStack) (by decide) hpkAp
         unfold Apart at this ⊢; omega,
      by have h : Apart pk 40 (frm + 672#64) 344 := apart_sb_frm hstk (o := 672) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc39b (hupdate []) hupd1Pre fun st40 hpc40a ⟨hholds1, hsame40_39b, hsav40⟩ => ?_
  rw [hd39b, hx0_39b, hx1_39b, hx2_39b] at hholds1; rw [hd39b, hx0_39b] at hsame40_39b
  have hpkBytes : EthXmss.Model.Arm.bytesOf st39.data.dmem pk 20 = slice pkB 0 20 := by
    have hb := bytesOf_of_bytesAt hpkAt39; rw [slice_len pkB (by omega)] at hb; exact hb
  rw [hpkBytes, List.nil_append] at hholds1
  have hsame40_0 : SameOutside st0.data.dmem st40.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame40_39b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inr (.inl h344)))
                          · exact hp' (.inr (.inr (.inr (.inr (.inr (inRange_callee_640 hstk hsp39b (by decide) hst))))))),
        hsame39_0 p hp']
  have hsame40_sb : SameOutside m0.dmem st40.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame40_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hke40 : Kept m0.dmem st40.data.dmem := fun p hp' => hsav40.2.2 p (by rw [hd39b]; exact hke39 p hp')
  have hsp40 : st40.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav40.2.1).trans hsp39b
  have hpc40 : st40.pc = Host.addrOf (k + VerifyBytes.b40Offset) := by rw [hpc40a, Nat.add_assoc, VerifyBytes.b39_next]
  have hcal40 : ∀ r, calleeSaved r = true → st40.data.regs.getXReg r = st39.data.regs.getXReg r := fun r hr =>
    (hsav40.1 r hr).trans (Match.reg_eq (r := r) (match_nil _) hm39b
      (show (init []).reg r = some (.reg r) by cases r <;> rfl)
      (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl))
  -- 3) b40 + update(frm+672, frm+472, 22)
  refine exec_at (infix_of VerifyBytes.b40_in_code (by decide) hp) vb_b40 (Env.wf_nil _) hpc40 (match_nil _)
    fun st40b hm40b hpc40b => ?_
  have hd40b : st40b.data.dmem = st40.data.dmem := hm40b.dmem_eq (Env.wf_nil _) rfl
  have hsp40b : st40b.data.regs.SP.toBitVec = frm := hm40b.sp.trans hsp40
  have hx0_40b : st40b.data.regs.X0.toBitVec = frm + 672#64 := by
    change (st40b.data.regs.getXReg .X0).toBitVec = _; rw [hm40b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st40.data.regs.SP.toBitVec 672#64 = _; rw [add_w64_eq, hsp40]
  have hx1_40b : st40b.data.regs.X1.toBitVec = frm + 472#64 := by
    change (st40b.data.regs.getXReg .X1).toBitVec = _; rw [hm40b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st40.data.regs.SP.toBitVec 472#64 = _; rw [add_w64_eq, hsp40]
  have hx2_40b : st40b.data.regs.X2.toNat = 22 := by
    have h : st40b.data.regs.X2.toBitVec = 22#64 := hm40b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hupd2Pre : Update.UpdatePre (slice pkB 0 20) st40b.data := by
    unfold Update.UpdatePre; rw [hd40b, hx0_40b, hx1_40b, hx2_40b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd40b ▸ hke40) hsp40b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame40_sb, hrcNw, apart_sb_callee hstk hsp40b (by decide) hrcAp⟩,
      hmapFrm 672 344 (by decide) hke40, hnoFrm 672 344 (by decide),
      apart_frm_callee hstk hsp40b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds1,
      hmapFrm 472 22 (by decide) hke40, hnoFrm 472 22 (by decide),
      apart_frm_callee hstk hsp40b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc40b (hupdate (slice pkB 0 20)) hupd2Pre fun st41 hpc41a ⟨hholds2, hsame41_40b, hsav41⟩ => ?_
  rw [hd40b, hx0_40b, hx1_40b, hx2_40b] at hholds2; rw [hd40b, hx0_40b] at hsame41_40b
  have hadrs40 : BytesAt st40.data.dmem (frm + 472#64) adrsT :=
    bytesAt_preserve_range hsame40_39b (bytesAt_preserve_range hsame39_38b hadrs38b fun j hj hIn => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega)
    fun j hj => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add]; rintro (h344 | hst)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
      · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (472 + j)) := inRange_callee_640 hstk hsp39b (by decide) hst
        rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
  have hadrsBytes : EthXmss.Model.Arm.bytesOf st40.data.dmem (frm + 472#64) 22 = adrsT := by
    have hb := bytesOf_of_bytesAt hadrs40; rw [length_adrs] at hb; exact hb
  rw [hadrsBytes] at hholds2
  have hsame41_0 : SameOutside st0.data.dmem st41.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame41_40b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inr (.inl h344)))
                          · exact hp' (.inr (.inr (.inr (.inr (.inr (inRange_callee_640 hstk hsp40b (by decide) hst))))))),
        hsame40_0 p hp']
  have hsame41_sb : SameOutside m0.dmem st41.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame41_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hke41 : Kept m0.dmem st41.data.dmem := fun p hp' => hsav41.2.2 p (by rw [hd40b]; exact hke40 p hp')
  have hsp41 : st41.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav41.2.1).trans hsp40b
  have hpc41 : st41.pc = Host.addrOf (k + VerifyBytes.b41Offset) := by rw [hpc41a, Nat.add_assoc, VerifyBytes.b40_next]
  have hcal41 : ∀ r, calleeSaved r = true → st41.data.regs.getXReg r = st39.data.regs.getXReg r := fun r hr =>
    (hsav41.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm40b
      (show (init []).reg r = some (.reg r) by cases r <;> rfl)
      (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl)).trans (hcal40 r hr))
  -- 4) b41 + update(frm+672, frm+2296, 40)
  refine exec_at (infix_of VerifyBytes.b41_in_code (by decide) hp) vb_b41 (Env.wf_nil _) hpc41 (match_nil _)
    fun st41b hm41b hpc41b => ?_
  have hd41b : st41b.data.dmem = st41.data.dmem := hm41b.dmem_eq (Env.wf_nil _) rfl
  have hsp41b : st41b.data.regs.SP.toBitVec = frm := hm41b.sp.trans hsp41
  have hx0_41b : st41b.data.regs.X0.toBitVec = frm + 672#64 := by
    change (st41b.data.regs.getXReg .X0).toBitVec = _; rw [hm41b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st41.data.regs.SP.toBitVec 672#64 = _; rw [add_w64_eq, hsp41]
  have hx1_41b : st41b.data.regs.X1.toBitVec = frm + 2296#64 := by
    change (st41b.data.regs.getXReg .X1).toBitVec = _; rw [hm41b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st41.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp41]
  have hx2_41b : st41b.data.regs.X2.toNat = 40 := by
    have h : st41b.data.regs.X2.toBitVec = 40#64 := hm41b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hupd3Pre : Update.UpdatePre (slice pkB 0 20 ++ adrsT) st41b.data := by
    unfold Update.UpdatePre; rw [hd41b, hx0_41b, hx1_41b, hx2_41b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd41b ▸ hke41) hsp41b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame41_sb, hrcNw, apart_sb_callee hstk hsp41b (by decide) hrcAp⟩,
      hmapFrm 672 344 (by decide) hke41, hnoFrm 672 344 (by decide),
      apart_frm_callee hstk hsp41b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds2,
      hmapFrm 2296 40 (by decide) hke41, hnoFrm 2296 40 (by decide),
      apart_frm_callee hstk hsp41b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc41b (hupdate (slice pkB 0 20 ++ adrsT)) hupd3Pre fun st42 hpc42a ⟨hholds3, hsame42_41b, hsav42⟩ => ?_
  rw [hd41b, hx0_41b, hx1_41b, hx2_41b] at hholds3; rw [hd41b, hx0_41b] at hsame42_41b
  have hpair41 : BytesAt st41.data.dmem (frm + 2296#64) pair :=
    bytesAt_preserve_range hsame41_40b (bytesAt_preserve_range hsame40_39b
      (bytesAt_preserve_range hsame39_38b (bytesAt_preserve_range hsame38b_38 hpair38 fun j hj hIn => by
        have hj40 : j < 40 := hpairL ▸ hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega)
      fun j hj hIn => by
        have hj40 : j < 40 := hpairL ▸ hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega)
      fun j hj => by
        have hj40 : j < 40 := hpairL ▸ hj; rw [addr_add]; rintro (h344 | hst)
        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
        · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (2296 + j)) := inRange_callee_640 hstk hsp39b (by decide) hst
          rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega)
      fun j hj => by
        have hj40 : j < 40 := hpairL ▸ hj; rw [addr_add]; rintro (h344 | hst)
        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
        · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (2296 + j)) := inRange_callee_640 hstk hsp40b (by decide) hst
          rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
  have hpairBytes : EthXmss.Model.Arm.bytesOf st41.data.dmem (frm + 2296#64) 40 = pair := by
    have hb := bytesOf_of_bytesAt hpair41; rw [hpairL] at hb; exact hb
  rw [hpairBytes] at hholds3
  have hsame42_0 : SameOutside st0.data.dmem st42.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame42_41b p (by rintro (h344 | hst)
                          · exact hp' (.inr (.inr (.inl h344)))
                          · exact hp' (.inr (.inr (.inr (.inr (.inr (inRange_callee_640 hstk hsp41b (by decide) hst))))))),
        hsame41_0 p hp']
  have hsame42_sb : SameOutside m0.dmem st42.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame42_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  have hke42 : Kept m0.dmem st42.data.dmem := fun p hp' => hsav42.2.2 p (by rw [hd41b]; exact hke41 p hp')
  have hsp42 : st42.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav42.2.1).trans hsp41b
  have hpc42 : st42.pc = Host.addrOf (k + VerifyBytes.b42Offset) := by rw [hpc42a, Nat.add_assoc, VerifyBytes.b41_next]
  have hcal42 : ∀ r, calleeSaved r = true → st42.data.regs.getXReg r = st39.data.regs.getXReg r := fun r hr =>
    (hsav42.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm41b
      (show (init []).reg r = some (.reg r) by cases r <;> rfl)
      (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl)).trans (hcal41 r hr))
  -- 5) b42 + finalize(frm+552, frm+672)
  refine exec_at (infix_of VerifyBytes.b42_in_code (by decide) hp) vb_b42 (Env.wf_nil _) hpc42 (match_nil _)
    fun st42b hm42b hpc42b => ?_
  have hd42b : st42b.data.dmem = st42.data.dmem := hm42b.dmem_eq (Env.wf_nil _) rfl
  have hsp42b : st42b.data.regs.SP.toBitVec = frm := hm42b.sp.trans hsp42
  have hx0_42b : st42b.data.regs.X0.toBitVec = frm + 552#64 := by
    change (st42b.data.regs.getXReg .X0).toBitVec = _; rw [hm42b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st42.data.regs.SP.toBitVec 552#64 = _; rw [add_w64_eq, hsp42]
  have hx1_42b : st42b.data.regs.X1.toBitVec = frm + 672#64 := by
    change (st42b.data.regs.getXReg .X1).toBitVec = _; rw [hm42b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st42.data.regs.SP.toBitVec 672#64 = _; rw [add_w64_eq, hsp42]
  have hfinPre : Finalize.FinalizePre (slice pkB 0 20 ++ adrsT ++ pair) st42b.data := by
    unfold Finalize.FinalizePre; rw [hd42b, hx0_42b, hx1_42b]
    refine ⟨stackOk_at_frm (by decide) hstk (hd42b ▸ hke42) hsp42b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame42_sb, hrcNw, apart_sb_callee hstk hsp42b (by decide) hrcAp⟩,
      hmapFrm 672 344 (by decide) hke42, hnoFrm 672 344 (by decide),
      apart_frm_callee hstk hsp42b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds3,
      hmapFrm 552 32 (by decide) hke42, hnoFrm 552 32 (by decide),
      apart_frm_callee hstk hsp42b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc42b (hfinalize (slice pkB 0 20 ++ adrsT ++ pair)) hfinPre
    fun st43 hpc43a ⟨hout43, hsame43_42b, hsav43⟩ => ?_
  rw [hx0_42b] at hout43; rw [hd42b, hx0_42b, hx1_42b] at hsame43_42b
  have hsame43_0 : SameOutside st0.data.dmem st43.data.dmem (FoldMod frm sb) := fun p hp' => by
    rw [hsame43_42b p (by rintro (h32 | h344 | hst)
                          · exact hp' (.inr (.inl h32))
                          · exact hp' (.inr (.inr (.inl h344)))
                          · exact hp' (.inr (.inr (.inr (.inr (.inr (inRange_callee_640 hstk hsp42b (by decide) hst))))))),
        hsame42_0 p hp']
  have hke43 : Kept m0.dmem st43.data.dmem := fun p hp' => hsav43.2.2 p (by rw [hd42b]; exact hke42 p hp')
  have hsp43 : st43.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav43.2.1).trans hsp42b
  have hpc43 : st43.pc = Host.addrOf (k + VerifyBytes.b43Offset) := by rw [hpc43a, Nat.add_assoc, VerifyBytes.b42_next]
  have hcal43 : ∀ r, calleeSaved r = true → st43.data.regs.getXReg r = st39.data.regs.getXReg r := fun r hr => by
    refine (hsav43.1 r hr).trans ((?_: st42b.data.regs.getXReg r = st42.data.regs.getXReg r).trans (hcal42 r hr))
    cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq (match_nil _) hm42b rfl rfl
  -- 6) b43 (`sB43`): repack `[frm+552..572)` -> `[frm+2640..2660)`, advance X21/X24/X25, branch if X25 ≠ 20
  let env43 := Env.ofMachine st43.data [(frm, 2768)]
  have hwf43 : env43.WF := Env.wf_of ⟨⟨mapped_frm hstk hke43, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hx23_43 : st43.data.regs.X23.toBitVec = frm + 552#64 :=
    (congrArg UInt64.toBitVec ((hcal43 .X23 (by decide)).trans (hcal39 .X23 (by simp)))).trans hx23_38
  have hm43 : Match env43 sB43 st43.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp43.trans (BitVec.add_zero _).symm) ⟨hx23_43, trivial⟩ trivial trivial trivial
  have hld552 : ∀ t < 20, env43.load 0 (552 + t) 1 =
      BitVec.ofNat 64 ((th (slice pkB 0 20) adrsT pair).getD t 0).toNat := fun t ht =>
    load1_out552' rfl (XmssModel.length_hashBytes _) hout43 ht
  refine exec_at (infix_of VerifyBytes.b43_in_code (by decide) hp) vb_b43 hwf43 hpc43 hm43
    fun st' hm43' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx25_43 : st43.data.regs.X25.toBitVec = BitVec.ofNat 64 (640 - 20 * z) :=
      (congrArg UInt64.toBitVec ((hcal43 .X25 (by decide)).trans (hcal39 .X25 (by simp)))).trans hx25_38
    have hcond : (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (640 - 20 * z)) 20#64) = decide (z + 1 < 32) := by
      simp only [CmpOp.apply, low, RegWidth.bits, MemWidth.bits, take64_eq]
      rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
      constructor
      · intro hne; by_contra hge; apply hne
        rw [show 640 - 20 * z = 20 by omega]
      · intro hlt heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
    simp only [PcOk, SBool.eval, Sym.eval] at hpc'
    change st'.pc = if (!CmpOp.apply .eq .W64 st43.data.regs.X25.toBitVec 20#64) = true then _ else _ at hpc'
    rw [hx25_43, hcond] at hpc'
    by_cases hlt : z + 1 < 32
    · simp only [hlt, decide_true, ↓reduceIte] at hpc' ⊢; exact hpc'.trans (hp.label VerifyBytes.label_10_at)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc' ⊢
      rw [hpc', Nat.add_assoc, VerifyBytes.b43_next]
  · exact hm43'.sp.trans (BitVec.add_zero _)
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X19) hm43 hm43' rfl rfl).trans
      ((hcal43 .X19 (by decide)).trans (hcal39 .X19 (by simp))))).trans hx19_38
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X20) hm43 hm43' rfl rfl).trans
      ((hcal43 .X20 (by decide)).trans (hcal39 .X20 (by simp))))).trans hx20_38
  · change (st'.data.regs.getXReg .X21).toBitVec = _; rw [hm43'.regs .X21 _ rfl]
    change BinOp.apply .add .W64 (st43.data.regs.getXReg .X21).toBitVec 20#64 = _
    rw [add_w64_eq, (congrArg UInt64.toBitVec ((hcal43 .X21 (by decide)).trans (hcal39 .X21 (by simp)))).trans hx21_38]
    simp only [pSib, addr_add, show 1624 + 20 * z + 20 = 1624 + 20 * (z + 1) by omega]
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X22) hm43 hm43' rfl rfl).trans
      ((hcal43 .X22 (by decide)).trans (hcal39 .X22 (by simp))))).trans hx22_38
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X23) hm43 hm43' rfl rfl).trans
      ((hcal43 .X23 (by decide)).trans (hcal39 .X23 (by simp))))).trans hx23_38
  · change (st'.data.regs.getXReg .X24).toBitVec = _; rw [hm43'.regs .X24 _ rfl]
    change BinOp.apply .add .W32 (st43.data.regs.getXReg .X24).toBitVec 1#64 = _
    rw [(congrArg UInt64.toBitVec ((hcal43 .X24 (by decide)).trans (hcal39 .X24 (by simp)))).trans hx24_38]
    exact add_w32_one (by omega)
  · change (st'.data.regs.getXReg .X25).toBitVec = _; rw [hm43'.regs .X25 _ rfl]
    change BinOp.apply .sub .W64 (st43.data.regs.getXReg .X25).toBitVec 20#64 = _
    rw [(congrArg UInt64.toBitVec ((hcal43 .X25 (by decide)).trans (hcal39 .X25 (by simp)))).trans hx25_38]
    exact sub_w64_20 hz
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X26) hm43 hm43' rfl rfl).trans
      ((hcal43 .X26 (by decide)).trans (hcal39 .X26 (by simp))))).trans hx26_38
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X27) hm43 hm43' rfl rfl).trans
      (hcal43 .X27 (by decide)))).trans hx27_39
  · have hsame'_0 : SameOutside st0.data.dmem st'.data.dmem (FoldMod frm sb) := fun p hp' =>
      (same_frm_writes hm43' hwf43 rfl hfrmNw (by decide) (by decide) p
        (fun h => hp' (.inr (.inr (.inr (.inr (.inl h))))))).trans (hsame43_0 p hp')
    exact frameSaved_preserve hsame'_0 hfs0
      (fun j hj => foldMod_disj_frm hstk (by omega)) (fun j hj => foldMod_disj_frm hstk (by omega))
  · refine bytesAt_20_of_packs (length_th _ _ _) ?_ ?_ ?_
    · intro j hj
      rw [addr_add, mem_of_hit hm43' (r := 0) (i := 2640 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 0 (by decide), hld552 1 (by decide), hld552 2 (by decide), hld552 3 (by decide),
        hld552 4 (by decide), hld552 5 (by decide), hld552 6 (by decide), hld552 7 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2640 + (8 + j) = 2648 + j by omega,
        mem_of_hit hm43' (r := 0) (i := 2648 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 8 (by decide), hld552 9 (by decide), hld552 10 (by decide), hld552 11 (by decide),
        hld552 12 (by decide), hld552 13 (by decide), hld552 14 (by decide), hld552 15 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2640 + (16 + j) = 2656 + j by omega,
        mem_of_hit hm43' (r := 0) (i := 2656 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 16 (by decide), hld552 17 (by decide), hld552 18 (by decide), hld552 19 (by decide)]; rfl
  · intro p hp'
    have hsame'_0 : SameOutside st0.data.dmem st'.data.dmem (FoldMod frm sb) := fun q hq =>
      (same_frm_writes hm43' hwf43 rfl hfrmNw (by decide) (by decide) q
        (fun h => hq (.inr (.inr (.inr (.inr (.inl h))))))).trans (hsame43_0 q hq)
    rw [hsame'_0 p (fun h => hp' (foldMod_in_sb hstk h)), hsame0 p hp']
  · exact fun p hp' => hm43'.kept hwf43 p (hke43 p hp')

/-- Stage 6 (`.LVerifyBytes_10`: 32 Merkle fold iterations + `b44` `memcmp` + `b45` branch + epilogue). -/
theorem stage6_fold_and_cmp_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB leaf : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0) (hleafL : leaf.length = 20)
    (hver : xmssVerifyBytes pkB msgB sigB =
      (root (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) (Signature.fromBytes sigB).path leaf == pkB.drop 20))
    (hpc0 : st0.pc = Host.addrOf (k + VerifyBytes.b37Offset))
    (hsp0 : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx19_0 : st0.data.regs.X19.toBitVec = stackBelow m0 vbFrameSize + 2296#64)
    (hx20_0 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx21_0 : st0.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64)
    (hx22_0 : st0.data.regs.X22.toBitVec = stackBelow m0 vbFrameSize + 2640#64)
    (hx23_0 : st0.data.regs.X23.toBitVec = stackBelow m0 vbFrameSize + 552#64)
    (hx24_0 : st0.data.regs.X24.toBitVec = 1#64)
    (hx25_0 : st0.data.regs.X25.toBitVec = 640#64)
    (hx26_0 : st0.data.regs.X26.toBitVec = 512#64)
    (hx27_0 : st0.data.regs.X27.toBitVec = BitVec.ofNat 64 (u32Of (slice sigB 0 4).reverse).toNat)
    (hfs0 : FrameSaved m0 st0.data.dmem)
    (hleaf0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2640#64) leaf)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf m0 ∧ VerifyBytesPost pkB msgB sigB m0 finalState.data)
      st0 := by
  obtain ⟨hpkL, _, hsigL, hstk, _, _, hmapO, hnwO, hapO, hpkB, hpkNw, hpkAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hpkNw' : m0.regs.X1.toBitVec.toNat + 40 ≤ 2 ^ 64 := hpkNw
  set pk := m0.regs.X1.toBitVec
  set sig := m0.regs.X3.toBitVec
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set eU := u32Of (slice sigB 0 4).reverse
  set e := eU.toNat
  set path := (Signature.fromBytes sigB).path
  let foldP : Nat → List UInt8 := fun z =>
    (List.range z).foldl (fun cur i =>
      let sib := path.getD i []
      node (slice pkB 0 20) (i + 1) (e >>> (i + 1)).toUInt32
        (if e >>> i &&& 1 = 0 then cur ++ sib else sib ++ cur)) leaf
  have hpathL : path.length = 32 := by simp [path, Signature.fromBytes]
  have hfold32 : foldP 32 = root (slice pkB 0 20) eU path leaf := by
    simp only [foldP, root, pathFold, hpathL]; rfl
  have hfoldLen : ∀ z, (foldP z).length = 20 := by
    intro z; induction z with
    | zero => simpa [foldP] using hleafL
    | succ m _ =>
      dsimp only [foldP]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact length_th _ _ _
  let Inv (z : Nat) (st : MachineState) : Prop :=
    z < 32 ∧ st.pc = Host.addrOf (k + VerifyBytes.b37Offset) ∧
    st.data.regs.SP.toBitVec = frm ∧
    st.data.regs.X19.toBitVec = frm + 2296#64 ∧
    st.data.regs.X20.toBitVec = pk ∧
    st.data.regs.X21.toBitVec = sig + BitVec.ofNat 64 (1624 + 20 * z) ∧
    st.data.regs.X22.toBitVec = frm + 2640#64 ∧
    st.data.regs.X23.toBitVec = frm + 552#64 ∧
    st.data.regs.X24.toBitVec = BitVec.ofNat 64 (z + 1) ∧
    st.data.regs.X25.toBitVec = BitVec.ofNat 64 (640 - 20 * z) ∧
    st.data.regs.X26.toBitVec = 512#64 ∧
    st.data.regs.X27.toBitVec = BitVec.ofNat 64 (e >>> z) ∧
    FrameSaved m0 st.data.dmem ∧
    BytesAt st.data.dmem (frm + 2640#64) (foldP z) ∧
    SameOutside m0.dmem st.data.dmem (InRange sb verifyBytesStack) ∧
    Kept m0.dmem st.data.dmem
  have hloop : ∀ (rem z : Nat) (st : MachineState), rem + z = 32 → 0 < rem → Inv z st →
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + VerifyBytes.b44Offset) ∧
        st'.data.regs.SP.toBitVec = frm ∧
        st'.data.regs.X20.toBitVec = pk ∧
        FrameSaved m0 st'.data.dmem ∧
        BytesAt st'.data.dmem (frm + 2640#64) (root (slice pkB 0 20) eU path leaf) ∧
        SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st'.data.dmem) st := by
    intro rem; induction rem with
    | zero => intro _ _ _ hpos; omega
    | succ r ih =>
      intro z st hsum _ ⟨hz, hpc, hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hfs, hcur, hsame, hke⟩
      refine Eventually.bind (fold_step_spec hp hmemset hmemcpy hupdate hfinalize hpre hz (hfoldLen z)
          hpc hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hfs hcur hsame hke) ?_
      rintro st' ⟨hpc', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hx26', hx27', hfs', hcur', hsame', hke'⟩
      have hcurEq : foldP (z + 1) = node (slice pkB 0 20) (z + 1) (e >>> (z + 1)).toUInt32
          (if e >>> z &&& 1 = 0 then foldP z ++ slice sigB (1624 + 20 * z) 20
           else slice sigB (1624 + 20 * z) 20 ++ foldP z) := by
        dsimp only [foldP]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsib : path.getD z [] = slice sigB (1624 + 20 * z) 20 := by
          simp [path, Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]
        rw [hsib]
      rw [← hcurEq] at hcur'
      cases r with
      | zero =>
        simp only [show ¬ z + 1 < 32 by omega, ↓reduceIte] at hpc'
        rw [show z + 1 = 32 by omega, hfold32] at hcur'
        exact .done _ ⟨hpc', hsp', hx20', hfs', hcur', hsame', hke'⟩
      | succ r' =>
        simp only [show z + 1 < 32 by omega, ↓reduceIte] at hpc'
        exact ih (z + 1) st' (by omega) (by omega)
          ⟨by omega, hpc', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hx26', hx27', hfs', hcur', hsame', hke'⟩
  refine Eventually.bind (hloop 32 0 st0 rfl (by decide)
      ⟨by decide, hpc0, hsp0, hx19_0, hx20_0, hx21_0, hx22_0, hx23_0, hx24_0, hx25_0, hx26_0,
        by simpa [e, eU] using hx27_0, hfs0, by simpa [foldP] using hleaf0, hsame0, hke0⟩)
    fun st44 ⟨hpc44, hsp44, hx20_44, hfs44, hroot44, hsame44, hke44⟩ => ?_
  -- b44 + memcmp(frm+2640, pk+20, 20)
  refine exec_at (infix_of VerifyBytes.b44_in_code (by decide) hp) vb_b44 (Env.wf_nil _) hpc44 (match_nil _)
    fun st44b hm44b hpc44b => ?_
  have hd44b : st44b.data.dmem = st44.data.dmem := hm44b.dmem_eq (Env.wf_nil _) rfl
  have hsp44b : st44b.data.regs.SP.toBitVec = frm := hm44b.sp.trans hsp44
  have hx0_44b : st44b.data.regs.X0.toBitVec = frm + 2640#64 := by
    change (st44b.data.regs.getXReg .X0).toBitVec = _; rw [hm44b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st44.data.regs.SP.toBitVec 2640#64 = _; rw [add_w64_eq, hsp44]
  have hx1_44b : st44b.data.regs.X1.toBitVec = pk + 20#64 := by
    change (st44b.data.regs.getXReg .X1).toBitVec = _; rw [hm44b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st44.data.regs.X20.toBitVec 20#64 = _; rw [add_w64_eq, hx20_44]
  have hx2_44b : st44b.data.regs.X2.toNat = 20 := by
    have h : st44b.data.regs.X2.toBitVec = 20#64 := hm44b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hpk20_44 : BytesAt st44.data.dmem (pk + 20#64) (pkB.drop 20) := fun j hj => by
    have hj20 : j < 20 := by simp [hpkL] at hj; exact hj
    rw [hsame44 _ (by
      unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
      change ¬ InRange sb 3408 (pk + 20#64 + BitVec.ofNat 64 j)
      rw [inRange_iff hsbNw, addr_add, add_toNat (by omega)]; omega)]
    simp only [addr_add, List.getElem_drop]; exact hpkB (20 + j) (by omega)
  have hmcPre : MemcmpPre st44b.data := by
    unfold MemcmpPre; rw [hd44b, hx0_44b, hx1_44b, hx2_44b]
    refine ⟨fun j hj => by rw [addr_add]; exact hke44 _ (mapped_frm hstk (fun _ h => h) (2640 + j) (by omega)),
      fun j hj => by change (st44.data.dmem.get? (pk + 20#64 + BitVec.ofNat 64 j)).isSome = true
                     rw [hpk20_44 j (by simp [hpkL, hj])]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap; rw [add_toNat (show pk.toNat + 20 < 2 ^ 64 by omega)]; omega,
      by unfold Apart at hpkAp ⊢; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
         rw [add_toNat (by omega), add_toNat (show pk.toNat + 20 < 2 ^ 64 by omega)]; omega⟩
  refine call_then hpc44b hmemcmp hmcPre fun st45 hpc45a ⟨hcmp, hd45, hsav45⟩ => ?_
  rw [hd44b, hx0_44b, hx1_44b, hx2_44b] at hcmp; rw [hd44b] at hd45
  have hbytesRoot : EthXmss.Model.Arm.bytesOf st44.data.dmem (frm + 2640#64) 20 = root (slice pkB 0 20) eU path leaf := by
    have hb := bytesOf_of_bytesAt hroot44
    rw [show (root (slice pkB 0 20) eU path leaf).length = 20 by rw [← hfold32, hfoldLen]] at hb; exact hb
  have hbytesPkRoot : EthXmss.Model.Arm.bytesOf st44.data.dmem (pk + 20#64) 20 = pkB.drop 20 := by
    have hb := bytesOf_of_bytesAt hpk20_44; rw [show (pkB.drop 20).length = 20 by simp [hpkL]] at hb; exact hb
  rw [hbytesRoot, hbytesPkRoot] at hcmp
  have hsp45 : st45.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav45.2.1).trans hsp44b
  have hpc45 : st45.pc = Host.addrOf (k + VerifyBytes.b45Offset) := by rw [hpc45a, Nat.add_assoc, VerifyBytes.b44_next]
  -- b45: `ldr w23, [sp, #452]; cbz w0, .LVerifyBytes_14`
  let env45 := Env.ofMachine st45.data [(frm, 2768)]
  have hwf45 : env45.WF := Env.wf_of ⟨⟨fun j hj => by rw [show env45.mem0 = st45.data.dmem from rfl, hd45]; exact mapped_frm hstk hke44 j hj, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm45 : Match env45 sFrm st45.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp45.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b45_in_code (by decide) hp) vb_b45 hwf45 hpc45 hm45
    fun st45b hm45' hpc45b => ?_
  have hd45b : st45b.data.dmem = st44.data.dmem := (hm45'.dmem_eq hwf45 rfl).trans hd45
  have hsp45b : st45b.data.regs.SP.toBitVec = frm := hm45'.sp.trans (BitVec.add_zero _)
  have hcond : CmpOp.apply .eq .W32 st45.data.regs.X0.toBitVec 0#64 =
      (root (slice pkB 0 20) eU path leaf == pkB.drop 20) := by
    have htake : st45.data.regs.X0.toBitVec.take 32 = BitVec.setWidth 32 st45.data.regs.X0.toBitVec := by
      apply BitVec.eq_of_toNat_eq; simp [toNat_take_eq, BitVec.toNat_setWidth]
    have h0_64 : (0#64 : BitVec 64).take 32 = 0#32 := rfl
    simp only [CmpOp.apply, low, RegWidth.bits, MemWidth.bits, htake, h0_64]
    by_cases heq : root (slice pkB 0 20) eU path leaf = pkB.drop 20
    · rw [hcmp.mpr heq, heq]; simp
    · have hne : BitVec.setWidth 32 st45.data.regs.X0.toBitVec ≠ 0#32 := fun h => heq (hcmp.mp h)
      simp [hne, heq]
  simp only [PcOk, SBool.eval, Sym.eval] at hpc45b
  change st45b.pc = if CmpOp.apply .eq .W32 st45.data.regs.X0.toBitVec 0#64 = true then _ else _ at hpc45b
  rw [hcond] at hpc45b
  have hsameOut : SameOutside m0.dmem st45b.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 8 p ∨ InRange sb verifyBytesStack p) := fun p hp' => by
    rw [hd45b]; exact hsame44 p (fun h => hp' (.inr h))
  by_cases heq : root (slice pkB 0 20) eU path leaf = pkB.drop 20
  · have htrue : (root (slice pkB 0 20) eU path leaf == pkB.drop 20) = true := beq_iff_eq.mpr heq
    rw [htrue] at hpc45b hver; simp only [↓reduceIte] at hpc45b
    exact epilogue_ok_spec hp hstk hmapO hnwO hapO (hpc45b.trans (hp.label VerifyBytes.label_14_at))
      hsp45b (by rw [hd45b]; exact hfs44) hver hsameOut (by rw [hd45b]; exact hke44)
  · have hfalse : (root (slice pkB 0 20) eU path leaf == pkB.drop 20) = false := beq_eq_false_iff_ne.mpr heq
    rw [hfalse] at hpc45b hver; simp only [Bool.false_eq_true, ↓reduceIte] at hpc45b
    exact epilogue_err_spec hp hstk hmapO hnwO hapO
      (by rw [hpc45b, Nat.add_assoc, VerifyBytes.b45_next])
      hsp45b (by rw [hd45b]; exact hfs44) hver hsameOut (by rw [hd45b]; exact hke44)

end

end EthXmss.Proofs.Arm.VerifyBytes

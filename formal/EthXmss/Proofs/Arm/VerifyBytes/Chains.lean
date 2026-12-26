module

public import EthXmss.Proofs.Arm.VerifyBytes.Stage3
public import EthXmss.Proofs.Arm.Update
public import EthXmss.Proofs.Arm.Finalize

/-!
# Stage 4 of AArch64 `verify_bytes`: 80 WOTS chains (`b10..b30`, `.LVerifyBytes_4` / `.LVerifyBytes_5`)

rustc unrolls the inner chain loop (0, 1, 2, or 3 steps for `digit ∈ {3, 2, 1, 0}`):
- `b12` (`.LVerifyBytes_5`): unpacks `sig[24+20*i..+20]` to `[frm+2272..2292)`, loads `digit`,
  branches to `.LVerifyBytes_4` if `digit > 2` (i.e. `digit = 3`).
- `b13..b18`: step 1 (`adrs(..., digit)`), branches to `.LVerifyBytes_4` if `digit + 1 = 3`.
- `b19..b24`: step 2 (`adrs(..., digit + 1)`), branches to `.LVerifyBytes_4` if `digit + 2 = 3`.
- `b25..b30`: step 3 (`adrs(..., digit + 2)`), jumps to `.LVerifyBytes_4`.
- `b10..b11` (`.LVerifyBytes_4`): copies `[frm+2272..2292)` to `[frm+672+20*i..+20)`, advances
  `X25 += 20`, `W24 += 16777216`, branches to `.LVerifyBytes_9` (`b31Offset`) when `X25 = 1600`.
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

/-- `ubfm 16 31` (`lsr #16` in W32) extracts bytes 2 and 3 of `v`. -/
theorem ubfm16_31_byte (v : BitVec 64) {j : Nat} (hj : j < 2) :
    byteOf (UnOp.apply (.ubfm 16 31) .W32 v) j = byteOf v (2 + j) := by
  have hv := v.isLt
  apply UInt8.toNat.inj
  rw [byteOf_mod, byteOf_mod]
  simp only [UnOp.apply, evalUBFM, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth,
    toNat_take_eq, BitVec.toNat_ushiftRight, RegWidth.bits, MemWidth.bits, Nat.reducePow,
    Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, ge_iff_le, show (16 : Nat) ≤ 31 from by decide,
    ↓reduceIte, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  have hlt1 : v.toNat % 4294967296 / 65536 % 65536 < 4294967296 := by omega
  have hlt2 : v.toNat % 4294967296 / 65536 % 65536 < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceAdd] <;> omega

/-- `ubfm 24 23` (`lsl #8` in W32) shifts a byte `n < 256` into byte position 1. -/
theorem ubfm24_23_byte {n : Nat} (hn : n < 256) {j : Nat} (hj : j < 2) :
    byteOf (UnOp.apply (.ubfm 24 23) .W32 (BitVec.ofNat 64 n)) j =
      if j = 0 then 0 else UInt8.ofNat n := by
  have heq : UnOp.apply (.ubfm 24 23) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n * 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, evalUBFM, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth,
      toNat_take_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, RegWidth.bits,
      MemWidth.bits, Nat.reducePow, Nat.reduceSub, Nat.reduceMod, Nat.reduceAdd, ge_iff_le,
      show ¬ (24 : Nat) ≤ 23 from by decide, ↓reduceIte, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show n < 4294967296 by omega),
      Nat.mod_eq_of_lt (show n < 16777216 by omega),
      Nat.mod_eq_of_lt (show n < 4294967296 by omega),
      Nat.mod_eq_of_lt (show n * 256 < 4294967296 by omega),
      Nat.mod_eq_of_lt (show n * 256 < 18446744073709551616 by omega)]
  rw [heq]; apply UInt8.toNat.inj
  rw [byteOf_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n * 256 < 2 ^ 64 by omega)]
  interval_cases j
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ↓reduceIte, UInt8.toNat_ofNat', UInt8.toNat_zero]; omega
  · simp only [Nat.mul_one, Nat.reducePow, show ¬ (1 : Nat) = 0 from by decide, ↓reduceIte,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]; omega

/-- Bytes of `n * 16777216` (`n < 256`) match `be32 n.toUInt32` (`[0, 0, 0, n]`). -/
theorem byteOf_shl24 {n : Nat} (hn : n < 256) {j : Nat} (hj : j < 4) :
    byteOf (BitVec.ofNat 64 (n * 16777216)) j = (be32 n.toUInt32).getD j 0 := by
  rw [be32_small hn]
  apply UInt8.toNat.inj
  rw [byteOf_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n * 16777216 < 2 ^ 64 by omega)]
  interval_cases j
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero, UInt8.toNat_ofNat', UInt8.toNat_zero]; omega
  · simp only [Nat.mul_one, Nat.reducePow, List.getD_cons_succ, List.getD_cons_zero, UInt8.toNat_ofNat', UInt8.toNat_zero]; omega
  · simp only [Nat.reduceMul, Nat.reducePow, List.getD_cons_succ, List.getD_cons_zero, UInt8.toNat_ofNat', UInt8.toNat_zero]; omega
  · simp only [Nat.reduceMul, Nat.reducePow, List.getD_cons_succ, List.getD_cons_zero, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]; omega

/-- Byte `j < 4` of `env.load 0 468 4` equals `bs.getD j 0` when `BytesAt env.mem0 (frm + 468#64) bs`. -/
theorem byteOf_load4_468 {env : Env} {frm : BitVec 64} {bs : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768))
    (hl : bs.length = 4) (hb : BytesAt env.mem0 (frm + 468#64) bs) {j : Nat} (hj : j < 4) :
    byteOf (env.load 0 468 4) j = bs.getD j 0 := by
  have hbytes : ∀ t < 4, env.mem0.get? (frm + BitVec.ofNat 64 (468 + t)) = some (bs.getD t 0) := fun t ht => by
    rw [show frm + BitVec.ofNat 64 (468 + t) = frm + 468#64 + BitVec.ofNat 64 t by rw [addr_add]]
    rw [hb t (by omega)]; congr 1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < bs.length by omega)]
  rw [load4_of_bytesAt hr0 hbytes]
  have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr4]; simp only [List.map_cons, List.map_nil, Int.ofBytes, List.foldr]
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have hval : ((((0 : Int) * 256 + ↑(bs.getD 3 0).toNat) * 256 + ↑(bs.getD 2 0).toNat) * 256 +
      ↑(bs.getD 1 0).toNat) * 256 + ↑(bs.getD 0 0).toNat =
      ↑((bs.getD 0 0).toNat + (bs.getD 1 0).toNat * 256 + (bs.getD 2 0).toNat * 65536 + (bs.getD 3 0).toNat * 16777216) := by omega
  apply UInt8.toNat.inj
  rw [byteOf_mod, BitVec.toNat_ofInt, hval, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one, UInt8.toNat_ofNat'] <;> omega

/-- Length of `chain` is 20 whenever `v.length = 20`. -/
theorem length_chain (pp : List UInt8) (e : UInt32) (i start steps : Nat) (v : List UInt8)
    (hv : v.length = 20) : (chain pp e i start steps v).length = 20 := by
  induction steps generalizing start v with
  | zero => simpa [chain_zero] using hv
  | succ m ih => rw [chain_step]; exact ih (start + 1) _ (length_th _ _ _)

/-- Memory modified during inner chain steps (`b13..b30`):
`[frm+552..584)` (finalize output), `[frm+2272..2662)` (cur + hasher + adrs), and `[sb..sb+640)` (callee stack). -/
def ChainStepMod (frm sb : BitVec 64) (p : BitVec 64) : Prop :=
  InRange (frm + 552#64) 32 p ∨ InRange (frm + 2272#64) 390 p ∨ InRange sb 640 p

theorem chainStepMod_in_sb {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {p : BitVec 64} (h : ChainStepMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack) p) :
    InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  change InRange (stackBelow m0 verifyBytesStack) 3408 p; rw [inRange_iff hsbNw]
  rcases h with h1 | h2 | h3
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega)] at h3; omega

theorem chainStepMod_disj_frm {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack)
    {o : Nat} (ho : o < 552 ∨ (584 ≤ o ∧ o < 2272) ∨ (2662 ≤ o ∧ o < 2768)) :
    ¬ ChainStepMod (stackBelow m0 vbFrameSize) (stackBelow m0 verifyBytesStack)
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  rintro (h1 | h2 | h3)
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
  · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  · rw [inRange_iff (by omega), add_toNat (by omega)] at h3; omega

/-- Helper: callee stack `[stackBelow m s, + s)` lies inside `[sb, sb + 640)` when `SP = frm` and `s ≤ 640`. -/
theorem inRange_callee_640 {m0 m : MachineData} {s : Nat}
    (hstk : StackOk m0 verifyBytesStack) (hsp : m.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hs : s ≤ 640) {p : BitVec 64} (hp : InRange (stackBelow m s) s p) :
    InRange (stackBelow m0 verifyBytesStack) 640 p := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hsubN : (stackBelow m s).toNat = (stackBelow m0 vbFrameSize).toNat - s := by
    unfold stackBelow; rw [hsp, sub_toNat (by omega)]; rfl
  rw [inRange_iff (by omega), hsubN] at hp
  rw [inRange_iff (by omega)]; omega

/-- Helper: `Apart` from `sb 3408` implies `Apart` from `[stackBelow m s, + s)` (`s ≤ 640`). -/
theorem apart_sb_callee {m0 m : MachineData} {a : BitVec 64} {n s : Nat}
    (hstk : StackOk m0 verifyBytesStack) (hsp : m.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hs : s ≤ 640) (hap : Apart a n (stackBelow m0 verifyBytesStack) verifyBytesStack) :
    Apart a n (stackBelow m s) s := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, _, _, _⟩ := frame_arith hstk
  have hsubN : (stackBelow m s).toNat = (stackBelow m0 vbFrameSize).toNat - s := by
    unfold stackBelow; rw [hsp, sub_toNat (by omega)]; rfl
  unfold Apart at hap ⊢
  change a.toNat + n ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ a.toNat at hap
  rw [hsubN]; omega

/-- Helper: `Apart` from `sb 3408` implies `Apart` from `[frm + o, + n)` (`o + n ≤ 2768`). -/
theorem apart_sb_frm {m0 : MachineData} {a : BitVec 64} {m o n : Nat}
    (hstk : StackOk m0 verifyBytesStack) (ho : o + n ≤ 2768)
    (hap : Apart a m (stackBelow m0 verifyBytesStack) verifyBytesStack) :
    Apart a m (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) n := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  unfold Apart at hap ⊢
  change a.toNat + m ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ a.toNat at hap
  rw [add_toNat (by omega)]; omega

/-- Helper: `[frm + o, + n)` is `Apart` from callee stack `[stackBelow m s, + s)` (`s ≤ 640`). -/
theorem apart_frm_callee {m0 m : MachineData} {o n s : Nat}
    (hstk : StackOk m0 verifyBytesStack) (hsp : m.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (ho : o + n ≤ 2768) (hs : s ≤ 640) :
    Apart (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) n (stackBelow m s) s := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsubN : (stackBelow m s).toNat = (stackBelow m0 vbFrameSize).toNat - s := by
    unfold stackBelow; rw [hsp, sub_toNat (by omega)]; rfl
  unfold Apart; rw [add_toNat (by omega), hsubN]; omega

/-- Helper: lift `rcBytes` across `SameOutside m0.dmem d (InRange sb verifyBytesStack)`. -/
theorem rcBytes_lift [Labels] {m0 : MachineData} {d : DataMem}
    (hstk : StackOk m0 verifyBytesStack)
    (hrc : BytesAt m0.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
      Apart xmssRcAddr 192 (stackBelow m0 verifyBytesStack) verifyBytesStack)
    (hsame : SameOutside m0.dmem d (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack)) :
    BytesAt d xmssRcAddr rcBytes := fun j hj => by
  have hrcL : rcBytes.length = 192 := by
    rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
      Native.Keccak.Proof.length_wordsBytes]; rfl
  have hj192 : j < 192 := hrcL ▸ hj
  obtain ⟨_, _, _, _, _, _, hsbNw, _, _⟩ := frame_arith hstk
  obtain ⟨hB, hNw, hAp⟩ := hrc
  have hNw' : xmssRcAddr.toNat + 192 ≤ 2 ^ 64 := hNw
  unfold Apart at hAp
  change xmssRcAddr.toNat + 192 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
    (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ xmssRcAddr.toNat at hAp
  rw [hsame _ (by
    change ¬ InRange (stackBelow m0 verifyBytesStack) 3408 (xmssRcAddr + BitVec.ofNat 64 j)
    rw [inRange_iff hsbNw, add_toNat (by omega)]; omega)]
  exact hB j hj

/-- Helper: build `adrs 0 e i step` byte lookup formula for `j < 22`. -/
private theorem adrs0_getD {sigB : List UInt8} (hsigL : sigB.length = 2264) {i step j : Nat}
    (hj : j < 22) :
    (adrs 0 (u32Of (slice sigB 0 4).reverse) i.toUInt32 step.toUInt32).getD j 0 =
      if j < 10 then 0
      else if j < 14 then (slice sigB 0 4).getD (j - 10) 0
      else if j < 18 then (be32 i.toUInt32).getD (j - 14) 0
      else (be32 step.toUInt32).getD (j - 18) 0 := by
  have hbeE : be32 (u32Of (slice sigB 0 4).reverse) = slice sigB 0 4 :=
    be32_u32Of_reverse (slice_len sigB (by omega))
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  have h10L : (List.replicate 9 (0 : UInt8) ++ [0]).length = 10 := rfl
  have h14L : (List.replicate 9 (0 : UInt8) ++ [0] ++ slice sigB 0 4).length = 14 := by simp [hs4L]
  have h18L : (List.replicate 9 (0 : UInt8) ++ [0] ++ slice sigB 0 4 ++ be32 i.toUInt32).length = 18 := by
    simp [hs4L, length_be32]
  simp only [adrs, hbeE]
  by_cases h10 : j < 10
  · simp only [h10, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]
    interval_cases j <;> rfl
  · by_cases h14 : j < 14
    · simp only [h10, h14, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_right (by omega), h10L]
    · by_cases h18 : j < 18
      · simp only [h10, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), h14L]
      · simp only [h10, h14, h18, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), h18L]

/-- Helper: prove `BytesAt d (frm + 2640#64) (adrs 0 e i step)` from explicit byte equalities at `2640..2662`. -/
private theorem bytesAt_adrs0 {d : DataMem} {frm : BitVec 64} {sigB : List UInt8}
    (hsigL : sigB.length = 2264) {i step : Nat}
    (h0 : ∀ j < 10, d.get? (frm + BitVec.ofNat 64 (2640 + j)) = some 0)
    (h1 : ∀ j < 4, d.get? (frm + BitVec.ofNat 64 (2650 + j)) = some ((slice sigB 0 4).getD j 0))
    (h2 : ∀ j < 4, d.get? (frm + BitVec.ofNat 64 (2654 + j)) = some ((be32 i.toUInt32).getD j 0))
    (h3 : ∀ j < 4, d.get? (frm + BitVec.ofNat 64 (2658 + j)) = some ((be32 step.toUInt32).getD j 0)) :
    BytesAt d (frm + 2640#64) (adrs 0 (u32Of (slice sigB 0 4).reverse) i.toUInt32 step.toUInt32) := by
  intro j hj
  have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
  rw [addr_add, show (adrs 0 (u32Of (slice sigB 0 4).reverse) i.toUInt32 step.toUInt32)[j] =
      (adrs 0 (u32Of (slice sigB 0 4).reverse) i.toUInt32 step.toUInt32).getD j 0 by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj], adrs0_getD hsigL hj22]
  by_cases ha : j < 10
  · simp only [ha, ↓reduceIte]; exact h0 j ha
  · by_cases hb : j < 14
    · simp only [ha, hb, ↓reduceIte]; rw [show 2640 + j = 2650 + (j - 10) by omega]; exact h1 (j - 10) (by omega)
    · by_cases hc : j < 18
      · simp only [ha, hb, hc, ↓reduceIte]; rw [show 2640 + j = 2654 + (j - 14) by omega]; exact h2 (j - 14) (by omega)
      · simp only [ha, hb, hc, ↓reduceIte]; rw [show 2640 + j = 2658 + (j - 18) by omega]; exact h3 (j - 18) (by omega)

/-- Helper: prove `SameOutside env.mem0 m.dmem (ChainStepMod frm sb)` for an `sFrm`/`sB24` block whose writes all lie in `[2272..2662)`. -/
private theorem same_chain_step_writes [Labels] {env : Env} {S : SState} {m : MachineData}
    {frm sb : BitVec 64} (hm : Match env S m) (hwf : env.WF)
    (hr0 : env.regions[0]? = some (frm, 2768)) (hnw : NoWrap frm 2768)
    (hall : ∀ w ∈ S.mem, w.r = 0 ∧ 2272 ≤ w.off ∧ w.off + w.n ≤ 2662) :
    SameOutside env.mem0 m.dmem (ChainStepMod frm sb) := fun p hp => by
  have hnw' : frm.toNat + 2768 ≤ 2 ^ 64 := hnw
  by_cases hIn : InRange frm 2768 p
  · rw [inRange_iff hnw] at hIn
    obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
      ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
    have hmiss : j < 2272 ∨ 2662 ≤ j := by
      by_contra hc; push Not at hc
      exact hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
        add_toNat (by omega), add_toNat (by omega)]; omega)))
    refine mem_of_miss hm hr0 hj ?_
    clear hp hIn; generalize S.mem = ws at hall ⊢
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hw := hall w (List.mem_cons_self ..)
      rw [findWrite_cons_ne (by omega)]
      exact ih (fun w' hw' => hall w' (List.mem_cons_of_mem _ hw'))
  · exact same_region hm hwf (r := 0) hr0 (fun w hw => ⟨(hall w hw).1, by have := (hall w hw).2.2; omega⟩) p hIn

/-- Helper: `BytesAt d (frm + 552#64) out32` (`out32.length = 32`) -> `env.load 0 (552 + t) 1 = out32.getD t 0` for `t < 20`. -/
private theorem load1_out552 [Labels] {env : Env} {frm : BitVec 64} {out32 : List UInt8}
    (hr0 : env.regions[0]? = some (frm, 2768)) (hl : out32.length = 32)
    (hb : BytesAt env.mem0 (frm + 552#64) out32) {t : Nat} (ht : t < 20) :
    env.load 0 (552 + t) 1 = BitVec.ofNat 64 ((out32.take 20).getD t 0).toNat := by
  rw [load1_eq env hr0, show frm + BitVec.ofNat 64 (552 + t) = frm + 552#64 + BitVec.ofNat 64 t by rw [addr_add],
    hb t (by omega), Option.getD_some]
  congr 2; simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_eq_getElem (show t < out32.length by omega)]

variable [Host] {k : Nat}

/-- Shared 4-call sequence (`update(pk, 20)` + `update(frm+2640, 22)` + `update(frm+2272, 20)` +
`finalize(frm+552, frm+2296)`), used identically by all three unrolled chain steps (`b14..b17`,
`b20..b23`, `b26..b29`). -/
private theorem chain_4calls_spec (hp : Placed VerifyBytes.code k)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {o1 o2 o3 o4 oNext : Nat}
    (hb1 : VerifyBytes.b14.IsInfixAt VerifyBytes.code o1)
    (hb2 : VerifyBytes.b15.IsInfixAt VerifyBytes.code o2)
    (hb3 : VerifyBytes.b16.IsInfixAt VerifyBytes.code o3)
    (hb4 : VerifyBytes.b17.IsInfixAt VerifyBytes.code o4)
    (hn1 : o1 + VerifyBytes.b14.length = o2)
    (hn2 : o2 + VerifyBytes.b15.length = o3)
    (hn3 : o3 + VerifyBytes.b16.length = o4)
    (hn4 : o4 + VerifyBytes.b17.length = oNext)
    {pkB msgB sigB adrsB cur : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hadrsL : adrsB.length = 22) (hcurL : cur.length = 20)
    (hpc0 : st0.pc = Host.addrOf (k + o1))
    (hsp0 : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx20_0 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hzero0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2296#64) (List.replicate 344 0))
    (hadrs0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2640#64) adrsB)
    (hcur0 : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 2272#64) cur)
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    Eventually (step1 Host.exe) (fun st4 =>
      st4.pc = Host.addrOf (k + oNext) ∧
      st4.data.regs.SP.toBitVec = frm ∧
      (∀ r, calleeSaved r = true → st4.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
      BytesAt st4.data.dmem (frm + 552#64) (hashBytes (slice pkB 0 20 ++ adrsB ++ cur)) ∧
      SameOutside st0.data.dmem st4.data.dmem (ChainStepMod frm sb) ∧
      Kept m0.dmem st4.data.dmem) st0 := by
  obtain ⟨hpkL, _, _, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, _, _, _, _, hpkB, hpkNw, hpkAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hpkNw' : m0.regs.X1.toBitVec.toNat + 40 ≤ 2 ^ 64 := hpkNw
  set pk := m0.regs.X1.toBitVec
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  have hmapFrm : ∀ {d : DataMem} (o n : Nat), o + n ≤ 2768 → Kept m0.dmem d →
      Mapped d (frm + BitVec.ofNat 64 o) n := fun {d} o n hon hke j hj => by
    rw [addr_add]; exact hke _ (mapped_frm hstk (fun _ h => h) (o + j) (by omega))
  have hnoFrm : ∀ (o n : Nat), o + n ≤ 2768 → NoWrap (frm + BitVec.ofNat 64 o) n := fun o n hon => by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  have hregNil : ∀ {st st' : MachineState} {S : SState},
      Match (Env.ofMachine st.data []) S st'.data →
      (∀ r, calleeSaved r = true → S.reg r = some (.reg r)) →
      ∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st.data.regs.getXReg r :=
    fun hm hS r hr => Match.reg_eq (r := r) (match_nil _) hm (show (init []).reg r = some (.reg r) by cases r <;> rfl) (hS r hr)
  -- 1) b14 + update(frm+2296, pk, 20)
  refine exec_at (infix_of hb1 (by decide) hp) vb_b14 (Env.wf_nil _) hpc0 (match_nil _)
    fun st0b hm0b hpc0b => ?_
  have hd0b : st0b.data.dmem = st0.data.dmem := hm0b.dmem_eq (Env.wf_nil _) rfl
  have hsp0b : st0b.data.regs.SP.toBitVec = frm := hm0b.sp.trans hsp0
  have hx0_0b : st0b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st0b.data.regs.getXReg .X0).toBitVec = _; rw [hm0b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st0.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp0]
  have hx1_0b : st0b.data.regs.X1.toBitVec = pk := by
    change (st0b.data.regs.getXReg .X1).toBitVec = _; rw [hm0b.regs .X1 _ rfl]; exact hx20_0
  have hx2_0b : st0b.data.regs.X2.toNat = 20 := by
    have h : st0b.data.regs.X2.toBitVec = 20#64 := hm0b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hholds0 : HasherHolds (EthXmss.Model.Arm.bytesOf st0.data.dmem (frm + 2296#64) 344) [] := by
    have hb := bytesOf_of_bytesAt hzero0; rw [List.length_replicate] at hb; rw [hb]; exact holds_new
  have hupd1Pre : Update.UpdatePre [] st0b.data := by
    unfold Update.UpdatePre; rw [hd0b, hx0_0b, hx1_0b, hx2_0b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd0b ▸ hke0) hsp0b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame0, hrcNw, apart_sb_callee hstk hsp0b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke0, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp0b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp,
      hholds0,
      fun j hj => by
        rw [hsame0 _ (by unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
                         change ¬ InRange sb 3408 (pk + BitVec.ofNat 64 j); rw [inRange_iff hsbNw, add_toNat (by omega)]; omega),
            hpkB j (by omega)]; rfl,
      by unfold NoWrap; omega,
      by have := apart_sb_callee hstk hsp0b (s := Update.updateStack) (by decide) hpkAp
         unfold Apart at this ⊢; omega,
      by have h : Apart pk 40 (frm + 2296#64) 344 := apart_sb_frm hstk (o := 2296) (n := 344) (by decide) hpkAp
         unfold Apart at h ⊢; omega⟩
  refine call_then hpc0b (hupdate []) hupd1Pre fun st1 hpc1a ⟨hholds1, hsame1_0b, hsav1⟩ => ?_
  rw [hd0b, hx0_0b, hx1_0b, hx2_0b] at hholds1
  rw [hd0b, hx0_0b] at hsame1_0b
  have hpkAt0 : BytesAt st0.data.dmem pk (slice pkB 0 20) := fun j hj => by
    have hj20 : j < 20 := by rw [slice_len pkB (by omega)] at hj; exact hj
    rw [hsame0 _ (by unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
                     change ¬ InRange sb 3408 (pk + BitVec.ofNat 64 j); rw [inRange_iff hsbNw, add_toNat (by omega)]; omega)]
    simpa [slice] using hpkB j (by omega)
  have hpkBytes : EthXmss.Model.Arm.bytesOf st0.data.dmem pk 20 = slice pkB 0 20 := by
    have hb := bytesOf_of_bytesAt hpkAt0; rw [slice_len pkB (by omega)] at hb; exact hb
  rw [hpkBytes, List.nil_append] at hholds1
  have hsame1_0 : SameOutside st0.data.dmem st1.data.dmem (ChainStepMod frm sb) := fun p hp =>
    hsame1_0b p (by rintro (h344 | hst)
                    · exact hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                   rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                    · exact hp (Or.inr (Or.inr (inRange_callee_640 hstk hsp0b (by decide) hst))))
  have hsame1_sb : SameOutside m0.dmem st1.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame1_0 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame0 p hp]
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp => hsav1.2.2 p (by rw [hd0b]; exact hke0 p hp)
  have hsp1 : st1.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav1.2.1).trans hsp0b
  have hpc1 : st1.pc = Host.addrOf (k + o2) := by rw [hpc1a, Nat.add_assoc, hn1]
  have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.getXReg r = st0.data.regs.getXReg r := fun r hr =>
    (hsav1.1 r hr).trans (hregNil hm0b (by intro r' hr'; cases r' <;> simp [calleeSaved] at hr' ⊢ <;> rfl) r hr)
  -- 2) b15 + update(frm+2296, frm+2640, 22)
  refine exec_at (infix_of hb2 (by decide) hp) vb_b15 (Env.wf_nil _) hpc1 (match_nil _)
    fun st1b hm1b hpc1b => ?_
  have hd1b : st1b.data.dmem = st1.data.dmem := hm1b.dmem_eq (Env.wf_nil _) rfl
  have hsp1b : st1b.data.regs.SP.toBitVec = frm := hm1b.sp.trans hsp1
  have hx0_1b : st1b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st1b.data.regs.getXReg .X0).toBitVec = _; rw [hm1b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st1.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp1]
  have hx1_1b : st1b.data.regs.X1.toBitVec = frm + 2640#64 := by
    change (st1b.data.regs.getXReg .X1).toBitVec = _; rw [hm1b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st1.data.regs.SP.toBitVec 2640#64 = _; rw [add_w64_eq, hsp1]
  have hx2_1b : st1b.data.regs.X2.toNat = 22 := by
    have h : st1b.data.regs.X2.toBitVec = 22#64 := hm1b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hupd2Pre : Update.UpdatePre (slice pkB 0 20) st1b.data := by
    unfold Update.UpdatePre; rw [hd1b, hx0_1b, hx1_1b, hx2_1b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd1b ▸ hke1) hsp1b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame1_sb, hrcNw, apart_sb_callee hstk hsp1b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke1, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp1b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds1,
      hmapFrm 2640 22 (by decide) hke1, hnoFrm 2640 22 (by decide),
      apart_frm_callee hstk hsp1b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc1b (hupdate (slice pkB 0 20)) hupd2Pre fun st2 hpc2a ⟨hholds2, hsame2_1b, hsav2⟩ => ?_
  rw [hd1b, hx0_1b, hx1_1b, hx2_1b] at hholds2
  rw [hd1b, hx0_1b] at hsame2_1b
  have hadrs1 : BytesAt st1.data.dmem (frm + 2640#64) adrsB :=
    bytesAt_preserve_range hsame1_0b hadrs0 fun j hj => by
      have hj22 : j < 22 := hadrsL ▸ hj; rw [addr_add]; rintro (h344 | hst)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
      · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (2640 + j)) := inRange_callee_640 hstk hsp0b (by decide) hst
        rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
  have hadrsBytes : EthXmss.Model.Arm.bytesOf st1.data.dmem (frm + 2640#64) 22 = adrsB := by
    have hb := bytesOf_of_bytesAt hadrs1; rwa [hadrsL] at hb
  rw [hadrsBytes] at hholds2
  have hsame2_1 : SameOutside st1.data.dmem st2.data.dmem (ChainStepMod frm sb) := fun p hp =>
    hsame2_1b p (by rintro (h344 | hst)
                    · exact hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                   rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                    · exact hp (Or.inr (Or.inr (inRange_callee_640 hstk hsp1b (by decide) hst))))
  have hsame2_0 : SameOutside st0.data.dmem st2.data.dmem (ChainStepMod frm sb) := fun p hp => by
    rw [hsame2_1 p hp, hsame1_0 p hp]
  have hsame2_sb : SameOutside m0.dmem st2.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame2_1 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame1_sb p hp]
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp => hsav2.2.2 p (by rw [hd1b]; exact hke1 p hp)
  have hsp2 : st2.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav2.2.1).trans hsp1b
  have hpc2 : st2.pc = Host.addrOf (k + o3) := by rw [hpc2a, Nat.add_assoc, hn2]
  have hcal2 : ∀ r, calleeSaved r = true → st2.data.regs.getXReg r = st0.data.regs.getXReg r := fun r hr =>
    (hsav2.1 r hr).trans ((hregNil hm1b (by intro r' hr'; cases r' <;> simp [calleeSaved] at hr' ⊢ <;> rfl) r hr).trans (hcal1 r hr))
  -- 3) b16 + update(frm+2296, frm+2272, 20)
  refine exec_at (infix_of hb3 (by decide) hp) vb_b16 (Env.wf_nil _) hpc2 (match_nil _)
    fun st2b hm2b hpc2b => ?_
  have hd2b : st2b.data.dmem = st2.data.dmem := hm2b.dmem_eq (Env.wf_nil _) rfl
  have hsp2b : st2b.data.regs.SP.toBitVec = frm := hm2b.sp.trans hsp2
  have hx0_2b : st2b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st2b.data.regs.getXReg .X0).toBitVec = _; rw [hm2b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st2.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp2]
  have hx1_2b : st2b.data.regs.X1.toBitVec = frm + 2272#64 := by
    change (st2b.data.regs.getXReg .X1).toBitVec = _; rw [hm2b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st2.data.regs.SP.toBitVec 2272#64 = _; rw [add_w64_eq, hsp2]
  have hx2_2b : st2b.data.regs.X2.toNat = 20 := by
    have h : st2b.data.regs.X2.toBitVec = 20#64 := hm2b.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hupd3Pre : Update.UpdatePre (slice pkB 0 20 ++ adrsB) st2b.data := by
    unfold Update.UpdatePre; rw [hd2b, hx0_2b, hx1_2b, hx2_2b]
    refine ⟨by decide, stackOk_at_frm (by decide) hstk (hd2b ▸ hke2) hsp2b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame2_sb, hrcNw, apart_sb_callee hstk hsp2b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke2, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp2b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds2,
      hmapFrm 2272 20 (by decide) hke2, hnoFrm 2272 20 (by decide),
      apart_frm_callee hstk hsp2b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc2b (hupdate (slice pkB 0 20 ++ adrsB)) hupd3Pre fun st3 hpc3a ⟨hholds3, hsame3_2b, hsav3⟩ => ?_
  rw [hd2b, hx0_2b, hx1_2b, hx2_2b] at hholds3
  rw [hd2b, hx0_2b] at hsame3_2b
  have hcur2 : BytesAt st2.data.dmem (frm + 2272#64) cur := by
    have hcur1 : BytesAt st1.data.dmem (frm + 2272#64) cur :=
      bytesAt_preserve_range hsame1_0b hcur0 fun j hj => by
        have hj20 : j < 20 := hcurL ▸ hj; rw [addr_add]; rintro (h344 | hst)
        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
        · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (2272 + j)) := inRange_callee_640 hstk hsp0b (by decide) hst
          rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
    exact bytesAt_preserve_range hsame2_1b hcur1 fun j hj => by
      have hj20 : j < 20 := hcurL ▸ hj; rw [addr_add]; rintro (h344 | hst)
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h344; omega
      · have h640 : InRange sb 640 (frm + BitVec.ofNat 64 (2272 + j)) := inRange_callee_640 hstk hsp1b (by decide) hst
        rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega
  have hcurBytes : EthXmss.Model.Arm.bytesOf st2.data.dmem (frm + 2272#64) 20 = cur := by
    have hb := bytesOf_of_bytesAt hcur2; rwa [hcurL] at hb
  rw [hcurBytes] at hholds3
  have hsame3_2 : SameOutside st2.data.dmem st3.data.dmem (ChainStepMod frm sb) := fun p hp =>
    hsame3_2b p (by rintro (h344 | hst)
                    · exact hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                   rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                    · exact hp (Or.inr (Or.inr (inRange_callee_640 hstk hsp2b (by decide) hst))))
  have hsame3_0 : SameOutside st0.data.dmem st3.data.dmem (ChainStepMod frm sb) := fun p hp => by
    rw [hsame3_2 p hp, hsame2_0 p hp]
  have hsame3_sb : SameOutside m0.dmem st3.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame3_2 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame2_sb p hp]
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp => hsav3.2.2 p (by rw [hd2b]; exact hke2 p hp)
  have hsp3 : st3.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav3.2.1).trans hsp2b
  have hpc3 : st3.pc = Host.addrOf (k + o4) := by rw [hpc3a, Nat.add_assoc, hn3]
  have hcal3 : ∀ r, calleeSaved r = true → st3.data.regs.getXReg r = st0.data.regs.getXReg r := fun r hr =>
    (hsav3.1 r hr).trans ((hregNil hm2b (by intro r' hr'; cases r' <;> simp [calleeSaved] at hr' ⊢ <;> rfl) r hr).trans (hcal2 r hr))
  -- 4) b17 + finalize(frm+552, frm+2296)
  refine exec_at (infix_of hb4 (by decide) hp) vb_b17 (Env.wf_nil _) hpc3 (match_nil _)
    fun st3b hm3b hpc3b => ?_
  have hd3b : st3b.data.dmem = st3.data.dmem := hm3b.dmem_eq (Env.wf_nil _) rfl
  have hsp3b : st3b.data.regs.SP.toBitVec = frm := hm3b.sp.trans hsp3
  have hx0_3b : st3b.data.regs.X0.toBitVec = frm + 552#64 := by
    change (st3b.data.regs.getXReg .X0).toBitVec = _; rw [hm3b.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st3.data.regs.SP.toBitVec 552#64 = _; rw [add_w64_eq, hsp3]
  have hx1_3b : st3b.data.regs.X1.toBitVec = frm + 2296#64 := by
    change (st3b.data.regs.getXReg .X1).toBitVec = _; rw [hm3b.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st3.data.regs.SP.toBitVec 2296#64 = _; rw [add_w64_eq, hsp3]
  have hfinPre : Finalize.FinalizePre (slice pkB 0 20 ++ adrsB ++ cur) st3b.data := by
    unfold Finalize.FinalizePre; rw [hd3b, hx0_3b, hx1_3b]
    refine ⟨stackOk_at_frm (by decide) hstk (hd3b ▸ hke3) hsp3b,
      ⟨rcBytes_lift hstk ⟨hrcB, hrcNw, hrcAp⟩ hsame3_sb, hrcNw, apart_sb_callee hstk hsp3b (by decide) hrcAp⟩,
      hmapFrm 2296 344 (by decide) hke3, hnoFrm 2296 344 (by decide),
      apart_frm_callee hstk hsp3b (by decide) (by decide),
      apart_sb_frm hstk (by decide) hrcAp, hholds3,
      hmapFrm 552 32 (by decide) hke3, hnoFrm 552 32 (by decide),
      apart_frm_callee hstk hsp3b (by decide) (by decide),
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc3b (hfinalize (slice pkB 0 20 ++ adrsB ++ cur)) hfinPre fun st4 hpc4a ⟨hout4, hsame4_3b, hsav4⟩ => ?_
  rw [hx0_3b] at hout4; rw [hd3b, hx0_3b, hx1_3b] at hsame4_3b
  have hsame4_3 : SameOutside st3.data.dmem st4.data.dmem (ChainStepMod frm sb) := fun p hp =>
    hsame4_3b p (by rintro (h32 | h344 | hst)
                    · exact hp (Or.inl h32)
                    · exact hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h344
                                                   rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))
                    · exact hp (Or.inr (Or.inr (inRange_callee_640 hstk hsp3b (by decide) hst))))
  refine .done _ ⟨?_, (congrArg UInt64.toBitVec hsav4.2.1).trans hsp3b, ?_, hout4,
    fun p hp => by rw [hsame4_3 p hp, hsame3_0 p hp],
    fun p hp => hsav4.2.2 p (by rw [hd3b]; exact hke3 p hp)⟩
  · rw [hpc4a, Nat.add_assoc, hn4]
  · intro r hr
    exact (hsav4.1 r hr).trans ((hregNil hm3b (by intro r' hr'; cases r' <;> simp [calleeSaved] at hr' ⊢ <;> rfl) r hr).trans (hcal3 r hr))

/-- Step 1 of unrolled chain (`b13..b18`): runs `th(..., adrs 0 e i digit, cur)` and repacks into `[frm+2272..2292)`.
If `digit = 2` (so `digit + 1 = 3`), branches to `.LVerifyBytes_4` (`b10Offset`); else falls through to `b19Offset`. -/
private theorem chain_step1_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st : MachineState} {i dig : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hi : i < 80) (hdig : dig < 3) (hcurL : cur.length = 20)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b13Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx19 : st.data.regs.X19.toBitVec = BitVec.ofNat 64 dig)
    (hx20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216))
    (hidx : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hcur : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2272#64) cur)
    (hsame0 : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    let cur1 := th (slice pkB 0 20) (adrs 0 e i.toUInt32 dig.toUInt32) cur
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + if dig + 1 = 3 then VerifyBytes.b10Offset else VerifyBytes.b19Offset) ∧
      st'.data.regs.SP.toBitVec = frm ∧
      (∀ r, r ∈ ([.X19, .X20, .X21, .X24, .X25, .X26, .X27] : List XReg) →
        st'.data.regs.getXReg r = st.data.regs.getXReg r) ∧
      (∀ j < 2, byteOf st'.data.regs.X22.toBitVec j = (slice sigB 0 4).getD (2 + j) 0) ∧
      st'.data.regs.X23.toBitVec = frm + 560#64 ∧
      st'.data.regs.X28.toBitVec = BitVec.ofNat 64 (dig + 1) ∧
      (∀ j < 2, byteOf st'.data.regs.X29.toBitVec j = (be32 i.toUInt32).getD (2 + j) 0) ∧
      BytesAt st'.data.dmem (frm + 2272#64) cur1 ∧
      SameOutside st.data.dmem st'.data.dmem (ChainStepMod frm sb) ∧
      Kept m0.dmem st'.data.dmem) st := by
  obtain ⟨_, _, hsigL, hstk, _⟩ := id hpre
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set adrsB := adrs 0 e i.toUInt32 dig.toUInt32
  -- b13 + memset(frm+2296, 0, 344)
  let env13 := Env.ofMachine st.data [(frm, 2768)]
  have hwf13 : env13.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm13 : Match env13 sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b13_in_code (by decide) hp) vb_b13 hwf13 hpc hm13
    fun st13 hm13' hpc13 => ?_
  have hke13 : Kept m0.dmem st13.data.dmem := fun p hp' => hm13'.kept hwf13 p (hke p hp')
  have hsp13 : st13.data.regs.SP.toBitVec = frm := hm13'.sp.trans (BitVec.add_zero _)
  have hsame13 : SameOutside st.data.dmem st13.data.dmem (ChainStepMod frm sb) :=
    same_chain_step_writes hm13' hwf13 rfl hfrmNw (by decide)
  have hcur13 : BytesAt st13.data.dmem (frm + 2272#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [addr_add, mem_of_miss hm13' (r := 0) (i := 2272 + j) rfl (by omega) (by solve_fw_miss), ← addr_add]
    exact hcur j hj
  have hadrs13 : BytesAt st13.data.dmem (frm + 2640#64) adrsB := by
    refine bytesAt_adrs0 hsigL ?_ ?_ ?_ ?_
    · intro j hj
      by_cases h8 : j < 8
      · rw [mem_of_hit hm13' (r := 0) (i := 2640 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 j) = some 0; interval_cases j <;> rfl
      · rw [mem_of_hit hm13' (r := 0) (i := 2640 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 (j - 8)) = some 0; have : j = 8 ∨ j = 9 := by omega
        rcases this with rfl | rfl <;> rfl
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm13' (r := 0) (i := 2650 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        exact congrArg some (byteOf_load4_468 (env := env13) rfl hs4L hidx (by omega))
      · rw [mem_of_hit hm13' (r := 0) (i := 2650 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (UnOp.apply (.ubfm 16 31) .W32 (env13.load 0 468 4)) (j - 2)) = _
        rw [ubfm16_31_byte _ (by omega), byteOf_load4_468 (env := env13) rfl hs4L hidx (by omega),
          show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm13' (r := 0) (i := 2654 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X24.toBitVec j) = _
        rw [hx24, byteOf_shl24 (by omega) (by omega)]
      · rw [mem_of_hit hm13' (r := 0) (i := 2654 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (UnOp.apply (.ubfm 16 31) .W32 st.data.regs.X24.toBitVec) (j - 2)) = _
        rw [ubfm16_31_byte _ (by omega), hx24, byteOf_shl24 (by omega) (by omega), show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm13' (r := 0) (i := 2658 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        rw [be32_small (by omega)]; show some (byteOf 0#64 j) = _; interval_cases j <;> rfl
      · rw [mem_of_hit hm13' (r := 0) (i := 2658 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (UnOp.apply (.ubfm 24 23) .W32 st.data.regs.X19.toBitVec) (j - 2)) = _
        rw [hx19, ubfm24_23_byte (by omega) (by omega), be32_small (by omega)]
        have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> simp [UInt8.ofNat]
  have hx0_13 : st13.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st13.data.regs.getXReg .X0).toBitVec = _; rw [hm13'.regs .X0 _ rfl]; rfl
  have hx1_13 : st13.data.regs.X1.toBitVec = 0#64 := by
    change (st13.data.regs.getXReg .X1).toBitVec = _; rw [hm13'.regs .X1 _ rfl]; rfl
  have hx2_13 : st13.data.regs.X2.toNat = 344 := by
    have h : st13.data.regs.X2.toBitVec = 344#64 := hm13'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hx22_13 : ∀ j < 2, byteOf st13.data.regs.X22.toBitVec j = (slice sigB 0 4).getD (2 + j) 0 := fun j hj => by
    change byteOf (st13.data.regs.getXReg .X22).toBitVec j = _
    rw [hm13'.regs .X22 _ rfl]
    change byteOf (UnOp.apply (.ubfm 16 31) .W32 (env13.load 0 468 4)) j = _
    rw [ubfm16_31_byte _ hj, byteOf_load4_468 (env := env13) rfl hs4L hidx (by omega)]
  have hx28_13 : st13.data.regs.X28.toBitVec = BitVec.ofNat 64 (dig + 1) := by
    change (st13.data.regs.getXReg .X28).toBitVec = _
    rw [hm13'.regs .X28 _ rfl]; simp only [Sym.eval, add_w64_eq]
    change st.data.regs.X19.toBitVec + 1#64 = _; rw [hx19, ← BitVec.ofNat_add]
  have hx29_13 : ∀ j < 2, byteOf st13.data.regs.X29.toBitVec j = (be32 i.toUInt32).getD (2 + j) 0 := fun j hj => by
    change byteOf (st13.data.regs.getXReg .X29).toBitVec j = _
    rw [hm13'.regs .X29 _ rfl]
    change byteOf (UnOp.apply (.ubfm 16 31) .W32 st.data.regs.X24.toBitVec) j = _
    rw [ubfm16_31_byte _ hj, hx24, byteOf_shl24 (by omega) (by omega)]
  have hmsPre : MemsetPre st13.data := by
    unfold MemsetPre; rw [hx0_13, hx2_13]
    exact ⟨fun j hj => by rw [addr_add]; exact hke13 _ (mapped_frm hstk (fun _ h => h) (2296 + j) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc13 hmemset hmsPre fun st14 hpc14a ⟨_, hfil14, hsame14_13, hsav14⟩ => ?_
  rw [hx0_13, hx2_13, show st13.data.regs.X1.toUInt8 = 0 by
    rw [show st13.data.regs.X1 = 0 from UInt64.toBitVec_inj.mp hx1_13]; rfl] at hfil14
  rw [hx0_13, hx2_13] at hsame14_13
  have hsame14_0 : SameOutside st.data.dmem st14.data.dmem (ChainStepMod frm sb) := fun p hp => by
    rw [hsame14_13 p (fun h => hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))),
        hsame13 p hp]
  have hsame14_sb : SameOutside m0.dmem st14.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame14_0 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame0 p hp]
  have hke14 : Kept m0.dmem st14.data.dmem := fun p hp => hsav14.2.2 p (hke13 p hp)
  have hsp14 : st14.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav14.2.1).trans hsp13
  have hpc14 : st14.pc = Host.addrOf (k + VerifyBytes.b14Offset) := by
    rw [hpc14a, Nat.add_assoc, VerifyBytes.b13_next]
  have hx20_14 : st14.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec (hsav14.1 .X20 (by decide))).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm13 hm13' rfl rfl)).trans hx20)
  have hadrs14 : BytesAt st14.data.dmem (frm + 2640#64) adrsB :=
    bytesAt_preserve_range hsame14_13 hadrs13 fun j hj hIn => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  have hcur14 : BytesAt st14.data.dmem (frm + 2272#64) cur :=
    bytesAt_preserve_range hsame14_13 hcur13 fun j hj hIn => by
      have hj20 : j < 20 := hcurL ▸ hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  -- 4 calls (b14..b17)
  refine Eventually.bind (chain_4calls_spec hp hupdate hfinalize
      VerifyBytes.b14_in_code VerifyBytes.b15_in_code VerifyBytes.b16_in_code VerifyBytes.b17_in_code
      VerifyBytes.b14_next VerifyBytes.b15_next VerifyBytes.b16_next VerifyBytes.b17_next
      hpre (length_adrs ..) hcurL hpc14 hsp14 hx20_14 hfil14 hadrs14 hcur14 hsame14_sb hke14)
    fun st18 ⟨hpc18, hsp18, hcal18, hout18, hsame18_14, hke18⟩ => ?_
  -- b18: repack `[frm+552..572)` -> `[frm+2272..2292)` and branch if `X28 == 3`
  let env18 := Env.ofMachine st18.data [(frm, 2768)]
  have hwf18 : env18.WF := Env.wf_of ⟨⟨mapped_frm hstk hke18, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm18 : Match env18 sFrm st18.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp18.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hld552 : ∀ t < 20, env18.load 0 (552 + t) 1 =
      BitVec.ofNat 64 ((th (slice pkB 0 20) adrsB cur).getD t 0).toNat := fun t ht =>
    load1_out552 rfl (XmssModel.length_hashBytes _) hout18 ht
  refine exec_at (infix_of VerifyBytes.b18_in_code (by decide) hp) vb_b18 hwf18 hpc18 hm18
    fun st' hm18' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm18'.kept hwf18 p (hke18 p hp')⟩
  · have hx28_18 : st18.data.regs.X28.toBitVec = BitVec.ofNat 64 (dig + 1) :=
      (congrArg UInt64.toBitVec ((hcal18 .X28 (by decide)).trans (hsav14.1 .X28 (by decide)))).trans hx28_13
    simp only [PcOk, SBool.eval] at hpc'
    change st'.pc = if CmpOp.apply .eq .W64 st18.data.regs.X28.toBitVec 3#64 = true then _ else _ at hpc'
    have hcmp : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (dig + 1)) 3#64 = decide (dig + 1 = 3) := by
      interval_cases dig <;> decide
    rw [hx28_18, hcmp] at hpc'
    by_cases h3 : dig + 1 = 3
    · simp only [h3, decide_true, ↓reduceIte] at hpc' ⊢; exact hpc'.trans (hp.label VerifyBytes.label_4_at)
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc' ⊢
      rw [hpc', Nat.add_assoc, VerifyBytes.b18_next]
  · exact hm18'.sp.trans (BitVec.add_zero _)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq hm18 hm18' rfl rfl).trans
        ((hcal18 _ (by decide)).trans ((hsav14.1 _ (by decide)).trans (Match.reg_eq hm13 hm13' rfl rfl)))
  · intro j hj
    change byteOf (st'.data.regs.getXReg .X22).toBitVec j = _
    rw [congrArg UInt64.toBitVec ((Match.reg_eq (r := .X22) hm18 hm18' rfl rfl).trans
      ((hcal18 .X22 (by decide)).trans (hsav14.1 .X22 (by decide))))]
    exact hx22_13 j hj
  · change (st'.data.regs.getXReg .X23).toBitVec = _; rw [hm18'.regs .X23 _ rfl]; rfl
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X28) hm18 hm18' rfl rfl).trans
      ((hcal18 .X28 (by decide)).trans (hsav14.1 .X28 (by decide))))).trans hx28_13
  · intro j hj
    change byteOf (st'.data.regs.getXReg .X29).toBitVec j = _
    rw [congrArg UInt64.toBitVec ((Match.reg_eq (r := .X29) hm18 hm18' rfl rfl).trans
      ((hcal18 .X29 (by decide)).trans (hsav14.1 .X29 (by decide))))]
    exact hx29_13 j hj
  · refine bytesAt_20_of_packs (length_th _ _ _) ?_ ?_ ?_
    · intro j hj
      rw [addr_add, mem_of_hit hm18' (r := 0) (i := 2272 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 0 (by decide), hld552 1 (by decide), hld552 2 (by decide), hld552 3 (by decide),
        hld552 4 (by decide), hld552 5 (by decide), hld552 6 (by decide), hld552 7 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (8 + j) = 2280 + j by omega,
        mem_of_hit hm18' (r := 0) (i := 2280 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 8 (by decide), hld552 9 (by decide), hld552 10 (by decide), hld552 11 (by decide),
        hld552 12 (by decide), hld552 13 (by decide), hld552 14 (by decide), hld552 15 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (16 + j) = 2288 + j by omega,
        mem_of_hit hm18' (r := 0) (i := 2288 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 16 (by decide), hld552 17 (by decide), hld552 18 (by decide), hld552 19 (by decide)]; rfl
  · intro p hp'
    exact (same_chain_step_writes hm18' hwf18 rfl hfrmNw (by decide) p hp').trans
      ((hsame18_14 p hp').trans (hsame14_0 p hp'))

/-- Step 2 of unrolled chain (`b19..b24`): runs `th(..., adrs 0 e i (dig + 1), cur)` and repacks into `[frm+2272..2292)`.
If `dig = 1` (so `dig + 2 = 3`), branches to `.LVerifyBytes_4` (`b10Offset`); else falls through to `b25Offset`. -/
private theorem chain_step2_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st : MachineState} {i dig : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hi : i < 80) (hdig : dig < 2) (hcurL : cur.length = 20)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b19Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx19 : st.data.regs.X19.toBitVec = BitVec.ofNat 64 dig)
    (hx20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx22 : ∀ j < 2, byteOf st.data.regs.X22.toBitVec j = (slice sigB 0 4).getD (2 + j) 0)
    (hx23 : st.data.regs.X23.toBitVec = stackBelow m0 vbFrameSize + 560#64)
    (hx24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216))
    (hx28 : st.data.regs.X28.toBitVec = BitVec.ofNat 64 (dig + 1))
    (hx29 : ∀ j < 2, byteOf st.data.regs.X29.toBitVec j = (be32 i.toUInt32).getD (2 + j) 0)
    (hidx : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hcur : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2272#64) cur)
    (hsame0 : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    let cur2 := th (slice pkB 0 20) (adrs 0 e i.toUInt32 (dig + 1).toUInt32) cur
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + if dig + 2 = 3 then VerifyBytes.b10Offset else VerifyBytes.b25Offset) ∧
      st'.data.regs.SP.toBitVec = frm ∧
      (∀ r, r ∈ ([.X20, .X21, .X22, .X24, .X25, .X26, .X27, .X29] : List XReg) →
        st'.data.regs.getXReg r = st.data.regs.getXReg r) ∧
      st'.data.regs.X19.toBitVec = BitVec.ofNat 64 (dig + 2) ∧
      BytesAt st'.data.dmem (frm + 2272#64) cur2 ∧
      SameOutside st.data.dmem st'.data.dmem (ChainStepMod frm sb) ∧
      Kept m0.dmem st'.data.dmem) st := by
  obtain ⟨_, _, hsigL, hstk, _⟩ := id hpre
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set adrsB := adrs 0 e i.toUInt32 (dig + 1).toUInt32
  -- b19 + memset(frm+2296, 0, 344)
  let env19 := Env.ofMachine st.data [(frm, 2768)]
  have hwf19 : env19.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm19 : Match env19 sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b19_in_code (by decide) hp) vb_b19 hwf19 hpc hm19
    fun st19 hm19' hpc19 => ?_
  have hke19 : Kept m0.dmem st19.data.dmem := fun p hp' => hm19'.kept hwf19 p (hke p hp')
  have hsp19 : st19.data.regs.SP.toBitVec = frm := hm19'.sp.trans (BitVec.add_zero _)
  have hsame19 : SameOutside st.data.dmem st19.data.dmem (ChainStepMod frm sb) :=
    same_chain_step_writes hm19' hwf19 rfl hfrmNw (by decide)
  have hcur19 : BytesAt st19.data.dmem (frm + 2272#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [addr_add, mem_of_miss hm19' (r := 0) (i := 2272 + j) rfl (by omega) (by solve_fw_miss), ← addr_add]
    exact hcur j hj
  have hadrs19 : BytesAt st19.data.dmem (frm + 2640#64) adrsB := by
    refine bytesAt_adrs0 hsigL ?_ ?_ ?_ ?_
    · intro j hj
      by_cases h8 : j < 8
      · rw [mem_of_hit hm19' (r := 0) (i := 2640 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 j) = some 0; interval_cases j <;> rfl
      · rw [mem_of_hit hm19' (r := 0) (i := 2640 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 (j - 8)) = some 0; have : j = 8 ∨ j = 9 := by omega
        rcases this with rfl | rfl <;> rfl
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm19' (r := 0) (i := 2650 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        exact congrArg some (byteOf_load4_468 (env := env19) rfl hs4L hidx (by omega))
      · rw [mem_of_hit hm19' (r := 0) (i := 2650 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X22.toBitVec (j - 2)) = _
        rw [hx22 (j - 2) (by omega), show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm19' (r := 0) (i := 2654 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X24.toBitVec j) = _
        rw [hx24, byteOf_shl24 (by omega) (by omega)]
      · rw [mem_of_hit hm19' (r := 0) (i := 2654 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X29.toBitVec (j - 2)) = _
        rw [hx29 (j - 2) (by omega), show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm19' (r := 0) (i := 2658 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        rw [be32_small (by omega)]; show some (byteOf 0#64 j) = _; interval_cases j <;> rfl
      · rw [mem_of_hit hm19' (r := 0) (i := 2658 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (UnOp.apply (.ubfm 24 23) .W32 st.data.regs.X28.toBitVec) (j - 2)) = _
        rw [hx28, ubfm24_23_byte (by omega) (by omega), be32_small (by omega)]
        have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> simp [UInt8.ofNat]
  have hx0_19 : st19.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st19.data.regs.getXReg .X0).toBitVec = _; rw [hm19'.regs .X0 _ rfl]; rfl
  have hx1_19 : st19.data.regs.X1.toBitVec = 0#64 := by
    change (st19.data.regs.getXReg .X1).toBitVec = _; rw [hm19'.regs .X1 _ rfl]; rfl
  have hx2_19 : st19.data.regs.X2.toNat = 344 := by
    have h : st19.data.regs.X2.toBitVec = 344#64 := hm19'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hx19_19 : st19.data.regs.X19.toBitVec = BitVec.ofNat 64 (dig + 2) := by
    change (st19.data.regs.getXReg .X19).toBitVec = _
    rw [hm19'.regs .X19 _ rfl]; simp only [Sym.eval, add_w64_eq]
    change st.data.regs.X19.toBitVec + 2#64 = _; rw [hx19, ← BitVec.ofNat_add]
  have hmsPre : MemsetPre st19.data := by
    unfold MemsetPre; rw [hx0_19, hx2_19]
    exact ⟨fun j hj => by rw [addr_add]; exact hke19 _ (mapped_frm hstk (fun _ h => h) (2296 + j) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc19 hmemset hmsPre fun st20 hpc20a ⟨_, hfil20, hsame20_19, hsav20⟩ => ?_
  rw [hx0_19, hx2_19, show st19.data.regs.X1.toUInt8 = 0 by
    rw [show st19.data.regs.X1 = 0 from UInt64.toBitVec_inj.mp hx1_19]; rfl] at hfil20
  rw [hx0_19, hx2_19] at hsame20_19
  have hsame20_0 : SameOutside st.data.dmem st20.data.dmem (ChainStepMod frm sb) := fun p hp => by
    rw [hsame20_19 p (fun h => hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))),
        hsame19 p hp]
  have hsame20_sb : SameOutside m0.dmem st20.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame20_0 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame0 p hp]
  have hke20 : Kept m0.dmem st20.data.dmem := fun p hp => hsav20.2.2 p (hke19 p hp)
  have hsp20 : st20.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav20.2.1).trans hsp19
  have hpc20 : st20.pc = Host.addrOf (k + VerifyBytes.b20Offset) := by
    rw [hpc20a, Nat.add_assoc, VerifyBytes.b19_next]
  have hx20_20 : st20.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec (hsav20.1 .X20 (by decide))).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm19 hm19' rfl rfl)).trans hx20)
  have hadrs20 : BytesAt st20.data.dmem (frm + 2640#64) adrsB :=
    bytesAt_preserve_range hsame20_19 hadrs19 fun j hj hIn => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  have hcur20 : BytesAt st20.data.dmem (frm + 2272#64) cur :=
    bytesAt_preserve_range hsame20_19 hcur19 fun j hj hIn => by
      have hj20 : j < 20 := hcurL ▸ hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  -- 4 calls (b20..b23 = b14..b17)
  have hb20 : VerifyBytes.b14.IsInfixAt VerifyBytes.code VerifyBytes.b20Offset := by
    rw [show VerifyBytes.b14 = VerifyBytes.b20 by decide]; exact VerifyBytes.b20_in_code
  have hb21 : VerifyBytes.b15.IsInfixAt VerifyBytes.code VerifyBytes.b21Offset := by
    rw [show VerifyBytes.b15 = VerifyBytes.b21 by decide]; exact VerifyBytes.b21_in_code
  have hb22 : VerifyBytes.b16.IsInfixAt VerifyBytes.code VerifyBytes.b22Offset := by
    rw [show VerifyBytes.b16 = VerifyBytes.b22 by decide]; exact VerifyBytes.b22_in_code
  have hb23 : VerifyBytes.b17.IsInfixAt VerifyBytes.code VerifyBytes.b23Offset := by
    rw [show VerifyBytes.b17 = VerifyBytes.b23 by decide]; exact VerifyBytes.b23_in_code
  refine Eventually.bind (chain_4calls_spec (oNext := VerifyBytes.b24Offset) hp hupdate hfinalize hb20 hb21 hb22 hb23
      (by rw [show VerifyBytes.b14 = VerifyBytes.b20 by decide]; exact VerifyBytes.b20_next)
      (by rw [show VerifyBytes.b15 = VerifyBytes.b21 by decide]; exact VerifyBytes.b21_next)
      (by rw [show VerifyBytes.b16 = VerifyBytes.b22 by decide]; exact VerifyBytes.b22_next)
      (by rw [show VerifyBytes.b17 = VerifyBytes.b23 by decide]; exact VerifyBytes.b23_next)
      hpre (length_adrs ..) hcurL hpc20 hsp20 hx20_20 hfil20 hadrs20 hcur20 hsame20_sb hke20)
    fun st24 ⟨hpc24, hsp24, hcal24, hout24, hsame24_20, hke24⟩ => ?_
  -- b24 (uses `sB24`: X23 = frm + 560): repack `[frm+552..572)` -> `[frm+2272..2292)` and branch if `X19 == 3`
  have hx23_24 : st24.data.regs.X23.toBitVec = frm + 560#64 :=
    (congrArg UInt64.toBitVec ((hcal24 .X23 (by decide)).trans
      ((hsav20.1 .X23 (by decide)).trans (Match.reg_eq (r := .X23) hm19 hm19' rfl rfl)))).trans hx23
  let env24 := Env.ofMachine st24.data [(frm, 2768)]
  have hwf24 : env24.WF := Env.wf_of ⟨⟨mapped_frm hstk hke24, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm24 : Match env24 sB24 st24.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp24.trans (BitVec.add_zero _).symm) ⟨hx23_24, trivial⟩ trivial trivial trivial
  have hld552 : ∀ t < 20, env24.load 0 (552 + t) 1 =
      BitVec.ofNat 64 ((th (slice pkB 0 20) adrsB cur).getD t 0).toNat := fun t ht =>
    load1_out552 rfl (XmssModel.length_hashBytes _) hout24 ht
  refine exec_at (infix_of VerifyBytes.b24_in_code (by decide) hp) vb_b24 hwf24 hpc24 hm24
    fun st' hm24' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp' => hm24'.kept hwf24 p (hke24 p hp')⟩
  · have hx19_24 : st24.data.regs.X19.toBitVec = BitVec.ofNat 64 (dig + 2) :=
      (congrArg UInt64.toBitVec ((hcal24 .X19 (by decide)).trans (hsav20.1 .X19 (by decide)))).trans hx19_19
    simp only [PcOk, SBool.eval] at hpc'
    change st'.pc = if CmpOp.apply .eq .W64 st24.data.regs.X19.toBitVec 3#64 = true then _ else _ at hpc'
    have hcmp : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (dig + 2)) 3#64 = decide (dig + 2 = 3) := by
      interval_cases dig <;> decide
    rw [hx19_24, hcmp] at hpc'
    by_cases h3 : dig + 2 = 3
    · simp only [h3, decide_true, ↓reduceIte] at hpc' ⊢; exact hpc'.trans (hp.label VerifyBytes.label_4_at)
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc' ⊢
      rw [hpc', Nat.add_assoc, VerifyBytes.b24_next]
  · exact hm24'.sp.trans (BitVec.add_zero _)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq hm24 hm24' rfl rfl).trans
        ((hcal24 _ (by decide)).trans ((hsav20.1 _ (by decide)).trans (Match.reg_eq hm19 hm19' rfl rfl)))
  · exact (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X19) hm24 hm24' rfl rfl).trans
      ((hcal24 .X19 (by decide)).trans (hsav20.1 .X19 (by decide))))).trans hx19_19
  · refine bytesAt_20_of_packs (length_th _ _ _) ?_ ?_ ?_
    · intro j hj
      rw [addr_add, mem_of_hit hm24' (r := 0) (i := 2272 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 0 (by decide), hld552 1 (by decide), hld552 2 (by decide), hld552 3 (by decide),
        hld552 4 (by decide), hld552 5 (by decide), hld552 6 (by decide), hld552 7 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (8 + j) = 2280 + j by omega,
        mem_of_hit hm24' (r := 0) (i := 2280 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 8 (by decide), hld552 9 (by decide), hld552 10 (by decide), hld552 11 (by decide),
        hld552 12 (by decide), hld552 13 (by decide), hld552 14 (by decide), hld552 15 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (16 + j) = 2288 + j by omega,
        mem_of_hit hm24' (r := 0) (i := 2288 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 16 (by decide), hld552 17 (by decide), hld552 18 (by decide), hld552 19 (by decide)]; rfl
  · intro p hp'
    exact (same_chain_step_writes hm24' hwf24 rfl hfrmNw (by decide) p hp').trans
      ((hsame24_20 p hp').trans (hsame20_0 p hp'))

/-- Step 3 of unrolled chain (`b25..b30`, when `dig = 0`, so `step = 2`): runs `th(..., adrs 0 e i 2, cur)`,
repacks into `[frm+2272..2292)`, and jumps unconditionally to `.LVerifyBytes_4` (`b10Offset`). -/
private theorem chain_step3_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB cur : List UInt8} {m0 : MachineData} {st : MachineState} {i : Nat}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hi : i < 80) (hcurL : cur.length = 20)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b25Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx19 : st.data.regs.X19.toBitVec = 2#64)
    (hx20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx22 : ∀ j < 2, byteOf st.data.regs.X22.toBitVec j = (slice sigB 0 4).getD (2 + j) 0)
    (hx24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216))
    (hx29 : ∀ j < 2, byteOf st.data.regs.X29.toBitVec j = (be32 i.toUInt32).getD (2 + j) 0)
    (hidx : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hcur : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2272#64) cur)
    (hsame0 : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    let cur3 := th (slice pkB 0 20) (adrs 0 e i.toUInt32 (2 : Nat).toUInt32) cur
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + VerifyBytes.b10Offset) ∧
      st'.data.regs.SP.toBitVec = frm ∧
      (∀ r, r ∈ ([.X20, .X21, .X24, .X25, .X26, .X27] : List XReg) →
        st'.data.regs.getXReg r = st.data.regs.getXReg r) ∧
      BytesAt st'.data.dmem (frm + 2272#64) cur3 ∧
      SameOutside st.data.dmem st'.data.dmem (ChainStepMod frm sb) ∧
      Kept m0.dmem st'.data.dmem) st := by
  obtain ⟨_, _, hsigL, hstk, _⟩ := id hpre
  obtain ⟨_, _, _, _, _, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set adrsB := adrs 0 e i.toUInt32 (2 : Nat).toUInt32
  -- b25 + memset(frm+2296, 0, 344)
  let env25 := Env.ofMachine st.data [(frm, 2768)]
  have hwf25 : env25.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm25 : Match env25 sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b25_in_code (by decide) hp) vb_b25 hwf25 hpc hm25
    fun st25 hm25' hpc25 => ?_
  have hke25 : Kept m0.dmem st25.data.dmem := fun p hp' => hm25'.kept hwf25 p (hke p hp')
  have hsp25 : st25.data.regs.SP.toBitVec = frm := hm25'.sp.trans (BitVec.add_zero _)
  have hsame25 : SameOutside st.data.dmem st25.data.dmem (ChainStepMod frm sb) :=
    same_chain_step_writes hm25' hwf25 rfl hfrmNw (by decide)
  have hcur25 : BytesAt st25.data.dmem (frm + 2272#64) cur := fun j hj => by
    have hj20 : j < 20 := hcurL ▸ hj
    rw [addr_add, mem_of_miss hm25' (r := 0) (i := 2272 + j) rfl (by omega) (by solve_fw_miss), ← addr_add]
    exact hcur j hj
  have hadrs25 : BytesAt st25.data.dmem (frm + 2640#64) adrsB := by
    refine bytesAt_adrs0 hsigL ?_ ?_ ?_ ?_
    · intro j hj
      by_cases h8 : j < 8
      · rw [mem_of_hit hm25' (r := 0) (i := 2640 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 j) = some 0; interval_cases j <;> rfl
      · rw [mem_of_hit hm25' (r := 0) (i := 2640 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        show some (byteOf 0#64 (j - 8)) = some 0; have : j = 8 ∨ j = 9 := by omega
        rcases this with rfl | rfl <;> rfl
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm25' (r := 0) (i := 2650 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        exact congrArg some (byteOf_load4_468 (env := env25) rfl hs4L hidx (by omega))
      · rw [mem_of_hit hm25' (r := 0) (i := 2650 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X22.toBitVec (j - 2)) = _
        rw [hx22 (j - 2) (by omega), show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm25' (r := 0) (i := 2654 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X24.toBitVec j) = _
        rw [hx24, byteOf_shl24 (by omega) (by omega)]
      · rw [mem_of_hit hm25' (r := 0) (i := 2654 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf st.data.regs.X29.toBitVec (j - 2)) = _
        rw [hx29 (j - 2) (by omega), show 2 + (j - 2) = j by omega]
    · intro j hj
      by_cases h2 : j < 2
      · rw [mem_of_hit hm25' (r := 0) (i := 2658 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
        rw [be32_small (by decide)]; show some (byteOf 0#64 j) = _; interval_cases j <;> rfl
      · rw [mem_of_hit hm25' (r := 0) (i := 2658 + j) (t := j - 2) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (UnOp.apply (.ubfm 24 23) .W32 st.data.regs.X19.toBitVec) (j - 2)) = _
        rw [hx19, ubfm24_23_byte (n := 2) (by decide) (by omega), be32_small (by decide)]
        have : j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl <;> rfl
  have hx0_25 : st25.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st25.data.regs.getXReg .X0).toBitVec = _; rw [hm25'.regs .X0 _ rfl]; rfl
  have hx1_25 : st25.data.regs.X1.toBitVec = 0#64 := by
    change (st25.data.regs.getXReg .X1).toBitVec = _; rw [hm25'.regs .X1 _ rfl]; rfl
  have hx2_25 : st25.data.regs.X2.toNat = 344 := by
    have h : st25.data.regs.X2.toBitVec = 344#64 := hm25'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hmsPre : MemsetPre st25.data := by
    unfold MemsetPre; rw [hx0_25, hx2_25]
    exact ⟨fun j hj => by rw [addr_add]; exact hke25 _ (mapped_frm hstk (fun _ h => h) (2296 + j) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc25 hmemset hmsPre fun st26 hpc26a ⟨_, hfil26, hsame26_25, hsav26⟩ => ?_
  rw [hx0_25, hx2_25, show st25.data.regs.X1.toUInt8 = 0 by
    rw [show st25.data.regs.X1 = 0 from UInt64.toBitVec_inj.mp hx1_25]; rfl] at hfil26
  rw [hx0_25, hx2_25] at hsame26_25
  have hsame26_0 : SameOutside st.data.dmem st26.data.dmem (ChainStepMod frm sb) := fun p hp => by
    rw [hsame26_25 p (fun h => hp (Or.inr (Or.inl (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
                                                      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)))),
        hsame25 p hp]
  have hsame26_sb : SameOutside m0.dmem st26.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame26_0 p (fun h => hp (chainStepMod_in_sb hstk h)), hsame0 p hp]
  have hke26 : Kept m0.dmem st26.data.dmem := fun p hp => hsav26.2.2 p (hke25 p hp)
  have hsp26 : st26.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav26.2.1).trans hsp25
  have hpc26 : st26.pc = Host.addrOf (k + VerifyBytes.b26Offset) := by
    rw [hpc26a, Nat.add_assoc, VerifyBytes.b25_next]
  have hx20_26 : st26.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec (hsav26.1 .X20 (by decide))).trans
      ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm25 hm25' rfl rfl)).trans hx20)
  have hadrs26 : BytesAt st26.data.dmem (frm + 2640#64) adrsB :=
    bytesAt_preserve_range hsame26_25 hadrs25 fun j hj hIn => by
      have hj22 : j < 22 := by rw [length_adrs] at hj; exact hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  have hcur26 : BytesAt st26.data.dmem (frm + 2272#64) cur :=
    bytesAt_preserve_range hsame26_25 hcur25 fun j hj hIn => by
      have hj20 : j < 20 := hcurL ▸ hj
      rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
  -- 4 calls (b26..b29 = b14..b17)
  have hb26 : VerifyBytes.b14.IsInfixAt VerifyBytes.code VerifyBytes.b26Offset := by
    rw [show VerifyBytes.b14 = VerifyBytes.b26 by decide]; exact VerifyBytes.b26_in_code
  have hb27 : VerifyBytes.b15.IsInfixAt VerifyBytes.code VerifyBytes.b27Offset := by
    rw [show VerifyBytes.b15 = VerifyBytes.b27 by decide]; exact VerifyBytes.b27_in_code
  have hb28 : VerifyBytes.b16.IsInfixAt VerifyBytes.code VerifyBytes.b28Offset := by
    rw [show VerifyBytes.b16 = VerifyBytes.b28 by decide]; exact VerifyBytes.b28_in_code
  have hb29 : VerifyBytes.b17.IsInfixAt VerifyBytes.code VerifyBytes.b29Offset := by
    rw [show VerifyBytes.b17 = VerifyBytes.b29 by decide]; exact VerifyBytes.b29_in_code
  refine Eventually.bind (chain_4calls_spec (oNext := VerifyBytes.b30Offset) hp hupdate hfinalize hb26 hb27 hb28 hb29
      (by rw [show VerifyBytes.b14 = VerifyBytes.b26 by decide]; exact VerifyBytes.b26_next)
      (by rw [show VerifyBytes.b15 = VerifyBytes.b27 by decide]; exact VerifyBytes.b27_next)
      (by rw [show VerifyBytes.b16 = VerifyBytes.b28 by decide]; exact VerifyBytes.b28_next)
      (by rw [show VerifyBytes.b17 = VerifyBytes.b29 by decide]; exact VerifyBytes.b29_next)
      hpre (length_adrs ..) hcurL hpc26 hsp26 hx20_26 hfil26 hadrs26 hcur26 hsame26_sb hke26)
    fun st30 ⟨hpc30, hsp30, hcal30, hout30, hsame30_26, hke30⟩ => ?_
  -- b30: repack `[frm+552..572)` -> `[frm+2272..2292)` and jump to `.LVerifyBytes_4`
  let env30 := Env.ofMachine st30.data [(frm, 2768)]
  have hwf30 : env30.WF := Env.wf_of ⟨⟨mapped_frm hstk hke30, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm30 : Match env30 sFrm st30.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp30.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hld552 : ∀ t < 20, env30.load 0 (552 + t) 1 =
      BitVec.ofNat 64 ((th (slice pkB 0 20) adrsB cur).getD t 0).toNat := fun t ht =>
    load1_out552 rfl (XmssModel.length_hashBytes _) hout30 ht
  refine exec_at (infix_of VerifyBytes.b30_in_code (by decide) hp) vb_b30 hwf30 hpc30 hm30
    fun st' hm30' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_, fun p hp' => hm30'.kept hwf30 p (hke30 p hp')⟩
  · simp only [PcOk] at hpc'; exact hpc'.trans (hp.label VerifyBytes.label_4_at)
  · exact hm30'.sp.trans (BitVec.add_zero _)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq hm30 hm30' rfl rfl).trans
        ((hcal30 _ (by decide)).trans ((hsav26.1 _ (by decide)).trans (Match.reg_eq hm25 hm25' rfl rfl)))
  · refine bytesAt_20_of_packs (length_th _ _ _) ?_ ?_ ?_
    · intro j hj
      rw [addr_add, mem_of_hit hm30' (r := 0) (i := 2272 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 0 (by decide), hld552 1 (by decide), hld552 2 (by decide), hld552 3 (by decide),
        hld552 4 (by decide), hld552 5 (by decide), hld552 6 (by decide), hld552 7 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (8 + j) = 2280 + j by omega,
        mem_of_hit hm30' (r := 0) (i := 2280 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 8 (by decide), hld552 9 (by decide), hld552 10 (by decide), hld552 11 (by decide),
        hld552 12 (by decide), hld552 13 (by decide), hld552 14 (by decide), hld552 15 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 2272 + (16 + j) = 2288 + j by omega,
        mem_of_hit hm30' (r := 0) (i := 2288 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld552 16 (by decide), hld552 17 (by decide), hld552 18 (by decide), hld552 19 (by decide)]; rfl
  · intro p hp'
    exact (same_chain_step_writes hm30' hwf30 rfl hfrmNw (by decide) p hp').trans
      ((hsame30_26 p hp').trans (hsame26_0 p hp'))

/-- Outer loop invariant at `.LVerifyBytes_5` (`b12Offset`) for chain index `i < 80`. -/
private structure ChainOuterInv (pkB sigB md : List UInt8) (m0 : MachineData) (i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VerifyBytes.b12Offset)
  lt : i < 80
  sp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize
  x20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec
  x21 : st.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64
  x24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216)
  x25 : st.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i)
  x26 : st.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64
  x27 : st.data.regs.X27.toBitVec = stackBelow m0 vbFrameSize + BitVec.ofNat 64 (472 + i)
  fs : FrameSaved m0 st.data.dmem
  epoch : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 452#64) (slice sigB 0 4).reverse
  idx : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4)
  dig : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 472#64) (digits md)
  ends : ∀ c < i,
    BytesAt st.data.dmem (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (672 + 20 * c))
      (chain (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) c ((digits md).getD c 0).toNat
        (3 - ((digits md).getD c 0).toNat) (slice sigB (24 + 20 * c) 20))
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack)
  kept : Kept m0.dmem st.data.dmem

omit [Host] in
private theorem int_ofBytes_nat (l : List UInt8) (hl : l.length ≤ 8) :
    ∃ m : Nat, m < 2 ^ (8 * l.length) ∧ Int.ofBytes l = ↑m ∧
      ∀ r < l.length, m / 2 ^ (8 * r) % 256 = (l.getD r 0).toNat := by
  induction l with
  | nil => exact ⟨0, by decide, rfl, fun _ hr => by simp at hr⟩
  | cons b rest ih =>
    obtain ⟨m, hmLt, hmEq, hmR⟩ := ih (by simp at hl; omega)
    have hb := b.toNat_lt
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    refine ⟨b.toNat + 256 * m, by simp only [List.length_cons]; rw [hpow]; omega, ?_, ?_⟩
    · change Int.ofBytes rest * 256 + ↑b.toNat = _; rw [hmEq]; omega
    · intro r hr; simp only [List.length_cons] at hr
      cases r with
      | zero => simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]; omega
      | succ r' =>
        have hr' : r' < rest.length := by omega
        have h2 : 2 ^ (8 * (r' + 1)) = 256 * 2 ^ (8 * r') := by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        rw [h2, ← Nat.div_div_eq_div_mul, show (b.toNat + 256 * m) / 256 = m by omega]
        exact hmR r' hr'

omit [Host] in
private theorem byteOf_env_load {env : Env} {base : BitVec 64} {sz off n t : Nat} {f : Nat → UInt8}
    (hr : env.regions[0]? = some (base, sz)) (ht : t < n) (hn8 : n ≤ 8)
    (hget : ∀ u < n, env.mem0.get? (base + BitVec.ofNat 64 (off + u)) = some (f u)) :
    byteOf (env.load 0 off n) t = f t := by
  unfold Env.load; simp only [Env.base, hr, Option.map_some, Option.getD_some]
  have hmap : ((List.range n).map fun u => (env.mem0.get? (base + BitVec.ofNat 64 (off + u))).getD 0) =
      (List.range n).map f := by
    apply List.map_congr_left; intro u hu; rw [List.mem_range] at hu; rw [hget u hu, Option.getD_some]
  rw [hmap]
  have hlen : ((List.range n).map f).length = n := by simp
  obtain ⟨m, hmLt, hmEq, hmR⟩ := int_ofBytes_nat ((List.range n).map f) (by omega)
  have hlt64 : m < 2 ^ 64 := lt_of_lt_of_le hmLt (Nat.pow_le_pow_right (by decide) (by omega))
  apply UInt8.toNat.inj
  have hmod : (↑m : Int) % ↑(2 ^ 64 : Nat) = ↑m :=
    Int.emod_eq_of_lt (Int.natCast_nonneg m) (Int.ofNat_lt.mpr hlt64)
  rw [byteOf_mod, BitVec.toNat_ofInt, hmEq, hmod, Int.toNat_natCast, hmR t (by simp [ht])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (f t).toNat_lt]

omit [Host] in
private theorem bytesAt_flatten_80 {mem : Std.ExtHashMap (BitVec 64) UInt8} {base : BitVec 64}
    {f : Nat → List UInt8}
    (hlen : ∀ c < 80, (f c).length = 20)
    (hat : ∀ c < 80, BytesAt mem (base + BitVec.ofNat 64 (20 * c)) (f c)) :
    BytesAt mem base ((List.range 80).map f).flatten := by
  have hall : ∀ l ∈ (List.range 80).map f, l.length = 20 := by
    intro l hl; simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨c, hc, rfl⟩ := hl; exact hlen c hc
  have hflatL : ((List.range 80).map f).flatten.length = 1600 := by
    rw [List.length_flatten, List.map_congr_left (g := fun _ => 20) hall,
      List.map_const', List.sum_replicate, smul_eq_mul]; simp
  have hflatGet : ∀ (ls : List (List UInt8)) (k : Nat), (∀ l ∈ ls, l.length = 20) → k < 20 * ls.length →
      ls.flatten.getD k 0 = (ls.getD (k / 20) []).getD (k % 20) 0 := by
    intro ls; induction ls with
    | nil => intro k _ hk; simp at hk
    | cons a t ih =>
      intro k hall' hk
      have ha : a.length = 20 := hall' a (by simp)
      by_cases hk20 : k < 20
      · simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (ha.symm ▸ hk20), show k / 20 = 0 by omega,
          show k % 20 = k by omega, List.getElem?_cons_zero, Option.getD_some]
      · simp only [List.flatten_cons, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (show a.length ≤ k by omega), ha]
        have hrec := ih (k - 20) (fun l hl => hall' l (by simp [hl])) (by simp at hk; omega)
        simp only [List.getD_eq_getElem?_getD] at hrec
        rw [hrec, show k / 20 = (k - 20) / 20 + 1 by omega, List.getElem?_cons_succ,
          show k % 20 = (k - 20) % 20 by omega]
  intro p hp'
  have hp1600 : p < 1600 := hflatL ▸ hp'
  have hc : p / 20 < 80 := by omega
  have ht : p % 20 < 20 := by omega
  have hvalAt := hat (p / 20) hc (p % 20) (by rw [hlen _ hc]; exact ht)
  rw [show base + BitVec.ofNat 64 p = base + BitVec.ofNat 64 (20 * (p / 20)) + BitVec.ofNat 64 (p % 20) by
    rw [addr_add]; congr 2; omega]
  rw [hvalAt]; congr 1
  have hgetP : ((List.range 80).map f).flatten[p] = ((List.range 80).map f).flatten.getD p 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
  rw [hgetP, hflatGet _ p hall (by simp; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    Option.map_some, Option.getD_some]
  rw [List.getElem?_eq_getElem (by rw [hlen _ hc]; exact ht), Option.getD_some]

omit [Host] in
private theorem b11_cond_eq {i : Nat} (hi : i < 80) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (20 * i)) 20#64) 1600#64 =
      decide (i + 1 = 80) := by
  have h1 : ∀ (a b : BitVec 64), CmpOp.apply .eq .W64 a b = (a == b) := fun a b => by
    change (a.take 64 == b.take 64) = (a == b); rw [take64_eq, take64_eq]
  rw [add_w64_eq, ← BitVec.ofNat_add, h1]
  by_cases h : i + 1 = 80
  · rw [show 20 * i + 20 = 1600 by omega, decide_eq_true h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 20 * i + 20 < 2 ^ 64 by omega)] at this
    change 20 * i + 20 = 1600 at this; omega

omit [Host] in
private theorem add_w32_ofNat {a b : Nat} (hab : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have ha32 : a < 4294967296 := by omega
  have hb32 : b < 4294967296 := by omega
  have hab32 : a + b < 4294967296 := hab
  have hlt32 : 4294967296 < 18446744073709551616 := by decide
  simp only [BinOp.apply, low, ext, BitVec.zeroExtend, BitVec.toNat_setWidth,
    toNat_take_eq, BitVec.toNat_add, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (lt_trans ha32 hlt32), Nat.mod_eq_of_lt ha32,
    Nat.mod_eq_of_lt (lt_trans hb32 hlt32), Nat.mod_eq_of_lt hb32,
    Nat.mod_eq_of_lt hab32, Nat.mod_eq_of_lt (lt_trans hab32 hlt32)]

omit [Host] in
private theorem add_w32_shl24 {i : Nat} (hi : i < 80) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 (i * 16777216)) 16777216#64 =
      BitVec.ofNat 64 ((i + 1) * 16777216) := by
  rw [show (16777216#64 : BitVec 64) = BitVec.ofNat 64 16777216 from rfl,
    add_w32_ofNat (by omega), show i * 16777216 + 16777216 = (i + 1) * 16777216 by omega]

/-- Execute `.LVerifyBytes_4` (`b10` + `memcpy` + `b11`) once `cur` (the finished chain end) is at `[frm+2272..2292)`. -/
private theorem run_b10_b11 (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {i : Nat} {st : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0) (hi : i < 80)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b10Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx21 : st.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64)
    (hx24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216))
    (hx25 : st.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i))
    (hx26 : st.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64)
    (hx27 : st.data.regs.X27.toBitVec = stackBelow m0 vbFrameSize + BitVec.ofNat 64 (472 + (i + 1)))
    (hfs : FrameSaved m0 st.data.dmem)
    (hepoch : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 452#64) (slice sigB 0 4).reverse)
    (hidx : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hdig : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 472#64) (digits md))
    (hcur : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2272#64)
      (chain (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) i ((digits md).getD i 0).toNat
        (3 - ((digits md).getD i 0).toNat) (slice sigB (24 + 20 * i) 20)))
    (hends : ∀ c < i, BytesAt st.data.dmem (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (672 + 20 * c))
      (chain (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) c ((digits md).getD c 0).toNat
        (3 - ((digits md).getD c 0).toNat) (slice sigB (24 + 20 * c) 20)))
    (hsame0 : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke : Kept m0.dmem st.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    Eventually (step1 Host.exe) (fun st' =>
      if i + 1 = 80 then
        st'.pc = Host.addrOf (k + VerifyBytes.b31Offset) ∧
        st'.data.regs.SP.toBitVec = frm ∧
        st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
        st'.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
        FrameSaved m0 st'.data.dmem ∧
        BytesAt st'.data.dmem (frm + 452#64) (slice sigB 0 4).reverse ∧
        BytesAt st'.data.dmem (frm + 468#64) (slice sigB 0 4) ∧
        BytesAt st'.data.dmem (frm + 672#64)
          (chainEnds (slice pkB 0 20) e (digits md) (Signature.fromBytes sigB).chainValues).flatten ∧
        SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st'.data.dmem
      else
        ChainOuterInv (k := k) pkB sigB md m0 (i + 1) st') st := by
  obtain ⟨_, _, hsigL, hstk, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  have hdL : (digits md).length = 80 := length_digits md
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set endI := chain (slice pkB 0 20) e i ((digits md).getD i 0).toNat
    (3 - ((digits md).getD i 0).toNat) (slice sigB (24 + 20 * i) 20)
  have hendIL : endI.length = 20 := length_chain _ _ _ _ _ _ (slice_len sigB (by omega))
  -- b10: copy `[frm+2272..2292)` -> `[frm+2296..2316)` and call `memcpy(frm+672+20*i, frm+2296, 20)`
  let env10 := Env.ofMachine st.data [(frm, 2768)]
  have hwf10 : env10.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm10 : Match env10 sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b10_in_code (by decide) hp) vb_b10 hwf10 hpc hm10
    fun st10 hm10' hpc10 => ?_
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf10 p (hke p hp')
  have hsp10 : st10.data.regs.SP.toBitVec = frm := hm10'.sp.trans (BitVec.add_zero _)
  have hsame10 : SameOutside st.data.dmem st10.data.dmem (InRange (frm + 2296#64) 20) := fun p hp' => by
    by_cases hIn : InRange frm 2768 p
    · rw [inRange_iff hfrmNw] at hIn
      obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j :=
        ⟨p.toNat - frm.toNat, by omega, BitVec.eq_of_toNat_eq (by rw [add_toNat (by omega)]; omega)⟩
      have hne : j < 2296 ∨ 2316 ≤ j := by
        by_contra hc; push Not at hc
        exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
      exact mem_of_miss hm10' (r := 0) (i := j) rfl hj (by solve_fw_miss)
    · exact same_region hm10' hwf10 (r := 0) rfl (by decide) p hIn
  have hbuf10 : BytesAt st10.data.dmem (frm + 2296#64) endI := fun j hj => by
    have hj20 : j < 20 := hendIL ▸ hj
    rw [addr_add]
    have hcurG : ∀ u < 20, env10.mem0.get? (frm + BitVec.ofNat 64 (2272 + u)) = some (endI.getD u 0) := fun u hu => by
      change st.data.dmem.get? (frm + BitVec.ofNat 64 (2272 + u)) = _
      rw [show frm + BitVec.ofNat 64 (2272 + u) = frm + 2272#64 + BitVec.ofNat 64 u by rw [addr_add], hcur u (by omega)]
      congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show u < endI.length by omega)]
    rw [show endI[j] = endI.getD j 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]]
    by_cases h8 : j < 8
    · rw [mem_of_hit hm10' (r := 0) (i := 2296 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      change some (byteOf (env10.load 0 2272 8) j) = some (endI.getD j 0)
      exact congrArg some (byteOf_env_load (off := 2272) (n := 8) (t := j) rfl h8 (by decide) (fun u hu => hcurG u (by omega)))
    · by_cases h16 : j < 16
      · rw [mem_of_hit hm10' (r := 0) (i := 2296 + j) (t := j - 8) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (env10.load 0 2280 8) (j - 8)) = some (endI.getD j 0)
        rw [show endI.getD j 0 = endI.getD (8 + (j - 8)) 0 by congr 1; omega]
        exact congrArg some (byteOf_env_load (off := 2280) (n := 8) (t := j - 8) rfl (by omega) (by decide)
          (fun u hu => by rw [show 2280 + u = 2272 + (8 + u) by omega]; exact hcurG (8 + u) (by omega)))
      · rw [mem_of_hit hm10' (r := 0) (i := 2296 + j) (t := j - 16) rfl (by omega) (by solve_fw_hit)]
        change some (byteOf (env10.load 0 2288 4) (j - 16)) = some (endI.getD j 0)
        rw [show endI.getD j 0 = endI.getD (16 + (j - 16)) 0 by congr 1; omega]
        exact congrArg some (byteOf_env_load (off := 2288) (n := 4) (t := j - 16) rfl (by omega) (by decide)
          (fun u hu => by rw [show 2288 + u = 2272 + (16 + u) by omega]; exact hcurG (16 + u) (by omega)))
  have hx0_10 : st10.data.regs.X0.toBitVec = frm + BitVec.ofNat 64 (672 + 20 * i) := by
    change (st10.data.regs.getXReg .X0).toBitVec = _; rw [hm10'.regs .X0 _ rfl]
    simp only [Sym.eval, add_w64_eq, Env.base, env10, Env.ofMachine, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    change frm + BitVec.ofInt 64 672 + st.data.regs.X25.toBitVec = _
    rw [hx25, show BitVec.ofInt 64 672 = BitVec.ofNat 64 672 from rfl, addr_add]
  have hx1_10 : st10.data.regs.X1.toBitVec = frm + 2296#64 := by
    change (st10.data.regs.getXReg .X1).toBitVec = _; rw [hm10'.regs .X1 _ rfl]; rfl
  have hx2_10 : st10.data.regs.X2.toNat = 20 := by
    have h : st10.data.regs.X2.toBitVec = 20#64 := hm10'.regs .X2 _ rfl
    have := congrArg BitVec.toNat h; simpa [UInt64.toNat_toBitVec] using this
  have hmcPre : MemcpyPre st10.data := by
    unfold MemcpyPre; rw [hx0_10, hx1_10, hx2_10]
    refine ⟨fun j hj => by rw [addr_add]; exact hke10 _ (mapped_frm hstk (fun _ h => h) (672 + 20 * i + j) (by omega)),
      fun j hj => by rw [addr_add]; exact hke10 _ (mapped_frm hstk (fun _ h => h) (2296 + j) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc10 hmemcpy hmcPre fun st11 hpc11a ⟨_, hcpy11, hsame11_10, hsav11⟩ => ?_
  rw [hx0_10, hx1_10, hx2_10] at hcpy11; rw [hx0_10, hx2_10] at hsame11_10
  have hendI_11 : BytesAt st11.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * i)) endI := by
    have hsrc := bytesOf_of_bytesAt hbuf10; rw [hendIL] at hsrc; rw [hsrc] at hcpy11; exact hcpy11
  have hsame11_st : SameOutside st.data.dmem st11.data.dmem (fun p =>
      InRange (frm + BitVec.ofNat 64 (672 + 20 * i)) 20 p ∨ InRange (frm + 2296#64) 20 p) := fun p hp => by
    rw [hsame11_10 p (fun h => hp (Or.inl h)), hsame10 p (fun h => hp (Or.inr h))]
  have hsame11_sb : SameOutside m0.dmem st11.data.dmem (InRange sb verifyBytesStack) := fun p hp => by
    rw [hsame11_st p (by rintro (h1 | h2)
                         · exact hp (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
                                        change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)
                         · exact hp (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2
                                        change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame0 p hp]
  have hke11 : Kept m0.dmem st11.data.dmem := fun p hp => hsav11.2.2 p (hke10 p hp)
  have hsp11 : st11.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav11.2.1).trans hsp10
  have hpc11 : st11.pc = Host.addrOf (k + VerifyBytes.b11Offset) := by
    rw [hpc11a, Nat.add_assoc, VerifyBytes.b10_next]
  have hcal11 : ∀ r, calleeSaved r = true → st11.data.regs.getXReg r = st.data.regs.getXReg r := fun r hr => by
    refine (hsav11.1 r hr).trans ?_
    cases r <;> simp [calleeSaved] at hr <;> exact Match.reg_eq hm10 hm10' rfl rfl
  -- b11: `x25 += 20`, `w24 += 16777216`, branch to `.LVerifyBytes_9` (`b31Offset`) if `x25 == 1600`
  refine exec_at (infix_of VerifyBytes.b11_in_code (by decide) hp) vb_b11 (Env.wf_nil _) hpc11 (match_nil _)
    fun st' hm11' hpc' => ?_
  have hd' : st'.data.dmem = st11.data.dmem := hm11'.dmem_eq (Env.wf_nil _) rfl
  have hsp' : st'.data.regs.SP.toBitVec = frm := hm11'.sp.trans hsp11
  have hdisj11 : ∀ {o : Nat}, o < 2768 → (o < 672 + 20 * i ∨ (672 + 20 * (i + 1) ≤ o ∧ o < 2296) ∨ 2316 ≤ o) →
      ¬ (InRange (frm + BitVec.ofNat 64 (672 + 20 * i)) 20 (frm + BitVec.ofNat 64 o) ∨
         InRange (frm + 2296#64) 20 (frm + BitVec.ofNat 64 o)) := fun {o} ho h => by
    rintro (h1 | h2)
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
    · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
  have hfs' : FrameSaved m0 st'.data.dmem := by
    rw [hd']; exact frameSaved_preserve hsame11_st hfs
      (fun j hj => hdisj11 (by omega) (by omega)) (fun j hj => hdisj11 (by omega) (by omega))
  have hepoch' : BytesAt st'.data.dmem (frm + 452#64) (slice sigB 0 4).reverse := by
    rw [hd']; exact bytesAt_preserve_range hsame11_st hepoch fun j hj => by
      have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
      rw [addr_add]; exact hdisj11 (by omega) (by omega)
  have hidx' : BytesAt st'.data.dmem (frm + 468#64) (slice sigB 0 4) := by
    rw [hd']; exact bytesAt_preserve_range hsame11_st hidx fun j hj => by
      have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]; exact hdisj11 (by omega) (by omega)
  have hdig' : BytesAt st'.data.dmem (frm + 472#64) (digits md) := by
    rw [hd']; exact bytesAt_preserve_range hsame11_st hdig fun j hj => by
      have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]; exact hdisj11 (by omega) (by omega)
  have hends' : ∀ c < i + 1, BytesAt st'.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * c))
      (chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
        (slice sigB (24 + 20 * c) 20)) := fun c hc => by
    rw [hd']
    by_cases hci : c = i
    · subst hci; exact hendI_11
    · exact bytesAt_preserve_range hsame11_st (hends c (by omega)) fun j hj => by
        have hj20 : j < 20 := by rw [length_chain _ _ _ _ _ _ (slice_len sigB (by omega))] at hj; exact hj
        rw [addr_add]; exact hdisj11 (by omega) (by omega)
  -- Evaluate branch condition `x25 + 20 == 1600`
  have hx25_11 : st11.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i) :=
    (congrArg UInt64.toBitVec (hcal11 .X25 (by decide))).trans hx25
  have hcond := b11_cond_eq hi
  simp only [PcOk, SBool.eval, Sym.eval] at hpc'
  change st'.pc = if CmpOp.apply .eq .W64 (BinOp.apply .add .W64 st11.data.regs.X25.toBitVec 20#64) 1600#64 = true then _ else _ at hpc'
  rw [hx25_11, hcond] at hpc'
  have hx20' : st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X20) (match_nil _) hm11' rfl rfl).trans (hcal11 .X20 (by decide)))).trans hx20
  have hx21' : st'.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X21) (match_nil _) hm11' rfl rfl).trans (hcal11 .X21 (by decide)))).trans hx21
  by_cases h80 : i + 1 = 80
  · simp only [h80, decide_true, ↓reduceIte] at hpc' ⊢
    refine .done _ ⟨hpc'.trans (hp.label VerifyBytes.label_9_at), hsp', hx20', hx21',
      hfs', hepoch', hidx', ?_, hd' ▸ hsame11_sb, hd' ▸ hke11⟩
    -- Assemble all 80 × 20 = 1600 bytes of `(chainEnds ...).flatten`
    have hce_eq : chainEnds (slice pkB 0 20) e (digits md) (Signature.fromBytes sigB).chainValues =
        (List.range 80).map fun c =>
          chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
            (slice sigB (24 + 20 * c) 20) := by
      unfold chainEnds; apply List.map_congr_left; intro c hc; rw [List.mem_range] at hc
      congr 1
      simp only [Signature.fromBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hc, Option.map_some, Option.getD_some]
    rw [hce_eq]
    refine bytesAt_flatten_80
      (fun c hc => length_chain _ _ _ _ _ _ (slice_len sigB (by omega)))
      (fun c hc => by rw [addr_add]; exact hends' c (by omega))
  · simp only [h80, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc' ⊢
    have hpc12 : st'.pc = Host.addrOf (k + VerifyBytes.b12Offset) := by
      rw [hpc', Nat.add_assoc, VerifyBytes.b11_next]
    have hx24' : st'.data.regs.X24.toBitVec = BitVec.ofNat 64 ((i + 1) * 16777216) := by
      change (st'.data.regs.getXReg .X24).toBitVec = _; rw [hm11'.regs .X24 _ rfl]
      change BinOp.apply .add .W32 (st11.data.regs.getXReg .X24).toBitVec 16777216#64 = _
      rw [(congrArg UInt64.toBitVec (hcal11 .X24 (by decide))).trans hx24]
      exact add_w32_shl24 hi
    have hx25' : st'.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * (i + 1)) := by
      change (st'.data.regs.getXReg .X25).toBitVec = _; rw [hm11'.regs .X25 _ rfl]
      change BinOp.apply .add .W64 st11.data.regs.X25.toBitVec 20#64 = _
      rw [add_w64_eq, hx25_11, ← BitVec.ofNat_add, show 20 * i + 20 = 20 * (i + 1) by omega]
    have hx26' : st'.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 :=
      (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X26) (match_nil _) hm11' rfl rfl).trans (hcal11 .X26 (by decide)))).trans hx26
    have hx27' : st'.data.regs.X27.toBitVec = frm + BitVec.ofNat 64 (472 + (i + 1)) :=
      (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X27) (match_nil _) hm11' rfl rfl).trans (hcal11 .X27 (by decide)))).trans hx27
    exact .done _ ⟨hpc12, by omega, hsp', hx20', hx21', hx24', hx25', hx26', hx27',
      hfs', hepoch', hidx', hdig', hends', hd' ▸ hsame11_sb, hd' ▸ hke11⟩

/-- One outer chain iteration (`b12` -> 0/1/2/3 unrolled steps -> `b10` -> `b11`). -/
private theorem chain_iter_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {i : Nat} {st : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hinv : ChainOuterInv (k := k) pkB sigB md m0 i st) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    Eventually (step1 Host.exe) (fun st' =>
      if i + 1 = 80 then
        st'.pc = Host.addrOf (k + VerifyBytes.b31Offset) ∧
        st'.data.regs.SP.toBitVec = frm ∧
        st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
        st'.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
        FrameSaved m0 st'.data.dmem ∧
        BytesAt st'.data.dmem (frm + 452#64) (slice sigB 0 4).reverse ∧
        BytesAt st'.data.dmem (frm + 468#64) (slice sigB 0 4) ∧
        BytesAt st'.data.dmem (frm + 672#64)
          (chainEnds (slice pkB 0 20) e (digits md) (Signature.fromBytes sigB).chainValues).flatten ∧
        SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
        Kept m0.dmem st'.data.dmem
      else
        ChainOuterInv (k := k) pkB sigB md m0 (i + 1) st') st := by
  obtain ⟨hpc12, hi, hsp, hx20, hx21, hx24, hx25, hx26, hx27,
    hfs, hepoch, hidx, hdig, hends, hsame0, hke0⟩ := hinv
  obtain ⟨hpkL, _, hsigL, hstk, _, _, _, _, _, _, _, _, _, _, _, _, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  have hfrmNw' : (stackBelow m0 vbFrameSize).toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hsigNw' : m0.regs.X3.toBitVec.toNat + 2264 ≤ 2 ^ 64 := hsigNw
  set frm := stackBelow m0 vbFrameSize
  set sb := stackBelow m0 verifyBytesStack
  set e := u32Of (slice sigB 0 4).reverse
  set d := ((digits md).getD i 0).toNat
  have hdL : (digits md).length = 80 := length_digits md
  have hdLt4 : d < 4 := digits_getD_lt4 md hi
  have hs4L : (slice sigB 0 4).length = 4 := slice_len sigB (by omega)
  have hvalL : (slice sigB (24 + 20 * i) 20).length = 20 := slice_len sigB (by omega)
  -- Execute b12 with `sB12`
  let pBuf := frm + 2272#64
  let pSig := m0.regs.X3.toBitVec + BitVec.ofNat 64 (24 + 20 * i)
  let pDig := frm + BitVec.ofNat 64 (472 + i)
  have hpBufN : pBuf.toNat = frm.toNat + 2272 := add_toNat (by omega)
  have hpSigN : pSig.toNat = m0.regs.X3.toBitVec.toNat + (24 + 20 * i) := add_toNat (by omega)
  have hpDigN : pDig.toNat = frm.toNat + (472 + i) := add_toNat (by omega)
  have hsigAt : BytesAt st.data.dmem pSig (slice sigB (24 + 20 * i) 20) := fun j hj => by
    have hj20 : j < 20 := hvalL ▸ hj
    rw [hsame0 _ (by
      unfold Apart at hsigAp; change m0.regs.X3.toBitVec.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ m0.regs.X3.toBitVec.toNat at hsigAp
      change ¬ InRange sb 3408 (pSig + BitVec.ofNat 64 j)
      rw [inRange_iff hsbNw, add_toNat (by omega), hpSigN]; omega)]
    simp only [pSig, addr_add, slice, List.getElem_take, List.getElem_drop]
    exact hsigB (24 + 20 * i + j) (by omega)
  let env12 := Env.ofMachine st.data [(pBuf, 20), (pSig, 20), (pDig, 1)]
  have hapSig : Apart pBuf 20 pSig 20 := by
    unfold Apart at hsigAp ⊢
    change m0.regs.X3.toBitVec.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ m0.regs.X3.toBitVec.toNat at hsigAp
    omega
  have hapDigSig : Apart pSig 20 pDig 1 := by
    unfold Apart at hsigAp ⊢
    change m0.regs.X3.toBitVec.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ m0.regs.X3.toBitVec.toNat at hsigAp
    omega
  have hwf12 : env12.WF := Env.wf_of
    ⟨⟨fun j hj => by
        have h := hke0 _ (mapped_frm hstk (fun _ h => h) (2272 + j) (by omega))
        simpa [env12, Env.ofMachine, pBuf, addr_add] using h,
      by dsimp only; unfold NoWrap; omega⟩,
     ⟨fun j hj => by
        change (st.data.dmem.get? (pSig + BitVec.ofNat 64 j)).isSome = true
        rw [hsigAt j (by omega)]; rfl,
      by dsimp only; unfold NoWrap; omega⟩,
     ⟨fun j hj => by
        have h := hke0 _ (mapped_frm hstk (fun _ h => h) (472 + i + j) (by omega))
        simpa [env12, Env.ofMachine, pDig, addr_add] using h,
      by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.Pairwise.cons (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                            rcases hy with rfl | rfl
                            · exact hapSig
                            · unfold Apart; dsimp only; omega)
      (List.Pairwise.cons (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                              rcases hy with rfl; exact hapDigSig)
        (List.Pairwise.cons (by intro _ h; cases h) .nil)))
  have hpBufAl : pBuf.toNat % 16 = 0 := by omega
  have hpBufSub : pBuf + BitVec.ofInt 64 (-2272) = frm := by
    have h0 : (2272#64 : BitVec 64) + BitVec.ofInt 64 (-2272) = 0#64 := by decide
    simp only [pBuf, BitVec.add_assoc, h0, BitVec.add_zero]
  have hm12 : Match env12 sB12 st.data := match_ofMachine
    ⟨rfl, fun _ => hpBufAl, rfl, (fun h => by cases h), rfl, (fun h => by cases h), trivial⟩
    (by change st.data.regs.SP.toBitVec = pBuf + BitVec.ofInt 64 (-2272); rw [hsp, hpBufSub])
    ⟨by change st.data.regs.X27.toBitVec = pDig + BitVec.ofInt 64 0
        rw [hx27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
    trivial trivial
    ⟨by change BinOp.apply .add .W64 st.data.regs.X26.toBitVec st.data.regs.X25.toBitVec = pSig + BitVec.ofInt 64 0
        rw [add_w64_eq, hx26, hx25, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        simp only [pSig, addr_add], trivial⟩
  refine exec_at (infix_of VerifyBytes.b12_in_code (by decide) hp) vb_b12 hwf12 hpc12 hm12
    fun st12 hm12' hpc12' => ?_
  have hsp12 : st12.data.regs.SP.toBitVec = frm := hm12'.sp.trans hpBufSub
  have hke12 : Kept m0.dmem st12.data.dmem := fun p hp' => hm12'.kept hwf12 p (hke0 p hp')
  have hsame12_st : SameOutside st.data.dmem st12.data.dmem (InRange pBuf 20) := fun p hp' =>
    same_region hm12' hwf12 (r := 0) rfl (by decide) p hp'
  have hsame12_sb : SameOutside m0.dmem st12.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame12_st p (fun h => hp' (by
          rw [inRange_iff (by omega), hpBufN] at h
          change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)), hsame0 p hp']
  have hdisj12 : ∀ {o : Nat}, o < 2768 → (o < 2272 ∨ 2292 ≤ o) → ¬ InRange pBuf 20 (frm + BitVec.ofNat 64 o) :=
    fun {o} ho h hIn => by rw [inRange_iff (by omega), hpBufN, add_toNat (by omega)] at hIn; omega
  have hfs12 : FrameSaved m0 st12.data.dmem :=
    frameSaved_preserve hsame12_st hfs (fun j hj => hdisj12 (by omega) (by omega)) (fun j hj => hdisj12 (by omega) (by omega))
  have hepoch12 : BytesAt st12.data.dmem (frm + 452#64) (slice sigB 0 4).reverse :=
    bytesAt_preserve_range hsame12_st hepoch fun j hj => by
      have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
      rw [addr_add]; exact hdisj12 (by omega) (by omega)
  have hidx12 : BytesAt st12.data.dmem (frm + 468#64) (slice sigB 0 4) :=
    bytesAt_preserve_range hsame12_st hidx fun j hj => by
      have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]; exact hdisj12 (by omega) (by omega)
  have hdig12 : BytesAt st12.data.dmem (frm + 472#64) (digits md) :=
    bytesAt_preserve_range hsame12_st hdig fun j hj => by
      have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]; exact hdisj12 (by omega) (by omega)
  have hends12 : ∀ c < i, BytesAt st12.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * c))
      (chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
        (slice sigB (24 + 20 * c) 20)) := fun c hc =>
    bytesAt_preserve_range hsame12_st (hends c hc) fun j hj => by
      have hj20 : j < 20 := by rw [length_chain _ _ _ _ _ _ (slice_len sigB (by omega))] at hj; exact hj
      rw [addr_add]; exact hdisj12 (by omega) (by omega)
  -- Check `cur` at `[frm+2272..2292)` = `slice sigB (24 + 20 * i) 20`
  have hld1 : ∀ t < 20, env12.load 1 t 1 = BitVec.ofNat 64 ((slice sigB (24 + 20 * i) 20).getD t 0).toNat := fun t ht => by
    rw [load1_eq env12 (r := 1) (off := t) (a := pSig) (sz := 20) rfl]
    change BitVec.ofNat 64 ((st.data.dmem.get? (pSig + BitVec.ofNat 64 t)).getD 0).toNat = _
    rw [hsigAt t (by omega), Option.getD_some]
    apply congrArg (BitVec.ofNat 64); apply congrArg UInt8.toNat
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < (slice sigB (24 + 20 * i) 20).length by omega)]
  have hcur12 : BytesAt st12.data.dmem (frm + 2272#64) (slice sigB (24 + 20 * i) 20) := by
    refine bytesAt_20_of_packs hvalL ?_ ?_ ?_
    · intro j hj
      rw [mem_of_hit hm12' (r := 0) (i := j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld1 0 (by decide), hld1 1 (by decide), hld1 2 (by decide), hld1 3 (by decide),
        hld1 4 (by decide), hld1 5 (by decide), hld1 6 (by decide), hld1 7 (by decide)]; rfl
    · intro j hj
      rw [show frm + 2272#64 + BitVec.ofNat 64 (8 + j) = pBuf + BitVec.ofNat 64 (8 + j) from rfl,
        mem_of_hit hm12' (r := 0) (i := 8 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld1 8 (by decide), hld1 9 (by decide), hld1 10 (by decide), hld1 11 (by decide),
        hld1 12 (by decide), hld1 13 (by decide), hld1 14 (by decide), hld1 15 (by decide)]; rfl
    · intro j hj
      rw [show frm + 2272#64 + BitVec.ofNat 64 (16 + j) = pBuf + BitVec.ofNat 64 (16 + j) from rfl,
        mem_of_hit hm12' (r := 0) (i := 16 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [Sym.eval, hld1 16 (by decide), hld1 17 (by decide), hld1 18 (by decide), hld1 19 (by decide)]; rfl
  -- Register values after b12
  have hldD : env12.load 2 0 1 = BitVec.ofNat 64 d := by
    rw [load1_eq env12 (r := 2) (off := 0) (a := pDig) (sz := 1) rfl]
    change BitVec.ofNat 64 ((st.data.dmem.get? (pDig + BitVec.ofNat 64 0)).getD 0).toNat = _
    rw [BitVec.add_zero, show pDig = frm + 472#64 + BitVec.ofNat 64 i by simp only [pDig, addr_add],
      hdig i (by omega), Option.getD_some]
    apply congrArg (BitVec.ofNat 64); apply congrArg UInt8.toNat
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (digits md).length by omega)]
  have hx19_12 : st12.data.regs.X19.toBitVec = BitVec.ofNat 64 d := by
    change (st12.data.regs.getXReg .X19).toBitVec = _; rw [hm12'.regs .X19 _ rfl]; exact hldD
  have hx20_12 : st12.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm12 hm12' rfl rfl)).trans hx20
  have hx21_12 : st12.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X21) hm12 hm12' rfl rfl)).trans hx21
  have hx24_12 : st12.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216) :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X24) hm12 hm12' rfl rfl)).trans hx24
  have hx25_12 : st12.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i) :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X25) hm12 hm12' rfl rfl)).trans hx25
  have hx26_12 : st12.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X26) hm12 hm12' rfl rfl)).trans hx26
  have hx27_12 : st12.data.regs.X27.toBitVec = frm + BitVec.ofNat 64 (472 + (i + 1)) := by
    change (st12.data.regs.getXReg .X27).toBitVec = _; rw [hm12'.regs .X27 _ rfl]
    change pDig + BitVec.ofInt 64 1 = _; simp only [pDig, show BitVec.ofInt 64 1 = 1#64 from rfl, addr_add]
    rw [show 472 + i + 1 = 472 + (i + 1) by omega]
  -- Evaluate branch condition `b.hi` (`!ult d 2 && !eq d 2`, i.e. `d == 3`)
  have hcond12 : ((!CmpOp.apply .ult .W64 (env12.load 2 0 1) 2#64) &&
      (!CmpOp.apply .eq .W64 (env12.load 2 0 1) 2#64)) = decide (d = 3) := by
    rw [hldD]; interval_cases d <;> decide
  simp only [PcOk, SBool.eval, Sym.eval] at hpc12'
  change st12.pc = if ((!CmpOp.apply .ult .W64 (env12.load 2 0 1) 2#64) &&
      (!CmpOp.apply .eq .W64 (env12.load 2 0 1) 2#64)) = true then _ else _ at hpc12'
  rw [hcond12] at hpc12'
  -- Dispatch on `d ∈ {0, 1, 2, 3}`
  by_cases hd3 : d = 3
  · -- 0 steps: straight to `b10`
    simp only [hd3, decide_true, ↓reduceIte] at hpc12'
    have hcurEnd : BytesAt st12.data.dmem (frm + 2272#64)
        (chain (slice pkB 0 20) e i d (3 - d) (slice sigB (24 + 20 * i) 20)) := by
      rw [hd3, show 3 - 3 = 0 by decide, chain_zero]; exact hcur12
    exact run_b10_b11 hp hmemcpy hpre hi (hpc12'.trans (hp.label VerifyBytes.label_4_at)) hsp12
      hx20_12 hx21_12 hx24_12 hx25_12 hx26_12 hx27_12 hfs12 hepoch12 hidx12 hdig12 hcurEnd hends12 hsame12_sb hke12
  · -- `d ∈ {0, 1, 2}`: execute step 1 (`b13..b18`)
    simp only [hd3, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc12'
    have hpc13 : st12.pc = Host.addrOf (k + VerifyBytes.b13Offset) := by
      rw [hpc12', Nat.add_assoc, VerifyBytes.b12_next]
    refine Eventually.bind (chain_step1_spec hp hmemset hupdate hfinalize hpre hi (by omega) hvalL
        hpc13 hsp12 hx19_12 hx20_12 hx24_12 hidx12 hcur12 hsame12_sb hke12) ?_
    rintro st1 ⟨hpc1, hsp1, hcal1, hx22_1, hx23_1, hx28_1, hx29_1, hcur1, hsame1_12, hke1⟩
    have hsame1_sb : SameOutside m0.dmem st1.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsame1_12 p (fun h => hp' (chainStepMod_in_sb hstk h)), hsame12_sb p hp']
    have hfs1 : FrameSaved m0 st1.data.dmem :=
      frameSaved_preserve hsame1_12 hfs12 (fun j hj => chainStepMod_disj_frm hstk (by omega))
        (fun j hj => chainStepMod_disj_frm hstk (by omega))
    have hepoch1 : BytesAt st1.data.dmem (frm + 452#64) (slice sigB 0 4).reverse :=
      bytesAt_preserve_range hsame1_12 hepoch12 fun j hj => by
        have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
        rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
    have hidx1 : BytesAt st1.data.dmem (frm + 468#64) (slice sigB 0 4) :=
      bytesAt_preserve_range hsame1_12 hidx12 fun j hj => by
        have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
    have hdig1 : BytesAt st1.data.dmem (frm + 472#64) (digits md) :=
      bytesAt_preserve_range hsame1_12 hdig12 fun j hj => by
        have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
    have hends1 : ∀ c < i, BytesAt st1.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * c))
        (chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
          (slice sigB (24 + 20 * c) 20)) := fun c hc =>
      bytesAt_preserve_range hsame1_12 (hends12 c hc) fun j hj => by
        have hj20 : j < 20 := by rw [length_chain _ _ _ _ _ _ (slice_len sigB (by omega))] at hj; exact hj
        rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
    have hx19_1 : st1.data.regs.X19.toBitVec = BitVec.ofNat 64 d := (congrArg UInt64.toBitVec (hcal1 .X19 (by simp))).trans hx19_12
    have hx20_1 : st1.data.regs.X20.toBitVec = m0.regs.X1.toBitVec := (congrArg UInt64.toBitVec (hcal1 .X20 (by simp))).trans hx20_12
    have hx21_1 : st1.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 := (congrArg UInt64.toBitVec (hcal1 .X21 (by simp))).trans hx21_12
    have hx24_1 : st1.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216) := (congrArg UInt64.toBitVec (hcal1 .X24 (by simp))).trans hx24_12
    have hx25_1 : st1.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i) := (congrArg UInt64.toBitVec (hcal1 .X25 (by simp))).trans hx25_12
    have hx26_1 : st1.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 := (congrArg UInt64.toBitVec (hcal1 .X26 (by simp))).trans hx26_12
    have hx27_1 : st1.data.regs.X27.toBitVec = frm + BitVec.ofNat 64 (472 + (i + 1)) := (congrArg UInt64.toBitVec (hcal1 .X27 (by simp))).trans hx27_12
    by_cases hd2 : d = 2
    · -- 1 step total: `b18` branched to `b10`
      simp only [show d + 1 = 3 by omega, ↓reduceIte] at hpc1
      have hcurEnd : BytesAt st1.data.dmem (frm + 2272#64)
          (chain (slice pkB 0 20) e i d (3 - d) (slice sigB (24 + 20 * i) 20)) := by
        rw [hd2, show 3 - 2 = 1 by decide, chain_step, chain_zero]; rw [hd2] at hcur1; exact hcur1
      exact run_b10_b11 hp hmemcpy hpre hi hpc1 hsp1
        hx20_1 hx21_1 hx24_1 hx25_1 hx26_1 hx27_1 hfs1 hepoch1 hidx1 hdig1 hcurEnd hends1 hsame1_sb hke1
    · -- `d ∈ {0, 1}`: execute step 2 (`b19..b24`)
      simp only [show ¬ d + 1 = 3 by omega, ↓reduceIte] at hpc1
      refine Eventually.bind (chain_step2_spec hp hmemset hupdate hfinalize hpre hi (by omega) (length_th _ _ _)
          hpc1 hsp1 hx19_1 hx20_1 hx22_1 hx23_1 hx24_1 hx28_1 hx29_1 hidx1 hcur1 hsame1_sb hke1) ?_
      rintro st2 ⟨hpc2, hsp2, hcal2, hx19_2, hcur2, hsame2_1, hke2⟩
      have hsame2_sb : SameOutside m0.dmem st2.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
        rw [hsame2_1 p (fun h => hp' (chainStepMod_in_sb hstk h)), hsame1_sb p hp']
      have hfs2 : FrameSaved m0 st2.data.dmem :=
        frameSaved_preserve hsame2_1 hfs1 (fun j hj => chainStepMod_disj_frm hstk (by omega))
          (fun j hj => chainStepMod_disj_frm hstk (by omega))
      have hepoch2 : BytesAt st2.data.dmem (frm + 452#64) (slice sigB 0 4).reverse :=
        bytesAt_preserve_range hsame2_1 hepoch1 fun j hj => by
          have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
          rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
      have hidx2 : BytesAt st2.data.dmem (frm + 468#64) (slice sigB 0 4) :=
        bytesAt_preserve_range hsame2_1 hidx1 fun j hj => by
          have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
      have hdig2 : BytesAt st2.data.dmem (frm + 472#64) (digits md) :=
        bytesAt_preserve_range hsame2_1 hdig1 fun j hj => by
          have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
      have hends2 : ∀ c < i, BytesAt st2.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * c))
          (chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
            (slice sigB (24 + 20 * c) 20)) := fun c hc =>
        bytesAt_preserve_range hsame2_1 (hends1 c hc) fun j hj => by
          have hj20 : j < 20 := by rw [length_chain _ _ _ _ _ _ (slice_len sigB (by omega))] at hj; exact hj
          rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
      have hx20_2 : st2.data.regs.X20.toBitVec = m0.regs.X1.toBitVec := (congrArg UInt64.toBitVec (hcal2 .X20 (by simp))).trans hx20_1
      have hx21_2 : st2.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 := (congrArg UInt64.toBitVec (hcal2 .X21 (by simp))).trans hx21_1
      have hx22_2 : ∀ j < 2, byteOf st2.data.regs.X22.toBitVec j = (slice sigB 0 4).getD (2 + j) 0 := fun j hj => by
        change byteOf (st2.data.regs.getXReg .X22).toBitVec j = _
        rw [congrArg UInt64.toBitVec (hcal2 .X22 (by simp))]; exact hx22_1 j hj
      have hx24_2 : st2.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216) := (congrArg UInt64.toBitVec (hcal2 .X24 (by simp))).trans hx24_1
      have hx25_2 : st2.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i) := (congrArg UInt64.toBitVec (hcal2 .X25 (by simp))).trans hx25_1
      have hx26_2 : st2.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 := (congrArg UInt64.toBitVec (hcal2 .X26 (by simp))).trans hx26_1
      have hx27_2 : st2.data.regs.X27.toBitVec = frm + BitVec.ofNat 64 (472 + (i + 1)) := (congrArg UInt64.toBitVec (hcal2 .X27 (by simp))).trans hx27_1
      have hx29_2 : ∀ j < 2, byteOf st2.data.regs.X29.toBitVec j = (be32 i.toUInt32).getD (2 + j) 0 := fun j hj => by
        change byteOf (st2.data.regs.getXReg .X29).toBitVec j = _
        rw [congrArg UInt64.toBitVec (hcal2 .X29 (by simp))]; exact hx29_1 j hj
      by_cases hd1 : d = 1
      · -- 2 steps total: `b24` branched to `b10`
        simp only [show d + 2 = 3 by omega, ↓reduceIte] at hpc2
        have hcurEnd : BytesAt st2.data.dmem (frm + 2272#64)
            (chain (slice pkB 0 20) e i d (3 - d) (slice sigB (24 + 20 * i) 20)) := by
          rw [hd1, show 3 - 1 = 2 by decide, chain_step, chain_step, chain_zero]
          rw [hd1] at hcur2; exact hcur2
        exact run_b10_b11 hp hmemcpy hpre hi hpc2 hsp2
          hx20_2 hx21_2 hx24_2 hx25_2 hx26_2 hx27_2 hfs2 hepoch2 hidx2 hdig2 hcurEnd hends2 hsame2_sb hke2
      · -- `d = 0`: execute step 3 (`b25..b30`) -> `b10`
        have hd0 : d = 0 := by omega
        simp only [show ¬ d + 2 = 3 by omega, ↓reduceIte] at hpc2
        have hx19_2' : st2.data.regs.X19.toBitVec = 2#64 := by rw [hx19_2, hd0]
        refine Eventually.bind (chain_step3_spec hp hmemset hupdate hfinalize hpre hi (length_th _ _ _)
            hpc2 hsp2 hx19_2' hx20_2 hx22_2 hx24_2 hx29_2 hidx2 hcur2 hsame2_sb hke2) ?_
        rintro st3 ⟨hpc3, hsp3, hcal3, hcur3, hsame3_2, hke3⟩
        have hsame3_sb : SameOutside m0.dmem st3.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
          rw [hsame3_2 p (fun h => hp' (chainStepMod_in_sb hstk h)), hsame2_sb p hp']
        have hfs3 : FrameSaved m0 st3.data.dmem :=
          frameSaved_preserve hsame3_2 hfs2 (fun j hj => chainStepMod_disj_frm hstk (by omega))
            (fun j hj => chainStepMod_disj_frm hstk (by omega))
        have hepoch3 : BytesAt st3.data.dmem (frm + 452#64) (slice sigB 0 4).reverse :=
          bytesAt_preserve_range hsame3_2 hepoch2 fun j hj => by
            have hj4 : j < 4 := by simp [hs4L] at hj; exact hj
            rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
        have hidx3 : BytesAt st3.data.dmem (frm + 468#64) (slice sigB 0 4) :=
          bytesAt_preserve_range hsame3_2 hidx2 fun j hj => by
            have hj4 : j < 4 := hs4L ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
        have hdig3 : BytesAt st3.data.dmem (frm + 472#64) (digits md) :=
          bytesAt_preserve_range hsame3_2 hdig2 fun j hj => by
            have hj80 : j < 80 := hdL ▸ hj; rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
        have hends3 : ∀ c < i, BytesAt st3.data.dmem (frm + BitVec.ofNat 64 (672 + 20 * c))
            (chain (slice pkB 0 20) e c ((digits md).getD c 0).toNat (3 - ((digits md).getD c 0).toNat)
              (slice sigB (24 + 20 * c) 20)) := fun c hc =>
          bytesAt_preserve_range hsame3_2 (hends2 c hc) fun j hj => by
            have hj20 : j < 20 := by rw [length_chain _ _ _ _ _ _ (slice_len sigB (by omega))] at hj; exact hj
            rw [addr_add]; exact chainStepMod_disj_frm hstk (by omega)
        have hx20_3 : st3.data.regs.X20.toBitVec = m0.regs.X1.toBitVec := (congrArg UInt64.toBitVec (hcal3 .X20 (by simp))).trans hx20_2
        have hx21_3 : st3.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 := (congrArg UInt64.toBitVec (hcal3 .X21 (by simp))).trans hx21_2
        have hx24_3 : st3.data.regs.X24.toBitVec = BitVec.ofNat 64 (i * 16777216) := (congrArg UInt64.toBitVec (hcal3 .X24 (by simp))).trans hx24_2
        have hx25_3 : st3.data.regs.X25.toBitVec = BitVec.ofNat 64 (20 * i) := (congrArg UInt64.toBitVec (hcal3 .X25 (by simp))).trans hx25_2
        have hx26_3 : st3.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64 := (congrArg UInt64.toBitVec (hcal3 .X26 (by simp))).trans hx26_2
        have hx27_3 : st3.data.regs.X27.toBitVec = frm + BitVec.ofNat 64 (472 + (i + 1)) := (congrArg UInt64.toBitVec (hcal3 .X27 (by simp))).trans hx27_2
        have hcurEnd : BytesAt st3.data.dmem (frm + 2272#64)
            (chain (slice pkB 0 20) e i d (3 - d) (slice sigB (24 + 20 * i) 20)) := by
          rw [hd0, show 3 - 0 = 3 by decide, chain_step, chain_step, chain_step, chain_zero]
          rw [hd0] at hcur3; exact hcur3
        exact run_b10_b11 hp hmemcpy hpre hi hpc3 hsp3
          hx20_3 hx21_3 hx24_3 hx25_3 hx26_3 hx27_3 hfs3 hepoch3 hidx3 hdig3 hcurEnd hends3 hsame3_sb hke3

/-- Stage 4: all 80 WOTS+ chains (`b12` -> `b31`, `.LVerifyBytes_9`). -/
theorem stage4_chains_spec (hp : Placed VerifyBytes.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hupdate : ∀ a, Spec (Labels.label Update.entryLabel) (Update.UpdatePre a) (Update.UpdatePost a))
    (hfinalize : ∀ a, Spec (Labels.label Finalize.entryLabel) (Finalize.FinalizePre a) (Finalize.FinalizePost a))
    {pkB msgB sigB md : List UInt8} {m0 : MachineData} {st0 : MachineState}
    (hpre : VerifyBytesPre pkB msgB sigB m0)
    (hpc : st0.pc = Host.addrOf (k + VerifyBytes.b12Offset))
    (hsp : st0.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hx20 : st0.data.regs.X20.toBitVec = m0.regs.X1.toBitVec)
    (hx21 : st0.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64)
    (hx24 : st0.data.regs.X24.toBitVec = 0#64)
    (hx25 : st0.data.regs.X25.toBitVec = 0#64)
    (hx26 : st0.data.regs.X26.toBitVec = m0.regs.X3.toBitVec + 24#64)
    (hx27 : st0.data.regs.X27.toBitVec = stackBelow m0 vbFrameSize + 472#64)
    (hfs : FrameSaved m0 st0.data.dmem)
    (hepoch : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 452#64) (slice sigB 0 4).reverse)
    (hidx : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4))
    (hdig : BytesAt st0.data.dmem (stackBelow m0 vbFrameSize + 472#64) (digits md))
    (hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack))
    (hke0 : Kept m0.dmem st0.data.dmem) :
    let frm := stackBelow m0 vbFrameSize
    let sb := stackBelow m0 verifyBytesStack
    let e := u32Of (slice sigB 0 4).reverse
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + VerifyBytes.b31Offset) ∧
      st'.data.regs.SP.toBitVec = frm ∧
      st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
      st'.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
      FrameSaved m0 st'.data.dmem ∧
      BytesAt st'.data.dmem (frm + 452#64) (slice sigB 0 4).reverse ∧
      BytesAt st'.data.dmem (frm + 468#64) (slice sigB 0 4) ∧
      BytesAt st'.data.dmem (frm + 672#64)
        (chainEnds (slice pkB 0 20) e (digits md) (Signature.fromBytes sigB).chainValues).flatten ∧
      SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) ∧
      Kept m0.dmem st'.data.dmem) st0 := by
  have hloop : ∀ (rem i : Nat) (st : MachineState), rem + i = 80 → 0 < rem →
      ChainOuterInv (k := k) pkB sigB md m0 i st →
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + VerifyBytes.b31Offset) ∧
        st'.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize ∧
        st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
        st'.data.regs.X21.toBitVec = m0.regs.X3.toBitVec + 1624#64 ∧
        FrameSaved m0 st'.data.dmem ∧
        BytesAt st'.data.dmem (stackBelow m0 vbFrameSize + 452#64) (slice sigB 0 4).reverse ∧
        BytesAt st'.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4) ∧
        BytesAt st'.data.dmem (stackBelow m0 vbFrameSize + 672#64)
          (chainEnds (slice pkB 0 20) (u32Of (slice sigB 0 4).reverse) (digits md) (Signature.fromBytes sigB).chainValues).flatten ∧
        SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack) ∧
        Kept m0.dmem st'.data.dmem) st := by
    intro rem; induction rem with
    | zero => intro _ _ _ hpos; omega
    | succ r ih =>
      intro i st hsum _ hinv
      refine Eventually.bind (chain_iter_spec hp hmemset hmemcpy hupdate hfinalize hpre hinv) ?_
      intro st' hpost
      cases r with
      | zero =>
        simp only [show i + 1 = 80 by omega, ↓reduceIte] at hpost
        exact .done _ hpost
      | succ r' =>
        simp only [show ¬ i + 1 = 80 by omega, ↓reduceIte] at hpost
        exact ih (i + 1) st' (by omega) (by omega) hpost
  exact hloop 80 0 st0 rfl (by decide)
    ⟨hpc, by decide, hsp, hx20, hx21, hx24, hx25, hx26, hx27, hfs, hepoch, hidx, hdig,
      fun _ hc => by omega, hsame0, hke0⟩

end

end EthXmss.Proofs.Arm.VerifyBytes

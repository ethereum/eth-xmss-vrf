module

public import EthXmss.Proofs.Arm.VerifyBytes.Blocks
public import EthXmss.Proofs.Arm.Hash
public import EthXmss.Proofs.Common.XmssModel

/-!
# Shared frame definitions, byte-packing helpers, and epilogues for AArch64 `verify_bytes`
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym
open EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize EthXmss.Proofs.Arm.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `verify_bytes`:
96 saved regs + 2672 local + 640 `hash` = 3408 bytes. -/
abbrev verifyBytesStack : Nat := 3408

/-- Local frame size of `verify_bytes` below entry SP (96 saved + 2672 local). -/
abbrev vbFrameSize : Nat := 2768

/-- Address of the 20-byte `FRAME` constant in `.rodata`. -/
def xmssFrameAddr [Labels] : BitVec 64 := (Labels.label data0Label).toBitVec

/-- Precondition for AArch64 `verify_bytes(out, pk, msg, sig)`. -/
def VerifyBytesPre [Labels] (pkB msgB sigB : List UInt8) (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  let pk  := m.regs.X1.toBitVec
  let msg := m.regs.X2.toBitVec
  let sig := m.regs.X3.toBitVec
  let sb  := stackBelow m verifyBytesStack
  pkB.length = 40 ∧ msgB.length = 40 ∧ sigB.length = 2264 ∧
  StackOk m verifyBytesStack ∧
  (BytesAt m.dmem xmssRcAddr rcBytes ∧ NoWrap xmssRcAddr 192 ∧
    Apart xmssRcAddr 192 sb verifyBytesStack ∧ Apart xmssRcAddr 192 out 8) ∧
  (BytesAt m.dmem xmssFrameAddr EthXmss.Model.Xmss.frame ∧ NoWrap xmssFrameAddr 20 ∧
    Apart xmssFrameAddr 20 sb verifyBytesStack ∧ Apart xmssFrameAddr 20 out 8) ∧
  Mapped m.dmem out 8 ∧ NoWrap out 8 ∧
  Apart out 8 sb verifyBytesStack ∧
  BytesAt m.dmem pk pkB ∧ NoWrap pk 40 ∧
  Apart pk 40 sb verifyBytesStack ∧ Apart pk 40 out 8 ∧
  BytesAt m.dmem msg msgB ∧ NoWrap msg 40 ∧
  Apart msg 40 sb verifyBytesStack ∧ Apart msg 40 out 8 ∧
  BytesAt m.dmem sig sigB ∧ NoWrap sig 2264 ∧
  Apart sig 2264 sb verifyBytesStack ∧ Apart sig 2264 out 8

/-- Postcondition for AArch64 `verify_bytes(out, pk, msg, sig)`. -/
def VerifyBytesPost (pkB msgB sigB : List UInt8) (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec
  m'.dmem.get? out = some (if xmssVerifyBytes pkB msgB sigB then 0xff else 6) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 8 p ∨ InRange (stackBelow m verifyBytesStack) verifyBytesStack p) ∧
  Saved m m'

/-- The 12 saved callee-saved/link registers (`X19..X30`) and `out` pointer in `verify_bytes`'s frame. -/
def FrameSaved (m0 : MachineData) (d : DataMem) : Prop :=
  let frm := stackBelow m0 vbFrameSize
  WordAt d (frm + 2672#64) m0.regs.X29.toBitVec ∧
  WordAt d (frm + 2680#64) m0.regs.X30.toBitVec ∧
  WordAt d (frm + 2688#64) m0.regs.X28.toBitVec ∧
  WordAt d (frm + 2696#64) m0.regs.X27.toBitVec ∧
  WordAt d (frm + 2704#64) m0.regs.X26.toBitVec ∧
  WordAt d (frm + 2712#64) m0.regs.X25.toBitVec ∧
  WordAt d (frm + 2720#64) m0.regs.X24.toBitVec ∧
  WordAt d (frm + 2728#64) m0.regs.X23.toBitVec ∧
  WordAt d (frm + 2736#64) m0.regs.X22.toBitVec ∧
  WordAt d (frm + 2744#64) m0.regs.X21.toBitVec ∧
  WordAt d (frm + 2752#64) m0.regs.X20.toBitVec ∧
  WordAt d (frm + 2760#64) m0.regs.X19.toBitVec ∧
  WordAt d (frm + 456#64) m0.regs.X0.toBitVec

end

public section

/-- Frame arithmetic facts derived from `StackOk m0 verifyBytesStack`. -/
theorem frame_arith {m0 : MachineData} (hstk : StackOk m0 verifyBytesStack) :
    let sb := stackBelow m0 verifyBytesStack
    let frm := stackBelow m0 vbFrameSize
    m0.regs.SP.toNat % 16 = 0 ∧
    3408 ≤ m0.regs.SP.toNat ∧
    m0.regs.SP.toNat < 2 ^ 64 ∧
    sb.toNat = m0.regs.SP.toNat - 3408 ∧
    frm.toNat = m0.regs.SP.toNat - 2768 ∧
    frm.toNat % 16 = 0 ∧
    NoWrap sb 3408 ∧ NoWrap frm 2768 ∧
    m0.regs.SP.toBitVec = frm + 2768#64 := by
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp3408 : 3408 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : (stackBelow m0 verifyBytesStack).toNat = m0.regs.SP.toNat - 3408 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 3408)
      (by simpa [UInt64.toNat_toBitVec] using hsp3408)
    simpa [stackBelow, verifyBytesStack, UInt64.toNat_toBitVec] using this
  have hfrmN : (stackBelow m0 vbFrameSize).toNat = m0.regs.SP.toNat - 2768 := by
    have h2768 : 2768 ≤ m0.regs.SP.toNat := by omega
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 2768)
      (by simpa [UInt64.toNat_toBitVec] using h2768)
    simpa [stackBelow, vbFrameSize, UInt64.toNat_toBitVec] using this
  refine ⟨hspAl, hsp3408, hspLt, hsbN, hfrmN, by omega,
    by unfold NoWrap; omega, by unfold NoWrap; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [add_toNat (by omega)]; simp [hfrmN, UInt64.toNat_toBitVec]; omega

/-- `Mapped` of the full 2768-byte frame from `StackOk m0 verifyBytesStack` and `Kept`. -/
theorem mapped_frm {m0 : MachineData} {d : DataMem}
    (hstk : StackOk m0 verifyBytesStack) (hke : Kept m0.dmem d) :
    Mapped d (stackBelow m0 vbFrameSize) 2768 := fun j hj => by
  obtain ⟨_, _, _, hsbN, hfrmN, _, _, _, _⟩ := frame_arith hstk
  have h := hstk.2.2 (640 + j) (by show 640 + j < 3408; omega)
  have heq : m0.regs.SP.toBitVec - BitVec.ofNat 64 verifyBytesStack + BitVec.ofNat 64 (640 + j) =
      stackBelow m0 vbFrameSize + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    change (stackBelow m0 verifyBytesStack + BitVec.ofNat 64 (640 + j)).toNat =
      (stackBelow m0 vbFrameSize + BitVec.ofNat 64 j).toNat
    rw [add_toNat (by omega), add_toNat (by omega)]; omega
  rw [heq] at h
  exact hke _ h

/-- `StackOk` for a sub-call with `SP = stackBelow m0 vbFrameSize` and budget `k ≤ 640`. -/
theorem stackOk_at_frm {m0 st : MachineData} {k : Nat} (hk : k ≤ 640)
    (hstk : StackOk m0 verifyBytesStack) (hke : Kept m0.dmem st.dmem)
    (hsp : st.regs.SP.toBitVec = stackBelow m0 vbFrameSize) :
    StackOk st k := by
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, _, _, _⟩ := frame_arith hstk
  have hspN : st.regs.SP.toNat = m0.regs.SP.toNat - 2768 := by
    have := congrArg BitVec.toNat hsp; simpa [UInt64.toNat_toBitVec, hfrmN] using this
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have h := hstk.2.2 (640 - k + j) (by show 640 - k + j < 3408; omega)
  have hsub : (stackBelow st k).toNat = m0.regs.SP.toNat - 2768 - k := by
    have := sub_toNat (a := st.regs.SP.toBitVec) (n := k) (by simpa [UInt64.toNat_toBitVec] using (show k ≤ st.regs.SP.toNat by omega))
    simpa [stackBelow, UInt64.toNat_toBitVec, hspN] using this
  have heq : m0.regs.SP.toBitVec - BitVec.ofNat 64 verifyBytesStack + BitVec.ofNat 64 (640 - k + j) =
      st.regs.SP.toBitVec - BitVec.ofNat 64 k + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    change (stackBelow m0 verifyBytesStack + BitVec.ofNat 64 (640 - k + j)).toNat =
      (stackBelow st k + BitVec.ofNat 64 j).toNat
    rw [add_toNat (by omega), add_toNat (by omega)]; omega
  rw [heq] at h
  exact hke _ h

/-- Preserve `WordAt` across a `SameOutside` proof when `[o, o+8)` avoids the modified predicate. -/
theorem wordAt_preserve {d d' : DataMem} {base v : BitVec 64} {o : Nat} {P : BitVec 64 → Prop}
    (hsame : SameOutside d d' P) (hw : WordAt d (base + BitVec.ofNat 64 o) v)
    (hP : ∀ j < 8, ¬ P (base + BitVec.ofNat 64 (o + j))) :
    WordAt d' (base + BitVec.ofNat 64 o) v := by
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  rw [addr_add, hsame _ (hP j hj), ← addr_add]
  exact hw j (by simp [hj])

/-- Preserve `FrameSaved` across a `SameOutside` proof avoiding `[frm+2672, frm+2768)` and `[frm+456, frm+464)`. -/
theorem frameSaved_preserve {m0 : MachineData} {d d' : DataMem} {P : BitVec 64 → Prop}
    (hsame : SameOutside d d' P) (hfs : FrameSaved m0 d)
    (hTop : ∀ j < 96, ¬ P (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (2672 + j)))
    (hOut : ∀ j < 8, ¬ P (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (456 + j))) :
    FrameSaved m0 d' := by
  obtain ⟨w29, w30, w28, w27, w26, w25, w24, w23, w22, w21, w20, w19, wOut⟩ := hfs
  have hp : ∀ {o : Nat} {v : BitVec 64}, 2672 ≤ o → o + 8 ≤ 2768 →
      WordAt d (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) v →
      WordAt d' (stackBelow m0 vbFrameSize + BitVec.ofNat 64 o) v := fun {o v} h1 h2 hw =>
    wordAt_preserve hsame hw fun j hj => by
      have h := hTop (o - 2672 + j) (by omega)
      rwa [show 2672 + (o - 2672 + j) = o + j by omega] at h
  exact ⟨hp (by decide) (by decide) w29, hp (by decide) (by decide) w30,
    hp (by decide) (by decide) w28, hp (by decide) (by decide) w27,
    hp (by decide) (by decide) w26, hp (by decide) (by decide) w25,
    hp (by decide) (by decide) w24, hp (by decide) (by decide) w23,
    hp (by decide) (by decide) w22, hp (by decide) (by decide) w21,
    hp (by decide) (by decide) w20, hp (by decide) (by decide) w19,
    wordAt_preserve hsame wOut hOut⟩

/-- `EthXmss.Model.Arm.bytesOf` of a `BytesAt` buffer equals the byte list. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : EthXmss.Model.Arm.bytesOf d a bs.length = bs :=
  ext_getD (by simp [EthXmss.Model.Arm.bytesOf]) fun i hi => by
    have hi' : i < bs.length := by simpa [EthXmss.Model.Arm.bytesOf] using hi
    simp only [EthXmss.Model.Arm.bytesOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi', Option.map_some, h i hi', Option.getD_some,
      List.getElem?_eq_getElem hi']

/-- `x.take 64 = x` for 64-bit vectors. -/
theorem take64_eq (x : BitVec 64) : x.take 64 = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.take]

/-- `BinOp.apply .add .W64 x y = x + y`. -/
theorem add_w64_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext, RegWidth.bits, MemWidth.bits, take64_eq]

/-- Fast `findWrite` step when the head write covers `(r, i)` at byte offset `t`. -/
theorem findWrite_cons_eq {r i t : Nat} {w : Write} {ws : List Write}
    (h : w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n ∧ i - w.off = t) :
    findWrite r i (w :: ws) = some (w.v, t) := by
  simp [findWrite, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Fast `findWrite` step when the head write misses `(r, i)`. -/
theorem findWrite_cons_ne {r i : Nat} {w : Write} {ws : List Write}
    (h : w.r ≠ r ∨ i < w.off ∨ w.off + w.n ≤ i) :
    findWrite r i (w :: ws) = findWrite r i ws := by
  conv_lhs => unfold findWrite
  split_ifs with hc
  · omega
  · rfl

/-- Solve `findWrite r i S.mem = some (?v, t)` in `O(S.mem.length)` time. -/
macro "solve_fw_hit" : tactic =>
  `(tactic| (
    dsimp only
    try simp (discharger := (dsimp only; omega)) only [findWrite_cons_ne]
    exact findWrite_cons_eq (by dsimp only; omega)))

/-- Solve `findWrite r i S.mem = none` in `O(S.mem.length)` time. -/
macro "solve_fw_miss" : tactic =>
  `(tactic| (
    dsimp only
    try simp (discharger := (dsimp only; omega)) only [findWrite_cons_ne]
    rfl))

/-- Fast `memByte` reduction from an explicit `findWrite` hit. -/
theorem memByte_of_findWrite [Labels] {env : Env} {ws : List Write} {r : Nat} {b : BitVec 64} {i t : Nat} {v : Sym}
    (h : findWrite r i ws = some (v, t)) :
    memByte env ws r b i = some (byteOf (v.eval env) t) := by
  simp only [memByte, h]

/-- Fast `memByte` reduction when `findWrite` misses all writes. -/
theorem memByte_of_findWrite_none [Labels] {env : Env} {ws : List Write} {r : Nat} {b : BitVec 64} {i : Nat}
    (h : findWrite r i ws = none) :
    memByte env ws r b i = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  simp only [memByte, h]

/-- Read a byte directly from a `Match` when `findWrite` hits a symbolic write. -/
theorem mem_of_hit [Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {sz i t : Nat} {v : Sym}
    (hr : env.regions[r]? = some (b, sz)) (hi : i < sz)
    (hfw : findWrite r i S.mem = some (v, t)) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf (v.eval env) t) := by
  rw [hm.mem r b sz hr i hi, memByte_of_findWrite hfw]

/-- Read a byte directly from a `Match` when `findWrite` misses all writes. -/
theorem mem_of_miss [Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {sz i : Nat}
    (hr : env.regions[r]? = some (b, sz)) (hi : i < sz)
    (hfw : findWrite r i S.mem = none) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  rw [hm.mem r b sz hr i hi, memByte_of_findWrite_none hfw]

/-- Reading 1 byte via `Env.load`. -/
theorem load1_eq (env : Env) {r off : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat := by
  simp [Env.load, Env.base, hr, Int.ofBytes]

/-- Reading 4 bytes via `Env.load` from a `BytesAt` buffer. -/
theorem load4_of_bytesAt {env : Env} {r off : Nat} {a : BitVec 64} {sz : Nat} {bs : List UInt8}
    (hr : env.regions[r]? = some (a, sz))
    (hb : ∀ j < 4, env.mem0.get? (a + BitVec.ofNat 64 (off + j)) = some (bs.getD j 0)) :
    env.load r off 4 =
      BitVec.ofInt 64 (Int.ofBytes ((List.range 4).map fun j => bs.getD j 0)) := by
  unfold Env.load; simp only [Env.base, hr, Option.map_some, Option.getD_some]
  apply congrArg (BitVec.ofInt 64); apply congrArg Int.ofBytes
  apply List.map_congr_left; intro j hj
  rw [List.mem_range] at hj; rw [hb j hj]; rfl

/-- Byte extraction from AArch64's 4-byte `ldrb`/`lsl`/`orr` pack (`ubfm 16 15` = `lsl #16` in W32). -/
@[expose] def pack4 (b0 b1 b2 b3 : UInt8) : BitVec 64 :=
  BinOp.apply .orr .W32
    (BinOp.apply .orr .W32
      (UnOp.apply (.ubfm 16 15) .W32 (BitVec.ofNat 64 b2.toNat))
      (UnOp.apply (.shift .LSL 24) .W32 (BitVec.ofNat 64 b3.toNat)))
    (BinOp.apply .orr .W32 (BitVec.ofNat 64 b0.toNat)
      (UnOp.apply (.shift .LSL 8) .W32 (BitVec.ofNat 64 b1.toNat)))

/-- Byte extraction from AArch64's 8-byte `ldrb`/`lsl`/`orr` pack (`ubfm 48 47` = `lsl #16` in W64). -/
@[expose] def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BinOp.apply .orr .W64
    (BinOp.apply .orr .W64
      (BinOp.apply .orr .W64
        (UnOp.apply (.ubfm 48 47) .W64 (BitVec.ofNat 64 b2.toNat))
        (UnOp.apply (.shift .LSL 24) .W64 (BitVec.ofNat 64 b3.toNat)))
      (BinOp.apply .orr .W64 (BitVec.ofNat 64 b0.toNat)
        (UnOp.apply (.shift .LSL 8) .W64 (BitVec.ofNat 64 b1.toNat))))
    (UnOp.apply (.shift .LSL 32) .W64 (pack4 b4 b5 b6 b7))

private theorem nat_lor_shift {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
  have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + (if i < k then b * 2 ^ (k - i) else b / 2 ^ (i - k)) := by
    by_cases h : i < k
    · simp only [h, ↓reduceIte]
      rw [show 2 ^ k = 2 ^ (k - i) * 2 ^ i by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
        ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    · simp only [h, ↓reduceIte]
      have hle : 2 ^ k ≤ 2 ^ k * 2 ^ (i - k) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      rw [show 2 ^ i = 2 ^ k * 2 ^ (i - k) by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)],
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add, Nat.div_eq_of_lt (lt_of_lt_of_le ha hle), Nat.zero_add]
  by_cases h : i < k
  · have h1 : ¬ k ≤ i := by omega
    simp only [h1, decide_false, Bool.false_and, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq]
    rw [hdiv]; simp only [h, ↓reduceIte]
    rw [show 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) by
      rw [← Nat.pow_succ', show (k - i - 1).succ = k - i by omega],
      show b * (2 * 2 ^ (k - i - 1)) = 2 * (b * 2 ^ (k - i - 1)) by ring, Nat.add_mul_mod_self_left]
  · have hge : k ≤ i := Nat.le_of_not_lt h
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))
    simp only [ha0, Bool.false_or, hge, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    rw [hdiv]; simp only [h, ↓reduceIte]
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge)), Nat.zero_add]

private theorem ubfm16_byte (b : UInt8) :
    UnOp.apply (.ubfm 16 15) .W32 (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (b.toNat * 65536) := by
  revert b; decide

private theorem ubfm48_byte (b : UInt8) :
    UnOp.apply (.ubfm 48 47) .W64 (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (b.toNat * 65536) := by
  revert b; decide

private theorem toNat_take_eq {w : Nat} (x : BitVec 64) : (x.take w).toNat = x.toNat % 2 ^ w := by
  simp [BitVec.take]

private theorem toNat_zeroExtend_eq {w : Nat} (x : BitVec w) : (x.zeroExtend 64).toNat = x.toNat % 2 ^ 64 := by
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem shl_w32_byte (b : UInt8) (s : Nat) (hs : s ≤ 24) :
    UnOp.apply (.shift .LSL s) .W32 (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (b.toNat * 2 ^ s) := by
  have hb := b.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hs
  have hmul : b.toNat * 2 ^ s < 2 ^ 32 := by
    have : 256 * 2 ^ 24 = 2 ^ 32 := by decide
    nlinarith
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, shiftW, low, ext, toNat_zeroExtend_eq, BitVec.toNat_shiftLeft,
    toNat_take_eq, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt hmul,
    Nat.mod_eq_of_lt (show b.toNat * 2 ^ s < 2 ^ 64 by omega)]

private theorem shl_w64_byte (b : UInt8) (s : Nat) (hs : s ≤ 56) :
    UnOp.apply (.shift .LSL s) .W64 (BitVec.ofNat 64 b.toNat) = BitVec.ofNat 64 (b.toNat * 2 ^ s) := by
  have hb := b.toNat_lt
  have hpow : 2 ^ s ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) hs
  have hmul : b.toNat * 2 ^ s < 2 ^ 64 := by
    have : 256 * 2 ^ 56 = 2 ^ 64 := by decide
    nlinarith
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, shiftW, low, ext, BitVec.toNat_shiftLeft, toNat_take_eq, BitVec.toNat_ofNat,
    RegWidth.bits, MemWidth.bits, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hmul]

private theorem orr_w32_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BinOp.apply .orr .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, toNat_zeroExtend_eq, BitVec.toNat_or, toNat_take_eq,
    BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits]
  have hlor : a ||| b < 2 ^ 32 := Nat.or_lt_two_pow ha hb
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show (a ||| b) < 2 ^ 64 by omega)]

private theorem orr_w64_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .orr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_or, toNat_take_eq, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits]
  have hlor : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hlor]

private theorem pack4_eq_ofNat (b0 b1 b2 b3 : UInt8) :
    pack4 b0 b1 b2 b3 =
      BitVec.ofNat 64 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  unfold pack4
  rw [ubfm16_byte, shl_w32_byte b3 24 (by decide), shl_w32_byte b1 8 (by decide),
    orr_w32_ofNat (by omega) (by omega), orr_w32_ofNat (by omega) (by omega)]
  have hhi : b2.toNat * 65536 ||| b3.toNat * 2 ^ 24 = b2.toNat * 65536 + b3.toNat * 16777216 := by
    have := nat_lor_shift (a := b2.toNat * 65536) (b := b3.toNat) (k := 24) (by omega)
    simpa using this
  have hlo : b0.toNat ||| b1.toNat * 2 ^ 8 = b0.toNat + b1.toNat * 256 := by
    have := nat_lor_shift (a := b0.toNat) (b := b1.toNat) (k := 8) (by omega)
    simpa using this
  rw [hhi, hlo, orr_w32_ofNat (by omega) (by omega), Nat.or_comm]
  have hcomb : (b0.toNat + b1.toNat * 256) ||| (b2.toNat + b3.toNat * 256) * 2 ^ 16 =
      (b0.toNat + b1.toNat * 256) + (b2.toNat + b3.toNat * 256) * 2 ^ 16 :=
    nat_lor_shift (by omega)
  rw [show b2.toNat * 65536 + b3.toNat * 16777216 = (b2.toNat + b3.toNat * 256) * 2 ^ 16 by omega,
    hcomb]
  congr 1; omega

private theorem pack8_eq_ofNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      BitVec.ofNat 64 (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
        (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 2 ^ 32) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  unfold pack8
  rw [ubfm48_byte, shl_w64_byte b3 24 (by decide), shl_w64_byte b1 8 (by decide),
    pack4_eq_ofNat]
  rw [orr_w64_ofNat (by omega) (by omega), orr_w64_ofNat (by omega) (by omega)]
  have hhi : b2.toNat * 65536 ||| b3.toNat * 2 ^ 24 = b2.toNat * 65536 + b3.toNat * 16777216 := by
    have := nat_lor_shift (a := b2.toNat * 65536) (b := b3.toNat) (k := 24) (by omega)
    simpa using this
  have hlo : b0.toNat ||| b1.toNat * 2 ^ 8 = b0.toNat + b1.toNat * 256 := by
    have := nat_lor_shift (a := b0.toNat) (b := b1.toNat) (k := 8) (by omega)
    simpa using this
  rw [hhi, hlo, orr_w64_ofNat (by omega) (by omega), Nat.or_comm]
  have hcomb : (b0.toNat + b1.toNat * 256) ||| (b2.toNat + b3.toNat * 256) * 2 ^ 16 =
      (b0.toNat + b1.toNat * 256) + (b2.toNat + b3.toNat * 256) * 2 ^ 16 :=
    nat_lor_shift (by omega)
  rw [show b2.toNat * 65536 + b3.toNat * 16777216 = (b2.toNat + b3.toNat * 256) * 2 ^ 16 by omega,
    hcomb]
  have hsh32 : UnOp.apply (.shift .LSL 32) .W64
      (BitVec.ofNat 64 (b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216)) =
      BitVec.ofNat 64 ((b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, shiftW, low, ext, BitVec.toNat_shiftLeft, toNat_take_eq, BitVec.toNat_ofNat, RegWidth.bits, MemWidth.bits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh32, orr_w64_ofNat (by omega) (by omega)]
  have hcomb2 := nat_lor_shift (a := b0.toNat + b1.toNat * 256 + (b2.toNat + b3.toNat * 256) * 2 ^ 16)
    (b := b4.toNat + b5.toNat * 256 + b6.toNat * 65536 + b7.toNat * 16777216) (k := 32) (by omega)
  rw [hcomb2]; congr 1; omega

theorem byteOf_pack4 (b0 b1 b2 b3 : UInt8) :
    byteOf (pack4 b0 b1 b2 b3) 0 = b0 ∧
    byteOf (pack4 b0 b1 b2 b3) 1 = b1 ∧
    byteOf (pack4 b0 b1 b2 b3) 2 = b2 ∧
    byteOf (pack4 b0 b1 b2 b3) 3 = b3 := by
  rw [pack4_eq_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat.inj; rw [byteOf_mod]; simp [BitVec.toNat_ofNat]; omega)

theorem byteOf_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 ∧
    byteOf (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  rw [pack8_eq_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt
  have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat.inj; rw [byteOf_mod]; simp [BitVec.toNat_ofNat]; omega)

private theorem revW32_getLsbD (v : BitVec 32) (i : Nat) (hi : i < 32) :
    (revW .W32 v).getLsbD i = v.getLsbD (24 - 8 * (i / 8) + i % 8) := by
  have h1 : ∀ k < 32,
      (revW .W32 v).getLsbD k = v.getLsbD (24 - 8 * (k / 8) + k % 8) := fun k hk => by
    unfold revW
    interval_cases k <;> simp
  exact h1 i hi

/-- `revW .W32 (pack4 b0 b1 b2 b3)` equals the big-endian `u32BE [b0, b1, b2, b3]`. -/
theorem revW32_pack4 (b0 b1 b2 b3 : UInt8) :
    UnOp.apply .rev .W32 (pack4 b0 b1 b2 b3) =
      BitVec.ofNat 64 (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat) := by
  rw [pack4_eq_ofNat]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hrev : b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat < 2 ^ 32 := by omega
  have htb : ∀ (c0 c1 c2 c3 : UInt8) (k : Nat), k < 32 →
      (c0.toNat + c1.toNat * 256 + c2.toNat * 65536 + c3.toNat * 16777216).testBit k =
        if k < 8 then c0.toNat.testBit k
        else if k < 16 then c1.toNat.testBit (k - 8)
        else if k < 24 then c2.toNat.testBit (k - 16)
        else c3.toNat.testBit (k - 24) := fun c0 c1 c2 c3 k hk => by
    have hc0 := c0.toNat_lt; have hc1 := c1.toNat_lt; have hc2 := c2.toNat_lt; have hc3 := c3.toNat_lt
    have h1 := nat_lor_shift (a := c0.toNat) (b := c1.toNat + c2.toNat * 256 + c3.toNat * 65536) (k := 8) (by omega)
    have h2 := nat_lor_shift (a := c1.toNat) (b := c2.toNat + c3.toNat * 256) (k := 8) (by omega)
    have h3 := nat_lor_shift (a := c2.toNat) (b := c3.toNat) (k := 8) (by omega)
    rw [show c0.toNat + c1.toNat * 256 + c2.toNat * 65536 + c3.toNat * 16777216 =
      c0.toNat + (c1.toNat + c2.toNat * 256 + c3.toNat * 65536) * 2 ^ 8 by omega, ← h1,
      show c1.toNat + c2.toNat * 256 + c3.toNat * 65536 =
      c1.toNat + (c2.toNat + c3.toNat * 256) * 2 ^ 8 by omega, ← h2,
      show c2.toNat + c3.toNat * 256 = c2.toNat + c3.toNat * 2 ^ 8 by omega, ← h3]
    simp only [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hk8 : k < 8
    · simp [hk8, show ¬ 8 ≤ k by omega]
    · by_cases hk16 : k < 16
      · have h0z : c0.toNat.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc0 (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hk8, hk16, show 8 ≤ k by omega, show ¬ 8 ≤ k - 8 by omega, h0z]
      · by_cases hk24 : k < 24
        · have h0z : c0.toNat.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc0 (Nat.pow_le_pow_right (by omega) (by omega)))
          have h1z : c1.toNat.testBit (k - 8) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hk8, hk16, hk24, show 8 ≤ k by omega, show 8 ≤ k - 8 by omega,
            show k - 8 - 8 = k - 16 by omega, show ¬ 8 ≤ k - 16 by omega, h0z, h1z]
        · have h0z : c0.toNat.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc0 (Nat.pow_le_pow_right (by omega) (by omega)))
          have h1z : c1.toNat.testBit (k - 8) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc1 (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2z : c2.toNat.testBit (k - 16) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hk8, hk16, hk24, show 8 ≤ k by omega, show 8 ≤ k - 8 by omega,
            show k - 8 - 8 = k - 16 by omega, show 8 ≤ k - 16 by omega, show k - 16 - 8 = k - 24 by omega, h0z, h1z, h2z]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UnOp.apply, low, ext, BitVec.zeroExtend, BitVec.take, RegWidth.bits, MemWidth.bits,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [revW32_getLsbD _ i h32, BitVec.getLsbD_extractLsb']
    simp only [show 24 - 8 * (i / 8) + i % 8 < 32 by omega, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_ofNat, show 24 - 8 * (i / 8) + i % 8 < 64 by omega]
    rw [show b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat =
      b3.toNat + b2.toNat * 256 + b1.toNat * 65536 + b0.toNat * 16777216 by omega]
    rw [htb b0 b1 b2 b3 (24 - 8 * (i / 8) + i % 8) (by omega), htb b3 b2 b1 b0 i h32]
    rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) by omega) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h, show i / 8 = 0 by omega, show i % 8 = i by omega, show ¬ 24 + i < 8 by omega,
        show ¬ 24 + i < 16 by omega, show ¬ 24 + i < 24 by omega]
    · simp [show ¬ i < 8 by omega, h2, show i / 8 = 1 by omega, show i % 8 = i - 8 by omega,
        show ¬ 16 + (i - 8) < 8 by omega, show ¬ 16 + (i - 8) < 16 by omega,
        show 16 + (i - 8) < 24 by omega]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, h2, show i / 8 = 2 by omega,
        show i % 8 = i - 16 by omega, show ¬ 8 + (i - 16) < 8 by omega,
        show 8 + (i - 16) < 16 by omega]
    · simp [show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
        show i / 8 = 3 by omega, show i % 8 = i - 24 by omega, show i - 24 < 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ i (show 32 ≤ i by omega)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hrev (Nat.pow_le_pow_right (by omega) (show 32 ≤ i by omega)))).symm

/-- Commuted-operand variant of `pack4` (some blocks `orr` low16 before high16). -/
theorem pack4_comm (b0 b1 b2 b3 : UInt8) :
    BinOp.apply .orr .W32
      (BinOp.apply .orr .W32 (BitVec.ofNat 64 b0.toNat)
        (UnOp.apply (.shift .LSL 8) .W32 (BitVec.ofNat 64 b1.toNat)))
      (BinOp.apply .orr .W32
        (UnOp.apply (.ubfm 16 15) .W32 (BitVec.ofNat 64 b2.toNat))
        (UnOp.apply (.shift .LSL 24) .W32 (BitVec.ofNat 64 b3.toNat))) =
    pack4 b0 b1 b2 b3 := by
  unfold pack4; simp only [BinOp.apply]; rw [BitVec.or_comm]

/-- Commuted-operand variant of `pack8`'s lower-32 `orr`. -/
theorem pack8_comm_lo (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    BinOp.apply .orr .W64
      (BinOp.apply .orr .W64
        (BinOp.apply .orr .W64 (BitVec.ofNat 64 b0.toNat)
          (UnOp.apply (.shift .LSL 8) .W64 (BitVec.ofNat 64 b1.toNat)))
        (BinOp.apply .orr .W64
          (UnOp.apply (.ubfm 48 47) .W64 (BitVec.ofNat 64 b2.toNat))
          (UnOp.apply (.shift .LSL 24) .W64 (BitVec.ofNat 64 b3.toNat))))
      (UnOp.apply (.shift .LSL 32) .W64 (pack4 b4 b5 b6 b7)) =
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  have h1 : ∀ x y z : BitVec 64,
      BinOp.apply .orr .W64 (BinOp.apply .orr .W64 x y) z =
      BinOp.apply .orr .W64 (BinOp.apply .orr .W64 y x) z := fun x y z => by
    simp only [BinOp.apply, low, ext]; rw [BitVec.or_comm (x.take _)]
  exact h1 _ _ _

/-- `BytesAt` for a 20-byte buffer assembled from three stores (`pack8` at `0`, `pack8` at `8`, `pack4` at `16`). -/
theorem bytesAt_20_of_packs {d : DataMem} {dst : BitVec 64} {bs : List UInt8}
    (hlen : bs.length = 20)
    (h0 : ∀ j < 8, d.get? (dst + BitVec.ofNat 64 j) =
      some (byteOf (pack8 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
        (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0)) j))
    (h8 : ∀ j < 8, d.get? (dst + BitVec.ofNat 64 (8 + j)) =
      some (byteOf (pack8 (bs.getD 8 0) (bs.getD 9 0) (bs.getD 10 0) (bs.getD 11 0)
        (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0)) j))
    (h16 : ∀ j < 4, d.get? (dst + BitVec.ofNat 64 (16 + j)) =
      some (byteOf (pack4 (bs.getD 16 0) (bs.getD 17 0) (bs.getD 18 0) (bs.getD 19 0)) j)) :
    BytesAt d dst bs := by
  intro j hj
  have hlt : j < 20 := hlen ▸ hj
  have hp0 := byteOf_pack8 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
    (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0)
  have hp8 := byteOf_pack8 (bs.getD 8 0) (bs.getD 9 0) (bs.getD 10 0) (bs.getD 11 0)
    (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0)
  have hp16 := byteOf_pack4 (bs.getD 16 0) (bs.getD 17 0) (bs.getD 18 0) (bs.getD 19 0)
  generalize pack8 (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
    (bs.getD 4 0) (bs.getD 5 0) (bs.getD 6 0) (bs.getD 7 0) = w0 at h0 hp0
  generalize pack8 (bs.getD 8 0) (bs.getD 9 0) (bs.getD 10 0) (bs.getD 11 0)
    (bs.getD 12 0) (bs.getD 13 0) (bs.getD 14 0) (bs.getD 15 0) = w8 at h8 hp8
  generalize pack4 (bs.getD 16 0) (bs.getD 17 0) (bs.getD 18 0) (bs.getD 19 0) = w16 at h16 hp16
  have hget : bs[j]'hj = bs.getD j 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hget]
  match j with
  | 0  => rw [h0 0 (by decide), hp0.1]
  | 1  => rw [h0 1 (by decide), hp0.2.1]
  | 2  => rw [h0 2 (by decide), hp0.2.2.1]
  | 3  => rw [h0 3 (by decide), hp0.2.2.2.1]
  | 4  => rw [h0 4 (by decide), hp0.2.2.2.2.1]
  | 5  => rw [h0 5 (by decide), hp0.2.2.2.2.2.1]
  | 6  => rw [h0 6 (by decide), hp0.2.2.2.2.2.2.1]
  | 7  => rw [h0 7 (by decide), hp0.2.2.2.2.2.2.2]
  | 8  => rw [show (8 : Nat) = 8 + 0 from rfl, h8 0 (by decide), hp8.1]
  | 9  => rw [show (9 : Nat) = 8 + 1 from rfl, h8 1 (by decide), hp8.2.1]
  | 10 => rw [show (10 : Nat) = 8 + 2 from rfl, h8 2 (by decide), hp8.2.2.1]
  | 11 => rw [show (11 : Nat) = 8 + 3 from rfl, h8 3 (by decide), hp8.2.2.2.1]
  | 12 => rw [show (12 : Nat) = 8 + 4 from rfl, h8 4 (by decide), hp8.2.2.2.2.1]
  | 13 => rw [show (13 : Nat) = 8 + 5 from rfl, h8 5 (by decide), hp8.2.2.2.2.2.1]
  | 14 => rw [show (14 : Nat) = 8 + 6 from rfl, h8 6 (by decide), hp8.2.2.2.2.2.2.1]
  | 15 => rw [show (15 : Nat) = 8 + 7 from rfl, h8 7 (by decide), hp8.2.2.2.2.2.2.2]
  | 16 => rw [show (16 : Nat) = 16 + 0 from rfl, h16 0 (by decide), hp16.1]
  | 17 => rw [show (17 : Nat) = 16 + 1 from rfl, h16 1 (by decide), hp16.2.1]
  | 18 => rw [show (18 : Nat) = 16 + 2 from rfl, h16 2 (by decide), hp16.2.2.1]
  | 19 => rw [show (19 : Nat) = 16 + 3 from rfl, h16 3 (by decide), hp16.2.2.2]
  | n + 20 => omega

/-- Shared epilogue (`.LBB8_13`, `b47`): restores `X19..X30` and `SP`, returns to `m0.regs.X30`. -/
theorem epilogue_spec [Host] {k : Nat} (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState} {resByte : UInt8}
    (hstk : StackOk m0 verifyBytesStack)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b47Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hres : st.data.dmem.get? m0.regs.X0.toBitVec = some resByte)
    (hresEq : resByte = (if xmssVerifyBytes pkB msgB sigB then 0xff else 6))
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf m0 ∧ VerifyBytesPost pkB msgB sigB m0 finalState.data)
      st := by
  obtain ⟨_, _, _, _, hfrmN, hfrmAl, _, hfrmNw, hspEq⟩ := frame_arith hstk
  set frm := stackBelow m0 vbFrameSize
  let env := Env.ofMachine st.data [(frm, 2768)]
  have hwf : env.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  obtain ⟨w29, w30, w28, w27, w26, w25, w24, w23, w22, w21, w20, w19, _⟩ := hfs
  have hl29 : env.load 0 2672 8 = m0.regs.X29.toBitVec := load_of_wordAt (r := 0) w29
  have hl30 : env.load 0 2680 8 = m0.regs.X30.toBitVec := load_of_wordAt (r := 0) w30
  have hl28 : env.load 0 2688 8 = m0.regs.X28.toBitVec := load_of_wordAt (r := 0) w28
  have hl27 : env.load 0 2696 8 = m0.regs.X27.toBitVec := load_of_wordAt (r := 0) w27
  have hl26 : env.load 0 2704 8 = m0.regs.X26.toBitVec := load_of_wordAt (r := 0) w26
  have hl25 : env.load 0 2712 8 = m0.regs.X25.toBitVec := load_of_wordAt (r := 0) w25
  have hl24 : env.load 0 2720 8 = m0.regs.X24.toBitVec := load_of_wordAt (r := 0) w24
  have hl23 : env.load 0 2728 8 = m0.regs.X23.toBitVec := load_of_wordAt (r := 0) w23
  have hl22 : env.load 0 2736 8 = m0.regs.X22.toBitVec := load_of_wordAt (r := 0) w22
  have hl21 : env.load 0 2744 8 = m0.regs.X21.toBitVec := load_of_wordAt (r := 0) w21
  have hl20 : env.load 0 2752 8 = m0.regs.X20.toBitVec := load_of_wordAt (r := 0) w20
  have hl19 : env.load 0 2760 8 = m0.regs.X19.toBitVec := load_of_wordAt (r := 0) w19
  refine exec_at (infix_of VerifyBytes.b47_in_code (by decide) hp) vb_b47 hwf hpc hm
    fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have h30 : st'.data.regs.X30 = m0.regs.X30 :=
    UInt64.toBitVec_inj.mp ((hm'.regs .X30 _ rfl).trans hl30)
  refine ⟨?_, ?_, fun p hp' => by rw [hd']; exact hsame p hp', ?_⟩
  · simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, h30]
  · rw [hd', hres, hresEq]
  · refine ⟨fun r hr => ?_, UInt64.toBitVec_inj.mp ((hm'.sp).trans (BitVec.sub_add_cancel _ _)),
      fun p hp' => by rw [hd']; exact hke p hp'⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X19 _ rfl).trans hl19)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X20 _ rfl).trans hl20)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X21 _ rfl).trans hl21)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X22 _ rfl).trans hl22)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X23 _ rfl).trans hl23)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X24 _ rfl).trans hl24)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X25 _ rfl).trans hl25)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X26 _ rfl).trans hl26)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X27 _ rfl).trans hl27)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X28 _ rfl).trans hl28)
    · exact UInt64.toBitVec_inj.mp ((hm'.regs .X29 _ rfl).trans hl29)

/-- Error return (`.LBB8_12`, `b46a` + `b46b` -> `.LBB8_13`): writes `6` at `[out]`, `w23` at `[out+4]`. -/
theorem epilogue_err_spec [Host] {k : Nat} (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack)
    (hmapO : Mapped m0.dmem m0.regs.X0.toBitVec 8)
    (hnwO : NoWrap m0.regs.X0.toBitVec 8)
    (hapO : Apart m0.regs.X0.toBitVec 8 (stackBelow m0 verifyBytesStack) verifyBytesStack)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b46Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hFalse : xmssVerifyBytes pkB msgB sigB = false)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf m0 ∧ VerifyBytesPost pkB msgB sigB m0 finalState.data)
      st := by
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  set out := m0.regs.X0.toBitVec
  set frm := stackBelow m0 vbFrameSize
  let envA := Env.ofMachine st.data [(frm, 2768)]
  have hwfA : envA.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hmA : Match envA sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hlOut : envA.load 0 456 8 = out := load_of_wordAt (r := 0) hfs.2.2.2.2.2.2.2.2.2.2.2.2
  refine exec_at (infix_of b46a_in_code (by decide) hp) vb_b46a hwfA hpc hmA
    fun stA hmA' hpcA => ?_
  have hdA : stA.data.dmem = st.data.dmem := hmA'.dmem_eq hwfA rfl
  have hspA : stA.data.regs.SP.toBitVec = frm := (hmA'.sp).trans (BitVec.add_zero _)
  have hx9A : stA.data.regs.X9.toBitVec = out := (hmA'.regs .X9 _ rfl).trans hlOut
  let envB := Env.ofMachine stA.data [(out, 8)]
  have hwfB : envB.WF := Env.wf_of ⟨⟨fun j hj => by rw [show envB.mem0 = stA.data.dmem from rfl, hdA]; exact hke _ (hmapO j hj), hnwO⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hmB : Match envB sOut stA.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨hx9A.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hpcA' : stA.pc = Host.addrOf (k + (VerifyBytes.b46Offset + 2)) := by
    simp only [PcOk] at hpcA; rw [hpcA, Nat.add_assoc]; rfl
  refine exec_at (infix_of b46b_in_code (by decide) hp) vb_b46b hwfB hpcA' hmB
    fun stB hmB' hpcB => ?_
  have hsameB : SameOutside st.data.dmem stB.data.dmem (InRange out 8) := fun p hp' => by
    rw [← hdA]; exact same_region hmB' hwfB (r := 0) rfl (by decide) p hp'
  have hkeB : Kept m0.dmem stB.data.dmem := fun p hp' =>
    hmB'.kept hwfB p (by rw [show envB.mem0 = stA.data.dmem from rfl, hdA]; exact hke p hp')
  have hsameAll : SameOutside m0.dmem stB.data.dmem (fun p =>
      InRange out 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p) := fun p hp' => by
    rw [hsameB p (fun h => hp' (.inl h)), hsame p hp']
  have hresB : stB.data.dmem.get? out = some 6 := by
    have h := hmB'.mem 0 out 8 rfl 0 (by decide)
    simpa [memByte, findWrite, Sym.eval, BitVec.add_zero, byteOf_mod] using h
  have hfsB : FrameSaved m0 stB.data.dmem := frameSaved_preserve hsameB hfs
    (fun j hj hIn => by
      unfold Apart at hapO; change out.toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
        (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ out.toNat at hapO
      change InRange out 8 (frm + BitVec.ofNat 64 (2672 + j)) at hIn
      rw [inRange_iff hnwO, add_toNat (by omega)] at hIn; omega)
    (fun j hj hIn => by
      unfold Apart at hapO; change out.toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
        (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ out.toNat at hapO
      change InRange out 8 (frm + BitVec.ofNat 64 (456 + j)) at hIn
      rw [inRange_iff hnwO, add_toNat (by omega)] at hIn; omega)
  have hpcB' : stB.pc = Host.addrOf (k + VerifyBytes.b47Offset) := by
    simp only [PcOk] at hpcB; rw [hpcB, Nat.add_assoc, show VerifyBytes.b46Offset + 2 + b46b.length = VerifyBytes.b47Offset by decide]
  exact epilogue_spec hp hstk hpcB' (hmB'.sp.trans hspA) hfsB hresB (by simp [hFalse]) hsameAll hkeB

/-- Success return (`.LBB8_14`, `b48a` + `b48b` -> `.LBB8_13`): writes `0xff` at `[out]`. -/
theorem epilogue_ok_spec [Host] {k : Nat} (hp : Placed VerifyBytes.code k)
    {pkB msgB sigB : List UInt8} {m0 : MachineData} {st : MachineState}
    (hstk : StackOk m0 verifyBytesStack)
    (hmapO : Mapped m0.dmem m0.regs.X0.toBitVec 8)
    (hnwO : NoWrap m0.regs.X0.toBitVec 8)
    (hapO : Apart m0.regs.X0.toBitVec 8 (stackBelow m0 verifyBytesStack) verifyBytesStack)
    (hpc : st.pc = Host.addrOf (k + VerifyBytes.b48Offset))
    (hsp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize)
    (hfs : FrameSaved m0 st.data.dmem)
    (hTrue : xmssVerifyBytes pkB msgB sigB = true)
    (hsame : SameOutside m0.dmem st.data.dmem (fun p =>
      InRange m0.regs.X0.toBitVec 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p))
    (hke : Kept m0.dmem st.data.dmem) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf m0 ∧ VerifyBytesPost pkB msgB sigB m0 finalState.data)
      st := by
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, _, hfrmNw, _⟩ := frame_arith hstk
  set out := m0.regs.X0.toBitVec
  set frm := stackBelow m0 vbFrameSize
  let envA := Env.ofMachine st.data [(frm, 2768)]
  have hwfA : envA.WF := Env.wf_of ⟨⟨mapped_frm hstk hke, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hmA : Match envA sFrm st.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  have hlOut : envA.load 0 456 8 = out := load_of_wordAt (r := 0) hfs.2.2.2.2.2.2.2.2.2.2.2.2
  refine exec_at (infix_of b48a_in_code (by decide) hp) vb_b48a hwfA hpc hmA
    fun stA hmA' hpcA => ?_
  have hdA : stA.data.dmem = st.data.dmem := hmA'.dmem_eq hwfA rfl
  have hspA : stA.data.regs.SP.toBitVec = frm := (hmA'.sp).trans (BitVec.add_zero _)
  have hx9A : stA.data.regs.X9.toBitVec = out := (hmA'.regs .X9 _ rfl).trans hlOut
  let envB := Env.ofMachine stA.data [(out, 8)]
  have hwfB : envB.WF := Env.wf_of ⟨⟨fun j hj => by rw [show envB.mem0 = stA.data.dmem from rfl, hdA]; exact hke _ (hmapO j hj), hnwO⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hmB : Match envB sOut stA.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨hx9A.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hpcA' : stA.pc = Host.addrOf (k + (VerifyBytes.b48Offset + 2)) := by
    simp only [PcOk] at hpcA; rw [hpcA, Nat.add_assoc]; rfl
  refine exec_at (infix_of b48b_in_code (by decide) hp) vb_b48b hwfB hpcA' hmB
    fun stB hmB' hpcB => ?_
  have hsameB : SameOutside st.data.dmem stB.data.dmem (InRange out 8) := fun p hp' => by
    rw [← hdA]; exact same_region hmB' hwfB (r := 0) rfl (by decide) p hp'
  have hkeB : Kept m0.dmem stB.data.dmem := fun p hp' =>
    hmB'.kept hwfB p (by rw [show envB.mem0 = stA.data.dmem from rfl, hdA]; exact hke p hp')
  have hsameAll : SameOutside m0.dmem stB.data.dmem (fun p =>
      InRange out 8 p ∨ InRange (stackBelow m0 verifyBytesStack) verifyBytesStack p) := fun p hp' => by
    rw [hsameB p (fun h => hp' (.inl h)), hsame p hp']
  have hresB : stB.data.dmem.get? out = some 0xff := by
    have h := hmB'.mem 0 out 8 rfl 0 (by decide)
    simpa [memByte, findWrite, Sym.eval, BitVec.add_zero, byteOf_mod] using h
  have hfsB : FrameSaved m0 stB.data.dmem := frameSaved_preserve hsameB hfs
    (fun j hj hIn => by
      unfold Apart at hapO; change out.toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
        (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ out.toNat at hapO
      change InRange out 8 (frm + BitVec.ofNat 64 (2672 + j)) at hIn
      rw [inRange_iff hnwO, add_toNat (by omega)] at hIn; omega)
    (fun j hj hIn => by
      unfold Apart at hapO; change out.toNat + 8 ≤ (stackBelow m0 verifyBytesStack).toNat ∨
        (stackBelow m0 verifyBytesStack).toNat + 3408 ≤ out.toNat at hapO
      change InRange out 8 (frm + BitVec.ofNat 64 (456 + j)) at hIn
      rw [inRange_iff hnwO, add_toNat (by omega)] at hIn; omega)
  have hpcB' : stB.pc = Host.addrOf (k + VerifyBytes.b47Offset) := by
    simp only [PcOk] at hpcB; rw [hpcB, hp.label VerifyBytes.label_13_at]; rfl
  exact epilogue_spec hp hstk hpcB' (hmB'.sp.trans hspA) hfsB hresB (by simp [hTrue]) hsameAll hkeB

end

end EthXmss.Proofs.Arm.VerifyBytes

module

public import EthXmss.Proofs.Arm.VerifyBytes.Frame

/-!
# Stages 1 & 2 of AArch64 `verify_bytes`

- Stage 1 (`b0a`, `b0b`, `b1..b5`): prologue, unpack `sig[0..24]` (epoch + randomizer), assemble
  124-byte `digest_input`, and call `keccak::scalar::hash` to produce `md` at `[frm+2640..2672)`.
- Stage 2 (`b6`, `b7` loop): unpack 20 bytes of `md` into 80 base-4 digits at `[frm+2296..2376)`.
-/

namespace EthXmss.Proofs.Arm.VerifyBytes

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Xmss EthXmss.Model.Arm EthXmss.Model.Arm.Sym
open EthXmss.Model.Arm.KeccakF
open EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Arm.Mem EthXmss.Proofs.Arm.KeccakF
open EthXmss.Proofs.Arm.Update EthXmss.Proofs.Arm.Finalize EthXmss.Proofs.Arm.Hash
open EthXmss.Proofs.Common EthXmss.Proofs.Common.HasherBytes EthXmss.Proofs.Common.XmssModel

public section

private theorem ubfm_digit0 (b : UInt8) :
    byteOf (UnOp.apply (.ubfm 6 31) .W32 (BitVec.ofNat 64 b.toNat)) 0 = (b >>> 6) &&& 3 := by
  revert b; decide

private theorem ubfm_digit1 (b : UInt8) :
    byteOf (UnOp.apply (.ubfm 4 5) .W32 (BitVec.ofNat 64 b.toNat)) 0 = (b >>> 4) &&& 3 := by
  revert b; decide

private theorem ubfm_digit2 (b : UInt8) :
    byteOf (UnOp.apply (.ubfm 2 3) .W32 (BitVec.ofNat 64 b.toNat)) 0 = (b >>> 2) &&& 3 := by
  revert b; decide

private theorem and_digit3 (b : UInt8) :
    byteOf (BinOp.apply .and .W32 (BitVec.ofNat 64 b.toNat) 3#64) 0 = b &&& 3 := by
  revert b; decide

private theorem byteOf_u8 (b : UInt8) :
    byteOf (BitVec.ofNat 64 b.toNat) 0 = b := by
  apply UInt8.toNat.inj; rw [byteOf_mod]; simp [BitVec.toNat_ofNat]

theorem slice_len (xs : List UInt8) {s n : Nat} (h : s + n ≤ xs.length) :
    (slice xs s n).length = n := by
  simp [slice]; omega

theorem slice_get (xs : List UInt8) {s n j : Nat} (h : s + n ≤ xs.length) (hj : j < n) :
    (slice xs s n)[j]'(by rw [slice_len xs h]; exact hj) = xs[s + j]'(by omega) := by
  simp [slice]

theorem bytesAt_slice_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    {s n : Nat} (hb : BytesAt d a bs) (hsn : s + n ≤ bs.length) :
    BytesAt d (a + BitVec.ofNat 64 s) (slice bs s n) := by
  intro j hj
  have hj' : j < n := by rw [slice_len bs hsn] at hj; exact hj
  rw [addr_add, slice_get bs hsn hj']
  exact hb (s + j) (by omega)

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (hx : BytesAt d a xs) (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) :
    BytesAt d a (xs ++ ys) := by
  intro j hj
  by_cases hlt : j < xs.length
  · rw [List.getElem_append_left hlt]; exact hx j hlt
  · have hjy : j - xs.length < ys.length := by simp at hj; omega
    rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have h := hy (j - xs.length) hjy
    rwa [addr_add, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at h

theorem bytesAt_preserve_range {d d' : DataMem} {base : BitVec 64} {bs : List UInt8}
    {P : BitVec 64 → Prop} (hsame : SameOutside d d' P) (hb : BytesAt d base bs)
    (hP : ∀ j < bs.length, ¬ P (base + BitVec.ofNat 64 j)) :
    BytesAt d' base bs := fun j hj => by
  rw [hsame _ (hP j hj)]; exact hb j hj

private theorem digest_input_eq {pkB msgB sigB : List UInt8}
    (hsig : sigB.length = 2264) :
    slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB ++ slice sigB 0 4 =
    digestInput (slice sigB 4 20) (slice pkB 0 20) (slice pkB 20 20)
      (u32Of (slice sigB 0 4).reverse) msgB := by
  unfold digestInput
  rw [be32_u32Of_reverse (slice_len sigB (by omega))]

/-- Stage 2 loop invariant at `.LBB8_1` (`b7Offset`): `i` of 20 bytes unpacked (`x8 = 4 * i`). -/
private structure UnpackInv [Host] (m0 : MachineData) (md : List UInt8) (k i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VerifyBytes.b7Offset)
  le : i ≤ 20
  sp : st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize
  x8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (4 * i)
  x19 : st.data.regs.X19.toBitVec = stackBelow m0 vbFrameSize + 2296#64
  x20 : st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec
  x21 : st.data.regs.X21.toBitVec = stackBelow m0 vbFrameSize + BitVec.ofNat 64 (2640 + i)
  fs : FrameSaved m0 st.data.dmem
  sigW : WordAt st.data.dmem (stackBelow m0 vbFrameSize + 440#64) m0.regs.X3.toBitVec
  idxB : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X3.toBitVec 4)
  mdB : BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2640#64) md
  digB : ∀ j < 4 * i, st.data.dmem.get? (stackBelow m0 vbFrameSize + BitVec.ofNat 64 (2296 + j)) =
    some ((digits md).getD j 0)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack)
  kept : Kept m0.dmem st.data.dmem

private theorem unpack_loop_spec [Host] {k : Nat} (hp : Placed VerifyBytes.code k)
    {m0 : MachineData} {md : List UInt8} (hmd : md.length = 32)
    (hstk : StackOk m0 verifyBytesStack) :
    ∀ n (i : Nat), n = 20 - i → i < 20 → ∀ st, UnpackInv m0 md k i st →
      Eventually (step1 Host.exe)
        (fun st' =>
          st'.pc = Host.addrOf (k + VerifyBytes.b8Offset) ∧
          st'.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize ∧
          st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
          FrameSaved m0 st'.data.dmem ∧
          WordAt st'.data.dmem (stackBelow m0 vbFrameSize + 440#64) m0.regs.X3.toBitVec ∧
          BytesAt st'.data.dmem (stackBelow m0 vbFrameSize + 468#64) (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X3.toBitVec 4) ∧
          BytesAt st'.data.dmem (stackBelow m0 vbFrameSize + 2296#64) (digits md) ∧
          SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack) ∧
          Kept m0.dmem st'.data.dmem)
        st := by
  obtain ⟨_, _, _, hsbN, hfrmN, _, hsbNw, hfrmNw, _⟩ := frame_arith hstk
  set sb := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  have hfrmNw' : frm.toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : sb.toNat + 3408 ≤ 2 ^ 64 := hsbNw
  intro n
  induction n with
  | zero =>
    intro i hn hi
    omega
  | succ m ih =>
    intro i hn hi st hinv
    let srcAddr := frm + BitVec.ofNat 64 (2640 + i)
    let dstAddr := frm + BitVec.ofNat 64 (2296 + 4 * i)
    have hsrcN : srcAddr.toNat = frm.toNat + (2640 + i) := add_toNat (by omega)
    have hdstN : dstAddr.toNat = frm.toNat + (2296 + 4 * i) := add_toNat (by omega)
    have hsrcNw : NoWrap srcAddr 1 := by unfold NoWrap; omega
    have hdstNw : NoWrap dstAddr 4 := by unfold NoWrap; omega
    have hsrcMap : Mapped st.data.dmem srcAddr 1 := fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [BitVec.add_zero]
      have h := hinv.mdB i (by omega)
      rw [addr_add] at h; rw [h]; rfl
    have hdstMap : Mapped st.data.dmem dstAddr 4 := fun j hj => by
      have h := mapped_frm hstk hinv.kept (2296 + 4 * i + j) (by omega)
      rwa [show frm + BitVec.ofNat 64 (2296 + 4 * i + j) = dstAddr + BitVec.ofNat 64 j by
        rw [← addr_add]] at h
    let env := Env.ofMachine st.data [(srcAddr, 1), (dstAddr, 4)]
    have hwf : env.WF := Env.wf_of ⟨⟨hsrcMap, hsrcNw⟩, ⟨hdstMap, hdstNw⟩, trivial⟩
      (List.pairwise_cons.mpr ⟨fun _ hb => by
          simp only [List.mem_singleton] at hb; subst hb; unfold Apart; rw [hsrcN, hdstN]; omega,
        List.pairwise_singleton _ _⟩)
    have hm : Match env sB7 st.data :=
      match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
        ⟨hinv.x21.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
        ⟨by change BinOp.apply .add .W64 st.data.regs.X19.toBitVec st.data.regs.X8.toBitVec = dstAddr + 0#64
            rw [add_w64_eq, hinv.x19, hinv.x8, BitVec.add_zero]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, add_toNat (show frm.toNat + 2296 < 2 ^ 64 by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * i < 2 ^ 64 by omega),
              Nat.mod_eq_of_lt (by omega), hdstN]; omega, trivial⟩
    refine exec_at (infix_of VerifyBytes.b7_in_code (by decide) hp) vb_b7 hwf hinv.pc hm
      fun st' hm' hpc' => ?_
    have hsameStep : SameOutside st.data.dmem st'.data.dmem (InRange dstAddr 4) := fun p hp' =>
      same_region hm' hwf (r := 1) rfl (by decide) p hp'
    have hsameAll : SameOutside m0.dmem st'.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
      rw [hsameStep p (fun hIn => hp' (by
            rw [inRange_iff hdstNw] at hIn
            change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
          hinv.same p hp']
    have hke' : Kept m0.dmem st'.data.dmem := fun p hp' => hm'.kept hwf p (hinv.kept p hp')
    have hsp' : st'.data.regs.SP.toBitVec = frm := hm'.sp.trans hinv.sp
    have hx8' : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 (4 * (i + 1)) := by
      change (st'.data.regs.getXReg .X8).toBitVec = _
      rw [hm'.regs .X8 _ rfl]
      change BinOp.apply .add .W64 st.data.regs.X8.toBitVec 4#64 = _
      rw [add_w64_eq, hinv.x8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hx19' : st'.data.regs.X19.toBitVec = frm + 2296#64 :=
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X19) hm hm' rfl rfl)).trans hinv.x19
    have hx20' : st'.data.regs.X20.toBitVec = m0.regs.X1.toBitVec :=
      (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm hm' rfl rfl)).trans hinv.x20
    have hx21' : st'.data.regs.X21.toBitVec = frm + BitVec.ofNat 64 (2640 + (i + 1)) := by
      change (st'.data.regs.getXReg .X21).toBitVec = _
      rw [hm'.regs .X21 _ rfl]
      change srcAddr + BitVec.ofInt 64 1 = _
      apply BitVec.eq_of_toNat_eq
      rw [show BitVec.ofInt 64 1 = BitVec.ofNat 64 1 from rfl,
        add_toNat (show srcAddr.toNat + 1 < 2 ^ 64 by omega),
        add_toNat (show frm.toNat + (2640 + (i + 1)) < 2 ^ 64 by omega), hsrcN]; omega
    have hfs' : FrameSaved m0 st'.data.dmem := frameSaved_preserve hsameStep hinv.fs
      (fun j hj hIn => by
        change InRange dstAddr 4 (frm + BitVec.ofNat 64 (2672 + j)) at hIn
        rw [inRange_iff hdstNw, add_toNat (show frm.toNat + (2672 + j) < 2 ^ 64 by omega)] at hIn; omega)
      (fun j hj hIn => by
        change InRange dstAddr 4 (frm + BitVec.ofNat 64 (456 + j)) at hIn
        rw [inRange_iff hdstNw, add_toNat (show frm.toNat + (456 + j) < 2 ^ 64 by omega)] at hIn; omega)
    have hsigW' : WordAt st'.data.dmem (frm + 440#64) m0.regs.X3.toBitVec :=
      wordAt_preserve hsameStep hinv.sigW fun j hj hIn => by
        rw [inRange_iff hdstNw, add_toNat (show frm.toNat + (440 + j) < 2 ^ 64 by omega)] at hIn; omega
    have hidxB' : BytesAt st'.data.dmem (frm + 468#64) (EthXmss.Model.Arm.bytesOf m0.dmem m0.regs.X3.toBitVec 4) :=
      bytesAt_preserve_range hsameStep hinv.idxB fun j hj hIn => by
        simp only [EthXmss.Model.Arm.bytesOf, List.length_map, List.length_range] at hj
        rw [addr_add, inRange_iff hdstNw, add_toNat (show frm.toNat + (468 + j) < 2 ^ 64 by omega)] at hIn; omega
    have hmdB' : BytesAt st'.data.dmem (frm + 2640#64) md :=
      bytesAt_preserve_range hsameStep hinv.mdB fun j hj hIn => by
        rw [hmd] at hj; rw [addr_add, inRange_iff hdstNw, add_toNat (show frm.toNat + (2640 + j) < 2 ^ 64 by omega)] at hIn; omega
    have hld0 : env.load 0 0 1 = BitVec.ofNat 64 (md.getD i 0).toNat := by
      rw [load1_eq env (r := 0) (a := srcAddr) (sz := 1) rfl]
      simp only [env, Env.ofMachine_mem0, BitVec.add_zero]
      have h := hinv.mdB i (by omega)
      rw [addr_add] at h; rw [h, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    have hdigAt : ∀ t (ht : t < 4),
        st'.data.dmem.get? (dstAddr + BitVec.ofNat 64 t) =
        some ((digits md).getD (4 * i + t) 0) := fun t ht => by
      have hd_eq : (digits md).getD (4 * i + t) 0 =
          (md.getD i 0 >>> (6 - 2 * t).toUInt8) &&& 3 := by
        rw [getD_digits md (show 4 * i + t < 80 by omega)]
        rw [show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega]
      rw [hd_eq]
      match t with
      | 0 =>
        rw [mem_of_hit hm' (r := 1) (i := 0) (v := .un (.ubfm 6 31) .W32 (.load 0 0 1)) (t := 0) rfl (by decide) rfl]
        simp only [Sym.eval, hld0]; exact congrArg some (ubfm_digit0 _)
      | 1 =>
        rw [mem_of_hit hm' (r := 1) (i := 1) (v := .un (.ubfm 4 5) .W32 (.load 0 0 1)) (t := 0) rfl (by decide) rfl]
        simp only [Sym.eval, hld0]; exact congrArg some (ubfm_digit1 _)
      | 2 =>
        rw [mem_of_hit hm' (r := 1) (i := 2) (v := .un (.ubfm 2 3) .W32 (.load 0 0 1)) (t := 0) rfl (by decide) rfl]
        simp only [Sym.eval, hld0]; exact congrArg some (ubfm_digit2 _)
      | 3 =>
        rw [mem_of_hit hm' (r := 1) (i := 3) (v := .bin .and .W32 (.load 0 0 1) (.lit 3)) (t := 0) rfl (by decide) rfl]
        simp only [Sym.eval, hld0]; exact congrArg some (and_digit3 _)
      | _ + 4 => omega
    have hdigB' : ∀ j < 4 * (i + 1),
        st'.data.dmem.get? (frm + BitVec.ofNat 64 (2296 + j)) = some ((digits md).getD j 0) := by
      intro j hj
      by_cases hlt : j < 4 * i
      · rw [hsameStep _ (fun hIn => by rw [inRange_iff hdstNw, add_toNat (show frm.toNat + (2296 + j) < 2 ^ 64 by omega)] at hIn; omega)]
        exact hinv.digB j hlt
      · have h := hdigAt (j - 4 * i) (by omega)
        rwa [show dstAddr + BitVec.ofNat 64 (j - 4 * i) = frm + BitVec.ofNat 64 (2296 + j) by
          rw [show dstAddr = frm + BitVec.ofNat 64 (2296 + 4 * i) from rfl, addr_add,
            show 2296 + 4 * i + (j - 4 * i) = 2296 + j by omega],
          show 4 * i + (j - 4 * i) = j by omega] at h
    -- Evaluate branch condition `x8 + 4 != 80`
    have hcond : CmpOp.apply .eq .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 (4 * i)) 4#64) 80#64 = decide (i + 1 = 20) := by
      rw [add_w64_eq]
      simp only [CmpOp.apply, low, RegWidth.bits, MemWidth.bits, take64_eq]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
      · intro h; rw [show i = 19 by omega]; decide
    simp only [PcOk, SBool.eval, Sym.eval] at hpc'
    change st'.pc = if (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 st.data.regs.X8.toBitVec 4#64) 80#64) = true then _ else _ at hpc'
    rw [hinv.x8, hcond] at hpc'
    cases m with
    | zero =>
      have hi19 : i + 1 = 20 := by omega
      simp only [hi19, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
      have hpc8 : st'.pc = Host.addrOf (k + VerifyBytes.b8Offset) := by
        rw [hpc', Nat.add_assoc, VerifyBytes.b7_next]
      refine .done _ ⟨hpc8, hsp', hx20', hfs', hsigW', hidxB', ?_, hsameAll, hke'⟩
      intro j hj
      have hlt80 : j < 80 := by rw [length_digits] at hj; exact hj
      rw [addr_add, hdigB' j (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    | succ m' =>
      have hne : i + 1 ≠ 20 := by omega
      simp only [decide_eq_false hne, Bool.not_false, ↓reduceIte] at hpc'
      have hpcLoop : st'.pc = Host.addrOf (k + VerifyBytes.b7Offset) :=
        hpc'.trans (hp.label VerifyBytes.label_1_at)
      exact ih (i + 1) (by omega) (by omega) st'
        ⟨hpcLoop, by omega, hsp', hx8', hx19', hx20', hx21', hfs', hsigW', hidxB', hmdB', hdigB', hsameAll, hke'⟩

/-- **Stages 1 & 2 combined**: from `verify_bytes` entry (`b0Offset`) to `b8Offset` (start of 80-digit sum). -/
theorem stage12_spec [Host] {k : Nat} (hp : Placed VerifyBytes.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hhash : Spec (Labels.label Hash.entryLabel) Hash.HashPre Hash.HashPost)
    {pkB msgB sigB : List UInt8} {m0 : MachineData}
    (hpre : VerifyBytesPre pkB msgB sigB m0) :
    let md := messageDigest (slice sigB 4 20) (slice pkB 0 20) (slice pkB 20 20)
      (u32Of (slice sigB 0 4).reverse) msgB
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = Host.addrOf (k + VerifyBytes.b8Offset) ∧
        st.data.regs.SP.toBitVec = stackBelow m0 vbFrameSize ∧
        st.data.regs.X20.toBitVec = m0.regs.X1.toBitVec ∧
        FrameSaved m0 st.data.dmem ∧
        WordAt st.data.dmem (stackBelow m0 vbFrameSize + 440#64) m0.regs.X3.toBitVec ∧
        BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 468#64) (slice sigB 0 4) ∧
        BytesAt st.data.dmem (stackBelow m0 vbFrameSize + 2296#64) (digits md) ∧
        SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 verifyBytesStack) verifyBytesStack) ∧
        Kept m0.dmem st.data.dmem)
      ⟨m0, Host.addrOf (k + VerifyBytes.b0Offset)⟩ := by
  obtain ⟨hpkL, hmsgL, hsigL, hstk, ⟨hrcB, hrcNw, hrcAp, _⟩, ⟨hfrB, hfrNw, hfrAp, _⟩,
    _, _, _, hpkB, hpkNw, hpkAp, _, hmsgB, hmsgNw, hmsgAp, _, hsigB, hsigNw, hsigAp, _⟩ := id hpre
  obtain ⟨_, _, _, hsbN, hfrmN, hfrmAl, hsbNw, hfrmNw, hspEq⟩ := frame_arith hstk
  set pk  := m0.regs.X1.toBitVec
  set msg := m0.regs.X2.toBitVec
  set sig := m0.regs.X3.toBitVec
  set sb  := stackBelow m0 verifyBytesStack
  set frm := stackBelow m0 vbFrameSize
  have hfrmNw' : frm.toNat + 2768 ≤ 2 ^ 64 := hfrmNw
  have hsbNw' : sb.toNat + 3408 ≤ 2 ^ 64 := hsbNw
  have hsigNw' : sig.toNat + 2264 ≤ 2 ^ 64 := hsigNw
  have hpkNw' : pk.toNat + 40 ≤ 2 ^ 64 := hpkNw
  have hmsgNw' : msg.toNat + 40 ≤ 2 ^ 64 := hmsgNw
  have hfrNw' : xmssFrameAddr.toNat + 20 ≤ 2 ^ 64 := hfrNw
  have hrcNw' : xmssRcAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
  have hsigBytes4 : EthXmss.Model.Arm.bytesOf m0.dmem sig 4 = slice sigB 0 4 := by
    have h := bytesOf_of_bytesAt (bytesAt_slice_eq hsigB (s := 0) (n := 4) (by omega))
    rw [slice_len sigB (by omega), BitVec.add_zero] at h; exact h
  -- 1. b0a: prologue (`stp x29..x19`, `sub sp, #2672`, `str x0, [sp, #456]`)
  let env0a := Env.ofMachine m0 [(frm, 2768)]
  have hwf0a : env0a.WF := Env.wf_of ⟨⟨mapped_frm hstk (fun _ h => h), hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0a : Match env0a sProl m0 := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hspEq.trans rfl) trivial trivial trivial trivial
  refine exec_at (infix_of b0a_in_code (by decide) hp) vb_b0a hwf0a rfl hm0a
    fun st0a hm0a' hpc0a => ?_
  have hsame0a : SameOutside m0.dmem st0a.data.dmem (InRange frm 2768) :=
    same_region hm0a' hwf0a (r := 0) rfl (by decide)
  have hke0a : Kept m0.dmem st0a.data.dmem := hm0a'.kept hwf0a
  have hsp0a : st0a.data.regs.SP.toBitVec = frm := (hm0a'.sp).trans (BitVec.add_zero _)
  have hfs0a : FrameSaved m0 st0a.data.dmem := by
    have hslot : ∀ (o : Nat) (r : XReg) (_ho : o + 8 ≤ 2768),
        (∀ j < 8, findWrite 0 (o + j)
          [{ r := 0, off := 456, n := 8, v := .reg .X0 },
           { r := 0, off := 2760, n := 8, v := .reg .X19 },
           { r := 0, off := 2752, n := 8, v := .reg .X20 },
           { r := 0, off := 2744, n := 8, v := .reg .X21 },
           { r := 0, off := 2736, n := 8, v := .reg .X22 },
           { r := 0, off := 2728, n := 8, v := .reg .X23 },
           { r := 0, off := 2720, n := 8, v := .reg .X24 },
           { r := 0, off := 2712, n := 8, v := .reg .X25 },
           { r := 0, off := 2704, n := 8, v := .reg .X26 },
           { r := 0, off := 2696, n := 8, v := .reg .X27 },
           { r := 0, off := 2688, n := 8, v := .reg .X28 },
           { r := 0, off := 2680, n := 8, v := .reg .X30 },
           { r := 0, off := 2672, n := 8, v := .reg .X29 }] = some (.reg r, j)) →
        WordAt st0a.data.dmem (frm + BitVec.ofNat 64 o) (m0.regs.getXReg r).toBitVec := fun o r ho h j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add, mem_of_hit hm0a' (r := 0) (i := o + j) rfl (by omega) (h j hj)]
      simp only [Sym.eval, List.getElem_map, List.getElem_range]; rfl
    refine ⟨hslot 2672 .X29 (by decide) (by decide), hslot 2680 .X30 (by decide) (by decide),
      hslot 2688 .X28 (by decide) (by decide), hslot 2696 .X27 (by decide) (by decide),
      hslot 2704 .X26 (by decide) (by decide), hslot 2712 .X25 (by decide) (by decide),
      hslot 2720 .X24 (by decide) (by decide), hslot 2728 .X23 (by decide) (by decide),
      hslot 2736 .X22 (by decide) (by decide), hslot 2744 .X21 (by decide) (by decide),
      hslot 2752 .X20 (by decide) (by decide), hslot 2760 .X19 (by decide) (by decide),
      hslot 456 .X0 (by decide) (by decide)⟩
  have hx1_0a : st0a.data.regs.X1.toBitVec = pk := congrArg UInt64.toBitVec (Match.reg_eq (r := .X1) hm0a hm0a' rfl rfl)
  have hx2_0a : st0a.data.regs.X2.toBitVec = msg := congrArg UInt64.toBitVec (Match.reg_eq (r := .X2) hm0a hm0a' rfl rfl)
  have hx3_0a : st0a.data.regs.X3.toBitVec = sig := congrArg UInt64.toBitVec (Match.reg_eq (r := .X3) hm0a hm0a' rfl rfl)
  have hx8_0a : st0a.data.regs.X8.toBitVec = sig := hm0a'.regs .X8 _ rfl
  -- 2. b0b: unpack `sig[0..24]` into `[frm+468..472)` (idx) and `[frm+552..572)` (randomizer), `bl memcpy(frm+572, pk, 20)`
  have hsigMap24 : Mapped st0a.data.dmem sig 24 := fun j hj => by
    have h := hsigB j (by omega)
    rw [hsame0a _ (fun hIn => by
      unfold Apart at hsigAp; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp
      rw [inRange_iff hfrmNw, add_toNat (by omega)] at hIn; omega), h]; rfl
  let env0b := Env.ofMachine st0a.data [(frm, 2768), (sig, 24)]
  have hwf0b : env0b.WF := Env.wf_of ⟨⟨mapped_frm hstk hke0a, hfrmNw⟩, ⟨hsigMap24, by dsimp only; unfold NoWrap at hsigNw ⊢; omega⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun _ hb => by
        simp only [List.mem_singleton] at hb; subst hb
        dsimp only; unfold Apart at hsigAp ⊢
        change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp; omega,
      List.pairwise_singleton _ _⟩)
  have hm0b : Match env0b sB0b st0a.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, nofun, trivial⟩
    (hsp0a.trans (BitVec.add_zero _).symm)
    ⟨hx8_0a.trans (BitVec.add_zero _).symm, hx3_0a.trans (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial
  have hpc0a' : st0a.pc = Host.addrOf (k + (VerifyBytes.b0Offset + 11)) := by
    simp only [PcOk] at hpc0a; rw [hpc0a, Nat.add_assoc]; rfl
  refine exec_at (infix_of b0b_in_code (by decide) hp) vb_b0b hwf0b hpc0a' hm0b
    fun st0b hm0b' hpc0b => ?_
  have hsame0b : SameOutside st0a.data.dmem st0b.data.dmem (InRange frm 2768) :=
    same_region hm0b' hwf0b (r := 0) rfl (by decide)
  have hsame0b_0 : SameOutside m0.dmem st0b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame0b p (fun hIn => hp' (by rw [inRange_iff hfrmNw] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame0a p (fun hIn => hp' (by rw [inRange_iff hfrmNw] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega))]
  have hke0b : Kept m0.dmem st0b.data.dmem := fun p hp' => hm0b'.kept hwf0b p (hke0a p hp')
  have hsp0b : st0b.data.regs.SP.toBitVec = frm := (hm0b'.sp).trans (BitVec.add_zero _)
  -- Load lemmas for `sig[0..24]` in `env0b`
  have hldSig : ∀ t < 24, env0b.load 1 t 1 = BitVec.ofNat 64 (sigB.getD t 0).toNat := fun t ht => by
    rw [load1_eq env0b (r := 1) (a := sig) (sz := 24) rfl]
    simp only [env0b, Env.ofMachine_mem0]
    rw [hsame0a _ (fun hIn => by
      unfold Apart at hsigAp; change sig.toNat + 2264 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ sig.toNat at hsigAp
      rw [inRange_iff hfrmNw, add_toNat (by omega)] at hIn; omega)]
    rw [hsigB t (by omega), Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]; rfl
  -- Extract preserved frame slots & newly written buffers from `b0b`
  have hfs0b : FrameSaved m0 st0b.data.dmem := by
    have hno : ∀ j, (2672 ≤ j ∧ j < 2768) ∨ (456 ≤ j ∧ j < 464) →
        st0b.data.dmem.get? (frm + BitVec.ofNat 64 j) = st0a.data.dmem.get? (frm + BitVec.ofNat 64 j) := by
      intro j hj
      exact mem_of_miss hm0b' (r := 0) (i := j) rfl (by omega)
        (by dsimp only; simp only [findWrite, true_and]; split_ifs <;> first | rfl | omega)
    obtain ⟨w29, w30, w28, w27, w26, w25, w24, w23, w22, w21, w20, w19, wOut⟩ := hfs0a
    have hlift : ∀ {o : Nat} {v : BitVec 64}, (2672 ≤ o ∧ o + 8 ≤ 2768) ∨ (456 ≤ o ∧ o + 8 ≤ 464) →
        WordAt st0a.data.dmem (frm + BitVec.ofNat 64 o) v →
        WordAt st0b.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o v} ho hw j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add, hno (o + j) (by omega), ← addr_add]; exact hw j (by simp [hj])
    exact ⟨hlift (by omega) w29, hlift (by omega) w30, hlift (by omega) w28, hlift (by omega) w27,
      hlift (by omega) w26, hlift (by omega) w25, hlift (by omega) w24, hlift (by omega) w23,
      hlift (by omega) w22, hlift (by omega) w21, hlift (by omega) w20, hlift (by omega) w19,
      hlift (by omega) wOut⟩
  have hsigW0b : WordAt st0b.data.dmem (frm + 440#64) sig := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, mem_of_hit hm0b' (r := 0) (i := 440 + j) (v := .ptr 1 0) (t := j) rfl (by omega)
      (by dsimp only; simp only [findWrite, true_and]; split_ifs <;> first | omega | exact congrArg some (Prod.ext rfl (by omega)))]
    simp only [Sym.eval, Env.base, env0b, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, List.getElem_map, List.getElem_range]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hidxB0b : BytesAt st0b.data.dmem (frm + 468#64) (slice sigB 0 4) := fun j hj => by
    have hj4 : j < 4 := by rw [slice_len sigB (by omega)] at hj; exact hj
    rw [addr_add, slice_get sigB (by omega) hj4,
      mem_of_hit hm0b' (r := 0) (i := 468 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
    have hp4 := byteOf_pack4 (sigB.getD 0 0) (sigB.getD 1 0) (sigB.getD 2 0) (sigB.getD 3 0)
    have hget : ∀ t (ht : t < 4), sigB.getD t 0 = sigB[t]'(by omega) := fun t ht => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < sigB.length by omega)]
    simp only [Sym.eval, hldSig 0 (by decide), hldSig 1 (by decide), hldSig 2 (by decide), hldSig 3 (by decide), Nat.zero_add]
    interval_cases j
    · exact congrArg some (hp4.1.trans (hget 0 (by decide)))
    · exact congrArg some (hp4.2.1.trans (hget 1 (by decide)))
    · exact congrArg some (hp4.2.2.1.trans (hget 2 (by decide)))
    · exact congrArg some (hp4.2.2.2.trans (hget 3 (by decide)))
  have hrandB0b : BytesAt st0b.data.dmem (frm + 552#64) (slice sigB 4 20) := by
    have hgetS : ∀ t < 20, (slice sigB 4 20).getD t 0 = sigB.getD (4 + t) 0 := fun t ht => by
      simp [List.getD_eq_getElem?_getD, slice, List.getElem?_drop, ht]
    refine bytesAt_20_of_packs (slice_len sigB (by omega)) ?_ ?_ ?_
    · intro j hj
      rw [addr_add, mem_of_hit hm0b' (r := 0) (i := 552 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [hgetS 0 (by decide), hgetS 1 (by decide), hgetS 2 (by decide), hgetS 3 (by decide),
        hgetS 4 (by decide), hgetS 5 (by decide), hgetS 6 (by decide), hgetS 7 (by decide), Nat.reduceAdd,
        Sym.eval, hldSig 4 (by decide), hldSig 5 (by decide), hldSig 6 (by decide), hldSig 7 (by decide),
        hldSig 8 (by decide), hldSig 9 (by decide), hldSig 10 (by decide), hldSig 11 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 552 + (8 + j) = 560 + j by omega,
        mem_of_hit hm0b' (r := 0) (i := 560 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [hgetS 8 (by decide), hgetS 9 (by decide), hgetS 10 (by decide), hgetS 11 (by decide),
        hgetS 12 (by decide), hgetS 13 (by decide), hgetS 14 (by decide), hgetS 15 (by decide), Nat.reduceAdd,
        Sym.eval, hldSig 12 (by decide), hldSig 13 (by decide), hldSig 14 (by decide), hldSig 15 (by decide),
        hldSig 16 (by decide), hldSig 17 (by decide), hldSig 18 (by decide), hldSig 19 (by decide)]; rfl
    · intro j hj
      rw [addr_add, show 552 + (16 + j) = 568 + j by omega,
        mem_of_hit hm0b' (r := 0) (i := 568 + j) (t := j) rfl (by omega) (by solve_fw_hit)]
      simp only [hgetS 16 (by decide), hgetS 17 (by decide), hgetS 18 (by decide), hgetS 19 (by decide), Nat.reduceAdd,
        Sym.eval, hldSig 20 (by decide), hldSig 21 (by decide), hldSig 22 (by decide), hldSig 23 (by decide)]; rfl
  -- Registers exiting `b0b` into `memcpy(frm+572, pk, 20)`
  have hx0_0b : st0b.data.regs.X0.toBitVec = frm + 572#64 := by
    change (st0b.data.regs.getXReg .X0).toBitVec = _; rw [hm0b'.regs .X0 _ rfl]; rfl
  have hx1_0b : st0b.data.regs.X1.toBitVec = pk := by
    change (st0b.data.regs.getXReg .X1).toBitVec = _; rw [hm0b'.regs .X1 _ rfl]; exact hx1_0a
  have hx2_0b : st0b.data.regs.X2.toBitVec = 20#64 := by
    change (st0b.data.regs.getXReg .X2).toBitVec = _; rw [hm0b'.regs .X2 _ rfl]; rfl
  have hx19_0b : st0b.data.regs.X19.toBitVec = frm + 552#64 := by
    change (st0b.data.regs.getXReg .X19).toBitVec = _; rw [hm0b'.regs .X19 _ rfl]; rfl
  have hx20_0b : st0b.data.regs.X20.toBitVec = pk := by
    change (st0b.data.regs.getXReg .X20).toBitVec = _; rw [hm0b'.regs .X20 _ rfl]; exact hx1_0a
  have hx22_0b : st0b.data.regs.X22.toBitVec = msg := by
    change (st0b.data.regs.getXReg .X22).toBitVec = _; rw [hm0b'.regs .X22 _ rfl]; exact hx2_0a
  have hx24_0b : st0b.data.regs.X24.toBitVec = BitVec.ofNat 64 (sigB.getD 0 0).toNat := by
    change (st0b.data.regs.getXReg .X24).toBitVec = _
    rw [hm0b'.regs .X24 _ rfl]; exact hldSig 0 (by decide)
  have hx21_0b : st0b.data.regs.X21.toBitVec = BitVec.ofNat 64 (sigB.getD 1 0).toNat := by
    change (st0b.data.regs.getXReg .X21).toBitVec = _
    rw [hm0b'.regs .X21 _ rfl]; exact hldSig 1 (by decide)
  have hx23_0b : st0b.data.regs.X23.toBitVec = BitVec.ofNat 64 (sigB.getD 2 0).toNat := by
    change (st0b.data.regs.getXReg .X23).toBitVec = _
    rw [hm0b'.regs .X23 _ rfl]; exact hldSig 2 (by decide)
  have hx25_0b : st0b.data.regs.X25.toBitVec = BitVec.ofNat 64 (sigB.getD 3 0).toNat := by
    change (st0b.data.regs.getXReg .X25).toBitVec = _
    rw [hm0b'.regs .X25 _ rfl]; exact hldSig 3 (by decide)
  -- Helper for `Mapped` inside `frm`
  have mapInFrm : ∀ {d : DataMem} (o n : Nat), o + n ≤ 2768 → Kept m0.dmem d →
      Mapped d (frm + BitVec.ofNat 64 o) n := fun o n hon hke j hj => by
    have h := mapped_frm hstk hke (o + j) (by omega)
    rwa [← addr_add] at h
  -- 3. Call 1: `memcpy(frm+572, pk, 20)`
  have hmc1Pre : MemcpyPre st0b.data := by
    unfold MemcpyPre; rw [hx0_0b, hx1_0b, show st0b.data.regs.X2.toNat = 20 by
      have := congrArg BitVec.toNat hx2_0b; simpa [UInt64.toNat_toBitVec] using this]
    refine ⟨mapInFrm 572 20 (by omega) hke0b, fun j hj => by
      rw [hsame0b_0 _ (fun hIn => by
        unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega), hpkB j (by omega)]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap at hpkNw ⊢; omega,
      by unfold Apart at hpkAp ⊢; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
         rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc0b hmemcpy hmc1Pre fun st1 hpc1a hmc1Post => ?_
  obtain ⟨_, hcpy1, hsame1_0b, hsav1⟩ := hmc1Post
  have hx2_0bN : st0b.data.regs.X2.toNat = 20 := by
    have := congrArg BitVec.toNat hx2_0b; simpa [UInt64.toNat_toBitVec] using this
  rw [hx0_0b, hx1_0b, hx2_0bN] at hcpy1; rw [hx0_0b, hx2_0bN] at hsame1_0b
  have hppB1 : BytesAt st1.data.dmem (frm + 572#64) (slice pkB 0 20) := by
    have hsrc : EthXmss.Model.Arm.bytesOf st0b.data.dmem pk 20 = slice pkB 0 20 := by
      have h := bytesOf_of_bytesAt (bytesAt_preserve_range hsame0b_0 (bytesAt_slice_eq hpkB (s := 0) (n := 20) (by omega))
        fun j hj hIn => by
          rw [slice_len pkB (by omega)] at hj
          unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
          rw [BitVec.add_zero, inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega)
      rw [slice_len pkB (by omega), BitVec.add_zero] at h; exact h
    rwa [hsrc] at hcpy1
  have hsame1_0 : SameOutside m0.dmem st1.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame1_0b p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame0b_0 p hp']
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0b p hp')
  have hsp1 : st1.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav1.2.1).trans hsp0b
  have hpc1 : st1.pc = Host.addrOf (k + VerifyBytes.b1Offset) := by
    rw [hpc1a, Nat.add_assoc, show VerifyBytes.b0Offset + 11 + b0b.length = VerifyBytes.b1Offset by decide]
  -- 4. b1 + Call 2: `memcpy(frm+592, pk+20, 20)`
  refine exec_at (infix_of VerifyBytes.b1_in_code (by decide) hp) vb_b1 (Env.wf_nil _) hpc1 (match_nil _)
    fun st1b hm1b' hpc1b => ?_
  have hd1b : st1b.data.dmem = st1.data.dmem := hm1b'.dmem_eq (Env.wf_nil _) rfl
  have hsp1b : st1b.data.regs.SP.toBitVec = frm := hm1b'.sp.trans hsp1
  have hx19_1 : st1.data.regs.X19.toBitVec = frm + 552#64 := (congrArg UInt64.toBitVec (hsav1.1 .X19 (by decide))).trans hx19_0b
  have hx20_1 : st1.data.regs.X20.toBitVec = pk := (congrArg UInt64.toBitVec (hsav1.1 .X20 (by decide))).trans hx20_0b
  have hx0_1b : st1b.data.regs.X0.toBitVec = frm + 592#64 := by
    change (st1b.data.regs.getXReg .X0).toBitVec = _
    rw [hm1b'.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st1.data.regs.X19.toBitVec 40#64 = _
    rw [add_w64_eq, hx19_1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, add_toNat (by omega), show (40#64).toNat = 40 from rfl,
      add_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hx1_1b : st1b.data.regs.X1.toBitVec = pk + 20#64 := by
    change (st1b.data.regs.getXReg .X1).toBitVec = _
    rw [hm1b'.regs .X1 _ rfl]
    change BinOp.apply .add .W64 st1.data.regs.X20.toBitVec 20#64 = _
    rw [add_w64_eq, hx20_1]
  have hx2_1b : st1b.data.regs.X2.toBitVec = 20#64 := hm1b'.regs .X2 _ rfl
  have hmc2Pre : MemcpyPre st1b.data := by
    unfold MemcpyPre; rw [hd1b, hx0_1b, hx1_1b, show st1b.data.regs.X2.toNat = 20 by
      have := congrArg BitVec.toNat hx2_1b; simpa [UInt64.toNat_toBitVec] using this]
    refine ⟨mapInFrm 592 20 (by omega) hke1, fun j hj => by
      rw [addr_add, hsame1_0 _ (fun hIn => by
        unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega), hpkB (20 + j) (by omega)]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap at hpkNw ⊢; rw [add_toNat (by omega)]; omega,
      by unfold Apart at hpkAp ⊢; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
         rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc1b hmemcpy hmc2Pre fun st2 hpc2a hmc2Post => ?_
  obtain ⟨_, hcpy2, hsame2_1b, hsav2⟩ := hmc2Post
  have hx2_1bN : st1b.data.regs.X2.toNat = 20 := by
    have := congrArg BitVec.toNat hx2_1b; simpa [UInt64.toNat_toBitVec] using this
  rw [hd1b, hx0_1b, hx1_1b, hx2_1bN] at hcpy2; rw [hd1b, hx0_1b, hx2_1bN] at hsame2_1b
  have hrootB2 : BytesAt st2.data.dmem (frm + 592#64) (slice pkB 20 20) := by
    have hsrc : EthXmss.Model.Arm.bytesOf st1.data.dmem (pk + 20#64) 20 = slice pkB 20 20 := by
      have h := bytesOf_of_bytesAt (bytesAt_preserve_range hsame1_0 (bytesAt_slice_eq hpkB (s := 20) (n := 20) (by omega))
        fun j hj hIn => by
          rw [slice_len pkB (by omega)] at hj
          unfold Apart at hpkAp; change pk.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ pk.toNat at hpkAp
          rw [addr_add, inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega)
      rw [slice_len pkB (by omega)] at h; exact h
    rwa [hsrc] at hcpy2
  have hsame2_0 : SameOutside m0.dmem st2.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame2_1b p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame1_0 p hp']
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2.2 p (by rw [hd1b]; exact hke1 p hp')
  have hsp2 : st2.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav2.2.1).trans hsp1b
  have hpc2 : st2.pc = Host.addrOf (k + VerifyBytes.b2Offset) := by
    rw [hpc2a, Nat.add_assoc, VerifyBytes.b1_next]
  -- 5. b2 + Call 3: `memcpy(frm+612, xmssFrameAddr, 20)`
  have hcal2 : ∀ r, calleeSaved r = true → st2.data.regs.getXReg r = st0b.data.regs.getXReg r := fun r hr =>
    (hsav2.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm1b' (show (init []).reg r = some (.reg r) by cases r <;> rfl) (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl)).trans (hsav1.1 r hr))
  refine exec_at (infix_of VerifyBytes.b2_in_code (by decide) hp) vb_b2 (Env.wf_nil _) hpc2 (match_nil _)
    fun st2b hm2b' hpc2b => ?_
  have hd2b : st2b.data.dmem = st2.data.dmem := hm2b'.dmem_eq (Env.wf_nil _) rfl
  have hsp2b : st2b.data.regs.SP.toBitVec = frm := hm2b'.sp.trans hsp2
  have hx0_2b : st2b.data.regs.X0.toBitVec = frm + 612#64 := by
    change (st2b.data.regs.getXReg .X0).toBitVec = _
    rw [hm2b'.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st2.data.regs.X19.toBitVec 60#64 = _
    rw [add_w64_eq, show st2.data.regs.X19.toBitVec = frm + 552#64 from (congrArg UInt64.toBitVec (hcal2 .X19 (by decide))).trans hx19_0b]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, add_toNat (by omega), show (60#64).toNat = 60 from rfl,
      add_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hx1_2b : st2b.data.regs.X1.toBitVec = xmssFrameAddr := hm2b'.regs .X1 _ rfl
  have hx2_2b : st2b.data.regs.X2.toBitVec = 20#64 := hm2b'.regs .X2 _ rfl
  have hmc3Pre : MemcpyPre st2b.data := by
    unfold MemcpyPre; rw [hd2b, hx0_2b, hx1_2b, show st2b.data.regs.X2.toNat = 20 by
      have := congrArg BitVec.toNat hx2_2b; simpa [UInt64.toNat_toBitVec] using this]
    refine ⟨mapInFrm 612 20 (by omega) hke2, fun j hj => by
      rw [hsame2_0 _ (fun hIn => by
        unfold Apart at hfrAp; change xmssFrameAddr.toNat + 20 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ xmssFrameAddr.toNat at hfrAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega), hfrB j (by simpa [EthXmss.Model.Xmss.frame, context] using hj)]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      hfrNw,
      by unfold Apart at hfrAp ⊢; change xmssFrameAddr.toNat + 20 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ xmssFrameAddr.toNat at hfrAp
         rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc2b hmemcpy hmc3Pre fun st3 hpc3a hmc3Post => ?_
  obtain ⟨_, hcpy3, hsame3_2b, hsav3⟩ := hmc3Post
  have hx2_2bN : st2b.data.regs.X2.toNat = 20 := by
    have := congrArg BitVec.toNat hx2_2b; simpa [UInt64.toNat_toBitVec] using this
  rw [hd2b, hx0_2b, hx1_2b, hx2_2bN] at hcpy3; rw [hd2b, hx0_2b, hx2_2bN] at hsame3_2b
  have hfrB3 : BytesAt st3.data.dmem (frm + 612#64) EthXmss.Model.Xmss.frame := by
    have hsrc : EthXmss.Model.Arm.bytesOf st2.data.dmem xmssFrameAddr 20 = EthXmss.Model.Xmss.frame := by
      have h := bytesOf_of_bytesAt (bytesAt_preserve_range hsame2_0 hfrB fun j hj hIn => by
        have hj20 : j < 20 := by simpa [EthXmss.Model.Xmss.frame, context] using hj
        unfold Apart at hfrAp; change xmssFrameAddr.toNat + 20 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ xmssFrameAddr.toNat at hfrAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega)
      simpa [EthXmss.Model.Xmss.frame, context] using h
    rwa [hsrc] at hcpy3
  have hsame3_0 : SameOutside m0.dmem st3.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame3_2b p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame2_0 p hp']
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2.2 p (by rw [hd2b]; exact hke2 p hp')
  have hsp3 : st3.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav3.2.1).trans hsp2b
  have hpc3 : st3.pc = Host.addrOf (k + VerifyBytes.b3Offset) := by
    rw [hpc3a, Nat.add_assoc, VerifyBytes.b2_next]
  have hcal3 : ∀ r, calleeSaved r = true → st3.data.regs.getXReg r = st0b.data.regs.getXReg r := fun r hr =>
    (hsav3.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm2b' (show (init []).reg r = some (.reg r) by cases r <;> rfl) (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl)).trans (hcal2 r hr))
  -- 6. b3 + Call 4: `memcpy(frm+632, msg, 40)`
  refine exec_at (infix_of VerifyBytes.b3_in_code (by decide) hp) vb_b3 (Env.wf_nil _) hpc3 (match_nil _)
    fun st3b hm3b' hpc3b => ?_
  have hd3b : st3b.data.dmem = st3.data.dmem := hm3b'.dmem_eq (Env.wf_nil _) rfl
  have hsp3b : st3b.data.regs.SP.toBitVec = frm := hm3b'.sp.trans hsp3
  have hx0_3b : st3b.data.regs.X0.toBitVec = frm + 632#64 := by
    change (st3b.data.regs.getXReg .X0).toBitVec = _
    rw [hm3b'.regs .X0 _ rfl]
    change BinOp.apply .add .W64 st3.data.regs.X19.toBitVec 80#64 = _
    rw [add_w64_eq, show st3.data.regs.X19.toBitVec = frm + 552#64 from (congrArg UInt64.toBitVec (hcal3 .X19 (by decide))).trans hx19_0b]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, add_toNat (by omega), show (80#64).toNat = 80 from rfl,
      add_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  have hx1_3b : st3b.data.regs.X1.toBitVec = msg :=
    (hm3b'.regs .X1 _ rfl).trans ((congrArg UInt64.toBitVec (hcal3 .X22 (by decide))).trans hx22_0b)
  have hx2_3b : st3b.data.regs.X2.toBitVec = 40#64 := hm3b'.regs .X2 _ rfl
  have hmc4Pre : MemcpyPre st3b.data := by
    unfold MemcpyPre; rw [hd3b, hx0_3b, hx1_3b, show st3b.data.regs.X2.toNat = 40 by
      have := congrArg BitVec.toNat hx2_3b; simpa [UInt64.toNat_toBitVec] using this]
    refine ⟨mapInFrm 632 40 (by omega) hke3, fun j hj => by
      rw [hsame3_0 _ (fun hIn => by
        unfold Apart at hmsgAp; change msg.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ msg.toNat at hmsgAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega), hmsgB j (by omega)]; rfl,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      hmsgNw,
      by unfold Apart at hmsgAp ⊢; change msg.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ msg.toNat at hmsgAp
         rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc3b hmemcpy hmc4Pre fun st4 hpc4a hmc4Post => ?_
  obtain ⟨_, hcpy4, hsame4_3b, hsav4⟩ := hmc4Post
  have hx2_3bN : st3b.data.regs.X2.toNat = 40 := by
    have := congrArg BitVec.toNat hx2_3b; simpa [UInt64.toNat_toBitVec] using this
  rw [hd3b, hx0_3b, hx1_3b, hx2_3bN] at hcpy4; rw [hd3b, hx0_3b, hx2_3bN] at hsame4_3b
  have hmsgB4 : BytesAt st4.data.dmem (frm + 632#64) msgB := by
    have hsrc : EthXmss.Model.Arm.bytesOf st3.data.dmem msg 40 = msgB := by
      have h := bytesOf_of_bytesAt (bytesAt_preserve_range hsame3_0 hmsgB fun j hj hIn => by
        unfold Apart at hmsgAp; change msg.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ msg.toNat at hmsgAp
        rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega)
      simpa [hmsgL] using h
    rwa [hsrc] at hcpy4
  have hsame4_0 : SameOutside m0.dmem st4.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame4_3b p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame3_0 p hp']
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hsav4.2.2 p (by rw [hd3b]; exact hke3 p hp')
  have hsp4 : st4.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav4.2.1).trans hsp3b
  have hpc4 : st4.pc = Host.addrOf (k + VerifyBytes.b4Offset) := by
    rw [hpc4a, Nat.add_assoc, VerifyBytes.b3_next]
  have hcal4 : ∀ r, calleeSaved r = true → st4.data.regs.getXReg r = st0b.data.regs.getXReg r := fun r hr =>
    (hsav4.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm3b' (show (init []).reg r = some (.reg r) by cases r <;> rfl) (by cases r <;> simp [calleeSaved] at hr ⊢ <;> rfl)).trans (hcal3 r hr))
  -- Assemble all 120 bytes at `[frm+552..672)` in `st4`
  have hsame4_0b : SameOutside st0b.data.dmem st4.data.dmem (InRange (frm + 572#64) 100) := fun p hp' => by
    have h4 : ¬ InRange (frm + 632#64) 40 p := fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
    have h3 : ¬ InRange (frm + 612#64) 20 p := fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
    have h2 : ¬ InRange (frm + 592#64) 20 p := fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
    have h1 : ¬ InRange (frm + 572#64) 20 p := fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)
    rw [hsame4_3b p h4, hsame3_2b p h3, hsame2_1b p h2, hsame1_0b p h1]
  have h120_4 : BytesAt st4.data.dmem (frm + 552#64)
      (slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB) := by
    have hrand4 : BytesAt st4.data.dmem (frm + 552#64) (slice sigB 4 20) :=
      bytesAt_preserve_range hsame4_0b hrandB0b fun j hj hIn => by
        rw [slice_len sigB (by omega)] at hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
    have hpp4 : BytesAt st4.data.dmem (frm + 572#64) (slice pkB 0 20) := by
      have hsame4_1 : SameOutside st1.data.dmem st4.data.dmem (InRange (frm + 592#64) 80) := fun p hp' => by
        rw [hsame4_3b p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
            hsame3_2b p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
            hsame2_1b p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
      exact bytesAt_preserve_range hsame4_1 hppB1 fun j hj hIn => by
        rw [slice_len pkB (by omega)] at hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
    have hroot4 : BytesAt st4.data.dmem (frm + 592#64) (slice pkB 20 20) := by
      have hsame4_2 : SameOutside st2.data.dmem st4.data.dmem (InRange (frm + 612#64) 60) := fun p hp' => by
        rw [hsame4_3b p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega)),
            hsame3_2b p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))]
      exact bytesAt_preserve_range hsame4_2 hrootB2 fun j hj hIn => by
        rw [slice_len pkB (by omega)] at hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
    have hfr4 : BytesAt st4.data.dmem (frm + 612#64) EthXmss.Model.Xmss.frame :=
      bytesAt_preserve_range hsame4_3b hfrB3 fun j hj hIn => by
        have hj20 : j < 20 := by simpa [EthXmss.Model.Xmss.frame, context] using hj
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
    have h1 := bytesAt_append hrand4 (by rw [slice_len sigB (by omega), addr_add]; exact hpp4)
    have h2 := bytesAt_append h1 (by rw [List.length_append, slice_len sigB (by omega), slice_len pkB (by omega), addr_add]; exact hroot4)
    have h3 := bytesAt_append h2 (by rw [List.length_append, List.length_append, slice_len sigB (by omega), slice_len pkB (by omega), slice_len pkB (by omega), addr_add]; exact hfr4)
    exact bytesAt_append h3 (by rw [List.length_append, List.length_append, List.length_append, slice_len sigB (by omega), slice_len pkB (by omega), slice_len pkB (by omega), show EthXmss.Model.Xmss.frame.length = 20 by decide, addr_add]; exact hmsgB4)
  -- 7. b4 + Call 5: `memcpy(frm+2296, frm+552, 120)`, setting `X19 = frm + 2296`
  refine exec_at (infix_of VerifyBytes.b4_in_code (by decide) hp) vb_b4 (Env.wf_nil _) hpc4 (match_nil _)
    fun st4b hm4b' hpc4b => ?_
  have hd4b : st4b.data.dmem = st4.data.dmem := hm4b'.dmem_eq (Env.wf_nil _) rfl
  have hsp4b : st4b.data.regs.SP.toBitVec = frm := hm4b'.sp.trans hsp4
  have hx0_4b : st4b.data.regs.X0.toBitVec = frm + 2296#64 := by
    change (st4b.data.regs.getXReg .X0).toBitVec = _
    rw [hm4b'.regs .X0 _ rfl]; change BinOp.apply .add .W64 st4.data.regs.SP.toBitVec 2296#64 = _
    rw [add_w64_eq, hsp4]
  have hx1_4b : st4b.data.regs.X1.toBitVec = frm + 552#64 := by
    change (st4b.data.regs.getXReg .X1).toBitVec = _
    rw [hm4b'.regs .X1 _ rfl]; change BinOp.apply .add .W64 st4.data.regs.SP.toBitVec 552#64 = _
    rw [add_w64_eq, hsp4]
  have hx2_4b : st4b.data.regs.X2.toBitVec = 120#64 := hm4b'.regs .X2 _ rfl
  have hx19_4b : st4b.data.regs.X19.toBitVec = frm + 2296#64 := by
    change (st4b.data.regs.getXReg .X19).toBitVec = _
    rw [hm4b'.regs .X19 _ rfl]; change BinOp.apply .add .W64 st4.data.regs.SP.toBitVec 2296#64 = _
    rw [add_w64_eq, hsp4]
  have hmc5Pre : MemcpyPre st4b.data := by
    unfold MemcpyPre; rw [hd4b, hx0_4b, hx1_4b, show st4b.data.regs.X2.toNat = 120 by
      have := congrArg BitVec.toNat hx2_4b; simpa [UInt64.toNat_toBitVec] using this]
    refine ⟨mapInFrm 2296 120 (by omega) hke4, mapInFrm 552 120 (by omega) hke4,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc4b hmemcpy hmc5Pre fun st5 hpc5a hmc5Post => ?_
  obtain ⟨_, hcpy5, hsame5_4b, hsav5⟩ := hmc5Post
  have hx2_4bN : st4b.data.regs.X2.toNat = 120 := by
    have := congrArg BitVec.toNat hx2_4b; simpa [UInt64.toNat_toBitVec] using this
  rw [hd4b, hx0_4b, hx1_4b, hx2_4bN] at hcpy5; rw [hd4b, hx0_4b, hx2_4bN] at hsame5_4b
  have h120_5 : BytesAt st5.data.dmem (frm + 2296#64)
      (slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB) := by
    have hlen120 : (slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB).length = 120 := by
      simp [slice_len sigB (show 4 + 20 ≤ sigB.length by omega), slice_len pkB (show 0 + 20 ≤ pkB.length by omega),
        slice_len pkB (show 20 + 20 ≤ pkB.length by omega), show EthXmss.Model.Xmss.frame.length = 20 by decide, hmsgL]
    have hsrc := bytesOf_of_bytesAt h120_4
    rw [hlen120] at hsrc; rwa [hsrc] at hcpy5
  have hsame5_0 : SameOutside m0.dmem st5.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame5_4b p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame4_0 p hp']
  have hke5 : Kept m0.dmem st5.data.dmem := fun p hp' => hsav5.2.2 p (by rw [hd4b]; exact hke4 p hp')
  have hsp5 : st5.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav5.2.1).trans hsp4b
  have hpc5 : st5.pc = Host.addrOf (k + VerifyBytes.b5Offset) := by
    rw [hpc5a, Nat.add_assoc, VerifyBytes.b4_next]
  have hcal5 : ∀ r, calleeSaved r = true → r ≠ .X19 → st5.data.regs.getXReg r = st0b.data.regs.getXReg r := fun r hr hne =>
    (hsav5.1 r hr).trans ((Match.reg_eq (r := r) (match_nil _) hm4b' (show (init []).reg r = some (.reg r) by cases r <;> rfl) (by cases r <;> (first | exact absurd rfl hne | simp [calleeSaved] at hr ⊢) <;> rfl)).trans (hcal4 r hr))
  have hx19_5 : st5.data.regs.X19.toBitVec = frm + 2296#64 := (congrArg UInt64.toBitVec (hsav5.1 .X19 (by decide))).trans hx19_4b
  -- 8. b5 + Call 6: store `sig[0..4]` at `[frm+2416..2420)`, `bl hash(frm+2640, frm+2296)`
  let env5 := Env.ofMachine st5.data [(frm, 2768)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨mapped_frm hstk hke5, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm5 : Match env5 sFrm st5.data := match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
    (hsp5.trans (BitVec.add_zero _).symm) trivial trivial trivial trivial
  refine exec_at (infix_of VerifyBytes.b5_in_code (by decide) hp) vb_b5 hwf5 hpc5 hm5
    fun st5b hm5b' hpc5b => ?_
  have hsame5b_5 : SameOutside st5.data.dmem st5b.data.dmem (InRange (frm + 2416#64) 4) := fun p hp' => by
    by_cases hIn : InRange frm 2768 p
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 2768, p = frm + BitVec.ofNat 64 j := by
        rw [inRange_iff hfrmNw] at hIn
        refine ⟨p.toNat - frm.toNat, by omega, ?_⟩
        apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
      have hne4 : ¬ (2416 ≤ j ∧ j < 2420) := fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
      exact mem_of_miss hm5b' (r := 0) (i := j) rfl hj
        (by dsimp only; simp only [findWrite, true_and]; split_ifs <;> first | rfl | omega)
    · exact same_region hm5b' hwf5 (r := 0) rfl (by decide) p hIn
  have hsame5b_0 : SameOutside m0.dmem st5b.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame5b_5 p (fun hIn => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at hIn; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame5_0 p hp']
  have hke5b : Kept m0.dmem st5b.data.dmem := fun p hp' => hm5b'.kept hwf5 p (hke5 p hp')
  have hsp5b : st5b.data.regs.SP.toBitVec = frm := hm5b'.sp.trans (BitVec.add_zero _)
  have hx0_5b : st5b.data.regs.X0.toBitVec = frm + 2640#64 := by
    change (st5b.data.regs.getXReg .X0).toBitVec = _; rw [hm5b'.regs .X0 _ rfl]; rfl
  have hx1_5b : st5b.data.regs.X1.toBitVec = frm + 2296#64 := by
    change (st5b.data.regs.getXReg .X1).toBitVec = _; rw [hm5b'.regs .X1 _ rfl]; rfl
  have hx21_5b : st5b.data.regs.X21.toBitVec = frm + 2640#64 := by
    change (st5b.data.regs.getXReg .X21).toBitVec = _; rw [hm5b'.regs .X21 _ rfl]; rfl
  have h124_5b : BytesAt st5b.data.dmem (frm + 2296#64)
      (digestInput (slice sigB 4 20) (slice pkB 0 20) (slice pkB 20 20) (u32Of (slice sigB 0 4).reverse) msgB) := by
    rw [← digest_input_eq hsigL]
    have h120' : BytesAt st5b.data.dmem (frm + 2296#64)
        (slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB) :=
      bytesAt_preserve_range hsame5b_5 h120_5 fun j hj hIn => by
        have hj120 : j < 120 := by
          simp [slice_len sigB (show 4 + 20 ≤ sigB.length by omega), slice_len pkB (show 0 + 20 ≤ pkB.length by omega),
            slice_len pkB (show 20 + 20 ≤ pkB.length by omega), show EthXmss.Model.Xmss.frame.length = 20 by decide, hmsgL] at hj; omega
        rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hIn; omega
    have h4 : BytesAt st5b.data.dmem (frm + 2416#64) (slice sigB 0 4) := fun j hj => by
      have hj4 : j < 4 := by rw [slice_len sigB (by omega)] at hj; exact hj
      rw [addr_add, slice_get sigB (by omega) hj4]
      have h24 : st5.data.regs.X24.toBitVec = BitVec.ofNat 64 (sigB.getD 0 0).toNat := (congrArg UInt64.toBitVec (hcal5 .X24 (by decide) (by decide))).trans hx24_0b
      have h21 : st5.data.regs.X21.toBitVec = BitVec.ofNat 64 (sigB.getD 1 0).toNat := (congrArg UInt64.toBitVec (hcal5 .X21 (by decide) (by decide))).trans hx21_0b
      have h23 : st5.data.regs.X23.toBitVec = BitVec.ofNat 64 (sigB.getD 2 0).toNat := (congrArg UInt64.toBitVec (hcal5 .X23 (by decide) (by decide))).trans hx23_0b
      have h25 : st5.data.regs.X25.toBitVec = BitVec.ofNat 64 (sigB.getD 3 0).toNat := (congrArg UInt64.toBitVec (hcal5 .X25 (by decide) (by decide))).trans hx25_0b
      have hget : ∀ t (ht : t < 4), sigB.getD t 0 = sigB[t]'(by omega) := fun t ht => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < sigB.length by omega)]
      interval_cases j
      · rw [mem_of_hit hm5b' (r := 0) (i := 2416) (v := .reg .X24) (t := 0) rfl (by decide) rfl]
        change some (byteOf st5.data.regs.X24.toBitVec 0) = _; rw [h24, byteOf_u8]; exact congrArg some (hget 0 (by decide))
      · rw [mem_of_hit hm5b' (r := 0) (i := 2417) (v := .reg .X21) (t := 0) rfl (by decide) rfl]
        change some (byteOf st5.data.regs.X21.toBitVec 0) = _; rw [h21, byteOf_u8]; exact congrArg some (hget 1 (by decide))
      · rw [mem_of_hit hm5b' (r := 0) (i := 2418) (v := .reg .X23) (t := 0) rfl (by decide) rfl]
        change some (byteOf st5.data.regs.X23.toBitVec 0) = _; rw [h23, byteOf_u8]; exact congrArg some (hget 2 (by decide))
      · rw [mem_of_hit hm5b' (r := 0) (i := 2419) (v := .reg .X25) (t := 0) rfl (by decide) rfl]
        change some (byteOf st5.data.regs.X25.toBitVec 0) = _; rw [h25, byteOf_u8]; exact congrArg some (hget 3 (by decide))
    exact bytesAt_append h120' (by
      have hlen120 : (slice sigB 4 20 ++ slice pkB 0 20 ++ slice pkB 20 20 ++ EthXmss.Model.Xmss.frame ++ msgB).length = 120 := by
        simp [slice_len sigB (show 4 + 20 ≤ sigB.length by omega), slice_len pkB (show 0 + 20 ≤ pkB.length by omega),
          slice_len pkB (show 20 + 20 ≤ pkB.length by omega), show EthXmss.Model.Xmss.frame.length = 20 by decide, hmsgL]
      rw [hlen120, addr_add]; exact h4)
  -- Call `hash(frm+2640, frm+2296)`
  have hhs : Hash.hashStack = 640 := rfl
  have hsbHash : stackBelow st5b.data Hash.hashStack = sb := by
    apply BitVec.eq_of_toNat_eq; unfold stackBelow; rw [hsp5b, sub_toNat (by omega)]; omega
  have hhashPre : Hash.HashPre st5b.data := by
    unfold Hash.HashPre; rw [hx0_5b, hx1_5b, hsbHash]
    refine ⟨stackOk_at_frm (by decide) hstk hke5b hsp5b,
      ⟨bytesAt_preserve_range hsame5b_0 hrcB fun j hj hIn => by
          have hj192 : j < 192 := by rw [show rcBytes.length = 192 by decide +kernel] at hj; exact hj
          unfold Apart at hrcAp; change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ xmssRcAddr.toNat at hrcAp
          rw [inRange_iff hsbNw, add_toNat (by omega)] at hIn; omega,
        hrcNw,
        by unfold Apart at hrcAp ⊢; change xmssRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 3408 ≤ xmssRcAddr.toNat at hrcAp; omega⟩,
      mapInFrm 2296 124 (by omega) hke5b, by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega)]; omega,
      mapInFrm 2640 32 (by omega) hke5b, by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc5b hhash hhashPre fun st6 hpc6a hhashPost => ?_
  obtain ⟨hmd6, hsame6_5b, hsav6⟩ := hhashPost
  rw [hx0_5b, hx1_5b] at hmd6; rw [hx0_5b, hsbHash] at hsame6_5b
  set md := messageDigest (slice sigB 4 20) (slice pkB 0 20) (slice pkB 20 20) (u32Of (slice sigB 0 4).reverse) msgB
  have hmdB6 : BytesAt st6.data.dmem (frm + 2640#64) md := by
    have hlen124 : (digestInput (slice sigB 4 20) (slice pkB 0 20) (slice pkB 20 20) (u32Of (slice sigB 0 4).reverse) msgB).length = 124 := by
      rw [← digest_input_eq hsigL]
      simp [slice_len sigB (show 4 + 20 ≤ sigB.length by omega), slice_len pkB (show 0 + 20 ≤ pkB.length by omega),
        slice_len pkB (show 20 + 20 ≤ pkB.length by omega), slice_len sigB (show 0 + 4 ≤ sigB.length by omega),
        show EthXmss.Model.Xmss.frame.length = 20 by decide, hmsgL]
    have hsrc := bytesOf_of_bytesAt h124_5b
    rw [hlen124] at hsrc; rwa [hsrc] at hmd6
  have hsame6_0 : SameOutside m0.dmem st6.data.dmem (InRange sb verifyBytesStack) := fun p hp' => by
    rw [hsame6_5b p (by rintro (h32 | h640)
                        · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h32; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)
                        · exact hp' (by rw [inRange_iff (by omega)] at h640; change InRange sb 3408 p; rw [inRange_iff hsbNw]; omega)),
        hsame5b_0 p hp']
  have hke6 : Kept m0.dmem st6.data.dmem := fun p hp' => hsav6.2.2 p (hke5b p hp')
  have hsp6 : st6.data.regs.SP.toBitVec = frm := (congrArg UInt64.toBitVec hsav6.2.1).trans hsp5b
  have hpc6 : st6.pc = Host.addrOf (k + VerifyBytes.b6Offset) := by
    rw [hpc6a, Nat.add_assoc, VerifyBytes.b5_next]
  -- Preserve `FrameSaved`, `sigW`, `idxB` from `st0b` to `st6`
  have hsame6_0b_keep : ∀ o, (2672 ≤ o ∧ o < 2768) ∨ (440 ≤ o ∧ o < 472) →
      st6.data.dmem.get? (frm + BitVec.ofNat 64 o) = st0b.data.dmem.get? (frm + BitVec.ofNat 64 o) := by
    intro o ho
    rw [hsame6_5b _ (by rintro (h32 | h640)
                        · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h32; omega
                        · rw [inRange_iff (by omega), add_toNat (by omega)] at h640; omega),
        hsame5b_5 _ (fun h => by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega),
        hsame5_4b _ (fun h => by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega),
        hsame4_0b _ (fun h => by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h; omega)]
  have hfs6 : FrameSaved m0 st6.data.dmem := by
    have hlift : ∀ {o : Nat} {v : BitVec 64}, (2672 ≤ o ∧ o + 8 ≤ 2768) ∨ (456 ≤ o ∧ o + 8 ≤ 464) →
        WordAt st0b.data.dmem (frm + BitVec.ofNat 64 o) v →
        WordAt st6.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o v} ho hw j hj => by
      simp only [List.length_map, List.length_range] at hj
      rw [addr_add, hsame6_0b_keep (o + j) (by omega), ← addr_add]; exact hw j (by simp [hj])
    obtain ⟨w29, w30, w28, w27, w26, w25, w24, w23, w22, w21, w20, w19, wOut⟩ := hfs0b
    exact ⟨hlift (by omega) w29, hlift (by omega) w30, hlift (by omega) w28, hlift (by omega) w27,
      hlift (by omega) w26, hlift (by omega) w25, hlift (by omega) w24, hlift (by omega) w23,
      hlift (by omega) w22, hlift (by omega) w21, hlift (by omega) w20, hlift (by omega) w19,
      hlift (by omega) wOut⟩
  have hsigW6 : WordAt st6.data.dmem (frm + 440#64) sig := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame6_0b_keep (440 + j) (by omega), ← addr_add]; exact hsigW0b j (by simp [hj])
  have hidxB6 : BytesAt st6.data.dmem (frm + 468#64) (EthXmss.Model.Arm.bytesOf m0.dmem sig 4) := by
    rw [hsigBytes4]
    intro j hj
    have hj4 : j < 4 := by rw [slice_len sigB (by omega)] at hj; exact hj
    rw [addr_add, hsame6_0b_keep (468 + j) (by omega), ← addr_add]; exact hidxB0b j hj
  -- 9. b6 (`mov x8, xzr`) -> `.LBB8_1` (`b7` loop)
  refine exec_at (infix_of VerifyBytes.b6_in_code (by decide) hp) vb_b6 (Env.wf_nil _) hpc6 (match_nil _)
    fun st7 hm7' hpc7 => ?_
  have hd7 : st7.data.dmem = st6.data.dmem := hm7'.dmem_eq (Env.wf_nil _) rfl
  have hpc7' : st7.pc = Host.addrOf (k + VerifyBytes.b7Offset) := by
    simp only [PcOk] at hpc7; rw [hpc7, Nat.add_assoc, VerifyBytes.b6_next]
  have hx19_7 : st7.data.regs.X19.toBitVec = frm + 2296#64 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X19) (match_nil _) hm7' rfl rfl)).trans
      ((congrArg UInt64.toBitVec (hsav6.1 .X19 (by decide))).trans
        ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X19) hm5 hm5b' rfl rfl)).trans hx19_5))
  have hx20_7 : st7.data.regs.X20.toBitVec = pk :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) (match_nil _) hm7' rfl rfl)).trans
      ((congrArg UInt64.toBitVec (hsav6.1 .X20 (by decide))).trans
        ((congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) hm5 hm5b' rfl rfl)).trans
          ((congrArg UInt64.toBitVec (hcal5 .X20 (by decide) (by decide))).trans hx20_0b)))
  have hx21_7 : st7.data.regs.X21.toBitVec = frm + 2640#64 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X21) (match_nil _) hm7' rfl rfl)).trans
      ((congrArg UInt64.toBitVec (hsav6.1 .X21 (by decide))).trans hx21_5b)
  have hloop := unpack_loop_spec hp (md := md) (by exact XmssModel.length_hashBytes _) hstk 20 0 rfl (by decide) st7
    ⟨hpc7', by omega, hm7'.sp.trans hsp6, hm7'.regs .X8 _ rfl, hx19_7, hx20_7, hx21_7,
      hd7 ▸ hfs6, hd7 ▸ hsigW6, hd7 ▸ hidxB6, hd7 ▸ hmdB6, fun j hj => by omega,
      hd7 ▸ hsame6_0, hd7 ▸ hke6⟩
  exact Eventually.mono hloop fun st' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h1, h2, h3, h4, h5, hsigBytes4 ▸ h6, h7, h8, h9⟩

end

end EthXmss.Proofs.Arm.VerifyBytes

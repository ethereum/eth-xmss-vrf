module

public import EthVRF.Proofs.X64.VrfVerifyBlocks
public import EthVRF.Proofs.X64.Shake256
public import EthVRF.Statements.X64
public import EthXmss.Proofs.Elf.X64.Restrict
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Verified x86-64 `vrf_verify` for leanVRF

Proves:
- `verify_correct`: full-memory functional correctness, write framing (2,560-byte stack only),
  System V callee-saved register, `zmms`, and `df` preservation against `LeanVrf.verify`.
- `verify_confined`: read/write confinement to the declared stack, inputs, `.rodata` tables,
  and GOT slots (`memcpy`, `memset`, `memcmp`).
-/

namespace EthVRF.Proofs.X64.VrfVerify

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.KeccakF
open EthVRF.Proofs.X64.Update EthVRF.Proofs.X64.Shake256 EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.X64

public section

private theorem b0a_in_code : b0a.IsInfixAt VrfVerify.code VrfVerify.entryOffset := by
  have h : b0a ++ b0b = VrfVerify.b0 := List.take_append_drop _ _
  have hinf := VrfVerify.b0_in_code
  rw [← h] at hinf
  exact (List.IsInfixAt.append hinf).1

private theorem b0b_in_code : b0b.IsInfixAt VrfVerify.code (VrfVerify.entryOffset + b0a.length) := by
  have h : b0a ++ b0b = VrfVerify.b0 := List.take_append_drop _ _
  have hinf := VrfVerify.b0_in_code
  rw [← h] at hinf
  exact (List.IsInfixAt.append hinf).2

private theorem b0b_next : VrfVerify.entryOffset + b0a.length + b0b.length = VrfVerify.b1Offset := by
  decide

private theorem leafDomainBytes_eq : leafDomainBytes = LeanVrf.leafDomain := by decide

private theorem roundConstsBytes_eq : roundConstsBytes = rcBytes := by
  have : roundConstsBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC := by
    decide +kernel
  exact this

private theorem roundConstsBytes_length : roundConstsBytes.length = 192 := by
  rw [roundConstsBytes_eq]
  show (Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC).length = 192
  rw [Native.Keccak.Proof.length_wordsBytes]; rfl

private theorem same_region_sub [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz lo len : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : lo + len ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ lo + len)) = true) :
    SameOutside env.mem0 m.dmem (InRange (base + BitVec.ofNat 64 lo) len) := by
  have hnwBase : NoWrap base sz := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    apply hp
    unfold NoWrap at hnwBase
    rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
    omega

private theorem same_region2 [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz hi1 lo2 len2 : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : hi1 ≤ sz ∧ lo2 + len2 ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧ (w.off + w.n ≤ hi1 ∨ (lo2 ≤ w.off ∧ w.off + w.n ≤ lo2 + len2)))) = true) :
    SameOutside env.mem0 m.dmem (fun p => InRange base hi1 p ∨ InRange (base + BitVec.ofNat 64 lo2) len2 p) := by
  have hnwBase : NoWrap base sz := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    unfold NoWrap at hnwBase
    rcases hall.2 with hlo | ⟨hlo2, hhi2⟩
    · exact hp (.inl (by rw [inRange_iff (by omega)]; omega))
    · exact hp (.inr (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))

theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) = byteOf x i := by
  rw [byteOf_mod]; exact wordBytes_getElem x hi

private theorem retOf_of_bytesAt_retAddr {m : MachineData} {retAddr : Int64}
    (hRet : BytesAt m.dmem (rspOf m) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec))) :
    retOf m = retAddr := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (retAddr.toBitVec.toNat : Int) := by
    have h1 := loadInt_of_get? m.dmem (rspOf m) 8 (fun i => byteOf retAddr.toBitVec i) (by
      intro i hi
      have hb := hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
      rwa [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at hb)
    have h2 := ofBytes_byteOf retAddr.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- Copy 5 consecutive 8-byte words from region `rSrc` offset `srcOff` to region 0 offset `dstOff`. -/
private theorem copy40_words [Labels] {env : Env} {S : SState} {m : MachineData}
    {rSrc : Nat} {srcBase dstBase : BitVec 64} {srcSz dstSz srcOff dstOff : Nat} {bs : List UInt8}
    (hm : Match env S m)
    (hr0 : env.regions[0]? = some (dstBase, dstSz))
    (hrS : env.regions[rSrc]? = some (srcBase, srcSz))
    (hsz : dstOff + 40 ≤ dstSz)
    (hlen : bs.length = 40)
    (hsrc : BytesAt env.mem0 (srcBase + BitVec.ofNat 64 srcOff) bs)
    (hfo : ∀ j < 5, firstOverlap 0 (dstOff + 8 * j) 8 S.mem =
      some ⟨0, dstOff + 8 * j, 8, .load rSrc (srcOff + 8 * j) 8⟩) :
    BytesAt m.dmem (dstBase + BitVec.ofNat 64 dstOff) bs := by
  intro i hi
  rw [hlen] at hi
  set j := i / 8
  set t := i % 8
  have hj : j < 5 := by omega
  have ht : t < 8 := by omega
  have hbw := wordAt_write hm hr0 (o := dstOff + 8 * j) (by omega) (hfo j hj) t (by simp [ht])
  simp only [List.getElem_map, List.getElem_range] at hbw
  rw [addr_add, show dstOff + 8 * j + t = dstOff + i by omega, ← addr_add] at hbw
  rw [hbw]; congr 1
  change byteOf (env.load rSrc (srcOff + 8 * j) 8) t = bs[i]
  rw [byteOf_load ht (by decide)]
  have hbase : env.base rSrc = srcBase := by simp [Env.base, hrS]
  rw [hbase, show srcBase + BitVec.ofNat 64 (srcOff + 8 * j + t) =
        srcBase + BitVec.ofNat 64 srcOff + BitVec.ofNat 64 i by
    rw [addr_add]; congr 2; omega]
  rw [hsrc i (by rw [hlen]; exact hi), Option.getD_some]

private theorem testb1_eq_bit0 (x : BitVec 64) :
    (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x 1#64) 0#64) = (x.toNat % 2 == 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have h1 : (BitVec.setWidth 8 (1#64)).toNat = 1 := rfl
  have h0 : (BitVec.setWidth 8 (0#64)).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h1, h0, Nat.and_one_is_mod] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h1, h0, Nat.and_one_is_mod]
    omega

private theorem shr1_iter (slot : BitVec 64) (lvl : Nat) :
    BinOp.apply .shr .W64 (slot >>> lvl) 1#64 = slot >>> (lvl + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, EthXmss.Model.X64.KeccakF.shiftCount_lit (by decide : 1 < 64)]
  apply BitVec.eq_of_toNat_eq
  change ((slot >>> lvl) >>> 1).toNat = (slot >>> (lvl + 1)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_one, Nat.pow_succ]

private theorem sete_low32_eq (x : BitVec 64) :
    BinOp.apply .merge .W8 0#64
      (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0#64 then 1#64 else 0#64) =
    if low .W32 x = 0#32 then 1#64 else 0#64 := by
  have hcond : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0#64 = decide (low .W32 x = 0#32) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, beq_iff_eq]
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
  rw [hcond]
  by_cases hz : low .W32 x = 0#32
  · simp [hz]; decide
  · simp [hz]; decide

private theorem bytesAt_wordAt_slot (slot : BitVec 64) {d : DataMem} {a : BitVec 64}
    (h : WordAt d a slot) :
    BytesAt d a (LeanVrf.littleEndian 8 slot.toNat) := by
  have hle : LeanVrf.littleEndian 8 slot.toNat =
      EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec slot) := by
    simpa [UInt64.toNat_ofBitVec] using littleEndian_8_eq_wordBytes (UInt64.ofBitVec slot)
  rw [hle]
  intro i hi
  have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
  rw [wordBytes_getElem_eq_byteOf slot hi8]
  have hb := h i (by simp [hi8])
  simpa [List.getElem_map, List.getElem_range] using hb

private theorem bytesOf_eq_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hb : BytesAt d a bs) (hl : bs.length = n) :
    EthXmss.Model.X64.bytesOf d a n = bs := by
  apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf, hl])
  intro i hi1 hi2
  simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hb i hi2, Option.getD_some]

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSize : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSize)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSize :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

variable [Host]

/-- Loop invariant at `.LVrfVerify_1` (`b3`) before level `lvl < 32`. -/
private structure ClimbInv (m0 : MachineData) (k : Nat)
    (pk : List UInt8) (proof : List UInt8) (lvl : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b3Offset)
  lt : lvl < 32
  rsp : st.data.regs.get64 .rsp = stackBelow m0 1544
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rsi >>> lvl
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (40 * lvl)
  r13 : st.data.regs.get64 .r13 = stackBelow m0 1544 + 96#64
  r14 : st.data.regs.get64 .r14 = stackBelow m0 1544 + 48#64
  r15 : st.data.regs.get64 .r15 = stackBelow m0 1544 + 8#64
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp
  cur : BytesAt st.data.dmem (stackBelow m0 1544 + 96#64)
    (climbTo (LeanVrf.leaf (proof.take 40) (m0.regs.get64 .rsi).toNat) (m0.regs.get64 .rsi).toNat proof lvl)
  pkCopy : BytesAt st.data.dmem (stackBelow m0 1544 + 144#64) pk
  sibs : BytesAt st.data.dmem (stackBelow m0 1544 + 184#64) (proof.drop 40)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 1544 + 1504#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1512#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1520#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1528#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1536#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

/-- State at `b5` after all 32 climb iterations. -/
private structure AfterClimb (m0 : MachineData) (k : Nat)
    (pk : List UInt8) (proof : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b5Offset)
  rsp : st.data.regs.get64 .rsp = stackBelow m0 1544
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp
  root : BytesAt st.data.dmem (stackBelow m0 1544 + 96#64)
    (climbTo (LeanVrf.leaf (proof.take 40) (m0.regs.get64 .rsi).toNat) (m0.regs.get64 .rsi).toNat proof 32)
  pkCopy : BytesAt st.data.dmem (stackBelow m0 1544 + 144#64) pk
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 1544 + 1504#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1512#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1520#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1528#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 1544 + 1536#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

variable {k : Nat}

/-- Phase 1: prologue (`b0a`, `b0b`), copy 1,280 sibling bytes (`memcpy`), copy 40-byte secret +
build leaf `parts` (`b1`), leaf `shake256`, and copy leaf into `current` (`b2`), reaching `ClimbInv 0`. -/
private theorem setup_phase (hp : Placed VrfVerify.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hshake : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hpre : VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr) :
    Eventually (step1 Host.exe) (ClimbInv m0 k pkBytes.toList proofBytes.toList 0)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨hstk, -, ⟨hldB, hldNw, hldAp⟩, ⟨hrcB, hrcNw, hrcAp⟩,
          ⟨hpkB, hpkNw, hpkAp⟩, ⟨hpfB, hpfNw, hpfAp⟩, hgot⟩ := id hpre
  dsimp only [EthXmss.Model.X64.reg] at hpkB hpkNw hpkAp hpfB hpfNw hpfAp
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hldLen : leafDomainBytes.length = 8 := by decide
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpkLen] at hpkNw hpkAp
  rw [hpfLen] at hpfNw hpfAp
  rw [hldLen] at hldNw hldAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hldAp hrcAp hpkAp hpfAp hgot
  have hsp2560 : 2560 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let pkPtr := m0.regs.get64 .rdi
  let slot := m0.regs.get64 .rsi
  let pfPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 1552
  let frm := stackBelow m0 1544
  have hspSb : (rspOf m0).toNat = sb.toNat + 2560 := by
    have := sub_toNat hsp2560; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 1008 := by
    have := sub_toNat (a := rspOf m0) (n := 1552) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 1016 := by
    have := sub_toNat (a := rspOf m0) (n := 1544) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 2568 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 1560 := by unfold NoWrap; omega
  have hsbNw2560 : NoWrap sb 2560 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 1560 := fun i hi => by
    have := hstk.2.2 (1008 + i) (by show 1008 + i < 2560 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 2560 + BitVec.ofNat 64 (1008 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (1008 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hpkAp' : pkPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ pkPtr.toNat := hpkAp
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ pfPtr.toNat := hpfAp
  have hldAp' : leafDomainAddr.toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ leafDomainAddr.toNat := hldAp
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ roundConstsAddr.toNat := hrcAp
  have hgotApartB0 : ∀ l ∈ (["memcpy", "memset", "memcmp"] : List Label), Apart b0 1560 (gotAddr l) 8 := fun l hl => by
    have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
    unfold Apart; omega
  have hpkMap0 : Mapped m0.dmem pkPtr 40 := fun i hi => by
    have := hpkB i (by rw [hpkLen]; exact hi); rw [this]; rfl
  rw [hp.label VrfVerify.entry_at]
  -- Step 1a: b0a (prologue + copy 40B pk to [frm+144, frm+184) + args for memcpy)
  let env0a := Env.ofMachine m0 [(b0, 1560), (pkPtr, 40)]
  have hwf0a : env0a.WF := Env.wf_of ⟨⟨hb0Map0, hb0Nw⟩, ⟨hpkMap0, hpkNw⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm0a : Match env0a startB0a m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = b0 + BitVec.ofInt 64 1552 by
          rw [show BitVec.ofInt 64 1552 = BitVec.ofNat 64 1552 from rfl]
          dsimp only [b0, stackBelow]; exact (BitVec.sub_add_cancel _ _).symm,
       (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0a_in_code (by decide) hp) vrf_b0a hwf0a nofun hm0a fun st0a hm0a' hpc0a => ?_
  have hb0a_0 : env0a.regions[0]? = some (b0, 1560) := rfl
  have hb0a_1 : env0a.regions[1]? = some (pkPtr, 40) := rfl
  have hsame0a : SameOutside m0.dmem st0a.data.dmem (InRange b0 1552) :=
    same_region hm0a' hwf0a hb0a_0 (by decide) (by decide)
  have hsame0aS : SameOutside m0.dmem st0a.data.dmem (InRange sb 2560) := fun p hp' =>
    hsame0a p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw2560]; omega))
  have hke0a : Kept m0.dmem st0a.data.dmem := hm0a'.kept hwf0a
  have hpc0b : st0a.pc = Host.addrOf (k + (VrfVerify.entryOffset + b0a.length)) := by
    simp only [PcOk] at hpc0a; rw [hpc0a, Nat.add_assoc]
  have hrsp0a : st0a.data.regs.get64 .rsp = frm := (hm0a'.regs .rsp _ rfl).trans hb0Add8
  have hrbx0a : st0a.data.regs.get64 .rbx = slot := hm0a'.regs .rbx _ rfl
  have hr14_0a : st0a.data.regs.get64 .r14 = pfPtr := hm0a'.regs .r14 _ rfl
  have hrbp0a : st0a.data.regs.get64 .rbp = m0.regs.get64 .rbp := hm0a'.regs .rbp _ rfl
  have hrdi0a : st0a.data.regs.get64 .rdi = frm + 184#64 := by
    have h' := hm0a'.regs .rdi _ rfl
    change st0a.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 192 at h'
    rw [h', show BitVec.ofInt 64 192 = BitVec.ofNat 64 192 from rfl, ← hb0Add8, addr_add]
  have hrsi0a : st0a.data.regs.get64 .rsi = pfPtr + 40#64 := by
    have h' := hm0a'.regs .rsi _ rfl
    change st0a.data.regs.get64 .rsi = BinOp.apply .add .W64 pfPtr 40#64 at h'
    simpa [BinOp.apply, low_W64, ext_W64] using h'
  have hrdx0a : st0a.data.regs.get64 .rdx = 1280#64 := hm0a'.regs .rdx _ rfl
  have hpkCopy0a : BytesAt st0a.data.dmem (frm + 144#64) pkBytes.toList := by
    rw [← hb0Add8, addr_add]
    exact copy40_words hm0a' hb0a_0 hb0a_1 (by decide) hpkLen
      (by show BytesAt m0.dmem (pkPtr + 0#64) pkBytes.toList; rwa [BitVec.add_zero])
      (fun j hj => by interval_cases j <;> rfl)
  have hslots0a :
      WordAt st0a.data.dmem (frm + 1504#64) (m0.regs.get64 .rbx) ∧
      WordAt st0a.data.dmem (frm + 1512#64) (m0.regs.get64 .r12) ∧
      WordAt st0a.data.dmem (frm + 1520#64) (m0.regs.get64 .r13) ∧
      WordAt st0a.data.dmem (frm + 1528#64) (m0.regs.get64 .r14) ∧
      WordAt st0a.data.dmem (frm + 1536#64) (m0.regs.get64 .r15) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← hb0Add8, addr_add]
      exact wordAt_of_eq (wordAt_write hm0a' hb0a_0 (by decide) rfl) rfl
  -- Step 1b: b0b (`callq *memcpy@GOTPCREL(%rip)`)
  have hgotMc0a : ∀ i < 8, st0a.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame0aS
    have hnwG : (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 := (hgot.1 "memcpy" (by simp)).2.1
    have hapG : (gotAddr "memcpy").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr "memcpy").toNat :=
      (hgot.1 "memcpy" (by simp)).2.2.1
    rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega
  let retAddr0 := Host.addrOf (k + (VrfVerify.entryOffset + b0a.length) + b0b.length)
  let env0b := Env.ofMachine st0a.data [(b0, 1560), (gotAddr "memcpy", 8)] (fun _ => 0) retAddr0.toBitVec
  have hwf0b : env0b.WF := Env.wf_of ⟨⟨fun i hi => hke0a _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨fun i hi => by show (st0a.data.dmem.get? _).isSome = true; rw [hgotMc0a i hi]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "memcpy" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (hgotApartB0 "memcpy" (by simp)))
  have hm0b : Match env0b startB0b st0a.data := by
    have hm := match_ofMachine (m := st0a.data) (regions := [(b0, 1560), (gotAddr "memcpy", 8)])
      (vars := fun _ => 0) (ret := retAddr0.toBitVec) (sregions := [1560, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcpy", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hrsp0a.trans hb0Add8.symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    show st0a.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memcpy").toBitVec i)
    rw [Nat.zero_add, hgotMc0a i hi]; exact GotAt.byte hgot (l := "memcpy") (by simp) hi
  refine exec_at (infix_of b0b_in_code (by decide) hp) vrf_b0b hwf0b (fun _ _ => rfl)
    hpc0b hm0b fun st0b hm0b' hpc0b' => ?_
  have hb0b_0 : env0b.regions[0]? = some (b0, 1560) := rfl
  have hsame0b_a : SameOutside st0a.data.dmem st0b.data.dmem (InRange b0 8) :=
    same_region hm0b' hwf0b hb0b_0 (by decide) (by decide)
  have hsame0b : SameOutside m0.dmem st0b.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame0b_a p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw2560]; omega)),
        hsame0aS p hp']
  have hke0b : Kept m0.dmem st0b.data.dmem := fun p hp' => hm0b'.kept hwf0b p (hke0a p hp')
  have hrsp0b : rspOf st0b.data = b0 := (hm0b'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi0b := (keep hm0b hm0b' .rdi rfl rfl).trans hrdi0a
  have hrsi0b := (keep hm0b hm0b' .rsi rfl rfl).trans hrsi0a
  have hrdx0b := (keep hm0b hm0b' .rdx rfl rfl).trans hrdx0a
  have hrbx0b := (keep hm0b hm0b' .rbx rfl rfl).trans hrbx0a
  have hr14_0b := (keep hm0b hm0b' .r14 rfl rfl).trans hr14_0a
  have hrbp0b := (keep hm0b hm0b' .rbp rfl rfl).trans hrbp0a
  -- Call memcpy(frm + 184, proof + 40, 1280)
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hmcPre : MemcpyPre st0b.data := by
    refine ⟨⟨by rw [hrsp0b]; omega, by rw [hrsp0b]; omega, fun i hi => by
        rw [hrsp0b, BitVec.sub_zero]; exact hke0b _ (hb0Map0 i (by omega))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st0b.data.dmem (st0b.data.regs.get64 .rdi) (st0b.data.regs.get64 .rdx).toNat
      rw [hrdi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl]; intro i hi
      rw [show frm + 184#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (192 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke0b _ (hb0Map0 (192 + i) (by omega))
    · show Mapped st0b.data.dmem (st0b.data.regs.get64 .rsi) (st0b.data.regs.get64 .rdx).toNat
      rw [hrsi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl]; intro i hi
      rw [addr_add]
      exact hke0b _ (by have := hpfB (40 + i) (by rw [hpfLen]; omega); rw [this]; rfl)
    · show NoWrap (st0b.data.regs.get64 .rdi) (st0b.data.regs.get64 .rdx).toNat
      rw [hrdi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · show NoWrap (st0b.data.regs.get64 .rsi) (st0b.data.regs.get64 .rdx).toNat
      rw [hrsi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · show Apart (st0b.data.regs.get64 .rdi) (st0b.data.regs.get64 .rdx).toNat
          (st0b.data.regs.get64 .rsi) (st0b.data.regs.get64 .rdx).toNat
      rw [hrdi0b, hrsi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl]; unfold Apart
      rw [add_toNat (by omega), add_toNat (by omega)]; omega
    · show Apart (st0b.data.regs.get64 .rdi) (st0b.data.regs.get64 .rdx).toNat (rspOf st0b.data) 8
      rw [hrdi0b, hrdx0b, hrsp0b, show (1280#64).toNat = 1280 from rfl]; unfold Apart
      rw [add_toNat (by omega)]; omega
  refine call_then hpc0b' hmemcpy hmcPre fun st1 hpc1 hrsp1 hmcPost => ?_
  obtain ⟨-, hsibs1', hsame1_0b, hsav1⟩ := hmcPost
  dsimp only [EthXmss.Model.X64.reg] at hsibs1' hsame1_0b
  rw [hrdi0b, hrsi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl] at hsibs1'
  rw [hrdi0b, hrdx0b, show (1280#64).toNat = 1280 from rfl] at hsame1_0b
  have hpc1' : st1.pc = Host.addrOf (k + VrfVerify.b1Offset) := by
    rw [hpc1, Nat.add_assoc, b0b_next]
  have hrsp1' : st1.data.regs.get64 .rsp = frm := by
    rw [show st1.data.regs.get64 .rsp = rspOf st1.data from rfl, hrsp1, hrsp0b, hb0Add8]
  have hrbx1 : st1.data.regs.get64 .rbx = slot := (hsav1.1 .rbx (by decide)).trans hrbx0b
  have hr14_1 : st1.data.regs.get64 .r14 = pfPtr := (hsav1.1 .r14 (by decide)).trans hr14_0b
  have hrbp1 : st1.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav1.1 .rbp (by decide)).trans hrbp0b
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2 p (hke0b p hp')
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame1_0b p (fun h => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
      rw [inRange_iff hsbNw2560]; omega)), hsame0b p hp']
  have hsibs1 : BytesAt st1.data.dmem (frm + 184#64) (proofBytes.toList.drop 40) := by
    have hsrc : EthXmss.Model.X64.bytesOf st0b.data.dmem (pfPtr + 40#64) 1280 = proofBytes.toList.drop 40 := by
      apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf, hpfLen])
      intro i hi1 hi2
      simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range, List.getElem_drop]
      have hi1280 : i < 1280 := by simpa [EthXmss.Model.X64.bytesOf] using hi1
      rw [addr_add, hsame0b _ (by rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega),
          hpfB (40 + i) (by rw [hpfLen]; omega), Option.getD_some]
    rwa [hsrc] at hsibs1'
  -- Step 2: b1 (copy 40B secret to [frm+1464, frm+1504), store slot at [frm+136], build 3-part slice at [frm+48], call shake256)
  have hsecMap1 : Mapped st1.data.dmem pfPtr 40 := fun i hi =>
    hke1 _ (by have := hpfB i (by rw [hpfLen]; omega); rw [this]; rfl)
  let retAddr1 := Host.addrOf (k + VrfVerify.b1Offset + VrfVerify.b1.length)
  let env1 := Env.ofMachine st1.data [(b0, 1560), (pfPtr, 40)] (fun _ => 0) retAddr1.toBitVec
  have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => hke1 _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨hsecMap1, by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm1 : Match env1 startB1 st1.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hrsp1'.trans hb0Add8.symm, hr14_1.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 hwf1 (fun _ _ => rfl)
    hpc1' hm1 fun st1b hm1' hpc1b => ?_
  have hb1_0 : env1.regions[0]? = some (b0, 1560) := rfl
  have hb1_1 : env1.regions[1]? = some (pfPtr, 40) := rfl
  have hsame1b_1 : SameOutside st1.data.dmem st1b.data.dmem
      (fun p => InRange b0 152 p ∨ InRange (b0 + 1472#64) 40 p) :=
    same_region2 hm1' hwf1 hb1_0 (hi1 := 152) (lo2 := 1472) (len2 := 40) (by decide) (by decide)
  have hsame1b : SameOutside m0.dmem st1b.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame1b_1 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h1; rw [inRange_iff hsbNw2560]; omega)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; rw [inRange_iff hsbNw2560]; omega)),
      hsame1 p hp']
  have hke1b : Kept m0.dmem st1b.data.dmem := fun p hp' => hm1'.kept hwf1 p (hke1 p hp')
  have hrsp1b : rspOf st1b.data = b0 := (hm1'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx1b := (keep hm1 hm1' .rbx rfl rfl).trans hrbx1
  have hrbp1b := (keep hm1 hm1' .rbp rfl rfl).trans hrbp1
  have hrdi1b : st1b.data.regs.get64 .rdi = frm + 48#64 := by
    have h' := hm1'.regs .rdi _ rfl
    change st1b.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 56 at h'
    rw [h', show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, ← hb0Add8, addr_add]
  have hrsi1b : st1b.data.regs.get64 .rsi = 3#64 := hm1'.regs .rsi _ rfl
  have hrdx1b : st1b.data.regs.get64 .rdx = frm + 8#64 := by
    have h' := hm1'.regs .rdx _ rfl
    change st1b.data.regs.get64 .rdx = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← hb0Add8, addr_add]
  have hr14_1b : st1b.data.regs.get64 .r14 = frm + 48#64 := by
    have h' := hm1'.regs .r14 _ rfl
    change st1b.data.regs.get64 .r14 = b0 + BitVec.ofInt 64 56 at h'
    rw [h', show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, ← hb0Add8, addr_add]
  have hr15_1b : st1b.data.regs.get64 .r15 = frm + 8#64 := by
    have h' := hm1'.regs .r15 _ rfl
    change st1b.data.regs.get64 .r15 = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← hb0Add8, addr_add]
  -- Prepare Shake256Pre for leaf: parts = [(leafDomainAddr, leafDomain), (frm+1464, secret), (frm+136, LE_64(slot))]
  let secret := proofBytes.toList.take 40
  have hsecLen : secret.length = 40 := by simp [secret, hpfLen]
  let slotLe := LeanVrf.littleEndian 8 slot.toNat
  have hslotLeLen : slotLe.length = 8 := by simp [slotLe, LeanVrf.littleEndian]
  let leafParts : List (BitVec 64 × List UInt8) :=
    [(leafDomainAddr, LeanVrf.leafDomain), (frm + 1464#64, secret), (frm + 136#64, slotLe)]
  have hsecCopy1b : BytesAt st1b.data.dmem (frm + 1464#64) secret := by
    rw [← hb0Add8, addr_add]
    exact copy40_words hm1' hb1_0 hb1_1 (by decide) hsecLen
      (fun i hi => by
        rw [hsecLen] at hi
        show st1.data.dmem.get? (pfPtr + 0#64 + BitVec.ofNat 64 i) = some secret[i]
        rw [BitVec.add_zero, hsame1 _ (by rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega),
            hpfB i (by rw [hpfLen]; omega)]
        simp [secret])
      (fun j hj => by interval_cases j <;> rfl)
  have hslot1b : BytesAt st1b.data.dmem (frm + 136#64) slotLe := by
    apply bytesAt_wordAt_slot slot
    rw [← hb0Add8, addr_add]
    exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) (by simpa [Sym.eval, env1] using hrbx1)
  have hsbShk : stackBelow st1b.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [shake256Stack]; rw [hrsp1b, sub_toNat (by omega)]; omega
  have hvrfRc : vrfRcAddr = roundConstsAddr := rfl
  have hshkPre1 : Shake256Pre leafParts st1b.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st1b.data 1008 = sb := hsbShk
    refine ⟨by rw [hrsi1b]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hrsp1b]; omega, by rw [hrsp1b]; omega, fun i hi => ?_⟩
      show (st1b.data.dmem.get? (stackBelow st1b.data 1008 + BitVec.ofNat 64 i)).isSome = true
      rw [hsbShk']; exact hke1b _ (hstk.2.2 i (by show i < 2560 + 8; omega))
    · rw [hvrfRc]
      refine ⟨fun i hi => ?_, hrcNw, by rw [hsbShk']; unfold Apart; omega⟩
      have hrcLen' : rcBytes.length = 192 := by rw [← roundConstsBytes_eq]; exact hrcLen
      rw [hrcLen'] at hi
      rw [hsame1b _ (by rw [inRange_iff hsbNw2560, add_toNat (by unfold NoWrap at hrcNw; omega)]; omega)]
      exact (hrcB i (by rw [hrcLen]; exact hi)).trans (by simp [roundConstsBytes_eq])
    · have hgot2 := GotAt.symbols hgot (show ["memcpy", "memset"].Sublist ["memcpy", "memset", "memcmp"] by decide)
      refine GotAt.transport hgot2 (fun l hl i hi => ?_) (fun l hl => ?_) (fun _ _ _ ha => by simp at ha)
      · apply hsame1b
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot2.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [show rspOf st1b.data - BitVec.ofNat 64 1008 = sb from hsbShk]; unfold Apart; omega
    · rw [hrdx1b]; intro i hi
      rw [show frm + 8#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (16 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke1b _ (hb0Map0 (16 + i) (by omega))
    · rw [hrdx1b]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdx1b, hsbShk']
      unfold Apart; rw [add_toNat (by omega)]; omega
    · unfold PartsOk; dsimp only [shake256Stack]
      have hlpLen : leafParts.length = 3 := rfl
      refine ⟨by rw [hlpLen]; omega, by simp [leafParts, LeanVrf.leafDomain, hsecLen, hslotLeLen],
        by rw [hrdi1b, hlpLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
        by rw [hrdi1b, hlpLen, hsbShk']
           unfold Apart; rw [add_toNat (by omega)]; omega,
        by rw [hrdi1b, hlpLen, hrdx1b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega,
        fun idx hidx => ?_⟩
      rw [hlpLen] at hidx
      interval_cases idx
      · dsimp only [leafParts, List.getElem_cons_zero]
        have hldLen' : LeanVrf.leafDomain.length = 8 := by decide
        refine ⟨by rw [hldLen']; omega, ?_, ?_, ?_, by rw [hldLen']; exact hldNw,
          by rw [hldLen', hsbShk']; unfold Apart; omega,
          by rw [hldLen', hrdx1b]; unfold Apart; rw [add_toNat (by omega)]; omega⟩
        · rw [hrdi1b, BitVec.add_zero, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) rfl
        · rw [hrdi1b, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) rfl
        · intro i hi
          rw [hldLen'] at hi
          rw [hsame1b _ (by rw [inRange_iff hsbNw2560, add_toNat (by unfold NoWrap at hldNw; omega)]; omega)]
          exact (hldB i (by rw [hldLen]; exact hi)).trans (by simp [leafDomainBytes_eq])
      · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hsecLen]; omega, ?_, ?_, hsecCopy1b,
          by rw [hsecLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
          by rw [hsecLen, hsbShk']
             unfold Apart; rw [add_toNat (by omega)]; omega,
          by rw [hsecLen, hrdx1b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
        · rw [hrdi1b, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) (by
            change b0 + BitVec.ofInt 64 1472 = b0 + 8#64 + 1464#64
            rw [show BitVec.ofInt 64 1472 = 1472#64 from rfl, addr_add])
        · rw [hrdi1b, addr_add, ← hb0Add8, addr_add, hsecLen]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) rfl
      · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hslotLeLen]; omega, ?_, ?_, hslot1b,
          by rw [hslotLeLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
          by rw [hslotLeLen, hsbShk']
             unfold Apart; rw [add_toNat (by omega)]; omega,
          by rw [hslotLeLen, hrdx1b]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
        · rw [hrdi1b, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) (by
            change b0 + BitVec.ofInt 64 144 = b0 + 8#64 + 136#64
            rw [show BitVec.ofInt 64 144 = 144#64 from rfl, addr_add])
        · rw [hrdi1b, addr_add, ← hb0Add8, addr_add, hslotLeLen]
          exact wordAt_of_eq (wordAt_write hm1' hb1_0 (by decide) rfl) rfl
  refine call_then hpc1b (fun {m} hm => hshake hm) hshkPre1 fun st2 hpc2 hrsp2 hshkPost1 => ?_
  obtain ⟨hleafOut, hsame2_1b, hsav2⟩ := hshkPost1
  rw [hrdx1b] at hleafOut
  rw [hrdx1b, hsbShk] at hsame2_1b
  dsimp only [shake256Stack] at hsame2_1b
  have hpc2' : st2.pc = Host.addrOf (k + VrfVerify.b2Offset) := by
    rw [hpc2, Nat.add_assoc, VrfVerify.b1_next]
  have hrsp2' : st2.data.regs.get64 .rsp = frm := by
    rw [show st2.data.regs.get64 .rsp = rspOf st2.data from rfl, hrsp2, hrsp1b, hb0Add8]
  have hrbx2 : st2.data.regs.get64 .rbx = slot := (hsav2.1 .rbx (by decide)).trans hrbx1b
  have hr14_2 : st2.data.regs.get64 .r14 = frm + 48#64 := (hsav2.1 .r14 (by decide)).trans hr14_1b
  have hr15_2 : st2.data.regs.get64 .r15 = frm + 8#64 := (hsav2.1 .r15 (by decide)).trans hr15_1b
  have hrbp2 : st2.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav2.1 .rbp (by decide)).trans hrbp1b
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2 p (hke1b p hp')
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame2_1b p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; rw [inRange_iff hsbNw2560]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw2560]; omega)),
      hsame1b p hp']
  -- Step 3: b2 (copy 40B leaf from [frm+8, frm+48) to [frm+96, frm+136), r12 := 0, r13 := frm+96)
  let env2 := Env.ofMachine st2.data [(b0, 1560)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨fun i hi => hke2 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env2 startB2 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 hwf2 nofun hpc2' hm2
    fun st3 hm3' hpc3 => .done _ ?_
  have hb2_0 : env2.regions[0]? = some (b0, 1560) := rfl
  have hsame3_2 : SameOutside st2.data.dmem st3.data.dmem (InRange (b0 + 104#64) 40) :=
    same_region_sub hm3' hwf2 hb2_0 (lo := 104) (len := 40) (by decide) (by decide)
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame3_2 p (fun h => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
      rw [inRange_iff hsbNw2560]; omega)), hsame2 p hp']
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hm3'.kept hwf2 p (hke2 p hp')
  have hleafEq : LeanVrf.shake40 (leafParts.map (·.2)).flatten = LeanVrf.leaf secret slot.toNat := by
    simp [leafParts, LeanVrf.leaf, slotLe, List.append_assoc]
  rw [hleafEq] at hleafOut
  have hleafLen : (LeanVrf.leaf secret slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hsecLen, LeanVrf.littleEndian])
  -- Helper: bytes in [frm + 144, frm + 1464) ∪ [frm + 1504, frm + 1544) untouched from st0a/st1 to st3!
  have hmid3_1 : ∀ off, ((144 ≤ off ∧ off < 1464) ∨ (1504 ≤ off ∧ off < 1544)) →
      st3.data.dmem.get? (frm + BitVec.ofNat 64 off) = st1.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hsame3_2 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame2_1b _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h1; omega
          · rw [inRange_iff (by omega), add_toNat (by omega)] at h2; omega),
        hsame1b_1 _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)] at h1; omega
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega)]
  have hmid1_0a : ∀ off, ((144 ≤ off ∧ off < 184) ∨ (1504 ≤ off ∧ off < 1544)) →
      st1.data.dmem.get? (frm + BitVec.ofNat 64 off) = st0a.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hsame1_0b _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame0b_a _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 1504 ≤ o → o + 8 ≤ 1544 →
      WordAt st0a.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st3.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hmid3_1 (_ + i) (.inr ⟨by omega, by omega⟩), hmid1_0a (_ + i) (.inr ⟨by omega, by omega⟩), ← addr_add]
    exact hw i (by simp [hi])
  refine ⟨by simp only [PcOk] at hpc3; rw [hpc3, Nat.add_assoc, VrfVerify.b2_next],
    by decide, (hm3'.regs .rsp _ rfl).trans hb0Add8,
    by rw [(keep hm2 hm3' .rbx rfl rfl).trans hrbx2]; exact (BitVec.ushiftRight_zero _).symm,
    hm3'.regs .r12 _ rfl,
    by show st3.data.regs.get64 .r13 = frm + 96#64
       have h' := hm3'.regs .r13 _ rfl
       change st3.data.regs.get64 .r13 = b0 + BitVec.ofInt 64 104 at h'
       rw [h', show BitVec.ofInt 64 104 = 104#64 from rfl, ← hb0Add8, addr_add],
    (keep hm2 hm3' .r14 rfl rfl).trans hr14_2,
    (keep hm2 hm3' .r15 rfl rfl).trans hr15_2,
    (keep hm2 hm3' .rbp rfl rfl).trans hrbp2,
    ?_, ?_, ?_, ?_, hsame3, hke3⟩
  · show BytesAt st3.data.dmem (frm + 96#64) (LeanVrf.leaf secret slot.toNat)
    rw [← hb0Add8, addr_add]
    exact copy40_words hm3' hb2_0 hb2_0 (by decide) hleafLen
      (by rwa [show b0 + 16#64 = frm + 8#64 by rw [← hb0Add8, addr_add]])
      (fun j hj => by interval_cases j <;> rfl)
  · intro i hi
    rw [hpkLen] at hi
    rw [addr_add, hmid3_1 (144 + i) (.inl ⟨by omega, by omega⟩),
        hmid1_0a (144 + i) (.inl ⟨by omega, by omega⟩), ← addr_add]
    exact hpkCopy0a i (by rw [hpkLen]; exact hi)
  · intro i hi
    have hi1280 : i < 1280 := by simp [hpfLen] at hi; exact hi
    rw [addr_add, hmid3_1 (184 + i) (.inl ⟨by omega, by omega⟩), ← addr_add]
    exact hsibs1 i hi
  · exact ⟨hliftSlot (by decide) (by decide) hslots0a.1,
      hliftSlot (by decide) (by decide) hslots0a.2.1,
      hliftSlot (by decide) (by decide) hslots0a.2.2.1,
      hliftSlot (by decide) (by decide) hslots0a.2.2.2.1,
      hliftSlot (by decide) (by decide) hslots0a.2.2.2.2⟩

/-- Phase 2: one iteration of the 32-level Merkle climb loop (`b3`, `shake256`, `b4`). -/
private theorem climb_step (hp : Placed VrfVerify.code k)
    (hshake : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hpre : VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr)
    {lvl : Nat} {st : MachineState}
    (hI : ClimbInv m0 k pkBytes.toList proofBytes.toList lvl st) :
    Eventually (step1 Host.exe)
      (fun st' => AfterClimb m0 k pkBytes.toList proofBytes.toList st' ∨
                  ClimbInv m0 k pkBytes.toList proofBytes.toList (lvl + 1) st') st := by
  obtain ⟨hstk, -, -, ⟨hrcB, hrcNw, hrcAp⟩, -, -, hgot⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hrcAp hgot
  have hsp2560 : 2560 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  have hlvlLt := hI.lt
  let slot := m0.regs.get64 .rsi
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 1552
  let frm := stackBelow m0 1544
  have hspSb : (rspOf m0).toNat = sb.toNat + 2560 := by
    have := sub_toNat hsp2560; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 1008 := by
    have := sub_toNat (a := rspOf m0) (n := 1552) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 1016 := by
    have := sub_toNat (a := rspOf m0) (n := 1544) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 2568 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 1560 := by unfold NoWrap; omega
  have hsbNw2560 : NoWrap sb 2560 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 1560 := fun i hi => by
    have := hstk.2.2 (1008 + i) (by show 1008 + i < 2560 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 2560 + BitVec.ofNat 64 (1008 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (1008 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ roundConstsAddr.toNat := hrcAp
  -- Step A: b3 (build 2-part slice at [frm+8, frm+40), shift rbx, add 40 to r12, call shake256)
  let retAddr3 := Host.addrOf (k + VrfVerify.b3Offset + VrfVerify.b3.length)
  let env3 := Env.ofMachine st.data [(b0, 1560)] (fun _ => 0) retAddr3.toBitVec
  have hwf3 : env3.WF := Env.wf_of ⟨⟨fun i hi => hI.kept _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm3 : Match env3 startB3 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.rsp.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 hwf3 (fun _ _ => rfl)
    hI.pc hm3 fun st3 hm3' hpc3 => ?_
  have hb3_0 : env3.regions[0]? = some (b0, 1560) := rfl
  have hsame3_I : SameOutside st.data.dmem st3.data.dmem (InRange b0 96) :=
    same_region hm3' hwf3 hb3_0 (by decide) (by decide)
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame3_I p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw2560]; omega)),
        hI.same p hp']
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hm3'.kept hwf3 p (hI.kept p hp')
  have hrsp3 : rspOf st3.data = b0 := (hm3'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi3 : st3.data.regs.get64 .rdi = frm + 8#64 := (hm3'.regs .rdi _ rfl).trans hI.r15
  have hrsi3 : st3.data.regs.get64 .rsi = 2#64 := hm3'.regs .rsi _ rfl
  have hrdx3 : st3.data.regs.get64 .rdx = frm + 48#64 := (hm3'.regs .rdx _ rfl).trans hI.r14
  have hr13_3 := (keep hm3 hm3' .r13 rfl rfl).trans hI.r13
  have hr14_3 := (keep hm3 hm3' .r14 rfl rfl).trans hI.r14
  have hr15_3 := (keep hm3 hm3' .r15 rfl rfl).trans hI.r15
  have hrbp3 := (keep hm3 hm3' .rbp rfl rfl).trans hI.rbp
  have hrbx3 : st3.data.regs.get64 .rbx = slot >>> (lvl + 1) := by
    have h' := hm3'.regs .rbx _ rfl
    change st3.data.regs.get64 .rbx = BinOp.apply .shr .W64 (st.data.regs.get64 .rbx) 1#64 at h'
    rw [h', hI.rbx, shr1_iter]
  have hr12_3 : st3.data.regs.get64 .r12 = BitVec.ofNat 64 (40 * (lvl + 1)) := by
    have h' := hm3'.regs .r12 _ rfl
    change st3.data.regs.get64 .r12 = BinOp.apply .add .W64 40#64 (st.data.regs.get64 .r12) at h'
    simp only [BinOp.apply, low_W64, ext_W64] at h'
    rw [h', hI.r12, show 40#64 + BitVec.ofNat 64 (40 * lvl) = BitVec.ofNat 64 (40 + 40 * lvl) from
      (BitVec.ofNat_add _ _).symm]
    congr 1; omega
  -- Evaluate the left/right pointers for this level!
  let curB := climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList lvl
  let sibB := (proofBytes.toList.drop (40 * (lvl + 1))).take 40
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hcurLen : curB.length = 40 := length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen lvl (by omega)
  have hsibLen : sibB.length = 40 := by simp [sibB, hpfLen]; omega
  let sibAddr := frm + BitVec.ofNat 64 (184 + 40 * lvl)
  let curAddr := frm + 96#64
  have hsibExpr : BinOp.apply .add .W64 184#64
      (BinOp.apply .add .W64 (b0 + 8#64) (st.data.regs.get64 .r12)) = sibAddr := by
    simp only [BinOp.apply, low_W64, ext_W64, hb0Add8, hI.r12]
    rw [BitVec.add_comm 184#64, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (40 * lvl)),
        show 184#64 + BitVec.ofNat 64 (40 * lvl) = BitVec.ofNat 64 (184 + 40 * lvl) from (BitVec.ofNat_add _ _).symm]
  have hbit : (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rbx) 1#64) 0#64) =
      ((slot.toNat >>> lvl) % 2 == 0) := by
    rw [hI.rbx, testb1_eq_bit0, BitVec.toNat_ushiftRight]
  let isEven := ((slot.toNat >>> lvl) % 2 == 0)
  let p0 : BitVec 64 × List UInt8 := if isEven then (curAddr, curB) else (sibAddr, sibB)
  let p1 : BitVec 64 × List UInt8 := if isEven then (sibAddr, sibB) else (curAddr, curB)
  have hcurBytes3 : BytesAt st3.data.dmem curAddr curB := fun i hi => by
    rw [hcurLen] at hi
    rw [hsame3_I _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
    exact hI.cur i (by rw [hcurLen]; exact hi)
  have hsibBytes3 : BytesAt st3.data.dmem sibAddr sibB := fun i hi => by
    rw [hsibLen] at hi
    rw [hsame3_I _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
    have h := hI.sibs (40 * lvl + i) (by simp [hpfLen]; omega)
    rw [addr_add, show 184 + (40 * lvl + i) = 184 + 40 * lvl + i by omega, ← addr_add] at h
    rw [h]; congr 1
    simp [sibB, show 40 * (lvl + 1) + i = 40 + (40 * lvl + i) by omega]
  have hsbShk : stackBelow st3.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [shake256Stack]; rw [hrsp3, sub_toNat (by omega)]; omega
  have hvrfRc : vrfRcAddr = roundConstsAddr := rfl
  have hshkPre3 : Shake256Pre [p0, p1] st3.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hp0Len : p0.2.length = 40 := by dsimp [p0]; split_ifs <;> assumption
    have hp1Len : p1.2.length = 40 := by dsimp [p1]; split_ifs <;> assumption
    have hsbShk' : stackBelow st3.data 1008 = sb := hsbShk
    refine ⟨by rw [hrsi3]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hrsp3]; omega, by rw [hrsp3]; omega, fun i hi => ?_⟩
      show (st3.data.dmem.get? (stackBelow st3.data 1008 + BitVec.ofNat 64 i)).isSome = true
      rw [hsbShk']; exact hke3 _ (hstk.2.2 i (by show i < 2560 + 8; omega))
    · rw [hvrfRc]
      refine ⟨fun i hi => ?_, hrcNw, by rw [hsbShk']; unfold Apart; omega⟩
      have hrcLen' : rcBytes.length = 192 := by rw [← roundConstsBytes_eq]; exact hrcLen
      rw [hrcLen'] at hi
      rw [hsame3 _ (by rw [inRange_iff hsbNw2560, add_toNat (by unfold NoWrap at hrcNw; omega)]; omega)]
      exact (hrcB i (by rw [hrcLen]; exact hi)).trans (by simp [roundConstsBytes_eq])
    · have hgot2 := GotAt.symbols hgot (show ["memcpy", "memset"].Sublist ["memcpy", "memset", "memcmp"] by decide)
      refine GotAt.transport hgot2 (fun l hl i hi => ?_) (fun l hl => ?_) (fun _ _ _ ha => by simp at ha)
      · apply hsame3
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot2.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [show rspOf st3.data - BitVec.ofNat 64 1008 = sb from hsbShk]; unfold Apart; omega
    · rw [hrdx3]; intro i hi
      rw [show frm + 48#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (56 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke3 _ (hb0Map0 (56 + i) (by omega))
    · rw [hrdx3]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdx3, hsbShk']
      unfold Apart; rw [add_toNat (by omega)]; omega
    · unfold PartsOk; dsimp only [shake256Stack]
      have hpairLen : ([p0, p1] : List (BitVec 64 × List UInt8)).length = 2 := rfl
      refine ⟨by rw [hpairLen]; omega, by simp [hp0Len, hp1Len],
        by rw [hrdi3, hpairLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
        by rw [hrdi3, hpairLen, hsbShk']
           unfold Apart; rw [add_toNat (by omega)]; omega,
        by rw [hrdi3, hpairLen, hrdx3]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega,
        fun idx hidx => ?_⟩
      rw [hpairLen] at hidx
      have hcurOk : NoWrap curAddr 40 ∧ Apart curAddr 40 sb 1016 ∧ Apart curAddr 40 (frm + 48#64) 40 :=
        ⟨by unfold NoWrap; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
      have hsibOk : NoWrap sibAddr 40 ∧ Apart sibAddr 40 sb 1016 ∧ Apart sibAddr 40 (frm + 48#64) 40 :=
        ⟨by unfold NoWrap; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
      interval_cases idx
      · dsimp only [List.getElem_cons_zero]
        refine ⟨by rw [hp0Len]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrdi3, BitVec.add_zero, ← hb0Add8, addr_add]
          refine wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) ?_
          change (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rbx) 1#64) 0#64
                  then st.data.regs.get64 .r13
                  else BinOp.apply .add .W64 184#64 (BinOp.apply .add .W64 (b0 + 8#64) (st.data.regs.get64 .r12))) = p0.1
          rw [hbit, hI.r13, hsibExpr]; dsimp [p0, isEven]; split_ifs <;> rfl
        · rw [hrdi3, addr_add, ← hb0Add8, addr_add, hp0Len]
          exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) rfl
        · dsimp [p0]; split_ifs; exact hcurBytes3; exact hsibBytes3
        · dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.1; exact hsibOk.1]
        · rw [hsbShk']
          dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.2.1; exact hsibOk.2.1]
        · rw [hrdx3]
          dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.2.2; exact hsibOk.2.2]
      · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hp1Len]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrdi3, addr_add, ← hb0Add8, addr_add]
          refine wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) ?_
          change (if !(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rbx) 1#64) 0#64)
                  then st.data.regs.get64 .r13
                  else BinOp.apply .add .W64 184#64 (BinOp.apply .add .W64 (b0 + 8#64) (st.data.regs.get64 .r12))) = p1.1
          rw [hbit, hI.r13, hsibExpr]; dsimp [p1, isEven]
          by_cases he : ((slot.toNat >>> lvl) % 2 == 0) = true <;> simp [he]; rfl
        · rw [hrdi3, addr_add, ← hb0Add8, addr_add, hp1Len]
          exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) rfl
        · dsimp [p1]; split_ifs; exact hsibBytes3; exact hcurBytes3
        · dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.1; exact hcurOk.1]
        · rw [hsbShk']
          dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.2.1; exact hcurOk.2.1]
        · rw [hrdx3]
          dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.2.2; exact hcurOk.2.2]
  refine call_then hpc3 (fun {m} hm => hshake hm) hshkPre3 fun st4 hpc4 hrsp4 hshkPost3 => ?_
  obtain ⟨hnodeOut, hsame4_3, hsav4⟩ := hshkPost3
  rw [hrdx3] at hnodeOut
  rw [hrdx3, hsbShk] at hsame4_3
  dsimp only [shake256Stack] at hsame4_3
  have hpc4' : st4.pc = Host.addrOf (k + VrfVerify.b4Offset) := by
    rw [hpc4, Nat.add_assoc, VrfVerify.b3_next]
  have hrsp4' : st4.data.regs.get64 .rsp = frm := by
    rw [show st4.data.regs.get64 .rsp = rspOf st4.data from rfl, hrsp4, hrsp3, hb0Add8]
  have hrbx4 : st4.data.regs.get64 .rbx = slot >>> (lvl + 1) := (hsav4.1 .rbx (by decide)).trans hrbx3
  have hr12_4 : st4.data.regs.get64 .r12 = BitVec.ofNat 64 (40 * (lvl + 1)) := (hsav4.1 .r12 (by decide)).trans hr12_3
  have hr13_4 : st4.data.regs.get64 .r13 = frm + 96#64 := (hsav4.1 .r13 (by decide)).trans hr13_3
  have hr14_4 : st4.data.regs.get64 .r14 = frm + 48#64 := (hsav4.1 .r14 (by decide)).trans hr14_3
  have hr15_4 : st4.data.regs.get64 .r15 = frm + 8#64 := (hsav4.1 .r15 (by decide)).trans hr15_3
  have hrbp4 : st4.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav4.1 .rbp (by decide)).trans hrbp3
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hsav4.2 p (hke3 p hp')
  have hsame4 : SameOutside m0.dmem st4.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame4_3 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; rw [inRange_iff hsbNw2560]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw2560]; omega)),
      hsame3 p hp']
  -- Step B: b4 (copy 40B next node from [frm+48, frm+88) to [frm+96, frm+136), cmp r12 1280, jne .LVrfVerify_1)
  let env4 := Env.ofMachine st4.data [(b0, 1560)]
  have hwf4 : env4.WF := Env.wf_of ⟨⟨fun i hi => hke4 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm4 : Match env4 startB4 st4.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp4'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4 hwf4 nofun hpc4' hm4
    fun st5 hm5' hpc5 => ?_
  have hb4_0 : env4.regions[0]? = some (b0, 1560) := rfl
  have hsame5_4 : SameOutside st4.data.dmem st5.data.dmem (InRange (b0 + 104#64) 40) :=
    same_region_sub hm5' hwf4 hb4_0 (lo := 104) (len := 40) (by decide) (by decide)
  have hsame5 : SameOutside m0.dmem st5.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame5_4 p (fun h => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
      rw [inRange_iff hsbNw2560]; omega)), hsame4 p hp']
  have hke5 : Kept m0.dmem st5.data.dmem := fun p hp' => hm5'.kept hwf4 p (hke4 p hp')
  have hnextEq : LeanVrf.shake40 ([p0, p1].map (·.2)).flatten =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1) := by
    simp only [climbTo, LeanVrf.node, p0, p1, isEven, curB, sibB, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    cases ((slot.toNat >>> lvl) % 2 == 0) <;> rfl
  rw [hnextEq] at hnodeOut
  have hnextLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)).length = 40 :=
    length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen (lvl + 1) (by omega)
  have hcur5 : BytesAt st5.data.dmem (frm + 96#64)
      (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)) := by
    rw [← hb0Add8, addr_add]
    exact copy40_words hm5' hb4_0 hb4_0 (by decide) hnextLen
      (by rwa [show b0 + 56#64 = frm + 48#64 by rw [← hb0Add8, addr_add]])
      (fun j hj => by interval_cases j <;> rfl)
  -- Bytes in [frm + 144, frm + 1544) are untouched across b3 -> shake256 -> b4!
  have hhi5 : ∀ off, 144 ≤ off → off < 1544 →
      st5.data.dmem.get? (frm + BitVec.ofNat 64 off) = st.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [hsame5_4 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame4_3 _ (by
          rintro (ha | hb)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at ha; omega
          · rw [inRange_iff (by omega), add_toNat (by omega)] at hb; omega),
        hsame3_I _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hpk5 : BytesAt st5.data.dmem (frm + 144#64) pkBytes.toList := fun i hi => by
    rw [hpkLen] at hi
    rw [addr_add, hhi5 (144 + i) (by omega) (by omega), ← addr_add]
    exact hI.pkCopy i (by rw [hpkLen]; exact hi)
  have hsibs5 : BytesAt st5.data.dmem (frm + 184#64) (proofBytes.toList.drop 40) := fun i hi => by
    have hi1280 : i < 1280 := by simp [hpfLen] at hi; exact hi
    rw [addr_add, hhi5 (184 + i) (by omega) (by omega), ← addr_add]
    exact hI.sibs i hi
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 1504 ≤ o → o + 8 ≤ 1544 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st5.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hhi5 (_ + i) (by omega) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  have hslots5 :
      WordAt st5.data.dmem (frm + 1504#64) (m0.regs.get64 .rbx) ∧
      WordAt st5.data.dmem (frm + 1512#64) (m0.regs.get64 .r12) ∧
      WordAt st5.data.dmem (frm + 1520#64) (m0.regs.get64 .r13) ∧
      WordAt st5.data.dmem (frm + 1528#64) (m0.regs.get64 .r14) ∧
      WordAt st5.data.dmem (frm + 1536#64) (m0.regs.get64 .r15) :=
    ⟨hliftSlot (by decide) (by decide) hI.savedSlots.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.2⟩
  have hrsp5 : st5.data.regs.get64 .rsp = frm := (hm5'.regs .rsp _ rfl).trans hb0Add8
  have hrbx5 := (keep hm4 hm5' .rbx rfl rfl).trans hrbx4
  have hr12_5 := (keep hm4 hm5' .r12 rfl rfl).trans hr12_4
  have hr13_5 := (keep hm4 hm5' .r13 rfl rfl).trans hr13_4
  have hr14_5 := (keep hm4 hm5' .r14 rfl rfl).trans hr14_4
  have hr15_5 := (keep hm4 hm5' .r15 rfl rfl).trans hr15_4
  have hrbp5 := (keep hm4 hm5' .rbp rfl rfl).trans hrbp4
  have hcmp : (SBool.not (.cmp .eq .W64 (.reg .r12) (.lit 1280))).eval env4 = !decide (lvl + 1 = 32) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, env4, Env.ofMachine_regs, hr12_4]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1280#64).toNat = 1280 from rfl] at this
      omega
    · intro heq; rw [heq]
  simp only [PcOk] at hpc5
  split at hpc5
  · rename_i hc
    rw [hcmp] at hc
    have hlt' : lvl + 1 < 32 := by simp at hc; omega
    exact .done _ (.inr ⟨hpc5.trans (hp.label VrfVerify.label_1_at), hlt', hrsp5, hrbx5, hr12_5,
      hr13_5, hr14_5, hr15_5, hrbp5, hcur5, hpk5, hsibs5, hslots5, hsame5, hke5⟩)
  · rename_i hc
    rw [hcmp] at hc
    have heq : lvl + 1 = 32 := by simp at hc; omega
    rw [heq] at hcur5
    exact .done _ (.inl ⟨by rw [hpc5, Nat.add_assoc, VrfVerify.b4_next],
      hrsp5, hrbp5, hcur5, hpk5, hslots5, hsame5, hke5⟩)

/-- Phase 3: `b5` + `memcmp(frm+96, frm+144, 40)` + `b6` (sete + epilogue + `retq`). -/
private theorem epilogue_phase (hp : Placed VrfVerify.code k)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hpre : VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr)
    {st : MachineState}
    (hAC : AfterClimb m0 k pkBytes.toList proofBytes.toList st) :
    Eventually (step1 Host.exe)
      (fun st' =>
        st'.pc = retOf m0 ∧
        rspOf st'.data = rspOf m0 + 8#64 ∧
        reg st'.data .rax =
          (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg m0 .rsi)) ⟨proofBytes⟩ then 1 else 0) ∧
        SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize) ∧
        Saved m0 st'.data) st := by
  obtain ⟨hstk, -, -, -, -, -, hgot⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hgot
  have hsp2560 : 2560 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let slot := m0.regs.get64 .rsi
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 1552
  let frm := stackBelow m0 1544
  have hspSb : (rspOf m0).toNat = sb.toNat + 2560 := by
    have := sub_toNat hsp2560; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 1008 := by
    have := sub_toNat (a := rspOf m0) (n := 1552) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 1016 := by
    have := sub_toNat (a := rspOf m0) (n := 1544) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 2568 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 1560 := by unfold NoWrap; omega
  have hsbNw2560 : NoWrap sb 2560 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 1560 := fun i hi => by
    have := hstk.2.2 (1008 + i) (by show 1008 + i < 2560 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 2560 + BitVec.ofNat 64 (1008 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (1008 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hgotCmp : ∀ i < 8, st.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 i) := fun i hi => by
    apply hAC.same
    have hnwG : (gotAddr "memcmp").toNat + 8 ≤ 2 ^ 64 := (hgot.1 "memcmp" (by simp)).2.1
    have hapG : (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr "memcmp").toNat :=
      (hgot.1 "memcmp" (by simp)).2.2.1
    rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega
  have hapB0Cmp : Apart b0 1560 (gotAddr "memcmp") 8 := by
    have hapG : (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2568 ≤ (gotAddr "memcmp").toNat :=
      (hgot.1 "memcmp" (by simp)).2.2.1
    unfold Apart; omega
  -- Step 1: b5 (call memcmp(frm+96, frm+144, 40))
  let retAddr5 := Host.addrOf (k + VrfVerify.b5Offset + VrfVerify.b5.length)
  let env5 := Env.ofMachine st.data [(b0, 1560), (gotAddr "memcmp", 8)] (fun _ => 0) retAddr5.toBitVec
  have hwf5 : env5.WF := Env.wf_of ⟨⟨fun i hi => hAC.kept _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨fun i hi => by show (st.data.dmem.get? _).isSome = true; rw [hgotCmp i hi]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "memcmp" (by simp)).2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapB0Cmp)
  have hm5 : Match env5 startB5 st.data := by
    have hm := match_ofMachine (m := st.data) (regions := [(b0, 1560), (gotAddr "memcmp", 8)])
      (vars := fun _ => 0) (ret := retAddr5.toBitVec) (sregions := [1560, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcmp", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hAC.rsp.trans hb0Add8.symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcmp")
    intro i hi
    show st.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memcmp").toBitVec i)
    rw [Nat.zero_add, hgotCmp i hi]; exact GotAt.byte hgot (l := "memcmp") (by simp) hi
  refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 hwf5 (fun _ _ => rfl)
    hAC.pc hm5 fun st5 hm5' hpc5 => ?_
  have hb5_0 : env5.regions[0]? = some (b0, 1560) := rfl
  have hsame5_AC : SameOutside st.data.dmem st5.data.dmem (InRange b0 8) :=
    same_region hm5' hwf5 hb5_0 (by decide) (by decide)
  have hsame5 : SameOutside m0.dmem st5.data.dmem (InRange sb 2560) := fun p hp' => by
    rw [hsame5_AC p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw2560]; omega)),
        hAC.same p hp']
  have hke5 : Kept m0.dmem st5.data.dmem := fun p hp' => hm5'.kept hwf5 p (hAC.kept p hp')
  have hrsp5 : rspOf st5.data = b0 := (hm5'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi5 : st5.data.regs.get64 .rdi = frm + 96#64 := by
    have h' := hm5'.regs .rdi _ rfl
    change st5.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 104 at h'
    rw [h', show BitVec.ofInt 64 104 = 104#64 from rfl, ← hb0Add8, addr_add]
  have hrsi5 : st5.data.regs.get64 .rsi = frm + 144#64 := by
    have h' := hm5'.regs .rsi _ rfl
    change st5.data.regs.get64 .rsi = b0 + BitVec.ofInt 64 152 at h'
    rw [h', show BitVec.ofInt 64 152 = 152#64 from rfl, ← hb0Add8, addr_add]
  have hrdx5 : st5.data.regs.get64 .rdx = 40#64 := hm5'.regs .rdx _ rfl
  have hrbp5 := (keep hm5 hm5' .rbp rfl rfl).trans hAC.rbp
  have hcmpPre : MemcmpPre st5.data := by
    unfold MemcmpPre; dsimp only [EthXmss.Model.X64.reg]
    rw [hrdi5, hrsi5, hrdx5, show (40#64).toNat = 40 from rfl]
    refine ⟨⟨by rw [hrsp5]; omega, by rw [hrsp5]; omega, fun i hi => by
        rw [hrsp5, BitVec.sub_zero]; exact hke5 _ (hb0Map0 i (by omega))⟩,
      fun i hi => by rw [show frm + 96#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (104 + i) by
          rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]; exact hke5 _ (hb0Map0 (104 + i) (by omega)),
      fun i hi => by rw [show frm + 144#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (152 + i) by
          rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]; exact hke5 _ (hb0Map0 (152 + i) (by omega)),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
  refine call_then hpc5 hmemcmp hcmpPre fun st6 hpc6 hrsp6 hcmpPost => ?_
  obtain ⟨hdmem6, heqIff, hsav6⟩ := hcmpPost
  dsimp only [EthXmss.Model.X64.reg] at heqIff
  rw [hrdi5, hrsi5, hrdx5, show (40#64).toNat = 40 from rfl] at heqIff
  have hpc6' : st6.pc = Host.addrOf (k + VrfVerify.b6Offset) := by
    rw [hpc6, Nat.add_assoc, VrfVerify.b5_next]
  have hrsp6' : st6.data.regs.get64 .rsp = frm := by
    rw [show st6.data.regs.get64 .rsp = rspOf st6.data from rfl, hrsp6, hrsp5, hb0Add8]
  have hrbp6 : st6.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav6.1 .rbp (by decide)).trans hrbp5
  -- Connect bytesOf to LeanVrf.verify!
  have hrootLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32).length = 40 := by
    have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
      unfold LeanVrf.leaf
      exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
    exact length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen 32 (by omega)
  have hbytesRoot : EthXmss.Model.X64.bytesOf st5.data.dmem (frm + 96#64) 40 =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32 :=
    bytesOf_eq_of_bytesAt (fun i hi => by
      rw [hrootLen] at hi
      rw [hsame5_AC _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
      exact hAC.root i (by rw [hrootLen]; exact hi)) hrootLen
  have hbytesPk : EthXmss.Model.X64.bytesOf st5.data.dmem (frm + 144#64) 40 = pkBytes.toList :=
    bytesOf_eq_of_bytesAt (fun i hi => by
      rw [hpkLen] at hi
      rw [hsame5_AC _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
      exact hAC.pkCopy i (by rw [hpkLen]; exact hi)) hpkLen
  rw [hbytesRoot, hbytesPk] at heqIff
  -- Step 2: b6 (sete, pop 5 callee-saved regs, retq)
  let env6 := Env.ofMachine st6.data [(b0, 1560)]
  have hwf6 : env6.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st6.data.dmem.get? (b0 + BitVec.ofNat 64 i)).isSome = true
    rw [hdmem6]; exact hke5 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6 : Match env6 startB6 st6.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp6'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  have hloadSaved : ∀ (o : Nat) {v : BitVec 64}, 1504 ≤ o → o + 8 ≤ 1544 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      env6.load 0 (8 + o) 8 = v := fun o _ h1 h2 hw => by
    apply load_of_wordAt (r := 0)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st6.data.dmem.get? (b0 + BitVec.ofNat 64 (8 + o) + BitVec.ofNat 64 i) = _
    rw [hdmem6, ← addr_add, hb0Add8, addr_add,
        hsame5_AC _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
        ← addr_add]
    exact hw i (by simp [hi])
  have s1512 : env6.load 0 1512 8 = m0.regs.get64 .rbx := hloadSaved 1504 (by decide) (by decide) hAC.savedSlots.1
  have s1520 : env6.load 0 1520 8 = m0.regs.get64 .r12 := hloadSaved 1512 (by decide) (by decide) hAC.savedSlots.2.1
  have s1528 : env6.load 0 1528 8 = m0.regs.get64 .r13 := hloadSaved 1520 (by decide) (by decide) hAC.savedSlots.2.2.1
  have s1536 : env6.load 0 1536 8 = m0.regs.get64 .r14 := hloadSaved 1528 (by decide) (by decide) hAC.savedSlots.2.2.2.1
  have s1544 : env6.load 0 1544 8 = m0.regs.get64 .r15 := hloadSaved 1536 (by decide) (by decide) hAC.savedSlots.2.2.2.2
  have hret6 : env6.load 0 1552 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
    have haddr : ∀ j < 8, b0 + BitVec.ofNat 64 (1552 + j) = rspOf m0 + BitVec.ofNat 64 j := fun j hj => by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
      have := hb0Map0 (1552 + j) (by omega); rw [haddr j hj] at this
      revert this; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
    rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj
    show (st6.data.dmem.get? (b0 + BitVec.ofNat 64 (1552 + j))).getD 0 = _
    rw [hdmem6, haddr j hj, hsame5 _ (by rw [inRange_iff hsbNw2560, add_toNat (by omega)]; omega)]
  refine exec_at (infix_of VrfVerify.b6_in_code (by decide) hp) vrf_b6 hwf6 nofun hpc6' hm6
    fun st7 hm7' hpc7 => .done _ ?_
  have hdmem7 : st7.data.dmem = st5.data.dmem := (hm7'.dmem_eq hwf6 (by decide)).trans hdmem6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc7; rw [hpc7]; sym_simp; rw [retOf, hret6]
  · refine (hm7'.regs .rsp _ rfl).trans ?_
    show b0 + BitVec.ofInt 64 1560 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 1560 = 1552#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · refine (hm7'.regs .rax _ rfl).trans ?_
    change BinOp.apply .merge .W8 0#64
      (if CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (st6.data.regs.get64 .rax) (st6.data.regs.get64 .rax)) 0#64
       then 1#64 else 0#64) = _
    rw [sete_low32_eq]
    have hvis := verify_eq_decide_climbTo pkBytes (UInt64.ofBitVec slot) proofBytes
    rw [UInt64.toNat_ofBitVec] at hvis
    rw [show reg m0 .rsi = slot from rfl, hvis]
    by_cases h : low .W32 (st6.data.regs.get64 .rax) = 0#32
    · have h' := heqIff.mp h; simp [h, h']
    · have h' : ¬(climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32 = pkBytes.toList) :=
        fun heq => h (heqIff.mpr heq)
      simp [h, h']
  · intro p hp'; rw [hdmem7]; exact hsame5 p hp'
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact (hm7'.regs .rbx _ rfl).trans (by sym_simp; exact s1512)
    · exact (hm7'.regs .rbp _ rfl).trans hrbp6
    · exact (hm7'.regs .r12 _ rfl).trans (by sym_simp; exact s1520)
    · exact (hm7'.regs .r13 _ rfl).trans (by sym_simp; exact s1528)
    · exact (hm7'.regs .r14 _ rfl).trans (by sym_simp; exact s1536)
    · exact (hm7'.regs .r15 _ rfl).trans (by sym_simp; exact s1544)
  · intro p hp'; rw [hdmem7]; exact hke5 p hp'

/-- Raw host-polymorphic correctness of `vrf_verify` (before `stripZmmsDfHost` lifting). -/
private theorem verify_raw (hCore : CorePlaced)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (m0 : MachineData) (retAddr : Int64)
    (hpre : VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = retOf m0 ∧
        rspOf st.data = rspOf m0 + 8#64 ∧
        reg st.data .rax =
          (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg m0 .rsi)) ⟨proofBytes⟩ then 1 else 0) ∧
        SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize) ∧
        Saved m0 st.data)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨⟨_, hVerify⟩, ⟨_, hMemcmp⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩,
          ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hShake⟩⟩ := hCore
  have hmc : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost := memcmp_spec hMemcmp
  have hcp : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost := memcpy_spec hMemcpy
  have hms : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost := memset_spec hMemset
  have hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost := keccakF_spec hKeccakF
  have hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩ := fun h => update_short_spec hUpdate hcp h
  have hshk : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩ := fun h => shake256_spec hShake hcp hms hkf hupd h
  refine Eventually.bind (setup_phase hVerify hcp hshk hpre) fun st0 hI0 => ?_
  have hclimb := Sym.loop (tr := step1 Host.exe) (Q := AfterClimb m0 _ pkBytes.toList proofBytes.toList)
    (fun μ st => ∃ lvl, μ = 32 - lvl ∧ ClimbInv m0 _ pkBytes.toList proofBytes.toList lvl st)
    (fun _ _ ⟨lvl, _, hI⟩ => Eventually.mono (climb_step hVerify hshk hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨32 - (lvl + 1), by have := hI.lt; omega, lvl + 1, rfl, h'⟩)
    ⟨0, rfl, hI0⟩
  exact Eventually.bind hclimb fun _ hAC => epilogue_phase hVerify hmc hpre hAC

omit [Host] in
/-- **Full-memory correctness of x86-64 `vrf_verify`** (including `zmms` and `df` preservation). -/
theorem verify_correct : VerifyCorrect := by
  intro host hCore pkBytes proofBytes initState retAddr hpre
  have hnoVerify : VrfVerify.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcmp : Memcmp.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcpy : Memcpy.code.all noZmmsDf = true := by decide +kernel
  have hnoMemset : Memset.code.all noZmmsDf = true := by decide +kernel
  have hnoKeccakF : KeccakF.code.all noZmmsDf = true := by decide +kernel
  have hnoUpdate : Update.code.all noZmmsDf = true := by decide +kernel
  have hnoShake : Shake256.code.all noZmmsDf = true := by decide +kernel
  have hRet : retOf initState = retAddr := retOf_of_bytesAt_retAddr hpre.2.1
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  obtain ⟨⟨kV, hV⟩, ⟨kC, hC⟩, ⟨kP, hP⟩, ⟨kS, hS⟩, ⟨kK, hK⟩, ⟨kU, hU⟩, ⟨kH, hH⟩⟩ := hCore
  have hCoreStrip : @CorePlaced (stripZmmsDfHost host) :=
    @CorePlaced.mk (stripZmmsDfHost host)
      ⟨kV, hV.toStripZmmsDf hnoVerify⟩
      ⟨kC, hC.toStripZmmsDf hnoMemcmp⟩
      ⟨kP, hP.toStripZmmsDf hnoMemcpy⟩
      ⟨kS, hS.toStripZmmsDf hnoMemset⟩
      ⟨kK, hK.toStripZmmsDf hnoKeccakF⟩
      ⟨kU, hU.toStripZmmsDf hnoUpdate⟩
      ⟨kH, hH.toStripZmmsDf hnoShake⟩
  have hpreStrip : @VerifyPre (@instLabelsOfHost (stripZmmsDfHost host))
      vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"] pkBytes proofBytes initState retAddr :=
    hL.symm ▸ hpre
  have hstrip := @verify_raw (stripZmmsDfHost host) hCoreStrip pkBytes proofBytes initState retAddr hpreStrip
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL, hRet] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

omit [Host] in
/-- Restricting `initState.dmem` to `verifyRegions` preserves `VerifyPre`. -/
theorem verifyPre_restrict [Labels] {stackSize : Nat} {pkReg proofReg : Reg64}
    {gotSyms : List Label} {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {initState : MachineData} {retAddr : Int64}
    (hpre : VerifyPre stackSize pkReg proofReg gotSyms pkBytes proofBytes initState retAddr) :
    VerifyPre stackSize pkReg proofReg gotSyms pkBytes proofBytes
      { initState with
        dmem := restrictMemory initState.dmem (verifyRegions stackSize pkReg proofReg gotSyms initState) }
      retAddr := by
  obtain ⟨hStackOk, hRetAddr, hLeafDom, hRoundConsts, hPkBuf, hProofBuf, hGotSlots⟩ := hpre
  let allowedRegions := verifyRegions stackSize pkReg proofReg gotSyms initState
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hs : StackOk confinedState stackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [allowedRegions, verifyRegions, stackBottom, rspOf])⟩
  have hRetConfined : BytesAt confinedState.dmem (rspOf confinedState)
      (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
    have haddr : rspOf initState + BitVec.ofNat 64 i =
        stackBottom initState stackSize + BitVec.ofNat 64 (stackSize + i) := by
      simp only [stackBottom]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory initState.dmem allowedRegions).get? (rspOf initState + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside initState.dmem (n := stackSize + retAddrSize)
      (by simp [allowedRegions, verifyRegions]) (by unfold retAddrSize; omega), ← haddr]
    exact hRetAddr i hi
  refine ⟨hs, hRetConfined,
    ReadOnlyBuf.restrict hLeafDom (by simp [verifyRegions, leafDomainSize]),
    ReadOnlyBuf.restrict hRoundConsts (by simp [verifyRegions, roundConstsSize]),
    ReadOnlyBuf.restrict hPkBuf (by simp [verifyRegions, pkBytes.length_toList]),
    ReadOnlyBuf.restrict hProofBuf (by simp [verifyRegions, proofBytes.length_toList]),
    ⟨fun l hl => ?_, hGotSlots.2⟩⟩
  obtain ⟨hb, hn, hs', ha⟩ := hGotSlots.1 l hl
  refine ⟨hb.restrict ?_, hn, hs', ha⟩
  simp only [Int.toBytes_length]
  exact List.mem_append_right _ (List.mem_map_of_mem hl)

omit [Host] in
/-- **Memory-confined correctness of x86-64 `vrf_verify`**. -/
theorem verify_confined : VerifyConfined := by
  intro _ hCore pkBytes proofBytes initState retAddr hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    verify_correct hCore pkBytes proofBytes _ retAddr (verifyPre_restrict hpre)⟩

end

end EthVRF.Proofs.X64.VrfVerify

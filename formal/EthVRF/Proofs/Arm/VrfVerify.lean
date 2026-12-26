module

public import EthVRF.Proofs.Arm.VrfVerifyBlocks
public import EthVRF.Proofs.Arm.Shake256
public import EthVRF.Statements.Arm
public import EthXmss.Proofs.Elf.Arm.Restrict
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Verified AArch64 `vrf_verify` for leanVRF

Proves:
- `verify_correct`: full-memory functional correctness, write framing (2,144-byte stack only),
  and AAPCS64 callee-saved register / SP preservation against `LeanVrf.verify`.
- `verify_confined`: read/write confinement to the declared stack, inputs, and `.rodata` tables.
-/

namespace EthVRF.Proofs.Arm.VrfVerify

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.KeccakF
open EthVRF.Proofs.Arm.Update EthVRF.Proofs.Arm.Shake256 EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.Arm

public section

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
  have hnwBase : base.toNat + sz ≤ 2 ^ 64 := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    apply hp
    rw [inRange_iff (by rw [add_toNat (a := base) (by omega)]; omega), add_toNat (a := base) (by omega)]
    omega

private theorem same_region_sub2 [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz lo1 len1 lo2 len2 : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : lo1 + len1 ≤ sz ∧ lo2 + len2 ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧
      ((lo1 ≤ w.off ∧ w.off + w.n ≤ lo1 + len1) ∨ (lo2 ≤ w.off ∧ w.off + w.n ≤ lo2 + len2)))) = true) :
    SameOutside env.mem0 m.dmem
      (fun p => InRange (base + BitVec.ofNat 64 lo1) len1 p ∨ InRange (base + BitVec.ofNat 64 lo2) len2 p) := by
  have hnwBase : base.toNat + sz ≤ 2 ^ 64 := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    rcases hall.2 with ⟨hlo1, hhi1⟩ | ⟨hlo2, hhi2⟩
    · exact hp (.inl (by rw [inRange_iff (by rw [add_toNat (a := base) (by omega)]; omega), add_toNat (a := base) (by omega)]; omega))
    · exact hp (.inr (by rw [inRange_iff (by rw [add_toNat (a := base) (by omega)]; omega), add_toNat (a := base) (by omega)]; omega))

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) = byteOf x i := by
  rw [byteOf_mod]; exact wordBytes_getElem x hi

private theorem bytesAt_wordAt_slot (slot : UInt64) {d : DataMem} {a : BitVec 64}
    (h : WordAt d a slot.toBitVec) :
    BytesAt d a (LeanVrf.littleEndian 8 slot.toNat) := by
  rw [littleEndian_8_eq_wordBytes slot]
  intro i hi
  have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
  have hb := h i (by simp [hi8])
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [hb, ← wordBytes_getElem_eq_byteOf slot.toBitVec hi8]

private theorem bytesOf_eq_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hb : BytesAt d a bs) (hl : bs.length = n) :
    EthXmss.Model.Arm.bytesOf d a n = bs := by
  apply List.ext_getElem (by simp [EthXmss.Model.Arm.bytesOf, hl])
  intro i hi1 hi2
  simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
  rw [hb i hi2, Option.getD_some]

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSize : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSize)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSize :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

private theorem shr1_iter (slot : BitVec 64) (lvl : Nat) :
    evalUBFM (w := .W64) (slot >>> lvl) 1 63 = slot >>> (lvl + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : slot.toNat / (2 ^ lvl * 2) < 2 ^ 63 := by
    have := slot.isLt
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ lvl ≥ 1 := Nat.one_le_two_pow
    omega
  simp [evalUBFM, BitVec.take, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [Nat.mod_eq_of_lt (by omega : slot.toNat / (2 ^ lvl * 2) < 9223372036854775808),
    Nat.mod_eq_of_lt (by omega)]

variable [Host]

/-- Loop invariant at `.LVrfVerify_1` (`b5Offset`) before level `lvl < 32`. -/
private structure ClimbInv (m0 : MachineData) (k : Nat)
    (pk proof : List UInt8) (lvl : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b5Offset)
  lt : lvl < 32
  sp : st.data.regs.SP.toBitVec = stackBelow m0 1552
  x19 : st.data.regs.X19.toBitVec = m0.regs.X1.toBitVec >>> lvl
  x20 : st.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl)
  x21 : st.data.regs.X21.toBitVec = 40#64
  x22 : st.data.regs.X22.toBitVec = stackBelow m0 1552 + BitVec.ofNat 64 (40 + 40 * lvl)
  x23 : st.data.regs.X23.toBitVec = stackBelow m0 1552 + 1360#64
  x24_28 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  cur : BytesAt st.data.dmem (stackBelow m0 1552 + 1360#64)
    (climbTo (LeanVrf.leaf (proof.take 40) m0.regs.X1.toNat) m0.regs.X1.toNat proof lvl)
  pkCopy : BytesAt st.data.dmem (stackBelow m0 1552) pk
  sibs : BytesAt st.data.dmem (stackBelow m0 1552 + 40#64) (proof.drop 40)
  saved :
    WordAt st.data.dmem (stackBelow m0 1552 + 1488#64) m0.regs.X29.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1504#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1512#64) m0.regs.X23.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1520#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1528#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1536#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1544#64) m0.regs.X19.toBitVec
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

/-- State at `b8Offset` after all 32 climb iterations. -/
private structure AfterClimb (m0 : MachineData) (k : Nat)
    (pk proof : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b8Offset)
  sp : st.data.regs.SP.toBitVec = stackBelow m0 1552
  x24_28 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  root : BytesAt st.data.dmem (stackBelow m0 1552 + 1360#64)
    (climbTo (LeanVrf.leaf (proof.take 40) m0.regs.X1.toNat) m0.regs.X1.toNat proof 32)
  pkCopy : BytesAt st.data.dmem (stackBelow m0 1552) pk
  saved :
    WordAt st.data.dmem (stackBelow m0 1552 + 1488#64) m0.regs.X29.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1504#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1512#64) m0.regs.X23.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1520#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1528#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1536#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 1552 + 1544#64) m0.regs.X19.toBitVec
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

variable {k : Nat}

/-- Phase 1: `b0` (`memcpy` pk), `b1` (`memcpy` secret), `b2` (`memcpy` siblings),
`b3` (build 3-part leaf slice + `shake256`), `b4` (`memcpy` leaf -> `cur`), reaching `ClimbInv 0`. -/
private theorem setup_phase (hp : Placed VrfVerify.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hshake : ∀ parts, Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts))
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) pkBytes proofBytes m0) :
    Eventually (step1 Host.exe) (ClimbInv m0 k pkBytes.toList proofBytes.toList 0)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨hstk, ⟨hldB, hldNw, hldAp⟩, ⟨hrcB, hrcNw, hrcAp⟩,
          ⟨hpkB, hpkNw, hpkAp⟩, ⟨hpfB, hpfNw, hpfAp⟩⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hldLen : leafDomainBytes.length = 8 := by decide
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpkLen] at hpkNw hpkAp
  rw [hpfLen] at hpfNw hpfAp
  rw [hldLen] at hldNw hldAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, stackBottom] at hstk hldAp hrcAp hpkAp hpfAp
  let pkPtr := m0.regs.X0.toBitVec
  let slot := m0.regs.X1
  let pfPtr := m0.regs.X2.toBitVec
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 1552
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp2144 : 2144 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 2144 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 2144) (by simpa [UInt64.toNat_toBitVec] using hsp2144)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 1552) (by simpa [UInt64.toNat_toBitVec] using (show 1552 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 1552 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 2144 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 1552 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hpkNw' : pkPtr.toNat + 40 ≤ 2 ^ 64 := hpkNw
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hldNw' : leafDomainAddr.toNat + 8 ≤ 2 ^ 64 := hldNw
  have hrcNw' : roundConstsAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
  have hpkAp' : pkPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 2144 ≤ pkPtr.toNat := hpkAp
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 2144 ≤ pfPtr.toNat := hpfAp
  have hldAp' : leafDomainAddr.toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2144 ≤ leafDomainAddr.toNat := hldAp
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 2144 ≤ roundConstsAddr.toNat := hrcAp
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 1552 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (592 + i) (by show 592 + i < 2144; omega))
    change (d.get? (sb + BitVec.ofNat 64 (592 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (592 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  have hliftSaved : ∀ {d1 d2 : DataMem},
      (∀ o, 1488 ≤ o → o < 1552 → o < 1496 ∨ 1504 ≤ o →
        d2.get? (frm + BitVec.ofNat 64 o) = d1.get? (frm + BitVec.ofNat 64 o)) →
      (WordAt d1 (frm + 1488#64) m0.regs.X29.toBitVec ∧
       WordAt d1 (frm + 1504#64) m0.regs.X30.toBitVec ∧
       WordAt d1 (frm + 1512#64) m0.regs.X23.toBitVec ∧
       WordAt d1 (frm + 1520#64) m0.regs.X22.toBitVec ∧
       WordAt d1 (frm + 1528#64) m0.regs.X21.toBitVec ∧
       WordAt d1 (frm + 1536#64) m0.regs.X20.toBitVec ∧
       WordAt d1 (frm + 1544#64) m0.regs.X19.toBitVec) →
      (WordAt d2 (frm + 1488#64) m0.regs.X29.toBitVec ∧
       WordAt d2 (frm + 1504#64) m0.regs.X30.toBitVec ∧
       WordAt d2 (frm + 1512#64) m0.regs.X23.toBitVec ∧
       WordAt d2 (frm + 1520#64) m0.regs.X22.toBitVec ∧
       WordAt d2 (frm + 1528#64) m0.regs.X21.toBitVec ∧
       WordAt d2 (frm + 1536#64) m0.regs.X20.toBitVec ∧
       WordAt d2 (frm + 1544#64) m0.regs.X19.toBitVec) := by
    intro d1 d2 heq ⟨w0, w1, w2, w3, w4, w5, w6⟩
    have lw : ∀ {o : Nat} {v : BitVec 64}, 1488 ≤ o → o + 8 ≤ 1552 → (o + 8 ≤ 1496 ∨ 1504 ≤ o) →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v :=
      fun {o} {v} h1 h2 h3 w i hi => by
        simp only [List.length_map, List.length_range] at hi
        rw [addr_add, heq (o + i) (by omega) (by omega) (by omega), ← addr_add]
        exact w i (by simp [hi])
    exact ⟨lw (by decide) (by decide) (by decide) w0, lw (by decide) (by decide) (by decide) w1,
      lw (by decide) (by decide) (by decide) w2, lw (by decide) (by decide) (by decide) w3,
      lw (by decide) (by decide) (by decide) w4, lw (by decide) (by decide) (by decide) w5,
      lw (by decide) (by decide) (by decide) w6⟩
  rw [hp.label VrfVerify.entry_at, show VrfVerify.entryOffset = 0 from rfl, Nat.add_zero]
  -- Step 1: b0 (prologue + call memcpy(frm, pk, 40))
  let env0 := Env.ofMachine m0 [(frm, 1552)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap m0.dmem (fun _ h => h), hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 1552 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b0_in_code (by decide) hp) vrf_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (frm, 1552) := rfl
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange (frm + 1488#64) 64) :=
    same_region_sub hm0' hwf0 hb0_0 (lo := 1488) (len := 64) (by decide) (by decide)
  have hsame0S : SameOutside m0.dmem st0.data.dmem (InRange sb 2144) := fun p hp' =>
    hsame0 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega))
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero frm)
  have hx0_0 : st0.data.regs.X0.toBitVec = frm := (hm0'.regs .X0 _ rfl).trans (BitVec.add_zero frm)
  have hx1_0 : st0.data.regs.X1.toBitVec = pkPtr := by
    have h := hm0'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_0 : st0.data.regs.X2.toNat = 40 := by
    have h := hm0'.regs .X2 _ rfl; sym_simp at h
    show (st0.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_0 : st0.data.regs.X19 = slot := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X19 _ rfl; sym_simp at h; exact h)
  have hx20_0 : st0.data.regs.X20.toBitVec = pfPtr := by
    have h := hm0'.regs .X20 _ rfl; sym_simp at h; exact h
  have hx21_0 : st0.data.regs.X21.toBitVec = 40#64 := by
    have h := hm0'.regs .X21 _ rfl; sym_simp at h; exact h
  have hx24_28_0 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hslots0 :
      WordAt st0.data.dmem (frm + 1488#64) m0.regs.X29.toBitVec ∧
      WordAt st0.data.dmem (frm + 1504#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 1512#64) m0.regs.X23.toBitVec ∧
      WordAt st0.data.dmem (frm + 1520#64) m0.regs.X22.toBitVec ∧
      WordAt st0.data.dmem (frm + 1528#64) m0.regs.X21.toBitVec ∧
      WordAt st0.data.dmem (frm + 1536#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 1544#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl⟩
  -- Call memcpy(frm, pkPtr, 40)
  have hmc0 : MemcpyPre st0.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx2_0]; intro i hi; exact hfrmMap st0.data.dmem hke0 i (by omega)
    · show Mapped st0.data.dmem st0.data.regs.X1.toBitVec st0.data.regs.X2.toNat
      rw [hx1_0, hx2_0]; intro i hi; exact hke0 _ (by have := hpkB i (by rw [hpkLen]; exact hi); rw [this]; rfl)
    · show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat; rw [hx0_0, hx2_0]; unfold NoWrap; omega
    · show NoWrap st0.data.regs.X1.toBitVec st0.data.regs.X2.toNat; rw [hx1_0, hx2_0]; exact hpkNw
    · show Apart st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat st0.data.regs.X1.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx1_0, hx2_0]; unfold Apart; omega
  refine call_then hpc0 hmemcpy hmc0 fun st1 hpc1 hmcPost1 => ?_
  obtain ⟨-, hpk1', hsame1_0, hsav1⟩ := hmcPost1
  rw [hx0_0, hx1_0, hx2_0] at hpk1'
  rw [hx0_0, hx2_0] at hsame1_0
  have hpk1 : BytesAt st1.data.dmem frm pkBytes.toList := by
    have hsrc : EthXmss.Model.Arm.bytesOf st0.data.dmem pkPtr 40 = pkBytes.toList :=
      bytesOf_eq_of_bytesAt (fun i hi => by
        rw [hpkLen] at hi
        rw [hsame0S _ (by rw [inRange_iff hsbNw, add_toNat (a := pkPtr) (by omega)]; omega)]
        exact hpkB i (by rw [hpkLen]; exact hi)) hpkLen
    rwa [hsrc] at hpk1'
  have hpc1' : st1.pc = Host.addrOf (k + VrfVerify.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show VrfVerify.b0Offset + VrfVerify.b0.length = VrfVerify.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx19_1 : st1.data.regs.X19 = slot := (hsav1.1 .X19 (by decide)).trans hx19_0
  have hx20_1 : st1.data.regs.X20.toBitVec = pfPtr := by
    show (st1.data.regs.getXReg .X20).toBitVec = _; rw [hsav1.1 .X20 (by decide)]; exact hx20_0
  have hx21_1 : st1.data.regs.X21.toBitVec = 40#64 := by
    show (st1.data.regs.getXReg .X21).toBitVec = _; rw [hsav1.1 .X21 (by decide)]; exact hx21_0
  have hx24_28_1 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav1.1 _ (by decide)).trans (hx24_28_0 _ (by simp))
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame1_0 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega)), hsame0S p hp']
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  have hslots1 := hliftSaved (fun o ho1 ho2 _ =>
    hsame1_0 _ (by rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)]; omega)) hslots0
  -- Step 2: b1 (call memcpy(frm + 1320, pfPtr, 40) -> secret)
  let env1 := Env.ofMachine st1.data [(frm, 1552)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨hfrmMap st1.data.dmem hke1, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1 : Match env1 sB1 st1.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp1.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 hwf1 hpc1' hm1
    fun st1b hm1' hpc1b => ?_
  have hd1b : st1b.data.dmem = st1.data.dmem := hm1'.dmem_eq hwf1 rfl
  have hsp1b : st1b.data.regs.SP.toBitVec = frm := (hm1'.sp).trans (BitVec.add_zero frm)
  have hx0_1b : st1b.data.regs.X0.toBitVec = frm + 1320#64 := by
    have h := hm1'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_1b : st1b.data.regs.X1.toBitVec = pfPtr := by
    have h := hm1'.regs .X1 _ rfl; sym_simp at h
    simp only [env1, Env.ofMachine_regs, Reg64s.getXReg, hx20_1] at h; exact h
  have hx2_1b : st1b.data.regs.X2.toNat = 40 := by
    have h := hm1'.regs .X2 _ rfl; sym_simp at h
    show (st1b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_1b : st1b.data.regs.X19 = slot := (Match.reg_eq (r := .X19) hm1 hm1' rfl rfl).trans hx19_1
  have hx20_1b : st1b.data.regs.X20.toBitVec = pfPtr := by
    have h : st1b.data.regs.X20 = st1.data.regs.X20 := Match.reg_eq (r := .X20) hm1 hm1' rfl rfl; rw [h, hx20_1]
  have hx21_1b : st1b.data.regs.X21.toBitVec = 40#64 := by
    have h : st1b.data.regs.X21 = st1.data.regs.X21 := Match.reg_eq (r := .X21) hm1 hm1' rfl rfl; rw [h, hx21_1]
  have hx22_1b : st1b.data.regs.X22.toBitVec = frm + 40#64 := by
    have h := hm1'.regs .X22 _ rfl; sym_simp at h; exact h
  have hx23_1b : st1b.data.regs.X23.toBitVec = frm + 1320#64 := by
    have h := hm1'.regs .X23 _ rfl; sym_simp at h; exact h
  have hx24_28_1b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st1b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm1 hm1' rfl rfl).trans (hx24_28_1 _ (by simp))
  -- Call memcpy(frm + 1320, pfPtr, 40)
  have hmc1 : MemcpyPre st1b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st1b.data.dmem st1b.data.regs.X0.toBitVec st1b.data.regs.X2.toNat
      rw [hd1b, hx0_1b, hx2_1b]; intro i hi; rw [addr_add]; exact hfrmMap st1.data.dmem hke1 (1320 + i) (by omega)
    · show Mapped st1b.data.dmem st1b.data.regs.X1.toBitVec st1b.data.regs.X2.toNat
      rw [hd1b, hx1_1b, hx2_1b]; intro i hi; exact hke1 _ (by have := hpfB i (by rw [hpfLen]; omega); rw [this]; rfl)
    · show NoWrap st1b.data.regs.X0.toBitVec st1b.data.regs.X2.toNat
      rw [hx0_1b, hx2_1b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show NoWrap st1b.data.regs.X1.toBitVec st1b.data.regs.X2.toNat
      rw [hx1_1b, hx2_1b]; unfold NoWrap; omega
    · show Apart st1b.data.regs.X0.toBitVec st1b.data.regs.X2.toNat st1b.data.regs.X1.toBitVec st1b.data.regs.X2.toNat
      rw [hx0_1b, hx1_1b, hx2_1b]; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc1b hmemcpy hmc1 fun st2 hpc2 hmcPost2 => ?_
  obtain ⟨-, hsec2', hsame2_1, hsav2⟩ := hmcPost2
  rw [hx0_1b, hx1_1b, hx2_1b, hd1b] at hsec2'
  rw [hx0_1b, hx2_1b, hd1b] at hsame2_1
  let secret := proofBytes.toList.take 40
  have hsecLen : secret.length = 40 := by simp [secret, hpfLen]
  have hsec2 : BytesAt st2.data.dmem (frm + 1320#64) secret := by
    have hsrc : EthXmss.Model.Arm.bytesOf st1.data.dmem pfPtr 40 = secret :=
      bytesOf_eq_of_bytesAt (fun i hi => by
        have hi40 : i < 40 := by rwa [hsecLen] at hi
        rw [hsame1 _ (by rw [inRange_iff hsbNw, add_toNat (a := pfPtr) (by omega)]; omega)]
        have hb := hpfB i (by rw [hpfLen]; omega)
        simpa only [secret, List.getElem_take] using hb) hsecLen
    rwa [hsrc] at hsec2'
  have hpc2' : st2.pc = Host.addrOf (k + VrfVerify.b2Offset) := by
    rw [hpc2, Nat.add_assoc, show VrfVerify.b1Offset + VrfVerify.b1.length = VrfVerify.b2Offset by decide]
  have hsp2 : st2.data.regs.SP.toBitVec = frm := by rw [hsav2.2.1, hsp1b]
  have hx19_2 : st2.data.regs.X19 = slot := (hsav2.1 .X19 (by decide)).trans hx19_1b
  have hx20_2 : st2.data.regs.X20.toBitVec = pfPtr := by
    show (st2.data.regs.getXReg .X20).toBitVec = _; rw [hsav2.1 .X20 (by decide)]; exact hx20_1b
  have hx21_2 : st2.data.regs.X21.toBitVec = 40#64 := by
    show (st2.data.regs.getXReg .X21).toBitVec = _; rw [hsav2.1 .X21 (by decide)]; exact hx21_1b
  have hx22_2 : st2.data.regs.X22.toBitVec = frm + 40#64 := by
    show (st2.data.regs.getXReg .X22).toBitVec = _; rw [hsav2.1 .X22 (by decide)]; exact hx22_1b
  have hx23_2 : st2.data.regs.X23.toBitVec = frm + 1320#64 := by
    show (st2.data.regs.getXReg .X23).toBitVec = _; rw [hsav2.1 .X23 (by decide)]; exact hx23_1b
  have hx24_28_2 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st2.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav2.1 _ (by decide)).trans (hx24_28_1b _ (by simp))
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame2_1 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame1 p hp']
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2.2 p (by rw [hd1b]; exact hke1 p hp')
  have hpk2 : BytesAt st2.data.dmem frm pkBytes.toList := fun i hi => by
    rw [hpkLen] at hi
    rw [hsame2_1 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
    exact hpk1 i (by rw [hpkLen]; exact hi)
  have hslots2 := hliftSaved (fun o ho1 ho2 _ =>
    hsame2_1 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)) hslots1
  -- Step 3: b2 (call memcpy(frm + 40, pfPtr + 40, 1280) -> siblings)
  let env2 := Env.ofMachine st2.data [(frm, 1552)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hfrmMap st2.data.dmem hke2, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match env2 sB2 st2.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp2.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 hwf2 hpc2' hm2
    fun st2b hm2' hpc2b => ?_
  have hd2b : st2b.data.dmem = st2.data.dmem := hm2'.dmem_eq hwf2 rfl
  have hsp2b : st2b.data.regs.SP.toBitVec = frm := (hm2'.sp).trans (BitVec.add_zero frm)
  have hx0_2b : st2b.data.regs.X0.toBitVec = frm + 40#64 := hm2'.regs .X0 _ rfl
  have hx1_2b : st2b.data.regs.X1.toBitVec = pfPtr + 40#64 := by
    have h := hm2'.regs .X1 _ rfl; sym_simp at h
    simp only [env2, Env.ofMachine_regs, Reg64s.getXReg, hx20_2] at h; exact h
  have hx2_2b : st2b.data.regs.X2.toNat = 1280 := by
    have h := hm2'.regs .X2 _ rfl; sym_simp at h
    show (st2b.data.regs.getXReg .X2).toBitVec.toNat = 1280; rw [h]; rfl
  have hx19_2b : st2b.data.regs.X19 = slot := (Match.reg_eq (r := .X19) hm2 hm2' rfl rfl).trans hx19_2
  have hx20_2b : st2b.data.regs.X20.toBitVec = 1280#64 := by
    have h := hm2'.regs .X20 _ rfl; sym_simp at h; exact h
  have hx21_2b : st2b.data.regs.X21.toBitVec = 40#64 := by
    have h : st2b.data.regs.X21 = st2.data.regs.X21 := Match.reg_eq (r := .X21) hm2 hm2' rfl rfl; rw [h, hx21_2]
  have hx22_2b : st2b.data.regs.X22.toBitVec = frm + 40#64 := by
    have h : st2b.data.regs.X22 = st2.data.regs.X22 := Match.reg_eq (r := .X22) hm2 hm2' rfl rfl; rw [h, hx22_2]
  have hx23_2b : st2b.data.regs.X23.toBitVec = frm + 1320#64 := by
    have h : st2b.data.regs.X23 = st2.data.regs.X23 := Match.reg_eq (r := .X23) hm2 hm2' rfl rfl; rw [h, hx23_2]
  have hx24_28_2b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st2b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm2 hm2' rfl rfl).trans (hx24_28_2 _ (by simp))
  -- Call memcpy(frm + 40, pfPtr + 40, 1280)
  have hmc2 : MemcpyPre st2b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st2b.data.dmem st2b.data.regs.X0.toBitVec st2b.data.regs.X2.toNat
      rw [hd2b, hx0_2b, hx2_2b]; intro i hi; rw [addr_add]; exact hfrmMap st2.data.dmem hke2 (40 + i) (by omega)
    · show Mapped st2b.data.dmem st2b.data.regs.X1.toBitVec st2b.data.regs.X2.toNat
      rw [hd2b, hx1_2b, hx2_2b]; intro i hi; rw [addr_add]; exact hke2 _ (by have := hpfB (40 + i) (by rw [hpfLen]; omega); rw [this]; rfl)
    · show NoWrap st2b.data.regs.X0.toBitVec st2b.data.regs.X2.toNat
      rw [hx0_2b, hx2_2b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show NoWrap st2b.data.regs.X1.toBitVec st2b.data.regs.X2.toNat
      rw [hx1_2b, hx2_2b]; unfold NoWrap; rw [add_toNat (a := pfPtr) (by omega)]; omega
    · show Apart st2b.data.regs.X0.toBitVec st2b.data.regs.X2.toNat st2b.data.regs.X1.toBitVec st2b.data.regs.X2.toNat
      rw [hx0_2b, hx1_2b, hx2_2b]; unfold Apart; rw [add_toNat (a := frm) (by omega), add_toNat (a := pfPtr) (by omega)]; omega
  refine call_then hpc2b hmemcpy hmc2 fun st3 hpc3 hmcPost3 => ?_
  obtain ⟨-, hsibs3', hsame3_2, hsav3⟩ := hmcPost3
  rw [hx0_2b, hx1_2b, hx2_2b, hd2b] at hsibs3'
  rw [hx0_2b, hx2_2b, hd2b] at hsame3_2
  have hsibs3 : BytesAt st3.data.dmem (frm + 40#64) (proofBytes.toList.drop 40) := by
    have hsrc : EthXmss.Model.Arm.bytesOf st2.data.dmem (pfPtr + 40#64) 1280 = proofBytes.toList.drop 40 :=
      bytesOf_eq_of_bytesAt (fun i hi => by
        have hi1280 : i < 1280 := by simp [hpfLen] at hi; exact hi
        rw [addr_add, hsame2 _ (by rw [inRange_iff hsbNw, add_toNat (a := pfPtr) (by omega)]; omega)]
        have hb := hpfB (40 + i) (by rw [hpfLen]; omega)
        simpa only [List.getElem_drop] using hb) (by simp [hpfLen])
    rwa [hsrc] at hsibs3'
  have hpc3' : st3.pc = Host.addrOf (k + VrfVerify.b3Offset) := by
    rw [hpc3, Nat.add_assoc, show VrfVerify.b2Offset + VrfVerify.b2.length = VrfVerify.b3Offset by decide]
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by rw [hsav3.2.1, hsp2b]
  have hx19_3 : st3.data.regs.X19 = slot := (hsav3.1 .X19 (by decide)).trans hx19_2b
  have hx20_3 : st3.data.regs.X20.toBitVec = 1280#64 := by
    show (st3.data.regs.getXReg .X20).toBitVec = _; rw [hsav3.1 .X20 (by decide)]; exact hx20_2b
  have hx21_3 : st3.data.regs.X21.toBitVec = 40#64 := by
    show (st3.data.regs.getXReg .X21).toBitVec = _; rw [hsav3.1 .X21 (by decide)]; exact hx21_2b
  have hx22_3 : st3.data.regs.X22.toBitVec = frm + 40#64 := by
    show (st3.data.regs.getXReg .X22).toBitVec = _; rw [hsav3.1 .X22 (by decide)]; exact hx22_2b
  have hx23_3 : st3.data.regs.X23.toBitVec = frm + 1320#64 := by
    show (st3.data.regs.getXReg .X23).toBitVec = _; rw [hsav3.1 .X23 (by decide)]; exact hx23_2b
  have hx24_28_3 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st3.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav3.1 _ (by decide)).trans (hx24_28_2b _ (by simp))
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame3_2 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame2 p hp']
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2.2 p (by rw [hd2b]; exact hke2 p hp')
  have hpk3 : BytesAt st3.data.dmem frm pkBytes.toList := fun i hi => by
    rw [hpkLen] at hi
    rw [hsame3_2 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
    exact hpk2 i (by rw [hpkLen]; exact hi)
  have hsec3 : BytesAt st3.data.dmem (frm + 1320#64) secret := fun i hi => by
    rw [hsecLen] at hi
    rw [addr_add, hsame3_2 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega), ← addr_add]
    exact hsec2 i (by rw [hsecLen]; exact hi)
  have hslots3 := hliftSaved (fun o ho1 ho2 _ =>
    hsame3_2 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)) hslots2
  -- Step 4: b3 (build 3-part slice at [frm+1400..frm+1448), store slot at [frm+1496], call shake256)
  let env3 := Env.ofMachine st3.data [(frm, 1552)]
  have hwf3 : env3.WF := Env.wf_of ⟨⟨hfrmMap st3.data.dmem hke3, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm3 : Match env3 sB3 st3.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp3.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 hwf3 hpc3' hm3
    fun st3b hm3' hpc3b => ?_
  have hb3_0 : env3.regions[0]? = some (frm, 1552) := rfl
  have hsame3b_3 : SameOutside st3.data.dmem st3b.data.dmem
      (fun p => InRange (frm + 1400#64) 88 p ∨ InRange (frm + 1496#64) 8 p) :=
    same_region_sub2 hm3' hwf3 hb3_0 (lo1 := 1400) (len1 := 88) (lo2 := 1496) (len2 := 8) (by decide) (by decide)
  have hsame3b : SameOutside m0.dmem st3b.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame3b_3 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; rw [inRange_iff hsbNw]; omega)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h2; rw [inRange_iff hsbNw]; omega)),
      hsame3 p hp']
  have hke3b : Kept m0.dmem st3b.data.dmem := fun p hp' => hm3'.kept hwf3 p (hke3 p hp')
  have hsp3b : st3b.data.regs.SP.toBitVec = frm := (hm3'.sp).trans (BitVec.add_zero frm)
  have hx0_3b : st3b.data.regs.X0.toBitVec = frm + 1400#64 := by
    have h := hm3'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_3b : st3b.data.regs.X1.toNat = 3 := by
    have h := hm3'.regs .X1 _ rfl; sym_simp at h
    show (st3b.data.regs.getXReg .X1).toBitVec.toNat = 3; rw [h]; rfl
  have hx2_3b : st3b.data.regs.X2.toBitVec = frm + 1448#64 := by
    have h := hm3'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_3b : st3b.data.regs.X19 = slot := (Match.reg_eq (r := .X19) hm3 hm3' rfl rfl).trans hx19_3
  have hx20_3b : st3b.data.regs.X20.toBitVec = 1280#64 := by
    have h : st3b.data.regs.X20 = st3.data.regs.X20 := Match.reg_eq (r := .X20) hm3 hm3' rfl rfl; rw [h, hx20_3]
  have hx21_3b : st3b.data.regs.X21.toBitVec = 40#64 := by
    have h : st3b.data.regs.X21 = st3.data.regs.X21 := Match.reg_eq (r := .X21) hm3 hm3' rfl rfl; rw [h, hx21_3]
  have hx22_3b : st3b.data.regs.X22.toBitVec = frm + 40#64 := by
    have h : st3b.data.regs.X22 = st3.data.regs.X22 := Match.reg_eq (r := .X22) hm3 hm3' rfl rfl; rw [h, hx22_3]
  have hx24_28_3b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st3b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm3 hm3' rfl rfl).trans (hx24_28_3 _ (by simp))
  have hnot3b : ∀ o, o < 1400 ∨ (1488 ≤ o ∧ o < 1496) ∨ (1504 ≤ o ∧ o < 1552) →
      st3b.data.dmem.get? (frm + BitVec.ofNat 64 o) = st3.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho =>
    hsame3b_3 _ (by
      rintro (h1 | h2)
      · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h1; omega
      · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h2; omega)
  -- Prepare Shake256Pre for leaf
  let slotLe := LeanVrf.littleEndian 8 slot.toNat
  have hslotLeLen : slotLe.length = 8 := by simp [slotLe, LeanVrf.littleEndian]
  let leafParts : List (BitVec 64 × List UInt8) :=
    [(leafDomainAddr, LeanVrf.leafDomain), (frm + 1320#64, secret), (frm + 1496#64, slotLe)]
  have hsbShk : stackBelow st3b.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st3b.data.regs.SP.toBitVec - 592#64).toNat = sb.toNat
    rw [hsp3b, sub_toNat (by omega)]; omega
  have hslot3b : BytesAt st3b.data.dmem (frm + 1496#64) slotLe := by
    apply bytesAt_wordAt_slot slot
    exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by
      sym_simp; simp only [env3, Env.ofMachine_regs, Reg64s.getXReg, hx19_3])
  have hsec3b : BytesAt st3b.data.dmem (frm + 1320#64) secret := fun i hi => by
    rw [hsecLen] at hi
    rw [addr_add, hnot3b (1320 + i) (by omega), ← addr_add]
    exact hsec3 i (by rw [hsecLen]; exact hi)
  have hld3b : BytesAt st3b.data.dmem leafDomainAddr LeanVrf.leafDomain := fun i hi => by
    have hi8 : i < 8 := by simpa [LeanVrf.leafDomain] using hi
    rw [hsame3b _ (by rw [inRange_iff hsbNw, add_toNat (a := leafDomainAddr) (by omega)]; omega)]
    exact (hldB i (by rw [hldLen]; exact hi8)).trans (by simp [leafDomainBytes_eq])
  have hshkPre1 : Shake256Pre leafParts st3b.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st3b.data 592 = sb := hsbShk
    refine ⟨.inr rfl, by rw [hx1_3b]; rfl,
      by intro p hp'; simp only [leafParts, List.mem_cons, List.not_mem_nil, or_false] at hp'
         rcases hp' with rfl | rfl | rfl <;> simp [LeanVrf.leafDomain, hsecLen, hslotLeLen],
      by simp [leafParts, LeanVrf.leafDomain, hsecLen, hslotLeLen],
      ⟨by show st3b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp3b]; exact hfrmAl,
       by show 592 ≤ st3b.data.regs.SP.toBitVec.toNat; rw [hsp3b]; omega, fun i hi => by
         show (st3b.data.dmem.get? (stackBelow st3b.data 592 + BitVec.ofNat 64 i)).isSome = true
         rw [hsbShk']; exact hke3b _ (hstk.2.2 i (by show i < 2144; omega))⟩,
      ⟨fun i hi => by
         have hi192 : i < 192 := by rwa [← roundConstsBytes_eq, roundConstsBytes_length] at hi
         rw [show vrfRcAddr = roundConstsAddr from rfl,
             hsame3b _ (by rw [inRange_iff hsbNw, add_toNat (a := roundConstsAddr) (by omega)]; omega)]
         exact (hrcB i (by rw [hrcLen]; exact hi192)).trans (by simp [roundConstsBytes_eq]),
       hrcNw, by rw [show vrfRcAddr = roundConstsAddr from rfl, hsbShk']; unfold Apart; omega⟩,
      by rw [hx0_3b]; show NoWrap (frm + 1400#64) (16 * 3); unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx0_3b, hsbShk']; show Apart (frm + 1400#64) (16 * 3) sb 592; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega,
      fun idx hidx => ?_,
      by rw [hx2_3b]; intro i hi; rw [addr_add]; exact hfrmMap st3b.data.dmem hke3b (1448 + i) (by omega),
      by rw [hx2_3b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx2_3b, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
    have hidx3 : idx < 3 := hidx
    interval_cases idx
    · dsimp only [leafParts, List.getElem_cons_zero]
      have hldL : LeanVrf.leafDomain.length = 8 := by decide
      refine ⟨by rw [hx0_3b, BitVec.add_zero]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp),
        by rw [hx0_3b, addr_add, hldL]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp),
        hld3b, by rw [hldL]; exact hldNw, by rw [hldL, hsbShk']; unfold Apart; omega⟩
    · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_3b, addr_add]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp; simp only [env3, Env.ofMachine_regs, Reg64s.getXReg, hx23_3]),
        by rw [hx0_3b, addr_add, hsecLen]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp; simp only [env3, Env.ofMachine_regs, Reg64s.getXReg, hx21_3]),
        hsec3b, by rw [hsecLen]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
        by rw [hsecLen, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
    · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_3b, addr_add]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp; rfl),
        by rw [hx0_3b, addr_add, hslotLeLen]; exact wordAt_of_eq (wordAt_write hm3' hb3_0 (by decide) rfl) (by sym_simp),
        hslot3b, by rw [hslotLeLen]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
        by rw [hslotLeLen, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
  refine call_then hpc3b (hshake leafParts) hshkPre1 fun st4 hpc4 hshkPost1 => ?_
  obtain ⟨hleaf4, hsame4_3b, hsav4⟩ := hshkPost1
  rw [hx2_3b] at hleaf4
  rw [hx2_3b, hsbShk] at hsame4_3b
  dsimp only [shake256Stack] at hsame4_3b
  have hleafEq : LeanVrf.shake40 (leafParts.flatMap Prod.snd) = LeanVrf.leaf secret slot.toNat := by
    simp only [leafParts, List.flatMap_cons, List.flatMap_nil, List.append_nil, LeanVrf.leaf, slotLe, List.append_assoc]
  rw [hleafEq] at hleaf4
  have hleafLen : (LeanVrf.leaf secret slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hsecLen, LeanVrf.littleEndian])
  have hpc4' : st4.pc = Host.addrOf (k + VrfVerify.b4Offset) := by
    rw [hpc4, Nat.add_assoc, show VrfVerify.b3Offset + VrfVerify.b3.length = VrfVerify.b4Offset by decide]
  have hsp4 : st4.data.regs.SP.toBitVec = frm := by rw [hsav4.2.1, hsp3b]
  have hx19_4 : st4.data.regs.X19 = slot := (hsav4.1 .X19 (by decide)).trans hx19_3b
  have hx20_4 : st4.data.regs.X20.toBitVec = 1280#64 := by
    show (st4.data.regs.getXReg .X20).toBitVec = _; rw [hsav4.1 .X20 (by decide)]; exact hx20_3b
  have hx21_4 : st4.data.regs.X21.toBitVec = 40#64 := by
    show (st4.data.regs.getXReg .X21).toBitVec = _; rw [hsav4.1 .X21 (by decide)]; exact hx21_3b
  have hx22_4 : st4.data.regs.X22.toBitVec = frm + 40#64 := by
    show (st4.data.regs.getXReg .X22).toBitVec = _; rw [hsav4.1 .X22 (by decide)]; exact hx22_3b
  have hx24_28_4 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st4.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav4.1 _ (by decide)).trans (hx24_28_3b _ (by simp))
  have hsame4 : SameOutside m0.dmem st4.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame4_3b p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; rw [inRange_iff hsbNw]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw]; omega)),
      hsame3b p hp']
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hsav4.2.2 p (hke3b p hp')
  -- Step 5: b4 (call memcpy(frm + 1360, frm + 1448, 40) -> cur)
  let env4 := Env.ofMachine st4.data [(frm, 1552)]
  have hwf4 : env4.WF := Env.wf_of ⟨⟨hfrmMap st4.data.dmem hke4, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm4 : Match env4 sB4 st4.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp4.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4 hwf4 hpc4' hm4
    fun st4b hm4' hpc4b => ?_
  have hd4b : st4b.data.dmem = st4.data.dmem := hm4'.dmem_eq hwf4 rfl
  have hsp4b : st4b.data.regs.SP.toBitVec = frm := (hm4'.sp).trans (BitVec.add_zero frm)
  have hx0_4b : st4b.data.regs.X0.toBitVec = frm + 1360#64 := by
    have h := hm4'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_4b : st4b.data.regs.X1.toBitVec = frm + 1448#64 := by
    have h := hm4'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_4b : st4b.data.regs.X2.toNat = 40 := by
    have h := hm4'.regs .X2 _ rfl; sym_simp at h
    show (st4b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_4b : st4b.data.regs.X19 = slot := (Match.reg_eq (r := .X19) hm4 hm4' rfl rfl).trans hx19_4
  have hx20_4b : st4b.data.regs.X20.toBitVec = 1280#64 := by
    have h : st4b.data.regs.X20 = st4.data.regs.X20 := Match.reg_eq (r := .X20) hm4 hm4' rfl rfl; rw [h, hx20_4]
  have hx21_4b : st4b.data.regs.X21.toBitVec = 40#64 := by
    have h : st4b.data.regs.X21 = st4.data.regs.X21 := Match.reg_eq (r := .X21) hm4 hm4' rfl rfl; rw [h, hx21_4]
  have hx22_4b : st4b.data.regs.X22.toBitVec = frm + 40#64 := by
    have h : st4b.data.regs.X22 = st4.data.regs.X22 := Match.reg_eq (r := .X22) hm4 hm4' rfl rfl; rw [h, hx22_4]
  have hx23_4b : st4b.data.regs.X23.toBitVec = frm + 1360#64 := by
    have h := hm4'.regs .X23 _ rfl; sym_simp at h; exact h
  have hx24_28_4b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st4b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm4 hm4' rfl rfl).trans (hx24_28_4 _ (by simp))
  have hmc4 : MemcpyPre st4b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st4b.data.dmem st4b.data.regs.X0.toBitVec st4b.data.regs.X2.toNat
      rw [hd4b, hx0_4b, hx2_4b]; intro i hi; rw [addr_add]; exact hfrmMap st4.data.dmem hke4 (1360 + i) (by omega)
    · show Mapped st4b.data.dmem st4b.data.regs.X1.toBitVec st4b.data.regs.X2.toNat
      rw [hd4b, hx1_4b, hx2_4b]; intro i hi; rw [addr_add]; exact hfrmMap st4.data.dmem hke4 (1448 + i) (by omega)
    · show NoWrap st4b.data.regs.X0.toBitVec st4b.data.regs.X2.toNat
      rw [hx0_4b, hx2_4b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show NoWrap st4b.data.regs.X1.toBitVec st4b.data.regs.X2.toNat
      rw [hx1_4b, hx2_4b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show Apart st4b.data.regs.X0.toBitVec st4b.data.regs.X2.toNat st4b.data.regs.X1.toBitVec st4b.data.regs.X2.toNat
      rw [hx0_4b, hx1_4b, hx2_4b]; unfold Apart; rw [add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc4b hmemcpy hmc4 fun st5 hpc5 hmcPost5 => .done _ ?_
  obtain ⟨-, hcur5', hsame5_4, hsav5⟩ := hmcPost5
  rw [hx0_4b, hx1_4b, hx2_4b, hd4b] at hcur5'
  rw [hx0_4b, hx2_4b, hd4b] at hsame5_4
  have hcur5 : BytesAt st5.data.dmem (frm + 1360#64) (LeanVrf.leaf secret slot.toNat) := by
    rw [bytesOf_eq_of_bytesAt hleaf4 hleafLen] at hcur5'; exact hcur5'
  have hmid5_3 : ∀ o, o < 1320 ∨ (1488 ≤ o ∧ o < 1496) ∨ (1504 ≤ o ∧ o < 1552) →
      st5.data.dmem.get? (frm + BitVec.ofNat 64 o) = st3.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho => by
    rw [hsame5_4 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega),
        hsame4_3b _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h1; omega
          · rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at h2; omega),
        hnot3b o (by omega)]
  refine ⟨by rw [hpc5, Nat.add_assoc, show VrfVerify.b4Offset + VrfVerify.b4.length = VrfVerify.b5Offset by decide],
    by decide, by rw [hsav5.2.1, hsp4b],
    by show (st5.data.regs.getXReg .X19).toBitVec = _
       rw [hsav5.1 .X19 (by decide)]; show st4b.data.regs.X19.toBitVec = _; rw [hx19_4b]; exact (BitVec.ushiftRight_zero _).symm,
    by show (st5.data.regs.getXReg .X20).toBitVec = _; rw [hsav5.1 .X20 (by decide)]; exact hx20_4b,
    by show (st5.data.regs.getXReg .X21).toBitVec = _; rw [hsav5.1 .X21 (by decide)]; exact hx21_4b,
    by show (st5.data.regs.getXReg .X22).toBitVec = _; rw [hsav5.1 .X22 (by decide)]; exact hx22_4b,
    by show (st5.data.regs.getXReg .X23).toBitVec = _; rw [hsav5.1 .X23 (by decide)]; exact hx23_4b,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav5.1 _ (by decide)).trans (hx24_28_4b _ (by simp)),
    hcur5,
    fun i hi => by rw [hpkLen] at hi; rw [hmid5_3 i (by omega)]; exact hpk3 i (by rw [hpkLen]; exact hi),
    fun i hi => by
      have hi1280 : i < 1280 := by simp [hpfLen] at hi; exact hi
      rw [addr_add, hmid5_3 (40 + i) (by omega), ← addr_add]; exact hsibs3 i hi,
    hliftSaved (fun o ho1 ho2 ho3 => hmid5_3 o (by omega)) hslots3,
    fun p hp' =>
      (hsame5_4 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega))).trans
        (hsame4 p hp'),
    fun p hp' => hsav5.2.2 p (by rw [hd4b]; exact hke4 p hp')⟩

/-- Phase 2: one iteration of the 32-level Merkle climb loop (`b5`, `shake256`, `b6`, `memcpy`, `b7`). -/
private theorem climb_step (hp : Placed VrfVerify.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hshake : ∀ parts, Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts))
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) pkBytes proofBytes m0)
    {lvl : Nat} {st : MachineState}
    (hI : ClimbInv m0 k pkBytes.toList proofBytes.toList lvl st) :
    Eventually (step1 Host.exe)
      (fun st' => AfterClimb m0 k pkBytes.toList proofBytes.toList st' ∨
                  ClimbInv m0 k pkBytes.toList proofBytes.toList (lvl + 1) st') st := by
  obtain ⟨hstk, -, ⟨hrcB, hrcNw, hrcAp⟩, -, -⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, stackBottom] at hstk hrcAp
  have hlvlLt := hI.lt
  let slot := m0.regs.X1
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 1552
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp2144 : 2144 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 2144 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 2144) (by simpa [UInt64.toNat_toBitVec] using hsp2144)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 1552) (by simpa [UInt64.toNat_toBitVec] using (show 1552 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 1552 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 2144 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 1552 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hrcNw' : roundConstsAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 2144 ≤ roundConstsAddr.toNat := hrcAp
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 1552 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (592 + i) (by show 592 + i < 2144; omega))
    change (d.get? (sb + BitVec.ofNat 64 (592 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (592 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  -- Step 1: b5 (build 2-part slice at [frm+1448..frm+1480), shift X19, call shake256)
  let env5 := Env.ofMachine st.data [(frm, 1552)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨hfrmMap st.data.dmem hI.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm5 : Match env5 sB5 st.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hI.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 hwf5 hI.pc hm5
    fun st5b hm5' hpc5b => ?_
  have hb5_0 : env5.regions[0]? = some (frm, 1552) := rfl
  have hsame5b_st : SameOutside st.data.dmem st5b.data.dmem (InRange (frm + 1400#64) 80) :=
    same_region_sub hm5' hwf5 hb5_0 (lo := 1400) (len := 80) (by decide) (by decide)
  have hsame5b : SameOutside m0.dmem st5b.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame5b_st p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hI.same p hp']
  have hke5b : Kept m0.dmem st5b.data.dmem := fun p hp' => hm5'.kept hwf5 p (hI.kept p hp')
  have hsp5b : st5b.data.regs.SP.toBitVec = frm := (hm5'.sp).trans (BitVec.add_zero frm)
  have hx0_5b : st5b.data.regs.X0.toBitVec = frm + 1448#64 := by
    have h := hm5'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_5b : st5b.data.regs.X1.toNat = 2 := by
    have h := hm5'.regs .X1 _ rfl; sym_simp at h
    show (st5b.data.regs.getXReg .X1).toBitVec.toNat = 2; rw [h]; rfl
  have hx2_5b : st5b.data.regs.X2.toBitVec = frm + 1400#64 := by
    have h := hm5'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_5b : st5b.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h := hm5'.regs .X19 _ rfl; sym_simp at h
    simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hI.x19] at h
    rw [h]; exact shr1_iter slot.toBitVec lvl
  have hx20_5b : st5b.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    have h : st5b.data.regs.X20 = st.data.regs.X20 := Match.reg_eq (r := .X20) hm5 hm5' rfl rfl; rw [h, hI.x20]
  have hx21_5b : st5b.data.regs.X21.toBitVec = 40#64 := by
    have h : st5b.data.regs.X21 = st.data.regs.X21 := Match.reg_eq (r := .X21) hm5 hm5' rfl rfl; rw [h, hI.x21]
  have hx22_5b : st5b.data.regs.X22.toBitVec = frm + BitVec.ofNat 64 (40 + 40 * lvl) := by
    have h : st5b.data.regs.X22 = st.data.regs.X22 := Match.reg_eq (r := .X22) hm5 hm5' rfl rfl; rw [h, hI.x22]
  have hx23_5b : st5b.data.regs.X23.toBitVec = frm + 1360#64 := by
    have h : st5b.data.regs.X23 = st.data.regs.X23 := Match.reg_eq (r := .X23) hm5 hm5' rfl rfl; rw [h, hI.x23]
  have hx24_28_5b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st5b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm5 hm5' rfl rfl).trans (hI.x24_28 _ (by simp))
  -- Build 2-part nodeParts
  let curBytes := climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList lvl
  let sibBytes := (proofBytes.toList.drop (40 * (lvl + 1))).take 40
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
    unfold LeanVrf.leaf; exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hcurLen : curBytes.length = 40 := length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen lvl (by omega)
  have hsibLen : sibBytes.length = 40 := by simp [sibBytes, hpfLen]; omega
  let bit0 := (slot.toNat >>> lvl) % 2 == 0
  let p0Addr := if bit0 then frm + 1360#64 else frm + BitVec.ofNat 64 (40 + 40 * lvl)
  let p1Addr := if bit0 then frm + BitVec.ofNat 64 (40 + 40 * lvl) else frm + 1360#64
  let p0Bytes := if bit0 then curBytes else sibBytes
  let p1Bytes := if bit0 then sibBytes else curBytes
  let nodeParts : List (BitVec 64 × List UInt8) := [(p0Addr, p0Bytes), (p1Addr, p1Bytes)]
  have hp0Len : p0Bytes.length = 40 := by dsimp only [p0Bytes]; split_ifs <;> assumption
  have hp1Len : p1Bytes.length = 40 := by dsimp only [p1Bytes]; split_ifs <;> assumption
  have hbit0Eq : ((slot.toBitVec >>> lvl) &&& 1#64 == 0#64) = bit0 := by
    simpa [bit0, UInt64.toNat_toBitVec] using bit0_shift_eq slot.toBitVec lvl
  have hcur5b : BytesAt st5b.data.dmem (frm + 1360#64) curBytes := fun i hi => by
    rw [hcurLen] at hi
    rw [addr_add, hsame5b_st _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega), ← addr_add]
    exact hI.cur i (by rw [hcurLen]; exact hi)
  have hsib5b : BytesAt st5b.data.dmem (frm + BitVec.ofNat 64 (40 + 40 * lvl)) sibBytes := fun i hi => by
    rw [hsibLen] at hi
    rw [addr_add, hsame5b_st _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
    have hsi := hI.sibs (40 * lvl + i) (by simp [hpfLen]; omega)
    rw [addr_add, show 40 + (40 * lvl + i) = 40 + 40 * lvl + i by omega] at hsi
    simpa [sibBytes, show 40 * (lvl + 1) + i = 40 + (40 * lvl + i) by omega] using hsi
  have hsbShk : stackBelow st5b.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st5b.data.regs.SP.toBitVec - 592#64).toNat = sb.toNat
    rw [hsp5b, sub_toNat (by omega)]; omega
  have hshkPre2 : Shake256Pre nodeParts st5b.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st5b.data 592 = sb := hsbShk
    refine ⟨.inl rfl, by rw [hx1_5b]; rfl,
      by intro p hp'; simp only [nodeParts, List.mem_cons, List.not_mem_nil, or_false] at hp'
         rcases hp' with rfl | rfl <;> simp [hp0Len, hp1Len],
      by simp [nodeParts, hp0Len, hp1Len],
      ⟨by show st5b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp5b]; exact hfrmAl,
       by show 592 ≤ st5b.data.regs.SP.toBitVec.toNat; rw [hsp5b]; omega, fun i hi => by
         show (st5b.data.dmem.get? (stackBelow st5b.data 592 + BitVec.ofNat 64 i)).isSome = true
         rw [hsbShk']; exact hke5b _ (hstk.2.2 i (by show i < 2144; omega))⟩,
      ⟨fun i hi => by
         have hi192 : i < 192 := by rwa [← roundConstsBytes_eq, roundConstsBytes_length] at hi
         rw [show vrfRcAddr = roundConstsAddr from rfl,
             hsame5b _ (by rw [inRange_iff hsbNw, add_toNat (a := roundConstsAddr) (by omega)]; omega)]
         exact (hrcB i (by rw [hrcLen]; exact hi192)).trans (by simp [roundConstsBytes_eq]),
       hrcNw, by rw [show vrfRcAddr = roundConstsAddr from rfl, hsbShk']; unfold Apart; omega⟩,
      by rw [hx0_5b]; show NoWrap (frm + 1448#64) (16 * 2); unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx0_5b, hsbShk']; show Apart (frm + 1448#64) (16 * 2) sb 592; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega,
      fun idx hidx => ?_,
      by rw [hx2_5b]; intro i hi; rw [addr_add]; exact hfrmMap st5b.data.dmem hke5b (1400 + i) (by omega),
      by rw [hx2_5b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx2_5b, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
    have hidx2 : idx < 2 := hidx
    interval_cases idx
    · dsimp only [nodeParts, List.getElem_cons_zero]
      refine ⟨by rw [hx0_5b, BitVec.add_zero]; exact wordAt_of_eq (wordAt_write hm5' hb5_0 (by decide) rfl) (by
          sym_simp; simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hI.x19, hI.x22, hI.x23,
            show m0.regs.X1 = slot from rfl, hbit0Eq]; rfl),
        by rw [hx0_5b, addr_add, hp0Len]; exact wordAt_of_eq (wordAt_write hm5' hb5_0 (by decide) rfl) (by
          sym_simp; simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hI.x21]),
        by dsimp only [p0Addr, p0Bytes]; split_ifs; exact hcur5b; exact hsib5b,
        by rw [hp0Len]; dsimp only [p0Addr]; split_ifs <;> (unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega),
        by rw [hp0Len, hsbShk']; dsimp only [p0Addr]; split_ifs <;> (unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega)⟩
    · dsimp only [nodeParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_5b, addr_add]; exact wordAt_of_eq (wordAt_write hm5' hb5_0 (by decide) rfl) (by
          sym_simp; simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hI.x19, hI.x22, hI.x23,
            show m0.regs.X1 = slot from rfl, hbit0Eq]; rfl),
        by rw [hx0_5b, addr_add, hp1Len]; exact wordAt_of_eq (wordAt_write hm5' hb5_0 (by decide) rfl) (by
          sym_simp; simp only [env5, Env.ofMachine_regs, Reg64s.getXReg, hI.x21]),
        by dsimp only [p1Addr, p1Bytes]; split_ifs; exact hsib5b; exact hcur5b,
        by rw [hp1Len]; dsimp only [p1Addr]; split_ifs <;> (unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega),
        by rw [hp1Len, hsbShk']; dsimp only [p1Addr]; split_ifs <;> (unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega)⟩
  refine call_then hpc5b (hshake nodeParts) hshkPre2 fun st6 hpc6 hshkPost2 => ?_
  obtain ⟨hnode6, hsame6_5b, hsav6⟩ := hshkPost2
  rw [hx2_5b] at hnode6
  rw [hx2_5b, hsbShk] at hsame6_5b
  dsimp only [shake256Stack] at hsame6_5b
  have hnodeEq : LeanVrf.shake40 (nodeParts.flatMap Prod.snd) =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1) := by
    simp only [nodeParts, List.flatMap_cons, List.flatMap_nil, List.append_nil, climbTo, LeanVrf.node]
    dsimp only [p0Bytes, p1Bytes, bit0, curBytes, sibBytes]
    split_ifs <;> rfl
  rw [hnodeEq] at hnode6
  have hnextLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)).length = 40 :=
    length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen (lvl + 1) (by omega)
  have hpc6' : st6.pc = Host.addrOf (k + VrfVerify.b6Offset) := by
    rw [hpc6, Nat.add_assoc, show VrfVerify.b5Offset + VrfVerify.b5.length = VrfVerify.b6Offset by decide]
  have hsp6 : st6.data.regs.SP.toBitVec = frm := by rw [hsav6.2.1, hsp5b]
  have hx19_6 : st6.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    show (st6.data.regs.getXReg .X19).toBitVec = _; rw [hsav6.1 .X19 (by decide)]; exact hx19_5b
  have hx20_6 : st6.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    show (st6.data.regs.getXReg .X20).toBitVec = _; rw [hsav6.1 .X20 (by decide)]; exact hx20_5b
  have hx21_6 : st6.data.regs.X21.toBitVec = 40#64 := by
    show (st6.data.regs.getXReg .X21).toBitVec = _; rw [hsav6.1 .X21 (by decide)]; exact hx21_5b
  have hx22_6 : st6.data.regs.X22.toBitVec = frm + BitVec.ofNat 64 (40 + 40 * lvl) := by
    show (st6.data.regs.getXReg .X22).toBitVec = _; rw [hsav6.1 .X22 (by decide)]; exact hx22_5b
  have hx23_6 : st6.data.regs.X23.toBitVec = frm + 1360#64 := by
    show (st6.data.regs.getXReg .X23).toBitVec = _; rw [hsav6.1 .X23 (by decide)]; exact hx23_5b
  have hx24_28_6 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st6.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav6.1 _ (by decide)).trans (hx24_28_5b _ (by simp))
  have hsame6 : SameOutside m0.dmem st6.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame6_5b p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; rw [inRange_iff hsbNw]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw]; omega)),
      hsame5b p hp']
  have hke6 : Kept m0.dmem st6.data.dmem := fun p hp' => hsav6.2.2 p (hke5b p hp')
  -- Step 2: b6 (call memcpy(frm + 1360, frm + 1400, 40) -> update cur)
  let env6 := Env.ofMachine st6.data [(frm, 1552)]
  have hwf6 : env6.WF := Env.wf_of ⟨⟨hfrmMap st6.data.dmem hke6, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm6 : Match env6 sB6 st6.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp6.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b6_in_code (by decide) hp) vrf_b6 hwf6 hpc6' hm6
    fun st6b hm6' hpc6b => ?_
  have hd6b : st6b.data.dmem = st6.data.dmem := hm6'.dmem_eq hwf6 rfl
  have hsp6b : st6b.data.regs.SP.toBitVec = frm := (hm6'.sp).trans (BitVec.add_zero frm)
  have hx0_6b : st6b.data.regs.X0.toBitVec = frm + 1360#64 := by
    have h := hm6'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_6b : st6b.data.regs.X1.toBitVec = frm + 1400#64 := by
    have h := hm6'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_6b : st6b.data.regs.X2.toNat = 40 := by
    have h := hm6'.regs .X2 _ rfl; sym_simp at h
    show (st6b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_6b : st6b.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h : st6b.data.regs.X19 = st6.data.regs.X19 := Match.reg_eq (r := .X19) hm6 hm6' rfl rfl; rw [h, hx19_6]
  have hx20_6b : st6b.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    have h : st6b.data.regs.X20 = st6.data.regs.X20 := Match.reg_eq (r := .X20) hm6 hm6' rfl rfl; rw [h, hx20_6]
  have hx21_6b : st6b.data.regs.X21.toBitVec = 40#64 := by
    have h : st6b.data.regs.X21 = st6.data.regs.X21 := Match.reg_eq (r := .X21) hm6 hm6' rfl rfl; rw [h, hx21_6]
  have hx22_6b : st6b.data.regs.X22.toBitVec = frm + BitVec.ofNat 64 (40 + 40 * lvl) := by
    have h : st6b.data.regs.X22 = st6.data.regs.X22 := Match.reg_eq (r := .X22) hm6 hm6' rfl rfl; rw [h, hx22_6]
  have hx23_6b : st6b.data.regs.X23.toBitVec = frm + 1360#64 := by
    have h : st6b.data.regs.X23 = st6.data.regs.X23 := Match.reg_eq (r := .X23) hm6 hm6' rfl rfl; rw [h, hx23_6]
  have hx24_28_6b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st6b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm6 hm6' rfl rfl).trans (hx24_28_6 _ (by simp))
  have hmc6 : MemcpyPre st6b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st6b.data.dmem st6b.data.regs.X0.toBitVec st6b.data.regs.X2.toNat
      rw [hd6b, hx0_6b, hx2_6b]; intro i hi; rw [addr_add]; exact hfrmMap st6.data.dmem hke6 (1360 + i) (by omega)
    · show Mapped st6b.data.dmem st6b.data.regs.X1.toBitVec st6b.data.regs.X2.toNat
      rw [hd6b, hx1_6b, hx2_6b]; intro i hi; rw [addr_add]; exact hfrmMap st6.data.dmem hke6 (1400 + i) (by omega)
    · show NoWrap st6b.data.regs.X0.toBitVec st6b.data.regs.X2.toNat
      rw [hx0_6b, hx2_6b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show NoWrap st6b.data.regs.X1.toBitVec st6b.data.regs.X2.toNat
      rw [hx1_6b, hx2_6b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show Apart st6b.data.regs.X0.toBitVec st6b.data.regs.X2.toNat st6b.data.regs.X1.toBitVec st6b.data.regs.X2.toNat
      rw [hx0_6b, hx1_6b, hx2_6b]; unfold Apart; rw [add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc6b hmemcpy hmc6 fun st7 hpc7 hmcPost7 => ?_
  obtain ⟨-, hcur7', hsame7_6, hsav7⟩ := hmcPost7
  rw [hx0_6b, hx1_6b, hx2_6b, hd6b] at hcur7'
  rw [hx0_6b, hx2_6b, hd6b] at hsame7_6
  have hcur7 : BytesAt st7.data.dmem (frm + 1360#64)
      (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)) := by
    rw [bytesOf_eq_of_bytesAt hnode6 hnextLen] at hcur7'; exact hcur7'
  have hpc7' : st7.pc = Host.addrOf (k + VrfVerify.b7Offset) := by
    rw [hpc7, Nat.add_assoc, show VrfVerify.b6Offset + VrfVerify.b6.length = VrfVerify.b7Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6b]
  have hx19_7 : st7.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    show (st7.data.regs.getXReg .X19).toBitVec = _; rw [hsav7.1 .X19 (by decide)]; exact hx19_6b
  have hx20_7 : st7.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    show (st7.data.regs.getXReg .X20).toBitVec = _; rw [hsav7.1 .X20 (by decide)]; exact hx20_6b
  have hx21_7 : st7.data.regs.X21.toBitVec = 40#64 := by
    show (st7.data.regs.getXReg .X21).toBitVec = _; rw [hsav7.1 .X21 (by decide)]; exact hx21_6b
  have hx22_7 : st7.data.regs.X22.toBitVec = frm + BitVec.ofNat 64 (40 + 40 * lvl) := by
    show (st7.data.regs.getXReg .X22).toBitVec = _; rw [hsav7.1 .X22 (by decide)]; exact hx22_6b
  have hx23_7 : st7.data.regs.X23.toBitVec = frm + 1360#64 := by
    show (st7.data.regs.getXReg .X23).toBitVec = _; rw [hsav7.1 .X23 (by decide)]; exact hx23_6b
  have hx24_28_7 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st7.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav7.1 _ (by decide)).trans (hx24_28_6b _ (by simp))
  have hsame7 : SameOutside m0.dmem st7.data.dmem (InRange sb 2144) := fun p hp' => by
    rw [hsame7_6 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame6 p hp']
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (by rw [hd6b]; exact hke6 p hp')
  -- Step 3: b7 (`subs x20, x20, #40; add x22, x22, #40; b.ne .LVrfVerify_1`)
  refine exec_at (infix_of VrfVerify.b7_in_code (by decide) hp) vrf_b7 (Env.wf_nil _) hpc7' (match_nil _)
    fun st8 hm8 hpc8 => ?_
  have hd8 : st8.data.dmem = st7.data.dmem := hm8.dmem_eq (Env.wf_nil _) rfl
  have hsp8 : st8.data.regs.SP.toBitVec = frm := by
    have h : st8.data.regs.SP = st7.data.regs.SP := Match.sp_eq (match_nil _) hm8 rfl; rw [h, hsp7]
  have hx19_8 : st8.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h : st8.data.regs.X19 = st7.data.regs.X19 := Match.reg_eq (r := .X19) (match_nil _) hm8 rfl rfl; rw [h, hx19_7]
  have hx20_8 : st8.data.regs.X20.toBitVec = BitVec.ofNat 64 (1280 - 40 * (lvl + 1)) := by
    have h := hm8.regs .X20 _ rfl; sym_simp at h
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx20_7] at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt64 : 1280 - 40 * lvl < 2 ^ 64 := by omega
    rw [sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 1280 - 40 * (lvl + 1) < 2 ^ 64)]
    show (1280 - 40 * lvl) - 40 = 1280 - 40 * (lvl + 1); omega
  have hx21_8 : st8.data.regs.X21.toBitVec = 40#64 := by
    have h : st8.data.regs.X21 = st7.data.regs.X21 := Match.reg_eq (r := .X21) (match_nil _) hm8 rfl rfl; rw [h, hx21_7]
  have hx22_8 : st8.data.regs.X22.toBitVec = frm + BitVec.ofNat 64 (40 + 40 * (lvl + 1)) := by
    have h := hm8.regs .X22 _ rfl; sym_simp at h
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx22_7] at h
    rw [h, BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, BitVec.ofNat_add_ofNat,
      show 40 + 40 * lvl + 40 = 40 + 40 * (lvl + 1) by omega]
  have hx23_8 : st8.data.regs.X23.toBitVec = frm + 1360#64 := by
    have h : st8.data.regs.X23 = st7.data.regs.X23 := Match.reg_eq (r := .X23) (match_nil _) hm8 rfl rfl; rw [h, hx23_7]
  have hx24_28_8 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st8.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) (match_nil _) hm8 rfl rfl).trans (hx24_28_7 _ (by simp))
  have hmid8_st : ∀ o, o < 1320 ∨ (1488 ≤ o ∧ o < 1552) →
      st8.data.dmem.get? (frm + BitVec.ofNat 64 o) = st.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho => by
    rw [hd8,
        hsame7_6 _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega),
        hsame6_5b _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h1; omega
          · rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at h2; omega),
        hsame5b_st _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
  have hpk8 : BytesAt st8.data.dmem frm pkBytes.toList := fun i hi => by
    rw [hpkLen] at hi; rw [hmid8_st i (by omega)]; exact hI.pkCopy i (by rw [hpkLen]; exact hi)
  have hsibs8 : BytesAt st8.data.dmem (frm + 40#64) (proofBytes.toList.drop 40) := fun i hi => by
    have hi1280 : i < 1280 := by simp [hpfLen] at hi; exact hi
    rw [addr_add, hmid8_st (40 + i) (by omega), ← addr_add]; exact hI.sibs i hi
  have liftS8 : ∀ {o : Nat} {v : BitVec 64}, 1488 ≤ o → o + 8 ≤ 1552 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st8.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hmid8_st (o + t) (by omega), ← addr_add]; exact w t (by simp [ht])
  have hsaved8 :
      WordAt st8.data.dmem (frm + 1488#64) m0.regs.X29.toBitVec ∧
      WordAt st8.data.dmem (frm + 1504#64) m0.regs.X30.toBitVec ∧
      WordAt st8.data.dmem (frm + 1512#64) m0.regs.X23.toBitVec ∧
      WordAt st8.data.dmem (frm + 1520#64) m0.regs.X22.toBitVec ∧
      WordAt st8.data.dmem (frm + 1528#64) m0.regs.X21.toBitVec ∧
      WordAt st8.data.dmem (frm + 1536#64) m0.regs.X20.toBitVec ∧
      WordAt st8.data.dmem (frm + 1544#64) m0.regs.X19.toBitVec :=
    ⟨liftS8 (by decide) (by decide) hI.saved.1, liftS8 (by decide) (by decide) hI.saved.2.1,
     liftS8 (by decide) (by decide) hI.saved.2.2.1, liftS8 (by decide) (by decide) hI.saved.2.2.2.1,
     liftS8 (by decide) (by decide) hI.saved.2.2.2.2.1, liftS8 (by decide) (by decide) hI.saved.2.2.2.2.2.1,
     liftS8 (by decide) (by decide) hI.saved.2.2.2.2.2.2⟩
  simp only [PcOk] at hpc8; sym_simp at hpc8
  simp only [Env.ofMachine_regs, Reg64s.getXReg, hx20_7] at hpc8
  have hcmp : ((BitVec.ofNat 64 (1280 - 40 * lvl) == 40#64)) = decide (lvl + 1 = 32) := by
    by_cases h32 : lvl + 1 = 32
    · rw [decide_eq_true h32, beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    · rw [decide_eq_false h32, beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
      simp at htn; omega
  rw [hcmp] at hpc8
  dsimp only [slot] at hcur7
  by_cases h32 : lvl + 1 = 32
  · simp only [decide_eq_true h32, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc8
    have hpc8' : st8.pc = Host.addrOf (k + VrfVerify.b8Offset) := by
      rw [hpc8, Nat.add_assoc, show VrfVerify.b7Offset + VrfVerify.b7.length = VrfVerify.b8Offset by decide]
    rw [h32] at hcur7
    exact .done _ (.inl ⟨hpc8', hsp8, hx24_28_8, by rw [hd8]; exact hcur7, hpk8, hsaved8,
      fun p hp' => by rw [hd8]; exact hsame7 p hp', fun p hp' => by rw [hd8]; exact hke7 p hp'⟩)
  · simp only [decide_eq_false h32, Bool.not_false, ↓reduceIte] at hpc8
    exact .done _ (.inr ⟨hpc8.trans (hp.label VrfVerify.label_1_at), by omega, hsp8,
      hx19_8, hx20_8, hx21_8, hx22_8, hx23_8, hx24_28_8,
      by rw [hd8]; exact hcur7, hpk8, hsibs8, hsaved8,
      fun p hp' => by rw [hd8]; exact hsame7 p hp', fun p hp' => by rw [hd8]; exact hke7 p hp'⟩)

/-- Phase 3: `b8` (`memcmp(cur, pk, 40)`), `b9` (`cmp w0, #0; cset w0, eq`; restore regs & SP; `ret`). -/
private theorem epilogue_phase (hp : Placed VrfVerify.code k)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X2.toBitVec) pkBytes proofBytes m0)
    {st8 : MachineState} (hA : AfterClimb m0 k pkBytes.toList proofBytes.toList st8) :
    Eventually (step1 Host.exe)
      (VerifyPost m0 vrfStackSize (if LeanVrf.verify ⟨pkBytes⟩ m0.regs.X1 ⟨proofBytes⟩ then 1 else 0)) st8 := by
  obtain ⟨hstk, -, -, -, -⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  dsimp only [vrfStackSize, stackBottom] at hstk
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 1552
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp2144 : 2144 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 2144 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 2144) (by simpa [UInt64.toNat_toBitVec] using hsp2144)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 592 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 1552) (by simpa [UInt64.toNat_toBitVec] using (show 1552 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 1552 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hfrmNw : NoWrap frm 1552 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 1552 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (592 + i) (by show 592 + i < 2144; omega))
    change (d.get? (sb + BitVec.ofNat 64 (592 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (592 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  -- Step 1: b8 (call memcmp(frm + 1360, frm, 40))
  let env8 := Env.ofMachine st8.data [(frm, 1552)]
  have hwf8 : env8.WF := Env.wf_of ⟨⟨hfrmMap st8.data.dmem hA.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm8 : Match env8 sB8 st8.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hA.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b8_in_code (by decide) hp) vrf_b8 hwf8 hA.pc hm8
    fun st8b hm8' hpc8b => ?_
  have hd8b : st8b.data.dmem = st8.data.dmem := hm8'.dmem_eq hwf8 rfl
  have hsp8b : st8b.data.regs.SP.toBitVec = frm := (hm8'.sp).trans (BitVec.add_zero frm)
  have hx0_8b : st8b.data.regs.X0.toBitVec = frm + 1360#64 := by
    have h := hm8'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_8b : st8b.data.regs.X1.toBitVec = frm := (hm8'.regs .X1 _ rfl).trans (BitVec.add_zero frm)
  have hx2_8b : st8b.data.regs.X2.toNat = 40 := by
    have h := hm8'.regs .X2 _ rfl; sym_simp at h
    show (st8b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx24_28_8b : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st8b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm8 hm8' rfl rfl).trans (hA.x24_28 _ (by simp))
  have hcmpPre : MemcmpPre st8b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st8b.data.dmem st8b.data.regs.X0.toBitVec st8b.data.regs.X2.toNat
      rw [hd8b, hx0_8b, hx2_8b]; intro i hi; rw [addr_add]; exact hfrmMap st8.data.dmem hA.kept (1360 + i) (by omega)
    · show Mapped st8b.data.dmem st8b.data.regs.X1.toBitVec st8b.data.regs.X2.toNat
      rw [hd8b, hx1_8b, hx2_8b]; intro i hi; exact hfrmMap st8.data.dmem hA.kept i (by omega)
    · show NoWrap st8b.data.regs.X0.toBitVec st8b.data.regs.X2.toNat
      rw [hx0_8b, hx2_8b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show NoWrap st8b.data.regs.X1.toBitVec st8b.data.regs.X2.toNat
      rw [hx1_8b, hx2_8b]; unfold NoWrap; omega
    · show Apart st8b.data.regs.X0.toBitVec st8b.data.regs.X2.toNat st8b.data.regs.X1.toBitVec st8b.data.regs.X2.toNat
      rw [hx0_8b, hx1_8b, hx2_8b]; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc8b hmemcmp hcmpPre fun st9 hpc9 hcmpPost => ?_
  obtain ⟨hcmpRes, hd9, hsav9⟩ := hcmpPost
  rw [hd8b] at hd9
  rw [hx0_8b, hx1_8b, hx2_8b, hd8b] at hcmpRes
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X1.toNat).length = 40 := by
    unfold LeanVrf.leaf; exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hrootLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X1.toNat) m0.regs.X1.toNat proofBytes.toList 32).length = 40 :=
    length_climbTo hleafLen m0.regs.X1.toNat proofBytes.toList hpfLen 32 (by omega)
  have hrootBytes : EthXmss.Model.Arm.bytesOf st8.data.dmem (frm + 1360#64) 40 =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X1.toNat) m0.regs.X1.toNat proofBytes.toList 32 :=
    bytesOf_eq_of_bytesAt hA.root hrootLen
  have hpkBytes : EthXmss.Model.Arm.bytesOf st8.data.dmem frm 40 = pkBytes.toList :=
    bytesOf_eq_of_bytesAt hA.pkCopy hpkLen
  rw [hrootBytes, hpkBytes] at hcmpRes
  have hvrfEq := verify_eq_decide_climbTo pkBytes m0.regs.X1 proofBytes
  generalize climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X1.toNat)
    m0.regs.X1.toNat proofBytes.toList 32 = rootVal at hcmpRes hvrfEq
  have hpc9' : st9.pc = Host.addrOf (k + VrfVerify.b9Offset) := by
    rw [hpc9, Nat.add_assoc, show VrfVerify.b8Offset + VrfVerify.b8.length = VrfVerify.b9Offset by decide]
  have hsp9 : st9.data.regs.SP.toBitVec = frm := by rw [hsav9.2.1, hsp8b]
  have hx24_28_9 : ∀ r, r ∈ [XReg.X24, .X25, .X26, .X27, .X28] →
      st9.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav9.1 _ (by decide)).trans (hx24_28_8b _ (by simp))
  -- Step 2: b9 (`cmp w0, #0; cset w0, eq`; restore regs & SP; `ret`)
  let env9 := Env.ofMachine st9.data [(frm, 1552)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨fun i hi => by show (st9.data.dmem.get? _).isSome = true; rw [hd9]; exact hfrmMap st8.data.dmem hA.kept i hi, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm9 : Match env9 sB9 st9.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp9.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b9_in_code (by decide) hp) vrf_b9 hwf9 hpc9' hm9
    fun st10 hm10 hpc10 => .done _ ?_
  have hd10 : st10.data.dmem = st8.data.dmem := (hm10.dmem_eq hwf9 rfl).trans hd9
  have s29 : WordAt st9.data.dmem (frm + 1488#64) m0.regs.X29.toBitVec := by rw [hd9]; exact hA.saved.1
  have s30 : WordAt st9.data.dmem (frm + 1504#64) m0.regs.X30.toBitVec := by rw [hd9]; exact hA.saved.2.1
  have s23 : WordAt st9.data.dmem (frm + 1512#64) m0.regs.X23.toBitVec := by rw [hd9]; exact hA.saved.2.2.1
  have s22 : WordAt st9.data.dmem (frm + 1520#64) m0.regs.X22.toBitVec := by rw [hd9]; exact hA.saved.2.2.2.1
  have s21 : WordAt st9.data.dmem (frm + 1528#64) m0.regs.X21.toBitVec := by rw [hd9]; exact hA.saved.2.2.2.2.1
  have s20 : WordAt st9.data.dmem (frm + 1536#64) m0.regs.X20.toBitVec := by rw [hd9]; exact hA.saved.2.2.2.2.2.1
  have s19 : WordAt st9.data.dmem (frm + 1544#64) m0.regs.X19.toBitVec := by rw [hd9]; exact hA.saved.2.2.2.2.2.2
  refine ⟨?_, ?_, fun p hp' => by rw [hd10]; exact hA.same p hp', ?_, ?_, fun p hp' => by rw [hd10]; exact hA.kept p hp'⟩
  · have hx30 : st10.data.regs.X30 = m0.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm10.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) s30))
    simp only [PcOk] at hpc10; rw [hpc10, retOf, retOf, hx30]
  · apply UInt64.eq_of_toBitVec_eq
    have h := hm10.regs .X0 _ rfl; sym_simp at h
    show (st10.data.regs.getXReg .X0).toBitVec = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hvrfEq]
    by_cases heq : rootVal = pkBytes.toList
    · have hw0 : BitVec.setWidth 32 st9.data.regs.X0.toBitVec = 0#32 := hcmpRes.mpr heq
      simp only [heq, decide_true, ↓reduceIte, hw0, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]; rfl
    · have hw0 : BitVec.setWidth 32 st9.data.regs.X0.toBitVec ≠ 0#32 := fun hz => heq (hcmpRes.mp hz)
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hw0, Bool.not_false]; rfl
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) s19))
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) s20))
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) s21))
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X22 _ rfl).trans (load_of_wordAt (r := 0) s22))
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X23 _ rfl).trans (load_of_wordAt (r := 0) s23))
    · exact (Match.reg_eq (r := .X24) hm9 hm10 rfl rfl).trans (hx24_28_9 .X24 (by simp))
    · exact (Match.reg_eq (r := .X25) hm9 hm10 rfl rfl).trans (hx24_28_9 .X25 (by simp))
    · exact (Match.reg_eq (r := .X26) hm9 hm10 rfl rfl).trans (hx24_28_9 .X26 (by simp))
    · exact (Match.reg_eq (r := .X27) hm9 hm10 rfl rfl).trans (hx24_28_9 .X27 (by simp))
    · exact (Match.reg_eq (r := .X28) hm9 hm10 rfl rfl).trans (hx24_28_9 .X28 (by simp))
    · exact UInt64.eq_of_toBitVec_eq ((hm10.regs .X29 _ rfl).trans (load_of_wordAt (r := 0) s29))
  · apply UInt64.eq_of_toBitVec_eq
    refine (hm10.sp).trans ?_
    exact BitVec.sub_add_cancel _ _

omit [Host] in
/-- **Full-memory functional correctness of AArch64 `vrf_verify`.** -/
theorem verify_correct : VerifyCorrect := by
  intro host hCore pkBytes proofBytes m0 hpre
  obtain ⟨⟨k, hVerify⟩, ⟨_, hMemcmp⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩,
          ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hShake⟩⟩ := hCore
  have hmcSpec := memcmp_spec hMemcmp
  have hcpSpec := memcpy_spec hMemcpy
  have hmsSpec := memset_spec hMemset
  have hkfSpec := keccakF_spec hKeccakF
  have hupSpec : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos) :=
    fun pos _ h => update_short_spec hUpdate hcpSpec h
  have hshSpec := fun parts => shake256_spec hShake hmsSpec hupSpec hkfSpec parts
  refine Eventually.bind (setup_phase hVerify hcpSpec hshSpec hpre) fun st0 hI0 => ?_
  have hloop := Sym.loop (tr := step1 Host.exe)
    (fun n st => ∃ lvl, n = 32 - lvl ∧ ClimbInv m0 k pkBytes.toList proofBytes.toList lvl st)
    (fun n st ⟨lvl, hn, hI⟩ => Eventually.mono (climb_step hVerify hcpSpec hshSpec hpre hI)
      fun st' hr => hr.imp id fun hI' => ⟨32 - (lvl + 1), by have := hI.lt; omega, lvl + 1, rfl, hI'⟩)
    ⟨0, rfl, hI0⟩
  exact Eventually.bind hloop fun st8 hA => epilogue_phase hVerify hmcSpec hpre hA

omit [Host] in
/-- Restricting `initState.dmem` to `verifyRegions` preserves `VerifyPre`. -/
theorem verifyPre_restrict [Labels] {stackSize : Nat}
    {pkAddr proofAddr : MachineData → BitVec 64}
    (hpkDmem : ∀ m d, pkAddr { m with dmem := d } = pkAddr m)
    (hpfDmem : ∀ m d, proofAddr { m with dmem := d } = proofAddr m)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {initState : MachineData}
    (hpre : VerifyPre stackSize pkAddr proofAddr pkBytes proofBytes initState) :
    VerifyPre stackSize pkAddr proofAddr pkBytes proofBytes
      { initState with
        dmem := restrictMemory initState.dmem (verifyRegions stackSize pkAddr proofAddr initState) } := by
  obtain ⟨hStackOk, hLeafDom, hRoundConsts, hPkBuf, hProofBuf⟩ := hpre
  refine ⟨⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [verifyRegions, stackBottom])⟩,
    ReadOnlyBuf.restrict hLeafDom (by simp [verifyRegions, leafDomainSize]),
    ReadOnlyBuf.restrict hRoundConsts (by simp [verifyRegions, roundConstsSize]),
    ?_, ?_⟩
  · rw [hpkDmem]; exact ReadOnlyBuf.restrict hPkBuf (by simp [verifyRegions, pkBytes.length_toList])
  · rw [hpfDmem]; exact ReadOnlyBuf.restrict hProofBuf (by simp [verifyRegions, proofBytes.length_toList])

omit [Host] in
/-- **Memory-confined correctness of AArch64 `vrf_verify`.** -/
theorem verify_confined : VerifyConfined := by
  intro _ hCore pkBytes proofBytes initState hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    verify_correct hCore pkBytes proofBytes _ (verifyPre_restrict (fun _ _ => rfl) (fun _ _ => rfl) hpre)⟩

end

end EthVRF.Proofs.Arm.VrfVerify

module

public import EthXmss.Proofs.Arm.MemBlocks
public import EthXmss.Proofs.Common.Util
public import EthXmss.Proofs.Model.Arm.Mem.Common

/-!
# AArch64 `memcmp`, `memcpy`, and `memset` specifications for leanXMSS

All three routines are single-byte scalar loops using 0 bytes of stack.
-/

namespace EthXmss.Proofs.Arm.Mem

open EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.Mem EthXmss.Asm.Arm.Xmss EthXmss.Proofs.Common

@[expose] public section

/-- `memcmp` precondition: `n` mapped, non-wrapping, disjoint bytes at `X0` and `X1`. -/
def MemcmpPre (m : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec; let b := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  Mapped m.dmem a n ∧ Mapped m.dmem b n ∧ NoWrap a n ∧ NoWrap b n ∧ Apart a n b n

/-- `memcmp` postcondition: `W0 = 0` iff equal; memory untouched; callee-saved & SP preserved. -/
def MemcmpPost (m m' : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec; let b := m.regs.X1.toBitVec; let n := m.regs.X2.toNat
  (BitVec.setWidth 32 m'.regs.X0.toBitVec = 0#32 ↔
    EthXmss.Model.Arm.bytesOf m.dmem a n = EthXmss.Model.Arm.bytesOf m.dmem b n) ∧
    m'.dmem = m.dmem ∧ Saved m m'

end

public section

theorem infix_of [Host] {code b : List Directive} {k j : Nat}
    (hb : b.IsInfixAt code j) (hne : b ≠ []) (hp : Placed code k) :
    b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

private theorem bytesOf_eq_iff {d : DataMem} {a b : BitVec 64} {n : Nat} :
    EthXmss.Model.Arm.bytesOf d a n = EthXmss.Model.Arm.bytesOf d b n ↔
      ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).getD 0 = (d.get? (b + BitVec.ofNat 64 i)).getD 0 := by
  constructor
  · intro h i hi
    have := congrArg (fun l => l[i]?) h
    simpa [EthXmss.Model.Arm.bytesOf, hi] using this
  · intro h
    apply List.ext_getElem (by simp [EthXmss.Model.Arm.bytesOf])
    intro i hi1 _
    have hi : i < n := by simpa [EthXmss.Model.Arm.bytesOf] using hi1
    simpa [EthXmss.Model.Arm.bytesOf, hi] using h i hi

private theorem load1_eq (env : Env) {r : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r 0 1 = BitVec.ofNat 64 ((env.mem0.get? a).getD 0).toNat := by
  simp [Env.load, Env.base, hr, Int.ofBytes]

private theorem bv_sub_eq_zero {w : Nat} (a b : BitVec w) : a - b = 0 → a = b := by
  intro h; have h1 := congrArg (· + b) h; simpa [BitVec.sub_add_cancel] using h1

private theorem setWidth_ofNat_lt {w v : Nat} (n : Nat) (h : n < 2 ^ w) (hv : n < 2 ^ v) :
    BitVec.setWidth v (BitVec.ofNat w n) = BitVec.ofNat v n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hv]

private theorem setWidth32_64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide)), Nat.mod_eq_of_lt x.isLt]

private theorem u8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat.inj h

/-! ## `memcmp` -/

private structure CmpInv [Host] (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcmp.b1Offset)
  lt : i < m.regs.X2.toNat
  x0 : st.data.regs.X0.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 i
  x1 : st.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 i
  x2 : st.data.regs.X2.toNat = m.regs.X2.toNat - i
  x30 : st.data.regs.X30 = m.regs.X30
  dmem : st.data.dmem = m.dmem
  saved : Saved m st.data
  eqPrev : ∀ j < i, (m.dmem.get? (m.regs.X0.toBitVec + BitVec.ofNat 64 j)).getD 0 =
      (m.dmem.get? (m.regs.X1.toBitVec + BitVec.ofNat 64 j)).getD 0

private abbrev CmpPost (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ MemcmpPost m st.data

private theorem cmp_finish_b4 [Host] {k : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memcmp.code k)
    (hpc : st.pc = Host.addrOf (k + Memcmp.b4Offset))
    (hx30 : st.data.regs.X30 = m.regs.X30)
    (hdm : st.data.dmem = m.dmem)
    (hsav : Saved m st.data)
    (hx8 : (BitVec.setWidth 64 (BitVec.setWidth 32 st.data.regs.X8.toBitVec) = 0#64) ↔
      EthXmss.Model.Arm.bytesOf m.dmem m.regs.X0.toBitVec m.regs.X2.toNat =
      EthXmss.Model.Arm.bytesOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat) :
    Eventually (step1 Host.exe) (CmpPost m) st := by
  refine exec_at (infix_of Memcmp.b4_in_code (by decide) hp) cmp_e4 (Env.wf_nil _) hpc (match_nil _)
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have h30 : st'.data.regs.X30 = st.data.regs.X30 :=
      Match.reg_eq (r := .X30) (match_nil _) hm' rfl rfl
    simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, h30, hx30]
  · have h0 := hm'.regs .X0 _ rfl; sym_simp at h0
    have h0' : st'.data.regs.X0.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 st.data.regs.X8.toBitVec) := by
      change (st'.data.regs.getXReg .X0).toBitVec = _
      simpa [Env.ofMachine_regs, Reg64s.getXReg, BitVec.zero_or] using h0
    constructor
    · intro hz; apply hx8.mp
      have hw32 : BitVec.setWidth 32 st.data.regs.X8.toBitVec = 0#32 := by
        rw [← setWidth32_64 (BitVec.setWidth 32 st.data.regs.X8.toBitVec), ← h0', hz]
      rw [hw32]; rfl
    · intro heq; rw [h0', hx8.mpr heq]; rfl
  · exact (hm'.dmem_eq (Env.wf_nil _) rfl).trans hdm
  · exact hsav.trans (Match.saved (match_nil _) hm' (Env.wf_nil _) rfl rfl)

private theorem cmp_finish_zero [Host] {k : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memcmp.code k)
    (hpc : st.pc = Host.addrOf (k + Memcmp.b3Offset))
    (hx30 : st.data.regs.X30 = m.regs.X30)
    (hdm : st.data.dmem = m.dmem)
    (hsav : Saved m st.data)
    (heq : EthXmss.Model.Arm.bytesOf m.dmem m.regs.X0.toBitVec m.regs.X2.toNat =
      EthXmss.Model.Arm.bytesOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat) :
    Eventually (step1 Host.exe) (CmpPost m) st := by
  refine exec_at (infix_of Memcmp.b3_in_code (by decide) hp) cmp_e3 (Env.wf_nil _) hpc (match_nil _)
    fun st' hm' hpc' => ?_
  have hpc4 : st'.pc = Host.addrOf (k + Memcmp.b4Offset) := by
    simp only [PcOk] at hpc'
    rw [hpc', Nat.add_assoc, show Memcmp.b3Offset + Memcmp.b3.length = Memcmp.b4Offset by decide]
  have hx8 : st'.data.regs.X8.toBitVec = 0#64 := by
    have h := hm'.regs .X8 _ rfl; sym_simp at h; exact h
  refine cmp_finish_b4 hp hpc4 ((Match.reg_eq (r := .X30) (match_nil _) hm' rfl rfl).trans hx30)
    ((hm'.dmem_eq (Env.wf_nil _) rfl).trans hdm)
    (hsav.trans (Match.saved (match_nil _) hm' (Env.wf_nil _) rfl rfl)) ?_
  rw [hx8]; exact ⟨fun _ => heq, fun _ => rfl⟩

private theorem cmp_step [Host] {k i : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memcmp.code k) (hpre : MemcmpPre m) (hI : CmpInv m k i st) :
    Eventually (step1 Host.exe) (fun st' => CmpPost m st' ∨ CmpInv m k (i + 1) st') st := by
  obtain ⟨hma, hmb, hna, hnb, hap⟩ := hpre
  have hlt := hI.lt
  have hna' : m.regs.X0.toBitVec.toNat + m.regs.X2.toNat ≤ 2 ^ 64 := hna
  have hnb' : m.regs.X1.toBitVec.toNat + m.regs.X2.toNat ≤ 2 ^ 64 := hnb
  unfold Apart at hap
  have hdm := hI.dmem
  let a := m.regs.X0.toBitVec + BitVec.ofNat 64 i
  let b := m.regs.X1.toBitVec + BitVec.ofNat 64 i
  have hai : a.toNat = m.regs.X0.toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hbi : b.toNat = m.regs.X1.toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(a, 1), (b, 1)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => by
        show (st.data.dmem.get? (a + BitVec.ofNat 64 j)).isSome = true
        rw [show j = 0 by omega, BitVec.add_zero, hdm]; exact hma i hlt,
      by unfold NoWrap; simp only; omega⟩,
     ⟨fun j hj => by
        show (st.data.dmem.get? (b + BitVec.ofNat 64 j)).isSome = true
        rw [show j = 0 by omega, BitVec.add_zero, hdm]; exact hmb i hlt,
      by unfold NoWrap; simp only; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by unfold Apart; simp only; omega))
  have hm : Match env sCmpByte st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
    ⟨hI.x0.trans (BitVec.add_zero a).symm, hI.x1.trans (BitVec.add_zero b).symm, trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of Memcmp.b1_in_code (by decide) hp) cmp_e1 hwf hI.pc hm
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq hwf rfl).trans hdm
  have hx30_1 : st1.data.regs.X30 = m.regs.X30 :=
    (Match.reg_eq (r := .X30) hm hm1 rfl rfl).trans hI.x30
  have hsav1 : Saved m st1.data := hI.saved.trans (Match.saved hm hm1 hwf rfl rfl)
  have hx0_1 : st1.data.regs.X0.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 (i + 1) := by
    have h := hm1.regs .X0 _ rfl; sym_simp at h
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [h, Env.base_ofMachine _ _ _ rfl, add_ofInt_one]
  have hx1_1 : st1.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (i + 1) := by
    have h := hm1.regs .X1 _ rfl; sym_simp at h
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [h, Env.base_ofMachine _ _ _ rfl, add_ofInt_one]
  have hx2_1 : st1.data.regs.X2.toNat = m.regs.X2.toNat - i := by
    have h : st1.data.regs.X2 = st.data.regs.X2 := Match.reg_eq (r := .X2) hm hm1 rfl rfl
    rw [h, hI.x2]
  have haVal : env.load 0 0 1 = BitVec.ofNat 64 ((m.dmem.get? a).getD 0).toNat := by
    have h := load1_eq env (r := 0) (a := a) (sz := 1) rfl
    simpa [env, Env.ofMachine, hdm] using h
  have hbVal : env.load 1 0 1 = BitVec.ofNat 64 ((m.dmem.get? b).getD 0).toNat := by
    have h := load1_eq env (r := 1) (a := b) (sz := 1) rfl
    simpa [env, Env.ofMachine, hdm] using h
  let ba := (m.dmem.get? a).getD 0
  let bb := (m.dmem.get? b).getD 0
  have hbaW : BitVec.setWidth 32 (BitVec.ofNat 64 ba.toNat) = BitVec.ofNat 32 ba.toNat :=
    setWidth_ofNat_lt ba.toNat (by have := ba.toNat_lt; omega) (by have := ba.toNat_lt; omega)
  have hbbW : BitVec.setWidth 32 (BitVec.ofNat 64 bb.toNat) = BitVec.ofNat 32 bb.toNat :=
    setWidth_ofNat_lt bb.toNat (by have := bb.toNat_lt; omega) (by have := bb.toNat_lt; omega)
  have hx8_1 : st1.data.regs.X8.toBitVec =
      BitVec.setWidth 64 (BitVec.ofNat 32 ba.toNat - BitVec.ofNat 32 bb.toNat) := by
    have h := hm1.regs .X8 _ rfl; sym_simp at h
    show (st1.data.regs.getXReg .X8).toBitVec = _
    rw [h, haVal, hbVal, hbaW, hbbW]
  have hsubEq : (BitVec.ofNat 32 ba.toNat - BitVec.ofNat 32 bb.toNat = 0#32) ↔ ba = bb := by
    constructor
    · intro h; have heq := bv_sub_eq_zero _ _ h; have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at hn
      have hba := ba.toNat_lt; have hbb := bb.toNat_lt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
      exact u8_eq_of_toNat_eq hn
    · intro h; rw [h, BitVec.sub_self]
  have hbeq : (BitVec.ofNat 32 ba.toNat == BitVec.ofNat 32 bb.toNat) = decide (ba = bb) := by
    by_cases h : ba = bb
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne]
      intro heq; exact h (hsubEq.mp (by rw [heq, BitVec.sub_self]))
  simp only [PcOk] at hpc1; sym_simp at hpc1
  rw [haVal, hbVal, hbaW, hbbW, hbeq] at hpc1
  by_cases hne : ba ≠ bb
  · have hdec : decide (ba = bb) = false := decide_eq_false hne
    simp only [hdec, Bool.not_false, ↓reduceIte] at hpc1
    have hpc4 : st1.pc = Host.addrOf (k + Memcmp.b4Offset) := hpc1.trans (hp.label Memcmp.label_4_at)
    refine Eventually.mono (cmp_finish_b4 hp hpc4 hx30_1 hd1 hsav1 ?_) (fun _ => Or.inl)
    rw [hx8_1]
    constructor
    · intro hz
      have h32 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.setWidth 64 (BitVec.ofNat 32 ba.toNat - BitVec.ofNat 32 bb.toNat)))) = 0#32 := by
        rw [hz]; rfl
      rw [setWidth32_64, setWidth32_64] at h32; exact absurd (hsubEq.mp h32) hne
    · intro heq; exact absurd ((bytesOf_eq_iff.mp heq) i hlt) hne
  · have hne' : ba = bb := Classical.not_not.mp hne
    have hdec : decide (ba = bb) = true := decide_eq_true hne'
    simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpc2 : st1.pc = Host.addrOf (k + Memcmp.b2Offset) := by
      rw [hpc1, Nat.add_assoc, show Memcmp.b1Offset + Memcmp.b1.length = Memcmp.b2Offset by decide]
    refine exec_at (infix_of Memcmp.b2_in_code (by decide) hp) cmp_e2 (Env.wf_nil _) hpc2 (match_nil _)
      fun st2 hm2 hpc2' => ?_
    have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
    have hx30_2 : st2.data.regs.X30 = m.regs.X30 :=
      (Match.reg_eq (r := .X30) (match_nil _) hm2 rfl rfl).trans hx30_1
    have hsav2 : Saved m st2.data := hsav1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl rfl)
    have hx0_2 : st2.data.regs.X0.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 (i + 1) := by
      have h : st2.data.regs.X0 = st1.data.regs.X0 := Match.reg_eq (r := .X0) (match_nil _) hm2 rfl rfl
      rw [h, hx0_1]
    have hx1_2 : st2.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (i + 1) := by
      have h : st2.data.regs.X1 = st1.data.regs.X1 := Match.reg_eq (r := .X1) (match_nil _) hm2 rfl rfl
      rw [h, hx1_1]
    have hx2_2 : st2.data.regs.X2.toNat = m.regs.X2.toNat - (i + 1) := by
      have h := hm2.regs .X2 _ rfl; sym_simp at h
      show (st2.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [h, Env.ofMachine_regs, Reg64s.getXReg,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [UInt64.toNat_toBitVec, hx2_1]; omega)]
      simp [UInt64.toNat_toBitVec, hx2_1]; omega
    have heqPrev' : ∀ j < i + 1, (m.dmem.get? (m.regs.X0.toBitVec + BitVec.ofNat 64 j)).getD 0 =
        (m.dmem.get? (m.regs.X1.toBitVec + BitVec.ofNat 64 j)).getD 0 := fun j hj => by
      by_cases hji : j < i
      · exact hI.eqPrev j hji
      · rw [show j = i by omega]; exact hne'
    simp only [PcOk] at hpc2'; sym_simp at hpc2'
    have hsub2 : (st1.data.regs.X2.toBitVec == 1#64) = decide (i + 1 = m.regs.X2.toNat) := by
      by_cases hlast : i + 1 = m.regs.X2.toNat
      · simp only [hlast, decide_true, beq_iff_eq]
        apply BitVec.eq_of_toNat_eq; simp [UInt64.toNat_toBitVec, hx2_1]; omega
      · simp only [hlast, decide_false, beq_eq_false_iff_ne]
        intro heq; have hn := congrArg BitVec.toNat heq; simp [UInt64.toNat_toBitVec, hx2_1] at hn; omega
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hsub2] at hpc2'
    by_cases hlast : i + 1 = m.regs.X2.toNat
    · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2'
      have hpc3 : st2.pc = Host.addrOf (k + Memcmp.b3Offset) := by
        rw [hpc2', Nat.add_assoc, show Memcmp.b2Offset + Memcmp.b2.length = Memcmp.b3Offset by decide]
      refine Eventually.mono (cmp_finish_zero hp hpc3 hx30_2 hd2 hsav2 ?_) (fun _ => Or.inl)
      exact bytesOf_eq_iff.mpr fun j hj => heqPrev' j (by omega)
    · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc2'
      exact .done _ (.inr ⟨hpc2'.trans (hp.label Memcmp.label_1_at), by omega,
        hx0_2, hx1_2, hx2_2, hx30_2, hd2, hsav2, heqPrev'⟩)

theorem memcmp_spec [Host] {k : Nat} (hp : Placed Memcmp.code k) :
    Spec (label Memcmp.entryLabel) MemcmpPre MemcmpPost := by
  intro m hpre
  rw [hp.label Memcmp.entry_at, show Memcmp.entryOffset = 0 from rfl, Nat.add_zero]
  refine exec_at (infix_of Memcmp.b0_in_code (by decide) hp) cmp_e0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) rfl
  have hx30_0 : st0.data.regs.X30 = m.regs.X30 := Match.reg_eq (r := .X30) (match_nil _) hm0 rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil _) hm0 (Env.wf_nil _) rfl rfl
  simp only [PcOk] at hpc0; sym_simp at hpc0; simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hn0 : m.regs.X2.toNat = 0
  · have hz : m.regs.X2.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using hn0)
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hpc0
    exact cmp_finish_zero hp (hpc0.trans (hp.label Memcmp.label_3_at)) hx30_0 hd0 hsav0
      (by simp [EthXmss.Model.Arm.bytesOf, hn0])
  · have hnz : (m.regs.X2.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hz; exact hn0 (by have := congrArg BitVec.toNat hz; simpa [UInt64.toNat_toBitVec] using this)
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc0
    have hpc1 : st0.pc = Host.addrOf (k + Memcmp.b1Offset) := by
      rw [hpc0, Nat.add_assoc, show Memcmp.b0Offset + Memcmp.b0.length = Memcmp.b1Offset by decide]
    have hI0 : CmpInv m k 0 st0 := ⟨hpc1, by omega,
      by have h : st0.data.regs.X0 = m.regs.X0 := Match.reg_eq (r := .X0) (match_nil _) hm0 rfl rfl; rw [h, BitVec.add_zero],
      by have h : st0.data.regs.X1 = m.regs.X1 := Match.reg_eq (r := .X1) (match_nil _) hm0 rfl rfl; rw [h, BitVec.add_zero],
      by have h : st0.data.regs.X2 = m.regs.X2 := Match.reg_eq (r := .X2) (match_nil _) hm0 rfl rfl; rw [h, Nat.sub_zero],
      hx30_0, hd0, hsav0, fun _ hj => absurd hj (by omega)⟩
    exact Sym.loop (fun n st => ∃ i, n = m.regs.X2.toNat - i ∧ CmpInv m k i st)
      (fun n st ⟨i, hn, hI⟩ => Eventually.mono (cmp_step hp hpre hI) fun st' hr =>
        hr.imp id fun hI' => ⟨m.regs.X2.toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, hI'⟩)
      ⟨0, rfl, hI0⟩

/-! ## `memcpy` -/

private structure CpyInv [Host] (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcpy.b2Offset)
  lt : i < m.regs.X2.toNat
  x0 : st.data.regs.X0 = m.regs.X0
  x1 : st.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 i
  x2 : st.data.regs.X2.toNat = m.regs.X2.toNat - i
  x8 : st.data.regs.X8.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 i
  x30 : st.data.regs.X30 = m.regs.X30
  saved : Saved m st.data
  copied : BytesAt st.data.dmem m.regs.X0.toBitVec (EthXmss.Model.Arm.bytesOf m.dmem m.regs.X1.toBitVec i)
  same : SameOutside m.dmem st.data.dmem (InRange m.regs.X0.toBitVec i)

private abbrev CpyPost (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ MemcpyPost m st.data

private theorem cpy_finish [Host] {k : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memcpy.code k)
    (hpc : st.pc = Host.addrOf (k + Memcpy.b3Offset))
    (hx0 : st.data.regs.X0 = m.regs.X0) (hx30 : st.data.regs.X30 = m.regs.X30)
    (hsav : Saved m st.data)
    (hcop : BytesAt st.data.dmem m.regs.X0.toBitVec (EthXmss.Model.Arm.bytesOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat))
    (hsame : SameOutside m.dmem st.data.dmem (InRange m.regs.X0.toBitVec m.regs.X2.toNat)) :
    Eventually (step1 Host.exe) (CpyPost m) st := by
  refine exec_at (infix_of Memcpy.b3_in_code (by decide) hp) cpy_e3 (Env.wf_nil _) hpc (match_nil _)
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h30 : st'.data.regs.X30 = st.data.regs.X30 :=
      Match.reg_eq (r := .X30) (match_nil _) hm' rfl rfl
    simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, h30, hx30]
  · exact (Match.reg_eq (r := .X0) (match_nil _) hm' rfl rfl).trans hx0
  · rw [hm'.dmem_eq (Env.wf_nil _) rfl]; exact hcop
  · intro p hp'; rw [hm'.dmem_eq (Env.wf_nil _) rfl]; exact hsame p hp'
  · exact hsav.trans (Match.saved (match_nil _) hm' (Env.wf_nil _) rfl rfl)

private theorem cpy_step [Host] {k i : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memcpy.code k) (hpre : MemcpyPre m) (hI : CpyInv m k i st) :
    Eventually (step1 Host.exe) (fun st' => CpyPost m st' ∨ CpyInv m k (i + 1) st') st := by
  obtain ⟨hmd, hms, hnd, hns, hap⟩ := hpre
  have hlt := hI.lt; unfold NoWrap at hnd hns; unfold Apart at hap
  have hkept := hI.saved.2.2
  let d := m.regs.X0.toBitVec + BitVec.ofNat 64 i
  let s := m.regs.X1.toBitVec + BitVec.ofNat 64 i
  have hdi : d.toNat = m.regs.X0.toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  have hsi : s.toNat = m.regs.X1.toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(d, 1), (s, 1)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact Mapped.of_kept hmd hkept i hlt,
      by unfold NoWrap; simp only; omega⟩,
     ⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact Mapped.of_kept hms hkept i hlt,
      by unfold NoWrap; simp only; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by unfold Apart; simp only; omega))
  have hm : Match env sCpyByte st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl
    ⟨hI.x8.trans (BitVec.add_zero d).symm, hI.x1.trans (BitVec.add_zero s).symm, trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of Memcpy.b2_in_code (by decide) hp) cpy_e2 hwf hI.pc hm fun st' hm' hpc' => ?_
  have hx0 : st'.data.regs.X0 = m.regs.X0 := (Match.reg_eq (r := .X0) hm hm' rfl rfl).trans hI.x0
  have hx30 : st'.data.regs.X30 = m.regs.X30 := (Match.reg_eq (r := .X30) hm hm' rfl rfl).trans hI.x30
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl rfl)
  have hx1 : st'.data.regs.X1.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (i + 1) := by
    have h := hm'.regs .X1 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X1).toBitVec = _
    rw [h, Env.base_ofMachine _ _ _ rfl, add_ofInt_one]
  have hx8 : st'.data.regs.X8.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 (i + 1) := by
    have h := hm'.regs .X8 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X8).toBitVec = _
    rw [h, Env.base_ofMachine _ _ _ rfl, add_ofInt_one]
  have hx2 : st'.data.regs.X2.toNat = m.regs.X2.toNat - (i + 1) := by
    have h := hm'.regs .X2 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [UInt64.toNat_toBitVec, hI.x2]; omega)]
    simp [UInt64.toNat_toBitVec, hI.x2]; omega
  have hsrc : st.data.dmem.get? s = m.dmem.get? s :=
    hI.same s (by rw [inRange_iff (by omega), hsi]; omega)
  have hw : ∀ j < 1, st'.data.dmem.get? (m.regs.X0.toBitVec + BitVec.ofNat 64 (i + j)) =
      some ((m.dmem.get? (m.regs.X1.toBitVec + BitVec.ofNat 64 (i + j))).getD 0) := fun j hj => by
    rw [show j = 0 by omega, Nat.add_zero]
    have hmem := hm'.mem 0 d 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hmem; rw [hmem]
    have hload : env.load 1 0 1 = BitVec.ofNat 64 ((m.dmem.get? s).getD 0).toNat := by
      rw [load1_eq env (r := 1) (a := s) (sz := 1) rfl]; simp only [env, Env.ofMachine_mem0, hsrc]
    simp only [memByte, findWrite]
    change some (byteOf (Sym.eval env (Sym.load 1 0 1)) 0) = _
    congr 1; sym_simp; rw [hload]
    have hlt256 := ((m.dmem.get? s).getD 0).toNat_lt
    apply u8_eq_of_toNat_eq; dsimp only [s] at hlt256 ⊢
    simp only [byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']; omega
  have hout : ∀ a : BitVec 64, ¬(m.regs.X0.toBitVec.toNat + i ≤ a.toNat ∧ a.toNat < m.regs.X0.toBitVec.toNat + i + 1) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw', b', sz', hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'; simp only [env, Env.ofMachine, List.getElem?_cons_zero] at hb'; cases hb'
      dsimp only at h1 h2; omega
  obtain ⟨hcop', hsame'⟩ := Mem.extend hnd (w := 1) (by omega) hI.copied hI.same hw hout
  simp only [PcOk] at hpc'; sym_simp at hpc'
  have hsub2 : (st.data.regs.X2.toBitVec == 1#64) = decide (i + 1 = m.regs.X2.toNat) := by
    by_cases hlast : i + 1 = m.regs.X2.toNat
    · simp only [hlast, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; simp [UInt64.toNat_toBitVec, hI.x2]; omega
    · simp only [hlast, decide_false, beq_eq_false_iff_ne]
      intro heq; have hn := congrArg BitVec.toNat heq; simp [UInt64.toNat_toBitVec, hI.x2] at hn; omega
  simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hsub2] at hpc'
  by_cases hlast : i + 1 = m.regs.X2.toNat
  · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc3 : st'.pc = Host.addrOf (k + Memcpy.b3Offset) := by
      rw [hpc', Nat.add_assoc, show Memcpy.b2Offset + Memcpy.b2.length = Memcpy.b3Offset by decide]
    rw [hlast] at hcop' hsame'
    exact Eventually.mono (cpy_finish hp hpc3 hx0 hx30 hsav hcop' hsame') (fun _ => Or.inl)
  · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨hpc'.trans (hp.label Memcpy.label_2_at), by omega,
      hx0, hx1, hx2, hx8, hx30, hsav, hcop', hsame'⟩)

theorem memcpy_spec [Host] {k : Nat} (hp : Placed Memcpy.code k) :
    Spec (label Memcpy.entryLabel) MemcpyPre MemcpyPost := by
  intro m hpre
  rw [hp.label Memcpy.entry_at, show Memcpy.entryOffset = 0 from rfl, Nat.add_zero]
  refine exec_at (infix_of Memcpy.b0_in_code (by decide) hp) cpy_e0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) rfl
  have hx0_0 : st0.data.regs.X0 = m.regs.X0 := Match.reg_eq (r := .X0) (match_nil _) hm0 rfl rfl
  have hx1_0 : st0.data.regs.X1 = m.regs.X1 := Match.reg_eq (r := .X1) (match_nil _) hm0 rfl rfl
  have hx2_0 : st0.data.regs.X2 = m.regs.X2 := Match.reg_eq (r := .X2) (match_nil _) hm0 rfl rfl
  have hx30_0 : st0.data.regs.X30 = m.regs.X30 := Match.reg_eq (r := .X30) (match_nil _) hm0 rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil _) hm0 (Env.wf_nil _) rfl rfl
  simp only [PcOk] at hpc0; sym_simp at hpc0; simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hn0 : m.regs.X2.toNat = 0
  · have hz : m.regs.X2.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using hn0)
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hpc0
    exact cpy_finish hp (hpc0.trans (hp.label Memcpy.label_3_at)) hx0_0 hx30_0 hsav0
      (by simp [EthXmss.Model.Arm.bytesOf, hn0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · have hnz : (m.regs.X2.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hz; exact hn0 (by have := congrArg BitVec.toNat hz; simpa [UInt64.toNat_toBitVec] using this)
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc0
    have hpc1 : st0.pc = Host.addrOf (k + Memcpy.b1Offset) := by
      rw [hpc0, Nat.add_assoc, show Memcpy.b0Offset + Memcpy.b0.length = Memcpy.b1Offset by decide]
    refine exec_at (infix_of Memcpy.b1_in_code (by decide) hp) cpy_e1 (Env.wf_nil _) hpc1 (match_nil _)
      fun st1 hm1 hpc1' => ?_
    have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) rfl).trans hd0
    have hx0_1 : st1.data.regs.X0 = m.regs.X0 := (Match.reg_eq (r := .X0) (match_nil _) hm1 rfl rfl).trans hx0_0
    have hx1_1 : st1.data.regs.X1 = m.regs.X1 := (Match.reg_eq (r := .X1) (match_nil _) hm1 rfl rfl).trans hx1_0
    have hx2_1 : st1.data.regs.X2 = m.regs.X2 := (Match.reg_eq (r := .X2) (match_nil _) hm1 rfl rfl).trans hx2_0
    have hx30_1 : st1.data.regs.X30 = m.regs.X30 := (Match.reg_eq (r := .X30) (match_nil _) hm1 rfl rfl).trans hx30_0
    have hsav1 := hsav0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl rfl)
    have hx8_1 : st1.data.regs.X8.toBitVec = m.regs.X0.toBitVec := by
      have h := hm1.regs .X8 _ rfl; sym_simp at h
      show (st1.data.regs.getXReg .X8).toBitVec = _
      rw [h, Env.ofMachine_regs, Reg64s.getXReg, hx0_0]
    simp only [PcOk] at hpc1'
    have hpc2 : st1.pc = Host.addrOf (k + Memcpy.b2Offset) := by
      rw [hpc1', Nat.add_assoc, show Memcpy.b1Offset + Memcpy.b1.length = Memcpy.b2Offset by decide]
    have hI0 : CpyInv m k 0 st1 := ⟨hpc2, by omega, hx0_1,
      by rw [hx1_1, BitVec.add_zero], by rw [hx2_1, Nat.sub_zero],
      by rw [hx8_1, BitVec.add_zero], hx30_1, hsav1,
      by simp [EthXmss.Model.Arm.bytesOf]; exact bytesAt_nil _ _, sameOutside_of_eq hd1 _⟩
    exact Sym.loop (fun n st => ∃ i, n = m.regs.X2.toNat - i ∧ CpyInv m k i st)
      (fun n st ⟨i, hn, hI⟩ => Eventually.mono (cpy_step hp hpre hI) fun st' hr =>
        hr.imp id fun hI' => ⟨m.regs.X2.toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, hI'⟩)
      ⟨0, rfl, hI0⟩

/-! ## `memset` -/

private abbrev fill (m : MachineData) : Nat → UInt8 := fun _ => m.regs.X1.toUInt8

private abbrev SetPost (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ MemsetPost m st.data

private theorem set_finish [Host] {k : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memset.code k)
    (hpc : st.pc = Host.addrOf (k + Memset.b3Offset))
    (hx0 : st.data.regs.X0 = m.regs.X0) (hx30 : st.data.regs.X30 = m.regs.X30)
    (hsav : Saved m st.data)
    (hfil : BytesAt st.data.dmem m.regs.X0.toBitVec ((List.range m.regs.X2.toNat).map (fill m)))
    (hsame : SameOutside m.dmem st.data.dmem (InRange m.regs.X0.toBitVec m.regs.X2.toNat)) :
    Eventually (step1 Host.exe) (SetPost m) st := by
  refine exec_at (infix_of Memset.b3_in_code (by decide) hp) set_e3 (Env.wf_nil _) hpc (match_nil _)
    fun st' hm' hpc' => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h30 : st'.data.regs.X30 = st.data.regs.X30 :=
      Match.reg_eq (r := .X30) (match_nil _) hm' rfl rfl
    simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, h30, hx30]
  · exact (Match.reg_eq (r := .X0) (match_nil _) hm' rfl rfl).trans hx0
  · rw [hm'.dmem_eq (Env.wf_nil _) rfl, replicate_eq]; exact hfil
  · intro p hp'; rw [hm'.dmem_eq (Env.wf_nil _) rfl]; exact hsame p hp'
  · exact hsav.trans (Match.saved (match_nil _) hm' (Env.wf_nil _) rfl rfl)

private structure SetInv [Host] (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memset.b2Offset)
  lt : i < m.regs.X2.toNat
  x0 : st.data.regs.X0 = m.regs.X0
  x1 : st.data.regs.X1 = m.regs.X1
  x2 : st.data.regs.X2.toNat = m.regs.X2.toNat - i
  x8 : st.data.regs.X8.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 i
  x30 : st.data.regs.X30 = m.regs.X30
  saved : Saved m st.data
  filled : BytesAt st.data.dmem m.regs.X0.toBitVec ((List.range i).map (fill m))
  same : SameOutside m.dmem st.data.dmem (InRange m.regs.X0.toBitVec i)

private theorem set_step [Host] {k i : Nat} {m : MachineData} {st : MachineState}
    (hp : Placed Memset.code k) (hpre : MemsetPre m) (hI : SetInv m k i st) :
    Eventually (step1 Host.exe) (fun st' => SetPost m st' ∨ SetInv m k (i + 1) st') st := by
  obtain ⟨hmd, hnd⟩ := hpre
  have hlt := hI.lt; unfold NoWrap at hnd
  have hkept := hI.saved.2.2
  let d := m.regs.X0.toBitVec + BitVec.ofNat 64 i
  have hdi : d.toNat = m.regs.X0.toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(d, 1)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj => by rw [show j = 0 by omega, BitVec.add_zero]; exact Mapped.of_kept hmd hkept i hlt,
      by unfold NoWrap; simp only; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sSetByte st.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨hI.x8.trans (BitVec.add_zero d).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of Memset.b2_in_code (by decide) hp) set_e2 hwf hI.pc hm fun st' hm' hpc' => ?_
  have hx0 := (Match.reg_eq (r := .X0) hm hm' rfl rfl).trans hI.x0
  have hx1 := (Match.reg_eq (r := .X1) hm hm' rfl rfl).trans hI.x1
  have hx30 := (Match.reg_eq (r := .X30) hm hm' rfl rfl).trans hI.x30
  have hsav := hI.saved.trans (Match.saved hm hm' hwf rfl rfl)
  have hx8 : st'.data.regs.X8.toBitVec = m.regs.X0.toBitVec + BitVec.ofNat 64 (i + 1) := by
    have h := hm'.regs .X8 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X8).toBitVec = _
    rw [h, Env.base_ofMachine _ _ _ rfl, add_ofInt_one]
  have hx2 : st'.data.regs.X2.toNat = m.regs.X2.toNat - (i + 1) := by
    have h := hm'.regs .X2 _ rfl; sym_simp at h
    show (st'.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [UInt64.toNat_toBitVec, hI.x2]; omega)]
    simp [UInt64.toNat_toBitVec, hI.x2]; omega
  have hw : ∀ j < 1, st'.data.dmem.get? (m.regs.X0.toBitVec + BitVec.ofNat 64 (i + j)) =
      some (fill m (i + j)) := fun j hj => by
    rw [show j = 0 by omega, Nat.add_zero]
    have hmem := hm'.mem 0 d 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hmem; rw [hmem]
    simp only [memByte, findWrite]
    change some (byteOf (Sym.eval env (Sym.reg .X1)) 0) = _
    congr 1; sym_simp
    simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hI.x1, byteOf, fill, UInt64.toUInt8]
    apply u8_eq_of_toNat_eq; simp only [UInt8.toNat_ofNat', UInt64.toNat_toBitVec]; omega
  have hout : ∀ a : BitVec 64, ¬(m.regs.X0.toBitVec.toNat + i ≤ a.toNat ∧ a.toNat < m.regs.X0.toBitVec.toNat + i + 1) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw', b', sz', hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'; simp only [env, Env.ofMachine, List.getElem?_cons_zero] at hb'; cases hb'
      dsimp only at h1 h2; omega
  obtain ⟨hfil', hsame'⟩ := Mem.extend hnd (w := 1) (by omega) hI.filled hI.same hw hout
  simp only [PcOk] at hpc'; sym_simp at hpc'
  have hsub2 : (st.data.regs.X2.toBitVec == 1#64) = decide (i + 1 = m.regs.X2.toNat) := by
    by_cases hlast : i + 1 = m.regs.X2.toNat
    · simp only [hlast, decide_true, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq; simp [UInt64.toNat_toBitVec, hI.x2]; omega
    · simp only [hlast, decide_false, beq_eq_false_iff_ne]
      intro heq; have hn := congrArg BitVec.toNat heq; simp [UInt64.toNat_toBitVec, hI.x2] at hn; omega
  simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hsub2] at hpc'
  by_cases hlast : i + 1 = m.regs.X2.toNat
  · simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    have hpc3 : st'.pc = Host.addrOf (k + Memset.b3Offset) := by
      rw [hpc', Nat.add_assoc, show Memset.b2Offset + Memset.b2.length = Memset.b3Offset by decide]
    rw [hlast] at hfil' hsame'
    exact Eventually.mono (set_finish hp hpc3 hx0 hx30 hsav hfil' hsame') (fun _ => Or.inl)
  · simp only [hlast, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    exact .done _ (.inr ⟨hpc'.trans (hp.label Memset.label_2_at), by omega,
      hx0, hx1, hx2, hx8, hx30, hsav, hfil', hsame'⟩)

theorem memset_spec [Host] {k : Nat} (hp : Placed Memset.code k) :
    Spec (label Memset.entryLabel) MemsetPre MemsetPost := by
  intro m hpre
  rw [hp.label Memset.entry_at, show Memset.entryOffset = 0 from rfl, Nat.add_zero]
  refine exec_at (infix_of Memset.b0_in_code (by decide) hp) set_e0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) rfl
  have hx0_0 : st0.data.regs.X0 = m.regs.X0 := Match.reg_eq (r := .X0) (match_nil _) hm0 rfl rfl
  have hx1_0 : st0.data.regs.X1 = m.regs.X1 := Match.reg_eq (r := .X1) (match_nil _) hm0 rfl rfl
  have hx2_0 : st0.data.regs.X2 = m.regs.X2 := Match.reg_eq (r := .X2) (match_nil _) hm0 rfl rfl
  have hx30_0 : st0.data.regs.X30 = m.regs.X30 := Match.reg_eq (r := .X30) (match_nil _) hm0 rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil _) hm0 (Env.wf_nil _) rfl rfl
  simp only [PcOk] at hpc0; sym_simp at hpc0; simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hn0 : m.regs.X2.toNat = 0
  · have hz : m.regs.X2.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa [UInt64.toNat_toBitVec] using hn0)
    simp only [hz, beq_self_eq_true, ↓reduceIte] at hpc0
    exact set_finish hp (hpc0.trans (hp.label Memset.label_3_at)) hx0_0 hx30_0 hsav0
      (by simp [hn0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · have hnz : (m.regs.X2.toBitVec == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hz; exact hn0 (by have := congrArg BitVec.toNat hz; simpa [UInt64.toNat_toBitVec] using this)
    simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hpc0
    have hpc1 : st0.pc = Host.addrOf (k + Memset.b1Offset) := by
      rw [hpc0, Nat.add_assoc, show Memset.b0Offset + Memset.b0.length = Memset.b1Offset by decide]
    refine exec_at (infix_of Memset.b1_in_code (by decide) hp) set_e1 (Env.wf_nil _) hpc1 (match_nil _)
      fun st1 hm1 hpc1' => ?_
    have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) rfl).trans hd0
    have hx0_1 : st1.data.regs.X0 = m.regs.X0 := (Match.reg_eq (r := .X0) (match_nil _) hm1 rfl rfl).trans hx0_0
    have hx1_1 : st1.data.regs.X1 = m.regs.X1 := (Match.reg_eq (r := .X1) (match_nil _) hm1 rfl rfl).trans hx1_0
    have hx2_1 : st1.data.regs.X2 = m.regs.X2 := (Match.reg_eq (r := .X2) (match_nil _) hm1 rfl rfl).trans hx2_0
    have hx30_1 : st1.data.regs.X30 = m.regs.X30 := (Match.reg_eq (r := .X30) (match_nil _) hm1 rfl rfl).trans hx30_0
    have hsav1 := hsav0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl rfl)
    have hx8_1 : st1.data.regs.X8.toBitVec = m.regs.X0.toBitVec := by
      have h := hm1.regs .X8 _ rfl; sym_simp at h
      show (st1.data.regs.getXReg .X8).toBitVec = _
      rw [h, Env.ofMachine_regs, Reg64s.getXReg, hx0_0]
    simp only [PcOk] at hpc1'
    have hpc2 : st1.pc = Host.addrOf (k + Memset.b2Offset) := by
      rw [hpc1', Nat.add_assoc, show Memset.b1Offset + Memset.b1.length = Memset.b2Offset by decide]
    have hI0 : SetInv m k 0 st1 := ⟨hpc2, by omega, hx0_1, hx1_1, by rw [hx2_1, Nat.sub_zero],
      by rw [hx8_1, BitVec.add_zero], hx30_1, hsav1, bytesAt_nil _ _, sameOutside_of_eq hd1 _⟩
    exact Sym.loop (fun n st => ∃ i, n = m.regs.X2.toNat - i ∧ SetInv m k i st)
      (fun n st ⟨i, hn, hI⟩ => Eventually.mono (set_step hp hpre hI) fun st' hr =>
        hr.imp id fun hI' => ⟨m.regs.X2.toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, hI'⟩)
      ⟨0, rfl, hI0⟩

end

end EthXmss.Proofs.Arm.Mem

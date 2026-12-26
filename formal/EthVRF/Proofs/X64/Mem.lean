module

public import EthVRF.Proofs.X64.MemBlocks
public import EthVRF.Proofs.Common.Util

/-!
# Verified x86-64 `memcmp`, `memcpy`, and `memset` for leanVRF

Proves:
- `memcmp_spec`: read-only comparison of two disjoint `n`-byte buffers, returning `low .W32 rax = 0` iff equal.
- `memcpy_spec`: meets `EthXmss.Model.X64.MemcpyPre` / `MemcpyPost`.
- `memset_spec`: meets `EthXmss.Model.X64.MemsetPre` / `MemsetPost`.
-/

namespace EthVRF.Proofs.X64.Mem

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.Mem
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.Common

@[expose] public section

/-- `memcmp`'s precondition: two mapped, non-wrapping, disjoint `n`-byte buffers and a return address at RSP. -/
def MemcmpPre (m : MachineData) : Prop :=
  let a := EthXmss.Model.X64.reg m .rdi
  let b := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  StackOk m 0 ∧ Mapped m.dmem a n ∧ Mapped m.dmem b n ∧ NoWrap a n ∧ NoWrap b n ∧ Apart a n b n

/-- `memcmp`'s postcondition: data memory unchanged, callee-saved preserved, and `EAX = 0` iff
the two `n`-byte buffers are equal. -/
def MemcmpPost (m m' : MachineData) : Prop :=
  let a := EthXmss.Model.X64.reg m .rdi
  let b := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  m'.dmem = m.dmem ∧
  (low .W32 (EthXmss.Model.X64.reg m' .rax) = 0#32 ↔ bytesOf m.dmem a n = bytesOf m.dmem b n) ∧
  Saved m m'

end

public section

theorem infix_of [Host] {code b : List Directive} {k j : Nat}
    (hb : b.IsInfixAt code j) (hne : b ≠ []) (hp : Placed code k) :
    b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

theorem keep [Labels] {env : Env} {S₀ S : SState} {m₀ m₁ : MachineData} (hm₀ : Match env S₀ m₀)
    (hm : Match env S m₁) (r : Reg64) (h₀ : S₀.reg r = some (.reg r))
    (h : S.reg r = some (.reg r)) : m₁.regs.get64 r = m₀.regs.get64 r :=
  Match.reg_eq hm₀ hm h₀ h

private theorem toNat_add_lit {x : BitVec 64} {i c : Nat} (hx : x.toNat = i) (h : i + c < 2 ^ 64) :
    (BitVec.ofNat 64 c + x).toNat = i + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx]
  omega

private theorem toNat_add_lit' {x : BitVec 64} {i c : Nat} (hx : x.toNat = i) (h : i + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = i + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx]
  omega

private theorem byteOf_movzb (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 x)) 0 = byteOf x 0 := by
  simp only [byteOf_mod, UnOp.apply, toNat_ext, toNat_low, BitVec.zeroExtend,
    BitVec.toNat_setWidth, Width.bits]
  congr 1
  omega

private theorem byteOf_sil (x : BitVec 64) :
    byteOf (UnOp.apply .trunc .W8 x) 0 = UInt8.ofNat x.toNat := by
  rw [byteOf_mod]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', UnOp.apply, toNat_ext, toNat_low, Width.bits]
  omega

private theorem eval_zext8_load1 (env : Env) (r : Nat) :
    UnOp.apply (.zext .W8) .W32 (env.load r 0 1) =
      BitVec.ofNat 64 ((env.mem0.get? (env.base r)).getD 0).toNat := by
  have hload : env.load r 0 1 = BitVec.ofNat 64 ((env.mem0.get? (env.base r)).getD 0).toNat := by
    unfold Env.load
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.add_zero, BitVec.add_zero, Int.ofBytes, List.foldr]
    apply BitVec.eq_of_toNat_eq
    have hlt : ((env.mem0.get? (env.base r)).getD 0).toNat < 256 := UInt8.toNat_lt _
    simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  rw [hload]
  apply BitVec.eq_of_toNat_eq
  have hlt : ((env.mem0.get? (env.base r)).getD 0).toNat < 256 := UInt8.toNat_lt _
  simp only [UnOp.apply, toNat_ext, BitVec.zeroExtend, BitVec.toNat_setWidth, toNat_low,
    BitVec.toNat_ofNat, Width.bits]
  omega

private theorem toNat_trunc32_and_3 (x : BitVec 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) 3#64).toNat = x.toNat % 4 := by
  simp only [BinOp.apply, UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_and, BitVec.toNat_ofNat,
    Width.bits, Nat.mod_mod]
  have h1 : x.toNat % 2 ^ 32 &&& 3 = x.toNat % 4 := by
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show (3 : Nat) % 2 ^ 32 = 3 from rfl, h1]

private theorem toNat_trunc32_and_7 (x : BitVec 64) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) 7#64).toNat = x.toNat % 8 := by
  simp only [BinOp.apply, UnOp.apply, toNat_ext, toNat_low, BitVec.toNat_and, BitVec.toNat_ofNat,
    Width.bits, Nat.mod_mod]
  have h1 : x.toNat % 2 ^ 32 &&& 7 = x.toNat % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [show (7 : Nat) % 2 ^ 32 = 7 from rfl, h1]

private theorem and_neg4 (x : BitVec 64) :
    (x &&& 18446744073709551612#64).toNat = x.toNat - x.toNat % 4 :=
  and_clear_low x (k := 2) (by decide)

private theorem and_neg8 (x : BitVec 64) :
    (x &&& 18446744073709551608#64).toNat = x.toNat - x.toNat % 8 :=
  and_clear_low x (k := 3) (by decide)

/-! ## `memcmp` -/

namespace MemcmpProof

variable [Host] {k : Nat}

private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MemcmpPost m st.data

private theorem finish_eq (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcmp.b4Offset))
    (hd : st.data.dmem = m.dmem) (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (heq : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat =
           bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -⟩ := id hpre
  obtain ⟨-, hnw, hmap⟩ := id hstk
  rw [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _] at hmap
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by show (st.data.dmem.get? _).isSome = true; rw [hd]; exact hmap i (by omega), hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, hrsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at (infix_of Memcmp.b4_in_code (by simp [Memcmp.b4]) hp) cmp_e4 hwf (fun _ h => nomatch h) hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = m.dmem := (hm'.dmem_eq hwf (by decide)).trans hd
  have hrsp' : rspOf st'.data = rspOf m + 8#64 := by
    have h := hm'.regs .rsp _ rfl
    simpa [Sym.eval, env, rspOf] using h
  have hrax' : EthXmss.Model.X64.reg st'.data .rax = 0#64 := hm'.regs .rax _ rfl
  have hpcR : st'.pc = retOf m := by
    simp only [PcOk] at hpc'; rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb, hd] at hread; exact (retOf_of_loadInt hread).symm
  exact ⟨hpcR, hrsp', hd', ⟨fun _ => heq, fun _ => by simp [hrax', low]⟩,
    hsav.trans (Match.saved hm hm' hwf rfl (by decide))⟩

private theorem finish_ne (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcmp.b5Offset))
    (hd : st.data.dmem = m.dmem) (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data) {ba bb : UInt8}
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 ba.toNat)
    (hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 bb.toNat)
    (hbne : ba ≠ bb)
    (hne : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat ≠
           bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -⟩ := id hpre
  obtain ⟨-, hnw, hmap⟩ := id hstk
  rw [show rspOf m - BitVec.ofNat 64 0 = rspOf m from BitVec.sub_zero _] at hmap
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by show (st.data.dmem.get? _).isSome = true; rw [hd]; exact hmap i (by omega), hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, hrsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at (infix_of Memcmp.b5_in_code (by simp [Memcmp.b5]) hp) cmp_e5 hwf (fun _ h => nomatch h) hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = m.dmem := (hm'.dmem_eq hwf (by decide)).trans hd
  have hrsp' : rspOf st'.data = rspOf m + 8#64 := by
    have h := hm'.regs .rsp _ rfl
    simpa [Sym.eval, env, rspOf] using h
  have hrax' : low .W32 (EthXmss.Model.X64.reg st'.data .rax) ≠ 0#32 := by
    have h := hm'.regs .rax _ rfl
    simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, env, hrax, hr8] at h
    intro hz
    rw [EthXmss.Model.X64.reg, h] at hz
    have hba := ba.toNat_lt
    have hbb := bb.toNat_lt
    have hsub : (low .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 ba.toNat) - low .W32 (BitVec.ofNat 64 bb.toNat)))).toNat = 0 := by
      rw [hz]; rfl
    simp only [toNat_low, toNat_ext, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at hsub
    have : ba.toNat = bb.toNat := by omega
    exact hbne (UInt8.toNat_inj.mp this)
  have hpcR : st'.pc = retOf m := by
    simp only [PcOk] at hpc'; rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb, hd] at hread; exact (retOf_of_loadInt hread).symm
  exact ⟨hpcR, hrsp', hd', ⟨fun h => absurd h hrax', fun h => absurd h hne⟩,
    hsav.trans (Match.saved hm hm' hwf rfl (by decide))⟩

private structure Inv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcmp.b2Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat
  rdi : st.data.regs.get64 .rdi = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : st.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdx
  rcx : (st.data.regs.get64 .rcx).toNat = i
  rsp : st.data.regs.get64 .rsp = rspOf m
  dmem : st.data.dmem = m.dmem
  saved : Saved m st.data
  prefixEq : ∀ j < i,
    (m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 j)).getD 0 =
    (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 j)).getD 0

private theorem loop_step (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {i : Nat} {st : MachineState} (hI : Inv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ Inv m k (i + 1) st') st := by
  obtain ⟨-, hma, hmb, hna, hnb, hap⟩ := id hpre
  unfold NoWrap at hna hnb
  unfold Apart at hap
  have hlt := hI.lt
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hai : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hbi : (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rsi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 1), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i, 1)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj => ?_, ?_⟩, ⟨fun j hj => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · rw [Env.ofMachine_mem0, hI.dmem, addr_add]; exact hma _ (by omega)
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · rw [Env.ofMachine_mem0, hI.dmem, addr_add]; exact hmb _ (by omega)
    · show (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat ∨
           (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat
      omega
  have hm : Match env sCmpLoop st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rdi, ofNat_toNat_eq hI.rcx],
     by simp [eval_ix, hI.rsi, ofNat_toNat_eq hI.rcx], trivial⟩
  refine exec_at (infix_of Memcmp.b2_in_code (by simp [Memcmp.b2]) hp) cmp_e2 hwf (fun _ h => nomatch h) hI.pc hm
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq hwf (by decide)).trans hI.dmem
  have hrdi1 := (keep hm hm1 .rdi rfl rfl).trans hI.rdi
  have hrsi1 := (keep hm hm1 .rsi rfl rfl).trans hI.rsi
  have hrdx1 := (keep hm hm1 .rdx rfl rfl).trans hI.rdx
  have hrcx1 : (st1.data.regs.get64 .rcx).toNat = i := by rw [keep hm hm1 .rcx rfl rfl]; exact hI.rcx
  have hrsp1 := (keep hm hm1 .rsp rfl rfl).trans hI.rsp
  have hsav1 : Saved m st1.data := hI.saved.trans (Match.saved hm hm1 hwf rfl (by decide))
  let ba : UInt8 := (m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0
  let bb : UInt8 := (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0
  have hrax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 ba.toNat := by
    have h := hm1.regs .rax _ rfl
    simp only [Sym.eval] at h
    rw [h, eval_zext8_load1]
    show BitVec.ofNat 64 ((st.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0).toNat = _
    rw [hI.dmem]
  have hr8_1 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 bb.toNat := by
    have h := hm1.regs .r8 _ rfl
    simp only [Sym.eval] at h
    rw [h, eval_zext8_load1]
    show BitVec.ofNat 64 ((st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0).toNat = _
    rw [hI.dmem]
  have hcond : (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 0 1))
      (.un (.zext .W8) .W32 (.load 1 0 1)))).eval env = decide (ba ≠ bb) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, eval_zext8_load1]
    have hba : (env.mem0.get? (env.base 0)).getD 0 = ba := by
      show (st.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0 = ba
      rw [hI.dmem]
    have hbb : (env.mem0.get? (env.base 1)).getD 0 = bb := by
      show (st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0 = bb
      rw [hI.dmem]
    rw [hba, hbb]
    have hltA := ba.toNat_lt; have hltB := bb.toNat_lt
    generalize ba = a at hltA ⊢; generalize bb = b at hltB ⊢
    by_cases he : a = b
    · subst he; simp
    · have hne : low .W8 (BitVec.ofNat 64 a.toNat) ≠ low .W8 (BitVec.ofNat 64 b.toNat) := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [toNat_low, BitVec.toNat_ofNat, Width.bits] at this
        exact he (UInt8.toNat_inj.mp (by omega))
      simp [he, beq_false_of_ne hne]
  simp only [PcOk] at hpc1
  rw [hcond] at hpc1
  by_cases hne : ba ≠ bb
  · simp only [decide_eq_true hne, ↓reduceIte] at hpc1
    have hbytesNe : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat ≠
        bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat := by
      intro hEq
      have hi := congrArg (fun l => l[i]?) hEq
      simp only [EthXmss.Model.X64.bytesOf, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.some.injEq] at hi
      exact hne hi
    refine Eventually.mono (finish_ne hp hpre (hpc1.trans (hp.label Memcmp.label_6_at))
      hd1 hrsp1 hsav1 hrax1 hr8_1 hne hbytesNe) fun _ h => Or.inl h
  · have hEq : ba = bb := Classical.not_not.mp hne
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpc1' : st1.pc = Host.addrOf (k + Memcmp.b3Offset) := by
      rw [hpc1, Nat.add_assoc, Memcmp.b2_next]
    refine exec_at (infix_of Memcmp.b3_in_code (by simp [Memcmp.b3]) hp) cmp_e3 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc1' (match_nil _) fun st2 hm2 hpc2 => ?_
    have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
    have hrdi2 := (keep (match_nil _) hm2 .rdi rfl rfl).trans hrdi1
    have hrsi2 := (keep (match_nil _) hm2 .rsi rfl rfl).trans hrsi1
    have hrdx2 := (keep (match_nil _) hm2 .rdx rfl rfl).trans hrdx1
    have hrsp2 := (keep (match_nil _) hm2 .rsp rfl rfl).trans hrsp1
    have hsav2 : Saved m st2.data := hsav1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
    have hrcx2 : (st2.data.regs.get64 .rcx).toNat = i + 1 := by
      rw [hm2.regs .rcx _ rfl]; exact toNat_add_lit' hrcx1 (by omega)
    have hpref' : ∀ j < i + 1,
        (m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 j)).getD 0 =
        (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 j)).getD 0 := fun j hj => by
      by_cases hji : j < i
      · exact hI.prefixEq j hji
      · obtain rfl : j = i := by omega
        exact hEq
    have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval
        (Env.ofMachine st1.data []) = !decide ((EthXmss.Model.X64.reg m .rdx).toNat = i + 1) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hrdx1]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rw [toNat_add_lit' hrcx1 (by omega)] at this; exact this
      · intro h; apply BitVec.eq_of_toNat_eq; rw [toNat_add_lit' hrcx1 (by omega)]; exact h
    simp only [PcOk] at hpc2
    split at hpc2
    · rename_i hc
      rw [hce] at hc
      have hlt' : i + 1 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
      exact .done _ (Or.inr ⟨hpc2.trans (hp.label Memcmp.label_2_at), hlt', hrdi2, hrsi2, hrdx2, hrcx2, hrsp2, hd2, hsav2, hpref'⟩)
    · rename_i hc
      rw [hce] at hc
      have heqN : i + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
      have hbytesEq : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat =
          bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat := by
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        exact hpref' j (by omega)
      have hpc2' : st2.pc = Host.addrOf (k + Memcmp.b4Offset) := by
        rw [hpc2, Nat.add_assoc, Memcmp.b3_next]
      exact Eventually.mono (finish_eq hp hpre hpc2' hd2 hrsp2 hsav2 hbytesEq) fun _ h => Or.inl h

theorem memcmp_spec (hp : Placed Memcmp.code k) :
    Spec (label Memcmp.entryLabel) MemcmpPre MemcmpPost := by
  intro m hpre
  rw [hp.label Memcmp.entry_at]
  refine exec_then (infix_of Memcmp.b0_in_code (by simp [Memcmp.b0]) hp) cmp_e0 (Env.wf_nil m)
    (fun _ h => nomatch h) (match_nil m) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hrdi0 := keep (match_nil m) hm0 .rdi rfl rfl
  have hrsi0 := keep (match_nil m) hm0 .rsi rfl rfl
  have hrdx0 := keep (match_nil m) hm0 .rdx rfl rfl
  have hrsp0 := keep (match_nil m) hm0 .rsp rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil m) hm0 (Env.wf_nil m) rfl (by decide)
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (Env.ofMachine m []) = decide ((EthXmss.Model.X64.reg m .rdx).toNat = 0) := by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by show (EthXmss.Model.X64.reg m .rdx).toNat = 0; rw [EthXmss.Model.X64.reg, h]; rfl,
           fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [PcOk] at hpc0
  split at hpc0
  · rename_i hc
    rw [hz] at hc
    have h0 : (EthXmss.Model.X64.reg m .rdx).toNat = 0 := by simpa using hc
    exact finish_eq hp hpre (hpc0.trans (hp.label Memcmp.label_5_at)) hd0 hrsp0 hsav0 (by simp [h0, EthXmss.Model.X64.bytesOf])
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc0' : st0.pc = Host.addrOf (k + Memcmp.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memcmp.entryOffset, Memcmp.b0, Memcmp.b1Offset])
    refine exec_at (infix_of Memcmp.b1_in_code (by simp [Memcmp.b1]) hp) cmp_e1 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc0' (match_nil _) fun st1 hm1 hpc1 => ?_
    have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hrdi1 := (keep (match_nil _) hm1 .rdi rfl rfl).trans hrdi0
    have hrsi1 := (keep (match_nil _) hm1 .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep (match_nil _) hm1 .rdx rfl rfl).trans hrdx0
    have hrsp1 := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp0
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = 0 := by rw [hm1.regs .rcx _ rfl]; rfl
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
    have hpc1' : st1.pc = Host.addrOf (k + Memcmp.b2Offset) := by
      rw [hpc1, Nat.add_assoc, Memcmp.b1_next]
    exact Sym.loop (fun μ st => ∃ i, μ = (EthXmss.Model.X64.reg m .rdx).toNat - i ∧ Inv m k i st)
      (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (loop_step hp hpre hI) fun st' h =>
        h.imp_right fun h' => ⟨(EthXmss.Model.X64.reg m .rdx).toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, h'⟩)
      ⟨0, rfl, ⟨hpc1', hpos, hrdi1, hrsi1, hrdx1, hrcx1, hrsp1, hd1, hsav1, fun _ hj => absurd hj (by omega)⟩⟩

end MemcmpProof

/-! ## `memcpy` -/

namespace MemcpyProof

variable [Host] {k : Nat}

private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MemcpyPost m st.data

omit [Host] in
private theorem src_same {m : MachineData} (hpre : MemcpyPre m) {d : DataMem} {i j : Nat}
    (hi : i ≤ (EthXmss.Model.X64.reg m .rdx).toNat) (hj : j < (EthXmss.Model.X64.reg m .rdx).toNat)
    (hs : SameOutside m.dmem d (InRange (EthXmss.Model.X64.reg m .rdi) i)) :
    d.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 j) = m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, -, hnd, hns, hap, -⟩ := id hpre
  unfold NoWrap at hnd hns; unfold Apart at hap
  apply hs; rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
private theorem loopEnv_wf {m : MachineData} (hpre : MemcpyPre m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) {i w : Nat} (hw : 0 < w) (hle : i + w ≤ (EthXmss.Model.X64.reg m .rdx).toNat) :
    (Env.ofMachine d [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, w), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i, w)]).WF := by
  obtain ⟨-, hmd, hms, hnd, hns, hap, -⟩ := id hpre
  unfold NoWrap at hnd hns; unfold Apart at hap
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hsi : (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rsi).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine Env.wf_of ⟨⟨fun j hj => ?_, ?_⟩, ⟨fun j hj => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  · rw [Env.ofMachine_mem0, addr_add]; exact Mapped.of_kept hmd hk _ (by omega)
  · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + w ≤ 2 ^ 64; omega
  · rw [Env.ofMachine_mem0, addr_add]; exact Mapped.of_kept hms hk _ (by omega)
  · show (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + w ≤ 2 ^ 64; omega
  · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + w ≤ (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat ∨
         (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + w ≤ (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat
    omega

private theorem finish (hp : Placed Memcpy.code k) {m : MachineData} (hpre : MemcpyPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcpy.b8Offset))
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi) (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hcop : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat)) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -, -, hnd, -, -, hsp⟩ := id hpre
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame; unfold NoWrap at hnd; unfold Apart at hsp
    rw [inRange_iff hnd, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]; omega
  refine Eventually.mono (ret_then (infix_of Memcpy.b8_in_code (by simp [Memcpy.b8]) hp) cpy_e8
    rfl rfl rfl (by decide) hpc hstk hrsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h4.trans hrax, by rw [h3]; exact hcop, fun p hp' => by rw [h3]; exact hsame p hp', hsav.trans h5⟩

private structure TailInv (m : MachineData) (k base j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcpy.b7Offset)
  lt : j < (EthXmss.Model.X64.reg m .rdx).toNat - base
  le : base + j < (EthXmss.Model.X64.reg m .rdx).toNat
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rdx : st.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 base
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 base
  rcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base
  rdi : (st.data.regs.get64 .rdi).toNat = j
  rsp : st.data.regs.get64 .rsp = rspOf m
  saved : Saved m st.data
  copied : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (base + j))
  same : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) (base + j))

private theorem tail_step (hp : Placed Memcpy.code k) {m : MachineData} (hpre : MemcpyPre m)
    {base j : Nat} {st : MachineState} (hI : TailInv m k base j st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ TailInv m k base (j + 1) st') st := by
  have hle : base + j + 1 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := hI.le
  obtain ⟨-, -, -, hnd, hns, -, -⟩ := id hpre
  unfold NoWrap at hnd hns
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j)).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + (base + j) :=
    toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j), 1), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 (base + j), 1)]
  have hwf : env.WF := loopEnv_wf hpre hI.saved.2 (by decide) hle
  have hm : Match env sCpy1 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rdx, ofNat_toNat_eq hI.rdi, addr_add],
     by simp [eval_ix, hI.rsi, ofNat_toNat_eq hI.rdi, addr_add], trivial⟩
  refine exec_at (infix_of Memcpy.b7_in_code (by simp [Memcpy.b7]) hp) cpy_e7 hwf (fun _ h => nomatch h) hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrdx := (keep hm hm' .rdx rfl rfl).trans hI.rdx
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrcx : (st'.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base := by rw [keep hm hm' .rcx rfl rfl]; exact hI.rcx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrdi : (st'.data.regs.get64 .rdi).toNat = j + 1 := by
    rw [hm'.regs .rdi _ rfl]; exact toNat_add_lit' hI.rdi (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : ∀ t < 1, st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j + t)) =
      some ((m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 (base + j + t))).getD 0) := fun t ht => by
    obtain rfl : t = 0 := by omega
    have h := hm'.bytesAt_write (r := 0) (o := 0) (n := 1) (b := EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j))
      (sz := 1) rfl (by omega) (fun _ hj => findWrite_head hj) 0 (by simp)
    simp only [List.getElem_map, List.getElem_range] at h
    rw [addr_add, addr_add, Nat.zero_add, Nat.add_zero] at h
    rw [Nat.add_zero, h]; congr 1
    show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
    rw [byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
      Env.ofMachine_mem0, Nat.zero_add, addr_add, src_same hpre (by omega) (by omega) hI.same, Nat.add_zero]
  have hout : ∀ a : BitVec 64, ¬((EthXmss.Model.X64.reg m .rdi).toNat + (base + j) ≤ a.toNat ∧ a.toNat < (EthXmss.Model.X64.reg m .rdi).toNat + (base + j) + 1) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head => cases hb; rw [hdi] at h1 h2; dsimp only at h1 h2; omega
      | tail _ hw => cases hw
  obtain ⟨hc', hs'⟩ := extend (f := fun t => (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 t)).getD 0)
    hnd hle hI.copied hI.same hw hout
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.reg .rdi) (.lit 1)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat - base = j + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hI.rcx, toNat_add_lit' hI.rdi (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hI.rcx, toNat_add_lit' hI.rdi (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : j + 1 < (EthXmss.Model.X64.reg m .rdx).toNat - base := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memcpy.label_5_at), hlt', by omega,
      hrax, hrdx, hrsi, hrcx, hrdi, hrsp, hsav, by rw [← Nat.add_assoc]; exact hc', by rw [← Nat.add_assoc]; exact hs'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq : base + j + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    rw [heq] at hc' hs'
    have hpc'' : st'.pc = Host.addrOf (k + Memcpy.b8Offset) := by
      rw [hpc', Nat.add_assoc, Memcpy.b7_next]
    exact Eventually.mono (finish hp hpre hpc'' hrax hrsp hsav hc' hs') fun _ h => Or.inl h

private theorem enter_tail (hp : Placed Memcpy.code k) {m : MachineData} (hpre : MemcpyPre m)
    {base : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Memcpy.b6Offset))
    (hlt : base < (EthXmss.Model.X64.reg m .rdx).toNat)
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi)
    (hrsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi)
    (hrdi : (st.data.regs.get64 .rdi).toNat = base)
    (hrcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base)
    (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hcop : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) base))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) base)) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine exec_at (infix_of Memcpy.b6_in_code (by simp [Memcpy.b6]) hp) cpy_e6 (Env.wf_nil _)
    (fun _ h => nomatch h) hpc (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) (by decide)
  have hrax1 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax
  have hrsp1 := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp
  have hrcx1 : (st1.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base := by rw [keep (match_nil _) hm1 .rcx rfl rfl]; exact hrcx
  have hrdi1 : (st1.data.regs.get64 .rdi).toNat = 0 := by rw [hm1.regs .rdi _ rfl]; rfl
  have hrdx1 : st1.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 base := by
    have h := hm1.regs .rdx _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
    rw [h, hrax, ofNat_toNat_eq hrdi]
  have hrsi1 : st1.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 base := by
    have h := hm1.regs .rsi _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
    rw [h, hrsi, ofNat_toNat_eq hrdi, BitVec.add_comm]
  have hsav1 : Saved m st1.data := hsav.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
  have hpc1' : st1.pc = Host.addrOf (k + Memcpy.b7Offset) := by
    rw [hpc1, Nat.add_assoc, Memcpy.b6_next]
  exact Sym.loop (fun μ st => ∃ j, μ = ((EthXmss.Model.X64.reg m .rdx).toNat - base) - j ∧ TailInv m k base j st)
    (fun _ _ ⟨j, _, hI⟩ => Eventually.mono (tail_step hp hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨((EthXmss.Model.X64.reg m .rdx).toNat - base) - (j + 1), by have := hI.lt; omega, j + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc1', by omega, by omega, hrax1, hrdx1, hrsi1, hrcx1, hrdi1, hrsp1, hsav1,
      by rw [hd1, Nat.add_zero]; exact hcop, by rw [Nat.add_zero]; intro p hp'; rw [hd1]; exact hsame p hp'⟩⟩

private structure MainInv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcpy.b4Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4
  i4 : i % 4 = 0
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : (st.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4
  rcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 4
  rdi : (st.data.regs.get64 .rdi).toNat = i
  rsp : st.data.regs.get64 .rsp = rspOf m
  saved : Saved m st.data
  copied : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) i)
  same : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) i)

private theorem main_step (hp : Placed Memcpy.code k) {m : MachineData} (hpre : MemcpyPre m)
    {i : Nat} {st : MachineState} (hI : MainInv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ MainInv m k (i + 4) st') st := by
  have hle4 : i + 4 ≤ (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by have := hI.i4; have := hI.lt; omega
  have hle : i + 4 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := by omega
  obtain ⟨-, -, -, hnd, hns, -, -⟩ := id hpre
  unfold NoWrap at hnd hns
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 4), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i, 4)]
  have hwf : env.WF := loopEnv_wf hpre hI.saved.2 (by decide) hle
  have hm : Match env sCpy4 st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rax, ofNat_toNat_eq hI.rdi],
     by simp [eval_ix, hI.rsi, ofNat_toNat_eq hI.rdi], trivial⟩
  refine exec_at (infix_of Memcpy.b4_in_code (by simp [Memcpy.b4]) hp) cpy_e4 hwf (fun _ h => nomatch h) hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrdx : (st'.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by rw [keep hm hm' .rdx rfl rfl]; exact hI.rdx
  have hrcx : (st'.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by rw [keep hm hm' .rcx rfl rfl]; exact hI.rcx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrdi : (st'.data.regs.get64 .rdi).toNat = i + 4 := by
    rw [hm'.regs .rdi _ rfl]; exact toNat_add_lit hI.rdi (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : ∀ j < 4, st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (i + j)) =
      some ((m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 (i + j))).getD 0) := fun j hj => by
    rw [← addr_add]
    have hm_j := hm'.mem 0 (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) 4 rfl j hj
    rw [hm_j]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      change some (byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 _ 1))) 0) = _
      rw [byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
        Env.ofMachine_mem0, Nat.add_zero, addr_add, src_same hpre (by omega) (by omega) hI.same]
    | _ + 4, h => omega
  have hout : ∀ a : BitVec 64, ¬((EthXmss.Model.X64.reg m .rdi).toNat + i ≤ a.toNat ∧ a.toNat < (EthXmss.Model.X64.reg m .rdi).toNat + i + 4) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> (cases hb; rw [hdi] at h1 h2; dsimp only at h1 h2; omega)
  obtain ⟨hc', hs'⟩ := extend (f := fun t => (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 t)).getD 0)
    hnd hle hI.copied hI.same hw hout
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .rdi)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 = i + 4) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hI.rdx, toNat_add_lit hI.rdi (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hI.rdx, toNat_add_lit hI.rdi (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : i + 4 < (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memcpy.label_8_at), hlt', by have := hI.i4; omega,
      hrax, hrsi, hrdx, hrcx, hrdi, hrsp, hsav, hc', hs'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq4 : i + 4 = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by simp at hc; omega
    have hpc5 : st'.pc = Host.addrOf (k + Memcpy.b5Offset) := by
      rw [hpc', Nat.add_assoc, Memcpy.b4_next]
    refine exec_at (infix_of Memcpy.b5_in_code (by simp [Memcpy.b5]) hp) cpy_e5 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc5 (match_nil _) fun st5 hm5 hpc5' => ?_
    have hd5 : st5.data.dmem = st'.data.dmem := hm5.dmem_eq (Env.wf_nil _) (by decide)
    have hrax5 := (keep (match_nil _) hm5 .rax rfl rfl).trans hrax
    have hrsi5 := (keep (match_nil _) hm5 .rsi rfl rfl).trans hrsi
    have hrdi5 : (st5.data.regs.get64 .rdi).toNat = i + 4 := by rw [keep (match_nil _) hm5 .rdi rfl rfl]; exact hrdi
    have hrcx5 : (st5.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by rw [keep (match_nil _) hm5 .rcx rfl rfl]; exact hrcx
    have hrsp5 := (keep (match_nil _) hm5 .rsp rfl rfl).trans hrsp
    have hsav5 : Saved m st5.data := hsav.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
    have hzr : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
        (Env.ofMachine st'.data []) = decide ((EthXmss.Model.X64.reg m .rdx).toNat % 4 = 0) := by
      rw [eval_test_self]; simp only [Sym.eval, Env.ofMachine_regs]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact ⟨fun h => by rw [← hrcx, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [hrcx, h]; rfl)⟩
    simp only [PcOk] at hpc5'
    split at hpc5'
    · rename_i hz
      rw [hzr] at hz
      have hmod0 : (EthXmss.Model.X64.reg m .rdx).toNat % 4 = 0 := by simpa using hz
      have hfull : i + 4 = (EthXmss.Model.X64.reg m .rdx).toNat := by omega
      rw [hfull] at hc' hs'
      refine Eventually.mono (finish hp hpre (hpc5'.trans (hp.label Memcpy.label_6_at)) hrax5 hrsp5 hsav5
        (by rw [hd5]; exact hc') (fun p hp' => by rw [hd5]; exact hs' p hp')) fun _ h => Or.inl h
    · rename_i hz
      rw [hzr] at hz
      have hmodne : (EthXmss.Model.X64.reg m .rdx).toNat % 4 ≠ 0 := by simpa using hz
      have hpc6 : st5.pc = Host.addrOf (k + Memcpy.b6Offset) := by
        rw [hpc5', Nat.add_assoc, Memcpy.b5_next]
      refine Eventually.mono (enter_tail hp hpre (base := i + 4) hpc6 (by omega) hrax5 hrsi5 hrdi5
        (by omega) hrsp5 hsav5 (by rw [hd5]; exact hc') (fun p hp' => by rw [hd5]; exact hs' p hp'))
        fun _ h => Or.inl h

theorem memcpy_spec (hp : Placed Memcpy.code k) :
    Spec (label Memcpy.entryLabel) MemcpyPre MemcpyPost := by
  intro m hpre
  rw [hp.label Memcpy.entry_at]
  refine exec_then (infix_of Memcpy.b0_in_code (by simp [Memcpy.b0]) hp) cpy_e0 (Env.wf_nil m)
    (fun _ h => nomatch h) (match_nil m) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hrax0 : st0.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi := hm0.regs .rax _ rfl
  have hrsi0 := keep (match_nil m) hm0 .rsi rfl rfl
  have hrdx0 := keep (match_nil m) hm0 .rdx rfl rfl
  have hrsp0 := keep (match_nil m) hm0 .rsp rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil m) hm0 (Env.wf_nil m) rfl (by decide)
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (Env.ofMachine m []) = decide ((EthXmss.Model.X64.reg m .rdx).toNat = 0) := by
    rw [eval_test_self]; simp only [Sym.eval, Env.ofMachine_regs]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by show (EthXmss.Model.X64.reg m .rdx).toNat = 0; rw [EthXmss.Model.X64.reg, h]; rfl,
           fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [PcOk] at hpc0
  split at hpc0
  · rename_i hc
    rw [hz] at hc
    have h0 : (EthXmss.Model.X64.reg m .rdx).toNat = 0 := by simpa using hc
    exact finish hp hpre (hpc0.trans (hp.label Memcpy.label_6_at)) hrax0 hrsp0 hsav0
      (by rw [h0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc1 : st0.pc = Host.addrOf (k + Memcpy.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memcpy.entryOffset, Memcpy.b0, Memcpy.b1Offset])
    refine exec_at (infix_of Memcpy.b1_in_code (by simp [Memcpy.b1]) hp) cpy_e1 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc1 (match_nil _) fun st1 hm1 hpc1' => ?_
    have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hrax1 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax0
    have hrsi1 := (keep (match_nil _) hm1 .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep (match_nil _) hm1 .rdx rfl rfl).trans hrdx0
    have hrsp1 := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp0
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by
      have h := hm1.regs .rcx _ rfl
      simp only [Sym.eval, Env.ofMachine_regs] at h
      rw [h, hrdx0]; exact toNat_trunc32_and_3 _
    have hcmp4 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.lit 4))).eval (Env.ofMachine st0.data []) =
        decide (4 ≤ (EthXmss.Model.X64.reg m .rdx).toNat) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs, hrdx0]
      simp only [BitVec.toNat_ofNat]
      by_cases h4 : 4 ≤ (EthXmss.Model.X64.reg m .rdx).toNat
      · simp [h4, show ¬ ((EthXmss.Model.X64.reg m .rdx).toNat < 4) by omega]
      · simp [h4, show (EthXmss.Model.X64.reg m .rdx).toNat < 4 by omega]
    simp only [PcOk] at hpc1'
    split at hpc1'
    · rename_i hge4
      rw [hcmp4] at hge4
      have h4 : 4 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := by simpa using hge4
      refine exec_at (infix_of Memcpy.b3_in_code (by simp [Memcpy.b3]) hp) cpy_e3 (Env.wf_nil _)
        (fun _ h => nomatch h) (hpc1'.trans (hp.label Memcpy.label_7_at)) (match_nil _) fun st3 hm3 hpc3 => ?_
      have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hrax3 := (keep (match_nil _) hm3 .rax rfl rfl).trans hrax1
      have hrsi3 := (keep (match_nil _) hm3 .rsi rfl rfl).trans hrsi1
      have hrcx3 : (st3.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by rw [keep (match_nil _) hm3 .rcx rfl rfl]; exact hrcx1
      have hrsp3 := (keep (match_nil _) hm3 .rsp rfl rfl).trans hrsp1
      have hrdi3 : (st3.data.regs.get64 .rdi).toNat = 0 := by rw [hm3.regs .rdi _ rfl]; rfl
      have hrdx3 : (st3.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4 := by
        have h := hm3.regs .rdx _ rfl
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
        rw [h, hrdx1]; exact and_neg4 _
      have hsav3 : Saved m st3.data := hsav1.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide))
      have hpc4 : st3.pc = Host.addrOf (k + Memcpy.b4Offset) := by
        rw [hpc3, Nat.add_assoc, Memcpy.b3_next]
      exact Sym.loop (fun μ st => ∃ i, μ = ((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4) - i ∧ MainInv m k i st)
        (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (main_step hp hpre hI) fun st' h =>
          h.imp_right fun h' => ⟨((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 4) - (i + 4), by have := hI.lt; omega, i + 4, rfl, h'⟩)
        ⟨0, rfl, ⟨hpc4, by omega, rfl, hrax3, hrsi3, hrdx3, hrcx3, hrdi3, hrsp3, hsav3,
          bytesAt_nil _ _, sameOutside_of_eq hd3 _⟩⟩
    · rename_i hlt4
      rw [hcmp4] at hlt4
      have h4 : (EthXmss.Model.X64.reg m .rdx).toNat < 4 := by simp at hlt4; omega
      have hpc2 : st1.pc = Host.addrOf (k + Memcpy.b2Offset) := by
        rw [hpc1', Nat.add_assoc, Memcpy.b1_next]
      refine exec_at (infix_of Memcpy.b2_in_code (by simp [Memcpy.b2]) hp) cpy_e2 (Env.wf_nil _)
        (fun _ h => nomatch h) hpc2 (match_nil _) fun st2 hm2 hpc2' => ?_
      have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hrax2 := (keep (match_nil _) hm2 .rax rfl rfl).trans hrax1
      have hrsi2 := (keep (match_nil _) hm2 .rsi rfl rfl).trans hrsi1
      have hrcx2 : (st2.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - 0 := by
        rw [keep (match_nil _) hm2 .rcx rfl rfl, hrcx1, Nat.mod_eq_of_lt h4, Nat.sub_zero]
      have hrdi2 : (st2.data.regs.get64 .rdi).toNat = 0 := by rw [hm2.regs .rdi _ rfl]; rfl
      have hrsp2 := (keep (match_nil _) hm2 .rsp rfl rfl).trans hrsp1
      have hsav2 : Saved m st2.data := hsav1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
      exact enter_tail hp hpre (base := 0) (hpc2'.trans (hp.label Memcpy.label_4_at)) hpos
        hrax2 hrsi2 hrdi2 hrcx2 hrsp2 hsav2 (bytesAt_nil _ _) (sameOutside_of_eq hd2 _)

end MemcpyProof

/-! ## `memset` -/

namespace MemsetProof

variable [Host] {k : Nat}

private abbrev fill (m : MachineData) : UInt8 := UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat
private abbrev filled (m : MachineData) (i : Nat) : List UInt8 := (List.range i).map fun _ => fill m
private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MemsetPost m st.data

omit [Host] in
private theorem loopEnv_wf {m : MachineData} (hpre : MemsetPre m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) {i w : Nat} (hw : 0 < w) (hle : i + w ≤ (EthXmss.Model.X64.reg m .rdx).toNat) :
    (Env.ofMachine d [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, w)]).WF := by
  obtain ⟨-, hmd, hnd, -⟩ := id hpre
  unfold NoWrap at hnd
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine Env.wf_of ⟨⟨fun j hj => ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · rw [Env.ofMachine_mem0, addr_add]; exact Mapped.of_kept hmd hk _ (by omega)
  · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + w ≤ 2 ^ 64; omega

private theorem finish (hp : Placed Memset.code k) {m : MachineData} (hpre : MemsetPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memset.b8Offset))
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi) (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hfil : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (filled m (EthXmss.Model.X64.reg m .rdx).toNat))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat)) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -, hnd, hsp⟩ := id hpre
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame; unfold NoWrap at hnd; unfold Apart at hsp
    rw [inRange_iff hnd, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)]; omega
  refine Eventually.mono (ret_then (infix_of Memset.b8_in_code (by simp [Memset.b8]) hp) set_e8
    rfl rfl rfl (by decide) hpc hstk hrsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h4.trans hrax, by show BytesAt _ _ (List.replicate _ _); rw [h3, replicate_eq]; exact hfil,
     fun p hp' => by rw [h3]; exact hsame p hp', hsav.trans h5⟩

private structure TailInv (m : MachineData) (k base j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memset.b7Offset)
  lt : j < (EthXmss.Model.X64.reg m .rdx).toNat - base
  le : base + j < (EthXmss.Model.X64.reg m .rdx).toNat
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdi : st.data.regs.get64 .rdi = EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 base
  rcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base
  rdx : (st.data.regs.get64 .rdx).toNat = j
  rsp : st.data.regs.get64 .rsp = rspOf m
  saved : Saved m st.data
  filled : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (filled m (base + j))
  same : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) (base + j))

private theorem tail_step (hp : Placed Memset.code k) {m : MachineData} (hpre : MemsetPre m)
    {base j : Nat} {st : MachineState} (hI : TailInv m k base j st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ TailInv m k base (j + 1) st') st := by
  have hle : base + j + 1 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := hI.le
  obtain ⟨-, -, hnd, -⟩ := id hpre
  unfold NoWrap at hnd
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j)).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + (base + j) :=
    toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j), 1)]
  have hwf : env.WF := loopEnv_wf hpre hI.saved.2 (by decide) hle
  have hm : Match env sSet1 st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rdi, ofNat_toNat_eq hI.rdx, addr_add], trivial⟩
  refine exec_at (infix_of Memset.b7_in_code (by simp [Memset.b7]) hp) set_e7 hwf (fun _ h => nomatch h) hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrdi := (keep hm hm' .rdi rfl rfl).trans hI.rdi
  have hrcx : (st'.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base := by rw [keep hm hm' .rcx rfl rfl]; exact hI.rcx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrdx : (st'.data.regs.get64 .rdx).toNat = j + 1 := by
    rw [hm'.regs .rdx _ rfl]; exact toNat_add_lit' hI.rdx (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : ∀ t < 1, st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j + t)) = some (fill m) := fun t ht => by
    obtain rfl : t = 0 := by omega
    have h := hm'.bytesAt_write (r := 0) (o := 0) (n := 1) (b := EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (base + j))
      (sz := 1) rfl (by omega) (fun _ hj => findWrite_head hj) 0 (by simp)
    simp only [List.getElem_map, List.getElem_range] at h
    rw [addr_add, addr_add, Nat.zero_add, Nat.add_zero] at h
    rw [Nat.add_zero, h]; congr 1
    show byteOf (UnOp.apply .trunc .W8 (st.data.regs.get64 .rsi)) 0 = _
    rw [byteOf_sil, hI.rsi]
  have hout : ∀ a : BitVec 64, ¬((EthXmss.Model.X64.reg m .rdi).toNat + (base + j) ≤ a.toNat ∧ a.toNat < (EthXmss.Model.X64.reg m .rdi).toNat + (base + j) + 1) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head => cases hb; rw [hdi] at h1 h2; dsimp only at h1 h2; omega
      | tail _ hw => cases hw
  obtain ⟨hc', hs'⟩ := extend (f := fun _ => fill m) hnd hle hI.filled hI.same hw hout
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.reg .rdx) (.lit 1)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat - base = j + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hI.rcx, toNat_add_lit' hI.rdx (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hI.rcx, toNat_add_lit' hI.rdx (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : j + 1 < (EthXmss.Model.X64.reg m .rdx).toNat - base := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memset.label_5_at), hlt', by omega,
      hrax, hrsi, hrdi, hrcx, hrdx, hrsp, hsav, by rw [← Nat.add_assoc]; exact hc', by rw [← Nat.add_assoc]; exact hs'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq : base + j + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    rw [heq] at hc' hs'
    have hpc'' : st'.pc = Host.addrOf (k + Memset.b8Offset) := by
      rw [hpc', Nat.add_assoc, Memset.b7_next]
    exact Eventually.mono (finish hp hpre hpc'' hrax hrsp hsav hc' hs') fun _ h => Or.inl h

private theorem enter_tail (hp : Placed Memset.code k) {m : MachineData} (hpre : MemsetPre m)
    {base : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + Memset.b6Offset))
    (hlt : base < (EthXmss.Model.X64.reg m .rdx).toNat)
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi)
    (hrsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi)
    (hrdi : (st.data.regs.get64 .rdi).toNat = base)
    (hrcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base)
    (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hfil : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (filled m base))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) base)) :
    Eventually (step1 Host.exe) (Post m) st := by
  refine exec_at (infix_of Memset.b6_in_code (by simp [Memset.b6]) hp) set_e6 (Env.wf_nil _)
    (fun _ h => nomatch h) hpc (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (Env.wf_nil _) (by decide)
  have hrax1 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax
  have hrsi1 := (keep (match_nil _) hm1 .rsi rfl rfl).trans hrsi
  have hrsp1 := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp
  have hrcx1 : (st1.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - base := by rw [keep (match_nil _) hm1 .rcx rfl rfl]; exact hrcx
  have hrdx1 : (st1.data.regs.get64 .rdx).toNat = 0 := by rw [hm1.regs .rdx _ rfl]; rfl
  have hrdi1 : st1.data.regs.get64 .rdi = EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 base := by
    have h := hm1.regs .rdi _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
    rw [h, hrax, ofNat_toNat_eq hrdi]
  have hsav1 : Saved m st1.data := hsav.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
  have hpc1' : st1.pc = Host.addrOf (k + Memset.b7Offset) := by
    rw [hpc1, Nat.add_assoc, Memset.b6_next]
  exact Sym.loop (fun μ st => ∃ j, μ = ((EthXmss.Model.X64.reg m .rdx).toNat - base) - j ∧ TailInv m k base j st)
    (fun _ _ ⟨j, _, hI⟩ => Eventually.mono (tail_step hp hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨((EthXmss.Model.X64.reg m .rdx).toNat - base) - (j + 1), by have := hI.lt; omega, j + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc1', by omega, by omega, hrax1, hrsi1, hrdi1, hrcx1, hrdx1, hrsp1, hsav1,
      by rw [hd1, Nat.add_zero]; exact hfil, by rw [Nat.add_zero]; intro p hp'; rw [hd1]; exact hsame p hp'⟩⟩

private structure MainInv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memset.b4Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8
  i8 : i % 8 = 0
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : (st.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8
  rcx : (st.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 8
  rdi : (st.data.regs.get64 .rdi).toNat = i
  rsp : st.data.regs.get64 .rsp = rspOf m
  saved : Saved m st.data
  filled : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (filled m i)
  same : SameOutside m.dmem st.data.dmem (InRange (EthXmss.Model.X64.reg m .rdi) i)

private theorem main_step (hp : Placed Memset.code k) {m : MachineData} (hpre : MemsetPre m)
    {i : Nat} {st : MachineState} (hI : MainInv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ MainInv m k (i + 8) st') st := by
  have hle8 : i + 8 ≤ (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by have := hI.i8; have := hI.lt; omega
  have hle : i + 8 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := by omega
  obtain ⟨-, -, hnd, -⟩ := id hpre
  unfold NoWrap at hnd
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 8)]
  have hwf : env.WF := loopEnv_wf hpre hI.saved.2 (by decide) hle
  have hm : Match env sSet8 st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rax, ofNat_toNat_eq hI.rdi], trivial⟩
  refine exec_at (infix_of Memset.b4_in_code (by simp [Memset.b4]) hp) set_e4 hwf (fun _ h => nomatch h) hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrdx : (st'.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by rw [keep hm hm' .rdx rfl rfl]; exact hI.rdx
  have hrcx : (st'.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by rw [keep hm hm' .rcx rfl rfl]; exact hI.rcx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrdi : (st'.data.regs.get64 .rdi).toNat = i + 8 := by
    rw [hm'.regs .rdi _ rfl]; exact toNat_add_lit hI.rdi (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : ∀ j < 8, st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 (i + j)) = some (fill m) := fun j hj => by
    rw [← addr_add]
    have hm_j := hm'.mem 0 (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) 8 rfl j hj
    rw [hm_j]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      change some (byteOf (UnOp.apply .trunc .W8 (st.data.regs.get64 .rsi)) 0) = _
      rw [byteOf_sil, hI.rsi]
    | _ + 8, h => omega
  have hout : ∀ a : BitVec 64, ¬((EthXmss.Model.X64.reg m .rdi).toNat + i ≤ a.toNat ∧ a.toNat < (EthXmss.Model.X64.reg m .rdi).toNat + i + 8) →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cases hb; rw [hdi] at h1 h2; dsimp only at h1 h2; omega)
  obtain ⟨hc', hs'⟩ := extend (f := fun _ => fill m) hnd hle hI.filled hI.same hw hout
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 8) (.reg .rdi)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 = i + 8) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hI.rdx, toNat_add_lit hI.rdi (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hI.rdx, toNat_add_lit hI.rdi (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : i + 8 < (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memset.label_8_at), hlt', by have := hI.i8; omega,
      hrax, hrsi, hrdx, hrcx, hrdi, hrsp, hsav, hc', hs'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq8 : i + 8 = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by simp at hc; omega
    have hpc5 : st'.pc = Host.addrOf (k + Memset.b5Offset) := by
      rw [hpc', Nat.add_assoc, Memset.b4_next]
    refine exec_at (infix_of Memset.b5_in_code (by simp [Memset.b5]) hp) set_e5 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc5 (match_nil _) fun st5 hm5 hpc5' => ?_
    have hd5 : st5.data.dmem = st'.data.dmem := hm5.dmem_eq (Env.wf_nil _) (by decide)
    have hrax5 := (keep (match_nil _) hm5 .rax rfl rfl).trans hrax
    have hrsi5 := (keep (match_nil _) hm5 .rsi rfl rfl).trans hrsi
    have hrdi5 : (st5.data.regs.get64 .rdi).toNat = i + 8 := by rw [keep (match_nil _) hm5 .rdi rfl rfl]; exact hrdi
    have hrcx5 : (st5.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by rw [keep (match_nil _) hm5 .rcx rfl rfl]; exact hrcx
    have hrsp5 := (keep (match_nil _) hm5 .rsp rfl rfl).trans hrsp
    have hsav5 : Saved m st5.data := hsav.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
    have hzr : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval
        (Env.ofMachine st'.data []) = decide ((EthXmss.Model.X64.reg m .rdx).toNat % 8 = 0) := by
      rw [eval_test_self]; simp only [Sym.eval, Env.ofMachine_regs]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact ⟨fun h => by rw [← hrcx, h]; rfl, fun h => BitVec.eq_of_toNat_eq (by rw [hrcx, h]; rfl)⟩
    simp only [PcOk] at hpc5'
    split at hpc5'
    · rename_i hz
      rw [hzr] at hz
      have hmod0 : (EthXmss.Model.X64.reg m .rdx).toNat % 8 = 0 := by simpa using hz
      have hfull : i + 8 = (EthXmss.Model.X64.reg m .rdx).toNat := by omega
      rw [hfull] at hc' hs'
      refine Eventually.mono (finish hp hpre (hpc5'.trans (hp.label Memset.label_6_at)) hrax5 hrsp5 hsav5
        (by rw [hd5]; exact hc') (fun p hp' => by rw [hd5]; exact hs' p hp')) fun _ h => Or.inl h
    · rename_i hz
      rw [hzr] at hz
      have hmodne : (EthXmss.Model.X64.reg m .rdx).toNat % 8 ≠ 0 := by simpa using hz
      have hpc6 : st5.pc = Host.addrOf (k + Memset.b6Offset) := by
        rw [hpc5', Nat.add_assoc, Memset.b5_next]
      refine Eventually.mono (enter_tail hp hpre (base := i + 8) hpc6 (by omega) hrax5 hrsi5 hrdi5
        (by omega) hrsp5 hsav5 (by rw [hd5]; exact hc') (fun p hp' => by rw [hd5]; exact hs' p hp'))
        fun _ h => Or.inl h

theorem memset_spec (hp : Placed Memset.code k) :
    Spec (label Memset.entryLabel) MemsetPre MemsetPost := by
  intro m hpre
  rw [hp.label Memset.entry_at]
  refine exec_then (infix_of Memset.b0_in_code (by simp [Memset.b0]) hp) set_e0 (Env.wf_nil m)
    (fun _ h => nomatch h) (match_nil m) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hrax0 : st0.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi := hm0.regs .rax _ rfl
  have hrsi0 := keep (match_nil m) hm0 .rsi rfl rfl
  have hrdx0 := keep (match_nil m) hm0 .rdx rfl rfl
  have hrsp0 := keep (match_nil m) hm0 .rsp rfl rfl
  have hsav0 : Saved m st0.data := Match.saved (match_nil m) hm0 (Env.wf_nil m) rfl (by decide)
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval
      (Env.ofMachine m []) = decide ((EthXmss.Model.X64.reg m .rdx).toNat = 0) := by
    rw [eval_test_self]; simp only [Sym.eval, Env.ofMachine_regs]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by show (EthXmss.Model.X64.reg m .rdx).toNat = 0; rw [EthXmss.Model.X64.reg, h]; rfl,
           fun h => BitVec.eq_of_toNat_eq h⟩
  simp only [PcOk] at hpc0
  split at hpc0
  · rename_i hc
    rw [hz] at hc
    have h0 : (EthXmss.Model.X64.reg m .rdx).toNat = 0 := by simpa using hc
    exact finish hp hpre (hpc0.trans (hp.label Memset.label_6_at)) hrax0 hrsp0 hsav0
      (by rw [h0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc1 : st0.pc = Host.addrOf (k + Memset.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memset.entryOffset, Memset.b0, Memset.b1Offset])
    refine exec_at (infix_of Memset.b1_in_code (by simp [Memset.b1]) hp) set_e1 (Env.wf_nil _)
      (fun _ h => nomatch h) hpc1 (match_nil _) fun st1 hm1 hpc1' => ?_
    have hd1 : st1.data.dmem = m.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hrax1 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax0
    have hrsi1 := (keep (match_nil _) hm1 .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep (match_nil _) hm1 .rdx rfl rfl).trans hrdx0
    have hrsp1 := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp0
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide))
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by
      have h := hm1.regs .rcx _ rfl
      simp only [Sym.eval, Env.ofMachine_regs] at h
      rw [h, hrdx0]; exact toNat_trunc32_and_7 _
    have hcmp8 : (SBool.not (.cmp .ult .W64 (.reg .rdx) (.lit 8))).eval (Env.ofMachine st0.data []) =
        decide (8 ≤ (EthXmss.Model.X64.reg m .rdx).toNat) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs, hrdx0]
      simp only [BitVec.toNat_ofNat]
      by_cases h8 : 8 ≤ (EthXmss.Model.X64.reg m .rdx).toNat
      · simp [h8, show ¬ ((EthXmss.Model.X64.reg m .rdx).toNat < 8) by omega]
      · simp [h8, show (EthXmss.Model.X64.reg m .rdx).toNat < 8 by omega]
    simp only [PcOk] at hpc1'
    split at hpc1'
    · rename_i hge8
      rw [hcmp8] at hge8
      have h8 : 8 ≤ (EthXmss.Model.X64.reg m .rdx).toNat := by simpa using hge8
      refine exec_at (infix_of Memset.b3_in_code (by simp [Memset.b3]) hp) set_e3 (Env.wf_nil _)
        (fun _ h => nomatch h) (hpc1'.trans (hp.label Memset.label_7_at)) (match_nil _) fun st3 hm3 hpc3 => ?_
      have hd3 : st3.data.dmem = m.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hrax3 := (keep (match_nil _) hm3 .rax rfl rfl).trans hrax1
      have hrsi3 := (keep (match_nil _) hm3 .rsi rfl rfl).trans hrsi1
      have hrcx3 : (st3.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by rw [keep (match_nil _) hm3 .rcx rfl rfl]; exact hrcx1
      have hrsp3 := (keep (match_nil _) hm3 .rsp rfl rfl).trans hrsp1
      have hrdi3 : (st3.data.regs.get64 .rdi).toNat = 0 := by rw [hm3.regs .rdi _ rfl]; rfl
      have hrdx3 : (st3.data.regs.get64 .rdx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8 := by
        have h := hm3.regs .rdx _ rfl
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h
        rw [h, hrdx1]; exact and_neg8 _
      have hsav3 : Saved m st3.data := hsav1.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide))
      have hpc4 : st3.pc = Host.addrOf (k + Memset.b4Offset) := by
        rw [hpc3, Nat.add_assoc, Memset.b3_next]
      exact Sym.loop (fun μ st => ∃ i, μ = ((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8) - i ∧ MainInv m k i st)
        (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (main_step hp hpre hI) fun st' h =>
          h.imp_right fun h' => ⟨((EthXmss.Model.X64.reg m .rdx).toNat - (EthXmss.Model.X64.reg m .rdx).toNat % 8) - (i + 8), by have := hI.lt; omega, i + 8, rfl, h'⟩)
        ⟨0, rfl, ⟨hpc4, by omega, rfl, hrax3, hrsi3, hrdx3, hrcx3, hrdi3, hrsp3, hsav3,
          bytesAt_nil _ _, sameOutside_of_eq hd3 _⟩⟩
    · rename_i hlt8
      rw [hcmp8] at hlt8
      have h8 : (EthXmss.Model.X64.reg m .rdx).toNat < 8 := by simp at hlt8; omega
      have hpc2 : st1.pc = Host.addrOf (k + Memset.b2Offset) := by
        rw [hpc1', Nat.add_assoc, Memset.b1_next]
      refine exec_at (infix_of Memset.b2_in_code (by simp [Memset.b2]) hp) set_e2 (Env.wf_nil _)
        (fun _ h => nomatch h) hpc2 (match_nil _) fun st2 hm2 hpc2' => ?_
      have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hrax2 := (keep (match_nil _) hm2 .rax rfl rfl).trans hrax1
      have hrsi2 := (keep (match_nil _) hm2 .rsi rfl rfl).trans hrsi1
      have hrcx2 : (st2.data.regs.get64 .rcx).toNat = (EthXmss.Model.X64.reg m .rdx).toNat - 0 := by
        rw [keep (match_nil _) hm2 .rcx rfl rfl, hrcx1, Nat.mod_eq_of_lt h8, Nat.sub_zero]
      have hrdi2 : (st2.data.regs.get64 .rdi).toNat = 0 := by rw [hm2.regs .rdi _ rfl]; rfl
      have hrsp2 := (keep (match_nil _) hm2 .rsp rfl rfl).trans hrsp1
      have hsav2 : Saved m st2.data := hsav1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
      exact enter_tail hp hpre (base := 0) (hpc2'.trans (hp.label Memset.label_4_at)) hpos
        hrax2 hrsi2 hrdi2 hrcx2 hrsp2 hsav2 (bytesAt_nil _ _) (sameOutside_of_eq hd2 _)

end MemsetProof

export MemcmpProof (memcmp_spec)
export MemcpyProof (memcpy_spec)
export MemsetProof (memset_spec)

end

end EthVRF.Proofs.X64.Mem

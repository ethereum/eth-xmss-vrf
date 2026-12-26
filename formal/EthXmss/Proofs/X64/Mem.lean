module

public import EthXmss.Proofs.X64.MemBlocks
public import EthXmss.Proofs.Common.Util
public import EthXmss.Proofs.Model.X64.Spec.Keccak

/-!
# Verified x86-64 `memcmp`, `memcpy`, and `memset` for leanXMSS

All three routines are single-byte scalar loops using 8 bytes of stack (`pushq %rax`) when `n > 0`.
-/

namespace EthXmss.Proofs.X64.Mem

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.Mem
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.Common

@[expose] public section

/-- `memcmp` precondition: 8 bytes of stack below RSP, two mapped non-wrapping buffers disjoint
from each other and from the 16-byte stack+retaddr region `[rsp-8, rsp+8)`. -/
def MemcmpPre (m : MachineData) : Prop :=
  let a := EthXmss.Model.X64.reg m .rdi
  let b := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  StackOk m 8 ∧ Mapped m.dmem a n ∧ Mapped m.dmem b n ∧ NoWrap a n ∧ NoWrap b n ∧
  Apart a n b n ∧ Apart a n (stackBelow m 8) 16 ∧ Apart b n (stackBelow m 8) 16

/-- `memcmp` postcondition: memory outside `[rsp-8, rsp)` unchanged, `EAX = 0` iff equal, ABI preserved. -/
def MemcmpPost (m m' : MachineData) : Prop :=
  let a := EthXmss.Model.X64.reg m .rdi
  let b := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  SameOutside m.dmem m'.dmem (InRange (stackBelow m 8) 8) ∧
  (low .W32 (EthXmss.Model.X64.reg m' .rax) = 0#32 ↔ bytesOf m.dmem a n = bytesOf m.dmem b n) ∧
  Saved m m'

/-- `memcpy` precondition: 8 bytes of stack below RSP, disjoint mapped non-wrapping `dst` and `src`
apart from `[rsp-8, rsp+8)`. -/
def XmssMemcpyPre (m : MachineData) : Prop :=
  let dst := EthXmss.Model.X64.reg m .rdi
  let src := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  StackOk m 8 ∧ Mapped m.dmem dst n ∧ Mapped m.dmem src n ∧ NoWrap dst n ∧ NoWrap src n ∧
  Apart dst n src n ∧ Apart dst n (stackBelow m 8) 16 ∧ Apart src n (stackBelow m 8) 16

/-- `memcpy` postcondition: `RAX = dst`, `dst` holds `src` bytes, only `dst` and `[rsp-8, rsp)` modified. -/
def XmssMemcpyPost (m m' : MachineData) : Prop :=
  let dst := EthXmss.Model.X64.reg m .rdi
  let src := EthXmss.Model.X64.reg m .rsi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  EthXmss.Model.X64.reg m' .rax = dst ∧
  BytesAt m'.dmem dst (bytesOf m.dmem src n) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange dst n p ∨ InRange (stackBelow m 8) 8 p) ∧
  Saved m m'

/-- `memset` precondition: 8 bytes of stack below RSP, mapped non-wrapping `dst` apart from `[rsp-8, rsp+8)`. -/
def XmssMemsetPre (m : MachineData) : Prop :=
  let dst := EthXmss.Model.X64.reg m .rdi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  StackOk m 8 ∧ Mapped m.dmem dst n ∧ NoWrap dst n ∧ Apart dst n (stackBelow m 8) 16

/-- `memset` postcondition: `RAX = dst`, `dst` filled with `sil`, only `dst` and `[rsp-8, rsp)` modified. -/
def XmssMemsetPost (m m' : MachineData) : Prop :=
  let dst := EthXmss.Model.X64.reg m .rdi
  let n := (EthXmss.Model.X64.reg m .rdx).toNat
  EthXmss.Model.X64.reg m' .rax = dst ∧
  BytesAt m'.dmem dst (List.replicate n (UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat)) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange dst n p ∨ InRange (stackBelow m 8) 8 p) ∧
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

private theorem stk8_noWrap {m : MachineData} (h : StackOk m 8) : NoWrap (stackBelow m 8) 16 := by
  have h1 := h.1; have h2 := h.2.1
  unfold NoWrap; rw [show (stackBelow m 8).toNat = (rspOf m).toNat - 8 from sub_toNat h1]; omega

private theorem stk8_add8 (m : MachineData) : stackBelow m 8 + 8#64 = rspOf m :=
  BitVec.sub_add_cancel _ _

private theorem stk8_add16 (m : MachineData) : stackBelow m 8 + BitVec.ofInt 64 16 = rspOf m + 8#64 := by
  rw [show BitVec.ofInt 64 16 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, stk8_add8]

private theorem loadInt_eq_of_slot {d1 d2 : DataMem} {p : BitVec 64} {n : Nat}
    (hslot : ∀ i < n, d1.get? (p + BitVec.ofNat 64 i) = d2.get? (p + BitVec.ofNat 64 i))
    (hmap : Mapped d2 p n) :
    Mem.loadInt d1 p n = Mem.loadInt d2 p n := by
  have hget2 : ∀ i < n, d2.get? (p + BitVec.ofNat 64 i) = some ((d2.get? (p + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi => by
      have hm := hmap i hi
      revert hm
      cases d2.get? (p + BitVec.ofNat 64 i) <;> simp
  have hget1 : ∀ i < n, d1.get? (p + BitVec.ofNat 64 i) = some ((d2.get? (p + BitVec.ofNat 64 i)).getD 0) :=
    fun i hi => (hslot i hi).trans (hget2 i hi)
  rw [loadInt_of_get? d1 p n _ hget1, loadInt_of_get? d2 p n _ hget2]

private theorem mapped_ret_of_stk8 {m : MachineData} (hstk : StackOk m 8) : Mapped m.dmem (rspOf m) 8 :=
  fun i hi => by
    have h := hstk.2.2 (8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + i) = rspOf m + BitVec.ofNat 64 i by
      rw [← addr_add, BitVec.sub_add_cancel]] at h

/-! ## `memcmp` -/

namespace MemcmpProof

variable [Host] {k : Nat}

private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MemcmpPost m st.data

private theorem finish_zero (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcmp.b5Offset))
    (hd : st.data.dmem = m.dmem) (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data) (hn0 : (EthXmss.Model.X64.reg m .rdx).toNat = 0) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -⟩ := id hpre
  let env := Env.ofMachine st.data [(rspOf m, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st.data.dmem.get? _).isSome = true
    rw [hd]; have := hstk.2.2 (8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + i) = rspOf m + BitVec.ofNat 64 i by
      rw [← addr_add, BitVec.sub_add_cancel]] at this, hstk.2.1⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sRet st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, hrsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 0) (n := 8) rfl (by decide) (by decide)
  refine exec_at (infix_of Memcmp.b5_in_code (by simp [Memcmp.b5]) hp) cmp_e5 hwf nofun hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = m.dmem := (hm'.dmem_eq hwf (by decide)).trans hd
  have hrsp' : rspOf st'.data = rspOf m + 8#64 := by
    have h := hm'.regs .rsp _ rfl; simpa [Sym.eval, env, rspOf] using h
  have hrax' : EthXmss.Model.X64.reg st'.data .rax = 0#64 := hm'.regs .rax _ rfl
  have hpcR : st'.pc = retOf m := by
    simp only [PcOk] at hpc'; rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 0 = rspOf m := by simp [env]
    rw [hb, hd] at hread; exact (retOf_of_loadInt hread).symm
  exact ⟨hpcR, hrsp', sameOutside_of_eq hd' _, ⟨fun _ => by simp [hn0, EthXmss.Model.X64.bytesOf], fun _ => by simp [hrax', low]⟩,
    hsav.trans (Match.saved hm hm' hwf rfl (by decide))⟩

private theorem finish_pop_eq (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcmp.b4Offset))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (stackBelow m 8) 8))
    (hrsp : st.data.regs.get64 .rsp = stackBelow m 8)
    (hsav : Saved m st.data)
    (heq : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat =
           bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -⟩ := id hpre
  have hnwS := stk8_noWrap hstk
  have hsbN : (stackBelow m 8).toNat = (rspOf m).toNat - 8 := sub_toNat hstk.1
  let env := Env.ofMachine st.data [(stackBelow m 8, 16)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => hsav.2 _ (hstk.2.2 i hi), hnwS⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sPopRet st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, hrsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 8) (n := 8) rfl (by decide) (by decide)
  have hretUnch : Mem.loadInt st.data.dmem (rspOf m) 8 = Mem.loadInt m.dmem (rspOf m) 8 :=
    loadInt_eq_of_slot (fun i hi => hsame _ (by
      rw [inRange_iff (by unfold NoWrap at hnwS; omega),
        add_toNat (by have := hstk.2.1; omega), hsbN]; have := hstk.1; omega))
      (mapped_ret_of_stk8 hstk)
  refine exec_at (infix_of Memcmp.b4_in_code (by simp [Memcmp.b4]) hp) cmp_e4 hwf nofun hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf (by decide)
  have hrsp' : rspOf st'.data = rspOf m + 8#64 := (hm'.regs .rsp _ rfl).trans (stk8_add16 m)
  have hrax' : EthXmss.Model.X64.reg st'.data .rax = 0#64 := hm'.regs .rax _ rfl
  have hpcR : st'.pc = retOf m := by
    simp only [PcOk] at hpc'; rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 8 = rspOf m := stk8_add8 m
    rw [hb, hretUnch] at hread; exact (retOf_of_loadInt hread).symm
  exact ⟨hpcR, hrsp', fun p hp' => by rw [hd']; exact hsame p hp',
    ⟨fun _ => heq, fun _ => by simp [hrax', low]⟩,
    hsav.trans (Match.saved hm hm' hwf rfl (by decide))⟩

private theorem finish_pop_ne (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcmp.b6Offset))
    (hsame : SameOutside m.dmem st.data.dmem (InRange (stackBelow m 8) 8))
    (hrsp : st.data.regs.get64 .rsp = stackBelow m 8)
    (hsav : Saved m st.data) {ba bb : UInt8}
    (hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 ba.toNat)
    (hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 bb.toNat)
    (hbne : ba ≠ bb)
    (hne : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat ≠
           bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -⟩ := id hpre
  have hnwS := stk8_noWrap hstk
  have hsbN : (stackBelow m 8).toNat = (rspOf m).toNat - 8 := sub_toNat hstk.1
  let env := Env.ofMachine st.data [(stackBelow m 8, 16)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => hsav.2 _ (hstk.2.2 i hi), hnwS⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sPopRet st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, hrsp], trivial⟩ trivial trivial trivial
  have hread := hm.read hwf (r := 0) (o := 8) (n := 8) rfl (by decide) (by decide)
  have hretUnch : Mem.loadInt st.data.dmem (rspOf m) 8 = Mem.loadInt m.dmem (rspOf m) 8 :=
    loadInt_eq_of_slot (fun i hi => hsame _ (by
      rw [inRange_iff (by unfold NoWrap at hnwS; omega),
        add_toNat (by have := hstk.2.1; omega), hsbN]; have := hstk.1; omega))
      (mapped_ret_of_stk8 hstk)
  refine exec_at (infix_of Memcmp.b6_in_code (by simp [Memcmp.b6]) hp) cmp_e6 hwf nofun hpc hm fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf (by decide)
  have hrsp' : rspOf st'.data = rspOf m + 8#64 := (hm'.regs .rsp _ rfl).trans (stk8_add16 m)
  have hrax' : low .W32 (EthXmss.Model.X64.reg st'.data .rax) ≠ 0#32 := by
    have h := hm'.regs .rax _ rfl
    simp only [Sym.eval, BinOp.apply, Env.ofMachine_regs, env, hrax, hr8] at h
    intro hz
    rw [EthXmss.Model.X64.reg, h] at hz
    have hba := ba.toNat_lt; have hbb := bb.toNat_lt
    have hsub : (low .W32 (ext .W32 (low .W32 (BitVec.ofNat 64 ba.toNat) - low .W32 (BitVec.ofNat 64 bb.toNat)))).toNat = 0 := by
      rw [hz]; rfl
    simp only [toNat_low, toNat_ext, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at hsub
    exact hbne (UInt8.toNat_inj.mp (by omega))
  have hpcR : st'.pc = retOf m := by
    simp only [PcOk] at hpc'; rw [hpc']
    have hb : env.base 0 + BitVec.ofNat 64 8 = rspOf m := stk8_add8 m
    rw [hb, hretUnch] at hread; exact (retOf_of_loadInt hread).symm
  exact ⟨hpcR, hrsp', fun p hp' => by rw [hd']; exact hsame p hp',
    ⟨fun h => absurd h hrax', fun h => absurd h hne⟩,
    hsav.trans (Match.saved hm hm' hwf rfl (by decide))⟩

private structure Inv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcmp.b2Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat
  rdi : st.data.regs.get64 .rdi = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : st.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdx
  rcx : (st.data.regs.get64 .rcx).toNat = i
  rsp : st.data.regs.get64 .rsp = stackBelow m 8
  same : SameOutside m.dmem st.data.dmem (InRange (stackBelow m 8) 8)
  saved : Saved m st.data
  prefixEq : ∀ j < i,
    (m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 j)).getD 0 =
    (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 j)).getD 0

private theorem loop_step (hp : Placed Memcmp.code k) {m : MachineData} (hpre : MemcmpPre m)
    {i : Nat} {st : MachineState} (hI : Inv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ Inv m k (i + 1) st') st := by
  obtain ⟨hstk, hma, hmb, hna, hnb, hap, hapA, hapB⟩ := id hpre
  unfold NoWrap at hna hnb; unfold Apart at hap hapA hapB
  have hnwS := stk8_noWrap hstk
  have hlt := hI.lt
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hai : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hbi : (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rsi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have haEq : st.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) :=
    hI.same _ (by rw [inRange_iff (by unfold NoWrap at hnwS; omega), hai]; omega)
  have hbEq : st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i) =
      m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i) :=
    hI.same _ (by rw [inRange_iff (by unfold NoWrap at hnwS; omega), hbi]; omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 1), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i, 1)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj => ?_, ?_⟩, ⟨fun j hj => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · rw [Env.ofMachine_mem0, addr_add]; exact hI.saved.2 _ (hma _ (by omega))
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · rw [Env.ofMachine_mem0, addr_add]; exact hI.saved.2 _ (hmb _ (by omega))
    · show (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat ∨
           (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat
      omega
  have hm : Match env sCmpLoop st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rdi, ofNat_toNat_eq hI.rcx],
     by simp [eval_ix, hI.rsi, ofNat_toNat_eq hI.rcx], trivial⟩
  refine exec_at (infix_of Memcmp.b2_in_code (by simp [Memcmp.b2]) hp) cmp_e2 hwf nofun hI.pc hm
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf (by decide)
  have hsame1 : SameOutside m.dmem st1.data.dmem (InRange (stackBelow m 8) 8) := fun p hp' => by
    rw [hd1]; exact hI.same p hp'
  have hrdi1 := (keep hm hm1 .rdi rfl rfl).trans hI.rdi
  have hrsi1 := (keep hm hm1 .rsi rfl rfl).trans hI.rsi
  have hrdx1 := (keep hm hm1 .rdx rfl rfl).trans hI.rdx
  have hrcx1 : (st1.data.regs.get64 .rcx).toNat = i := by rw [keep hm hm1 .rcx rfl rfl]; exact hI.rcx
  have hrsp1 := (keep hm hm1 .rsp rfl rfl).trans hI.rsp
  have hsav1 : Saved m st1.data := hI.saved.trans (Match.saved hm hm1 hwf rfl (by decide))
  let ba : UInt8 := (m.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0
  let bb : UInt8 := (m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0
  have hrax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 ba.toNat := by
    have h := hm1.regs .rax _ rfl; simp only [Sym.eval] at h; rw [h, eval_zext8_load1]
    show BitVec.ofNat 64 ((st.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0).toNat = _
    rw [haEq]
  have hr8_1 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 bb.toNat := by
    have h := hm1.regs .r8 _ rfl; simp only [Sym.eval] at h; rw [h, eval_zext8_load1]
    show BitVec.ofNat 64 ((st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0).toNat = _
    rw [hbEq]
  have hcond : (SBool.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 0 0 1))
      (.un (.zext .W8) .W32 (.load 1 0 1)))).eval env = decide (ba ≠ bb) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, eval_zext8_load1]
    have hba : (env.mem0.get? (env.base 0)).getD 0 = ba := by
      show (st.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)).getD 0 = ba; rw [haEq]
    have hbb : (env.mem0.get? (env.base 1)).getD 0 = bb := by
      show (st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0 = bb; rw [hbEq]
    rw [hba, hbb]
    have hltA := ba.toNat_lt; have hltB := bb.toNat_lt
    generalize ba = a at hltA ⊢; generalize bb = b at hltB ⊢
    by_cases he : a = b
    · subst he; simp
    · have hne : low .W8 (BitVec.ofNat 64 a.toNat) ≠ low .W8 (BitVec.ofNat 64 b.toNat) := by
        intro h; have := congrArg BitVec.toNat h
        simp only [toNat_low, BitVec.toNat_ofNat, Width.bits] at this
        exact he (UInt8.toNat_inj.mp (by omega))
      simp [he, beq_false_of_ne hne]
  simp only [PcOk] at hpc1; rw [hcond] at hpc1
  by_cases hne : ba ≠ bb
  · simp only [decide_eq_true hne, ↓reduceIte] at hpc1
    have hbytesNe : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat ≠
        bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat := by
      intro hEq; have hi := congrArg (fun l => l[i]?) hEq
      simp only [EthXmss.Model.X64.bytesOf, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.some.injEq] at hi
      exact hne hi
    refine Eventually.mono (finish_pop_ne hp hpre (hpc1.trans (hp.label Memcmp.label_7_at))
      hsame1 hrsp1 hsav1 hrax1 hr8_1 hne hbytesNe) fun _ h => Or.inl h
  · have hEq : ba = bb := Classical.not_not.mp hne
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpc1' : st1.pc = Host.addrOf (k + Memcmp.b3Offset) := by
      rw [hpc1, Nat.add_assoc, Memcmp.b2_next]
    refine exec_at (infix_of Memcmp.b3_in_code (by simp [Memcmp.b3]) hp) cmp_e3 (Env.wf_nil _)
      nofun hpc1' (match_nil _) fun st2 hm2 hpc2 => ?_
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq (Env.wf_nil _) (by decide)
    have hsame2 : SameOutside m.dmem st2.data.dmem (InRange (stackBelow m 8) 8) := fun p hp' => by
      rw [hd2]; exact hsame1 p hp'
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
      · rw [show j = i by omega]; exact hEq
    have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval
        (Env.ofMachine st1.data []) = !decide ((EthXmss.Model.X64.reg m .rdx).toNat = i + 1) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
      congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hrdx1]
      constructor
      · intro h; have := congrArg BitVec.toNat h; rw [toNat_add_lit' hrcx1 (by omega)] at this; exact this
      · intro h; apply BitVec.eq_of_toNat_eq; rw [toNat_add_lit' hrcx1 (by omega)]; exact h
    simp only [PcOk] at hpc2
    split at hpc2
    · rename_i hc
      rw [hce] at hc
      have hlt' : i + 1 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
      exact .done _ (Or.inr ⟨hpc2.trans (hp.label Memcmp.label_4_at), hlt', hrdi2, hrsi2, hrdx2, hrcx2, hrsp2, hsame2, hsav2, hpref'⟩)
    · rename_i hc
      rw [hce] at hc
      have heqN : i + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
      have hbytesEq : bytesOf m.dmem (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat =
          bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat := by
        apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj; exact hpref' j (by omega)
      have hpc2' : st2.pc = Host.addrOf (k + Memcmp.b4Offset) := by
        rw [hpc2, Nat.add_assoc, Memcmp.b3_next]
      exact Eventually.mono (finish_pop_eq hp hpre hpc2' hsame2 hrsp2 hsav2 hbytesEq) fun _ h => Or.inl h

theorem memcmp_spec (hp : Placed Memcmp.code k) :
    Spec (label Memcmp.entryLabel) MemcmpPre MemcmpPost := by
  intro m hpre
  obtain ⟨hstk, -⟩ := id hpre
  rw [hp.label Memcmp.entry_at]
  refine exec_then (infix_of Memcmp.b0_in_code (by simp [Memcmp.b0]) hp) cmp_e0 (Env.wf_nil m)
    nofun (match_nil m) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hrdi0 := keep (match_nil m) hm0 .rdi rfl rfl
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
    exact finish_zero hp hpre (hpc0.trans (hp.label Memcmp.label_1_at)) hd0 hrsp0 hsav0 (by simpa using hc)
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc1 : st0.pc = Host.addrOf (k + Memcmp.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memcmp.entryOffset, Memcmp.b0, Memcmp.b1Offset])
    have hnwS := stk8_noWrap hstk
    let env1 := Env.ofMachine st0.data [(stackBelow m 8, 16)]
    have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
      show (st0.data.dmem.get? _).isSome = true; rw [hd0]; exact hstk.2.2 i hi, hnwS⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm1 : Match env1 sPush8 st0.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨show st0.data.regs.get64 .rsp = stackBelow m 8 + BitVec.ofInt 64 8 by
        rw [hrsp0]; exact (stk8_add8 m).symm, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of Memcmp.b1_in_code (by simp [Memcmp.b1]) hp) cmp_e1 hwf1
      nofun hpc1 hm1 fun st1 hm1' hpc1' => ?_
    have hb1 : env1.regions[0]? = some (stackBelow m 8, 16) := rfl
    have hsame1 : SameOutside m.dmem st1.data.dmem (InRange (stackBelow m 8) 8) := fun p hp' => by
      rw [← hd0]
      exact hm1'.get?_mem0 hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        cases hw with
        | head => rw [hb1] at hb; cases hb; dsimp only at h1 h2; apply hp'
                  rw [inRange_iff (by unfold NoWrap at hnwS; omega)]; omega
        | tail _ hw => cases hw
    have hrdi1 := (keep hm1 hm1' .rdi rfl rfl).trans hrdi0
    have hrsi1 := (keep hm1 hm1' .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep hm1 hm1' .rdx rfl rfl).trans hrdx0
    have hrsp1 : st1.data.regs.get64 .rsp = stackBelow m 8 := (hm1'.regs .rsp _ rfl).trans (BitVec.add_zero _)
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = 0 := by rw [hm1'.regs .rcx _ rfl]; rfl
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved hm1 hm1' hwf1 rfl (by decide))
    have hpc2 : st1.pc = Host.addrOf (k + Memcmp.b2Offset) := by
      rw [hpc1', Nat.add_assoc, Memcmp.b1_next]
    exact Sym.loop (fun μ st => ∃ i, μ = (EthXmss.Model.X64.reg m .rdx).toNat - i ∧ Inv m k i st)
      (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (loop_step hp hpre hI) fun st' h =>
        h.imp_right fun h' => ⟨(EthXmss.Model.X64.reg m .rdx).toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, h'⟩)
      ⟨0, rfl, ⟨hpc2, hpos, hrdi1, hrsi1, hrdx1, hrcx1, hrsp1, hsame1, hsav1, fun _ hj => absurd hj (by omega)⟩⟩

end MemcmpProof

/-! ## `memcpy` -/

namespace MemcpyProof

variable [Host] {k : Nat}

private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ XmssMemcpyPost m st.data

private theorem finish (hp : Placed Memcpy.code k) {m : MachineData} (hpre : XmssMemcpyPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memcpy.b4Offset))
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi)
    (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hcop : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (EthXmss.Model.X64.reg m .rdx).toNat))
    (hsame : SameOutside m.dmem st.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat p ∨ InRange (stackBelow m 8) 8 p)) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -, -, hnd, -, -, hapD, -⟩ := id hpre
  have hnwS := stk8_noWrap hstk
  have hsbN : (stackBelow m 8).toNat = (rspOf m).toNat - 8 := sub_toNat hstk.1
  have hstk0 : StackOk m 0 := ⟨by omega, hstk.2.1, fun i hi => by
    have := hstk.2.2 (8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + i) = rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i by
      rw [BitVec.sub_zero, ← addr_add, BitVec.sub_add_cancel]] at this⟩
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame; rintro (h1 | h2)
    · unfold NoWrap at hnd; unfold Apart at hapD
      rw [inRange_iff hnd, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)] at h1; omega
    · rw [inRange_iff (by unfold NoWrap at hnwS; omega),
        toNat_add_ofNat _ _ (by have := hstk.2.1; omega), hsbN] at h2; have := hstk.1; omega
  refine Eventually.mono (ret_then (infix_of Memcpy.b4_in_code (by simp [Memcpy.b4]) hp) cpy_e4
    rfl rfl rfl (by decide) hpc hstk0 hrsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h4.trans hrax, by rw [h3]; exact hcop, fun p hp' => by rw [h3]; exact hsame p hp', hsav.trans h5⟩

private structure Inv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memcpy.b2Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : st.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdx
  rcx : (st.data.regs.get64 .rcx).toNat = i
  rsp : st.data.regs.get64 .rsp = stackBelow m 8
  saved : Saved m st.data
  copied : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) i)
  same : SameOutside m.dmem st.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) i p ∨ InRange (stackBelow m 8) 8 p)

private theorem loop_step (hp : Placed Memcpy.code k) {m : MachineData} (hpre : XmssMemcpyPre m)
    {i : Nat} {st : MachineState} (hI : Inv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ Inv m k (i + 1) st') st := by
  obtain ⟨hstk, hmd, hms, hnd, hns, hap, hapD, hapS⟩ := id hpre
  unfold NoWrap at hnd hns; unfold Apart at hap hapD hapS
  have hnwS := stk8_noWrap hstk
  have hlt := hI.lt
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hsi : (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rsi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hsrc : st.data.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i) =
      m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i) := by
    apply hI.same; rintro (h1 | h2)
    · rw [inRange_iff (by omega), hsi] at h1; omega
    · rw [inRange_iff (by unfold NoWrap at hnwS; omega), hsi] at h2; omega
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 1), (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i, 1)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun j hj => ?_, ?_⟩, ⟨fun j hj => ?_, ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    · rw [Env.ofMachine_mem0, addr_add]; exact hI.saved.2 _ (hmd _ (by omega))
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · rw [Env.ofMachine_mem0, addr_add]; exact hI.saved.2 _ (hms _ (by omega))
    · show (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64; omega
    · show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat ∨
           (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i).toNat + 1 ≤ (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat
      omega
  have hm : Match env sCpyLoop st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rax, ofNat_toNat_eq hI.rcx],
     by simp [eval_ix, hI.rsi, ofNat_toNat_eq hI.rcx], trivial⟩
  refine exec_at (infix_of Memcpy.b2_in_code (by simp [Memcpy.b2]) hp) cpy_e2 hwf nofun hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrdx := (keep hm hm' .rdx rfl rfl).trans hI.rdx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrcx : (st'.data.regs.get64 .rcx).toNat = i + 1 := by
    rw [hm'.regs .rcx _ rfl]; exact toNat_add_lit' hI.rcx (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) =
      some ((m.dmem.get? (EthXmss.Model.X64.reg m .rsi + BitVec.ofNat 64 i)).getD 0) := by
    have h := hm'.bytesAt_write (r := 0) (o := 0) (n := 1) (b := EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)
      (sz := 1) rfl (by omega) (fun _ hj => findWrite_head hj) 0 (by simp)
    simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
    rw [h]; congr 1
    show byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 0 1))) 0 = _
    rw [byteOf_movzb, byteOf_load (by decide) (by decide), Env.base_ofMachine _ _ _ _ rfl,
      Env.ofMachine_mem0, Nat.zero_add, BitVec.add_zero, hsrc]
  have hout : ∀ a : BitVec 64, a ≠ EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ => by
      cases hw' with
      | head =>
        cases hb; dsimp only at h1 h2; apply ha
        apply BitVec.eq_of_toNat_eq; rw [hdi]; omega
      | tail _ hw' => cases hw'
  have hcop' : BytesAt st'.data.dmem (EthXmss.Model.X64.reg m .rdi) (bytesOf m.dmem (EthXmss.Model.X64.reg m .rsi) (i + 1)) := by
    intro j hj
    simp only [EthXmss.Model.X64.bytesOf, List.length_map, List.length_range] at hj
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
    by_cases hji : j < i
    · rw [hout _ (fun heq => by
        have := congrArg BitVec.toNat heq; rw [toNat_add_ofNat _ _ (by omega), hdi] at this; omega)]
      simpa [EthXmss.Model.X64.bytesOf] using hI.copied j (by simp [EthXmss.Model.X64.bytesOf, hji])
    · rw [show j = i by omega]; exact hw
  have hsame' : SameOutside m.dmem st'.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) (i + 1) p ∨ InRange (stackBelow m 8) 8 p) := by
    intro p hp'
    rw [hout p (fun heq => hp' (.inl (by rw [heq, inRange_iff (by omega), hdi]; omega)))]
    exact hI.same p (fun h => h.elim (fun h1 => hp' (.inl (by
      rw [inRange_iff (by omega)] at h1 ⊢; omega))) (fun h2 => hp' (.inr h2)))
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat = i + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hI.rdx]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [toNat_add_lit' hI.rcx (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [toNat_add_lit' hI.rcx (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : i + 1 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memcpy.label_2_at), hlt', hrax, hrsi, hrdx, hrcx, hrsp, hsav, hcop', hsame'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq : i + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    rw [heq] at hcop' hsame'
    have hpc3 : st'.pc = Host.addrOf (k + Memcpy.b3Offset) := by
      rw [hpc', Nat.add_assoc, Memcpy.b2_next]
    refine exec_at (infix_of Memcpy.b3_in_code (by simp [Memcpy.b3]) hp) cpy_e3 (Env.wf_nil _)
      nofun hpc3 (match_nil _) fun st3 hm3 hpc3' => ?_
    have hd3 : st3.data.dmem = st'.data.dmem := hm3.dmem_eq (Env.wf_nil _) (by decide)
    have hrax3 := (keep (match_nil _) hm3 .rax rfl rfl).trans hrax
    have hrsp3 : st3.data.regs.get64 .rsp = rspOf m := by
      have h := hm3.regs .rsp _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hrsp] at h
      rw [h, BitVec.add_comm]; exact stk8_add8 m
    have hsav3 : Saved m st3.data := hsav.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide))
    have hpc4 : st3.pc = Host.addrOf (k + Memcpy.b4Offset) := by
      rw [hpc3', Nat.add_assoc, Memcpy.b3_next]
    exact Eventually.mono (finish hp hpre hpc4 hrax3 hrsp3 hsav3
      (by rw [hd3]; exact hcop') (fun p hp' => by rw [hd3]; exact hsame' p hp')) fun _ h => Or.inl h

theorem memcpy_spec (hp : Placed Memcpy.code k) :
    Spec (label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost := by
  intro m hpre
  obtain ⟨hstk, -⟩ := id hpre
  rw [hp.label Memcpy.entry_at]
  refine exec_then (infix_of Memcpy.b0_in_code (by simp [Memcpy.b0]) hp) cpy_e0 (Env.wf_nil m)
    nofun (match_nil m) fun st0 hm0 hpc0 => ?_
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
    exact finish hp hpre (hpc0.trans (hp.label Memcpy.label_4_at)) hrax0 hrsp0 hsav0
      (by rw [h0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc1 : st0.pc = Host.addrOf (k + Memcpy.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memcpy.entryOffset, Memcpy.b0, Memcpy.b1Offset])
    have hnwS := stk8_noWrap hstk
    let env1 := Env.ofMachine st0.data [(stackBelow m 8, 16)]
    have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
      show (st0.data.dmem.get? _).isSome = true; rw [hd0]; exact hstk.2.2 i hi, hnwS⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm1 : Match env1 sPush8 st0.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨show st0.data.regs.get64 .rsp = stackBelow m 8 + BitVec.ofInt 64 8 by
        rw [hrsp0]; exact (stk8_add8 m).symm, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of Memcpy.b1_in_code (by simp [Memcpy.b1]) hp) cpy_e1 hwf1
      nofun hpc1 hm1 fun st1 hm1' hpc1' => ?_
    have hb1 : env1.regions[0]? = some (stackBelow m 8, 16) := rfl
    have hsame1 : SameOutside m.dmem st1.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) 0 p ∨ InRange (stackBelow m 8) 8 p) := fun p hp' => by
      rw [← hd0]
      exact hm1'.get?_mem0 hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        cases hw with
        | head => rw [hb1] at hb; cases hb; dsimp only at h1 h2; apply hp'
                  right; rw [inRange_iff (by unfold NoWrap at hnwS; omega)]; omega
        | tail _ hw => cases hw
    have hrax1 := (keep hm1 hm1' .rax rfl rfl).trans hrax0
    have hrsi1 := (keep hm1 hm1' .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep hm1 hm1' .rdx rfl rfl).trans hrdx0
    have hrsp1 : st1.data.regs.get64 .rsp = stackBelow m 8 := (hm1'.regs .rsp _ rfl).trans (BitVec.add_zero _)
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = 0 := by rw [hm1'.regs .rcx _ rfl]; rfl
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved hm1 hm1' hwf1 rfl (by decide))
    have hpc2 : st1.pc = Host.addrOf (k + Memcpy.b2Offset) := by
      rw [hpc1', Nat.add_assoc, Memcpy.b1_next]
    exact Sym.loop (fun μ st => ∃ i, μ = (EthXmss.Model.X64.reg m .rdx).toNat - i ∧ Inv m k i st)
      (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (loop_step hp hpre hI) fun st' h =>
        h.imp_right fun h' => ⟨(EthXmss.Model.X64.reg m .rdx).toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, h'⟩)
      ⟨0, rfl, ⟨hpc2, hpos, hrax1, hrsi1, hrdx1, hrcx1, hrsp1, hsav1, bytesAt_nil _ _, hsame1⟩⟩

end MemcpyProof

/-! ## `memset` -/

namespace MemsetProof

variable [Host] {k : Nat}

private abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ XmssMemsetPost m st.data

private theorem finish (hp : Placed Memset.code k) {m : MachineData} (hpre : XmssMemsetPre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + Memset.b4Offset))
    (hrax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi)
    (hrsp : st.data.regs.get64 .rsp = rspOf m)
    (hsav : Saved m st.data)
    (hfil : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (List.replicate (EthXmss.Model.X64.reg m .rdx).toNat (UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat)))
    (hsame : SameOutside m.dmem st.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) (EthXmss.Model.X64.reg m .rdx).toNat p ∨ InRange (stackBelow m 8) 8 p)) :
    Eventually (step1 Host.exe) (Post m) st := by
  obtain ⟨hstk, -, hnd, hapD⟩ := id hpre
  have hnwS := stk8_noWrap hstk
  have hsbN : (stackBelow m 8).toNat = (rspOf m).toNat - 8 := sub_toNat hstk.1
  have hstk0 : StackOk m 0 := ⟨by omega, hstk.2.1, fun i hi => by
    have := hstk.2.2 (8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 + i) = rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i by
      rw [BitVec.sub_zero, ← addr_add, BitVec.sub_add_cancel]] at this⟩
  have hslot : ∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    apply hsame; rintro (h1 | h2)
    · unfold NoWrap at hnd; unfold Apart at hapD
      rw [inRange_iff hnd, toNat_add_ofNat _ _ (by have := hstk.2.1; omega)] at h1; omega
    · rw [inRange_iff (by unfold NoWrap at hnwS; omega),
        toNat_add_ofNat _ _ (by have := hstk.2.1; omega), hsbN] at h2; have := hstk.1; omega
  refine Eventually.mono (ret_then (infix_of Memset.b4_in_code (by simp [Memset.b4]) hp) set_e4
    rfl rfl rfl (by decide) hpc hstk0 hrsp hslot) fun st' ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, h4.trans hrax, by rw [h3]; exact hfil, fun p hp' => by rw [h3]; exact hsame p hp', hsav.trans h5⟩

private structure Inv (m : MachineData) (k i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Memset.b2Offset)
  lt : i < (EthXmss.Model.X64.reg m .rdx).toNat
  rax : st.data.regs.get64 .rax = EthXmss.Model.X64.reg m .rdi
  rsi : st.data.regs.get64 .rsi = EthXmss.Model.X64.reg m .rsi
  rdx : st.data.regs.get64 .rdx = EthXmss.Model.X64.reg m .rdx
  rcx : (st.data.regs.get64 .rcx).toNat = i
  rsp : st.data.regs.get64 .rsp = stackBelow m 8
  saved : Saved m st.data
  filled : BytesAt st.data.dmem (EthXmss.Model.X64.reg m .rdi) (List.replicate i (UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat))
  same : SameOutside m.dmem st.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) i p ∨ InRange (stackBelow m 8) 8 p)

private theorem loop_step (hp : Placed Memset.code k) {m : MachineData} (hpre : XmssMemsetPre m)
    {i : Nat} {st : MachineState} (hI : Inv m k i st) :
    Eventually (step1 Host.exe) (fun st' => Post m st' ∨ Inv m k (i + 1) st') st := by
  obtain ⟨hstk, hmd, hnd, -⟩ := id hpre
  unfold NoWrap at hnd
  have hlt := hI.lt
  have hlen : (EthXmss.Model.X64.reg m .rdx).toNat < 2 ^ 64 := (EthXmss.Model.X64.reg m .rdx).isLt
  have hdi : (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat = (EthXmss.Model.X64.reg m .rdi).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  let env := Env.ofMachine st.data [(EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i, 1)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun j hj => by
    rw [Env.ofMachine_mem0, addr_add]; exact hI.saved.2 _ (hmd _ (by omega)),
    show (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i).toNat + 1 ≤ 2 ^ 64 by omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sSetLoop st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [eval_ix, hI.rax, ofNat_toNat_eq hI.rcx], trivial⟩
  refine exec_at (infix_of Memset.b2_in_code (by simp [Memset.b2]) hp) set_e2 hwf nofun hI.pc hm
    fun st' hm' hpc' => ?_
  have hrax := (keep hm hm' .rax rfl rfl).trans hI.rax
  have hrsi := (keep hm hm' .rsi rfl rfl).trans hI.rsi
  have hrdx := (keep hm hm' .rdx rfl rfl).trans hI.rdx
  have hrsp := (keep hm hm' .rsp rfl rfl).trans hI.rsp
  have hrcx : (st'.data.regs.get64 .rcx).toNat = i + 1 := by
    rw [hm'.regs .rcx _ rfl]; exact toNat_add_lit' hI.rcx (by omega)
  have hsav : Saved m st'.data := hI.saved.trans (Match.saved hm hm' hwf rfl (by decide))
  have hw : st'.data.dmem.get? (EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i) =
      some (UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat) := by
    have h := hm'.bytesAt_write (r := 0) (o := 0) (n := 1) (b := EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i)
      (sz := 1) rfl (by omega) (fun _ hj => findWrite_head hj) 0 (by simp)
    simp only [List.getElem_map, List.getElem_range, BitVec.add_zero] at h
    rw [h]; congr 1
    show byteOf (UnOp.apply .trunc .W8 (st.data.regs.get64 .rsi)) 0 = _
    rw [hI.rsi, byteOf_sil]
  have hout : ∀ a : BitVec 64, a ≠ EthXmss.Model.X64.reg m .rdi + BitVec.ofNat 64 i →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
    hm'.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ => by
      cases hw' with
      | head =>
        cases hb; dsimp only at h1 h2; apply ha
        apply BitVec.eq_of_toNat_eq; rw [hdi]; omega
      | tail _ hw' => cases hw'
  have hfil' : BytesAt st'.data.dmem (EthXmss.Model.X64.reg m .rdi) (List.replicate (i + 1) (UInt8.ofNat (EthXmss.Model.X64.reg m .rsi).toNat)) := by
    intro j hj
    simp only [List.length_replicate] at hj
    simp only [List.getElem_replicate]
    by_cases hji : j < i
    · rw [hout _ (fun heq => by
        have := congrArg BitVec.toNat heq; rw [toNat_add_ofNat _ _ (by omega), hdi] at this; omega)]
      have hfill := hI.filled j (by simp [hji])
      simpa [List.getElem_replicate] using hfill
    · rw [show j = i by omega]; exact hw
  have hsame' : SameOutside m.dmem st'.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) (i + 1) p ∨ InRange (stackBelow m 8) 8 p) := by
    intro p hp'
    rw [hout p (fun heq => hp' (.inl (by rw [heq, inRange_iff (by omega), hdi]; omega)))]
    exact hI.same p (fun h => h.elim (fun h1 => hp' (.inl (by
      rw [inRange_iff (by omega)] at h1 ⊢; omega))) (fun h2 => hp' (.inr h2)))
  have hce : (SBool.not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.reg .rcx) (.lit 1)))).eval env =
      !decide ((EthXmss.Model.X64.reg m .rdx).toNat = i + 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hI.rdx]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [toNat_add_lit' hI.rcx (by omega)] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [toNat_add_lit' hI.rcx (by omega)]; exact h
  simp only [PcOk] at hpc'
  split at hpc'
  · rename_i hc
    rw [hce] at hc
    have hlt' : i + 1 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    exact .done _ (Or.inr ⟨hpc'.trans (hp.label Memset.label_2_at), hlt', hrax, hrsi, hrdx, hrcx, hrsp, hsav, hfil', hsame'⟩)
  · rename_i hc
    rw [hce] at hc
    have heq : i + 1 = (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    rw [heq] at hfil' hsame'
    have hpc3 : st'.pc = Host.addrOf (k + Memset.b3Offset) := by
      rw [hpc', Nat.add_assoc, Memset.b2_next]
    refine exec_at (infix_of Memset.b3_in_code (by simp [Memset.b3]) hp) set_e3 (Env.wf_nil _)
      nofun hpc3 (match_nil _) fun st3 hm3 hpc3' => ?_
    have hd3 : st3.data.dmem = st'.data.dmem := hm3.dmem_eq (Env.wf_nil _) (by decide)
    have hrax3 := (keep (match_nil _) hm3 .rax rfl rfl).trans hrax
    have hrsp3 : st3.data.regs.get64 .rsp = rspOf m := by
      have h := hm3.regs .rsp _ rfl
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hrsp] at h
      rw [h, BitVec.add_comm]; exact stk8_add8 m
    have hsav3 : Saved m st3.data := hsav.trans (Match.saved (match_nil _) hm3 (Env.wf_nil _) rfl (by decide))
    have hpc4 : st3.pc = Host.addrOf (k + Memset.b4Offset) := by
      rw [hpc3', Nat.add_assoc, Memset.b3_next]
    exact Eventually.mono (finish hp hpre hpc4 hrax3 hrsp3 hsav3
      (by rw [hd3]; exact hfil') (fun p hp' => by rw [hd3]; exact hsame' p hp')) fun _ h => Or.inl h

theorem memset_spec (hp : Placed Memset.code k) :
    Spec (label Memset.entryLabel) XmssMemsetPre XmssMemsetPost := by
  intro m hpre
  obtain ⟨hstk, -⟩ := id hpre
  rw [hp.label Memset.entry_at]
  refine exec_then (infix_of Memset.b0_in_code (by simp [Memset.b0]) hp) set_e0 (Env.wf_nil m)
    nofun (match_nil m) fun st0 hm0 hpc0 => ?_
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
    exact finish hp hpre (hpc0.trans (hp.label Memset.label_4_at)) hrax0 hrsp0 hsav0
      (by rw [h0]; exact bytesAt_nil _ _) (sameOutside_of_eq hd0 _)
  · rename_i hc
    rw [hz] at hc
    have hpos : 0 < (EthXmss.Model.X64.reg m .rdx).toNat := by simp at hc; omega
    have hpc1 : st0.pc = Host.addrOf (k + Memset.b1Offset) := by
      rw [hpc0, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Memset.entryOffset, Memset.b0, Memset.b1Offset])
    have hnwS := stk8_noWrap hstk
    let env1 := Env.ofMachine st0.data [(stackBelow m 8, 16)]
    have hwf1 : env1.WF := Env.wf_of ⟨⟨fun i hi => by
      show (st0.data.dmem.get? _).isSome = true; rw [hd0]; exact hstk.2.2 i hi, hnwS⟩, trivial⟩
      (List.pairwise_singleton _ _)
    have hm1 : Match env1 sPush8 st0.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨show st0.data.regs.get64 .rsp = stackBelow m 8 + BitVec.ofInt 64 8 by
        rw [hrsp0]; exact (stk8_add8 m).symm, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of Memset.b1_in_code (by simp [Memset.b1]) hp) set_e1 hwf1
      nofun hpc1 hm1 fun st1 hm1' hpc1' => ?_
    have hb1 : env1.regions[0]? = some (stackBelow m 8, 16) := rfl
    have hsame1 : SameOutside m.dmem st1.data.dmem (fun p => InRange (EthXmss.Model.X64.reg m .rdi) 0 p ∨ InRange (stackBelow m 8) 8 p) := fun p hp' => by
      rw [← hd0]
      exact hm1'.get?_mem0 hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        cases hw with
        | head => rw [hb1] at hb; cases hb; dsimp only at h1 h2; apply hp'
                  right; rw [inRange_iff (by unfold NoWrap at hnwS; omega)]; omega
        | tail _ hw => cases hw
    have hrax1 := (keep hm1 hm1' .rax rfl rfl).trans hrax0
    have hrsi1 := (keep hm1 hm1' .rsi rfl rfl).trans hrsi0
    have hrdx1 := (keep hm1 hm1' .rdx rfl rfl).trans hrdx0
    have hrsp1 : st1.data.regs.get64 .rsp = stackBelow m 8 := (hm1'.regs .rsp _ rfl).trans (BitVec.add_zero _)
    have hrcx1 : (st1.data.regs.get64 .rcx).toNat = 0 := by rw [hm1'.regs .rcx _ rfl]; rfl
    have hsav1 : Saved m st1.data := hsav0.trans (Match.saved hm1 hm1' hwf1 rfl (by decide))
    have hpc2 : st1.pc = Host.addrOf (k + Memset.b2Offset) := by
      rw [hpc1', Nat.add_assoc, Memset.b1_next]
    exact Sym.loop (fun μ st => ∃ i, μ = (EthXmss.Model.X64.reg m .rdx).toNat - i ∧ Inv m k i st)
      (fun _ _ ⟨i, _, hI⟩ => Eventually.mono (loop_step hp hpre hI) fun st' h =>
        h.imp_right fun h' => ⟨(EthXmss.Model.X64.reg m .rdx).toNat - (i + 1), by have := hI.lt; omega, i + 1, rfl, h'⟩)
      ⟨0, rfl, ⟨hpc2, hpos, hrax1, hrsi1, hrdx1, hrcx1, hrsp1, hsav1, bytesAt_nil _ _, hsame1⟩⟩

end MemsetProof

theorem memcmp_spec [Host] {k : Nat} (hp : Placed Memcmp.code k) :
    Spec (label Memcmp.entryLabel) MemcmpPre MemcmpPost := MemcmpProof.memcmp_spec hp

theorem memcpy_spec [Host] {k : Nat} (hp : Placed Memcpy.code k) :
    Spec (label Memcpy.entryLabel) XmssMemcpyPre XmssMemcpyPost := MemcpyProof.memcpy_spec hp

theorem memset_spec [Host] {k : Nat} (hp : Placed Memset.code k) :
    Spec (label Memset.entryLabel) XmssMemsetPre XmssMemsetPost := MemsetProof.memset_spec hp

end

end EthXmss.Proofs.X64.Mem

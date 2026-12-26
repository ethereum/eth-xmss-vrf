module

public import EthXmss.Proofs.X64.XmssVerifyBlocks
public import EthXmss.Proofs.X64.VerifyBytes.Spec
public import EthXmss.Statements.X64
public import EthXmss.Proofs.Elf.X64.Restrict
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Verified x86-64 `xmss_verify` for leanXMSS

Proves all four host-polymorphic theorems for the single C-ABI entry point `xmss_verify`:
- `verify_invalid`: invalid pointer/length rejection (`2..7`), confined to the 8-byte return address at RSP.
- `verify_valid_correct` & `verify_valid_confined`: valid-argument functional correctness (`0` iff
  `LeanXmss.verify` accepts, else `1`), write framing to the 3,584-byte stack frame, read/write
  confinement, and System V ABI + `zmms` + `df` preservation.
-/

namespace EthXmss.Proofs.X64.XmssVerify

open EthXmss.Model EthXmss.Model.Xmss EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthXmss.Asm.X64.Xmss EthXmss.Proofs.X64.Mem EthXmss.Proofs.X64.KeccakF
open EthXmss.Proofs.X64.Update EthXmss.Proofs.X64.Finalize EthXmss.Proofs.X64.Hash
open EthXmss.Proofs.X64.VerifyBytes EthXmss.Proofs.Common
open XmssAsm.Statement XmssAsm.Statement.X64

public section

private theorem eval_test_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0#64 = decide (x = 0#64) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem eval_cmp_ne (x c : BitVec 64) :
    (!CmpOp.apply .eq .W64 x c) = decide (x ≠ c) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) = byteOf x i := by
  rw [byteOf_mod]; exact wordBytes_getElem x hi

private theorem env_load_ret {env : Env} {off : Nat} {retAddr : Int64}
    (hget : ∀ i < 8, env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i)) = some (byteOf retAddr.toBitVec i)) :
    env.load 0 off 8 = retAddr.toBitVec := by
  unfold Env.load
  have hmap : (List.range 8).map (fun i => (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i))).getD 0) =
      (List.range 8).map (fun i => byteOf retAddr.toBitVec i) :=
    List.map_congr_left fun i hi => by rw [List.mem_range] at hi; rw [hget i hi]; rfl
  rw [hmap]
  have hof := ofBytes_byteOf retAddr.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at hof
  rw [hof]; simp

private theorem roundConstsBytes_eq : roundConstsBytes = rcBytes := by
  have : roundConstsBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC := by
    decide +kernel
  exact this

private theorem ret_at_block [Host] {k blkOff code : Nat} (hp : Placed XmssVerify.code k)
    {blk : List Directive} {S' : SState}
    (hInfix : blk.IsInfixAt XmssVerify.code blkOff) (hne : blk ≠ [])
    (hExec : exec blk sRetOnly = some (S', .ret (.load 0 0 8)))
    (hRsp : S'.reg .rsp = some (.ptr 0 8))
    (hMem : S'.mem = [])
    (hCal : ∀ r, calleeSaved r = true → S'.reg r = some (.reg r))
    {s m : MachineData} {retAddr : Int64}
    (hRax : ∀ (env : Env) (st' : MachineData), Match env sRetOnly m → Match env S' st' →
      st'.regs.get64 .rax = BitVec.ofNat 64 code)
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 code ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + blkOff)⟩ := by
  let env := Env.ofMachine m [(rspOf s, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by
    show (m.dmem.get? (rspOf s + BitVec.ofNat 64 i)).isSome = true
    rw [hdmem, hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])]; rfl, hsp8⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sRetOnly m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of hInfix hne hp) hExec hwf nofun rfl hm fun st' hm' hpc' => .done _ ?_
  have hret : env.load 0 0 8 = retAddr.toBitVec := env_load_ret fun i hi => by
    show m.dmem.get? (rspOf s + BitVec.ofNat 64 (0 + i)) = some (byteOf retAddr.toBitVec i)
    rw [Nat.zero_add, hdmem, ← wordBytes_getElem_eq_byteOf retAddr.toBitVec hi]
    exact hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
  have hd' : st'.data.dmem = s.dmem := (hm'.dmem_eq hwf hMem).trans hdmem
  refine ⟨?_, ?_, hRax env st'.data hm hm', hd', ?_, fun _ h => by rw [hd']; exact h⟩
  · simp only [PcOk] at hpc'; rw [hpc']; sym_simp; rw [hret, Int64.ofBitVec_toBitVec]
  · exact (hm'.regs .rsp _ hRsp).trans rfl
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (keep hm hm' _ rfl (hCal _ hr)).trans (hcal _ hr)

private theorem ret_at_b12 [Host] {k : Nat} (hp : Placed XmssVerify.code k)
    {s : MachineData} {retAddr : Int64} {code : Nat}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem)
    (hrsp : rspOf m = rspOf s) (hrax : m.regs.get64 .rax = BitVec.ofNat 64 code)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 code ∧
        finalState.data.dmem = s.dmem ∧ Saved s finalState.data)
      ⟨m, Host.addrOf (k + XmssVerify.b12Offset)⟩ :=
  ret_at_block hp XmssVerify.b12_in_code (by decide) xv_b12 rfl rfl
    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide))
    (fun _ _ hm hm' => (keep hm hm' .rax rfl rfl).trans hrax)
    hsp8 hRet hdmem hrsp hcal

private theorem ret_at_b11 [Host] {k : Nat} (hp : Placed XmssVerify.code k)
    {s : MachineData} {retAddr : Int64}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = 2#64 ∧
        finalState.data.dmem = s.dmem ∧ Saved s finalState.data)
      ⟨m, Host.addrOf (k + XmssVerify.b11Offset)⟩ := by
  refine exec_at (infix_of XmssVerify.b11_in_code (by decide) hp) xv_b11 (Env.wf_nil _) nofun rfl
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hdmem
  have hrsp1 : rspOf st1.data = rspOf s := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp
  have hrax1 : st1.data.regs.get64 .rax = 2#64 := hm1.regs .rax _ rfl
  have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (keep (match_nil _) hm1 _ rfl rfl).trans (hcal _ hr)
  have hpc1' : st1.pc = Host.addrOf (k + XmssVerify.b12Offset) := by
    simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc, XmssVerify.b11_next]
  have hst1 : st1 = ⟨st1.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st1; congr
  rw [hst1]; exact ret_at_b12 hp hsp8 hRet hd1 hrsp1 hrax1 hcal1

private theorem ret_at_b13 [Host] {k : Nat} (hp : Placed XmssVerify.code k)
    {s : MachineData} {retAddr : Int64}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = 4#64 ∧
        finalState.data.dmem = s.dmem ∧ Saved s finalState.data)
      ⟨m, Host.addrOf (k + XmssVerify.b13Offset)⟩ :=
  ret_at_block hp XmssVerify.b13_in_code (by decide) xv_b13 rfl rfl
    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide))
    (fun _ _ _ hm' => hm'.regs .rax _ rfl)
    hsp8 hRet hdmem hrsp hcal

private theorem ret_at_b14 [Host] {k : Nat} (hp : Placed XmssVerify.code k)
    {s : MachineData} {retAddr : Int64}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = 6#64 ∧
        finalState.data.dmem = s.dmem ∧ Saved s finalState.data)
      ⟨m, Host.addrOf (k + XmssVerify.b14Offset)⟩ :=
  ret_at_block hp XmssVerify.b14_in_code (by decide) xv_b14 rfl rfl
    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide))
    (fun _ _ _ hm' => hm'.regs .rax _ rfl)
    hsp8 hRet hdmem hrsp hcal

/-- Raw invalid-input execution (`b0..b8` → `b11..b14`), host-polymorphic. -/
private theorem invalid_raw [Host] {k : Nat} (hp : Placed XmssVerify.code k)
    (s : MachineData) (retAddr : Int64) (errCode : Nat)
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hErr : checkedErrorCode (reg s .rdi) (reg s .rsi) (reg s .rdx) (reg s .rcx) (reg s .r8) (reg s .r9) = some errCode) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = s.dmem ∧ Saved s finalState.data)
      ⟨s, Labels.label XmssVerify.entryLabel⟩ := by
  rw [hp.label XmssVerify.entry_at]
  -- Helper macro-like local step for non-rax-writing branch blocks (`b1,b2,b4,b5,b7,b8`).
  -- b0: movl $3, %eax; testq %rsi, %rsi; je .LXmssVerify_3
  refine exec_then (infix_of XmssVerify.b0_in_code (by decide) hp) xv_b0 (Env.wf_nil _) nofun
    (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = s.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hkeep0 : ∀ r : Reg64, r ≠ .rax → st0.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm0 _ rfl rfl
  have hrax0 : st0.data.regs.get64 .rax = 3#64 := hm0.regs .rax _ rfl
  have hcal0 : ∀ r, calleeSaved r = true → st0.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    hkeep0 r (by cases r <;> simp [calleeSaved] at hr ⊢)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0] at hpc0
  by_cases hrsi : s.regs.get64 .rsi = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi] at hErr; exact hErr.symm
    subst hcode; simp only [hrsi, decide_true, ↓reduceIte] at hpc0
    have hpc0' := hpc0.trans (hp.label XmssVerify.label_3_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st0; congr
    rw [hst]; exact ret_at_b12 hp hsp8 hRet hd0 (hkeep0 .rsp (by decide)) hrax0 hcal0
  · simp only [hrsi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
    -- b1: testq %rdi, %rdi; je .LXmssVerify_2
    refine exec_at (infix_of XmssVerify.b1_in_code (by decide) hp) xv_b1 (Env.wf_nil _) nofun
      (by rw [hpc0, Nat.add_assoc, show XmssVerify.entryOffset + XmssVerify.b0.length = XmssVerify.b1Offset by decide])
      (match_nil _) fun st1 hm1 hpc1 => ?_
    have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hkeep1 : ∀ r : Reg64, r ≠ .rax → st1.data.regs.get64 r = s.regs.get64 r := fun r hr =>
      (by cases r <;> exact keep (match_nil _) hm1 _ rfl rfl : st1.data.regs.get64 r = st0.data.regs.get64 r).trans (hkeep0 r hr)
    have hrax1 : st1.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax0
    have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = s.regs.get64 r := fun r hr =>
      hkeep1 r (by cases r <;> simp [calleeSaved] at hr ⊢)
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep0 .rdi (by decide), eval_test_eq0] at hpc1
    by_cases hrdi : s.regs.get64 .rdi = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi] at hErr; exact hErr.symm
      subst hcode; simp only [hrdi, decide_true, ↓reduceIte] at hpc1
      have hpc1' := hpc1.trans (hp.label XmssVerify.label_2_at)
      have hst : st1 = ⟨st1.data, Host.addrOf (k + XmssVerify.b11Offset)⟩ := by cases st1; congr
      rw [hst]; exact ret_at_b11 hp hsp8 hRet hd1 (hkeep1 .rsp (by decide)) hcal1
    · simp only [hrdi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
      -- b2: cmpq $40, %rsi; jne .LXmssVerify_3
      refine exec_at (infix_of XmssVerify.b2_in_code (by decide) hp) xv_b2 (Env.wf_nil _) nofun
        (by rw [hpc1, Nat.add_assoc, XmssVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
      have hd2 : st2.data.dmem = s.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hkeep2 : ∀ r : Reg64, r ≠ .rax → st2.data.regs.get64 r = s.regs.get64 r := fun r hr =>
        (by cases r <;> exact keep (match_nil _) hm2 _ rfl rfl : st2.data.regs.get64 r = st1.data.regs.get64 r).trans (hkeep1 r hr)
      have hrax2 : st2.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm2 .rax rfl rfl).trans hrax1
      have hcal2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = s.regs.get64 r := fun r hr =>
        hkeep2 r (by cases r <;> simp [calleeSaved] at hr ⊢)
      simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep1 .rsi (by decide), eval_cmp_ne] at hpc2
      by_cases hpk40 : s.regs.get64 .rsi ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40] at hErr; exact hErr.symm
        subst hcode; simp only [decide_eq_true hpk40, ↓reduceIte] at hpc2
        have hpc2' := hpc2.trans (hp.label XmssVerify.label_3_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st2; congr
        rw [hst]; exact ret_at_b12 hp hsp8 hRet hd2 (hkeep2 .rsp (by decide)) hrax2 hcal2
      · simp only [hpk40, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
        -- b3: movl $5, %eax; testq %rcx, %rcx; je .LXmssVerify_3
        refine exec_at (infix_of XmssVerify.b3_in_code (by decide) hp) xv_b3 (Env.wf_nil _) nofun
          (by rw [hpc2, Nat.add_assoc, XmssVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
        have hd3 : st3.data.dmem = s.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
        have hkeep3 : ∀ r : Reg64, r ≠ .rax → st3.data.regs.get64 r = s.regs.get64 r := fun r hr =>
          (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm3 _ rfl rfl :
            st3.data.regs.get64 r = st2.data.regs.get64 r).trans (hkeep2 r hr)
        have hrax3 : st3.data.regs.get64 .rax = 5#64 := hm3.regs .rax _ rfl
        have hcal3 : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = s.regs.get64 r := fun r hr =>
          hkeep3 r (by cases r <;> simp [calleeSaved] at hr ⊢)
        simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep2 .rcx (by decide), eval_test_eq0] at hpc3
        by_cases hrcx : s.regs.get64 .rcx = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx] at hErr; exact hErr.symm
          subst hcode; simp only [hrcx, decide_true, ↓reduceIte] at hpc3
          have hpc3' := hpc3.trans (hp.label XmssVerify.label_3_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st3; congr
          rw [hst]; exact ret_at_b12 hp hsp8 hRet hd3 (hkeep3 .rsp (by decide)) hrax3 hcal3
        · simp only [hrcx, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
          -- b4: testq %rdx, %rdx; je .LXmssVerify_7
          refine exec_at (infix_of XmssVerify.b4_in_code (by decide) hp) xv_b4 (Env.wf_nil _) nofun
            (by rw [hpc3, Nat.add_assoc, XmssVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
          have hd4 : st4.data.dmem = s.dmem := (hm4.dmem_eq (Env.wf_nil _) (by decide)).trans hd3
          have hkeep4 : ∀ r : Reg64, r ≠ .rax → st4.data.regs.get64 r = s.regs.get64 r := fun r hr =>
            (by cases r <;> exact keep (match_nil _) hm4 _ rfl rfl : st4.data.regs.get64 r = st3.data.regs.get64 r).trans (hkeep3 r hr)
          have hrax4 : st4.data.regs.get64 .rax = 5#64 := (keep (match_nil _) hm4 .rax rfl rfl).trans hrax3
          have hcal4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = s.regs.get64 r := fun r hr =>
            hkeep4 r (by cases r <;> simp [calleeSaved] at hr ⊢)
          simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep3 .rdx (by decide), eval_test_eq0] at hpc4
          by_cases hrdx : s.regs.get64 .rdx = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx] at hErr; exact hErr.symm
            subst hcode; simp only [hrdx, decide_true, ↓reduceIte] at hpc4
            have hpc4' := hpc4.trans (hp.label XmssVerify.label_7_at)
            have hst : st4 = ⟨st4.data, Host.addrOf (k + XmssVerify.b13Offset)⟩ := by cases st4; congr
            rw [hst]; exact ret_at_b13 hp hsp8 hRet hd4 (hkeep4 .rsp (by decide)) hcal4
          · simp only [hrdx, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
            -- b5: cmpq $40, %rcx; jne .LXmssVerify_3
            refine exec_at (infix_of XmssVerify.b5_in_code (by decide) hp) xv_b5 (Env.wf_nil _) nofun
              (by rw [hpc4, Nat.add_assoc, XmssVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
            have hd5 : st5.data.dmem = s.dmem := (hm5.dmem_eq (Env.wf_nil _) (by decide)).trans hd4
            have hkeep5 : ∀ r : Reg64, r ≠ .rax → st5.data.regs.get64 r = s.regs.get64 r := fun r hr =>
              (by cases r <;> exact keep (match_nil _) hm5 _ rfl rfl : st5.data.regs.get64 r = st4.data.regs.get64 r).trans (hkeep4 r hr)
            have hrax5 : st5.data.regs.get64 .rax = 5#64 := (keep (match_nil _) hm5 .rax rfl rfl).trans hrax4
            have hcal5 : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = s.regs.get64 r := fun r hr =>
              hkeep5 r (by cases r <;> simp [calleeSaved] at hr ⊢)
            simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep4 .rcx (by decide), eval_cmp_ne] at hpc5
            by_cases hmsg40 : s.regs.get64 .rcx ≠ 40#64
            · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx, hmsg40] at hErr; exact hErr.symm
              subst hcode; simp only [decide_eq_true hmsg40, ↓reduceIte] at hpc5
              have hpc5' := hpc5.trans (hp.label XmssVerify.label_3_at)
              have hst : st5 = ⟨st5.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st5; congr
              rw [hst]; exact ret_at_b12 hp hsp8 hRet hd5 (hkeep5 .rsp (by decide)) hrax5 hcal5
            · simp only [hmsg40, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc5
              -- b6: movl $7, %eax; testq %r9, %r9; je .LXmssVerify_3
              refine exec_at (infix_of XmssVerify.b6_in_code (by decide) hp) xv_b6 (Env.wf_nil _) nofun
                (by rw [hpc5, Nat.add_assoc, XmssVerify.b5_next]) (match_nil _) fun st6 hm6 hpc6 => ?_
              have hd6 : st6.data.dmem = s.dmem := (hm6.dmem_eq (Env.wf_nil _) (by decide)).trans hd5
              have hkeep6 : ∀ r : Reg64, r ≠ .rax → st6.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm6 _ rfl rfl :
                  st6.data.regs.get64 r = st5.data.regs.get64 r).trans (hkeep5 r hr)
              have hrax6 : st6.data.regs.get64 .rax = 7#64 := hm6.regs .rax _ rfl
              have hcal6 : ∀ r, calleeSaved r = true → st6.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                hkeep6 r (by cases r <;> simp [calleeSaved] at hr ⊢)
              simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep5 .r9 (by decide), eval_test_eq0] at hpc6
              by_cases hr9 : s.regs.get64 .r9 = 0#64
              · have hcode : errCode = 7 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx, hmsg40, hr9] at hErr; exact hErr.symm
                subst hcode; simp only [hr9, decide_true, ↓reduceIte] at hpc6
                have hpc6' := hpc6.trans (hp.label XmssVerify.label_3_at)
                have hst : st6 = ⟨st6.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st6; congr
                rw [hst]; exact ret_at_b12 hp hsp8 hRet hd6 (hkeep6 .rsp (by decide)) hrax6 hcal6
              · simp only [hr9, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
                -- b7: testq %r8, %r8; je .LXmssVerify_11
                refine exec_at (infix_of XmssVerify.b7_in_code (by decide) hp) xv_b7 (Env.wf_nil _) nofun
                  (by rw [hpc6, Nat.add_assoc, XmssVerify.b6_next]) (match_nil _) fun st7 hm7 hpc7 => ?_
                have hd7 : st7.data.dmem = s.dmem := (hm7.dmem_eq (Env.wf_nil _) (by decide)).trans hd6
                have hkeep7 : ∀ r : Reg64, r ≠ .rax → st7.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                  (by cases r <;> exact keep (match_nil _) hm7 _ rfl rfl : st7.data.regs.get64 r = st6.data.regs.get64 r).trans (hkeep6 r hr)
                have hrax7 : st7.data.regs.get64 .rax = 7#64 := (keep (match_nil _) hm7 .rax rfl rfl).trans hrax6
                have hcal7 : ∀ r, calleeSaved r = true → st7.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                  hkeep7 r (by cases r <;> simp [calleeSaved] at hr ⊢)
                simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep6 .r8 (by decide), eval_test_eq0] at hpc7
                by_cases hr8 : s.regs.get64 .r8 = 0#64
                · have hcode : errCode = 6 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx, hmsg40, hr9, hr8] at hErr; exact hErr.symm
                  subst hcode; simp only [hr8, decide_true, ↓reduceIte] at hpc7
                  have hpc7' := hpc7.trans (hp.label XmssVerify.label_11_at)
                  have hst : st7 = ⟨st7.data, Host.addrOf (k + XmssVerify.b14Offset)⟩ := by cases st7; congr
                  rw [hst]; exact ret_at_b14 hp hsp8 hRet hd7 (hkeep7 .rsp (by decide)) hcal7
                · simp only [hr8, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc7
                  -- b8: cmpq $2264, %r9; jne .LXmssVerify_3
                  refine exec_at (infix_of XmssVerify.b8_in_code (by decide) hp) xv_b8 (Env.wf_nil _) nofun
                    (by rw [hpc7, Nat.add_assoc, XmssVerify.b7_next]) (match_nil _) fun st8 hm8 hpc8 => ?_
                  have hd8 : st8.data.dmem = s.dmem := (hm8.dmem_eq (Env.wf_nil _) (by decide)).trans hd7
                  have hkeep8 : ∀ r : Reg64, r ≠ .rax → st8.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                    (by cases r <;> exact keep (match_nil _) hm8 _ rfl rfl : st8.data.regs.get64 r = st7.data.regs.get64 r).trans (hkeep7 r hr)
                  have hrax8 : st8.data.regs.get64 .rax = 7#64 := (keep (match_nil _) hm8 .rax rfl rfl).trans hrax7
                  have hcal8 : ∀ r, calleeSaved r = true → st8.data.regs.get64 r = s.regs.get64 r := fun r hr =>
                    hkeep8 r (by cases r <;> simp [calleeSaved] at hr ⊢)
                  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep7 .r9 (by decide), eval_cmp_ne] at hpc8
                  have hsig2264 : s.regs.get64 .r9 ≠ 2264#64 := by
                    intro heq; unfold checkedErrorCode at hErr
                    simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx, hmsg40, hr8, heq] at hErr
                  have hcode : errCode = 7 := by
                    unfold checkedErrorCode at hErr
                    simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, hrdx, hmsg40, hr9, hr8, hsig2264] at hErr
                    exact hErr.symm
                  subst hcode; simp only [decide_eq_true hsig2264, ↓reduceIte] at hpc8
                  have hpc8' := hpc8.trans (hp.label XmssVerify.label_3_at)
                  have hst : st8 = ⟨st8.data, Host.addrOf (k + XmssVerify.b12Offset)⟩ := by cases st8; congr
                  rw [hst]; exact ret_at_b12 hp hsp8 hRet hd8 (hkeep8 .rsp (by decide)) hrax8 hcal8

/-- **Invalid-input confinement theorem for x86-64 `xmss_verify`.** -/
theorem verify_invalid : VerifyInvalid := by
  intro host ⟨k, hp⟩ initState retAddr errCode hsp8 hRetAddr hErr
  have hno : XmssVerify.code.all noZmmsDf = true := by decide +kernel
  let confinedState : MachineData :=
    { initState with dmem := restrictMemory initState.dmem [(rspOf initState, retAddrSize)] }
  have hRetConf : BytesAt confinedState.dmem (rspOf confinedState)
      (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) :=
    hRetAddr.restrict (by simp [retAddrSize, EthXmss.Protocol.KeccakHash.wordBytes])
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hstrip := @invalid_raw (stripZmmsDfHost host) k (hp.toStripZmmsDf hno)
    confinedState retAddr errCode hsp8 hRetConf hErr
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩⟩

private theorem checkedErrorCode_none_spec {pk pkLen msg msgLen sig sigLen : BitVec 64}
    (h : checkedErrorCode pk pkLen msg msgLen sig sigLen = none) :
    pkLen = 40#64 ∧ pk ≠ 0#64 ∧ msgLen = 40#64 ∧ msg ≠ 0#64 ∧ sigLen = 2264#64 ∧ sig ≠ 0#64 := by
  unfold checkedErrorCode at h
  split_ifs at h
  exact ⟨of_not_not ‹_›, ‹_›, of_not_not ‹_›, ‹_›, of_not_not ‹_›, ‹_›⟩

/-- Valid-path execution of `xmss_verify` before `stripZmmsDfHost` lifting. -/
private theorem valid_raw [Host] (hCore : CorePlaced)
    (pkBytes : Vector UInt8 pkSize) (msgBytes : Vector UInt8 msgSize)
    (sigBytes : Vector UInt8 sigSize) (s : MachineData) (retAddr : Int64)
    (hValid : checkedErrorCode (reg s .rdi) (reg s .rsi) (reg s .rdx) (reg s .rcx) (reg s .r8) (reg s .r9) = none)
    (hpre : VerifyPre xmssStackSize .rdi .rdx .r8 ["memcpy", "memset", "memcmp"]
      pkBytes msgBytes sigBytes s retAddr) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax =
          (if LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ then 0 else 1) ∧
        SameOutside s.dmem finalState.data.dmem (InRange (stackBottom s xmssStackSize) xmssStackSize) ∧
        Saved s finalState.data)
      ⟨s, Labels.label XmssVerify.entryLabel⟩ := by
  obtain ⟨k, hp⟩ := hCore.verify
  obtain ⟨kVB, hpVB⟩ := hCore.verifyBytes
  obtain ⟨kMc, hpMc⟩ := hCore.memcmp
  obtain ⟨kMp, hpMp⟩ := hCore.memcpy
  obtain ⟨kMs, hpMs⟩ := hCore.memset
  obtain ⟨kKf, hpKf⟩ := hCore.keccakF
  obtain ⟨kUp, hpUp⟩ := hCore.update
  obtain ⟨kFi, hpFi⟩ := hCore.finalize
  obtain ⟨kHa, hpHa⟩ := hCore.hash
  obtain ⟨hrsi40, hrdiNe, hrcx40, hrdxNe, hr9_2264, hr8Ne⟩ := checkedErrorCode_none_spec hValid
  have hrsiNe : s.regs.get64 .rsi ≠ 0#64 := by intro h; rw [show s.regs.get64 .rsi = 40#64 from hrsi40] at h; exact absurd h (by decide)
  have hrcxNe : s.regs.get64 .rcx ≠ 0#64 := by intro h; rw [show s.regs.get64 .rcx = 40#64 from hrcx40] at h; exact absurd h (by decide)
  have hr9Ne : s.regs.get64 .r9 ≠ 0#64 := by intro h; rw [show s.regs.get64 .r9 = 2264#64 from hr9_2264] at h; exact absurd h (by decide)
  obtain ⟨hstk, hRetAddr, hRcBuf, hPkBuf, hMsgBuf, hSigBuf, hgot⟩ := id hpre
  dsimp only [xmssStackSize, retAddrSize, stackBottom] at hstk hRcBuf hPkBuf hMsgBuf hSigBuf hgot
  have hsp3584 : 3584 ≤ (rspOf s).toNat := hstk.1
  have hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  let sb := stackBelow s xmssStackSize
  let b32 := stackBelow s 32
  let b24 := stackBelow s 24
  have hsbN : sb.toNat = (rspOf s).toNat - 3584 := sub_toNat hsp3584
  have hb32N : b32.toNat = (rspOf s).toNat - 32 := sub_toNat (by omega)
  have hb24N : b24.toNat = (rspOf s).toNat - 24 := sub_toNat (by omega)
  have hsbNw : sb.toNat + 3592 ≤ 2 ^ 64 := by omega
  have hb32Nw : NoWrap b32 40 := by unfold NoWrap; omega
  have hb24Nw : NoWrap b24 32 := by unfold NoWrap; omega
  have hb32Map : Mapped s.dmem b32 40 := fun j hj => by
    have h := hstk.2.2 (3552 + j) (by show 3552 + j < 3584 + 8; omega)
    rwa [show rspOf s - BitVec.ofNat 64 3584 + BitVec.ofNat 64 (3552 + j) = b32 + BitVec.ofNat 64 j by
      apply BitVec.eq_of_toNat_eq; change (sb + BitVec.ofNat 64 (3552 + j)).toNat = (b32 + BitVec.ofNat 64 j).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at h
  -- Step through b0..b8 (all branches not taken, zero memory writes).
  rw [hp.label XmssVerify.entry_at]
  refine exec_then (infix_of XmssVerify.b0_in_code (by decide) hp) xv_b0 (Env.wf_nil _) nofun (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = s.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hkeep0 : ∀ r : Reg64, r ≠ .rax → st0.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm0 _ rfl rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0, hrsiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of XmssVerify.b1_in_code (by decide) hp) xv_b1 (Env.wf_nil _) nofun
    (by rw [hpc0, Nat.add_assoc, show XmssVerify.entryOffset + XmssVerify.b0.length = XmssVerify.b1Offset by decide])
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
  have hkeep1 : ∀ r : Reg64, r ≠ .rax → st1.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm1 _ rfl rfl : st1.data.regs.get64 r = st0.data.regs.get64 r).trans (hkeep0 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep0 .rdi (by decide), eval_test_eq0, hrdiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of XmssVerify.b2_in_code (by decide) hp) xv_b2 (Env.wf_nil _) nofun
    (by rw [hpc1, Nat.add_assoc, XmssVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = s.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
  have hkeep2 : ∀ r : Reg64, r ≠ .rax → st2.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm2 _ rfl rfl : st2.data.regs.get64 r = st1.data.regs.get64 r).trans (hkeep1 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep1 .rsi (by decide), eval_cmp_ne, hrsi40, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of XmssVerify.b3_in_code (by decide) hp) xv_b3 (Env.wf_nil _) nofun
    (by rw [hpc2, Nat.add_assoc, XmssVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
  have hd3 : st3.data.dmem = s.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
  have hkeep3 : ∀ r : Reg64, r ≠ .rax → st3.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm3 _ rfl rfl : st3.data.regs.get64 r = st2.data.regs.get64 r).trans (hkeep2 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep2 .rcx (by decide), eval_test_eq0, hrcxNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (infix_of XmssVerify.b4_in_code (by decide) hp) xv_b4 (Env.wf_nil _) nofun
    (by rw [hpc3, Nat.add_assoc, XmssVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
  have hd4 : st4.data.dmem = s.dmem := (hm4.dmem_eq (Env.wf_nil _) (by decide)).trans hd3
  have hkeep4 : ∀ r : Reg64, r ≠ .rax → st4.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm4 _ rfl rfl : st4.data.regs.get64 r = st3.data.regs.get64 r).trans (hkeep3 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep3 .rdx (by decide), eval_test_eq0, hrdxNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (infix_of XmssVerify.b5_in_code (by decide) hp) xv_b5 (Env.wf_nil _) nofun
    (by rw [hpc4, Nat.add_assoc, XmssVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
  have hd5 : st5.data.dmem = s.dmem := (hm5.dmem_eq (Env.wf_nil _) (by decide)).trans hd4
  have hkeep5 : ∀ r : Reg64, r ≠ .rax → st5.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm5 _ rfl rfl : st5.data.regs.get64 r = st4.data.regs.get64 r).trans (hkeep4 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep4 .rcx (by decide), eval_cmp_ne, hrcx40, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc5
  refine exec_at (infix_of XmssVerify.b6_in_code (by decide) hp) xv_b6 (Env.wf_nil _) nofun
    (by rw [hpc5, Nat.add_assoc, XmssVerify.b5_next]) (match_nil _) fun st6 hm6 hpc6 => ?_
  have hd6 : st6.data.dmem = s.dmem := (hm6.dmem_eq (Env.wf_nil _) (by decide)).trans hd5
  have hkeep6 : ∀ r : Reg64, r ≠ .rax → st6.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm6 _ rfl rfl : st6.data.regs.get64 r = st5.data.regs.get64 r).trans (hkeep5 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep5 .r9 (by decide), eval_test_eq0, hr9Ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc6
  refine exec_at (infix_of XmssVerify.b7_in_code (by decide) hp) xv_b7 (Env.wf_nil _) nofun
    (by rw [hpc6, Nat.add_assoc, XmssVerify.b6_next]) (match_nil _) fun st7 hm7 hpc7 => ?_
  have hd7 : st7.data.dmem = s.dmem := (hm7.dmem_eq (Env.wf_nil _) (by decide)).trans hd6
  have hkeep7 : ∀ r : Reg64, r ≠ .rax → st7.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm7 _ rfl rfl : st7.data.regs.get64 r = st6.data.regs.get64 r).trans (hkeep6 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep6 .r8 (by decide), eval_test_eq0, hr8Ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc7
  refine exec_at (infix_of XmssVerify.b8_in_code (by decide) hp) xv_b8 (Env.wf_nil _) nofun
    (by rw [hpc7, Nat.add_assoc, XmssVerify.b7_next]) (match_nil _) fun st8 hm8 hpc8 => ?_
  have hd8 : st8.data.dmem = s.dmem := (hm8.dmem_eq (Env.wf_nil _) (by decide)).trans hd7
  have hkeep8 : ∀ r : Reg64, r ≠ .rax → st8.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm8 _ rfl rfl : st8.data.regs.get64 r = st7.data.regs.get64 r).trans (hkeep7 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep7 .r9 (by decide), eval_cmp_ne, hr9_2264, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc8
  -- b9: subq $24, %rsp; setup args; callq verify_bytes
  let ret9 := Host.addrOf (k + XmssVerify.b9Offset + XmssVerify.b9.length)
  let env9 := Env.ofMachine st8.data [(b32, 40)] (fun _ => 0) ret9.toBitVec
  have hwf9 : env9.WF := Env.wf_of ⟨⟨fun j hj => by simp only [env9, Env.ofMachine_mem0, hd8]; exact hb32Map j hj, hb32Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm9 : Match env9 sCall st8.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by change st8.data.regs.get64 .rsp = b32 + BitVec.ofInt 64 32
        rw [hkeep8 .rsp (by decide), show BitVec.ofInt 64 32 = 32#64 from rfl]
        dsimp only [b32, stackBelow]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of XmssVerify.b9_in_code (by decide) hp) xv_b9 hwf9 (fun _ _ => rfl)
    (by rw [hpc8, Nat.add_assoc, XmssVerify.b8_next]) hm9 fun st9 hm9' hpc9 => ?_
  have hsame9 : SameOutside s.dmem st9.data.dmem (InRange b32 8) := fun p hp' => by
    rw [← hd8]; exact same_region hm9' hwf9 (r := 0) (lim := 8) rfl (by decide) (by decide) p hp'
  have hke9 : Kept s.dmem st9.data.dmem := fun p hp' => hm9'.kept hwf9 p (by simp only [env9, Env.ofMachine_mem0, hd8]; exact hp')
  have hrsp9 : rspOf st9.data = b32 := (hm9'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi9 : st9.data.regs.get64 .rdi = b24 := by
    rw [hm9'.regs .rdi _ rfl]; sym_simp; rw [show env9.base 0 = b32 from rfl, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hrsi9 : st9.data.regs.get64 .rsi = s.regs.get64 .rdi := (hm9'.regs .rsi _ rfl).trans (hkeep8 .rdi (by decide))
  have hrdx9 : st9.data.regs.get64 .rdx = s.regs.get64 .rdx := (keep hm9 hm9' .rdx rfl rfl).trans (hkeep8 .rdx (by decide))
  have hrcx9 : st9.data.regs.get64 .rcx = s.regs.get64 .r8 := (hm9'.regs .rcx _ rfl).trans (hkeep8 .r8 (by decide))
  have hsb9Eq : stackBelow st9.data verifyBytesStack = sb := by
    apply BitVec.eq_of_toNat_eq; unfold stackBelow; change (rspOf st9.data - BitVec.ofNat 64 3552).toNat = sb.toNat
    rw [hrsp9, sub_toNat (by omega)]; omega
  have hvbPre : VerifyBytesPre pkBytes.toList msgBytes.toList sigBytes.toList st9.data := by
    have hliftRo : ∀ {a : BitVec 64} {bs : List UInt8},
        ReadOnlyBuf s.dmem a bs s 3584 →
        BytesAt st9.data.dmem a bs ∧ NoWrap a bs.length ∧
        Apart a bs.length (stackBelow st9.data verifyBytesStack) (verifyBytesStack + 8) ∧
        Apart a bs.length (st9.data.regs.get64 .rdi) 8 := fun {a bs} ⟨hb, hnw, hap⟩ => by
      have hnw' : a.toNat + bs.length ≤ 2 ^ 64 := hnw
      have hap' : a.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + 3592 ≤ a.toNat := hap
      refine ⟨fun j hj => ?_, hnw, ?_, ?_⟩
      · rw [hsame9 _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega)]; exact hb j hj
      · rw [hsb9Eq]; unfold Apart; change a.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + (3552 + 8) ≤ a.toNat; omega
      · rw [hrdi9]; unfold Apart; omega
    have hrcAddr : roundConstsAddr = xmssRcAddr := rfl
    have hrcLen : rcBytes.length = 192 := by decide +kernel
    have hrcL := hliftRo (hrcAddr ▸ roundConstsBytes_eq ▸ hRcBuf)
    have hpkL := hliftRo hPkBuf
    have hmsgL := hliftRo hMsgBuf
    have hsigL := hliftRo hSigBuf
    refine ⟨pkBytes.length_toList, msgBytes.length_toList, sigBytes.length_toList,
      ⟨by change 3552 ≤ (rspOf st9.data).toNat; rw [hrsp9]; omega,
       by rw [hrsp9]; omega, fun j hj => by
        change (st9.data.dmem.get? (stackBelow st9.data verifyBytesStack + BitVec.ofNat 64 j)).isSome = true
        rw [hsb9Eq]; exact hke9 _ (hstk.2.2 j (by change j < 3552 + 8 at hj; show j < 3584 + 8; omega))⟩,
      ⟨hrcL.1, hrcLen ▸ hrcL.2.1, hrcLen ▸ hrcL.2.2.1, hrcLen ▸ hrcL.2.2.2⟩,
      GotAt.transport hgot
        (fun l hl j hj => hsame9 _ (by
          have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot.1 l hl).2.1
          have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 3592 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
          rw [inRange_iff (by omega), add_toNat (by omega)]; omega))
        (fun l hl => by
          have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 3592 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
          change Apart (gotAddr l) 8 (stackBelow st9.data verifyBytesStack) (3552 + 8)
          rw [hsb9Eq]; unfold Apart; omega)
        (fun l hl p hp' => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; subst hp'
          have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 3592 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
          dsimp only; rw [hrdi9]; unfold Apart; omega),
      by rw [hrdi9]; intro j hj
         have h := hb32Map (8 + j) (by omega)
         rw [show b32 + BitVec.ofNat 64 (8 + j) = b24 + BitVec.ofNat 64 j by
           apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at h
         exact hke9 _ h,
      by rw [hrdi9]; unfold NoWrap; omega,
      by change Apart (st9.data.regs.get64 .rdi) 8 (stackBelow st9.data verifyBytesStack) (3552 + 8)
         rw [hrdi9, hsb9Eq]; unfold Apart; omega,
      by rw [hrsi9]; exact hpkL.1, by rw [hrsi9]; simpa [pkBytes.length_toList] using hpkL.2.1,
      by rw [hrsi9]; simpa [pkBytes.length_toList] using hpkL.2.2.1,
      by rw [hrsi9]; simpa [pkBytes.length_toList] using hpkL.2.2.2,
      by rw [hrdx9]; exact hmsgL.1, by rw [hrdx9]; simpa [msgBytes.length_toList] using hmsgL.2.1,
      by rw [hrdx9]; simpa [msgBytes.length_toList] using hmsgL.2.2.1,
      by rw [hrdx9]; simpa [msgBytes.length_toList] using hmsgL.2.2.2,
      by rw [hrcx9]; exact hsigL.1, by rw [hrcx9]; simpa [sigBytes.length_toList] using hsigL.2.1,
      by rw [hrcx9]; simpa [sigBytes.length_toList] using hsigL.2.2.1,
      by rw [hrcx9]; simpa [sigBytes.length_toList] using hsigL.2.2.2⟩
  -- Build callee specs and call `verify_bytes_spec`
  have hmc := memcmp_spec hpMc
  have hmp := memcpy_spec hpMp
  have hms := memset_spec hpMs
  have hkf := keccakF_spec hpKf
  have hup := fun a => update_spec hpUp hmp hkf (a := a)
  have hfi := fun a => finalize_spec hpFi hms hkf (a := a)
  have hha := hash_spec hpHa hms hup hfi
  have hvb := verify_bytes_spec hpVB hmp hms hmc hha hup hfi pkBytes.toList msgBytes.toList sigBytes.toList
  refine call_then hpc9 hvb hvbPre fun st10 hpc10a hrsp10a hvbPost => ?_
  obtain ⟨hout10, hsame10_9, hsav10⟩ := hvbPost
  rw [hrdi9] at hout10 hsame10_9; rw [hsb9Eq] at hsame10_9
  have hsame10_s : SameOutside s.dmem st10.data.dmem (InRange sb 3584) := fun p hp' => by
    rw [hsame10_9 p (by
          rintro (h8 | h3552)
          · exact hp' (by rw [inRange_iff (by omega)] at h8; rw [inRange_iff (by omega)]; omega)
          · exact hp' (by change InRange sb 3552 p at h3552; rw [inRange_iff (by omega)] at h3552; rw [inRange_iff (by omega)]; omega)),
        hsame9 p (fun h8 => hp' (by rw [inRange_iff (by omega)] at h8; rw [inRange_iff (by omega)]; omega))]
  have hke10 : Kept s.dmem st10.data.dmem := fun p hp' => hsav10.2 p (hke9 p hp')
  have hrsp10 : rspOf st10.data = b24 := by
    rw [hrsp10a, hrsp9]; apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hpc10 : st10.pc = Host.addrOf (k + XmssVerify.b10Offset) := by
    rw [hpc10a]; simp only [Nat.add_assoc, XmssVerify.b9_next]
  -- b10: xorl %eax, %eax; cmpb $-1, (%rsp); setne %al; addq $24, %rsp; retq
  let env10 := Env.ofMachine st10.data [(b24, 32)]
  have hwf10 : env10.WF := Env.wf_of ⟨⟨fun j hj => by
    have h := hb32Map (8 + j) (by omega)
    rw [show b32 + BitVec.ofNat 64 (8 + j) = b24 + BitVec.ofNat 64 j by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at h
    exact hke10 _ h, hb24Nw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm10 : Match env10 sAfterCall st10.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hrsp10.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of XmssVerify.b10_in_code (by decide) hp) xv_b10 hwf10 nofun hpc10 hm10
    fun st11 hm11' hpc11 => .done _ ?_
  have hd11 : st11.data.dmem = st10.data.dmem := hm11'.dmem_eq hwf10 (by decide)
  have hret10 : env10.load 0 24 8 = retAddr.toBitVec := env_load_ret fun j hj => by
    show st10.data.dmem.get? (b24 + BitVec.ofNat 64 (24 + j)) = some (byteOf retAddr.toBitVec j)
    have haddr : b24 + BitVec.ofNat 64 (24 + j) = rspOf s + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    rw [haddr, hsame10_s _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
      ← wordBytes_getElem_eq_byteOf retAddr.toBitVec hj]
    exact hRetAddr j (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hj])
  refine ⟨?_, ?_, ?_, fun p hp' => by rw [hd11]; exact hsame10_s p hp', ?_⟩
  · simp only [PcOk] at hpc11; rw [hpc11]; sym_simp; rw [hret10, Int64.ofBitVec_toBitVec]
  · refine (hm11'.regs .rsp _ rfl).trans ?_
    show b24 + BitVec.ofInt 64 32 = rspOf s + 8#64
    rw [show BitVec.ofInt 64 32 = 24#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b24, stackBelow]; rw [BitVec.sub_add_cancel]
  · have hveq : LeanXmss.verify ⟨pkBytes⟩ ⟨msgBytes⟩ ⟨sigBytes⟩ =
        xmssVerifyBytes pkBytes.toList msgBytes.toList sigBytes.toList :=
      (xmssVerifyBytes_eq_verify pkBytes msgBytes sigBytes).symm
    rw [hveq]
    generalize xmssVerifyBytes pkBytes.toList msgBytes.toList sigBytes.toList = ok at hout10 ⊢
    have hld : env10.load 0 0 1 = BitVec.ofNat 64 (if ok then 0xff else 6) := by
      rw [load1_eq env10 rfl]
      simp only [env10, Env.ofMachine_mem0, BitVec.add_zero, hout10, Option.getD_some]
      cases ok <;> rfl
    change st11.data.regs.get64 .rax = _
    rw [hm11'.regs .rax _ rfl]
    simp only [Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, hld]
    cases ok <;> decide
  · refine ⟨fun r hr => ?_, fun p hp' => by rw [hd11]; exact hke10 p hp'⟩
    have hcal10 : st11.data.regs.get64 r = st10.data.regs.get64 r := by
      cases r <;> try exact absurd hr (by decide)
      all_goals exact keep hm10 hm11' _ rfl rfl
    have hcal9 : st9.data.regs.get64 r = s.regs.get64 r := by
      cases r <;> try exact absurd hr (by decide)
      all_goals exact (keep hm9 hm9' _ rfl rfl).trans (hkeep8 _ (by decide))
    exact hcal10.trans ((hsav10.1 r hr).trans hcal9)

/-- **Full-memory valid-argument correctness of x86-64 `xmss_verify`**. -/
theorem verify_valid_correct : VerifyValidCorrect := by
  intro host hCore pkBytes msgBytes sigBytes initState retAddr hValid hpre
  obtain ⟨kV, hV⟩ := hCore.verify
  obtain ⟨kVB, hVB⟩ := hCore.verifyBytes
  obtain ⟨kC, hC⟩ := hCore.memcmp
  obtain ⟨kP, hP⟩ := hCore.memcpy
  obtain ⟨kS, hS⟩ := hCore.memset
  obtain ⟨kK, hK⟩ := hCore.keccakF
  obtain ⟨kU, hU⟩ := hCore.update
  obtain ⟨kF, hF⟩ := hCore.finalize
  obtain ⟨kH, hH⟩ := hCore.hash
  have hnoV  : XmssVerify.code.all noZmmsDf = true  := by decide +kernel
  have hnoVB : VerifyBytes.code.all noZmmsDf = true := by decide +kernel
  have hnoC  : Memcmp.code.all noZmmsDf = true      := by decide +kernel
  have hnoP  : Memcpy.code.all noZmmsDf = true      := by decide +kernel
  have hnoS  : Memset.code.all noZmmsDf = true      := by decide +kernel
  have hnoK  : KeccakF.code.all noZmmsDf = true     := by decide +kernel
  have hnoU  : Update.code.all noZmmsDf = true      := by decide +kernel
  have hnoF  : Finalize.code.all noZmmsDf = true    := by decide +kernel
  have hnoH  : Hash.code.all noZmmsDf = true        := by decide +kernel
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hCoreStrip : @CorePlaced (stripZmmsDfHost host) :=
    @CorePlaced.mk (stripZmmsDfHost host)
      ⟨kV, hV.toStripZmmsDf hnoV⟩
      ⟨kVB, hVB.toStripZmmsDf hnoVB⟩
      ⟨kC, hC.toStripZmmsDf hnoC⟩
      ⟨kP, hP.toStripZmmsDf hnoP⟩
      ⟨kS, hS.toStripZmmsDf hnoS⟩
      ⟨kK, hK.toStripZmmsDf hnoK⟩
      ⟨kU, hU.toStripZmmsDf hnoU⟩
      ⟨kF, hF.toStripZmmsDf hnoF⟩
      ⟨kH, hH.toStripZmmsDf hnoH⟩
  have hpreStrip : @VerifyPre (@instLabelsOfHost (stripZmmsDfHost host))
      xmssStackSize .rdi .rdx .r8 ["memcpy", "memset", "memcmp"]
      pkBytes msgBytes sigBytes initState retAddr := hL.symm ▸ hpre
  have hstrip := @valid_raw (stripZmmsDfHost host) hCoreStrip pkBytes msgBytes sigBytes initState retAddr hValid hpreStrip
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

private theorem ReadOnlyBuf.restrict [Labels] {dmem : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSize : Nat} {regions : List (BitVec 64 × Nat)}
    (h : ReadOnlyBuf dmem addr bytes initState stackSize)
    (hmem : (addr, bytes.length) ∈ regions) :
    ReadOnlyBuf (restrictMemory dmem regions) addr bytes
      { initState with dmem := restrictMemory dmem regions } stackSize :=
  ⟨h.1.restrict hmem, h.2.1, h.2.2⟩

/-- Restricting `initState.dmem` to `verifyRegions` preserves `VerifyPre`. -/
theorem verifyPre_restrict [Labels] {stackSize : Nat} {pkReg msgReg sigReg : Reg64}
    {gotSyms : List Label} {pkBytes : Vector UInt8 pkSize} {msgBytes : Vector UInt8 msgSize}
    {sigBytes : Vector UInt8 sigSize} {initState : MachineData} {retAddr : Int64}
    (hpre : VerifyPre stackSize pkReg msgReg sigReg gotSyms pkBytes msgBytes sigBytes initState retAddr) :
    VerifyPre stackSize pkReg msgReg sigReg gotSyms pkBytes msgBytes sigBytes
      { initState with
        dmem := restrictMemory initState.dmem (verifyRegions stackSize pkReg msgReg sigReg gotSyms initState) }
      retAddr := by
  obtain ⟨hStackOk, hRetAddr, hRc, hPk, hMsg, hSig, hGotSlots⟩ := hpre
  let allowedRegions := verifyRegions stackSize pkReg msgReg sigReg gotSyms initState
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
    ReadOnlyBuf.restrict hRc (by simp [verifyRegions, roundConstsSize]),
    ReadOnlyBuf.restrict hPk (by simp [verifyRegions, pkBytes.length_toList]),
    ReadOnlyBuf.restrict hMsg (by simp [verifyRegions, msgBytes.length_toList]),
    ReadOnlyBuf.restrict hSig (by simp [verifyRegions, sigBytes.length_toList]),
    ⟨fun l hl => ?_, hGotSlots.2⟩⟩
  obtain ⟨hb, hn, hs', ha⟩ := hGotSlots.1 l hl
  refine ⟨hb.restrict ?_, hn, hs', ha⟩
  simp only [Int.toBytes_length]
  exact List.mem_append_right _ (List.mem_map_of_mem hl)

/-- **Memory-confined valid execution of x86-64 `xmss_verify`**. -/
theorem verify_valid_confined : VerifyValidConfined := by
  intro _ hCore pkBytes msgBytes sigBytes initState retAddr hValid hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    verify_valid_correct hCore pkBytes msgBytes sigBytes _ retAddr hValid (verifyPre_restrict hpre)⟩

end

end EthXmss.Proofs.X64.XmssVerify

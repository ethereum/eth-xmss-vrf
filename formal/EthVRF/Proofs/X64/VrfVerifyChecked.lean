module

public import EthVRF.Proofs.X64.VrfVerifyCheckedBlocks
public import EthVRF.Proofs.X64.VrfVerify
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Verified x86-64 `vrf_verify_checked`

Proves:
- `verify_checked_invalid`: whenever `checkedErrorCode` returns `some code` (`2..5`),
  `vrf_verify_checked` returns `code` in `RAX` confined to ONLY the 8-byte return address at `RSP`
  (zero input or stack reads/writes) with full ABI, `zmms`, and `df` preservation.
- `verify_checked_valid_confined`: whenever `checkedErrorCode` returns `none`,
  `vrf_verify_checked` calls `vrf_verify` and returns `0` iff `LeanVrf.verify` accepts else `1`,
  confined to its 2,576-byte stack (+ 8 B return address), inputs, `.rodata`, and GOT slots.
-/

namespace EthVRF.Proofs.X64.VrfVerifyChecked

open NativeRustc NativeRustcX64 NativeRustcX64.Sym
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.VrfVerify EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.X64

public section

private theorem eval_test_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0#64 = decide (x = 0#64) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem eval_cmp_ne (x c : BitVec 64) :
    (!CmpOp.apply .eq .W64 x c) = decide (x ≠ c) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]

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
  rw [hof]
  simp

private theorem xor1_bool (b : Bool) :
    BinOp.apply .xor .W32 (if b then 1#64 else 0#64) 1#64 = if b then 0#64 else 1#64 := by
  cases b <;> decide

private theorem entry_b0_next : VrfVerifyChecked.entryOffset + VrfVerifyChecked.b0.length = VrfVerifyChecked.b1Offset := by
  decide

private theorem ret_at_block [Host] {k blkOff code : Nat} (hp : Placed VrfVerifyChecked.code k)
    {blk : List Directive} {S' : SState}
    (hInfix : blk.IsInfixAt VrfVerifyChecked.code blkOff) (hne : blk ≠ [])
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

private theorem ret_at_b9 [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    {s : MachineData} {retAddr : Int64} {code : Nat}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem)
    (hrsp : rspOf m = rspOf s) (hrax : m.regs.get64 .rax = BitVec.ofNat 64 code)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 code ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ :=
  ret_at_block hp VrfVerifyChecked.b9_in_code (by decide) chk_b9 rfl rfl
    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide))
    (fun _ _ hm hm' => (keep hm hm' .rax rfl rfl).trans hrax)
    hsp8 hRet hdmem hrsp hcal

private theorem ret_at_b8 [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    {s : MachineData} {retAddr : Int64}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = 2#64 ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + VrfVerifyChecked.b8Offset)⟩ := by
  refine exec_at (infix_of VrfVerifyChecked.b8_in_code (by decide) hp) chk_b8 (Env.wf_nil _) nofun rfl
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hdmem
  have hrsp1 : rspOf st1.data = rspOf s := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp
  have hrax1 : st1.data.regs.get64 .rax = 2#64 := hm1.regs .rax _ rfl
  have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (keep (match_nil _) hm1 _ rfl rfl).trans (hcal _ hr)
  have hpc1' : st1.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) := by
    simp only [PcOk] at hpc1; rw [hpc1, Nat.add_assoc, VrfVerifyChecked.b8_next]
  have hst1 : st1 = ⟨st1.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st1; congr
  rw [hst1]
  exact ret_at_b9 hp hsp8 hRet hd1 hrsp1 hrax1 hcal1

private theorem ret_at_b10 [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    {s : MachineData} {retAddr : Int64}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem) (hrsp : rspOf m = rspOf s)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = 4#64 ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + VrfVerifyChecked.b10Offset)⟩ :=
  ret_at_block hp VrfVerifyChecked.b10_in_code (by decide) chk_b10 rfl rfl
    (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide))
    (fun _ _ _ hm' => hm'.regs .rax _ rfl)
    hsp8 hRet hdmem hrsp hcal

/-- Raw invalid-input execution before `stripZmmsDfHost` lifting. -/
private theorem invalid_raw [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    (s : MachineData) (retAddr : Int64) (errCode : Nat)
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hErr : checkedErrorCode (reg s .rdi) (reg s .rsi) (reg s .rcx) (reg s .r8) = some errCode) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨s, Labels.label VrfVerifyChecked.entryLabel⟩ := by
  rw [hp.label VrfVerifyChecked.entry_at]
  refine exec_then (infix_of VrfVerifyChecked.b0_in_code (by decide) hp) chk_b0 (Env.wf_nil _) nofun
    (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = s.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp0 : rspOf st0.data = rspOf s := keep (match_nil _) hm0 .rsp rfl rfl
  have hrax0 : st0.data.regs.get64 .rax = 3#64 := hm0.regs .rax _ rfl
  have hrdi0 : st0.data.regs.get64 .rdi = s.regs.get64 .rdi := keep (match_nil _) hm0 .rdi rfl rfl
  have hrsi0 : st0.data.regs.get64 .rsi = s.regs.get64 .rsi := keep (match_nil _) hm0 .rsi rfl rfl
  have hrcx0 : st0.data.regs.get64 .rcx = s.regs.get64 .rcx := keep (match_nil _) hm0 .rcx rfl rfl
  have hr8_0 : st0.data.regs.get64 .r8 = s.regs.get64 .r8 := keep (match_nil _) hm0 .r8 rfl rfl
  have hcal0 : ∀ r, calleeSaved r = true → st0.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> try exact absurd hr (by decide)
    all_goals exact keep (match_nil _) hm0 _ rfl rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0] at hpc0
  by_cases hrsi : s.regs.get64 .rsi = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [NativeRustcX64.reg, hrsi] at hErr; exact hErr.symm
    subst hcode
    simp only [hrsi, decide_true, ↓reduceIte] at hpc0
    have hpc0' : st0.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) :=
      hpc0.trans (hp.label VrfVerifyChecked.label_3_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st0; congr
    rw [hst]; exact ret_at_b9 hp hsp8 hRet hd0 hrsp0 hrax0 hcal0
  · simp only [hrsi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
    have hpc1 : st0.pc = Host.addrOf (k + VrfVerifyChecked.b1Offset) := by
      rw [hpc0, Nat.add_assoc, entry_b0_next]
    refine exec_at (infix_of VrfVerifyChecked.b1_in_code (by decide) hp) chk_b1 (Env.wf_nil _) nofun
      hpc1 (match_nil _) fun st1 hm1 hpc1' => ?_
    have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hrsp1 : rspOf st1.data = rspOf s := (keep (match_nil _) hm1 .rsp rfl rfl).trans hrsp0
    have hrax1 : st1.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax0
    have hrsi1 : st1.data.regs.get64 .rsi = s.regs.get64 .rsi := (keep (match_nil _) hm1 .rsi rfl rfl).trans hrsi0
    have hrcx1 : st1.data.regs.get64 .rcx = s.regs.get64 .rcx := (keep (match_nil _) hm1 .rcx rfl rfl).trans hrcx0
    have hr8_1 : st1.data.regs.get64 .r8 = s.regs.get64 .r8 := (keep (match_nil _) hm1 .r8 rfl rfl).trans hr8_0
    have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = s.regs.get64 r := fun r hr => by
      cases r <;> try exact absurd hr (by decide)
      all_goals exact (keep (match_nil _) hm1 _ rfl rfl).trans (hcal0 _ hr)
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrdi0, eval_test_eq0] at hpc1'
    by_cases hrdi : s.regs.get64 .rdi = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [NativeRustcX64.reg, hrsi, hrdi] at hErr; exact hErr.symm
      subst hcode
      simp only [hrdi, decide_true, ↓reduceIte] at hpc1'
      have hpc1'' : st1.pc = Host.addrOf (k + VrfVerifyChecked.b8Offset) :=
        hpc1'.trans (hp.label VrfVerifyChecked.label_2_at)
      have hst : st1 = ⟨st1.data, Host.addrOf (k + VrfVerifyChecked.b8Offset)⟩ := by cases st1; congr
      rw [hst]; exact ret_at_b8 hp hsp8 hRet hd1 hrsp1 hcal1
    · simp only [hrdi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1'
      have hpc2 : st1.pc = Host.addrOf (k + VrfVerifyChecked.b2Offset) := by
        rw [hpc1', Nat.add_assoc, VrfVerifyChecked.b1_next]
      refine exec_at (infix_of VrfVerifyChecked.b2_in_code (by decide) hp) chk_b2 (Env.wf_nil _) nofun
        hpc2 (match_nil _) fun st2 hm2 hpc2' => ?_
      have hd2 : st2.data.dmem = s.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hrsp2 : rspOf st2.data = rspOf s := (keep (match_nil _) hm2 .rsp rfl rfl).trans hrsp1
      have hrax2 : st2.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm2 .rax rfl rfl).trans hrax1
      have hrcx2 : st2.data.regs.get64 .rcx = s.regs.get64 .rcx := (keep (match_nil _) hm2 .rcx rfl rfl).trans hrcx1
      have hr8_2 : st2.data.regs.get64 .r8 = s.regs.get64 .r8 := (keep (match_nil _) hm2 .r8 rfl rfl).trans hr8_1
      have hcal2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = s.regs.get64 r := fun r hr => by
        cases r <;> try exact absurd hr (by decide)
        all_goals exact (keep (match_nil _) hm2 _ rfl rfl).trans (hcal1 _ hr)
      simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrsi1, eval_cmp_ne] at hpc2'
      by_cases hpk40 : s.regs.get64 .rsi ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [NativeRustcX64.reg, hrsi, hrdi, hpk40] at hErr; exact hErr.symm
        subst hcode
        simp only [decide_eq_true hpk40, ↓reduceIte] at hpc2'
        have hpc2'' : st2.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) :=
          hpc2'.trans (hp.label VrfVerifyChecked.label_3_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st2; congr
        rw [hst]; exact ret_at_b9 hp hsp8 hRet hd2 hrsp2 hrax2 hcal2
      · simp only [hpk40, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2'
        have hpc3 : st2.pc = Host.addrOf (k + VrfVerifyChecked.b3Offset) := by
          rw [hpc2', Nat.add_assoc, VrfVerifyChecked.b2_next]
        refine exec_at (infix_of VrfVerifyChecked.b3_in_code (by decide) hp) chk_b3 (Env.wf_nil _) nofun
          hpc3 (match_nil _) fun st3 hm3 hpc3' => ?_
        have hd3 : st3.data.dmem = s.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
        have hrsp3 : rspOf st3.data = rspOf s := (keep (match_nil _) hm3 .rsp rfl rfl).trans hrsp2
        have hrax3 : st3.data.regs.get64 .rax = 5#64 := hm3.regs .rax _ rfl
        have hrcx3 : st3.data.regs.get64 .rcx = s.regs.get64 .rcx := (keep (match_nil _) hm3 .rcx rfl rfl).trans hrcx2
        have hr8_3 : st3.data.regs.get64 .r8 = s.regs.get64 .r8 := (keep (match_nil _) hm3 .r8 rfl rfl).trans hr8_2
        have hcal3 : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = s.regs.get64 r := fun r hr => by
          cases r <;> try exact absurd hr (by decide)
          all_goals exact (keep (match_nil _) hm3 _ rfl rfl).trans (hcal2 _ hr)
        simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_2, eval_test_eq0] at hpc3'
        by_cases hr8 : s.regs.get64 .r8 = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [NativeRustcX64.reg, hrsi, hrdi, hpk40, hr8] at hErr; exact hErr.symm
          subst hcode
          simp only [hr8, decide_true, ↓reduceIte] at hpc3'
          have hpc3'' : st3.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) :=
            hpc3'.trans (hp.label VrfVerifyChecked.label_3_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st3; congr
          rw [hst]; exact ret_at_b9 hp hsp8 hRet hd3 hrsp3 hrax3 hcal3
        · simp only [hr8, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3'
          have hpc4 : st3.pc = Host.addrOf (k + VrfVerifyChecked.b4Offset) := by
            rw [hpc3', Nat.add_assoc, VrfVerifyChecked.b3_next]
          refine exec_at (infix_of VrfVerifyChecked.b4_in_code (by decide) hp) chk_b4 (Env.wf_nil _) nofun
            hpc4 (match_nil _) fun st4 hm4 hpc4' => ?_
          have hd4 : st4.data.dmem = s.dmem := (hm4.dmem_eq (Env.wf_nil _) (by decide)).trans hd3
          have hrsp4 : rspOf st4.data = rspOf s := (keep (match_nil _) hm4 .rsp rfl rfl).trans hrsp3
          have hrax4 : st4.data.regs.get64 .rax = 5#64 := (keep (match_nil _) hm4 .rax rfl rfl).trans hrax3
          have hr8_4 : st4.data.regs.get64 .r8 = s.regs.get64 .r8 := (keep (match_nil _) hm4 .r8 rfl rfl).trans hr8_3
          have hcal4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = s.regs.get64 r := fun r hr => by
            cases r <;> try exact absurd hr (by decide)
            all_goals exact (keep (match_nil _) hm4 _ rfl rfl).trans (hcal3 _ hr)
          simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrcx3, eval_test_eq0] at hpc4'
          by_cases hrcx : s.regs.get64 .rcx = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [NativeRustcX64.reg, hrsi, hrdi, hpk40, hr8, hrcx] at hErr; exact hErr.symm
            subst hcode
            simp only [hrcx, decide_true, ↓reduceIte] at hpc4'
            have hpc4'' : st4.pc = Host.addrOf (k + VrfVerifyChecked.b10Offset) :=
              hpc4'.trans (hp.label VrfVerifyChecked.label_7_at)
            have hst : st4 = ⟨st4.data, Host.addrOf (k + VrfVerifyChecked.b10Offset)⟩ := by cases st4; congr
            rw [hst]; exact ret_at_b10 hp hsp8 hRet hd4 hrsp4 hcal4
          · simp only [hrcx, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4'
            have hpc5 : st4.pc = Host.addrOf (k + VrfVerifyChecked.b5Offset) := by
              rw [hpc4', Nat.add_assoc, VrfVerifyChecked.b4_next]
            have hpf1320 : s.regs.get64 .r8 ≠ 1320#64 := by
              intro heq; unfold checkedErrorCode at hErr
              simp [NativeRustcX64.reg, hrsi, hrdi, hpk40, hrcx, heq] at hErr
            have hcode : errCode = 5 := by
              unfold checkedErrorCode at hErr
              simp [NativeRustcX64.reg, hrsi, hrdi, hpk40, hr8, hrcx, hpf1320] at hErr
              exact hErr.symm
            subst hcode
            refine exec_at (infix_of VrfVerifyChecked.b5_in_code (by decide) hp) chk_b5 (Env.wf_nil _) nofun
              hpc5 (match_nil _) fun st5 hm5 hpc5' => ?_
            have hd5 : st5.data.dmem = s.dmem := (hm5.dmem_eq (Env.wf_nil _) (by decide)).trans hd4
            have hrsp5 : rspOf st5.data = rspOf s := (keep (match_nil _) hm5 .rsp rfl rfl).trans hrsp4
            have hrax5 : st5.data.regs.get64 .rax = 5#64 := (keep (match_nil _) hm5 .rax rfl rfl).trans hrax4
            have hcal5 : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = s.regs.get64 r := fun r hr => by
              cases r <;> try exact absurd hr (by decide)
              all_goals exact (keep (match_nil _) hm5 _ rfl rfl).trans (hcal4 _ hr)
            simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_4, eval_cmp_ne,
              decide_eq_true hpf1320, ↓reduceIte] at hpc5'
            have hpc5'' : st5.pc = Host.addrOf (k + VrfVerifyChecked.b9Offset) :=
              hpc5'.trans (hp.label VrfVerifyChecked.label_3_at)
            have hst : st5 = ⟨st5.data, Host.addrOf (k + VrfVerifyChecked.b9Offset)⟩ := by cases st5; congr
            rw [hst]; exact ret_at_b9 hp hsp8 hRet hd5 hrsp5 hrax5 hcal5

/-- **Invalid pointer/length rejection by x86-64 `vrf_verify_checked`**, confined to `[rsp, rsp+8)`. -/
theorem verify_checked_invalid : VerifyCheckedInvalid := by
  intro host ⟨k, hChk⟩ initState retAddr errCode hsp8 hRetAddr hErr
  dsimp only [RunConfined]
  let allowed := [(rspOf initState, retAddrSize)]
  let s : MachineData := { initState with dmem := restrictMemory initState.dmem allowed }
  have hRetS : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) :=
    hRetAddr.restrict (by simp [allowed, EthXmss.Protocol.KeccakHash.wordBytes, retAddrSize])
  refine ⟨fun addr hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hnoChk : VrfVerifyChecked.code.all noZmmsDf = true := by decide +kernel
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hstrip := @invalid_raw (stripZmmsDfHost host) k (hChk.toStripZmmsDf hnoChk) s retAddr errCode hsp8 hRetS hErr
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

/-- Valid-path preamble `b0..b6` up to `callq *vrf_verify@GOTPCREL(%rip)`, host-polymorphic. -/
private theorem valid_pre_raw [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    (s : MachineData)
    (hrsi40 : s.regs.get64 .rsi = 40#64) (hrdiNe : s.regs.get64 .rdi ≠ 0#64)
    (hr8_1320 : s.regs.get64 .r8 = 1320#64) (hrcxNe : s.regs.get64 .rcx ≠ 0#64)
    (hstk : StackOk s checkedStackSize)
    (hgot : GotAt s checkedStackSize [] ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"]) :
    Eventually (step1 Host.exe)
      (fun st6 =>
        st6.pc = Labels.label VrfVerify.entryLabel ∧
        rspOf st6.data = stackBelow s 16 ∧
        st6.data.regs.get64 .rdi = s.regs.get64 .rdi ∧
        st6.data.regs.get64 .rsi = s.regs.get64 .rdx ∧
        st6.data.regs.get64 .rdx = s.regs.get64 .rcx ∧
        BytesAt st6.data.dmem (stackBelow s 16) (EthXmss.Protocol.KeccakHash.wordBytes
          (UInt64.ofBitVec (Host.addrOf (k + VrfVerifyChecked.b6Offset + VrfVerifyChecked.b6.length)).toBitVec)) ∧
        SameOutside s.dmem st6.data.dmem (InRange (stackBelow s 16) 16) ∧
        Saved s st6.data)
      ⟨s, Labels.label VrfVerifyChecked.entryLabel⟩ := by
  have hrsiNe : s.regs.get64 .rsi ≠ 0#64 := by rw [hrsi40]; decide
  have hr8Ne : s.regs.get64 .r8 ≠ 0#64 := by rw [hr8_1320]; decide
  dsimp only [checkedStackSize, vrfStackSize] at hstk hgot
  have hsp2576 : 2576 ≤ (rspOf s).toNat := hstk.1
  have hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf s).toNat < 2 ^ 64 := (rspOf s).isLt
  let sb := stackBelow s checkedStackSize
  let b0 := stackBelow s 16
  have hspSb : (rspOf s).toNat = sb.toNat + 2576 := by
    have := sub_toNat hsp2576; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 2560 := by
    have := sub_toNat (a := rspOf s) (n := 16) (by omega); change b0.toNat = _ at this; omega
  have hsbLt : sb.toNat + 2584 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 24 := by unfold NoWrap; omega
  have hb0Map : Mapped s.dmem b0 24 := fun i hi => by
    have := hstk.2.2 (2560 + i) (by show 2560 + i < 2576 + 8; omega)
    rwa [show rspOf s - BitVec.ofNat 64 2576 + BitVec.ofNat 64 (2560 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (2560 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  rw [hp.label VrfVerifyChecked.entry_at]
  refine exec_then (infix_of VrfVerifyChecked.b0_in_code (by decide) hp) chk_b0 (Env.wf_nil _) nofun (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = s.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0, hrsiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of VrfVerifyChecked.b1_in_code (by decide) hp) chk_b1 (Env.wf_nil _) nofun
    (by rw [hpc0, Nat.add_assoc, entry_b0_next]) (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
  have hrdi0 : st0.data.regs.get64 .rdi = s.regs.get64 .rdi := keep (match_nil _) hm0 .rdi rfl rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrdi0, eval_test_eq0, hrdiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of VrfVerifyChecked.b2_in_code (by decide) hp) chk_b2 (Env.wf_nil _) nofun
    (by rw [hpc1, Nat.add_assoc, VrfVerifyChecked.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = s.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
  have hrsi1 : st1.data.regs.get64 .rsi = s.regs.get64 .rsi := (keep (match_nil _) hm1 .rsi rfl rfl).trans (keep (match_nil _) hm0 .rsi rfl rfl)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrsi1, eval_cmp_ne, hrsi40, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of VrfVerifyChecked.b3_in_code (by decide) hp) chk_b3 (Env.wf_nil _) nofun
    (by rw [hpc2, Nat.add_assoc, VrfVerifyChecked.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
  have hd3 : st3.data.dmem = s.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
  have hr8_2 : st2.data.regs.get64 .r8 = s.regs.get64 .r8 :=
    (keep (match_nil _) hm2 .r8 rfl rfl).trans ((keep (match_nil _) hm1 .r8 rfl rfl).trans (keep (match_nil _) hm0 .r8 rfl rfl))
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_2, eval_test_eq0, hr8Ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (infix_of VrfVerifyChecked.b4_in_code (by decide) hp) chk_b4 (Env.wf_nil _) nofun
    (by rw [hpc3, Nat.add_assoc, VrfVerifyChecked.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
  have hd4 : st4.data.dmem = s.dmem := (hm4.dmem_eq (Env.wf_nil _) (by decide)).trans hd3
  have hrcx3 : st3.data.regs.get64 .rcx = s.regs.get64 .rcx :=
    (keep (match_nil _) hm3 .rcx rfl rfl).trans ((keep (match_nil _) hm2 .rcx rfl rfl).trans
      ((keep (match_nil _) hm1 .rcx rfl rfl).trans (keep (match_nil _) hm0 .rcx rfl rfl)))
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hrcx3, eval_test_eq0, hrcxNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (infix_of VrfVerifyChecked.b5_in_code (by decide) hp) chk_b5 (Env.wf_nil _) nofun
    (by rw [hpc4, Nat.add_assoc, VrfVerifyChecked.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
  have hd5 : st5.data.dmem = s.dmem := (hm5.dmem_eq (Env.wf_nil _) (by decide)).trans hd4
  have hr8_4 : st4.data.regs.get64 .r8 = s.regs.get64 .r8 :=
    (keep (match_nil _) hm4 .r8 rfl rfl).trans ((keep (match_nil _) hm3 .r8 rfl rfl).trans hr8_2)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_4, eval_cmp_ne, hr8_1320, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc5
  have hkeep5 : ∀ r, r ≠ .rax → st5.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> try exact absurd rfl hr
    all_goals exact (keep (match_nil _) hm5 _ rfl rfl).trans ((keep (match_nil _) hm4 _ rfl rfl).trans
      ((keep (match_nil _) hm3 _ rfl rfl).trans ((keep (match_nil _) hm2 _ rfl rfl).trans
        ((keep (match_nil _) hm1 _ rfl rfl).trans (keep (match_nil _) hm0 _ rfl rfl)))))
  let retAddr6 := Host.addrOf (k + VrfVerifyChecked.b6Offset + VrfVerifyChecked.b6.length)
  let env6 := Env.ofMachine st5.data [(b0, 24), (gotAddr "vrf_verify_unchecked", 8)] (fun _ => 0) retAddr6.toBitVec
  have hapB0Vrf : Apart b0 24 (gotAddr "vrf_verify_unchecked") 8 := by
    have hapG : (gotAddr "vrf_verify_unchecked").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2584 ≤ (gotAddr "vrf_verify_unchecked").toNat :=
      (hgot.1 "vrf_verify_unchecked" (by simp)).2.2.1
    unfold Apart; omega
  have hwf6 : env6.WF := Env.wf_of ⟨⟨fun i hi => by show (st5.data.dmem.get? _).isSome = true; rw [hd5]; exact hb0Map i hi, hb0Nw⟩,
    ⟨fun i hi => by show (st5.data.dmem.get? _).isSome = true; rw [hd5]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "vrf_verify_unchecked" (by simp)).2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapB0Vrf)
  have hm6 : Match env6 sCall st5.data := by
    have hm := match_ofMachine (m := st5.data) (regions := [(b0, 24), (gotAddr "vrf_verify_unchecked", 8)])
      (vars := fun _ => 0) (ret := retAddr6.toBitVec) (sregions := [24, 8])
      (known := [(.rsp, .ptr 0 16)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "vrf_verify_unchecked", 1, 0)])
      ⟨rfl, rfl, trivial⟩
      ⟨show st5.data.regs.get64 .rsp = b0 + BitVec.ofInt 64 16 by
        rw [hkeep5 .rsp (by decide), show BitVec.ofInt 64 16 = 16#64 from rfl]
        dsimp only [b0, stackBelow]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "vrf_verify_unchecked")
    intro i hi
    show st5.data.dmem.get? (gotAddr "vrf_verify_unchecked" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "vrf_verify_unchecked").toBitVec i)
    rw [Nat.zero_add, hd5]; exact GotAt.byte hgot (l := "vrf_verify_unchecked") (by simp) hi
  refine exec_at (infix_of VrfVerifyChecked.b6_in_code (by decide) hp) chk_b6 hwf6 (fun _ _ => rfl)
    (by rw [hpc5, Nat.add_assoc, VrfVerifyChecked.b5_next]) hm6 fun st6 hm6' hpc6 => .done _ ?_
  have hb6_0 : env6.regions[0]? = some (b0, 24) := rfl
  have hsame6 : SameOutside s.dmem st6.data.dmem (InRange b0 16) := fun p hp' => by
    rw [← hd5]
    exact hm6'.get?_mem0 hwf6 fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        (rw [hb6_0] at hb; cases hb; dsimp only at h1 h2
         exact hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)]; omega))
  have hretW6 : BytesAt st6.data.dmem b0
      (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr6.toBitVec)) := by
    have hw := hm6'.bytesAt_write (r := 0) (o := 0) (n := 8) hb6_0 (by omega)
      (v := .retAddr) (fun j hj => findWrite_head hj)
    rw [BitVec.add_zero] at hw
    intro i hi
    have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
    rw [wordBytes_getElem_eq_byteOf retAddr6.toBitVec hi8]
    simpa [Sym.eval, env6, List.getElem_map, List.getElem_range] using hw i (by simp [hi8])
  simp only [PcOk] at hpc6
  refine ⟨hpc6.1, (hm6'.regs .rsp _ rfl).trans (BitVec.add_zero _),
    (keep hm6 hm6' .rdi rfl rfl).trans (hkeep5 .rdi (by decide)),
    (hm6'.regs .rsi _ rfl).trans (hkeep5 .rdx (by decide)),
    (hm6'.regs .rdx _ rfl).trans (hkeep5 .rcx (by decide)),
    hretW6, hsame6, ?_, fun p h => hm6'.kept hwf6 p (by
      show (env6.mem0.get? p).isSome = true
      rw [show env6.mem0 = st5.data.dmem from rfl, hd5]; exact h)⟩
  intro r hr
  cases r <;> try exact absurd hr (by decide)
  all_goals exact (keep hm6 hm6' _ rfl rfl).trans (hkeep5 _ (by decide))

/-- Valid-path epilogue `b7` (`xorl $1, %eax; addq $8, %rsp; retq`), host-polymorphic. -/
private theorem valid_post_raw [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k)
    (s : MachineData) (retAddr : Int64) (expected : Bool)
    (hsp16 : 16 ≤ (rspOf s).toNat) (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hb0Map : Mapped s.dmem (stackBelow s 16) 24)
    (hRetAddr : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {st7 : MachineState}
    (hpc7 : st7.pc = Host.addrOf (k + VrfVerifyChecked.b7Offset))
    (hrsp7 : rspOf st7.data = stackBelow s 16 + 8#64)
    (hrax7 : reg st7.data .rax = if expected then 1#64 else 0#64)
    (hret7Mem : ∀ i < 8, st7.data.dmem.get? (rspOf s + BitVec.ofNat 64 i) = s.dmem.get? (rspOf s + BitVec.ofNat 64 i))
    (hke7 : Kept s.dmem st7.data.dmem) :
    Eventually (step1 Host.exe)
      (fun st8 =>
        st8.pc = retAddr ∧
        rspOf st8.data = rspOf s + 8#64 ∧
        reg st8.data .rax = (if expected then 0#64 else 1#64) ∧
        st8.data.dmem = st7.data.dmem ∧
        Saved st7.data st8.data) st7 := by
  let b0 := stackBelow s 16
  have hb0N : b0.toNat + 16 = (rspOf s).toNat := by
    have := sub_toNat hsp16; change b0.toNat = _ at this; omega
  have hb0Nw : NoWrap b0 24 := by unfold NoWrap; omega
  let env7 := Env.ofMachine st7.data [(b0, 24)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨fun i hi => hke7 _ (hb0Map i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm7 : Match env7 sAfterCall st7.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp7, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerifyChecked.b7_in_code (by decide) hp) chk_b7 hwf7 nofun hpc7 hm7
    fun st8 hm8' hpc8 => .done _ ?_
  have hret7 : env7.load 0 16 8 = retAddr.toBitVec := env_load_ret fun i hi => by
    show st7.data.dmem.get? (b0 + BitVec.ofNat 64 (16 + i)) = some (byteOf retAddr.toBitVec i)
    have haddr : b0 + BitVec.ofNat 64 (16 + i) = rspOf s + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    rw [haddr, hret7Mem i hi, ← wordBytes_getElem_eq_byteOf retAddr.toBitVec hi]
    exact hRetAddr i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
  have hd8 : st8.data.dmem = st7.data.dmem := hm8'.dmem_eq hwf7 (by decide)
  refine ⟨?_, ?_, ?_, hd8, ?_, fun _ h => by rw [hd8]; exact h⟩
  · simp only [PcOk] at hpc8; rw [hpc8]; sym_simp; rw [hret7, Int64.ofBitVec_toBitVec]
  · refine (hm8'.regs .rsp _ rfl).trans ?_
    show b0 + BitVec.ofInt 64 24 = rspOf s + 8#64
    rw [show BitVec.ofInt 64 24 = 16#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · refine (hm8'.regs .rax _ rfl).trans ?_
    change BinOp.apply .xor .W32 (reg st7.data .rax) 1#64 = _
    rw [hrax7, xor1_bool]
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact keep hm7 hm8' _ rfl rfl

/-- Valid-path execution of `vrf_verify_checked` from `s`. -/
private theorem valid_raw [Host] {k : Nat} (hp : Placed VrfVerifyChecked.code k) (hCore : CorePlaced)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (s : MachineData) (retAddr : Int64)
    (hValid : checkedErrorCode (reg s .rdi) (reg s .rsi) (reg s .rcx) (reg s .r8) = none)
    (hpre : VerifyPre checkedStackSize .rdi .rcx ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"]
      pkBytes proofBytes s retAddr) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧
        rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax =
          (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg s .rdx)) ⟨proofBytes⟩ then 0 else 1) ∧
        SameOutside s.dmem finalState.data.dmem (InRange (stackBottom s checkedStackSize) checkedStackSize) ∧
        Saved s finalState.data ∧
        finalState.data.zmms = s.zmms ∧
        finalState.data.df = s.df)
      ⟨s, Labels.label VrfVerifyChecked.entryLabel⟩ := by
  obtain ⟨hrsi40, hrdiNe, hr8_1320, hrcxNe⟩ := checkedErrorCode_none_spec hValid
  obtain ⟨hstk, hRetAddr, hLeafDom, hRoundConsts, hPkBuf, hProofBuf, hgot⟩ := id hpre
  dsimp only [checkedStackSize, vrfStackSize, retAddrSize, stackBottom] at hstk hLeafDom hRoundConsts hPkBuf hProofBuf hgot
  have hsp2576 : 2576 ≤ (rspOf s).toNat := hstk.1
  have hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf s).toNat < 2 ^ 64 := (rspOf s).isLt
  let sb := stackBelow s checkedStackSize
  let b0 := stackBelow s 16
  have hspSb : (rspOf s).toNat = sb.toNat + 2576 := by
    have := sub_toNat hsp2576; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 2560 := by
    have := sub_toNat (a := rspOf s) (n := 16) (by omega); change b0.toNat = _ at this; omega
  have hsbLt : sb.toNat + 2584 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 24 := by unfold NoWrap; omega
  have hsbNw2576 : NoWrap sb 2576 := by unfold NoWrap; omega
  have hb0Map : Mapped s.dmem b0 24 := fun i hi => by
    have := hstk.2.2 (2560 + i) (by show 2560 + i < 2576 + 8; omega)
    rwa [show rspOf s - BitVec.ofNat 64 2576 + BitVec.ofNat 64 (2560 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (2560 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hnoChk : VrfVerifyChecked.code.all noZmmsDf = true := by decide +kernel
  rename_i host
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hsbEq : stackBottom s 2576 = sb := rfl
  have hb0St : stackBelow s 16 = b0 := rfl
  have hpreRun := Eventually.lift_stripZmmsDf
    (@valid_pre_raw (stripZmmsDfHost host) k (hp.toStripZmmsDf hnoChk) s hrsi40 hrdiNe hr8_1320 hrcxNe
      hstk (hL.symm ▸ hgot))
  rw [hL] at hpreRun
  refine Eventually.bind hpreRun fun st6 ⟨⟨hpc6, hrsp6, hrdi6, hrsi6, hrdx6, hret6, hsame6, hsav6⟩, hzmms6, hdf6⟩ => ?_
  rw [hb0St] at hrsp6 hret6 hsame6
  let retAddr6 := @Host.addrOf (stripZmmsDfHost host) (k + VrfVerifyChecked.b6Offset + VrfVerifyChecked.b6.length)
  have hsb6Eq : stackBottom st6.data vrfStackSize = sb := by
    apply BitVec.eq_of_toNat_eq
    change (rspOf st6.data - BitVec.ofNat 64 2560).toNat = sb.toNat
    rw [hrsp6, sub_toNat (by omega)]; omega
  have hliftRo : ∀ {a : BitVec 64} {bs : List UInt8},
      ReadOnlyBuf s.dmem a bs s 2576 → ReadOnlyBuf st6.data.dmem a bs st6.data vrfStackSize := fun {a bs} h => by
    obtain ⟨hb, hnw, hap⟩ := h
    have hnw' : a.toNat + bs.length ≤ 2 ^ 64 := hnw
    have hap' : a.toNat + bs.length ≤ sb.toNat ∨ sb.toNat + 2584 ≤ a.toNat := hap
    refine ⟨fun i hi => ?_, hnw, by dsimp only [vrfStackSize, retAddrSize]; rw [hsb6Eq]; unfold Apart; omega⟩
    rw [hsame6 _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
    exact hb i hi
  have hvvPre : VerifyPre vrfStackSize .rdi .rdx ["memcpy", "memset", "memcmp"]
      pkBytes proofBytes st6.data retAddr6 := by
    unfold VerifyPre; dsimp only [vrfStackSize, retAddrSize]
    refine ⟨⟨by rw [hrsp6]; omega, by rw [hrsp6]; omega, fun i hi => ?_⟩,
      by rw [hrsp6]; exact hret6,
      hliftRo hLeafDom, hliftRo hRoundConsts,
      by rw [show reg st6.data .rdi = reg s .rdi from hrdi6]; exact hliftRo hPkBuf,
      by rw [show reg st6.data .rdx = reg s .rcx from hrdx6]; exact hliftRo hProofBuf,
      ?_⟩
    · show (st6.data.dmem.get? (stackBottom st6.data vrfStackSize + BitVec.ofNat 64 i)).isSome = true
      rw [hsb6Eq]; exact hsav6.2 _ (hstk.2.2 i (by show i < 2576 + 8; omega))
    · have hgot3 := GotAt.symbols hgot (show ["memcpy", "memset", "memcmp"].Sublist ["vrf_verify_unchecked", "memcpy", "memset", "memcmp"] by decide)
      refine GotAt.transport hgot3 (fun l hl i hi => ?_) (fun l hl => ?_) (fun _ _ _ ha => by simp at ha)
      · apply hsame6
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot3.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2584 ≤ (gotAddr l).toNat := (hgot3.1 l hl).2.2.1
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 2584 ≤ (gotAddr l).toNat := (hgot3.1 l hl).2.2.1
        rw [show rspOf st6.data - BitVec.ofNat 64 2560 = sb from hsb6Eq]; unfold Apart; omega
  have hst6Eq : st6 = ⟨st6.data, Labels.label VrfVerify.entryLabel⟩ := by cases st6; congr
  rw [hst6Eq]
  refine Eventually.bind (verify_correct hCore pkBytes proofBytes st6.data retAddr6 hvvPre) fun st7 hpost7 => ?_
  obtain ⟨hpc7, hrsp7, hrax7, hsame7, hsav7, hzmms7, hdf7⟩ := hpost7
  rw [show reg st6.data .rsi = reg s .rdx from hrsi6] at hrax7
  generalize LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg s .rdx)) ⟨proofBytes⟩ = vrfOk at hrax7 ⊢
  rw [hsb6Eq] at hsame7
  dsimp only [vrfStackSize] at hsame7
  have hsame7S : SameOutside s.dmem st7.data.dmem (InRange sb 2576) := fun p hp' => by
    rw [hsame7 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw2576]; omega)),
        hsame6 p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw2576]; omega))]
  have hpc7' : st7.pc = @Host.addrOf (stripZmmsDfHost host) (k + VrfVerifyChecked.b7Offset) := by
    rw [hpc7]; dsimp only [retAddr6]
    rw [Nat.add_assoc, VrfVerifyChecked.b6_next]
  have hpostRun := Eventually.lift_stripZmmsDf
    (@valid_post_raw (stripZmmsDfHost host) k (hp.toStripZmmsDf hnoChk) s retAddr
      vrfOk (by omega) hsp8 hb0Map hRetAddr st7 hpc7' (by rw [hrsp7, hrsp6]) hrax7
      (fun i hi => hsame7S _ (by rw [inRange_iff hsbNw2576, add_toNat (by omega)]; omega))
      (fun p h => hsav7.2 p (hsav6.2 p h)))
  refine Eventually.mono hpostRun fun st8 ⟨⟨hpc8, hrsp8, hrax8, hd8, hsav8⟩, hz8, hdf8⟩ =>
    ⟨hpc8, hrsp8, hrax8, fun p hp' => by rw [hd8]; exact hsame7S p hp',
     ⟨fun r hr => (hsav8.1 r hr).trans ((hsav7.1 r hr).trans (hsav6.1 r hr)),
      fun p hp' => hsav8.2 p (hsav7.2 p (hsav6.2 p hp'))⟩,
     hz8.trans (hzmms7.trans hzmms6), hdf8.trans (hdf7.trans hdf6)⟩

/-- **Memory-confined valid execution of x86-64 `vrf_verify_checked`**. -/
theorem verify_checked_valid_confined : VerifyCheckedValidConfined := by
  intro _ ⟨_, hChk⟩ hCore pkBytes proofBytes initState retAddr hValid hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    valid_raw hChk hCore pkBytes proofBytes _ retAddr hValid (verifyPre_restrict hpre)⟩

end

end EthVRF.Proofs.X64.VrfVerifyChecked

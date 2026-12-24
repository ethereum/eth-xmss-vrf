module

public import EthXmss.Statements.Arm
public import EthXmss.Statements.BinaryArm
public import EthXmss.Proofs.Elf.Binary.Arm
public import EthXmss.Proofs.Elf.Arm.Data
public import EthXmss.Proofs.NativeRustcArm.Xmss
public import EthXmss.Proofs.NativeRustcArm.Wrapper.Xmss.Proof
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Root theorem witness for the AArch64 leanXMSS verifier

Proves `xmss_verify`, `xmss_verify_bool`, `xmss_verify_checked`, and `linked_elf_verify_confined`
under Lean's three standard axioms.
-/

public section

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm
open NativeRustcArm NativeRustcArm.BinaryBridge

/-- The first 16 bytes of the table rustc's data holds at the framed context's label are those of
the model's `FRAME`. -/
private theorem framedContextBytes_eq : framedContextBytes = NativeRustc.Xmss.frame.take 16 :=
  congrArg (·.take 16) (tableAt_of_dataAt XmssVerifyProof.framedContext_data)

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : NativeRustcArm.SameOutside (NativeRustc.restrictMemory initDmem regs) d₁' P) :
    NativeRustcArm.SameOutside initDmem d₂ P := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hsub := NativeRustc.restrictMemory_sub initDmem regs p b hd0
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, hsub]

private theorem frame_memKept {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂) :
    NativeRustcArm.Kept initDmem d₂ := by
  intro p hp
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none =>
    rw [hframe.out p hd0]
    exact hp
  | some b =>
    cases hd1 : d₁'.get? p with
    | none =>
      have hnone := (hframe.dom p).mp hd1
      rw [hd0] at hnone
      cases hnone
    | some b' =>
      rw [hframe.sub p b' hd1]
      rfl

private theorem frame_dmemUnchanged {initDmem d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem
      (NativeRustc.restrictMemory initDmem regs) d₂) :
    NativeRustcArm.SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, NativeRustc.restrictMemory_sub initDmem regs p b hd0]

/-- **Confinement and full-memory correctness of AArch64 `xmss_verify`.** -/
theorem xmss_verify : VerifyConfined ∧ VerifyCorrect := by
  refine ⟨?_, ?_⟩
  · intro _ ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_confined hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf
  · intro _ ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    exact XmssVerifier.verify_correct hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize
      hpHash pkBytes msgBytes sigBytes initState hStackOk hRoundConsts hFramedContext hPkBuf
      hMsgBuf hSigBuf

/-- **Confinement and full-memory correctness of AArch64 `xmss_verify_bool`.** -/
theorem xmss_verify_bool : WrapperBoolConfined ∧ WrapperBoolCorrect := by
  refine ⟨?_, ?_⟩
  · intro _ ⟨_, hpBool⟩
      ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    exact Wrapper.Xmss.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  · intro _ ⟨_, hpBool⟩
      ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_bool_confined hpBool hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Confinement and full-memory correctness of AArch64 `xmss_verify_checked` (invalid and valid inputs).** -/
theorem xmss_verify_checked :
    WrapperCheckedInvalid ∧ WrapperCheckedInvalidCorrect ∧
    WrapperCheckedValidConfined ∧ WrapperCheckedValidCorrect := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ ⟨_, hpChk⟩ initState errCode _ hErr
    exact Wrapper.Xmss.verify_checked_invalid hpChk initState errCode hErr
  · intro _ ⟨_, hpChk⟩ initState errCode _ hErr
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_invalid hpChk initState errCode hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  · intro _ ⟨_, hpChk⟩
      ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState hValid
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    exact Wrapper.Xmss.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
  · intro _ ⟨_, hpChk⟩
      ⟨⟨_, hpVerify⟩, ⟨_, hpMemcpy⟩, ⟨_, hpMemset⟩, ⟨_, hpKeccakF⟩, ⟨_, hpUpdate⟩, ⟨_, hpFinalize⟩, ⟨_, hpHash⟩⟩
      pkBytes msgBytes sigBytes initState hValid
      ⟨_, hStackOk, hRoundConsts, hFramedContext, hPkBuf, hMsgBuf, hSigBuf⟩
    rw [framedContextBytes_eq] at hFramedContext
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_valid_confined hpChk hpVerify hpMemcpy hpMemset hpKeccakF hpUpdate hpFinalize hpHash pkBytes msgBytes sigBytes
      initState hValid hStackOk hRoundConsts hFramedContext hPkBuf hMsgBuf hSigBuf
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Linked-ELF binary end theorem (AArch64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyArmElf` accepts against `xmssArmElfSpecFor mode` satisfies, on `mkArmHost`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linked_elf_verify_confined (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : NativeRustcArm.Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  have hlen : 7 ≤ (xmssArmElfSpecFor mode).codeFns.length := by cases mode <;> decide
  have hCore : CorePlaced :=
    { verify   := hPlaced 0 (by omega)
      memcpy   := hPlaced 1 (by omega)
      memset   := hPlaced 2 (by omega)
      keccakF  := hPlaced 3 (by omega)
      update   := hPlaced 4 (by omega)
      finalize := hPlaced 5 (by omega)
      hash     := hPlaced 6 (by omega) }
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hFc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  refine ⟨hRc, hFc, xmss_verify.1 hCore, ?_⟩
  -- The wrappers follow the seven core functions in `codeFns`, in the order `bool`, `checked`.
  cases mode with
  | none => trivial
  | bool =>
    exact xmss_verify_bool.1 (hPlaced 7 (by decide)) hCore
  | checked =>
    have hChecked := hPlaced 7 (by decide)
    exact ⟨xmss_verify_checked.1 hChecked, xmss_verify_checked.2.2.1 hChecked hCore⟩
  | all =>
    have hBool := hPlaced 7 (by decide)
    have hChecked := hPlaced 8 (by decide)
    exact ⟨xmss_verify_bool.1 hBool hCore,
      xmss_verify_checked.1 hChecked,
      xmss_verify_checked.2.2.1 hChecked hCore⟩

variable [NativeRustcArm.Host] in
/-- The address after the program's last directive is outside the placed code of every function
that ends in an instruction: a state whose return address it is meets `RetOutside`. -/
theorem retOutside_of_end {m : MachineData} {Fs : List (List Directive)}
    (hm : retOf m = NativeRustcArm.Host.addrOf NativeRustcArm.Host.prog.length)
    (hFs : ∀ F ∈ Fs, ∃ i, F.getLast? = some (.instr i)) : RetOutside m Fs := by
  intro F hF k ⟨⟨t, ht⟩, _⟩ j hj heq
  obtain ⟨i, hi⟩ := hFs F hF
  rw [hm] at heq
  -- Equal addresses are equal offsets, and the last instruction of `F` has a positive size.
  have hsz := NativeRustcArm.Host.sizeBefore_eq_of_addrOf_eq heq
  have hlen : k + F.length ≤ NativeRustcArm.Host.prog.length := by
    have := congrArg List.length ht
    simp only [List.length_drop, List.length_append] at this
    omega
  have hlast : NativeRustcArm.Host.prog[k + (F.length - 1)]? = some (.instr i) := by
    have h : (NativeRustcArm.Host.prog.drop k)[F.length - 1]? = some (.instr i) := by
      rw [← ht, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hi
    simpa [List.getElem?_drop] using h
  have hc := NativeRustcArm.Host.exe_getElem? (k + (F.length - 1))
  rw [hlast] at hc
  have hs := Kraken.Executable.sizeBefore_succ (e := NativeRustcArm.Host.exe) hc
  have hpos : 0 < NativeRustcArm.Host.layout.size (.instr i) (k + (F.length - 1)) :=
    NativeRustcArm.Host.layout.instrSize_pos _
  have h1 := Kraken.Executable.sizeBefore_mono NativeRustcArm.Host.exe
    (show k + j ≤ k + (F.length - 1) by omega)
  have h2 := Kraken.Executable.sizeBefore_mono NativeRustcArm.Host.exe
    (show k + (F.length - 1) + 1 ≤ NativeRustcArm.Host.prog.length by omega)
  dsimp only at hs
  omega

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.xmss_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.xmss_verify

/-- info: 'XmssAsm.Arm.xmss_verify_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.xmss_verify_bool

/-- info: 'XmssAsm.Arm.xmss_verify_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.xmss_verify_checked

/-- info: 'XmssAsm.Arm.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.linked_elf_verify_confined

end

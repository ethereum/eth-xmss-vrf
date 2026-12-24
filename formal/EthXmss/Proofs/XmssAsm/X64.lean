module

public import EthXmss.Statements.X64
public import EthXmss.Statements.BinaryX64
public import EthXmss.Proofs.Elf.Binary.X64
public import EthXmss.Proofs.NativeRustcX64.Xmss
public import EthXmss.Proofs.NativeRustcX64.Wrapper.Xmss.Proof
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Root theorem witness for the x86-64 leanXMSS verifier

Proves `xmss_verify`, `xmss_verify_bool`, `xmss_verify_checked`, and `linked_elf_verify_confined`
under Lean's three standard axioms.
-/

public section

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64
open NativeRustcX64 NativeRustcX64.BinaryBridge

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hframe : NativeRustc.MemFrame (NativeRustc.restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : NativeRustcX64.SameOutside (NativeRustc.restrictMemory initDmem regs) d₁' P) :
    NativeRustcX64.SameOutside initDmem d₂ P := by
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
    NativeRustcX64.Kept initDmem d₂ := by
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
    NativeRustcX64.SameOutside initDmem d₂ (fun _ => False) := by
  intro p _
  cases hd0 : (NativeRustc.restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    rw [hframe.sub p b hd0, NativeRustc.restrictMemory_sub initDmem regs p b hd0]

/-- **Confinement and full-memory correctness of x86-64 `xmss_verify`.** -/
theorem xmss_verify : VerifyConfined ∧ VerifyCorrect := by
  refine ⟨?_, ?_⟩
  · intro _ ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    exact XmssVerifier.verify_confined hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
      hSigBuf hGotSlots
  · intro _ ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    exact XmssVerifier.verify_correct hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize hHash
      pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf hMsgBuf
      hSigBuf hGotSlots

/-- **Confinement and full-memory correctness of x86-64 `xmss_verify_bool`.** -/
theorem xmss_verify_bool : WrapperBoolConfined ∧ WrapperBoolCorrect := by
  refine ⟨?_, ?_⟩
  · intro _ ⟨_, hBool⟩
      ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    exact Wrapper.Xmss.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF hUpdate hFinalize
      hHash pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr hRoundConsts hPkBuf
      hMsgBuf hSigBuf hGotSlots
  · intro _ ⟨_, hBool⟩
      ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_bool_confined hBool hVerify hMemcpy hMemset hKeccakF
      hUpdate hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hStackOk hRetAddr
      hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- **Confinement and full-memory correctness of x86-64 `xmss_verify_checked` (invalid and valid inputs).** -/
theorem xmss_verify_checked :
    WrapperCheckedInvalid ∧ WrapperCheckedInvalidCorrect ∧
    WrapperCheckedValidConfined ∧ WrapperCheckedValidCorrect := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ ⟨_, hChk⟩ initState retAddr errCode hsp8 hRetAddr hErr
    exact Wrapper.Xmss.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
  · intro _ ⟨_, hChk⟩ initState retAddr errCode hsp8 hRetAddr hErr
    have ⟨_, hev⟩ :=
      Wrapper.Xmss.verify_checked_invalid hChk initState retAddr errCode hsp8 hRetAddr hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hdmem, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    have hd1 : d₁' = NativeRustc.restrictMemory initState.dmem
        [(rspOf initState, XmssVerifier.retAddrSize)] := hdmem
    subst hd1
    exact ⟨hpc, hrsp, hrax, frame_dmemUnchanged hframe,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  · intro _ ⟨_, hChk⟩
      ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr hValid
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    exact Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset hKeccakF hUpdate
      hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hValid hStackOk hRetAddr
      hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
  · intro _ ⟨_, hChk⟩
      ⟨⟨_, hVerify⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩, ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFinalize⟩, ⟨_, hHash⟩⟩
      pkBytes msgBytes sigBytes initState retAddr hValid
      ⟨hStackOk, hRetAddr, hRoundConsts, hPkBuf, hMsgBuf, hSigBuf, hGotSlots⟩
    have ⟨_, hev⟩ := Wrapper.Xmss.verify_checked_valid_confined hChk hVerify hMemcpy hMemset
      hKeccakF hUpdate hFinalize hHash pkBytes msgBytes sigBytes initState retAddr hValid hStackOk
      hRetAddr hRoundConsts hPkBuf hMsgBuf hSigBuf hGotSlots
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- **Linked-ELF binary end theorem (x86-64)**: for every wrapper mode `mode`, any raw ELF64 byte
array that `verifyX64Elf` accepts against `xmssX64ElfSpecFor mode` satisfies, on `mkX64Host`, the
conclusions of `VerifyConfined` and of the confined theorems of the wrappers that `mode` includes. -/
theorem linked_elf_verify_confined (mode : WrapperMode) : LinkedElfVerifyConfined mode := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  have hlen : 7 ≤ (xmssX64ElfSpecFor mode).codeFns.length := by cases mode <;> decide
  have hCore : CorePlaced :=
    { verify   := hPlaced 0 (by omega)
      memcpy   := hPlaced 1 (by omega)
      memset   := hPlaced 2 (by omega)
      keccakF  := hPlaced 3 (by omega)
      update   := hPlaced 4 (by omega)
      finalize := hPlaced 5 (by omega)
      hash     := hPlaced 6 (by omega) }
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  refine ⟨hRc, xmss_verify.1 hCore, ?_⟩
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

end XmssAsm.X64

/-- info: 'XmssAsm.X64.xmss_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.xmss_verify

/-- info: 'XmssAsm.X64.xmss_verify_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.xmss_verify_bool

/-- info: 'XmssAsm.X64.xmss_verify_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.xmss_verify_checked

/-- info: 'XmssAsm.X64.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linked_elf_verify_confined

end

module

public import EthXmss.Statements.Arm
public import EthXmss.Statements.BinaryArm
public import EthXmss.Proofs.Elf.Binary.Arm
public import EthXmss.Proofs.Arm.XmssVerify
public import EthXmss.Proofs.Common.Util
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Root theorem witness for the AArch64 leanXMSS verifier

Proves `xmss_verify` and `linked_elf_verify_confined` under Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace XmssAsm.Arm

open XmssAsm.Statement XmssAsm.Statement.Arm XmssAsm.Statement.BinaryArm
open EthXmss.Model.Arm EthXmss.Model.Arm.BinaryBridge
open EthXmss.Proofs.Arm.XmssVerify EthXmss.Proofs.Common

/-- **Confinement and full-memory correctness of AArch64 `xmss_verify` (invalid and valid inputs).** -/
theorem xmss_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧
    VerifyValidConfined ∧ VerifyValidCorrect := by
  refine ⟨verify_invalid, ?_, verify_valid_confined, verify_valid_correct⟩
  intro _ hp initState errCode hErr
  have ⟨_, hev⟩ := verify_invalid hp initState errCode hErr
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
  have hd1 : d₁' = EthXmss.Model.restrictMemory initState.dmem [] := hdmem
  subst hd1
  exact ⟨hpc, hx0, frame_dmemUnchanged hframe,
    ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Linked-ELF binary end theorem (AArch64)**: any raw ELF64 byte array that `verifyArmElf`
accepts against `xmssArmElfSpec` satisfies, on `mkArmHost`, the confined verification theorems for
`xmss_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  have hCore : CorePlaced :=
    { verify      := hPlaced 0 (by decide)
      verifyBytes := hPlaced 1 (by decide)
      memcmp      := hPlaced 2 (by decide)
      memcpy      := hPlaced 3 (by decide)
      memset      := hPlaced 4 (by decide)
      keccakF     := hPlaced 5 (by decide)
      update      := hPlaced 6 (by decide)
      finalize    := hPlaced 7 (by decide)
      hash        := hPlaced 8 (by decide) }
  have hFr := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hRc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  exact ⟨hFr, hRc, xmss_verify.1 hCore.verify, xmss_verify.2.2.1 hCore⟩

end XmssAsm.Arm

/-- info: 'XmssAsm.Arm.xmss_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.xmss_verify

/-- info: 'XmssAsm.Arm.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.Arm.linked_elf_verify_confined

end

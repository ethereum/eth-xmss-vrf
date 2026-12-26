module

public import EthVRF.Statements.Arm
public import EthVRF.Statements.BinaryArm
public import EthXmss.Proofs.Elf.Binary.Arm
public import EthVRF.Proofs.Arm.VrfVerify
public import EthVRF.Proofs.Arm.VrfVerifyChecked
public import EthVRF.Proofs.Common.Util
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Root theorem witness for the AArch64 leanVRF verifier

Proves `vrf_verify`, `vrf_verify_checked`, and `linked_elf_verify_confined` under Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace VrfAsm.Arm

open VrfAsm.Statement VrfAsm.Statement.Arm VrfAsm.Statement.BinaryArm
open EthXmss.Model.Arm EthXmss.Model.Arm.BinaryBridge
open EthVRF.Proofs.Arm.VrfVerify EthVRF.Proofs.Arm.VrfVerifyChecked EthVRF.Proofs.Common

/-- **Confinement and full-memory correctness of AArch64 `vrf_verify`.** -/
theorem vrf_verify : VerifyConfined ∧ VerifyCorrect :=
  ⟨verify_confined, verify_correct⟩

/-- **Confinement and full-memory correctness of AArch64 `vrf_verify_checked` (invalid and valid inputs).** -/
theorem vrf_verify_checked :
    VerifyCheckedInvalid ∧ VerifyCheckedInvalidCorrect ∧
    VerifyCheckedValidConfined ∧ VerifyCheckedValidCorrect := by
  refine ⟨verify_checked_invalid, ?_, verify_checked_valid_confined, ?_⟩
  · intro _ hChk initState errCode hErr
    have ⟨_, hev⟩ := verify_checked_invalid hChk initState errCode hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = EthXmss.Model.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  · intro _ hChk hCore pkBytes proofBytes initState hValid hpre
    have ⟨_, hev⟩ := verify_checked_valid_confined hChk hCore pkBytes proofBytes initState hValid hpre
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Linked-ELF binary end theorem (AArch64)**: any raw ELF64 byte array that `verifyArmElf`
accepts against `vrfArmElfSpec` satisfies, on `mkArmHost`, the confined verification theorems for
`vrf_verify` and `vrf_verify_checked`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  have hCore : CorePlaced :=
    { verify   := hPlaced 0 (by decide)
      memcmp   := hPlaced 1 (by decide)
      memcpy   := hPlaced 2 (by decide)
      memset   := hPlaced 3 (by decide)
      keccakF  := hPlaced 4 (by decide)
      update   := hPlaced 5 (by decide)
      shake256 := hPlaced 6 (by decide) }
  have hChecked := hPlaced 7 (by decide)
  have hLd := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hRc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  exact ⟨hLd, hRc, vrf_verify.1 hCore,
    vrf_verify_checked.1 hChecked,
    vrf_verify_checked.2.2.1 hChecked hCore⟩

end VrfAsm.Arm

/-- info: 'VrfAsm.Arm.vrf_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.Arm.vrf_verify

/-- info: 'VrfAsm.Arm.vrf_verify_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.Arm.vrf_verify_checked

/-- info: 'VrfAsm.Arm.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.Arm.linked_elf_verify_confined

end

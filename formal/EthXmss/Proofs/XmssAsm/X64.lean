module

public import EthXmss.Statements.X64
public import EthXmss.Statements.BinaryX64
public import EthXmss.Proofs.Elf.Binary.X64
public import EthXmss.Proofs.X64.XmssVerify
public import EthXmss.Proofs.Common.Util
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Root theorem witness for the x86-64 leanXMSS verifier

Proves `xmss_verify` and `linked_elf_verify_confined` under Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace XmssAsm.X64

open XmssAsm.Statement XmssAsm.Statement.X64 XmssAsm.Statement.BinaryX64
open EthXmss.Model.X64 EthXmss.Model.X64.BinaryBridge
open EthXmss.Proofs.X64.XmssVerify EthXmss.Proofs.Common

/-- **Confinement and full-memory correctness of x86-64 `xmss_verify` (invalid and valid inputs).** -/
theorem xmss_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧
    VerifyValidConfined ∧ VerifyValidCorrect := by
  refine ⟨verify_invalid, ?_, verify_valid_confined, verify_valid_correct⟩
  intro _ hp initState retAddr errCode hsp8 hRetAddr hErr
  have ⟨_, hev⟩ := verify_invalid hp initState retAddr errCode hsp8 hRetAddr hErr
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hdmem, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  have hd1 : d₁' = EthXmss.Model.restrictMemory initState.dmem [(rspOf initState, retAddrSize)] := hdmem
  subst hd1
  exact ⟨hpc, hrsp, hrax, frame_dmemUnchanged hframe,
    ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array that `verifyX64Elf`
accepts against `xmssX64ElfSpec` satisfies, on `mkX64Host`, the confined verification theorems for
`xmss_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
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
  have hRc := congrArg Int64.toBitVec (hRodata 0 (show 0 < 1 by decide))
  exact ⟨hRc, xmss_verify.1 hCore.verify, xmss_verify.2.2.1 hCore⟩

end XmssAsm.X64

/-- info: 'XmssAsm.X64.xmss_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.xmss_verify

/-- info: 'XmssAsm.X64.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms XmssAsm.X64.linked_elf_verify_confined

end

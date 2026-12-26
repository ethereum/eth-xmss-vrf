module

public import EthVRF.Statements.Arm
public import EthXmss.Elf.Arm

/-!
# Linked-ELF binary verification statement for AArch64 leanVRF

Specifies `vrfArmElfSpec` (all 8 proved functions, the 2 `.rodata` tables, hidden-symbol
`.dynsym` non-export, and zero external/dead labels) and states `LinkedElfVerifyConfined`.
-/

@[expose] public section

namespace VrfAsm.Statement.BinaryArm

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.BinaryBridge
open EthVRF.Asm.Arm.Vrf VrfAsm.Statement VrfAsm.Statement.Arm

/-- Binary ELF64 specification for AArch64 `vrf_verify` and `vrf_verify_checked`. -/
def vrfArmElfSpec : ArmElfSpec where
  codeFns :=
    [ (VrfVerify.entryLabel, VrfVerify.code),
      (Memcmp.entryLabel, Memcmp.code),
      (Memcpy.entryLabel, Memcpy.code),
      (Memset.entryLabel, Memset.code),
      (KeccakF.entryLabel, KeccakF.code),
      (Update.entryLabel, Update.code),
      (Shake256.entryLabel, Shake256.code),
      (VrfVerifyChecked.entryLabel, VrfVerifyChecked.code) ]
  rodataSecs :=
    [ (leafDomainLabel, leafDomainBytes),
      (roundConstsLabel, roundConstsBytes) ]
  hiddenSyms :=
    let base := [ VrfVerify.entryLabel, VrfVerifyChecked.entryLabel ]
    base ++ base.map (fun s => "__eth_vrf_proved_" ++ s)
  allowExt := fun _ => false

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyArmElf` against `vrfArmElfSpec` (with `allowAdrpRelax = false`; CLI
`--allow-aarch64-adrp-relax` falls outside this theorem), `mkArmHost` (at unshifted ELF virtual
addresses, `loadBias = 0`) places the `.rodata` labels at `lay.rodataAddrs[0..1]` and satisfies
`VerifyConfinedOn`, `VerifyCheckedInvalidOn`, and `VerifyCheckedValidConfinedOn`.

Its proof uses only the structural part of acceptance (`verifyArmElf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata` and segment checks is enforced by the executable
validator `verifyArmElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf vrfArmElfSpec elfBytes lay = .ok ()),
    letI : EthXmss.Model.Arm.Host := mkArmHost vrfArmElfSpec lay (verifyArmElf_structuralOk hok)
    (leafDomainAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn ∧ VerifyCheckedInvalidOn ∧ VerifyCheckedValidConfinedOn

end VrfAsm.Statement.BinaryArm

end

module

public import EthXmss.Statements.Arm
public import EthXmss.Elf.Arm

/-!
# Linked-ELF binary verification statement for AArch64 leanXMSS

Specifies `xmssArmElfSpec` (all 9 proved functions, the 2 `.rodata` tables, hidden-symbol
`.dynsym` non-export, and zero external/dead labels) and states `LinkedElfVerifyConfined`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryArm

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.BinaryBridge
open EthXmss.Asm.Arm.Xmss XmssAsm.Statement XmssAsm.Statement.Arm

/-- Binary ELF64 specification for AArch64 `xmss_verify`. -/
def xmssArmElfSpec : ArmElfSpec where
  codeFns :=
    [ (XmssVerify.entryLabel, XmssVerify.code),
      (VerifyBytes.entryLabel, VerifyBytes.code),
      (Memcmp.entryLabel, Memcmp.code),
      (Memcpy.entryLabel, Memcpy.code),
      (Memset.entryLabel, Memset.code),
      (KeccakF.entryLabel, KeccakF.code),
      (Update.entryLabel, Update.code),
      (Finalize.entryLabel, Finalize.code),
      (Hash.entryLabel, Hash.code) ]
  rodataSecs :=
    [ (roundConstsLabel, roundConstsBytes),
      (framedContextLabel, framedContextBytes) ]
  hiddenSyms :=
    let base := [ XmssVerify.entryLabel ]
    base ++ base.map (fun s => "__eth_xmss_proved_" ++ s)
  allowExt := fun _ => false

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyArmElf` against `xmssArmElfSpec`, `mkArmHost` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the `.rodata` labels at `lay.rodataAddrs[0..1]` and satisfies
`VerifyInvalidOn` and `VerifyValidConfinedOn`.

Its proof uses only the structural part of acceptance (`verifyArmElf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata` and segment checks is enforced by the executable
validator `verifyArmElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf xmssArmElfSpec elfBytes lay = .ok ()),
    letI : EthXmss.Model.Arm.Host := mkArmHost xmssArmElfSpec lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (framedContextAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyInvalidOn ∧ VerifyValidConfinedOn

end XmssAsm.Statement.BinaryArm

end

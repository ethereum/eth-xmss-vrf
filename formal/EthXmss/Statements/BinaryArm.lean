module

public import EthXmss.Statements.Arm
public import EthXmss.Elf.Arm
public import EthXmss.Asm.Arm.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for AArch64 leanXMSS

Specifies `xmssArmElfSpecFor` (the 7 proved core functions plus the bindings wrappers selected by
`WrapperMode`, the 2 `.rodata` tables, hidden-symbol `.dynsym` non-export, and unreachable panic
labels `deadLabels`) and states `LinkedElfVerifyConfined mode`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryArm

open NativeRustc NativeRustcArm NativeRustcArm.BinaryBridge
open XmssAsm.Statement XmssAsm.Statement.Arm

/-- Unreachable panic entries and panic-only data referenced by the proved code; a linked ELF may
place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label,
    Xmss.Symbols.rodata1Label,
    Xmss.Symbols.rodata2Label,
    Xmss.Symbols.rodata3Label,
    Xmss.Symbols.rodata4Label,
    Xmss.Symbols.rodata5Label ]

/-- Binary ELF64 specification for AArch64 `xmss_verify` plus the requested bindings wrappers. -/
def xmssArmElfSpecFor (mode : WrapperMode) : ArmElfSpec where
  codeFns :=
    [ (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code) ] ++
    match mode with
    | .none => []
    | .bool => [ (Wrapper.XmssBool.entryLabel, Wrapper.XmssBool.code) ]
    | .checked => [ (Wrapper.XmssChecked.entryLabel, Wrapper.XmssChecked.code) ]
    | .all =>
      [ (Wrapper.XmssBool.entryLabel, Wrapper.XmssBool.code),
        (Wrapper.XmssChecked.entryLabel, Wrapper.XmssChecked.code) ]
  rodataSecs :=
    [ (NativeRustcArm.roundConstantsLabel, roundConstsBytes),
      (framedContextLabel, framedContextTable) ]
  hiddenSyms :=
    let base :=
      match mode with
      | .none => [ Xmss.XmssVerify.entryLabel ]
      | .bool => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssBool.entryLabel ]
      | .checked => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssChecked.entryLabel ]
      | .all => [ Xmss.XmssVerify.entryLabel, Wrapper.XmssBool.entryLabel, Wrapper.XmssChecked.entryLabel ]
    base ++ base.map (fun s => "__leanvm_proved_" ++ s)
  allowExt := fun l => deadLabels.contains l

/-- Confined wrapper conclusions on `Host` for `mode`. -/
def WrapperTheoremsOn [NativeRustcArm.Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for AArch64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyArmElf` against `xmssArmElfSpecFor mode`, `mkArmHost` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the `.rodata` labels at `lay.rodataAddrs[0..1]` and satisfies
`VerifyConfinedOn` and `WrapperTheoremsOn mode`.

Its proof uses only the structural part of acceptance (`verifyArmElf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata` and segment checks is enforced by the executable
validator `verifyArmElfBytes`. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : ArmElfLayout)
    (hok : verifyArmElf (xmssArmElfSpecFor mode) elfBytes lay = .ok ()),
    letI : NativeRustcArm.Host := mkArmHost (xmssArmElfSpecFor mode) lay (verifyArmElf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (framedContextAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end XmssAsm.Statement.BinaryArm

end

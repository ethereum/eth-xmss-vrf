module

public import EthXmss.Statements.X64
public import EthXmss.Elf.X64
public import EthXmss.Asm.X64.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for x86-64 leanXMSS

Specifies `xmssX64ElfSpecFor` (the 7 proved core functions plus the bindings wrappers selected by
`WrapperMode`, the round-constants `.rodata` table, RELRO-protected GOT slots, hidden-symbol
`.dynsym` non-export, and unreachable panic labels `deadLabels`) and states
`LinkedElfVerifyConfined mode`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open EthXmss.Protocol.KeccakHash XmssAsm.Statement XmssAsm.Statement.X64

/-- Unreachable panic entries referenced by the proved code; a linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label ]

/-- Binary ELF64 specification for x86-64 `xmss_verify` plus the requested bindings wrappers. -/
def xmssX64ElfSpecFor (mode : WrapperMode) : X64ElfSpec where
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
  rodataSecs := [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
  gotSyms :=
    match mode with
    | .none => [ Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
    | .bool | .checked | .all =>
      [ Xmss.XmssVerify.entryLabel, Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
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
def WrapperTheoremsOn [Host] : WrapperMode → Prop
  | .none => True
  | .bool => WrapperBoolConfinedOn
  | .checked => WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn
  | .all => WrapperBoolConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyX64Elf` against `xmssX64ElfSpecFor mode`, `mkX64Host` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the round-constants label at `lay.rodataAddrs[0]` and satisfies
`VerifyConfinedOn` and `WrapperTheoremsOn mode`.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata`, GOT, and segment checks is enforced by the
executable validator `verifyX64ElfBytes`. -/
def LinkedElfVerifyConfined (mode : WrapperMode) : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf (xmssX64ElfSpecFor mode) elfBytes lay = .ok ()),
    letI : Host := mkX64Host (xmssX64ElfSpecFor mode) lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperTheoremsOn mode

end XmssAsm.Statement.BinaryX64

end

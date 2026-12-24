module

public import EthXmss.Statements.X64
public import EthXmss.Elf.X64
public import EthXmss.Asm.X64.Code.Xmss.Names

/-!
# Linked-ELF binary verification statement for x86-64 leanXMSS

Specifies `xmssX64ElfSpec` (the 7 proved core functions plus `xmss_verify_checked`, the
round-constants `.rodata` table, RELRO-protected GOT slots, hidden-symbol `.dynsym` non-export,
and unreachable panic labels `deadLabels`) and states `LinkedElfVerifyConfined`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryX64

open NativeRustc NativeRustcX64 NativeRustcX64.BinaryBridge
open EthXmss.Protocol.KeccakHash XmssAsm.Statement XmssAsm.Statement.X64

/-- Unreachable panic entries referenced by the proved code; a linked ELF may place them anywhere. -/
def deadLabels : List String :=
  [ Xmss.Symbols.trap0Label,
    Xmss.Symbols.trap1Label ]

/-- Binary ELF64 specification for x86-64 `xmss_verify` and the `xmss_verify_checked` wrapper. -/
def xmssX64ElfSpec : X64ElfSpec where
  codeFns :=
    [ (Xmss.XmssVerify.entryLabel, Xmss.XmssVerify.code),
      (Common.Memcpy.entryLabel, Common.Memcpy.code),
      (Common.Memset.entryLabel, Common.Memset.code),
      (Common.KeccakF.entryLabel, Common.KeccakF.code),
      (Common.Update.entryLabel, Common.Update.code),
      (Common.Finalize.entryLabel, Common.Finalize.code),
      (Common.Hash.entryLabel, Common.Hash.code),
      (Wrapper.XmssChecked.entryLabel, Wrapper.XmssChecked.code) ]
  rodataSecs := [ (NativeRustcX64.roundConstantsLabel, roundConstsBytes) ]
  gotSyms := [ Xmss.XmssVerify.entryLabel, Common.Memcpy.entryLabel, Common.Memset.entryLabel ]
  hiddenSyms :=
    let base := [ Xmss.XmssVerify.entryLabel, Wrapper.XmssChecked.entryLabel ]
    base ++ base.map (fun s => "__eth_xmss_proved_" ++ s)
  allowExt := fun l => deadLabels.contains l

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyX64Elf` against `xmssX64ElfSpec`, `mkX64Host` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the round-constants label at `lay.rodataAddrs[0]` and satisfies
`VerifyConfinedOn`, `WrapperCheckedInvalidOn`, and `WrapperCheckedValidConfinedOn`.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata`, GOT, and segment checks is enforced by the
executable validator `verifyX64ElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf xmssX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host xmssX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyConfinedOn ∧ WrapperCheckedInvalidOn ∧ WrapperCheckedValidConfinedOn

end XmssAsm.Statement.BinaryX64

end

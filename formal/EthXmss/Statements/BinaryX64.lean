module

public import EthXmss.Statements.X64
public import EthXmss.Elf.X64

/-!
# Linked-ELF binary verification statement for x86-64 leanXMSS

Specifies `xmssX64ElfSpec` (all 9 proved functions, the Keccak round-constants `.rodata` table,
RELRO-protected GOT slots, hidden-symbol `.dynsym` non-export, and zero external/dead labels)
and states `LinkedElfVerifyConfined`.
-/

@[expose] public section

namespace XmssAsm.Statement.BinaryX64

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.BinaryBridge
open EthXmss.Asm.X64.Xmss XmssAsm.Statement XmssAsm.Statement.X64

/-- Binary ELF64 specification for x86-64 `xmss_verify`. -/
def xmssX64ElfSpec : X64ElfSpec where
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
  rodataSecs := [ (roundConstsLabel, roundConstsBytes) ]
  gotSyms := [ Memcpy.entryLabel, Memset.entryLabel, Memcmp.entryLabel ]
  hiddenSyms :=
    let base := [ XmssVerify.entryLabel ]
    base ++ base.map (fun s => "__eth_xmss_proved_" ++ s)
  allowExt := fun _ => false

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyX64Elf` against `xmssX64ElfSpec`, `mkX64Host` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the round-constants label at `lay.rodataAddrs[0]` and satisfies
`VerifyInvalidOn` and `VerifyValidConfinedOn`.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata`, GOT, and segment checks is enforced by the
executable validator `verifyX64ElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf xmssX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host xmssX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    VerifyInvalidOn ∧ VerifyValidConfinedOn

end XmssAsm.Statement.BinaryX64

end

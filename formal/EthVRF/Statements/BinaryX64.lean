module

public import EthVRF.Statements.X64
public import EthXmss.Elf.X64

/-!
# Linked-ELF binary verification statement for x86-64 leanVRF

Specifies `vrfX64ElfSpec` (all 8 proved functions, the 2 `.rodata` tables, RELRO-protected GOT
slots, hidden-symbol `.dynsym` non-export, and zero external/dead labels) and states
`LinkedElfVerifyConfined`.
-/

@[expose] public section

namespace VrfAsm.Statement.BinaryX64

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.BinaryBridge
open EthVRF.Asm.X64.Vrf VrfAsm.Statement VrfAsm.Statement.X64

/-- Binary ELF64 specification for x86-64 `vrf_verify` and `vrf_verify_checked`. -/
def vrfX64ElfSpec : X64ElfSpec where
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
  gotSyms :=
    [ VrfVerify.entryLabel, Memcpy.entryLabel, Memset.entryLabel, Memcmp.entryLabel ]
  hiddenSyms :=
    let base := [ VrfVerify.entryLabel, VrfVerifyChecked.entryLabel ]
    base ++ base.map (fun s => "__eth_vrf_proved_" ++ s)
  allowExt := fun _ => false

/-- End-to-end linked-ELF statement for x86-64: for any ELF64 `elfBytes` and layout `lay` accepted
by `verifyX64Elf` against `vrfX64ElfSpec`, `mkX64Host` (at unshifted ELF virtual addresses,
`loadBias = 0`) places the `.rodata` labels at `lay.rodataAddrs[0..1]` and satisfies
`VerifyConfinedOn`, `VerifyCheckedInvalidOn`, and `VerifyCheckedValidConfinedOn`.

Its proof uses only the structural part of acceptance (`verifyX64Elf_layout`): that `elfBytes`
decodes to these programs and passes `.rodata`, GOT, and segment checks is enforced by the
executable validator `verifyX64ElfBytes`. -/
def LinkedElfVerifyConfined : Prop :=
  ∀ (elfBytes : ByteArray) (lay : X64ElfLayout)
    (hok : verifyX64Elf vrfX64ElfSpec elfBytes lay = .ok ()),
    letI : Host := mkX64Host vrfX64ElfSpec lay (verifyX64Elf_structuralOk hok)
    (leafDomainAddr = (Int64.ofNat (lay.rodataAddrs.getD 0 0)).toBitVec) ∧
    (roundConstsAddr = (Int64.ofNat (lay.rodataAddrs.getD 1 0)).toBitVec) ∧
    VerifyConfinedOn ∧ VerifyCheckedInvalidOn ∧ VerifyCheckedValidConfinedOn

end VrfAsm.Statement.BinaryX64

end

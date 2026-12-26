module

public import EthXmss.Proofs.NativeRustcArm.KeccakF.RoundLanes

/-!
# Shared Keccak-f[1600] round stepping lemmas (AArch64)
-/

namespace NativeRustcArm.KeccakF

open NativeRustcArm.Sym NativeRustc NativeRustc.Keccak EthXmss.Semantics EthXmss.Parameters NativeRustcArm

public section

theorem stAfter_succ (m0 : MachineData) {i : Nat} (hi : i < 24) :
    stAfter m0 (i + 1) = Keccak.round (stAfter m0 i) (keccakRC.getD i 0) :=
  roundsTo_succ _ hi

theorem rc_offset (i : Nat) (hi : i < 24) :
    0 + (BitVec.ofInt 64 ((BitVec.ofNat 64 (8 * i)).apply_mem_extend
      { type := .UXTX, amount := .E0 })).toNat = 8 * i := by
  simp [BitVec.apply_mem_extend, BitVec.unsigned]
  omega

end

end NativeRustcArm.KeccakF

module

public import EthXmss.Proofs.Model.Arm.KeccakF.RoundLanes

/-!
# Shared Keccak-f[1600] round stepping lemmas (AArch64)
-/

namespace EthXmss.Model.Arm.KeccakF

open EthXmss.Model.Arm.Sym EthXmss.Model EthXmss.Model.Keccak EthXmss.Semantics EthXmss.Parameters EthXmss.Model.Arm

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

end EthXmss.Model.Arm.KeccakF

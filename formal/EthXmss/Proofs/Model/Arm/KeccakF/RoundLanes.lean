module

public import EthXmss.Proofs.Model.Arm.KeccakF.Inv

/-!
# Shared Keccak-f[1600] round helpers (AArch64)
-/

namespace EthXmss.Model.Arm.KeccakF

open EthXmss.Model.Arm.Sym EthXmss.Model.Keccak EthXmss.Semantics

public section

/-- Unfolds a lane of `permute`'s round to 64-bit vector operations on its inputs. -/
macro "round_simp" : tactic => `(tactic| simp only [roundCL, newPar, bC, tC, thetaD, chi,
  UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, rot_zero, Nat.reduceMod,
  Nat.reduceAdd, Nat.reduceSub, reduceIte, OfNat.ofNat_ne_zero, Nat.succ_ne_zero, toBitVec_rot,
  Nat.reduceLT, Nat.lt_irrefl, Nat.zero_lt_succ])

end

end EthXmss.Model.Arm.KeccakF

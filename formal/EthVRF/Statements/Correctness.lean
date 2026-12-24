module

public import EthVRF.Spec.LeanVrf

/-!
# Statement: functional correctness of `LeanVrf`

Proved in `formal/EthVRF/Proofs/Correctness.lean`.
-/

@[expose] public section

namespace LeanVrf

/-- For every seed, every inclusive slot range `[first, last]` within `0..2^32 - 1`, and every
slot `i ∈ [first, last]`, the proof produced by `proveBytes` verifies against `publicKeyBytes`. -/
def VerifyProveCorrect : Prop :=
  ∀ (seed : Bytes) (first last : Nat) (slot : UInt64),
    first ≤ slot.toNat →
    slot.toNat ≤ last →
    last < 2 ^ treeDepth →
    verifyBytes (publicKeyBytes seed first last) slot (proveBytes seed first last slot.toNat) = true

end LeanVrf

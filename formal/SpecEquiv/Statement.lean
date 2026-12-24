module

public import Spec.Schemes.LeanXmss
public import Scheme.Spec

/-!
# Statement: equivalence between `ethereum/lean-xmss-specs` and `Spec.Schemes.LeanXmss`

Contains **only** the theorem statement that an auditor needs to read.
The proof and `#print axioms` check live in `formal/Proofs/spec_equiv/SpecEquivProof.lean`.
-/

@[expose] public section

namespace SpecEquiv

/-- For every pruning height `b ≤ 32` and **any** oracle implementation `impl` whose forward
permutation is concrete `Keccak-f[1600]` (independent of coins or inverse queries),
`(leanXMSS.Spec.scheme b).verify` from `ethereum/lean-xmss-specs` (`v0.2`) produces the exact same
`Bool` as `LeanXmss.verify` from `formal/Spec/Schemes/LeanXmss.lean`. -/
def VerifyEqSpec : Prop :=
  ∀ (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id),
    (∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x) →
    ∀ (b : Fin (leanXMSS.Spec.H + 1))
      (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature),
      Id.run (simulateQ impl
        ((leanXMSS.Spec.scheme b).verify pk.bytes.toList m.bytes sig.bytes.toList)) =
      LeanXmss.verify pk m sig

end SpecEquiv

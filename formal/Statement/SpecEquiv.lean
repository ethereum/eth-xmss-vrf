module

public import Spec.Schemes.LeanXmss
public import Scheme.Spec

/-!
# Statement: equivalence between `ethereum/lean-xmss-specs` and `Spec.Schemes.LeanXmss`

Proved in `formal/Proofs/spec_equiv/SpecEquivProof.lean`.
-/

@[expose] public section

namespace SpecEquiv

/-- Under Keccak-f[1600], `(leanXMSS.Spec.scheme b).verify` from `ethereum/lean-xmss-specs`
agrees with `LeanXmss.verify` for every pruning height `b ≤ 32`, public key, message, and
signature, regardless of how coins or inverse permutation queries are instantiated. -/
def VerifyEqSpec : Prop :=
  ∀ (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id),
    (∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x) →
    ∀ (b : Fin (leanXMSS.Spec.H + 1))
      (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature),
      Id.run (simulateQ impl
        ((leanXMSS.Spec.scheme b).verify pk.bytes.toList m.bytes sig.bytes.toList)) =
      LeanXmss.verify pk m sig

end SpecEquiv

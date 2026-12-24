module

public import Spec.Schemes.LeanXmss
public import Scheme.Spec

/-!
# Statement: equivalence between `ethereum/lean-xmss-specs` and `Spec.Schemes.LeanXmss`

Contains **only** the definitions and theorem statements that an auditor needs to read.
The proofs and `#print axioms` checks live in `formal/Proofs/spec_equiv/SpecEquivProof.lean`.
-/

@[expose] public section

namespace SpecEquiv

open OracleComp OracleSpec

/-- Instantiates the random permutation model's oracles with concrete `Keccak-f[1600]`.
Verification makes only forward permutation queries (no coins and no inverse queries). -/
def keccakFImpl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => leanXMSS.Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- Evaluates a `leanXMSS.Spec.Perm` computation under an oracle implementation `impl`. -/
def runWith (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id)
    {α : Type} (c : leanXMSS.Spec.Perm α) : α :=
  Id.run (simulateQ impl c)

/-- Evaluates a `leanXMSS.Spec.Perm` computation over concrete `Keccak-f[1600]`. -/
def runKeccakF {α : Type} (c : leanXMSS.Spec.Perm α) : α :=
  runWith keccakFImpl c

/-- **Normative verifier equivalence**: for **any** oracle implementation `impl` whose forward
permutation is concrete `Keccak-f[1600]` (regardless of how coins or inverse queries are handled),
evaluating `leanXMSS.Spec.verify` from `ethereum/lean-xmss-specs` (`v0.2`) produces the exact same
`Bool` as `LeanXmss.verify` from `formal/Spec/Schemes/LeanXmss.lean`. -/
def VerifyEqSpec : Prop :=
  ∀ (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id),
    (∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x) →
    ∀ (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature),
      runWith impl (leanXMSS.Spec.verify pk.bytes.toList m.bytes.toList sig.bytes.toList) =
      LeanXmss.verify pk m sig

/-- **Normative `SignatureScheme.verify` equivalence**: same equivalence for the full
`(leanXMSS.Spec.scheme b).verify` record across every pruning height `b ≤ 32`. -/
def SchemeVerifyEqSpec : Prop :=
  ∀ (impl : QueryImpl leanXMSS.Model.RandomPermutationOracles Id),
    (∀ x, impl (.inr (.forward x)) = leanXMSS.Keccak.keccakF1600 x) →
    ∀ (b : Fin (leanXMSS.Spec.H + 1))
      (pk : LeanXmss.PublicKey) (m : HashSig.Message) (sig : LeanXmss.Signature),
      runWith impl ((leanXMSS.Spec.scheme b).verify pk.bytes.toList m.bytes sig.bytes.toList) =
      LeanXmss.verify pk m sig

end SpecEquiv

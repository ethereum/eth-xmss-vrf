module

public import SpecEquiv.Statement

@[expose] public section

/-!
# Comparator challenge: normative spec equivalence

Imports only `SpecEquiv.Statement` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-spec.json` against `SpecEquivProof`.
-/

namespace SpecEquiv

theorem verify_eq_spec : VerifyEqSpec :=
  sorry

end SpecEquiv

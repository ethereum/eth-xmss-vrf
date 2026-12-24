module

public import Statement.SpecEquiv

@[expose] public section

/-!
# Comparator challenge: normative spec equivalence

Imports only `Statement.SpecEquiv` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-spec.json` against `SpecEquivProof`.
-/

namespace SpecEquiv

theorem verify_eq_spec : VerifyEqSpec :=
  sorry

end SpecEquiv

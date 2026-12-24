module

public import EthXmss.Statements.SpecEquiv

@[expose] public section

/-!
# Comparator challenge: normative spec equivalence

Imports only `EthXmss.Statements.SpecEquiv` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-spec.json` against `EthXmss.Proofs.SpecEquiv`.
-/

namespace SpecEquiv

theorem verify_eq_spec : VerifyEqSpec :=
  sorry

end SpecEquiv

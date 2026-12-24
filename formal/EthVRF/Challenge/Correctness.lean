module

public import EthVRF.Statements.Correctness

@[expose] public section

/-!
# Comparator challenge: leanVRF functional correctness

Imports only `EthVRF.Statements.Correctness` (no `Proofs/` modules). Checked by
`lake comparator --config comparator-vrf.json` against `EthVRF.Proofs.Correctness`.
-/

namespace LeanVrf

theorem verify_prove_correct : VerifyProveCorrect :=
  sorry

end LeanVrf

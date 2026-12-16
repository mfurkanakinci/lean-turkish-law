import TrLaw.Codes.TckPenalties5237

/-!
# NC69 — False Legal Claim: Inverted 5237 TCK Penalty Range (min > max) Accepted

Asserts the FALSE legal claim that a statutory imprisonment clause whose minimum
exceeds its maximum (`minMonths = 36`, `maxMonths = 12`) is accepted as well-formed
(`isWellFormed = true`) under `TrLaw.Codes.TckPenalties5237`.
Lean 4 MUST reject this file.
-/

open TrLaw.Codes.TckPenalties5237

theorem false_claim_inverted_tck_penalty_wellFormed :
    (ImprisonmentClause.mk 999 "" 1 36 12).isWellFormed = true := by
  decide

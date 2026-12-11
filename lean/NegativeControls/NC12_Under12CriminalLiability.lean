/-
  NEGATIVE CONTROL 12 (5237 TCK m. 31/1):
  Deliberately FALSE legal claim: a 10-year-old child can receive a positive criminal
  prison sentence (> 0 days).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Tck5237

open TrLaw.Codes.Tck5237

theorem nc12_false_under12_criminal_liability :
    computeFinalPenaltyDays 3650 10 false 2 false false > 0 := by
  decide

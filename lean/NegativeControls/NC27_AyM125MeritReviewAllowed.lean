/-
  NEGATIVE CONTROL 27 (2709 AY m. 125/4 & 2577 IYUK m. 2/2):
  Deliberately FALSE legal claim: an expediency / administrative-discretion
  substitution review attempt passes the constitutional judicial review boundary (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.AdminJudicialReviewDefeasible

open TrLaw.Reasoning.AdminJudicialReviewDefeasible
open TrLaw.Reasoning.Verdict

theorem nc27_false_ay_m125_merit_review_allowed :
    (evalJudicialReviewBoundary .expediencyMeritSubstitution).verdict.status = .sat := by
  decide

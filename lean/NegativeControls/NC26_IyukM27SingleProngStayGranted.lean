/-
  NEGATIVE CONTROL 26 (2577 IYUK m. 27/2 & 2709 AY m. 125/5):
  Deliberately FALSE legal claim: stay of execution is granted (`.sat`) when
  `manifestIllegality = .yes` but `irreparableOrHardToRepairHarm = .no`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.AdminJudicialReviewDefeasible

open TrLaw.Reasoning.AdminJudicialReviewDefeasible
open TrLaw.Reasoning.Verdict

theorem nc26_false_iyuk_m27_single_prong_stay_granted :
    (evalStayOfExecution r_orthodox {} {
      irreparableOrHardToRepairHarm := .no,
      manifestIllegality := .yes
    }).verdict.status = .sat := by
  decide

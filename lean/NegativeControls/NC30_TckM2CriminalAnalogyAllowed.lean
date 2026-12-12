/-
  NEGATIVE CONTROL 30 (5237 TCK m. 2/3 & 2709 AY m. 38):
  Deliberately FALSE legal claim: criminal analogy (`applyAnalogy`) to establish
  or aggravate a crime/penalty passes (`Verdict.status = .sat`) under the most
  permissive teleological reading (`r_teleologicalWithinWording`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible

open TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible
open TrLaw.Reasoning.Verdict

theorem nc30_false_tck_m2_criminal_analogy_allowed :
    (evalGapMethodology r_teleologicalWithinWording {
      field := .criminalSubstantiveLaw,
      situation := .trueStatutoryGap,
      action := .applyAnalogy,
      customaryLawExists := .no,
      criminalProvisionScope := some .crimeOrPenaltyNorm
    }).verdict.status = .sat := by
  decide

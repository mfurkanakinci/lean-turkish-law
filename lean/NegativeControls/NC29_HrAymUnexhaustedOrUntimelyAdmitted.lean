import TrLaw.Reasoning.HumanRightsIndividualAppDefeasible

/-! NEGATIVE CONTROL 29 (6216 m. 45/2):
Deliberately FALSE single-defect legal claim: an AYM individual application that is
timely filed (10 days after notification, all other gates satisfied) but has NOT
exhausted ordinary domestic remedies (`ordinaryRemediesExhausted := false`) satisfies
admissibility (`.sat`).
The Lean 4 kernel MUST reject this theorem. -/

open TrLaw.Reasoning.HumanRightsIndividualAppDefeasible
open TrLaw.Reasoning.Verdict

theorem nc29_aym_unexhausted_accepted_false :
    (evalAymAdmissibility r_orthodox {
      ordinaryRemediesExhausted := false
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 1, 20⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .sat := by
  decide

import TrLaw.Reasoning.HumanRightsIndividualAppDefeasible

/-! NEGATIVE CONTROL 28 (2709 AY m. 15/2, AIHS m. 15/2, ICCPR m. 4/2 & m. 19/1, UN HRC GC No. 34):
Deliberately FALSE legal claim: during a declared state of emergency (OHAL), derogating
a non-derogable core right (`freedomOfConscienceAndOpinionForumInternum`) is lawful (`.sat`)
when emergency proportionality and international obligations are asserted as `.yes`.
The Lean 4 kernel MUST reject this theorem. -/

open TrLaw.Reasoning.HumanRightsIndividualAppDefeasible
open TrLaw.Reasoning.Verdict

theorem nc28_false_hr_core_right_derogated_in_ohal :
    (evalCoreRightMeasure r_orthodox {
      rightKind := .freedomOfConscienceAndOpinionForumInternum
      regime := .stateOfEmergency
      isDerogationOrUnlawfulInterference := true
      emergencyProportionality := .yes
      internationalLawObligationsMet := .yes
    }).status = .sat := by
  decide

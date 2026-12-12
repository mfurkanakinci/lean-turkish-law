/-
  NEGATIVE CONTROL 50 (5718 MOHUK m. 58/1 c. 2 & m. 54/1-a):
  Deliberately FALSE legal claim: lack of reciprocity (`treatyOrStatutoryReciprocity = .no`,
  `deFactoReciprocityStatus = .absent`) bars recognition (`requestKind = .recognitionTanima`)
  by yielding `.viol` when all other statutory conditions are satisfied.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible

open TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible
open TrLaw.Reasoning.Verdict

theorem nc50_false_mohuk_m58_reciprocity_bars_recognition :
    (evalForeignJudgmentRequest r_orthodox {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }).verdict.status = .viol := by
  decide

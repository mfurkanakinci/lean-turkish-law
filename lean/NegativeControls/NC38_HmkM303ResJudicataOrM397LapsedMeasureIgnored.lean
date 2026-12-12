/-
  NEGATIVE CONTROL 38 (6100 HMK m. 114/1-i, m. 303 & m. 397/1):
  Deliberately FALSE legal claim: a second suit with triple identity and
  adjudicated prior claim despite a prior final judgment proceeds to merits
  (`.sat`), or a pre-suit interim injunction after expiration of the 2-week
  complementary window without a main lawsuit remains active (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.CivilProcedureRemediesDefeasible

open TrLaw.Reasoning.CivilProcedureRemediesDefeasible
open TrLaw.Reasoning.Verdict

theorem nc38_false_hmk_m303_res_judicata_or_m397_lapsed_measure_ignored :
    (evalActionConditions r_orthodox {
      priorProceeding := .priorFinalJudgment,
      tripleIdentity := {
        partyIdentity := .sameOriginalParties,
        sameOperativePartAndClaimResult := true,
        claimActuallyAdjudicatedM303_2 := .yes,
        causeOfAction := .identicalMaterialFacts
      }
    }).verdict.status = .sat ∨
    (evalM397ComplementaryAction {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 20⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false
    }).verdict.status = .sat := by
  decide

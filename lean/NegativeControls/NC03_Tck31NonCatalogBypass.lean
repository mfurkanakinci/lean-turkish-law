/-
  NEGATIVE CONTROL 03 (5237 TCK m. 31/4):
  Deliberately FALSE legal claim: a non-catalog offense (.digerSuc) with judgeAppliesM31F4 = true
  can exceed the 15-year juvenile cap (5475 days) for a 16-year-old offender.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Tck5237

open TrLaw.Codes.Tck5237

theorem nc03_false_tck31_non_catalog_bypass :
    computeTypedPenaltyOutcome {
      baseDays := 9000, age := 16, offense := .digerSuc, judgeAppliesM31F4 := true
    } = .computed 6000 := by
  decide

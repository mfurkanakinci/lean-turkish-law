/-
  NEGATIVE CONTROL 43 (6100 HMK m. 109/3-4 & 7589/20):
  Deliberately FALSE legal claim: in a post-7589 partial action (`filingDate = 2026-08-10`),
  either filing without express waiver implies waiver of the remainder (`remainderWaived = true`),
  or a second `HMK m. 109/4` claim increase (`priorM109_4IncreaseUsed = .yes`) succeeds (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.PartialClaimAmendmentDefeasible

open TrLaw.Reasoning.PartialClaimAmendmentDefeasible
open TrLaw.Reasoning.Verdict

theorem nc43_false_hmk_m109_post7589_no_waiver_or_second_increase :
    (evalPartialActionFilingM109 witnessPost7589PartialFilingNoWaiver).remainderWaived = true ∨
    (evalM109_4ClaimIncrease r_separateRights witnessPost7589SecondM109_4Increase).verdict.status = .sat := by
  decide

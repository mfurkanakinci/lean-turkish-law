/-
  NEGATIVE CONTROL 44 (2004 IIK m. 278/1 & m. 284):
  Deliberately FALSE legal claim: a post-25/12/2025 gratuitous disposition (Law No. 7571/2,
  effective 25/12/2025 under Law No. 7571 m. 39; witness dated 2026-01-10) executed more than
  1 year before the insolvency/seizure reference date (2027-06-15, outside m. 278/1 1-year
  lookback) still succeeds (`.sat`) merely because the annulment action is filed (2028-02-10)
  within m. 284's 5-year forfeiture period.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.FraudulentConveyanceDefeasible

open TrLaw.Reasoning.FraudulentConveyanceDefeasible
open TrLaw.Reasoning.Verdict

theorem nc44_false_iik_m278_one_year_vs_m284_five_year_conflated :
    (evalFraudulentConveyance r_orthodox witnessM278OutsideOneYearWithinM284FiveYear).overallVerdict.status = .sat := by
  decide

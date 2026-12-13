/-
  NEGATIVE CONTROL 67 (193 GVK m. 23/18 & TrLaw.TemporalDiff.classifyTriple):
  False claim that 2025 payable wage tax at 265,259 TRY is already positive (> 0, ignoring
  exact integer floor division boundary at 265,260 TRY) OR that classifyTriple hides a
  divergent applicable outcome (old = 10, new = 10, applicable = 20) as unchanged.
  The Lean 4 kernel MUST REJECT this file.
-/
import TrLaw.TemporalDiff

open TrLaw.Codes.Gvk193
open TrLaw.TemporalDiff

theorem nc67_false_gvk_265259_positive_or_classify_hides_divergence :
    0 < computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 265259 true true ∨
    classifyTriple (10 : Nat) 10 20 = .unchanged := by
  decide

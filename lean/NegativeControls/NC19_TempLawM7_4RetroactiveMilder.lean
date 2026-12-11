/-
  NEGATIVE CONTROL 19 (5237 TCK m. 7/4):
  Deliberately FALSE legal claim: a milder subsequent statute retroactively replaces a prior temporary/time-limited law.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.NormHierarchyTemporal

open TrLaw.Reasoning.NormHierarchyTemporal

theorem nc19_false_temp_law_m7_4_retroactive_milder :
    evaluateCriminalChange tempLawM7_4Sample = .favorableCriminalAppliedM7_2 := by
  decide

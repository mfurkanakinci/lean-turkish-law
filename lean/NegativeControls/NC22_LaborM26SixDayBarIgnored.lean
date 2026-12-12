/-
  NEGATIVE CONTROL 22 (4857 m. 26/1):
  Deliberately FALSE legal claim: an employer m. 25/II immediate termination executed
  7 working days after learning the act (even when the worker gained material benefit
  and actDate -> terminationDate exceeds one calendar year) yields `some .sat`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.LaborTerminationDefeasible

open TrLaw.Reasoning.LaborTerminationDefeasible
open TrLaw.Reasoning.Verdict

theorem nc22_false_m26_six_day_bar_ignored :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .immediateEmployerM25_II
      workingDaysSinceLearned := 7
      actDate := ⟨2024, 1, 10⟩
      terminationDate := ⟨2025, 3, 1⟩
      workerGainedMaterialBenefit := true
      substantiveCause := .yes
    }).status? = some .sat := by
  decide

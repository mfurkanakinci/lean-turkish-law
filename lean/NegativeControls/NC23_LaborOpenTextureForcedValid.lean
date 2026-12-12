/-
  NEGATIVE CONTROL 23 (4857 m. 18/1 open-texture boundary):
  Deliberately FALSE legal claim: a job-security valid-cause termination whose
  substantive cause is `.unknown` (open texture) silently coerces to `some .sat`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.LaborTerminationDefeasible

open TrLaw.Reasoning.LaborTerminationDefeasible
open TrLaw.Reasoning.Verdict

theorem nc23_false_open_texture_forced_valid :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .validCauseConductOrPerformance
      writtenNotice := true
      reasonClearAndPrecise := true
      defenseTaken := true
      substantiveCause := .unknown
      ultimaRatioSatisfied := .yes
    }).status? = some .sat := by
  decide

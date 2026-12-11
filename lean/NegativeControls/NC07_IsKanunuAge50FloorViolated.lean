/-
  NEGATIVE CONTROL 07 (4857 Is Kanunu m. 53/5):
  Deliberately FALSE legal claim: a 50-year-old worker with 2 years of tenure gets only
  14 days of annual leave instead of the statutory 20-day age floor.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.IsKanunu4857

open TrLaw.Codes.IsKanunu4857

theorem nc07_false_age50_leave_floor_violated :
    annualLeaveDays 2 50 false = 14 := by
  decide

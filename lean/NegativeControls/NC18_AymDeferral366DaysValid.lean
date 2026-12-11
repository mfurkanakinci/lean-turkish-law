/-
  NEGATIVE CONTROL 18 (2709 AY m. 153/3):
  Deliberately FALSE legal claim: a 366-day deferral from 2025-03-01 to 2026-03-02 satisfies the 1-calendar-year ceiling.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.NormHierarchyTemporal

open TrLaw.Reasoning.NormHierarchyTemporal

theorem nc18_false_aym_366_day_deferral_valid :
    isValidAymEvent sample366DayDeferralEvent = true := by
  decide

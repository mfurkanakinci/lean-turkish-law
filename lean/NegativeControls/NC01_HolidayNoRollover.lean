/-
  NEGATIVE CONTROL 01 (2429 s.K. + 2577 IYUK m. 8/2):
  Deliberately FALSE legal claim: an IYUK deadline served on 2026-10-26 (3-day special term)
  lands on 2026-10-29 (Republic Day) and stays on 2026-10-29 without rolling forward to 2026-10-30.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.ExecutablePilot

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429

theorem nc01_false_holiday_no_rollover :
    computeIyukDeadline ⟨2026, 10, 26⟩ (.ozel 3) = ⟨2026, 10, 29⟩ := by
  decide

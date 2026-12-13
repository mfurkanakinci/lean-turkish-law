/-
  NEGATIVE CONTROL 04 (5237 TCK m. 7/2):
  Deliberately FALSE legal claim: for a pre-Law-7593 offense (2025-05-01) adjudicated after
  Law 7593 (2026-12-10), TCK m. 7/2 picks the harsher post-7593 outcome (> 5475 days)
  instead of the more favorable pre-7593 juvenile cap.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Tck5237

open TrLaw.Codes.Tck5237
open TrLaw.Codes.Tatiller2429

theorem nc04_false_tck7_2_picks_harsher_law :
    (match computeTck7_2TypedTemporal
      { baseDays := 9000, age := 16, offense := .kastenOldurmeM81, judgeAppliesM31F4 := true }
      ⟨2025, 5, 1⟩ ⟨2026, 12, 10⟩ with
     | .computed r => decide (r.appliedFinalDays > 4380)
     | _ => false) = true := by
  decide

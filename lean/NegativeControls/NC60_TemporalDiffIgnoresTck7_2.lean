/-
  NEGATIVE CONTROL 60 (5237 TCK m. 31/4 + m. 7/2 Zamansal Fark):
  Deliberately FALSE claim that a TCK m. 87/4 offense (18y determinate base)
  committed by a 16-year-old on 2026-08-17 (one day before Law 7593/2 RG 18/8/2026)
  has `outcomeChanged` (6,570 days) instead of `transitionalProtected` (4,380 days via TCK m. 7/2).
  The Lean 4 kernel MUST REJECT this proof!
-/
import TrLaw.TemporalDiff

open TrLaw.TemporalDiff

theorem false_temporal_diff_ignores_tck7_2 :
    ((evalTckTemporalDiff .law7593_2026
      { baseDays := 18 * 365, age := 16, offense := .neticesiAgirYaralamaM87_4,
        culpability12to14 := .present, judgeAppliesM31F4 := true }
      ⟨2026, 8, 17⟩ ⟨2026, 10, 1⟩).map (fun r => r.diffClass)) = some .outcomeChanged := by
  decide

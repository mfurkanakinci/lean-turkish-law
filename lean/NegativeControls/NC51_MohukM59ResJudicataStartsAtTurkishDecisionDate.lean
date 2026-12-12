/-
  NEGATIVE CONTROL 51 (5718 MOHUK m. 59/1):
  Deliberately FALSE legal claim: res judicata and conclusive evidence effect of a
  recognized foreign judgment starts at the later Turkish recognition decision date
  (`2026-06-20`) rather than the foreign judgment finalization date (`2024-03-15`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible

open TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible
open TrLaw.Reasoning.Verdict

theorem nc51_false_mohuk_m59_res_judicata_starts_at_turkish_decision_date :
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2024, 3, 15⟩,
      turkishDecisionDate := ⟨2026, 6, 20⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := .yes
    }).effectiveStartDate = some ⟨2026, 6, 20⟩ := by
  decide

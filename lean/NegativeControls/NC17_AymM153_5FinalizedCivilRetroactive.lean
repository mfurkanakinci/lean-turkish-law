/-
  NEGATIVE CONTROL 17 (2709 AY m. 153/5):
  Deliberately FALSE legal claim: an AYM annulment applies retroactively to disapply the norm in a finalized civil case.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.NormHierarchyTemporal

open TrLaw.Reasoning.NormHierarchyTemporal

theorem nc17_false_aym_m153_5_finalized_civil_retroactive :
    evaluateCaseApplication finalizedCivilCase sampleAymEvent ⟨2026, 12, 10⟩ none =
      .annulledNormDisapplied := by
  decide

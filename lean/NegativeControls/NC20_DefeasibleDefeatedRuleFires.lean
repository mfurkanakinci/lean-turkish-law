/-
  NEGATIVE CONTROL 20 (TrLaw.Reasoning.DefeasibleDeontic):
  Deliberately FALSE legal claim: a rule defeated by an active undercutting exception
  still fires and yields `.viol`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.Verdict
import TrLaw.Reasoning.DefeasibleDeontic

open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.DefeasibleDeontic

theorem nc20_false_defeated_rule_fires_viol :
    let ctx : NormContext := ⟨"veri_sorumlusu", "veri_aktarimi", "2026-06-15"⟩
    let r : DefeasibleRule :=
      { ruleId := "SYN_OBLIG_01", ctx := ctx, modality := .obligatory, strength := .defeasible }
    let exc : UndercuttingDefeater :=
      { exceptionCode := "SYN_EXC_01", targetRuleId := "SYN_OBLIG_01", active := .yes }
    (evalComplianceWithDefeasibleRules [r] [("SYN_OBLIG_01", .yes)] [exc] .no).status = .viol := by
  decide

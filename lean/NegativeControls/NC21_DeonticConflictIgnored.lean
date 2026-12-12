/-
  NEGATIVE CONTROL 21 (TrLaw.Reasoning.DefeasibleDeontic):
  Deliberately FALSE legal claim: two undefeated incomparable rules (`obligatory` and
  `prohibited`) on the same `NormContext` resolve to `.sat` instead of `.conf`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.Verdict
import TrLaw.Reasoning.DefeasibleDeontic

open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.DefeasibleDeontic

theorem nc21_false_deontic_conflict_ignored :
    let ctx : NormContext := ⟨"veri_sorumlusu", "kayit_saklama", "2026-06-15"⟩
    let rOblig : DefeasibleRule :=
      { ruleId := "SYN_OBLIG_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    let rProhib : DefeasibleRule :=
      { ruleId := "SYN_PROHIB_B", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    (evalComplianceWithDefeasibleRules [rOblig, rProhib]
      [("SYN_OBLIG_A", .yes), ("SYN_PROHIB_B", .yes)] [] .yes).status = .sat := by
  decide

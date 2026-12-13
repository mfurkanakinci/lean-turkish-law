/-
  NEGATIVE CONTROL 61 (6100 HMK m. 107 + 7589 Gecici m. 1/10 Zamansal Fark):
  Deliberately FALSE claim that an HMK m. 107 unquantified action filed on
  2026-07-30 (one day before Law 7589/19 RG 31/7/2026) is repealed (`outcomeChanged`)
  instead of preserved (`transitionalProtected`) under Law 7589 Temp. Art. 1/10.
  The Lean 4 kernel MUST REJECT this proof!
-/
import TrLaw.TemporalDiff

open TrLaw.TemporalDiff
open TrLaw.Reasoning.PartialClaimAmendmentDefeasible

theorem false_temporal_diff_ignores_hmk_gecici1_10 :
    ((evalHmkTemporalDiff r_separateRights .unquantifiedM107 .filingOnly
      ⟨2026, 7, 30⟩ ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ .yes (some 0)).map
      (fun r => r.diffClass)) = some .outcomeChanged := by
  decide

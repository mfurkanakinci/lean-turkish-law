/-
  NEGATIVE CONTROL 66 (5275 Infaz m. 107/5 & 7593/7; 5651 Ek m. 3/2 & 7590 m. 27/2-ı):
  False claim that Law 7593/7 removes the 2:1 child institutional credit retroactively for an
  offense committed on 17.08.2026 (one day before 18.08.2026 effective date) OR that 5651
  Ek m. 3/2 TIB agency references still resolve to BTK on 31.07.2026.
  The Lean 4 kernel MUST REJECT this file.
-/
import TrLaw.TemporalDiff

open TrLaw.Codes.Infaz5275
open TrLaw.InstitutionSuccession
open TrLaw.TemporalDiff

theorem nc66_false_7593_child_retroactive_or_tib_stays_btk :
    childCreditMultipliers .homicideSimple ⟨2026, 8, 17⟩ ⟨2026, 8, 18⟩ = (1, 1) ∨
    (evalTibTemporalDiff .agencyReference .activeAuthorityGrant ⟨2026, 7, 31⟩).map
      (fun r => r.applicableOutcome.resolvedSuccessor) = some (some "btk") := by
  decide

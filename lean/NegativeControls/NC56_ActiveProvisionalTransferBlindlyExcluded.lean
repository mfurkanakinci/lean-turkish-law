/-
  NEGATIVE CONTROL 56 (Institution Succession / Provisional Transfer):
  An active transfer mention inside a provisional article (activeProvisionalTransfer) is blindly excluded as .sat merely because it resides in a provisional clause.
  The Lean 4 kernel MUST REJECT this false claim.
-/
import TrLaw.InstitutionSuccession

open TrLaw.InstitutionSuccession

theorem nc56_active_provisional_blindly_excluded_false :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 31⟩ .activeProvisionalTransfer (some "tib_agency_reference")).verdict.status = .sat := by
  decide

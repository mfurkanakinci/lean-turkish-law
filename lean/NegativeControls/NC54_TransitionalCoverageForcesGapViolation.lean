/-
  NEGATIVE CONTROL 54 (Bill Pre-Audit / Law 7499 Art. 36 & Law 6698 Prov. Art. 3):
  A repeal/replacement date difference covered by an explicit transitional regime forces a .viol verdict.
  The Lean 4 kernel MUST REJECT this false claim.
-/
import TrLaw.BillPreAudit

open TrLaw.BillPreAudit

theorem nc54_transitional_coverage_forces_gap_viol_false :
    let inp : BillTimelineInput :=
      { enactmentDate? := some ⟨2024, 3, 2⟩
        publicationDate := ⟨2024, 3, 12⟩
        repealDate? := some ⟨2024, 6, 1⟩
        replacementDate? := some ⟨2024, 9, 1⟩
        coveredByTransitionalRule := true }
    (evalBillTimeline inp).2.status = .viol := by
  decide

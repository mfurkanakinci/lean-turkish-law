/-
  NEGATIVE CONTROL 58 (Bill Pre-Audit / Law 6698 Art. 6/2 Slot Preservation):
  Repealing paragraph 2 while preserving its slot automatically renumbers paragraph 3 down to paragraph 2.
  The Lean 4 kernel MUST REJECT this false claim.
-/
import TrLaw.BillPreAudit

open TrLaw.BillPreAudit

theorem nc58_repealed_fikra_auto_shifts_neighbor_false :
    mapOrdinal (.repealPreserveSlot 2) 3 = 2 := by
  decide

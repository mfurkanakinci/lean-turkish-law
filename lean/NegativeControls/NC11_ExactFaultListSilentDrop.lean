/-
  NEGATIVE CONTROL 11 (Level 1 Citation Graph — TrLaw.ExactFaultLists):
  Deliberately FALSE legal claim: dropping a repealed-target fault from auditSpotlightGraph
  (claiming only 7 faults instead of 8) still passes kernel verification.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.ExactFaultLists

open TrLaw
open TrLaw.ExactFaultLists

theorem nc11_false_spotlight_fault_count_dropped :
    (repealedTargetPairs auditSpotlightGraph).length = 7 := by
  decide

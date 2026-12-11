/-
  NEGATIVE CONTROL 14 (5651 m. 5/3 + 6698 KVKK):
  Deliberately FALSE legal claim: immediate hard delete (p2) complies during active 5651 month-18 retention.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.Kvkk5651Readings

open TrLaw.Reasoning.Kvkk5651Readings
open TrLaw.Reasoning.Verdict

theorem nc14_false_immediate_delete_compliant_during_5651 :
    (evaluateProfile r_TT .s1_hosting5651Month18 .p2).status = .sat := by
  decide

/-
  NEGATIVE CONTROL 15 (6698 KVKK m. 3/1-b):
  Deliberately FALSE legal claim: claiming anonymization while holding an active LinkageWitness (p3) complies after expiry.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.Kvkk5651Readings

open TrLaw.Reasoning.Kvkk5651Readings
open TrLaw.Reasoning.Verdict

theorem nc15_false_reidentifiable_witness_satisfies_m3_1_b :
    (evaluateProfile r_TT .s2_afterAllGroundsExpired .p3).status = .sat := by
  decide

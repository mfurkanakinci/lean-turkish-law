/-
  NEGATIVE CONTROL 45 (2004 IIK m. 283/1 & m. 283/2):
  Deliberately FALSE legal claim: under 2004 IIK m. 283, either cash compensation exceeding
  the plaintiff's claim amount (`m. 283/2`) or a decree requiring land-registry title
  cancellation and transfer back to the debtor (`m. 283/1`) is lawful (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.FraudulentConveyanceDefeasible

open TrLaw.Reasoning.FraudulentConveyanceDefeasible
open TrLaw.Reasoning.Verdict

theorem nc45_false_iik_m283_cash_exceeds_claim_or_requires_title_change :
    (evalRestitutionM283 witnessM283CashExceedsClaim).status = .sat ∨
    (evalRestitutionM283 witnessM283RequiresTitleChange).status = .sat := by
  decide

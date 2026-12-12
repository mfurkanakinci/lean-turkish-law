/-
  NEGATIVE CONTROL 25 (6098 TBK m. 20/3 & m. 21/1):
  Deliberately FALSE legal claim: an adverse standard contract term (GIK) not explicitly
  disclosed at contract formation is valid (`.sat`), even with a boilerplate negotiation recital.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ContractsObligationsDefeasible

open TrLaw.Reasoning.ContractsObligationsDefeasible
open TrLaw.Reasoning.Verdict

theorem nc25_false_tbk_m21_unnotified_gik_valid :
    (evalContractClause r_prudentMerchant witnessUnnotifiedAdverseGik).status = .sat := by
  decide

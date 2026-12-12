/-
  NEGATIVE CONTROL 24 (6098 TBK m. 115/1):
  Deliberately FALSE legal claim: a prior gross-negligence non-liability waiver
  individually negotiated between merchants is valid (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ContractsObligationsDefeasible

open TrLaw.Reasoning.ContractsObligationsDefeasible
open TrLaw.Reasoning.Verdict

theorem nc24_false_tbk_m115_gross_negligence_waiver_valid :
    (evalContractClause r_prudentMerchant witnessMerchantGrossNegligenceWaiver).status = .sat := by
  decide

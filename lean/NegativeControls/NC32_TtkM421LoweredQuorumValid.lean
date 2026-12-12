/-
  NEGATIVE CONTROL 32 (6102 TTK m. 421/1 c. 4):
  Deliberately FALSE legal claim: a joint-stock company charter amendment resolution
  passed at a first meeting with 30% capital present under an articles clause attempting
  to lower the statutory 50% quorum is valid (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.CommercialCorporateTaxDefeasible

open TrLaw.Reasoning.CommercialCorporateTaxDefeasible
open TrLaw.Reasoning.Verdict

theorem nc32_false_ttk_m421_lowered_quorum_valid :
    (evalGeneralAssemblyQuorum witnessTtkM421LoweredQuorum).resolutionQuorumValidity.status = .sat := by
  decide

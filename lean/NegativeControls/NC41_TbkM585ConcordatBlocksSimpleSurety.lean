/-
  NEGATIVE CONTROL 41 (6098 TBK m. 585/1-4 & m. 585/2):
  Deliberately FALSE legal claim: granting a concordat moratorium to the principal
  debtor shields a simple surety (`simpleSurety`) and blocks direct recourse (`.viol`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ConcordatStayDefeasible

open TrLaw.Reasoning.ConcordatStayDefeasible
open TrLaw.Reasoning.Verdict

theorem nc41_false_tbk_m585_concordat_blocks_simple_surety :
    (evalSuretyRecourseM585 {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := some .temporary,
      principalDebtorBankrupt := .no,
      principalActuallyPursued := .no,
      otherM585_1DirectGround := .no,
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }).verdict.status = .viol := by
  decide

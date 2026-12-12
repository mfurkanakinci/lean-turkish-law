/-
  NEGATIVE CONTROL 49 (2004 IIK m. 257/1 & m. 257/3):
  Deliberately FALSE legal claim: a fully pledged monetary debt is eligible
  for provisional attachment (`.sat`), or an unmatured-debt provisional
  attachment accelerates maturity against a surety/co-debtor.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ProvisionalAttachmentDefeasible

open TrLaw.Reasoning.ProvisionalAttachmentDefeasible
open TrLaw.Reasoning.Verdict

theorem nc49_false_iik_m257_pledged_debt_or_third_party_acceleration_allowed :
    let pledgedInp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .yes
        pledgeClearlyInsufficientForBalance := .no
        debtMatured := .yes
        approxProofOfClaim := .yes }
    let unmaturedInp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .no
        approxProofOfClaim := .yes
        noFixedDomicile := .no
        evasionPurposeToEscapeObligations := .yes
        concealmentFlightOrCreditorRightsFraudAct := .yes
        attachmentActuallyLevied := .yes }
    let unmRes := evalEligibility r_orthodox unmaturedInp
    (evalEligibility r_orthodox pledgedInp).verdict.status = .sat ∨
    unmRes.acceleration.acceleratesThirdParties = true ∨
    (evalAccelerationClaim unmRes .surety).status = .sat := by
  decide

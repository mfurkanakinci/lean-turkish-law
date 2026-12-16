import TrLaw.ContractAudit

/-!
# NC70 — False Legal Claim: Residential Lease 60% Increase Accepted During 25% Cap Window

Asserts the FALSE legal claim that a residential lease renewal on `2023-10-01`
(inside TBK Geçici m. 2's 02.07.2023–01.07.2024 %25 cap window) with a `6000` bps
(%60) increase and `5500` bps (%55) TÜFE is accepted as `.compliant` under
`TrLaw.ContractAudit.auditLeaseContract`.
Lean 4 MUST reject this file.
-/

open TrLaw.ContractAudit

theorem false_claim_excess_residential_rent_compliant :
    (auditLeaseContract {
      renewalDate := ⟨2023, 10, 1⟩
      isResidential := true
      isFiveYearDetermination := false
      monthlyRentKurus := 1500000
      depositKurus := 3000000
      proposedIncreaseBps := 6000
      tufe12mAvgBps := 5500
    }).overallStatus = .compliant := by
  decide

/-
  NEGATIVE CONTROL 35 (6098 TBK m. 344/1 & 5846 FSEK m. 31):
  Deliberately FALSE legal claim: either a TRY residential lease renewal in years 1-5
  exceeding the 12-month CPI average is valid (`.sat`), or reproducing an officially
  published statute under 5846 FSEK m. 31 is blocked (`.viol`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible

open TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible
open TrLaw.Reasoning.Verdict

theorem nc35_false_tbk_m344_lease_cap_exceeded_or_fsek_m31_blocked :
    (evalLeaseRenewalM344 witnessLeaseExceedingCpiM344).status = .sat ∨
    (evalCopyrightUse r_mainstream witnessOfficialStatuteUseM31).status = .viol := by
  decide

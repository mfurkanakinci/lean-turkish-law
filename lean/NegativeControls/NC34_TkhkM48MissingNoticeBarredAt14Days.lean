/-
  NEGATIVE CONTROL 34 (6502 TKHK m. 48/4):
  Deliberately FALSE legal claim: a consumer who was not given statutory withdrawal notice
  in a distance goods contract is barred from withdrawing after 14 days (`.viol` on day 30).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible

open TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible
open TrLaw.Reasoning.Verdict

theorem nc34_false_tkhk_m48_missing_notice_barred_at_14_days :
    (evalDistanceWithdrawalM48_4 witnessMissingNoticeDay30Withdrawal).status = .viol := by
  decide

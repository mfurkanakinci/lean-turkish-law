/-
  NEGATIVE CONTROL 42 (6100 HMK m. 177/2 & 7251/18):
  Deliberately FALSE legal claim: post-remand procedural amendment (islah) after
  Yargitay reversal succeeds (`.sat`) even though the first-instance court performed
  no investigation act after remand (`firstInstancePerformedInvestigationActAfterRemand = .no`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.PartialClaimAmendmentDefeasible

open TrLaw.Reasoning.PartialClaimAmendmentDefeasible
open TrLaw.Reasoning.Verdict

theorem nc42_false_hmk_m177_post_remand_islah_without_investigation :
    (evalIslah r_separateRights witnessPostRemandIslahWithoutInvestigation).verdict.status = .sat := by
  decide

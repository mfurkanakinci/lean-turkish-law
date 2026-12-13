/-
  NEGATIVE CONTROL 65 (Offline Proof-Carrying Claim Bundle — Empty Provenance Anchors):
  Deliberately FALSE claim that `verifyClaimCore` accepts a legal claim bundle whose
  `anchors` list is empty (`[]`).
  The Lean 4 kernel MUST REJECT this proof!
-/
import TrLaw.ClaimBundle

open TrLaw.ClaimBundle

theorem false_claim_bundle_empty_anchors_accepted :
    let prov : BundleProvenance := {
      bundleId := "BUNDLE-FAKE-001",
      claimKind := "tck_temporal_diff",
      ruleModule := "TrLaw.TemporalDiff",
      ruleTheorem := "TrLaw.CohortCharacterization.tck7593_cohort_characterization",
      transitionOrCounterRule := "TCK m. 7/2",
      anchors := []
    }
    (verifyClaimCore prov (some "unchanged") "unchanged").isOk = true := by
  decide

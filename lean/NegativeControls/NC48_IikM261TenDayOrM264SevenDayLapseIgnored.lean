/-
  NEGATIVE CONTROL 48 (2004 IIK m. 261/1 & m. 264/1):
  Deliberately FALSE legal claim: a provisional attachment whose 10-day
  execution-request deadline (m. 261/1) or 7-day complementary filing
  deadline (m. 264/1) has lapsed in verified 2020-2035 calendar coverage
  remains valid (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ProvisionalAttachmentDefeasible

open TrLaw.Reasoning.ProvisionalAttachmentDefeasible
open TrLaw.Reasoning.Verdict

theorem nc48_false_iik_m261_or_m264_lapse_ignored :
    let lapsed261 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 12⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 13⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 15⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let lapsed264 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 12⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    (evalComplementaryLifecycle lapsed261).overallVerdict.status = .sat ∨
    (evalComplementaryLifecycle lapsed264).overallVerdict.status = .sat := by
  decide

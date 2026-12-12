/-
  NEGATIVE CONTROL 36 (2004 IIK m. 62/1 & m. 66/1):
  Deliberately FALSE legal claim: a payment-order objection filed after the
  7-day statutory deadline stays execution (`stayEffect = .stayedEntirely`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ExecutionEnforcementDefeasible

open TrLaw.Reasoning.ExecutionEnforcementDefeasible

theorem nc36_false_iik_m62_late_objection_stays_execution :
    (evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .formalService ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 10⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }).stayEffect = .stayedEntirely := by
  decide

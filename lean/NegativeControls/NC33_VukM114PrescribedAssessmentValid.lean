/-
  NEGATIVE CONTROL 33 (213 VUK m. 114):
  Deliberately FALSE legal claim: a tax assessment for the 2020 taxable year with no
  tolling notified on 2026-01-05 (after the 5-year prescription ended on 2025-12-31)
  is timely and valid (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.CommercialCorporateTaxDefeasible

open TrLaw.Reasoning.CommercialCorporateTaxDefeasible
open TrLaw.Reasoning.Verdict

theorem nc33_false_vuk_m114_prescribed_assessment_valid :
    (evalTaxAssessmentPrescriptionM114 r_dominant witnessVukM114PrescribedAssessment).status = .sat := by
  decide

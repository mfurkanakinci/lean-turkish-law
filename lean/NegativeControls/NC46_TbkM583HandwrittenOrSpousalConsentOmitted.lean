/-
  NEGATIVE CONTROL 46 (6098 TBK m. 583/1 & m. 584/1):
  Deliberately FALSE legal claim: a suretyship contract lacking guarantor's own
  handwritten maximum amount or missing timely written spousal consent is valid
  (`.sat`) under binding positive law (`r_bindingIbbgk2018`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible

open TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible
open TrLaw.Reasoning.Verdict

theorem nc46_false_tbk_m583_handwritten_or_spousal_consent_omitted_valid :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessSuretyMissingHandwrittenMaxAmount).verdict.status = .sat ∨
    (evalPersonalSecurity r_bindingIbbgk2018 witnessSuretyMissingSpousalConsent).verdict.status = .sat := by
  decide

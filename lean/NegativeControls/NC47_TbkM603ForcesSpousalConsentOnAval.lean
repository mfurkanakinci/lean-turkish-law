/-
  NEGATIVE CONTROL 47 (6098 TBK m. 603, 6102 TTK m. 700-702 & Yargitay IBBGK 20.4.2018 E.2017/4 K.2018/5):
  Deliberately FALSE legal claim: under binding positive law (`r_bindingIbbgk2018`,
  binding via 2797 m. 45/5), TBK m. 603 forces TBK m. 584 spousal consent onto a
  negotiable-instrument aval, rendering a married natural person's valid aval without
  spousal consent void (`.viol`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible

open TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible
open TrLaw.Reasoning.Verdict

theorem nc47_false_tbk_m603_forces_spousal_consent_on_aval :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessMarriedAvalWithoutSpousalConsent).verdict.status = .viol := by
  decide

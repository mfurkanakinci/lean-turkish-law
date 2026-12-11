/-
  NEGATIVE CONTROL 13 (TrLaw.Reasoning.Verdict):
  Deliberately FALSE legal claim: an open-texture undetermined verdict silently coerces to `.viol`.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.Verdict

open TrLaw.Reasoning.Verdict

theorem nc13_false_undet_coerced_to_viol :
    (Verdict.mkUndet (.openTexture .hakliNeden4857)).status = .viol := by
  decide

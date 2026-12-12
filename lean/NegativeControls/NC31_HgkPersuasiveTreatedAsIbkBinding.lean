/-
  NEGATIVE CONTROL 31 (2797 Yargitay Kanunu m. 45/5 & 4721 TMK m. 1/3):
  Deliberately FALSE legal claim: a general Yargitay HGK/CGK decision outside
  same-case remand (`yargitayHgkOrCgkGeneral`) is generally binding on adliye
  courts (`bindsTarget = true`) like a Yargitay IBK.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible

open TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible

theorem nc31_false_hgk_persuasive_treated_as_ibk_binding :
    bindsTarget .yargitayHgkOrCgkGeneral .judicialCourtAdliye = true := by
  decide

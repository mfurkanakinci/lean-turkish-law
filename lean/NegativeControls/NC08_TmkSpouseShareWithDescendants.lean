/-
  NEGATIVE CONTROL 08 (4721 TMK m. 499/1):
  Deliberately FALSE legal claim: a surviving spouse inheriting alongside first-degree
  descendants receives 1/2 of the estate instead of 1/4.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Tmk4721

open TrLaw.Codes.Tmk4721

theorem nc08_false_spouse_share_half_with_descendants :
    spouseLegalShare true (.firstZumre 2) = ⟨1, 2⟩ := by
  decide

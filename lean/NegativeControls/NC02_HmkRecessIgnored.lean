/-
  NEGATIVE CONTROL 02 (6100 HMK m. 102-104):
  Deliberately FALSE legal claim: a 14-day HMK appeal deadline served on 2026-07-15
  expires on 2026-07-29 inside judicial recess instead of extending to 2026-09-07.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Hmk6100

open TrLaw.Codes.Hmk6100
open TrLaw.Codes.Tatiller2429

theorem nc02_false_hmk_recess_ignored :
    computeHmkDeadline ⟨2026, 7, 15⟩ .istinafBasvurusu = ⟨2026, 7, 29⟩ := by
  decide

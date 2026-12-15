/-
  NEGATIVE CONTROL 68 (4721 TMK m. 506 / 5650 s.K. Swapped-Family Pre-Reform Share):
  Deliberately FALSE legal claim: even though `buggySwappedPre5650Disposable` satisfies
  universal pre-to-post reform monotonicity (`pre <= post`), it swaps the pre-Law-5650
  disposable shares of `spouse + direct siblings` (true 7/16) and `spouse + alive mother +
  father-side direct siblings` (true 13/32). Claiming that the swapped model returns 7/16
  for `famSpouseDirectSiblings` MUST be rejected by the Lean 4 kernel.
-/
import TrLaw.Codes.Tmk4721

open TrLaw.Codes.Tmk4721

theorem nc68_false_swapped_family_matches_true_pre5650_share :
    buggySwappedPre5650Disposable true famSpouseDirectSiblings = ⟨7, 16⟩ := by
  decide

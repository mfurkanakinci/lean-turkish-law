/-
  NEGATIVE CONTROL 64 (5510 / 7438 EYT — 506 Gecici m. 81/(A) Cohort Invariance):
  Deliberately FALSE claim that a female 4/a worker with first insurance entry on
  1981-09-08 (already exempt from any age requirement under 506 Temp. Art. 81/(A))
  is affected (`outcomeChanged`) by Law No. 7438 EYT rather than `unchanged`.
  The Lean 4 kernel MUST REJECT this proof!
-/
import TrLaw.CohortCharacterization

open TrLaw.TemporalDiff
open TrLaw.Codes.Emeklilik5510
open TrLaw.CohortCharacterization

theorem false_cohort_eyt_gecici81A_affected :
    let inp : RetirementInput := {
      gender := .female,
      birthDate := ⟨1962, 5, 10⟩,
      firstInsuranceDate := ⟨1981, 9, 8⟩,
      firstEntryStatus := .s4a,
      path := .full,
      last7y4a := 2520,
      total4a := 6000,
      premiumFulfillmentDate := ⟨2023, 3, 10⟩,
      claimDate := ⟨2023, 3, 10⟩
    }
    ((evalEmeklilikTemporalDiff .law7438_eyt inp).map (fun r => r.diffClass)) =
      some .outcomeChanged := by
  decide

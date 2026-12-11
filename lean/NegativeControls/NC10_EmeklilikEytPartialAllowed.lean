/-
  NEGATIVE CONTROL 10 (5510 Gecici m. 95 EYT):
  Deliberately FALSE legal claim: EYT removes the statutory age requirement for 3,600-day
  partial old-age retirement (.partialAge).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Emeklilik5510

open TrLaw.Codes.Emeklilik5510

theorem nc10_false_eyt_applies_to_partial :
    (computeRetirement {
      gender := .female, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩,
      path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2025, 1, 1⟩, claimDate := ⟨2026, 12, 10⟩
    }).eytApplies = true := by
  decide

/-
  NEGATIVE CONTROL 06 (193 GVK m. 23/18 last sentence):
  Deliberately FALSE legal claim: a secondary employer (isHighestWageEmployer = false)
  receives a positive minimum-wage tax exemption.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Gvk193

open TrLaw.Codes.Gvk193

theorem nc06_false_gvk_secondary_employer_exempt :
    (evaluateWageTax {
      tariff := tariff2026Wage,
      annualTaxBase := 500000,
      minWageAnnualBase := minWageAnnualBase2026,
      isWageIncome := true,
      isHighestWageEmployer := false
    }).exemptionTax > 0 := by
  decide

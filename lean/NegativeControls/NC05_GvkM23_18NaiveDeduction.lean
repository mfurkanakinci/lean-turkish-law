/-
  NEGATIVE CONTROL 05 (193 GVK m. 23/18):
  Deliberately FALSE legal claim: the 2026 minimum-wage income tax exemption behaves like a
  naive tax-base deduction (computeTax tariff (income - minBase)) rather than statutory tax-credit
  bracket inclusion (computeWageTaxPayable tariff minBase income) at 600,000 TL.
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Codes.Gvk193

open TrLaw.Codes.Gvk193

theorem nc05_false_gvk_m23_18_naive_deduction :
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 600000 =
      computeTax tariff2026Wage (600000 - minWageAnnualBase2026) := by
  decide

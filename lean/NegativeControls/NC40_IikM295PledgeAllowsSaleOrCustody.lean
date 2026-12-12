/-
  NEGATIVE CONTROL 40 (2004 IIK m. 295/1 & m. 295/2):
  Deliberately FALSE legal claim: during a concordat moratorium, a valid pledged
  claim permits taking a custody measure (`takeCustodyMeasure`) or selling the
  pledged asset without court permission (`courtPermissionGranted = .no`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.ConcordatStayDefeasible

open TrLaw.Reasoning.ConcordatStayDefeasible
open TrLaw.Reasoning.Verdict

theorem nc40_false_iik_m295_pledge_allows_sale_or_custody :
    (evalPledgedClaimM295 r_canonical2026 {
      moratoriumStage := some .definitive,
      action := some .takeCustodyMeasure,
      isValidPledgedClaim := .yes
    }).verdict.status = .sat ∨
    (evalPledgedClaimM295 r_canonical2026 {
      moratoriumStage := some .temporary,
      action := some .sellPledgedAsset,
      isValidPledgedClaim := .yes,
      assetDepreciatingInValue := .yes,
      commissionerOpinionObtained := .yes,
      courtPermissionGranted := .no
    }).verdict.status = .sat := by
  decide

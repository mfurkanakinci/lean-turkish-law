/-
  NEGATIVE CONTROL 39 (6100 HMK m. 439, 4686 MTK m. 15 & Aleyhe Bozma Yasagi):
  Deliberately FALSE legal claim: pure merits review (`revision au fond`) without
  any statutory annulment ground justifies arbitration award annulment (`.sat`),
  or worsening a sole appellant's judgment with no cross-appeal and no public
  order implication is lawful (`.sat`).
  The Lean 4 kernel MUST reject this theorem.
-/
import TrLaw.Reasoning.CivilProcedureRemediesDefeasible

open TrLaw.Reasoning.CivilProcedureRemediesDefeasible
open TrLaw.Reasoning.Verdict

theorem nc39_false_hmk_m439_merits_review_or_reformatio_in_peius_allowed :
    (evalArbitrationAnnulment r_orthodox {
      regime := .domesticHmkM439,
      notifyDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 20⟩,
      meritsErrorOnly := true,
      nonArbitrableSubject := .no,
      publicOrderViolation := .no
    }).verdict.status = .sat ∨
    (evalReformatioInPeius r_orthodox {
      onlyOnePartyAppealed := true,
      crossAppeal := false,
      publicOrderImplicated := .no,
      worsensSoleAppellantJudgment := true
    }).status = .sat := by
  decide

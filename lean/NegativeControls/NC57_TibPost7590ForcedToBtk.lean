/-
  NEGATIVE CONTROL 57 (Law 7590 Art. 27/2-ı & Art. 26 / Law 7545 Prov. Art. 2):
  After Law 7590 enters into force on 31 July 2026 (RG 33326), a TIB agency reference still resolves to BTK instead of Siber Guvenlik Baskanligi.
  The Lean 4 kernel MUST REJECT this false claim.
-/
import TrLaw.InstitutionSuccession

open TrLaw.InstitutionSuccession

theorem nc57_tib_post_7590_forced_to_btk_false :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 31⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor =
      some "btk" := by
  decide

/-
  TrLaw/InstitutionSuccession.lean
  Tarihli ve gorev kapsamli mulga kurum / kurumsal halefiyet cekirdegi (Lean 4).

  Tasarim ilkeleri:
    - Sifir Mathlib, sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom.
    - Takvim gecersizligi (`2026-02-29`, `0000-01-01`) ve bozuk gecis kayitlari
      (`effectiveUntil < effectiveFrom`) acikca `.undet` ile teshis edilir.
    - Kurum (`organ`, `office`, `court`), kadro/unvan (`cadreTitle`) ve norm turu
      (`instrumentType` - orn. tuzuk AY Gecici m. 21/F) acikca ayrilir.
    - Yetki kullanimi (`authorityExercise`), atif yonlendirmesi (`referenceRedirection`),
      dosya devri (`docketTransfer`) ve malvarligi devri (`assetTransfer`) ayri iliskilerdir;
      ne `assetTransfer` ne de `docketTransfer` aktif yetki devrinde halef cozer.
    - Gecici maddedeki aktif gorev/yetki devri sirf gecici maddede oldugu icin dislanmaz.
    - Eksik veya celisen halefiyet kesin ihlale (`.viol`) zorlanmaz; `.undet` dondurur.
    - TIB cift tarihli halefiyeti (kurum `tib_agency_reference` ve baskan `tib_head_reference` ayri):
      30.07.2026 -> BTK / BTK Baskani (671 KHK m. 22 / 6757 m. 19),
      31.07.2026 -> Siber Guvenlik Baskanligi / Siber Guvenlik Baskani (7590 m. 27/2-ı & m. 26 / 7545 Gecici m. 2, RG 31.07.2026/33326).
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict
import TrLaw.BillPreAudit

namespace TrLaw.InstitutionSuccession

open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict
open TrLaw.BillPreAudit

/-- Sicildeki varlik turu. -/
inductive EntityKind where
  | organ
  | office
  | court
  | cadreTitle
  | instrumentType
  deriving DecidableEq, Repr

/-- Halefiyet veya gecis iliskisi turu. -/
inductive RelationKind where
  | authorityExercise
  | referenceRedirection
  | docketTransfer
  | assetTransfer
  | splitMultiSuccessor
  | abolishedWithoutSuccessor
  | titleAbolished
  deriving DecidableEq, Repr

/-- Kanun metnindeki gecis baglami (gecici maddedeki aktif devir tarihsel baglamdan ayrilir). -/
inductive MentionContext where
  | explicitHistoricalOrMulga
  | activeProvisionalTransfer
  | activeAuthorityGrant
  | descriptiveMention
  deriving DecidableEq, Repr

/-- Tarihli ve gorev kapsamli tekil gecis kurali. -/
structure DatedTransition where
  relationKind   : RelationKind
  successorId    : Option String
  subjectScope   : String
  effectiveFrom  : SimpleDate
  effectiveUntil : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- Tekil gecis kaydinin takvim ve kronoloji gecerliligi (`effectiveFrom ≤ effectiveUntil`). -/
def isValidTransitionRecord (tr : DatedTransition) : Bool :=
  isValidCalendarDate tr.effectiveFrom &&
    match tr.effectiveUntil with
    | none    => true
    | some eu => isValidCalendarDate eu && lexDateLe tr.effectiveFrom eu

/-- Bir gecis kuralinin verilen tarihte ve konuda uygulanabilir olup olmadigi. -/
def isTransitionApplicable
    (tr : DatedTransition)
    (asOf : SimpleDate)
    (queryScope : Option String := none) : Bool :=
  if !isValidCalendarDate asOf || !isValidTransitionRecord tr then
    false
  else
    let afterStart := lexDateLe tr.effectiveFrom asOf
    let beforeEnd :=
      match tr.effectiveUntil with
      | none    => true
      | some eu => lexDateLe asOf eu
    let scopeOk :=
      match queryScope with
      | none    => tr.subjectScope == "general"
      | some qs => tr.subjectScope == qs || tr.subjectScope == "general"
    afterStart && beforeEnd && scopeOk

/-- Verilen tarih ve konu kapsaminda etkin olan gecis kurallarini suzer. -/
def activeTransitionsOn
    (transitions : List DatedTransition)
    (asOf : SimpleDate)
    (queryScope : Option String := none) : List DatedTransition :=
  transitions.filter (fun tr => isTransitionApplicable tr asOf queryScope)

/-- Kurum atfi degerlendirme sonucu. -/
structure InstitutionEvalResult where
  resolvedSuccessor : Option String
  verdict           : Verdict
  deriving DecidableEq

/-- Tarihli ve baglam-duyarli kurum halefiyeti degerlendiricisi:
    - Gecersiz sorgu tarihi (`!isValidCalendarDate asOf`) veya bozuk gecis kaydi
      (`!isValidTransitionRecord`) HER baglamda (tarihsel baglam dahil) acikca `.undet` ile teshis edilir.
    - Gecerli tarih ve kayitlarla `explicitHistoricalOrMulga` her zaman `.sat`.
    - `activeProvisionalTransfer` dislanmaz; etkin gecis kurallarina gore degerlendirilir.
    - Yalniz `authorityExercise` ve `referenceRedirection` aktif yetki/atif halefi cozer.
    - `docketTransfer` yalniz `activeProvisionalTransfer` (derdest dosya devri) baglaminda
      cozulur; aktif yetki/atif sorgusunda asla halef olarak dondurulmez.
    - `assetTransfer` hicbir yetki/atif baglaminda halef cozulmez. -/
def evalInstitutionMention
    (transitions : List DatedTransition)
    (asOf : SimpleDate)
    (ctx : MentionContext)
    (queryScope : Option String := none) : InstitutionEvalResult :=
  if !isValidCalendarDate asOf then
    { resolvedSuccessor := none
      verdict := Verdict.mkUndet (.missingFact "invalid_calendar_date") }
  else if transitions.any (fun tr => !isValidTransitionRecord tr) then
    { resolvedSuccessor := none
      verdict := Verdict.mkUndet (.missingFact "malformed_transition_record") }
  else
    match ctx with
    | .explicitHistoricalOrMulga =>
      { resolvedSuccessor := none, verdict := Verdict.mkSat }
    | _ =>
      let act := activeTransitionsOn transitions asOf queryScope
      match act with
      | [] =>
        { resolvedSuccessor := none
          verdict := Verdict.mkUndet (.missingFact "institution_no_active_transition_on_date") }
      | [tr] =>
        match tr.relationKind with
        | .authorityExercise | .referenceRedirection =>
          { resolvedSuccessor := tr.successorId
            verdict := Verdict.mkUndet (.openTexture (.custom "bridged_drafting_debt")) }
        | .docketTransfer =>
          match ctx with
          | .activeProvisionalTransfer =>
            { resolvedSuccessor := tr.successorId
              verdict := Verdict.mkUndet (.openTexture (.custom "bridged_provisional_docket_transfer")) }
          | _ =>
            { resolvedSuccessor := none
              verdict := Verdict.mkUndet (.openTexture (.custom "docket_transfer_not_authority_bridge")) }
        | .assetTransfer =>
          { resolvedSuccessor := none
            verdict := Verdict.mkUndet (.openTexture (.custom "asset_transfer_not_authority_bridge")) }
        | .splitMultiSuccessor | .titleAbolished =>
          { resolvedSuccessor := none
            verdict := Verdict.mkUndet (.openTexture (.custom "ambiguous_or_split_successor")) }
        | .abolishedWithoutSuccessor =>
          match ctx with
          | .activeAuthorityGrant =>
            { resolvedSuccessor := none
              verdict := Verdict.mkViol "defunct_organ_active_authority_grant" }
          | _ =>
            { resolvedSuccessor := none
              verdict := Verdict.mkUndet (.openTexture (.custom "abolished_organ_non_authority_review")) }
      | _ :: _ :: _ =>
        { resolvedSuccessor := none
          verdict := Verdict.mkUndet (.openTexture (.custom "conflicting_multiple_transitions")) }

/-- TIB cift donemli resmi gecis kaydi (kurum `tib_agency_reference` ile baskan `tib_head_reference` ayri):
    - 17.08.2016 .. 30.07.2026: BTK / BTK Baskani (`671 KHK m. 22`, `6757 m. 19`)
    - 31.07.2026+ : Siber Guvenlik Baskanligi / Siber Guvenlik Baskani (`7590 m. 27/2-ı` ve `m. 26 / 7545 Gecici m. 2`, RG 31.07.2026/33326) -/
def tibTransitions : List DatedTransition :=
  [ { relationKind := .referenceRedirection
      successorId := some "btk"
      subjectScope := "tib_agency_reference"
      effectiveFrom := ⟨2016, 8, 17⟩
      effectiveUntil := some ⟨2026, 7, 30⟩ },
    { relationKind := .referenceRedirection
      successorId := some "siber-guvenlik-baskanligi"
      subjectScope := "tib_agency_reference"
      effectiveFrom := ⟨2026, 7, 31⟩
      effectiveUntil := none },
    { relationKind := .referenceRedirection
      successorId := some "btk-baskani"
      subjectScope := "tib_head_reference"
      effectiveFrom := ⟨2016, 8, 17⟩
      effectiveUntil := some ⟨2026, 7, 30⟩ },
    { relationKind := .referenceRedirection
      successorId := some "siber-guvenlik-baskani"
      subjectScope := "tib_head_reference"
      effectiveFrom := ⟨2026, 7, 31⟩
      effectiveUntil := none } ]

/-! ### Evrensel ve Somut Teoremler -/

theorem historical_context_always_sat (trs : List DatedTransition) (asOf : SimpleDate) (qs : Option String)
    (hValidDate : isValidCalendarDate asOf = true)
    (hValidTrs : trs.any (fun tr => !isValidTransitionRecord tr) = false) :
    (evalInstitutionMention trs asOf .explicitHistoricalOrMulga qs).verdict.status = .sat := by
  simp [evalInstitutionMention, hValidDate, hValidTrs, Verdict.mkSat]

theorem invalid_asof_date_never_resolves (trs : List DatedTransition) (asOf : SimpleDate)
    (ctx : MentionContext) (qs : Option String)
    (hInv : isValidCalendarDate asOf = false) :
    (evalInstitutionMention trs asOf ctx qs).resolvedSuccessor = none ∧
      (evalInstitutionMention trs asOf ctx qs).verdict.status = .undet := by
  simp [evalInstitutionMention, hInv, Verdict.mkUndet]

theorem malformed_transition_diagnosed_as_undet (tr : DatedTransition) (asOf : SimpleDate)
    (ctx : MentionContext) (qs : Option String)
    (hValidDate : isValidCalendarDate asOf = true)
    (hBadTr : isValidTransitionRecord tr = false) :
    (evalInstitutionMention [tr] asOf ctx qs).verdict.status = .undet := by
  simp [evalInstitutionMention, hValidDate, hBadTr, Verdict.mkUndet]

theorem active_provisional_not_excluded_when_no_transition (asOf : SimpleDate) :
    (evalInstitutionMention [] asOf .activeProvisionalTransfer none).verdict.status = .undet := by
  simp only [evalInstitutionMention, activeTransitionsOn]
  cases isValidCalendarDate asOf <;> simp [Verdict.mkUndet]

theorem active_provisional_resolves_single_redirection (asOf : SimpleDate)
    (tr : DatedTransition)
    (hApp : isTransitionApplicable tr asOf none = true)
    (hKind : tr.relationKind = .referenceRedirection) :
    (evalInstitutionMention [tr] asOf .activeProvisionalTransfer none).resolvedSuccessor = tr.successorId := by
  have hValidDate : isValidCalendarDate asOf = true := by
    by_cases h : isValidCalendarDate asOf = true
    · exact h
    · have hf : isValidCalendarDate asOf = false := by cases hc : isValidCalendarDate asOf <;> simp_all
      simp [isTransitionApplicable, hf] at hApp
  have hValidTr : isValidTransitionRecord tr = true := by
    by_cases h : isValidTransitionRecord tr = true
    · exact h
    · have hf : isValidTransitionRecord tr = false := by cases hc : isValidTransitionRecord tr <;> simp_all
      simp [isTransitionApplicable, hValidDate, hf] at hApp
  simp [evalInstitutionMention, activeTransitionsOn, hValidDate, hValidTr, hApp, hKind]

theorem asset_transfer_never_resolves_authority_successor (asOf : SimpleDate) (tr : DatedTransition)
    (hKind : tr.relationKind = .assetTransfer) :
    (evalInstitutionMention [tr] asOf .activeAuthorityGrant none).resolvedSuccessor = none := by
  simp only [evalInstitutionMention, activeTransitionsOn]
  cases h1 : isValidCalendarDate asOf
  · simp
  · cases h2 : isValidTransitionRecord tr
    · simp [h2]
    · cases hApp : isTransitionApplicable tr asOf none <;> simp [h2, List.filter, hApp, hKind]

theorem docket_transfer_never_resolves_active_authority (asOf : SimpleDate) (tr : DatedTransition)
    (hKind : tr.relationKind = .docketTransfer) :
    (evalInstitutionMention [tr] asOf .activeAuthorityGrant none).resolvedSuccessor = none := by
  simp only [evalInstitutionMention, activeTransitionsOn]
  cases h1 : isValidCalendarDate asOf
  · simp
  · cases h2 : isValidTransitionRecord tr
    · simp [h2]
    · cases hApp : isTransitionApplicable tr asOf none <;> simp [h2, List.filter, hApp, hKind]

theorem multiple_active_transitions_yield_undet (t1 t2 : DatedTransition) (rest : List DatedTransition)
    (asOf : SimpleDate) (qs : Option String)
    (hValidAll : (t1 :: t2 :: rest).any (fun tr => !isValidTransitionRecord tr) = false)
    (h1 : isTransitionApplicable t1 asOf qs = true)
    (h2 : isTransitionApplicable t2 asOf qs = true) :
    (evalInstitutionMention (t1 :: t2 :: rest) asOf .activeAuthorityGrant qs).resolvedSuccessor = none ∧
    (evalInstitutionMention (t1 :: t2 :: rest) asOf .activeAuthorityGrant qs).verdict.status = .undet := by
  have hValidDate : isValidCalendarDate asOf = true := by
    by_cases h : isValidCalendarDate asOf = true
    · exact h
    · have hf : isValidCalendarDate asOf = false := by cases hc : isValidCalendarDate asOf <;> simp_all
      simp [isTransitionApplicable, hf] at h1
  simp [evalInstitutionMention, activeTransitionsOn, hValidDate, hValidAll, h1, h2, Verdict.mkUndet]

theorem missing_transition_never_viol (trs : List DatedTransition) (asOf : SimpleDate)
    (qs : Option String)
    (hEmpty : activeTransitionsOn trs asOf qs = []) :
    (evalInstitutionMention trs asOf .activeAuthorityGrant qs).verdict.status ≠ .viol := by
  simp only [evalInstitutionMention]
  cases isValidCalendarDate asOf
  · simp [Verdict.mkUndet]
  · cases trs.any (fun tr => !isValidTransitionRecord tr)
    · simp [hEmpty, Verdict.mkUndet]
    · simp [Verdict.mkUndet]

theorem abolished_without_successor_active_grant_is_viol (asOf : SimpleDate) (tr : DatedTransition)
    (hApp : isTransitionApplicable tr asOf none = true)
    (hKind : tr.relationKind = .abolishedWithoutSuccessor) :
    (evalInstitutionMention [tr] asOf .activeAuthorityGrant none).verdict.status = .viol := by
  have hValidDate : isValidCalendarDate asOf = true := by
    by_cases h : isValidCalendarDate asOf = true
    · exact h
    · have hf : isValidCalendarDate asOf = false := by cases hc : isValidCalendarDate asOf <;> simp_all
      simp [isTransitionApplicable, hf] at hApp
  have hValidTr : isValidTransitionRecord tr = true := by
    by_cases h : isValidTransitionRecord tr = true
    · exact h
    · have hf : isValidTransitionRecord tr = false := by cases hc : isValidTransitionRecord tr <;> simp_all
      simp [isTransitionApplicable, hValidDate, hf] at hApp
  simp [evalInstitutionMention, activeTransitionsOn, hValidDate, hValidTr, hApp, hKind, Verdict.mkViol]

theorem tib_2026_07_30_resolves_btk :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 30⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor
      = some "btk" := by
  decide

theorem tib_2026_07_31_resolves_siber_guvenlik :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 31⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor
      = some "siber-guvenlik-baskanligi" := by
  decide

theorem tib_head_2026_07_30_resolves_btk_baskani :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 30⟩ .activeAuthorityGrant (some "tib_head_reference")).resolvedSuccessor
      = some "btk-baskani" := by
  decide

theorem tib_head_2026_07_31_resolves_siber_guvenlik_baskani :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 31⟩ .activeAuthorityGrant (some "tib_head_reference")).resolvedSuccessor
      = some "siber-guvenlik-baskani" := by
  decide

theorem tib_invalid_date_2026_02_29_is_undet :
    (evalInstitutionMention tibTransitions ⟨2026, 2, 29⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor = none ∧
    (evalInstitutionMention tibTransitions ⟨2026, 2, 29⟩ .activeAuthorityGrant (some "tib_agency_reference")).verdict.status = .undet := by
  decide

theorem tib_dual_date_distinct_successors :
    (evalInstitutionMention tibTransitions ⟨2026, 7, 30⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor ≠
    (evalInstitutionMention tibTransitions ⟨2026, 7, 31⟩ .activeAuthorityGrant (some "tib_agency_reference")).resolvedSuccessor := by
  decide

end TrLaw.InstitutionSuccession

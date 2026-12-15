/-
  TrLaw/BillPreAudit.lean
  Bes katmanli TBMM Kanun Teklifi On-Denetimi ve Degisiklik Simulasyonu cekirdegi (Lean 4).

  Tasarim ilkeleri:
    - Sifir Mathlib, sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom.
    - Takvim gecersizligi (`year = 0`, `2026-02-29` vb.) veya `publicationDate < enactmentDate`
      asla kesin `.sat` veya `.viol` uretmez; `.undet` dondurur.
    - Fikra kaymasi (teselsul) matematigi: sona ekleme (`append`) ve yeri koruyarak ilga
      (`repealPreserveSlot`) hicbir mevcut sira numarasini degistirmez; araya ekleme
      (`insertAfter`, `insertBefore`) etkilenen sira numaralarini birebir (injektif) kaydirir.
    - Yururluk zaman cizelgesi: 10 sayili CBK m. 7 (ayri yururluk tarihi belirtilmemisse
      yayim gunu), AY m. 153/3 (AYM iptal ertelemesi en cok 1 yil; erteleme tarihinin yayimdan
      once verilmesi gecersiz girdi `.undet`), AY m. 153/4 (erteleme sonrasinda ikame gecikmesi
      hukuki bosluk incelemesi `.undet` uretir) ve ilga-ikame boslugu bagimsiz olarak birlikte
      degerlendirilir (AYM dali ilga boslugunu gizlemez).
    - Ikincil mevzuat dayanak degisikligi: alternatif dayanak bilinmedikce otomatik `.viol`
      degil, `.undet` (inceleme gerektirir) dondurur.
    - Yeniden duzenleme (reenactment) mulga/iptal dugumu aktiflestirir.
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Schema
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.BillPreAudit

open TrLaw
open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-- Gregoryen artik yil denetimi. -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

/-- Bir yil ve aydaki gun sayisi (gecersiz ay icin 0). -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Gregoryen takvim gecerliligi (`year ≥ 1`, `1 ≤ month ≤ 12`, `1 ≤ day ≤ daysInMonth`).
    1970 oncesi gecerli tarihsel tarihleri (orn. `1924-04-20`) kabul eder;
    `0000-01-01` ve `2026-02-29` gibi gecersiz tarihleri reddeder. -/
def isValidCalendarDate (d : SimpleDate) : Bool :=
  d.year ≥ 1 && d.month ≥ 1 && d.month ≤ 12 && d.day ≥ 1 && d.day ≤ daysInMonth d.year d.month

/-- Opsiyonel takvim tarihi gecerliligi. -/
def isValidOptDate : Option SimpleDate → Bool
  | none => true
  | some d => isValidCalendarDate d

/-- Bir takvim tarihine bir yil ekler (29 Subat -> sonraki yil 28 Subat). -/
def addOneYearClamped (d : SimpleDate) : SimpleDate :=
  let y' := d.year + 1
  let maxD := daysInMonth y' d.month
  ⟨y', d.month, if d.day > maxD then maxD else d.day⟩

/-- Tarih karsilastirma (1970 oncesi dahil tam sozluk sirasi `year, month, day`). -/
def lexDateLe (a b : SimpleDate) : Bool :=
  a.year < b.year ||
    (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day ≤ b.day)))

def lexDateLt (a b : SimpleDate) : Bool :=
  lexDateLe a b && (a != b)

/-- Bir fikra degisiklik isleminin sira numarasina etkisi. -/
inductive ShiftOperation where
  | append
  | repealPreserveSlot (repealedOrd : Nat)
  | insertAfter (afterOrd count : Nat)
  | insertBefore (beforeOrd count : Nat)
  deriving DecidableEq, Repr

/-- Mevcut bir fikra sira numarasinin islem sonrasindaki yeni sira numarasi. -/
def mapOrdinal (op : ShiftOperation) (oldOrd : Nat) : Nat :=
  match op with
  | .append                     => oldOrd
  | .repealPreserveSlot _       => oldOrd
  | .insertAfter afterOrd count => if oldOrd > afterOrd then oldOrd + count else oldOrd
  | .insertBefore beforeOrd count => if oldOrd ≥ beforeOrd then oldOrd + count else oldOrd

/-- Bir dis fikra atfinin teselsul kayma riski altinda olup olmadigi. -/
def isShiftHazard (op : ShiftOperation) (citedFikra : Nat) (repairedInSameBill : Bool) : Bool :=
  !repairedInSameBill && (mapOrdinal op citedFikra != citedFikra)

/-- 10 sayili CBK m. 7: Ayri yururluk tarihi belirtilmedikce kanun RG'de yayimlandigi gun yururluge girer. -/
def resolveEffectiveDate (publicationDate : SimpleDate) (explicitEffectiveDate? : Option SimpleDate) : SimpleDate :=
  match explicitEffectiveDate? with
  | some d => d
  | none   => publicationDate

/-- Bir kanun teklifinin zaman cizelgesi girdisi. -/
structure BillTimelineInput where
  enactmentDate?              : Option SimpleDate := none
  publicationDate             : SimpleDate
  explicitEffectiveDate?      : Option SimpleDate := none
  repealDate?                 : Option SimpleDate := none
  replacementDate?            : Option SimpleDate := none
  aymAnnulmentPublicationDate? : Option SimpleDate := none
  aymAnnulmentEffectiveDate?  : Option SimpleDate := none
  coveredByTransitionalRule   : Bool := false
  deriving DecidableEq, Repr

/-- Tum tarih girdilerinin takvim ve kronoloji acisindan gecerliligi. -/
def BillTimelineInput.datesValid (inp : BillTimelineInput) : Bool :=
  isValidCalendarDate inp.publicationDate &&
    isValidOptDate inp.enactmentDate? &&
    isValidOptDate inp.explicitEffectiveDate? &&
    isValidOptDate inp.repealDate? &&
    isValidOptDate inp.replacementDate? &&
    isValidOptDate inp.aymAnnulmentPublicationDate? &&
    isValidOptDate inp.aymAnnulmentEffectiveDate?

/-- Yururluk zaman cizelgesi bulgu turu (takvim farki ile hukuki bosluk ayrilir). -/
inductive TimelineOutcome where
  | coherent
  | coveredByTransitionalRegime
  | invalidDateInput
  | aymPostponementExceedsOneYear
  | unbridgedRepealGap
  | aymLegalVacuumRisk
  | potentialOverlap
  deriving DecidableEq, Repr

/-- Zaman cizelgesi degerlendiricisi (4 degerli `Verdict` dondurur):
    1. Tum tarih girdileri Gregoryen takvim, `enactment ≤ publication` ve
       `aymAnnulmentPublicationDate ≤ aymAnnulmentEffectiveDate` acisindan denetlenir.
    2. AY m. 153/3 bir yillik erteleme ust siniri (`.viol`), AY m. 153/4 iptal sonrasi
       hukuki bosluk incelemesi (`.undet`), ilga-ikame boslugu (`.viol`) ve cift rejim
       cakismasi (`.undet`) BIRLIKTE degerlendirilir; AYM dalinin uyumlu olmasi
       ilga-ikame boslugunu gizlemez. -/
def evalBillTimeline (inp : BillTimelineInput) : TimelineOutcome × Verdict :=
  if !inp.datesValid then
    (.invalidDateInput, Verdict.mkUndet (.missingFact "invalid_calendar_date"))
  else
    let enactmentBad :=
      match inp.enactmentDate? with
      | some en => lexDateLt inp.publicationDate en
      | none    => false
    let aymOrderBad :=
      match inp.aymAnnulmentPublicationDate?, inp.aymAnnulmentEffectiveDate? with
      | some ap, some ae => lexDateLt ae ap
      | _, _ => false
    if enactmentBad then
      (.invalidDateInput, Verdict.mkUndet (.missingFact "publication_before_enactment"))
    else if aymOrderBad then
      (.invalidDateInput, Verdict.mkUndet (.missingFact "aym_effective_before_publication"))
    else
      let eff := resolveEffectiveDate inp.publicationDate inp.explicitEffectiveDate?
      -- 1. AY m. 153/3 bir yillik erteleme siniri kontrolu
      let aymExceedsCeiling :=
        match inp.aymAnnulmentPublicationDate?, inp.aymAnnulmentEffectiveDate? with
        | some ap, some ae => lexDateLt (addOneYearClamped ap) ae
        | _, _ => false
      if aymExceedsCeiling then
        (.aymPostponementExceedsOneYear, Verdict.mkViol "aym_m153_3_postponement_exceeds_one_year")
      else
        -- 2. Ilga-ikame boslugu ve cakisma kontrolu (AYM dalindan bagimsiz her zaman calisir)
        let repealGap :=
          match inp.repealDate?, inp.replacementDate? with
          | some rd, some rpl => lexDateLt rd rpl
          | _, _ => false
        let repealOverlap :=
          match inp.repealDate?, inp.replacementDate? with
          | some rd, some rpl => lexDateLt rpl rd
          | _, _ => false
        -- 3. AY m. 153/4: AYM iptal yururluk tarihinden sonra ikame yururlugu (hukuki bosluk incelemesi)
        let aymVacuum :=
          match inp.aymAnnulmentEffectiveDate? with
          | some aymEff => lexDateLt aymEff eff
          | none => false
        if repealGap then
          if inp.coveredByTransitionalRule then
            (.coveredByTransitionalRegime, Verdict.mkSat)
          else
            (.unbridgedRepealGap, Verdict.mkViol "unbridged_repeal_replacement_gap")
        else if aymVacuum then
          if inp.coveredByTransitionalRule then
            (.coveredByTransitionalRegime, Verdict.mkSat)
          else
            (.aymLegalVacuumRisk, Verdict.mkUndet (.openTexture (.custom "aym_m153_4_post_annulment_vacuum_review")))
        else if repealOverlap then
          if inp.coveredByTransitionalRule then
            (.coveredByTransitionalRegime, Verdict.mkSat)
          else
            (.potentialOverlap, Verdict.mkUndet (.openTexture (.custom "potential_dual_regime_overlap")))
        else
          (.coherent, Verdict.mkSat)

/-- Ikincil mevzuat dayanak degisikligi degerlendiricisi:
    Alternatif kanuni dayanak dogrulanmadigi surece (`.unknown`) kesin ihlal (`.viol`)
    degil, `.undet` (hukukcu incelemesi gerektirir) dondurur. -/
def evalSecondaryDayanakImpact (dayanakModifiedOrRepealed : Bool) (alternativeBasisVerified : TriBool) : Verdict :=
  if !dayanakModifiedOrRepealed then
    Verdict.mkSat
  else
    match alternativeBasisVerified with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "secondary_dayanak_invalidated_no_alternative_basis"
    | .unknown => Verdict.mkUndet (.missingFact "secondary_alternative_statutory_basis_unverified")

/-- Yeniden duzenleme (`reenact`) isleminin hedef madde durumuna etkisi:
    Onceki durum mulga veya AYM iptalli olsa dahi yeniden duzenleme maddeyi aktiflestirir. -/
def applyReenactment (_ : ArticleStatus) : ArticleStatus := .active

/-- Degisiklik oncesi ve sonrasi kusur farki (delta). -/
structure DefectDelta (α : Type) where
  newDefects   : List α
  fixedDefects : List α

def computeDefectDelta [BEq α] (beforeDefects afterDefects : List α) : DefectDelta α :=
  { newDefects   := afterDefects.filter (fun x => !beforeDefects.contains x)
    fixedDefects := beforeDefects.filter (fun x => !afterDefects.contains x) }

/-! ### Evrensel Teoremler -/

theorem append_preserves_all_prior_ordinals (k : Nat) :
    mapOrdinal .append k = k := rfl

theorem append_never_shift_hazard (k : Nat) (rep : Bool) :
    isShiftHazard .append k rep = false := by
  simp [isShiftHazard, mapOrdinal]

theorem repeal_preserve_slot_preserves_all_neighbors (r k : Nat) :
    mapOrdinal (.repealPreserveSlot r) k = k := rfl

theorem repeal_preserve_slot_never_shift_hazard (r k : Nat) (rep : Bool) :
    isShiftHazard (.repealPreserveSlot r) k rep = false := by
  simp [isShiftHazard, mapOrdinal]

theorem teselsul_preserves_le_ordinals (afterOrd n k : Nat) (hLe : k ≤ afterOrd) :
    mapOrdinal (.insertAfter afterOrd n) k = k := by
  have hNotGt : ¬ (k > afterOrd) := Nat.not_lt.mpr hLe
  simp [mapOrdinal, hNotGt]

theorem teselsul_shifts_gt_ordinals (afterOrd n k : Nat) (hGt : k > afterOrd) :
    mapOrdinal (.insertAfter afterOrd n) k = k + n := by
  simp [mapOrdinal, hGt]

theorem teselsul_map_injective (afterOrd n k1 k2 : Nat)
    (h : mapOrdinal (.insertAfter afterOrd n) k1 = mapOrdinal (.insertAfter afterOrd n) k2) :
    k1 = k2 := by
  simp only [mapOrdinal] at h
  split at h <;> split at h <;> omega

theorem teselsul_unrepaired_gt_is_hazard (afterOrd n k : Nat) (hN : n > 0) (hGt : k > afterOrd) :
    isShiftHazard (.insertAfter afterOrd n) k false = true := by
  have hNe : k + n ≠ k := by omega
  simp [isShiftHazard, mapOrdinal, hGt, bne_iff_ne.mpr hNe]

theorem insert_before_preserves_lt_ordinals (beforeOrd n k : Nat) (hLt : k < beforeOrd) :
    mapOrdinal (.insertBefore beforeOrd n) k = k := by
  have hNotGe : ¬ (k ≥ beforeOrd) := Nat.not_le.mpr hLt
  simp [mapOrdinal, hNotGe]

theorem insert_before_shifts_ge_ordinals (beforeOrd n k : Nat) (hGe : k ≥ beforeOrd) :
    mapOrdinal (.insertBefore beforeOrd n) k = k + n := by
  simp [mapOrdinal, hGe]

theorem insert_before_map_injective (beforeOrd n k1 k2 : Nat)
    (h : mapOrdinal (.insertBefore beforeOrd n) k1 = mapOrdinal (.insertBefore beforeOrd n) k2) :
    k1 = k2 := by
  simp only [mapOrdinal] at h
  split at h <;> split at h <;> omega

theorem insert_before_unrepaired_ge_is_hazard (beforeOrd n k : Nat) (hN : n > 0) (hGe : k ≥ beforeOrd) :
    isShiftHazard (.insertBefore beforeOrd n) k false = true := by
  have hNe : k + n ≠ k := by omega
  simp [isShiftHazard, mapOrdinal, hGe, bne_iff_ne.mpr hNe]

theorem repaired_in_same_bill_clears_hazard (op : ShiftOperation) (k : Nat) :
    isShiftHazard op k true = false := by
  simp [isShiftHazard]

theorem cbk10_m7_default_effective_is_publication (pub : SimpleDate) :
    resolveEffectiveDate pub none = pub := rfl

theorem explicit_effective_overrides_publication (pub eff : SimpleDate) :
    resolveEffectiveDate pub (some eff) = eff := rfl

theorem invalid_dates_never_sat_or_viol (inp : BillTimelineInput) (hInv : inp.datesValid = false) :
    (evalBillTimeline inp).2.status = .undet := by
  simp [evalBillTimeline, hInv, Verdict.mkUndet]

theorem invalid_pub_date_2026_02_29_is_undet :
    (evalBillTimeline { publicationDate := ⟨2026, 2, 29⟩ }).2.status = .undet := by
  decide

theorem invalid_year_zero_is_undet :
    (evalBillTimeline { publicationDate := ⟨0, 1, 1⟩ }).2.status = .undet := by
  decide

theorem publication_before_enactment_is_undet :
    (evalBillTimeline { enactmentDate? := some ⟨2026, 7, 30⟩, publicationDate := ⟨2026, 7, 29⟩ }).2.status = .undet := by
  decide

theorem aym_coherent_does_not_hide_repeal_gap :
    (evalBillTimeline {
      publicationDate := ⟨2026, 1, 15⟩,
      repealDate? := some ⟨2026, 2, 1⟩,
      replacementDate? := some ⟨2026, 3, 1⟩,
      aymAnnulmentEffectiveDate? := some ⟨2026, 2, 1⟩,
      coveredByTransitionalRule := false
    }).2.status = .viol := by
  decide

theorem aym_postponement_over_one_year_is_viol :
    (evalBillTimeline {
      publicationDate := ⟨2026, 1, 15⟩,
      aymAnnulmentPublicationDate? := some ⟨2025, 1, 10⟩,
      aymAnnulmentEffectiveDate? := some ⟨2026, 1, 11⟩
    }).2.status = .viol := by
  decide

theorem aym_effective_before_publication_is_undet :
    (evalBillTimeline {
      publicationDate := ⟨2026, 1, 15⟩,
      aymAnnulmentPublicationDate? := some ⟨2025, 6, 10⟩,
      aymAnnulmentEffectiveDate? := some ⟨2025, 6, 9⟩
    }).2.status = .undet := by
  decide

theorem transitional_coverage_never_viol (inp : BillTimelineInput)
    (hValid : inp.datesValid = true)
    (hNoCeiling : (match inp.aymAnnulmentPublicationDate?, inp.aymAnnulmentEffectiveDate? with
      | some ap, some ae => lexDateLt (addOneYearClamped ap) ae
      | _, _ => false) = false)
    (hCov : inp.coveredByTransitionalRule = true) :
    (evalBillTimeline inp).2.status ≠ .viol := by
  unfold evalBillTimeline
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNoCeiling, hCov]
  by_cases h1 : (match inp.enactmentDate? with | some en => lexDateLt inp.publicationDate en | none => false) = true
  · simp [h1, Verdict.mkUndet]
  · simp only [h1]
    by_cases h1b : (match inp.aymAnnulmentPublicationDate?, inp.aymAnnulmentEffectiveDate? with | some ap, some ae => lexDateLt ae ap | _, _ => false) = true
    · simp [h1b, Verdict.mkUndet]
    · simp only [h1b]
      by_cases h2 : (match inp.repealDate?, inp.replacementDate? with | some rd, some rpl => lexDateLt rd rpl | _, _ => false) = true
      · simp [h2, Verdict.mkSat]
      · simp only [h2]
        by_cases h3 : (match inp.aymAnnulmentEffectiveDate? with | some aymEff => lexDateLt aymEff (resolveEffectiveDate inp.publicationDate inp.explicitEffectiveDate?) | none => false) = true
        · simp [h3, Verdict.mkSat]
        · simp only [h3]
          by_cases h4 : (match inp.repealDate?, inp.replacementDate? with | some rd, some rpl => lexDateLt rpl rd | _, _ => false) = true
          · simp [h4, Verdict.mkSat]
          · simp [h4, Verdict.mkSat]

theorem dayanak_unknown_basis_is_undet :
    (evalSecondaryDayanakImpact true .unknown).status = .undet := rfl

theorem reenactment_always_active (st : ArticleStatus) :
    applyReenactment st = .active := by
  cases st <;> rfl

theorem delta_new_defects_mem [BEq α] [LawfulBEq α] (beforeDef afterDef : List α) (x : α) :
    x ∈ (computeDefectDelta beforeDef afterDef).newDefects ↔ (x ∈ afterDef ∧ x ∉ beforeDef) := by
  simp [computeDefectDelta, List.mem_filter]

theorem delta_fixed_defects_mem [BEq α] [LawfulBEq α] (beforeDef afterDef : List α) (x : α) :
    x ∈ (computeDefectDelta beforeDef afterDef).fixedDefects ↔ (x ∈ beforeDef ∧ x ∉ afterDef) := by
  simp [computeDefectDelta, List.mem_filter]

/-! ### Ikincil Mevzuat Yetki Dayanak (`Dayanak`) vs Siradan Atif Ayrimi -/

/-- Bir ikincil duzenlemenin (yonetmelik/teblig/tuzuk) ust kanun maddesiyle iliski turu:
    - `enablingDayanak`: yonetmeligin "Dayanak" maddesinde duzenleme yetkisinin kaynagi olarak
      gosterilen kanun maddesi;
    - `ordinaryMention`: metnin govdesinde kanun maddesini yalnizca anan siradan atif. -/
inductive SecondaryReferenceKind where
  | enablingDayanak
  | ordinaryMention
  deriving DecidableEq, Repr

/-- Ikincil duzenlemeden birincil kanun maddesine kurulan iliski kaydi. -/
structure SecondaryRegulationLink where
  regulationId             : String
  targetLawId              : String
  targetArticle            : String
  refKind                  : SecondaryReferenceKind
  alternativeBasisVerified : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Belirli bir `(lawId, article)` maddesine dogrudan duzenleme yetkisi (`enablingDayanak`)
    baglantisi kuran TUM ikincil duzenleme kayitlarini dondurur (siradan atiflari dislar). -/
def findEnablingRegulationsFor (links : List SecondaryRegulationLink)
    (lawId article : String) : List SecondaryRegulationLink :=
  links.filter (fun l =>
    l.targetLawId == lawId && l.targetArticle == article && l.refKind == .enablingDayanak)

/-- Belirli bir `(lawId, article)` maddesini yalnizca siradan atifla anan ikincil duzenleme kayitlari. -/
def findOrdinaryMentionsFor (links : List SecondaryRegulationLink)
    (lawId article : String) : List SecondaryRegulationLink :=
  links.filter (fun l =>
    l.targetLawId == lawId && l.targetArticle == article && l.refKind == .ordinaryMention)

/-- Bir kanun maddesi degistirildiginde veya kaldirildiginda, o maddeyi `enablingDayanak` olarak
    kullanan TUM ikincil duzenlemeler icin dayanak etki kararini uretir. -/
def auditSecondaryEnablingImpact (links : List SecondaryRegulationLink)
    (lawId article : String) : List (String × Verdict) :=
  (findEnablingRegulationsFor links lawId article).map (fun l =>
    (l.regulationId, evalSecondaryDayanakImpact true l.alternativeBasisVerified))

/-- **Evrensel Dislama Teoremi (`ordinaryMention` asla `dayanak` listesine girmez)**:
    Yalnizca siradan atif (`ordinaryMention`) tasiyan hicbir ikincil duzenleme
    `findEnablingRegulationsFor` sonucuna dahil edilmez. -/
theorem enabling_regulations_excludes_ordinary_mentions
    (links : List SecondaryRegulationLink) (lawId article : String)
    (l : SecondaryRegulationLink) (hOrd : l.refKind = .ordinaryMention) :
    l ∉ findEnablingRegulationsFor links lawId article := by
  simp [findEnablingRegulationsFor, List.mem_filter, hOrd]

/-- **Evrensel Tamlik Teoremi (Birden Cok Yonetmelik Dayanak Baginin Eksiksiz Getirilmesi)**:
    Ayni kanun maddesini `enablingDayanak` olarak gosteren HER ikincil duzenleme
    `findEnablingRegulationsFor` sonucunun elemanidir (tek hedefle sinirlandirma yapilmaz). -/
theorem enabling_regulations_complete
    (links : List SecondaryRegulationLink) (lawId article : String)
    (l : SecondaryRegulationLink)
    (hMem : l ∈ links) (hLaw : l.targetLawId = lawId) (hArt : l.targetArticle = article)
    (hDay : l.refKind = .enablingDayanak) :
    l ∈ findEnablingRegulationsFor links lawId article := by
  simp [findEnablingRegulationsFor, List.mem_filter, hMem, hLaw, hArt, hDay]

/-- **Evrensel Bolumleme Teoremi**:
    Hedef `(lawId, article)` maddesine giden tum ikincil duzenleme baglari, `enablingDayanak`
    ve `ordinaryMention` alt kumelerine ayrik ve eksiksiz olarak bolunur. -/
theorem enabling_and_ordinary_partition_target_links
    (links : List SecondaryRegulationLink) (lawId article : String) :
    (findEnablingRegulationsFor links lawId article).length +
    (findOrdinaryMentionsFor links lawId article).length =
    (links.filter (fun l => l.targetLawId == lawId && l.targetArticle == article)).length := by
  unfold findEnablingRegulationsFor findOrdinaryMentionsFor
  induction links with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.filter_cons]
    by_cases hT : (l.targetLawId == lawId && l.targetArticle == article) = true
    · cases hK : l.refKind with
      | enablingDayanak =>
        simp [hT]
        omega
      | ordinaryMention =>
        simp [hT]
        omega
    · simp [hT]
      exact ih

/-- **Evrensel Cok-Hedefli Etki Koruma Teoremi**:
    `auditSecondaryEnablingImpact` ciktisinin uzunlugu tam olarak `findEnablingRegulationsFor`
    uzunluguna esittir; hicbir yetki-dayanakli yonetmelik kaybolmaz. -/
theorem enabling_impact_preserves_multi_regulation_count
    (links : List SecondaryRegulationLink) (lawId article : String) :
    (auditSecondaryEnablingImpact links lawId article).length =
    (findEnablingRegulationsFor links lawId article).length := by
  simp [auditSecondaryEnablingImpact]

/-- **Tanik (Iki Dayanak Yonetmeligi + Bir Siradan Atif)**:
    Bir kanun maddesinin iki yonetmelikte `enablingDayanak`, ucuncu bir yonetmelikte yalnizca
    `ordinaryMention` karsiligi oldugunda:
    - `findEnablingRegulationsFor` tam olarak ilk iki yonetmeligi (`REG_1`, `REG_2`) dondurur;
    - ucuncu yonetmelik (`REG_3`) dayanak listesine girmez;
    - etki listesi 2 kayitlidir (`REG_1` -> `.undet`, `REG_2` -> `.viol`). -/
theorem witness_two_dayanak_regulations_and_one_ordinary_mention :
    let links : List SecondaryRegulationLink := [
      { regulationId := "REG_1", targetLawId := "6698", targetArticle := "22",
        refKind := .enablingDayanak, alternativeBasisVerified := .unknown },
      { regulationId := "REG_2", targetLawId := "6698", targetArticle := "22",
        refKind := .enablingDayanak, alternativeBasisVerified := .no },
      { regulationId := "REG_3", targetLawId := "6698", targetArticle := "22",
        refKind := .ordinaryMention, alternativeBasisVerified := .no }
    ]
    let enabling := findEnablingRegulationsFor links "6698" "22"
    let impact := auditSecondaryEnablingImpact links "6698" "22"
    enabling.map (·.regulationId) = ["REG_1", "REG_2"] ∧
    impact.map (fun p => (p.1, p.2.status)) = [("REG_1", .undet), ("REG_2", .viol)] := by
  decide

end TrLaw.BillPreAudit

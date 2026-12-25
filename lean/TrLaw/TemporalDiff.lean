/-
  TrLaw/TemporalDiff.lean
  Zamansal Kanun Degisikligi Etki Analizi Cekirdegi (Uc-Sonuclu Sozlesme:
  eski rejim, yeni rejim ve gecis hukumleri dahil uygulanabilir sonuc)
  ve `lake exe trlaw temporal-diff --stdin` JSON dogrulama arayuzu.

  Kapsanan 6 kanun rejimi:
    1. `tck_31_law5377_and_7593`        — 5237 TCK m. 31 + m. 7/2 (5377/5 ve 7593/2)
    2. `hmk_109_4_law7589`              — 6100 HMK m. 107 / m. 109/4 / m. 448 (7589/19-20 & Gecici m. 1/10)
    3. `infaz_5275_law7242_and_7550`    — 5275 Infaz Kanunu (7242/48-49, Gecici m. 6 [30.03.2020], 7550/13-14 & Gecici m. 11, 7593/7 m. 107/5 cocuk 1=2)
    4. `emeklilik_5510_law7438_eyt_and_7538` — 5510 EYT (7438/1), 7538/14 engellilik ve 2024 Gecici m. 95 degisimsizlik kontrolu
    5. `gvk_193_m23_18_2025_vs_2026`    — 193 GVK m. 103 + m. 23/18 yillik tarife parametre guncellemesi
    6. `tib_5651_law7590`               — 5651 Ek m. 3/2 ve 7545 Gecici m. 2 TIB kurum/baskan halefiyeti (671 KHK m. 22 / 6757 m. 19 -> 7590 m. 27/2-ı & m. 26)

  Not: Bu modul yalniz otantik Lean 4 cekirdek fonksiyonlarini cagirir; ayri bir golge
  hesaplayici kurmaz. Harici SMT/Z3 araclarinin buldugu her tanik bu kapidan gecirilip
  `TrLaw.TemporalWitnesses` icinde kapali Lean teoremi olarak kanitlanir.
-/

import Lean.Data.Json
import TrLaw.Codes.Tck5237
import TrLaw.Codes.Infaz5275
import TrLaw.Codes.Emeklilik5510
import TrLaw.Codes.Gvk193
import TrLaw.Reasoning.PartialClaimAmendmentDefeasible
import TrLaw.InstitutionSuccession

namespace TrLaw.TemporalDiff

open Lean
open TrLaw.Iyuk
open TrLaw.Codes.Tck5237
open TrLaw.Codes.Infaz5275
open TrLaw.Codes.Emeklilik5510
open TrLaw.Codes.Gvk193
open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.PartialClaimAmendmentDefeasible
open TrLaw.InstitutionSuccession

/-! ### 1. Ortak takvim dogrulamasi ve uc-sonuclu siniflandirma -/

/-- Kesin Miladi takvim gecerliligi (`1900 <= year <= 2200`, gecerli ay ve gun). -/
def isValidDiffDate (d : SimpleDate) : Bool :=
  1900 ≤ d.year && d.year ≤ 2200 &&
  1 ≤ d.month && d.month ≤ 12 &&
  1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

/-- Saf sozlukbilimsel tarih anahtari (`YYYYMMDD`). -/
def diffDateKey (d : SimpleDate) : Nat :=
  d.year * 10000 + d.month * 100 + d.day

def diffDateLe (a b : SimpleDate) : Bool :=
  diffDateKey a ≤ diffDateKey b

/-- Kesin kronolojik oncelik (`a < b`, yani `a` gunu bitip ertesi gun veya sonrasi). -/
def diffDateLt (a b : SimpleDate) : Bool :=
  diffDateKey a < diffDateKey b

/-- Dahil yururluk kosulu (`effectiveDate <= queryDate`): hukum yururluk gunu `T`'de yururluktedir. -/
def isInForceInclusive (effectiveDate queryDate : SimpleDate) : Bool :=
  diffDateLe effectiveDate queryDate

/-- Kesin sonrası bekleme suresi tamamlanma kosulu (`waitingEndDate < queryDate`):
    bekleme suresinin son gunu `T`'de sure henuz dolmamistir; `T + 1` gununden itibaren dolmustur. -/
def isWaitingPeriodElapsedStrict (waitingEndDate queryDate : SimpleDate) : Bool :=
  diffDateLt waitingEndDate queryDate

/-- Ayni sinir tarihi `t` hem dahil yururluk baslangici hem bekleme suresinin son gunu
    oldugunda `t` gununde iki kosul birbirinden kesin bicimde ayrilir (`true` vs `false`). -/
theorem shared_boundary_inForce_vs_waitingElapsed_separation (t : SimpleDate) :
    isInForceInclusive t t = true ∧ isWaitingPeriodElapsedStrict t t = false := by
  unfold isInForceInclusive isWaitingPeriodElapsedStrict diffDateLe diffDateLt
  simp

/-- Ayni sinir tarihine gore bekleme suresinin dolmus olmasi (`d > t`), dahil yururluk
    kosulunu (`d >= t`) evrensel olarak icerir. -/
theorem waitingElapsed_implies_inForce_same_boundary (t d : SimpleDate)
    (hElapsed : isWaitingPeriodElapsedStrict t d = true) :
    isInForceInclusive t d = true := by
  unfold isInForceInclusive isWaitingPeriodElapsedStrict diffDateLe diffDateLt at *
  simp only [decide_eq_true_eq] at *
  omega

/-- 28 Temmuz 2020 (7251 s.K. m. 7 yururlugu) ortak sinirinda uc gunluk ayrisma tanigi:
    - 2020-07-27: yururlukte=false, bekleme doldu=false
    - 2020-07-28: yururlukte=true,  bekleme doldu=false
    - 2020-07-29: yururlukte=true,  bekleme doldu=true -/
theorem shared_boundary_2020_07_28_three_day_separation :
    let t : SimpleDate := ⟨2020, 7, 28⟩
    isInForceInclusive t ⟨2020, 7, 27⟩ = false ∧ isWaitingPeriodElapsedStrict t ⟨2020, 7, 27⟩ = false ∧
    isInForceInclusive t ⟨2020, 7, 28⟩ = true  ∧ isWaitingPeriodElapsedStrict t ⟨2020, 7, 28⟩ = false ∧
    isInForceInclusive t ⟨2020, 7, 29⟩ = true  ∧ isWaitingPeriodElapsedStrict t ⟨2020, 7, 29⟩ = true := by
  decide

/-- Uc-sonuclu zamansal fark siniflandirmasi:
    - `unchanged`: eski, yeni ve uygulanabilir sonuc ucunun tamaminda esittir (`old == new ∧ applicable == old`).
    - `transitionalDivergent`: eski ve yeni rejim esit gorunse dahi ozel gecis hukmu nedeniyle
      uygulanabilir sonuc ayrilir (`old == new ∧ applicable != old`).
    - `transitionalProtected`: kanuni gecis hukmu / geriye yurumezlik nedeniyle eski
      rejim sonucu korunur (`old != new ∧ applicable == old`).
    - `priorYearParameter`: yillik tarife parametre guncellemesinde (GVK m. 103/23-18)
      onceki vergi yili (`2025`) secildiginde donen ayri etiket (gecis hukmu degildir).
    - `outcomeChanged`: eski ve yeni rejim farkli sonuc uretir ve uygulanabilir sonuc
      eski rejimden ayrilir (`old != new ∧ applicable != old`). -/
inductive TemporalDiffClass where
  | unchanged
  | transitionalDivergent
  | transitionalProtected
  | priorYearParameter
  | outcomeChanged
  deriving DecidableEq, Repr

def TemporalDiffClass.toTag : TemporalDiffClass → String
  | .unchanged             => "unchanged"
  | .transitionalDivergent => "transitional_divergent"
  | .transitionalProtected => "transitional_protected"
  | .priorYearParameter    => "prior_year_tariff_selected"
  | .outcomeChanged        => "outcome_changed"

def classifyTriple {α : Type} [BEq α] (oldVal newVal appVal : α) : TemporalDiffClass :=
  if oldVal == newVal then
    if appVal == oldVal then .unchanged else .transitionalDivergent
  else if appVal == oldVal then
    .transitionalProtected
  else
    .outcomeChanged

/-- Evrensel siniflandirma degismezi 1: `unchanged` ancak eski, yeni ve uygulanabilir
    sonuclarin ucu de esitse (`old == new ∧ applicable == old`) uretilir. -/
theorem classifyTriple_eq_unchanged {α : Type} [BEq α] (oldVal newVal appVal : α)
    (hEq : (oldVal == newVal) = true)
    (hApp : (appVal == oldVal) = true) :
    classifyTriple oldVal newVal appVal = .unchanged := by
  unfold classifyTriple
  simp [hEq, hApp]

/-- Evrensel siniflandirma degismezi 2: `old == new` iken `applicable != old` olursa
    sonuc asla `unchanged` olarak gizlenmez, `transitionalDivergent` olarak isaretlenir. -/
theorem classifyTriple_divergent_requires_app_diff {α : Type} [BEq α] (oldVal newVal appVal : α)
    (hDiv : classifyTriple oldVal newVal appVal = .transitionalDivergent) :
    (oldVal == newVal) = true ∧ (appVal == oldVal) = false := by
  unfold classifyTriple at hDiv
  cases h1 : (oldVal == newVal) <;> cases h2 : (appVal == oldVal) <;> simp_all

/-- Evrensel siniflandirma degismezi 3: `transitionalProtected` sonucu ancak eski ve yeni
    rejim birbirinden farkli (`old != new`) ve uygulanabilir sonuc eski rejime esitse uretilir. -/
theorem classifyTriple_protected_requires_diff {α : Type} [BEq α] (oldVal newVal appVal : α)
    (hProt : classifyTriple oldVal newVal appVal = .transitionalProtected) :
    (oldVal == newVal) = false ∧ (appVal == oldVal) = true := by
  unfold classifyTriple at hProt
  cases h1 : (oldVal == newVal) <;> cases h2 : (appVal == oldVal) <;> simp_all

/-! ### 2. Rejim 1: 5237 TCK m. 31 + m. 7/2 (`v2005_original -> v2005_5377` ve `v2005_5377 -> v2026_7593`) -/

inductive TckTransitionKind where
  | law5377_2005 -- 5237 ilk metin (01.06.2005) -> 5377/5 (08.07.2005)
  | law7593_2026 -- 5377/5 (08.07.2005) -> 7593/2 (18.08.2026)
  deriving DecidableEq, Repr

structure TckTripleResult where
  oldOutcome            : PenaltyOutcome
  newOutcome            : PenaltyOutcome
  applicableOutcome     : PenaltyOutcome
  appliedVersion        : Option Tck31Version
  harsherBlockedByM7_2  : Bool
  diffClass             : TemporalDiffClass
  deriving DecidableEq, Repr

def evalTckOutcomeForVersion (v : Tck31Version) (inp : TckSentencingInput) : PenaltyOutcome :=
  if inp.age < 12 then .noCriminalLiability
  else if inp.age < 15 then
    match inp.culpability12to14 with
    | .absent       => .noCriminalLiability
    | .undetermined => .culpabilityUndetermined
    | .present      =>
      .computed (computePenaltyDaysForVersion v inp.baseDays inp.age
        inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
        (effectiveM31F4 inp.offense inp.judgeAppliesM31F4))
  else
    .computed (computePenaltyDaysForVersion v inp.baseDays inp.age
      inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
      (effectiveM31F4 inp.offense inp.judgeAppliesM31F4))

/-- Otantik `Tck5237` uzerinde uc-sonuclu zamansal karsilastirma.
    - 5237 TCK yururlugu (`2005-06-01`) oncesi tarihler reddedilir (`none`).
    - `law7593_2026` gecisi 5377 donemi veya sonrasi (`>= 2005-07-08`) suclari icin tanimlidir. -/
def evalTckTemporalDiff
    (transition : TckTransitionKind)
    (inp : TckSentencingInput)
    (offenseDate decisionDate : SimpleDate) : Option TckTripleResult :=
  if !isValidDiffDate offenseDate || !isValidDiffDate decisionDate then none
  else if !diffDateLe law5237EffectiveDate offenseDate then none
  else if !diffDateLe offenseDate decisionDate then none
  else if transition == .law7593_2026 && !diffDateLe law5377EffectiveDate offenseDate then none
  else
    let (vOld, vNew) := match transition with
      | .law5377_2005 => (Tck31Version.v2005_original, Tck31Version.v2005_5377)
      | .law7593_2026 => (Tck31Version.v2005_5377, Tck31Version.v2026_7593)
    let oldOut := evalTckOutcomeForVersion vOld inp
    let newOut := evalTckOutcomeForVersion vNew inp
    match computeTck7_2TypedTemporal inp offenseDate decisionDate with
    | .invalidDateRange => none
    | .noCriminalLiability =>
      some {
        oldOutcome := oldOut
        newOutcome := newOut
        applicableOutcome := .noCriminalLiability
        appliedVersion := none
        harsherBlockedByM7_2 := false
        diffClass := classifyTriple oldOut newOut .noCriminalLiability
      }
    | .culpabilityUndetermined =>
      some {
        oldOutcome := oldOut
        newOutcome := newOut
        applicableOutcome := .culpabilityUndetermined
        appliedVersion := none
        harsherBlockedByM7_2 := false
        diffClass := classifyTriple oldOut newOut .culpabilityUndetermined
      }
    | .computed tr =>
      let appOut := PenaltyOutcome.computed tr.appliedFinalDays
      some {
        oldOutcome := oldOut
        newOutcome := newOut
        applicableOutcome := appOut
        appliedVersion := some tr.appliedVersion
        harsherBlockedByM7_2 := tr.harsherBlockedByM7_2
        diffClass := classifyTriple oldOut newOut appOut
      }

/-! ### 3. Rejim 2: 6100 HMK m. 107 / m. 109/4 / m. 448 + 7589/19-20 & Gecici m. 1/10 -/

inductive HmkDiffActionKind where
  | filingOnly
  | m109_4Increase
  | m107_2Quantification
  deriving DecidableEq, Repr

structure HmkOutcomeSummary where
  verdictStatus     : StatusTag
  dispositionTag    : String
  legacyM107Allowed : Bool
  m109_4Available   : Bool
  deriving DecidableEq, Repr

structure HmkTripleResult where
  oldOutcome        : HmkOutcomeSummary
  newOutcome        : HmkOutcomeSummary
  applicableOutcome : HmkOutcomeSummary
  m448OutcomeTag    : String
  diffClass         : TemporalDiffClass
  deriving DecidableEq, Repr

def temporalDispositionTag : TemporalRegimeDisposition → String
  | .invalidDateOrChronology        => "invalidDateOrChronology"
  | .pre7589LegacyM107Allowed       => "pre7589LegacyM107Allowed"
  | .pre7589PartialM109LegacyPhase  => "pre7589PartialM109LegacyPhase"
  | .pre7589PartialM109ImmediateM448 => "pre7589PartialM109ImmediateM448"
  | .pre7589PartialM109NoLongerPending => "pre7589PartialM109NoLongerPending"
  | .pre7589FullClaim               => "pre7589FullClaim"
  | .post7589M107Repealed           => "post7589M107Repealed"
  | .post7589PartialM109WithM109_4  => "post7589PartialM109WithM109_4"
  | .post7589FullClaim              => "post7589FullClaim"

def m448OutcomeTag : HmkM448Outcome → String
  | .invalidDateOrChronology             => "invalidDateOrChronology"
  | .completedActPreservedUnderPriorRule => "completedActPreservedUnderPriorRule"
  | .newProceduralRuleAppliesImmediately => "newProceduralRuleAppliesImmediately"
  | .undeterminedCompletionStatus        => "undeterminedCompletionStatus"

/-- HMK m. 107/2 ve m. 109/4 degerlendirmesinde acikca tasinan maddi olgu varsayimlari.
    Sonucu etkileyen olgular varsayilan olarak `.unknown`'dur (eksik bilgi asla sessizce
    `.sat` uretmez); `.sat` icin olgular acikca verilmelidir. -/
structure HmkSubstantiveFacts where
  claimDivisible              : TriBool := .unknown
  expressWaiverAtFiling       : TriBool := .unknown
  investigationClosed         : TriBool := .unknown
  defendantConsentToExpansion : TriBool := .unknown
  priorM109_4IncreaseUsed     : TriBool := .unknown
  claimBecameDeterminable     : TriBool := .unknown
  withinJudicialPeriod        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Maddi onkosullarin tamaminin saglandigi senaryo (tanik ve ornekler olgulari acikca bununla
    verir). -/
def HmkSubstantiveFacts.allMet : HmkSubstantiveFacts where
  claimDivisible              := .yes
  expressWaiverAtFiling       := .no
  investigationClosed         := .no
  defendantConsentToExpansion := .no
  priorM109_4IncreaseUsed     := .no
  claimBecameDeterminable     := .yes
  withinJudicialPeriod        := .yes

/-- Otantik `PartialClaimAmendmentDefeasible` uzerinde uc-sonuclu HMK 7589 karsilastirmasi.
    - `oldOutcome`: 7589 oncesi rejim (`2026-07-30` tarihinde acilis/islem varsayimi).
    - `newOutcome`: 7589 sonrasi yeni rejim (gecis korumasi olmadan `2026-07-31` varsayimi).
    - `applicableOutcome`: gercek `(filingDate, actDate, evaluationDate)` ve 7589 Gecici m. 1/10
      + HMK m. 448/1 altindaki uygulanabilir sonuc. -/
def evalHmkTemporalDiff
    (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind)
    (filingDate actDate evaluationDate : SimpleDate)
    (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat)
    (substantive : HmkSubstantiveFacts := {}) : Option HmkTripleResult :=
  if !isValidDiffDate filingDate || !isValidDiffDate actDate || !isValidDiffDate evaluationDate then none
  else if !diffDateLe filingDate actDate || !diffDateLe actDate evaluationDate then none
  -- HMK'nin yururlugunden (01.10.2011) once acilan davalar karsilastirma disidir.
  else if !lexDateLe hmk6100EffectiveDate filingDate then none
  else
    let preCut : SimpleDate := ⟨2026, 7, 30⟩
    let postCut : SimpleDate := ⟨2026, 7, 31⟩
    let evalSnapshot (fDate aDate eDate : SimpleDate) : HmkOutcomeSummary :=
      let reg := evalTemporalRegime {
        filingDate := fDate
        evaluationDate := eDate
        filingForm := filingForm
        pendingAtCutoff := .yes
        actCompletedBefore7589Cutoff := actCompletedBeforeCut
      }
      match actionKind with
      | .filingOnly =>
        { verdictStatus := reg.verdict.status
          dispositionTag := temporalDispositionTag reg.disposition
          legacyM107Allowed := reg.legacyM107Allowed
          m109_4Available := reg.m109_4Available }
      | .m109_4Increase =>
        let inc := evalM109_4ClaimIncrease reading {
          party := some .plaintiff
          filingDate := fDate
          increaseDate := aDate
          isPartialAction := if filingForm == .partialM109 then .yes else .no
          claimDivisible := substantive.claimDivisible
          expressWaiverAtFiling := substantive.expressWaiverAtFiling
          investigationClosed := substantive.investigationClosed
          defendantConsentToExpansion := substantive.defendantConsentToExpansion
          priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed
          priorIslahCountByParty := priorIslahCount
        }
        let ov := Verdict.and reg.verdict inc.verdict
        { verdictStatus := ov.status
          dispositionTag := temporalDispositionTag reg.disposition
          legacyM107Allowed := reg.legacyM107Allowed
          m109_4Available := inc.exemptFromExpansionProhibition }
      | .m107_2Quantification =>
        let qRes := evalM107_2ClaimQuantification {
          party := some .plaintiff
          filingDate := fDate
          quantificationDate := aDate
          isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no
          claimBecameDeterminable := substantive.claimBecameDeterminable
          withinJudicialPeriod := substantive.withinJudicialPeriod
          investigationClosed := substantive.investigationClosed
          defendantConsentToExpansion := substantive.defendantConsentToExpansion
          priorIslahCountByParty := priorIslahCount
        }
        let ov := Verdict.and reg.verdict qRes.verdict
        { verdictStatus := ov.status
          dispositionTag := temporalDispositionTag reg.disposition
          legacyM107Allowed := qRes.exemptFromExpansionProhibition
          m109_4Available := reg.m109_4Available }
    let oldOut := evalSnapshot preCut preCut preCut
    let newOut := evalSnapshot postCut postCut postCut
    let appOut := evalSnapshot filingDate actDate evaluationDate
    let m448Res := evalHmkM448ProceduralAct {
      filingDate := filingDate
      proceduralActDate := actDate
      amendmentEffectiveDate := law7589CutoffDate
      actCompletedBeforeCut := actCompletedBeforeCut
    }
    if m448Res.outcome == .invalidDateOrChronology then
      none
    else
      -- Siniflandirmada hukuki sonuc degisimi verdictStatus + m109_4Available + legacyM107Allowed uzerinden olculur
      let oldCore := (oldOut.verdictStatus, oldOut.legacyM107Allowed, oldOut.m109_4Available)
      let newCore := (newOut.verdictStatus, newOut.legacyM107Allowed, newOut.m109_4Available)
      let appCore := (appOut.verdictStatus, appOut.legacyM107Allowed, appOut.m109_4Available)
      some {
        oldOutcome := oldOut
        newOutcome := newOut
        applicableOutcome := appOut
        m448OutcomeTag := m448OutcomeTag m448Res.outcome
        diffClass := classifyTriple oldCore newCore appCore
      }

/-! ### 4. Rejim 3: 5275 Infaz Kanunu (`law7242`, `law7550` ve `law7593`) -/

inductive InfazTransitionKind where
  | law7242 -- 14.04.2020 (7242 oncesi) vs 15.04.2020 (7242 + Gecici m. 6 [<=30.03.2020])
  | law7550 -- 03.06.2025 (7550 oncesi) vs 04.06.2025 (7550/13 1/10 kurum tabani & Gecici m. 11, 7550/14 2. tekerrur 3/4)
  | law7593 -- 17.08.2026 (7593 oncesi) vs 18.08.2026 (7593/7 m. 107/5 cocuk 1=2 kurum carpani istisnalari)
  deriving DecidableEq, Repr

structure InfazOutcomeSummary where
  conditionalReleaseBarred     : Bool
  conditionalReleaseCreditDays : Nat
  appliedDsDays                : Nat
  netPrisonDays                : Nat
  gecici6Applied               : Bool
  law7550FloorApplied          : Bool
  deriving DecidableEq, Repr

structure InfazTripleResult where
  oldOutcome        : InfazOutcomeSummary
  newOutcome        : InfazOutcomeSummary
  applicableOutcome : InfazOutcomeSummary
  oldSnapshotOffense : SimpleDate
  oldSnapshotEval    : SimpleDate
  newSnapshotOffense : SimpleDate
  newSnapshotEval    : SimpleDate
  diffClass         : TemporalDiffClass
  deriving DecidableEq, Repr

def summarizeInfaz (r : ExecutionResult) : InfazOutcomeSummary :=
  { conditionalReleaseBarred := r.conditionalReleaseBarred
    conditionalReleaseCreditDays := r.conditionalReleaseCreditDays
    appliedDsDays := r.appliedDsDays
    netPrisonDays := r.netPrisonDays
    gecici6Applied := r.gecici6Applied
    law7550FloorApplied := r.law7550FloorApplied }

/-- Otantik `Infaz5275.computeExecution` uzerinde uc-sonuclu karsilastirma.
    - `oldOutcome`: degisiklik oncesi anlik kesit (`oldSnapshotOffense`, `oldSnapshotEval`).
    - `newOutcome`: degisiklik yururluk gunundeki kesit (`newSnapshotOffense`, `newSnapshotEval`).
    - `applicableOutcome`: gercek `(offenseDate, evaluationDate)` ile TCK m. 7/3 (erteleme,
      kosullu saliverilme ve tekerrur istisnalari dahil), Gecici m. 6, Gecici m. 11 ve 7593/7 sonucu.
    - Not: 7571 m. 27 (25.12.2025) Gecici m. 10/6 genislemesi `gecici10Path := .none` iken
      bu kesitlerde devre disidir; kullanilan gercek ve varsayimsal tarihler acikca raporlanir. -/
def evalInfazTemporalDiff
    (transition : InfazTransitionKind)
    (inp : ExecutionInput) : Option InfazTripleResult :=
  if !isValidDiffDate inp.offenseDate || !isValidDiffDate inp.evaluationDate then none
  else if !diffDateLe inp.offenseDate inp.evaluationDate then none
  else
    let (oldRefOff, oldRefEval, newRefOff, newRefEval) := match transition with
      | .law7242 => (⟨2020, 4, 10⟩, ⟨2020, 4, 14⟩, ⟨2020, 4, 15⟩, ⟨2020, 4, 15⟩)
      | .law7550 => (⟨2025, 6, 1⟩, ⟨2025, 6, 3⟩, ⟨2025, 6, 4⟩, ⟨2025, 6, 4⟩)
      | .law7593 => (⟨2026, 8, 17⟩, ⟨2026, 8, 17⟩, ⟨2026, 8, 18⟩, ⟨2026, 8, 18⟩)
    -- Eski rejimde gercek suc tarihi daha erkense onu koru (ornegin 2016 oncesi suclar),
    -- degilse degisiklik oncesi esik tarihini kullan
    let effOldOff := if diffDateLe inp.offenseDate oldRefEval then inp.offenseDate else oldRefOff
    let oldRes := summarizeInfaz (computeExecution { inp with offenseDate := effOldOff, evaluationDate := oldRefEval })
    let newRes := summarizeInfaz (computeExecution { inp with offenseDate := newRefOff, evaluationDate := newRefEval })
    let appRes := summarizeInfaz (computeExecution inp)
    -- Uc-sonuclu karsilastirma CR yasagi + CR gun + uygulanan DS gun + net kurum gunu uzerinden
    let core (s : InfazOutcomeSummary) :=
      (s.conditionalReleaseBarred, s.conditionalReleaseCreditDays, s.appliedDsDays, s.netPrisonDays)
    some {
      oldOutcome := oldRes
      newOutcome := newRes
      applicableOutcome := appRes
      oldSnapshotOffense := effOldOff
      oldSnapshotEval := oldRefEval
      newSnapshotOffense := newRefOff
      newSnapshotEval := newRefEval
      diffClass := classifyTriple (core oldRes) (core newRes) (core appRes)
    }

/-! ### 5. Rejim 4: 5510 Emeklilik / EYT (`law7438_eyt`, `law7538_disability`, `law2024_gecici95_control`) -/

inductive EmeklilikTransitionKind where
  | law7438_eyt             -- 02.03.2023 vs 03.03.2023 (7438/1 Gecici m. 95 EYT)
  | law7538_disability      -- 14.01.2025 vs 15.01.2025 (7538/14 4/a engellilik vergi indirimi kaldirilmasi)
  | law2024_gecici95_control -- 01.08.2024 vs 02.09.2024 (2024 Gecici m. 95 isveren prim destegi; emeklilik yasi degisimsizlik kontrolu)
  deriving DecidableEq, Repr

structure EmeklilikOutcomeSummary where
  outcomeKind             : RetirementOutcomeKind
  eligibleNow             : Bool
  eytApplies              : Bool
  statutoryAgeYears       : Option Nat
  requiredPremiumDays     : Nat
  requiredInsuranceYears  : Nat
  pre7538TaxRegimeApplied : Bool
  deriving DecidableEq, Repr

structure EmeklilikTripleResult where
  oldOutcome        : EmeklilikOutcomeSummary
  newOutcome        : EmeklilikOutcomeSummary
  applicableOutcome : EmeklilikOutcomeSummary
  diffClass         : TemporalDiffClass
  deriving DecidableEq, Repr

def summarizeEmeklilik (r : RetirementResult) : EmeklilikOutcomeSummary :=
  { outcomeKind := r.outcomeKind
    eligibleNow := r.eligibleNow
    eytApplies := r.eytApplies
    statutoryAgeYears := r.statutoryAgeYears
    requiredPremiumDays := r.requiredPremiumDays
    requiredInsuranceYears := r.requiredInsuranceYears
    pre7538TaxRegimeApplied := r.pre7538TaxRegimeApplied }

/-- `oldOutcome` ve `newOutcome` varsayimsal karsilastirmadir: talep tarihi kanun degisikliginin iki
    yanina sabitlenir ve prim tamamlama tarihi bu tarihten sonraysa ona cekilir. Kisinin o tarihte
    gercekten emekli olabilecegini gostermez; gercek durum `applicableOutcome` alanindadir. -/
def evalEmeklilikTemporalDiff
    (transition : EmeklilikTransitionKind)
    (inp : RetirementInput) : Option EmeklilikTripleResult :=
  if !isValidDiffDate inp.birthDate || !isValidDiffDate inp.firstInsuranceDate ||
     !isValidDiffDate inp.premiumFulfillmentDate || !isValidDiffDate inp.claimDate then none
  else if !diffDateLe inp.birthDate inp.firstInsuranceDate ||
          !diffDateLe inp.firstInsuranceDate inp.premiumFulfillmentDate ||
          !diffDateLe inp.premiumFulfillmentDate inp.claimDate then none
  else
    let (oldClaim, newClaim) := match transition with
      | .law7438_eyt             => (⟨2023, 3, 2⟩, ⟨2023, 3, 3⟩)
      | .law7538_disability      => (⟨2025, 1, 14⟩, ⟨2025, 1, 15⟩)
      | .law2024_gecici95_control => (⟨2024, 8, 1⟩, ⟨2024, 9, 2⟩)
    let clampFulfill (snapClaim : SimpleDate) : SimpleDate :=
      if diffDateLe inp.premiumFulfillmentDate snapClaim then inp.premiumFulfillmentDate else snapClaim
    let oldRes := summarizeEmeklilik (computeRetirement {
      inp with claimDate := oldClaim, premiumFulfillmentDate := clampFulfill oldClaim
    })
    let newRes := summarizeEmeklilik (computeRetirement {
      inp with claimDate := newClaim, premiumFulfillmentDate := clampFulfill newClaim
    })
    let appRes := summarizeEmeklilik (computeRetirement inp)
    -- Kanuni kural degisimi (yas/prim/sure/EYT/7538 rejimi) karsilastirilir; kisinin dogum gununun
    -- iki takvim tarihi arasina dusmesiyle yasin dolmasi kanun degisikligi sayilmaz!
    let ruleCore (s : EmeklilikOutcomeSummary) :=
      (s.outcomeKind, s.eytApplies, s.statutoryAgeYears,
       s.requiredPremiumDays, s.requiredInsuranceYears, s.pre7538TaxRegimeApplied)
    some {
      oldOutcome := oldRes
      newOutcome := newRes
      applicableOutcome := appRes
      diffClass := classifyTriple (ruleCore oldRes) (ruleCore newRes) (ruleCore appRes)
    }

/-! ### 6. Rejim 5: 193 GVK m. 103 + m. 23/18 (2025 vs 2026 Yillik Tarife Parametre Guncellemesi) -/

structure GvkOutcomeSummary where
  grossTax     : Nat
  exemptionTax : Nat
  payableTax   : Nat
  netAfterTax  : Nat
  deriving DecidableEq, Repr

structure GvkTripleResult where
  oldOutcome2025    : GvkOutcomeSummary
  newOutcome2026    : GvkOutcomeSummary
  applicableOutcome : GvkOutcomeSummary
  taxYear           : Nat
  diffClass         : TemporalDiffClass
  deriving DecidableEq, Repr

def summarizeGvk (r : WageTaxResult) : GvkOutcomeSummary :=
  { grossTax := r.grossTax
    exemptionTax := r.exemptionTax
    payableTax := r.payableTax
    netAfterTax := r.netAfterTax }

/-- 193 GVK m. 103 + m. 23/18 yillik tarife parametre guncellemesi (2025 vs 2026).
    Not: Kanun gecis hukmu degil, yillik tarife dilimi ve asgari ucret matrahi guncellemesidir. -/
def evalGvkTemporalDiff
    (annualTaxBase : Nat)
    (isWageIncome isHighestWageEmployer : Bool)
    (taxYear : Nat) : Option GvkTripleResult :=
  if taxYear != 2025 && taxYear != 2026 then none
  else
    let t2025 := if isWageIncome then tariff2025Wage else tariff2025NonWage
    let t2026 := if isWageIncome then tariff2026Wage else tariff2026NonWage
    let r2025 := summarizeGvk (evaluateWageTax {
      tariff := t2025
      annualTaxBase := annualTaxBase
      minWageAnnualBase := minWageAnnualBase2025
      isWageIncome := isWageIncome
      isHighestWageEmployer := isHighestWageEmployer
    })
    let r2026 := summarizeGvk (evaluateWageTax {
      tariff := t2026
      annualTaxBase := annualTaxBase
      minWageAnnualBase := minWageAnnualBase2026
      isWageIncome := isWageIncome
      isHighestWageEmployer := isHighestWageEmployer
    })
    let app := if taxYear == 2025 then r2025 else r2026
    let dClass : TemporalDiffClass :=
      if r2025 == r2026 then .unchanged
      else if taxYear == 2025 then .priorYearParameter
      else .outcomeChanged
    some {
      oldOutcome2025 := r2025
      newOutcome2026 := r2026
      applicableOutcome := app
      taxYear := taxYear
      diffClass := dClass
    }

/-! ### 6b. Rejim 6: 5651 Ek m. 3/2 & 7545 Gecici m. 2 — TIB Kurum ve Baskan Halefiyeti (7590 m. 27/2-ı, m. 26, m. 31/f) -/

inductive TibScopeKind where
  | agencyReference -- "tib_agency_reference" (BTK -> Siber Guvenlik Baskanligi)
  | headReference   -- "tib_head_reference"   (BTK Baskani -> Siber Guvenlik Baskani)
  deriving DecidableEq, Repr

def TibScopeKind.toScopeString : TibScopeKind → String
  | .agencyReference => "tib_agency_reference"
  | .headReference   => "tib_head_reference"

structure TibOutcomeSummary where
  resolvedSuccessor : Option String
  subjectScope      : String
  verdictStatus     : StatusTag
  deriving DecidableEq, Repr

structure TibTripleResult where
  oldOutcome        : TibOutcomeSummary
  newOutcome        : TibOutcomeSummary
  applicableOutcome : TibOutcomeSummary
  diffClass         : TemporalDiffClass
  deriving DecidableEq, Repr

def tibAbolitionDate : SimpleDate := ⟨2016, 8, 17⟩ -- 671 KHK m. 22 / 6757 m. 19

/-- Otantik `InstitutionSuccession.evalInstitutionMention` uzerinde uc-sonuclu TIB halefiyeti
    karsilastirmasi (30.07.2026 BTK / BTK Baskani vs 31.07.2026 7590 m. 27/2-ı & 7545 Gecici m. 2
    Siber Guvenlik Baskanligi / Siber Guvenlik Baskani). Halef kimligi, atif kapsami ve
    degerlendirme durumu (`verdictStatus`) ayri alanlarda tasinir. -/
def evalTibTemporalDiff
    (scope : TibScopeKind)
    (ctx : MentionContext)
    (asOfDate : SimpleDate) : Option TibTripleResult :=
  if !isValidDiffDate asOfDate then none
  else if !diffDateLe tibAbolitionDate asOfDate then none
  else
    let scopeStr := scope.toScopeString
    let summarize (d : SimpleDate) : TibOutcomeSummary :=
      let ev := evalInstitutionMention tibTransitions d ctx (some scopeStr)
      { resolvedSuccessor := ev.resolvedSuccessor
        subjectScope := scopeStr
        verdictStatus := ev.verdict.status }
    let oldOut := summarize ⟨2026, 7, 30⟩
    let newOut := summarize ⟨2026, 7, 31⟩
    let appOut := summarize asOfDate
    let core (s : TibOutcomeSummary) := (s.resolvedSuccessor, s.verdictStatus)
    some {
      oldOutcome := oldOut
      newOutcome := newOut
      applicableOutcome := appOut
      diffClass := classifyTriple (core oldOut) (core newOut) (core appOut)
    }

/-! ### 7. Kati JSON ayristirma yardimcilari (sessiz varsayilan yok) -/

private def reqField (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing_required_field:{k}"

private def reqString (j : Json) (k : String) : Except String String := do
  let v ← reqField j k
  match v.getStr? with
  | .ok s => .ok s
  | .error _ => .error s!"expected_string:{k}"

private def optString (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok (some s)
    | .error _ => .error s!"expected_string:{k}"

private def reqBool (j : Json) (k : String) : Except String Bool := do
  let v ← reqField j k
  match v.getBool? with
  | .ok b => .ok b
  | .error _ => .error s!"expected_bool:{k}"

private def optBool (j : Json) (k : String) (fallback : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok fallback
  | .ok v =>
    match v.getBool? with
    | .ok b => .ok b
    | .error _ => .error s!"expected_bool:{k}"

private def reqNat (j : Json) (k : String) : Except String Nat := do
  let v ← reqField j k
  match v.getNat? with
  | .ok n => .ok n
  | .error _ => .error s!"expected_nat:{k}"

private def optNat (j : Json) (k : String) (fallback : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok fallback
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error s!"expected_nat:{k}"

private def optOptNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error s!"expected_nat_or_null:{k}"

private def parseStrictIsoDate (k s : String) : Except String SimpleDate :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 then
      .error s!"invalid_iso_date_format:{k}:{s}"
    else
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
        let dt : SimpleDate := ⟨y, m, d⟩
        if isValidDiffDate dt then .ok dt
        else .error s!"invalid_calendar_date:{k}:{s}"
      | _, _, _ => .error s!"invalid_iso_date_digits:{k}:{s}"
  | _ => .error s!"invalid_iso_date_format:{k}:{s}"

private def reqDate (j : Json) (k : String) : Except String SimpleDate := do
  let s ← reqString j k
  parseStrictIsoDate k s

private def optDate (j : Json) (k : String) : Except String (Option SimpleDate) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok (Json.str s) => do
      let d ← parseStrictIsoDate k s
      pure (some d)
  | .ok _ => .error s!"expected_string_or_null:{k}"

private def parseTriBool (k : String) (s : String) : Except String TriBool :=
  match s with
  | "yes" => .ok .yes
  | "no" => .ok .no
  | "unknown" => .ok .unknown
  | _ => .error s!"invalid_tribool:{k}:{s}"

private def optTriBool (j : Json) (k : String) (fallback : TriBool) : Except String TriBool :=
  match j.getObjVal? k with
  | .error _ => .ok fallback
  | .ok v =>
    match v.getStr? with
    | .ok s => parseTriBool k s
    | .error _ => .error s!"expected_string:{k}"

private def triBoolTag : TriBool → String
  | .yes => "yes"
  | .no => "no"
  | .unknown => "unknown"

private def formatIsoDate (d : SimpleDate) : String :=
  let pad2 (n : Nat) := if n < 10 then s!"0{n}" else toString n
  let pad4 (n : Nat) :=
    if n < 10 then s!"000{n}"
    else if n < 100 then s!"00{n}"
    else if n < 1000 then s!"0{n}"
    else toString n
  s!"{pad4 d.year}-{pad2 d.month}-{pad2 d.day}"

/-! ### 8. Enum ayristiricilar ve JSON serilestirme -/

private def parseTckTransition (s : String) : Except String TckTransitionKind :=
  match s with
  | "law5377_2005" => .ok .law5377_2005
  | "law7593_2026" => .ok .law7593_2026
  | _ => .error s!"invalid_tck_transition:{s}"

private def parseTckOffense (s : String) : Except String Tck31OffenseCategory :=
  match s with
  | "kastenOldurmeM81"          => .ok .kastenOldurmeM81
  | "nitelikliKastenOldurmeM82" => .ok .nitelikliKastenOldurmeM82
  | "neticesiAgirYaralamaM87_2" => .ok .neticesiAgirYaralamaM87_2
  | "neticesiAgirYaralamaM87_4" => .ok .neticesiAgirYaralamaM87_4
  | "digerSuc"                  => .ok .digerSuc
  | _ => .error s!"invalid_tck_offense:{s}"

private def parseCulpability (s : String) : Except String Culpability12to14 :=
  match s with
  | "present"      => .ok .present
  | "absent"       => .ok .absent
  | "undetermined" => .ok .undetermined
  | _ => .error s!"invalid_culpability:{s}"

private def tckVersionTag : Tck31Version → String
  | .v2005_original => "v2005_original"
  | .v2005_5377     => "v2005_5377"
  | .v2026_7593     => "v2026_7593"

private def penaltyOutcomeToJson : PenaltyOutcome → Json
  | .computed d => Json.mkObj [("kind", Json.str "computed"), ("days", Json.num d)]
  | .noCriminalLiability => Json.mkObj [("kind", Json.str "noCriminalLiability"), ("days", Json.null)]
  | .culpabilityUndetermined => Json.mkObj [("kind", Json.str "culpabilityUndetermined"), ("days", Json.null)]

private def verdictStatusTag : StatusTag → String
  | .sat   => "sat"
  | .viol  => "viol"
  | .undet => "undet"
  | .conf  => "conf"

private def parseActionFilingForm (s : String) : Except String ActionFilingForm :=
  match s with
  | "unquantifiedM107" => .ok .unquantifiedM107
  | "partialM109"      => .ok .partialM109
  | "fullClaim"        => .ok .fullClaim
  | _ => .error s!"invalid_filing_form:{s}"

private def parseHmkActionKind (s : String) : Except String HmkDiffActionKind :=
  match s with
  | "filingOnly"           => .ok .filingOnly
  | "m109_4Increase"       => .ok .m109_4Increase
  | "m107_2Quantification" => .ok .m107_2Quantification
  | _ => .error s!"invalid_hmk_action:{s}"

private def parseHmkReading (s : String) : Except String PartialAmendmentReading :=
  match s with
  | "separateStatutoryRights" => .ok r_separateRights
  | "sharedBudget"            => .ok r_sharedBudget
  | _ => .error s!"invalid_hmk_reading:{s}"

private def hmkSummaryToJson (s : HmkOutcomeSummary) : Json :=
  Json.mkObj [
    ("verdictStatus", Json.str (verdictStatusTag s.verdictStatus)),
    ("disposition", Json.str s.dispositionTag),
    ("legacyM107Allowed", Json.bool s.legacyM107Allowed),
    ("m109_4Available", Json.bool s.m109_4Available)
  ]

private def parseInfazTransition (s : String) : Except String InfazTransitionKind :=
  match s with
  | "law7242" => .ok .law7242
  | "law7550" => .ok .law7550
  | "law7593" => .ok .law7593
  | _ => .error s!"invalid_infaz_transition:{s}"

private def parseOffenseClass (s : String) : Except String OffenseClass :=
  match s with
  | "general"                       => .ok .general
  | "familyInjuryM86"               => .ok .familyInjuryM86
  | "familyAggravatedInjuryM87"     => .ok .familyAggravatedInjuryM87
  | "injuryM87_2d"                  => .ok .injuryM87_2d
  | "tortureTorment"                => .ok .tortureTorment
  | "homicideSimple"                => .ok .homicideSimple
  | "homicideQualifiedDEF"          => .ok .homicideQualifiedDEF
  | "earthquakeNegligentHomicide"   => .ok .earthquakeNegligentHomicide
  | "earthquakeIntentionalHomicide" => .ok .earthquakeIntentionalHomicide
  | "sexualM102_1"                  => .ok .sexualM102_1
  | "sexualHarassmentM105"          => .ok .sexualHarassmentM105
  | "sexualAssaultAbuseM102_2_103"  => .ok .sexualAssaultAbuseM102_2_103
  | "sexualMinorM104_2_3"           => .ok .sexualMinorM104_2_3
  | "privacyM132_138"               => .ok .privacyM132_138
  | "drugTraffickingM188"           => .ok .drugTraffickingM188
  | "stateSecretsM326_339"          => .ok .stateSecretsM326_339
  | "stateSecurityCh456"            => .ok .stateSecurityCh456
  | "organizedCrimeM220"            => .ok .organizedCrimeM220
  | "terrorism3713"                 => .ok .terrorism3713
  | "mit2937"                       => .ok .mit2937
  | _ => .error s!"invalid_infaz_offense:{s}"

private def parseRecidivism (j : Json) : Except String RecidivismKind := do
  let kind ← reqString j "recidivism"
  match kind with
  | "none" => .ok .none
  | "first" =>
    let prior ← reqNat j "priorSentenceDays"
    .ok (.first prior)
  | "second" => .ok .second
  | _ => .error s!"invalid_recidivism:{kind}"

private def parseSentenceKind (j : Json) : Except String SentenceKind := do
  let kind ← reqString j "sentenceKind"
  match kind with
  | "determinate" =>
    let d ← reqNat j "sentenceDays"
    .ok (.determinate d)
  | "convertedFine" =>
    let d ← reqNat j "sentenceDays"
    .ok (.convertedFine d)
  | "life" => .ok .life
  | "aggravatedLife" => .ok .aggravatedLife
  | _ => .error s!"invalid_sentence_kind:{kind}"

private def parseMedicalStatus (s : String) : Except String MedicalInabilityStatus :=
  match s with
  | "none"              => .ok .none
  | "hospitalBoardOnly" => .ok .hospitalBoardOnly
  | "atkApproved"       => .ok .atkApproved
  | _ => .error s!"invalid_medical_status:{s}"

private def infazSummaryToJson (s : InfazOutcomeSummary) : Json :=
  Json.mkObj [
    ("conditionalReleaseBarred", Json.bool s.conditionalReleaseBarred),
    ("conditionalReleaseCreditDays", Json.num s.conditionalReleaseCreditDays),
    ("appliedDsDays", Json.num s.appliedDsDays),
    ("netPrisonDays", Json.num s.netPrisonDays),
    ("gecici6Applied", Json.bool s.gecici6Applied),
    ("law7550FloorApplied", Json.bool s.law7550FloorApplied)
  ]

private def parseEmeklilikTransition (s : String) : Except String EmeklilikTransitionKind :=
  match s with
  | "law7438_eyt"              => .ok .law7438_eyt
  | "law7538_disability"       => .ok .law7538_disability
  | "law2024_gecici95_control" => .ok .law2024_gecici95_control
  | _ => .error s!"invalid_emeklilik_transition:{s}"

private def parseGender (s : String) : Except String Gender :=
  match s with
  | "female" => .ok .female
  | "male"   => .ok .male
  | _ => .error s!"invalid_gender:{s}"

private def parseStatus (s : String) : Except String InsuranceStatus :=
  match s with
  | "s4a" => .ok .s4a
  | "s4b" => .ok .s4b
  | "s4c" => .ok .s4c
  | _ => .error s!"invalid_insurance_status:{s}"

private def parseRetirementPath (s : String) : Except String RetirementPath :=
  match s with
  | "full"             => .ok .full
  | "partialAge"       => .ok .partialAge
  | "disability50to59" => .ok .disability50to59
  | "disability40to49" => .ok .disability40to49
  | _ => .error s!"invalid_retirement_path:{s}"

private def retirementOutcomeTag : RetirementOutcomeKind → String
  | .computed                 => "computed"
  | .needs2002ServiceData     => "needs2002ServiceData"
  | .needs1999ServiceData     => "needs1999ServiceData"
  | .needsTaxDeductionRight   => "needsTaxDeductionRight"
  | .needsLast7YearsData      => "needsLast7YearsData"
  | .requires4cAtClaim        => "requires4cAtClaim"
  | .claimBeforeCommencement  => "claimBeforeCommencement"
  | .contradictoryFulfillment => "contradictoryFulfillment"

private def emeklilikSummaryToJson (s : EmeklilikOutcomeSummary) : Json :=
  Json.mkObj [
    ("outcomeKind", Json.str (retirementOutcomeTag s.outcomeKind)),
    ("eligibleNow", Json.bool s.eligibleNow),
    ("eytApplies", Json.bool s.eytApplies),
    ("statutoryAgeYears", match s.statutoryAgeYears with | some a => Json.num a | none => Json.null),
    ("requiredPremiumDays", Json.num s.requiredPremiumDays),
    ("requiredInsuranceYears", Json.num s.requiredInsuranceYears),
    ("pre7538TaxRegimeApplied", Json.bool s.pre7538TaxRegimeApplied)
  ]

private def gvkSummaryToJson (s : GvkOutcomeSummary) : Json :=
  Json.mkObj [
    ("grossTax", Json.num s.grossTax),
    ("exemptionTax", Json.num s.exemptionTax),
    ("payableTax", Json.num s.payableTax),
    ("netAfterTax", Json.num s.netAfterTax)
  ]

private def parseTibScope (s : String) : Except String TibScopeKind :=
  match s with
  | "tib_agency_reference" => .ok .agencyReference
  | "tib_head_reference"   => .ok .headReference
  | _ => .error s!"invalid_tib_scope:{s}"

private def parseMentionContext (s : String) : Except String MentionContext :=
  match s with
  | "activeAuthorityGrant"      => .ok .activeAuthorityGrant
  | "activeProvisionalTransfer" => .ok .activeProvisionalTransfer
  | "explicitHistoricalOrMulga" => .ok .explicitHistoricalOrMulga
  | _ => .error s!"invalid_mention_context:{s}"

private def tibSummaryToJson (s : TibOutcomeSummary) : Json :=
  Json.mkObj [
    ("resolvedSuccessor", match s.resolvedSuccessor with | some id => Json.str id | none => Json.null),
    ("subjectScope", Json.str s.subjectScope),
    ("verdictStatus", Json.str (verdictStatusTag s.verdictStatus))
  ]

/-! ### 9. Tekil sorgu degerlendirici ve beklenti paritesi -/

/-- Bilinmeyen veya bu arayuzde baglanmamis JSON anahtarlarini reddeder (sessizce yutmaz). -/
private def rejectUnknownKeys (j : Json) (allowed : List String) : Except String Unit := do
  let kvs ← match j.getObj? with
    | .ok m => .ok m
    | .error _ => .error "expected_json_object"
  let bad := kvs.foldl (init := []) fun acc k _ =>
    if allowed.contains k then acc else acc ++ [k]
  match bad with
  | [] => .ok ()
  | k :: _ => .error s!"unknown_or_unsupported_field:{k}"

/-- Beklenti parite kontrolu: `expected` nesnesi verilmissse bos olamaz (`{}` cikis 1 ile
    reddedilir) ve her verilen anahtar otantik Lean ciktisindaki degerle birebir eslesmelidir. -/
private def checkExpectedFields (actualObj : Json) (expectedOpt : Option Json) :
    Except String (List String) :=
  match expectedOpt with
  | none => .ok []
  | some expJson =>
    match expJson.getObj? with
    | .error _ => .error "expected_field_not_object"
    | .ok kvs =>
      if kvs.isEmpty then
        .error "empty_expected_object"
      else
        .ok (kvs.foldl (init := []) fun errs k expVal =>
          match actualObj.getObjVal? k with
          | .error _ => errs ++ [s!"unknown_expected_key:{k}"]
          | .ok actVal =>
            if actVal.compress == expVal.compress then errs
            else errs ++ [s!"mismatch:{k}:expected={expVal.compress}:actual={actVal.compress}"])

/-- Tekil JSON sorgusunu degerlendirir. Donen cift: `(exitCode, responseJson)`:
    - `0`: gecerli girdi ve (varsa) tum beklentiler birebir eslesti.
    - `1`: gecersiz JSON, eksik/bilinmeyen alan, bos `expected`, gecersiz takvim tarihi veya ters tarih sirasi.
    - `2`: gecerli girdi fakat harici (Z3/TS) beklentilerle Lean cekirdegi arasinda sapma var! -/
def evaluateTemporalDiffQuery (j : Json) : UInt32 × Json :=
  let res : Except String (UInt32 × Json) := do
    let regime ← reqString j "regime"
    let expOpt := match j.getObjVal? "expected" with | .ok v => some v | .error _ => none
    let (changeKind, actualPayload) ←
      match regime with
      | "tck_31_law5377_and_7593" => do
        rejectUnknownKeys j [
          "regime", "expected", "transition", "baseDays", "age", "offense",
          "culpability12to14", "isAttempt", "attemptQuarter", "isAiding",
          "applyM62", "judgeAppliesM31F4", "offenseDate", "decisionDate"
        ]
        let transStr ← reqString j "transition"
        let trans ← parseTckTransition transStr
        let baseDays ← reqNat j "baseDays"
        let age ← reqNat j "age"
        let offStr ← reqString j "offense"
        let offense ← parseTckOffense offStr
        let culpStr ← reqString j "culpability12to14"
        let culp ← parseCulpability culpStr
        let isAttempt ← optBool j "isAttempt" false
        let attemptQuarter ← optNat j "attemptQuarter" 2
        if isAttempt && (attemptQuarter < 1 || attemptQuarter > 3) then
          throw s!"invalid_attempt_quarter:{attemptQuarter}"
        let isAiding ← optBool j "isAiding" false
        let applyM62 ← optBool j "applyM62" false
        let judgeF4 ← optBool j "judgeAppliesM31F4" false
        let offDate ← reqDate j "offenseDate"
        let decDate ← reqDate j "decisionDate"
        if !diffDateLe law5237EffectiveDate offDate then
          throw "out_of_scope_pre_5237_offense_date:requires_ge_2005_06_01"
        if !diffDateLe offDate decDate then
          throw "invalid_date_range:decisionDate_before_offenseDate"
        if trans == .law7593_2026 && !diffDateLe law5377EffectiveDate offDate then
          throw "transition_scope_mismatch:law7593_2026_requires_offenseDate_ge_2005_07_08"
        let inp : TckSentencingInput := {
          baseDays := baseDays
          age := age
          offense := offense
          culpability12to14 := culp
          isAttempt := isAttempt
          attemptQuarter := attemptQuarter
          isAiding := isAiding
          applyM62 := applyM62
          judgeAppliesM31F4 := judgeF4
        }
        match evalTckTemporalDiff trans inp offDate decDate with
        | none => throw "invalid_date_range:tck_temporal_diff"
        | some r =>
          pure ("statutory_transitional_rule", Json.mkObj [
            ("old", penaltyOutcomeToJson r.oldOutcome),
            ("new", penaltyOutcomeToJson r.newOutcome),
            ("applicable", penaltyOutcomeToJson r.applicableOutcome),
            ("appliedVersion", match r.appliedVersion with | some v => Json.str (tckVersionTag v) | none => Json.null),
            ("harsherBlockedByM7_2", Json.bool r.harsherBlockedByM7_2),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | "hmk_109_4_law7589" => do
        rejectUnknownKeys j [
          "regime", "expected", "reading", "filingForm", "actionKind",
          "filingDate", "actDate", "evaluationDate",
          "recordingDate", "knowledgeDate",
          "actCompletedBefore7589Cutoff", "priorIslahCountByParty",
          "claimDivisible", "expressWaiverAtFiling", "investigationClosed",
          "defendantConsentToExpansion", "priorM109_4IncreaseUsed",
          "claimBecameDeterminable", "withinJudicialPeriod"
        ]
        let readStr ← reqString j "reading"
        let reading ← parseHmkReading readStr
        let formStr ← reqString j "filingForm"
        let form ← parseActionFilingForm formStr
        let actStr ← reqString j "actionKind"
        let actKind ← parseHmkActionKind actStr
        let fDate ← reqDate j "filingDate"
        let aDate ← reqDate j "actDate"
        let eDate ← reqDate j "evaluationDate"
        let _recDate ← optDate j "recordingDate"
        let _knowDate ← optDate j "knowledgeDate"
        let compStr ← reqString j "actCompletedBefore7589Cutoff"
        let comp ← parseTriBool "actCompletedBefore7589Cutoff" compStr
        let priorIslah ← optOptNat j "priorIslahCountByParty"
        let subst : HmkSubstantiveFacts := {
          claimDivisible := ← optTriBool j "claimDivisible" .unknown
          expressWaiverAtFiling := ← optTriBool j "expressWaiverAtFiling" .unknown
          investigationClosed := ← optTriBool j "investigationClosed" .unknown
          defendantConsentToExpansion := ← optTriBool j "defendantConsentToExpansion" .unknown
          priorM109_4IncreaseUsed := ← optTriBool j "priorM109_4IncreaseUsed" .unknown
          claimBecameDeterminable := ← optTriBool j "claimBecameDeterminable" .unknown
          withinJudicialPeriod := ← optTriBool j "withinJudicialPeriod" .unknown
        }
        if !diffDateLe fDate aDate || !diffDateLe aDate eDate then
          throw "invalid_date_range:expected_filingDate_le_actDate_le_evaluationDate"
        match evalHmkTemporalDiff reading form actKind fDate aDate eDate comp priorIslah subst with
        | none => throw "invalid_chronology:hmk_m448_act_completed_before_cutoff_contradicts_post_cutoff_act_date"
        | some r =>
          pure ("statutory_transitional_rule", Json.mkObj [
            ("old", hmkSummaryToJson r.oldOutcome),
            ("new", hmkSummaryToJson r.newOutcome),
            ("applicable", hmkSummaryToJson r.applicableOutcome),
            ("m448Outcome", Json.str r.m448OutcomeTag),
            ("substantiveAssumptions", Json.mkObj [
              ("claimDivisible", Json.str (triBoolTag subst.claimDivisible)),
              ("expressWaiverAtFiling", Json.str (triBoolTag subst.expressWaiverAtFiling)),
              ("investigationClosed", Json.str (triBoolTag subst.investigationClosed)),
              ("defendantConsentToExpansion", Json.str (triBoolTag subst.defendantConsentToExpansion)),
              ("priorM109_4IncreaseUsed", Json.str (triBoolTag subst.priorM109_4IncreaseUsed)),
              ("claimBecameDeterminable", Json.str (triBoolTag subst.claimBecameDeterminable)),
              ("withinJudicialPeriod", Json.str (triBoolTag subst.withinJudicialPeriod))
            ]),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | "infaz_5275_law7242_and_7550" => do
        rejectUnknownKeys j [
          "regime", "expected", "transition", "sentenceKind", "sentenceDays",
          "offense", "offenseDate", "evaluationDate", "isChildAtOffense",
          "inOrganization", "recidivism", "priorSentenceDays", "victimIsChild",
          "terrorDisqualified", "commutedFromDeathPenalty", "convictAge",
          "isWomanWithChild0to6", "medicalInability", "daysCapUnder15", "daysCap15To18"
        ]
        let transStr ← reqString j "transition"
        let trans ← parseInfazTransition transStr
        let sent ← parseSentenceKind j
        let offStr ← reqString j "offense"
        let off ← parseOffenseClass offStr
        let offDate ← reqDate j "offenseDate"
        let evalDate ← reqDate j "evaluationDate"
        let isChild ← optBool j "isChildAtOffense" false
        let inOrg ← optBool j "inOrganization" false
        let recid ← parseRecidivism j
        let victimChild ← optBool j "victimIsChild" false
        let terrorDisq ← optBool j "terrorDisqualified" false
        let commDeath ← optBool j "commutedFromDeathPenalty" false
        let convictAge ← optNat j "convictAge" 30
        let womanChild ← optBool j "isWomanWithChild0to6" false
        let medStr ← match (← optString j "medicalInability") with | some s => pure s | none => pure "none"
        let med ← parseMedicalStatus medStr
        let cap15 ← optNat j "daysCapUnder15" 0
        let cap18 ← optNat j "daysCap15To18" 0
        let inp : ExecutionInput := {
          sentence := sent
          offense := off
          offenseDate := offDate
          evaluationDate := evalDate
          isChildAtOffense := isChild
          inOrganization := inOrg
          recidivism := recid
          victimIsChild := victimChild
          terrorDisqualified := terrorDisq
          commutedFromDeathPenalty := commDeath
          convictAge := convictAge
          isWomanWithChild0to6 := womanChild
          medicalInability := med
          daysCapUnder15 := cap15
          daysCap15To18 := cap18
          gecici10Path := .none
        }
        match evalInfazTemporalDiff trans inp with
        | none => throw "invalid_date_range:evaluationDate_before_offenseDate"
        | some r =>
          pure ("statutory_transitional_rule", Json.mkObj [
            ("old", infazSummaryToJson r.oldOutcome),
            ("new", infazSummaryToJson r.newOutcome),
            ("applicable", infazSummaryToJson r.applicableOutcome),
            ("snapshotDates", Json.mkObj [
              ("oldOffenseDate", Json.str (formatIsoDate r.oldSnapshotOffense)),
              ("oldEvaluationDate", Json.str (formatIsoDate r.oldSnapshotEval)),
              ("newOffenseDate", Json.str (formatIsoDate r.newSnapshotOffense)),
              ("newEvaluationDate", Json.str (formatIsoDate r.newSnapshotEval)),
              ("actualOffenseDate", Json.str (formatIsoDate offDate)),
              ("actualEvaluationDate", Json.str (formatIsoDate evalDate))
            ]),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | "emeklilik_5510_law7438_eyt_and_7538" => do
        rejectUnknownKeys j [
          "regime", "expected", "transition", "gender", "birthDate",
          "firstInsuranceDate", "claimDate", "premiumFulfillmentDate",
          "firstEntryStatus", "lastStatus", "path", "hasTaxDeductionRight",
          "preStartBorrowDays", "last7y4a", "last7y4b", "last7y4c",
          "total4a", "total4b", "total4c", "serviceDaysAt2002Ref", "serviceDaysAt1999Ref"
        ]
        let transStr ← reqString j "transition"
        let trans ← parseEmeklilikTransition transStr
        let gStr ← reqString j "gender"
        let gender ← parseGender gStr
        let birthDate ← reqDate j "birthDate"
        let firstDate ← reqDate j "firstInsuranceDate"
        let claimDate ← reqDate j "claimDate"
        let fulfillDate ← match j.getObjVal? "premiumFulfillmentDate" with
          | .ok _ => reqDate j "premiumFulfillmentDate"
          | .error _ => pure claimDate
        let firstStStr ← match (← optString j "firstEntryStatus") with | some s => pure s | none => pure "s4a"
        let firstSt ← parseStatus firstStStr
        let lastStStr ← match (← optString j "lastStatus") with | some s => pure s | none => pure firstStStr
        let lastSt ← parseStatus lastStStr
        let pathStr ← reqString j "path"
        let path ← parseRetirementPath pathStr
        let hasTaxDed ← optBool j "hasTaxDeductionRight" false
        let preBorrow ← optNat j "preStartBorrowDays" 0
        let l7a ← optNat j "last7y4a" 0
        let l7b ← optNat j "last7y4b" 0
        let l7c ← optNat j "last7y4c" 0
        let t4a ← optNat j "total4a" 0
        let t4b ← optNat j "total4b" 0
        let t4c ← optNat j "total4c" 0
        let s2002 ← optOptNat j "serviceDaysAt2002Ref"
        let s1999 ← optOptNat j "serviceDaysAt1999Ref"
        let inp : RetirementInput := {
          gender := gender
          birthDate := birthDate
          firstInsuranceDate := firstDate
          firstEntryStatus := firstSt
          hasTaxDeductionRight := hasTaxDed
          preStartBorrowDays := preBorrow
          path := path
          last7y4a := l7a
          last7y4b := l7b
          last7y4c := l7c
          total4a := t4a
          total4b := t4b
          total4c := t4c
          lastStatus := lastSt
          secondLastStatus := .s4b
          premiumFulfillmentDate := fulfillDate
          claimDate := claimDate
          serviceDaysAt2002Ref := s2002
          serviceDaysAt1999Ref := s1999
        }
        match evalEmeklilikTemporalDiff trans inp with
        | none => throw "invalid_date_range:expected_birthDate_le_firstInsuranceDate_le_premiumFulfillmentDate_le_claimDate"
        | some r =>
          pure ("statutory_transitional_rule", Json.mkObj [
            ("old", emeklilikSummaryToJson r.oldOutcome),
            ("new", emeklilikSummaryToJson r.newOutcome),
            ("applicable", emeklilikSummaryToJson r.applicableOutcome),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | "gvk_193_m23_18_2025_vs_2026" => do
        rejectUnknownKeys j [
          "regime", "expected", "annualTaxBase", "isWageIncome",
          "isHighestWageEmployer", "taxYear"
        ]
        let inc ← reqNat j "annualTaxBase"
        let isWage ← reqBool j "isWageIncome"
        let isHighest ← reqBool j "isHighestWageEmployer"
        let taxYear ← reqNat j "taxYear"
        match evalGvkTemporalDiff inc isWage isHighest taxYear with
        | none => throw s!"invalid_tax_year:{taxYear}:expected_2025_or_2026"
        | some r =>
          pure ("annual_tariff_parameter_update", Json.mkObj [
            ("old", gvkSummaryToJson r.oldOutcome2025),
            ("new", gvkSummaryToJson r.newOutcome2026),
            ("applicable", gvkSummaryToJson r.applicableOutcome),
            ("taxYear", Json.num r.taxYear),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | "tib_5651_law7590" => do
        rejectUnknownKeys j [
          "regime", "expected", "subjectScope", "mentionContext", "asOfDate"
        ]
        let scopeStr ← reqString j "subjectScope"
        let scope ← parseTibScope scopeStr
        let ctxStr ← reqString j "mentionContext"
        let ctx ← parseMentionContext ctxStr
        let asOfDate ← reqDate j "asOfDate"
        if !diffDateLe tibAbolitionDate asOfDate then
          throw "out_of_scope_pre_671khk_asof_date:requires_ge_2016_08_17"
        match evalTibTemporalDiff scope ctx asOfDate with
        | none => throw "invalid_date_range:tib_temporal_diff"
        | some r =>
          pure ("statutory_institutional_succession", Json.mkObj [
            ("old", tibSummaryToJson r.oldOutcome),
            ("new", tibSummaryToJson r.newOutcome),
            ("applicable", tibSummaryToJson r.applicableOutcome),
            ("classification", Json.str r.diffClass.toTag)
          ])
      | other => throw s!"unknown_regime:{other}"
    let errs ← checkExpectedFields actualPayload expOpt
    let parityTag :=
      match expOpt with
      | none => "unverified_no_expected"
      | some _ => if errs.isEmpty then "matched" else "mismatch"
    let exitCode : UInt32 := if errs.isEmpty then 0 else 2
    let outObj := Json.mkObj [
      ("status", Json.str (if errs.isEmpty then "ok" else "mismatch")),
      ("regime", Json.str regime),
      ("changeKind", Json.str changeKind),
      ("parity", Json.str parityTag),
      ("mismatches", Json.arr (errs.toArray.map Json.str)),
      ("result", actualPayload)
    ]
    pure (exitCode, outObj)
  match res with
  | .ok pair => pair
  | .error msg =>
    (1, Json.mkObj [
      ("status", Json.str "error"),
      ("error", Json.str msg)
    ])

/-- `lake exe trlaw temporal-diff --stdin` giris noktasi.
    Tekil JSON nesnesi veya `{ "batch": [...] }` dizisini kabul eder. -/
def runTemporalDiffStdin : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  match Json.parse raw with
  | .error err =>
    IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str s!"json_parse_error:{err}")]).compress
    return 1
  | .ok j =>
    match j.getObjVal? "batch" with
    | .ok (Json.arr items) =>
      match rejectUnknownKeys j ["batch"] with
      | .error msg =>
        IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str msg)]).compress
        return 1
      | .ok () =>
        if items.isEmpty then
          IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str "empty_batch")]).compress
          return 1
        let mut results : Array Json := #[]
        let mut hasError : Bool := false
        let mut hasMismatch : Bool := false
        let mut okCount : Nat := 0
        let mut matchedCount : Nat := 0
        let mut unverifiedCount : Nat := 0
        for item in items do
          let (code, obj) := evaluateTemporalDiffQuery item
          results := results.push obj
          if code == 1 then hasError := true
          else if code == 2 then hasMismatch := true
          else
            okCount := okCount + 1
            match obj.getObjValAs? String "parity" with
            | .ok "matched" => matchedCount := matchedCount + 1
            | _ => unverifiedCount := unverifiedCount + 1
        let exitCode : UInt32 :=
          if hasError then 1
          else if hasMismatch then 2
          else 0
        let summary := Json.mkObj [
          ("status", Json.str (if exitCode == 0 then "ok" else if exitCode == 1 then "error" else "mismatch")),
          ("total", Json.num items.size),
          ("ok", Json.num okCount),
          ("matched", Json.num matchedCount),
          ("unverified", Json.num unverifiedCount),
          ("results", Json.arr results)
        ]
        IO.println summary.compress
        return exitCode
    | .ok _ =>
      match rejectUnknownKeys j ["batch"] with
      | .error msg =>
        IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str msg)]).compress
        return 1
      | .ok () =>
        IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str "batch_must_be_array")]).compress
        return 1
    | .error _ =>
      let (code, obj) := evaluateTemporalDiffQuery j
      IO.println obj.compress
      return code

/-! ### 10. Norm Uygulanabilirligi × Maddi Kosul Ayrimi ve Cok Eksenli Zaman Baglami -/

/-- Cok eksenli hukuki zaman denetim baglami:
    - `eventOrFilingDate`: hukuki olgunun/davanin/sucun/ilk sigortaliligin gerceklestigi tarih
    - `actOrDecisionDate`: usul islemi, karar veya talep tarihi
    - `knowledgeDate`: istege bagli ogrenme/kesif tarihi
    - `evaluationDate`: degerlendirme/yargilama tarihi
    - `recordingDate`: idari kayit, indeksleme veya denetim tarihi (hukuki sonuca etki etmez). -/
structure TemporalAuditContext where
  eventOrFilingDate : SimpleDate
  actOrDecisionDate : SimpleDate
  knowledgeDate     : Option SimpleDate := none
  evaluationDate    : SimpleDate
  recordingDate     : SimpleDate
  deriving DecidableEq, Repr

/-- Istege bagli takvim tarihi gecerliligi. -/
def optDiffDateValid : Option SimpleDate → Bool
  | none => true
  | some d => isValidDiffDate d

/-- Baglamdaki tum takvim tarihlerinin gecerliligi. -/
def TemporalAuditContext.datesValid (ctx : TemporalAuditContext) : Bool :=
  isValidDiffDate ctx.eventOrFilingDate &&
  isValidDiffDate ctx.actOrDecisionDate &&
  isValidDiffDate ctx.evaluationDate &&
  isValidDiffDate ctx.recordingDate &&
  optDiffDateValid ctx.knowledgeDate

/-- 7589 sayili Kanun baglaminda norm uygulanabilirlik sinifi (maddi olgu dogrulugundan ayri). -/
inductive NormApplicabilityKind where
  | pre7589LegacyM107Protected
  | pre7589ImmediateM448NewRegime
  | pre7589GeneralRegime
  | post7589NewRegimeOnly
  deriving DecidableEq, Repr

def NormApplicabilityKind.toTag : NormApplicabilityKind → String
  | .pre7589LegacyM107Protected   => "pre7589_legacy_m107_protected"
  | .pre7589ImmediateM448NewRegime => "pre7589_immediate_m448_new_regime"
  | .pre7589GeneralRegime         => "pre7589_general_regime"
  | .post7589NewRegimeOnly        => "post7589_new_regime_only"

/-- Normun zaman/rejim bakimindan uygulanabilirligi (`normApplicability`, `normApplicabilityStatus`)
    ile maddi olgu kosullarinin saglanip saglanmadigini (`substantiveSatisfaction`) acikca ayiran sonuc. -/
structure SeparatedHmkAssessment where
  normApplicability       : NormApplicabilityKind
  normApplicabilityStatus : StatusTag
  substantiveSatisfaction : StatusTag
  combinedVerdictStatus   : StatusTag
  legacyM107Applicable    : Bool
  m109_4Applicable        : Bool
  deriving DecidableEq, Repr

/-- HMK 7589 ayrik degerlendiricisi:
    - Norm uygulanabilirligini (`normApplicability`, `normApplicabilityStatus`) `evalTemporalRegime` ve
      islem/dava tarihlerinden turetilir; `recordingDate` ve `knowledgeDate` okunmaz.
    - Maddi kosul saglanmasini (`substantiveSatisfaction`) ilgili hukmun yururlukte oldugu sabit
      referans tarihinde (`2026-07-30` m. 107/2 icin, `2026-07-31` m. 109/4 icin) olcerek tarih
      esigi gecisinden bagimsizlastirir.
    - `combinedVerdictStatus` dogrudan `evalHmkTemporalDiff` sonucuyla birebir ortusur. -/
def evalHmk7589Separated
    (ctx : TemporalAuditContext)
    (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind)
    (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat)
    (substantive : HmkSubstantiveFacts := {}) : Option SeparatedHmkAssessment :=
  if !ctx.datesValid then none
  else
    match evalHmkTemporalDiff reading filingForm actionKind
        ctx.eventOrFilingDate ctx.actOrDecisionDate ctx.evaluationDate
        actCompletedBeforeCut priorIslahCount substantive with
    | none => none
    | some diffRes =>
      let reg := evalTemporalRegime {
        filingDate := ctx.eventOrFilingDate
        evaluationDate := ctx.evaluationDate
        filingForm := filingForm
        pendingAtCutoff := .yes
        actCompletedBefore7589Cutoff := actCompletedBeforeCut
      }
      let normKind : NormApplicabilityKind :=
        match reg.disposition with
        | .pre7589LegacyM107Allowed => .pre7589LegacyM107Protected
        | .pre7589PartialM109ImmediateM448 => .pre7589ImmediateM448NewRegime
        | _ =>
          if diffDateLe law7589CutoffDate ctx.eventOrFilingDate then
            .post7589NewRegimeOnly
          else
            .pre7589GeneralRegime
      let normStatus : StatusTag :=
        match actionKind with
        | .filingOnly => reg.verdict.status
        | .m107_2Quantification =>
          if reg.legacyM107Allowed then .sat else .viol
        | .m109_4Increase =>
          if diffDateLe law7589CutoffDate ctx.actOrDecisionDate && reg.m109_4Available then
            .sat
          else
            .viol
      let substStatus : StatusTag :=
        match actionKind with
        | .filingOnly => .sat
        | .m107_2Quantification =>
          let refQuant : SimpleDate :=
            if diffDateLe ctx.actOrDecisionDate ⟨2026, 7, 30⟩ then
              ctx.actOrDecisionDate
            else
              ⟨2026, 7, 30⟩
          (evalM107_2ClaimQuantification {
            party := some .plaintiff
            filingDate := refQuant
            quantificationDate := refQuant
            isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no
            claimBecameDeterminable := substantive.claimBecameDeterminable
            withinJudicialPeriod := substantive.withinJudicialPeriod
            investigationClosed := substantive.investigationClosed
            defendantConsentToExpansion := substantive.defendantConsentToExpansion
            priorIslahCountByParty := priorIslahCount
          }).verdict.status
        | .m109_4Increase =>
          let refPost : SimpleDate := ⟨2026, 7, 31⟩
          (evalM109_4ClaimIncrease reading {
            party := some .plaintiff
            filingDate := refPost
            increaseDate := refPost
            isPartialAction := if filingForm == .partialM109 then .yes else .no
            claimDivisible := substantive.claimDivisible
            expressWaiverAtFiling := substantive.expressWaiverAtFiling
            investigationClosed := substantive.investigationClosed
            defendantConsentToExpansion := substantive.defendantConsentToExpansion
            priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed
            priorIslahCountByParty := priorIslahCount
          }).verdict.status
      some {
        normApplicability := normKind
        normApplicabilityStatus := normStatus
        substantiveSatisfaction := substStatus
        combinedVerdictStatus := diffRes.applicableOutcome.verdictStatus
        legacyM107Applicable := reg.legacyM107Allowed
        m109_4Applicable := diffDateLe law7589CutoffDate ctx.actOrDecisionDate && reg.m109_4Available
      }

/-- Cok eksenli zaman baglamiyla TCK m. 31 / 7593 degerlendirmesi (`recordingDate` yalniz takvim
    gecerliligi icin denetlenir, ceza hesabini etkilemez). -/
def evalTckWithAuditContext
    (ctx : TemporalAuditContext)
    (trans : TckTransitionKind)
    (inp : TckSentencingInput) : Option TckTripleResult :=
  if !ctx.datesValid then none
  else evalTckTemporalDiff trans inp ctx.eventOrFilingDate ctx.actOrDecisionDate

/-- Cok eksenli zaman baglamiyla 5510 EYT / 7438 degerlendirmesi (`recordingDate` yalniz takvim
    gecerliligi icin denetlenir, emeklilik sonucunu etkilemez). -/
def evalEytWithAuditContext
    (ctx : TemporalAuditContext)
    (trans : EmeklilikTransitionKind)
    (inp : RetirementInput) : Option EmeklilikTripleResult :=
  if !ctx.datesValid then none
  else evalEmeklilikTemporalDiff trans { inp with claimDate := ctx.evaluationDate }

/-- JSON girdisinden HMK 7589 ayrik degerlendirmesini hesaplar (`TrLaw.ClaimBundle` icin). -/
def evaluateHmkSeparatedFromJson (j : Json) : Except String SeparatedHmkAssessment := do
  rejectUnknownKeys j [
    "regime", "expected", "reading", "filingForm", "actionKind",
    "filingDate", "actDate", "evaluationDate",
    "recordingDate", "knowledgeDate",
    "actCompletedBefore7589Cutoff", "priorIslahCountByParty",
    "claimDivisible", "expressWaiverAtFiling", "investigationClosed",
    "defendantConsentToExpansion", "priorM109_4IncreaseUsed",
    "claimBecameDeterminable", "withinJudicialPeriod"
  ]
  let regime ← reqString j "regime"
  if regime != "hmk_109_4_law7589" then
    throw s!"expected_hmk_regime_got:{regime}"
  let readStr ← reqString j "reading"
  let reading ← parseHmkReading readStr
  let formStr ← reqString j "filingForm"
  let form ← parseActionFilingForm formStr
  let actStr ← reqString j "actionKind"
  let actKind ← parseHmkActionKind actStr
  let fDate ← reqDate j "filingDate"
  let aDate ← reqDate j "actDate"
  let eDate ← reqDate j "evaluationDate"
  let recDateOpt ← optDate j "recordingDate"
  let knowDateOpt ← optDate j "knowledgeDate"
  let compStr ← reqString j "actCompletedBefore7589Cutoff"
  let comp ← parseTriBool "actCompletedBefore7589Cutoff" compStr
  let priorIslah ← optOptNat j "priorIslahCountByParty"
  let subst : HmkSubstantiveFacts := {
    claimDivisible := ← optTriBool j "claimDivisible" .unknown
    expressWaiverAtFiling := ← optTriBool j "expressWaiverAtFiling" .unknown
    investigationClosed := ← optTriBool j "investigationClosed" .unknown
    defendantConsentToExpansion := ← optTriBool j "defendantConsentToExpansion" .unknown
    priorM109_4IncreaseUsed := ← optTriBool j "priorM109_4IncreaseUsed" .unknown
    claimBecameDeterminable := ← optTriBool j "claimBecameDeterminable" .unknown
    withinJudicialPeriod := ← optTriBool j "withinJudicialPeriod" .unknown
  }
  let ctx : TemporalAuditContext := {
    eventOrFilingDate := fDate
    actOrDecisionDate := aDate
    knowledgeDate := knowDateOpt
    evaluationDate := eDate
    recordingDate := recDateOpt.getD eDate
  }
  match evalHmk7589Separated ctx reading form actKind comp priorIslah subst with
  | none => throw "invalid_hmk_separated_context"
  | some sep => pure sep

/-! ### 11. Cok Eksenli Degismezlik ve Norm × Maddi Kosul Ortogonallik Teoremleri -/

/-- Evrensel kayit-tarihi degismezligi (HMK 7589): yalniz `recordingDate` baska bir gecerli
    takvim tarihiyle degistirildiginde hem `normApplicability` hem `substantiveSatisfaction`
    hem `combinedVerdictStatus` birebir ayni kalir. -/
theorem hmk7589_separated_recordingDate_invariant
    (ctx : TemporalAuditContext) (r1 r2 : SimpleDate)
    (hr1 : isValidDiffDate r1 = true) (hr2 : isValidDiffDate r2 = true)
    (reading : PartialAmendmentReading) (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (substantive : HmkSubstantiveFacts) :
    evalHmk7589Separated { ctx with recordingDate := r1 }
      reading filingForm actionKind actCompletedBeforeCut priorIslahCount substantive =
    evalHmk7589Separated { ctx with recordingDate := r2 }
      reading filingForm actionKind actCompletedBeforeCut priorIslahCount substantive := by
  unfold evalHmk7589Separated TemporalAuditContext.datesValid
  simp only [hr1, hr2]

/-- Evrensel ogrenme-tarihi degismezligi (HMK 7589): 7589 Gecici m. 1/10 dava tarihini esas
    aldigindan, gecerli `knowledgeDate` degisikligi ayrik degerlendirmeyi degistirmez. -/
theorem hmk7589_separated_knowledgeDate_invariant
    (ctx : TemporalAuditContext) (k1 k2 : Option SimpleDate)
    (hk1 : optDiffDateValid k1 = true) (hk2 : optDiffDateValid k2 = true)
    (reading : PartialAmendmentReading) (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (substantive : HmkSubstantiveFacts) :
    evalHmk7589Separated { ctx with knowledgeDate := k1 }
      reading filingForm actionKind actCompletedBeforeCut priorIslahCount substantive =
    evalHmk7589Separated { ctx with knowledgeDate := k2 }
      reading filingForm actionKind actCompletedBeforeCut priorIslahCount substantive := by
  unfold evalHmk7589Separated TemporalAuditContext.datesValid
  simp only [hk1, hk2]

/-- Evrensel kayit-tarihi degismezligi (TCK m. 31 / 7593): gecerli `recordingDate` degisimi
    ceza zamansal fark degerlendirmesini etkilemez. -/
theorem tck7593_recordingDate_invariant
    (ctx : TemporalAuditContext) (r1 r2 : SimpleDate)
    (hr1 : isValidDiffDate r1 = true) (hr2 : isValidDiffDate r2 = true)
    (trans : TckTransitionKind) (inp : TckSentencingInput) :
    evalTckWithAuditContext { ctx with recordingDate := r1 } trans inp =
    evalTckWithAuditContext { ctx with recordingDate := r2 } trans inp := by
  unfold evalTckWithAuditContext TemporalAuditContext.datesValid
  simp only [hr1, hr2]

/-- Evrensel kayit-tarihi degismezligi (5510 EYT / 7438): gecerli `recordingDate` degisimi
    emeklilik zamansal fark degerlendirmesini etkilemez. -/
theorem eyt7438_recordingDate_invariant
    (ctx : TemporalAuditContext) (r1 r2 : SimpleDate)
    (hr1 : isValidDiffDate r1 = true) (hr2 : isValidDiffDate r2 = true)
    (trans : EmeklilikTransitionKind) (inp : RetirementInput) :
    evalEytWithAuditContext { ctx with recordingDate := r1 } trans inp =
    evalEytWithAuditContext { ctx with recordingDate := r2 } trans inp := by
  unfold evalEytWithAuditContext TemporalAuditContext.datesValid
  simp only [hr1, hr2]

/-- Semantik kopru teoremi: gecerli zaman baglaminda `evalHmk7589Separated` icindeki
    `combinedVerdictStatus`, cekirdek `evalHmkTemporalDiff` sonucuyla daima birebir ortusur. -/
theorem hmk7589_separated_combined_matches_temporalDiff
    (ctx : TemporalAuditContext) (hValid : ctx.datesValid = true)
    (reading : PartialAmendmentReading) (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (substantive : HmkSubstantiveFacts)
    (res : HmkTripleResult)
    (hDiff : evalHmkTemporalDiff reading filingForm actionKind
      ctx.eventOrFilingDate ctx.actOrDecisionDate ctx.evaluationDate
      actCompletedBeforeCut priorIslahCount substantive = some res) :
    ∃ sep,
      evalHmk7589Separated ctx reading filingForm actionKind
        actCompletedBeforeCut priorIslahCount substantive = some sep ∧
      sep.combinedVerdictStatus = res.applicableOutcome.verdictStatus := by
  unfold evalHmk7589Separated
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDiff]
  exact ⟨_, rfl, rfl⟩

private theorem isValidDiffDate_implies_isValidSimpleDate (d : SimpleDate)
    (h : isValidDiffDate d = true) :
    TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate d = true := by
  unfold isValidDiffDate at h
  unfold TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem diffDateLe_eq_lexDateLe (a b : SimpleDate)
    (ha : isValidDiffDate a = true) (hb : isValidDiffDate b = true) :
    diffDateLe a b = lexDateLe a b := by
  rcases a with ⟨ay, am, ad⟩
  rcases b with ⟨by_, bm, bd⟩
  unfold isValidDiffDate at ha hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
  have hda : ad ≤ 31 := by
    have hdm : daysInMonth ay am ≤ 31 := by
      unfold daysInMonth
      split <;> first | omega | (split <;> omega)
    omega
  have hdb : bd ≤ 31 := by
    have hdm : daysInMonth by_ bm ≤ 31 := by
      unfold daysInMonth
      split <;> first | omega | (split <;> omega)
    omega
  unfold diffDateLe diffDateKey lexDateLe
  dsimp only
  by_cases hy : ay = by_
  · subst hy
    by_cases hm : am = bm
    · subst hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : ad ≤ bd
      · have h1 : ay * 10000 + am * 100 + ad ≤ ay * 10000 + am * 100 + bd := by omega
        simp [hd, h1]
      · have h1 : ¬ (ay * 10000 + am * 100 + ad ≤ ay * 10000 + am * 100 + bd) := by omega
        simp [hd, h1]
    · have hne : (am != bm) = true := bne_iff_ne.mpr hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne]
      by_cases hlt : am < bm
      · have h1 : ay * 10000 + am * 100 + ad ≤ ay * 10000 + bm * 100 + bd := by omega
        simp [hlt, h1]
      · have h1 : ¬ (ay * 10000 + am * 100 + ad ≤ ay * 10000 + bm * 100 + bd) := by omega
        simp [hlt, h1]
  · have hne : (ay != by_) = true := bne_iff_ne.mpr hy
    simp only [hne, ↓reduceIte]
    by_cases hlt : ay < by_
    · have h1 : ay * 10000 + am * 100 + ad ≤ by_ * 10000 + bm * 100 + bd := by omega
      simp [hlt, h1]
    · have h1 : ¬ (ay * 10000 + am * 100 + ad ≤ by_ * 10000 + bm * 100 + bd) := by omega
      simp [hlt, h1]

private theorem statusAnd_sat_right (s : StatusTag) : statusAnd s .sat = s := by
  cases s <;> rfl

private theorem statusAnd_sat_left (s : StatusTag) : statusAnd .sat s = s := by
  cases s <;> rfl

private theorem statusAnd_viol_left_of_ne_conf (s : StatusTag) (h : s ≠ .conf) :
    statusAnd .viol s = .viol := by
  cases s with
  | conf => exact absurd rfl h
  | sat | viol | undet => rfl

private theorem statusAnd_viol_right_of_ne_conf (s : StatusTag) (h : s ≠ .conf) :
    statusAnd s .viol = .viol := by
  cases s with
  | conf => exact absurd rfl h
  | sat | viol | undet => rfl

private theorem statusAnd_ne_conf (a b : StatusTag) (ha : a ≠ .conf) (hb : b ≠ .conf) :
    statusAnd a b ≠ .conf := by
  cases a <;> cases b <;> first | exact absurd rfl ha | exact absurd rfl hb | decide

private theorem statusAnd_assoc (a b c : StatusTag) :
    statusAnd (statusAnd a b) c = statusAnd a (statusAnd b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem statusAnd_andAll_cons (v : Verdict) (vs : List Verdict) :
    (Verdict.andAll (v :: vs)).status = statusAnd v.status (Verdict.andAll vs).status := by
  have hFold : ∀ (acc : Verdict) (xs : List Verdict),
      (xs.foldl Verdict.and acc).status = statusAnd acc.status (xs.foldl Verdict.and Verdict.mkSat).status := by
    intro acc xs
    induction xs generalizing acc with
    | nil =>
      simp only [List.foldl_nil]
      exact (statusAnd_sat_right acc.status).symm
    | cons x rest ih =>
      simp only [List.foldl_cons]
      rw [ih (Verdict.and acc x), ih (Verdict.and Verdict.mkSat x)]
      simp only [Verdict.and, Verdict.mkSat, statusAnd_sat_left, statusAnd_assoc]
  cases vs with
  | nil =>
    simp only [Verdict.andAll, List.foldl_nil, Verdict.mkSat]
    exact (statusAnd_sat_right v.status).symm
  | cons w rest =>
    unfold Verdict.andAll
    dsimp only
    rw [List.foldl_cons, hFold (Verdict.and v w) rest, hFold w rest]
    simp only [Verdict.and, statusAnd_assoc]

private theorem andAll_status_ne_conf (vs : List Verdict)
    (hNoConf : ∀ v ∈ vs, v.status ≠ .conf) :
    (Verdict.andAll vs).status ≠ .conf := by
  induction vs with
  | nil => decide
  | cons v rest ih =>
    rw [statusAnd_andAll_cons]
    exact statusAnd_ne_conf v.status (Verdict.andAll rest).status
      (hNoConf v (List.mem_cons_self ..))
      (ih (fun w hw => hNoConf w (List.mem_cons_of_mem v hw)))

private theorem andAll_status_eq_viol_of_mem (vs : List Verdict)
    (hNoConf : ∀ v ∈ vs, v.status ≠ .conf)
    (hViol : ∃ v ∈ vs, v.status = .viol) :
    (Verdict.andAll vs).status = .viol := by
  induction vs with
  | nil => rcases hViol with ⟨_, hMem, _⟩; cases hMem
  | cons v rest ih =>
    rw [statusAnd_andAll_cons]
    have hRestNoConf : (Verdict.andAll rest).status ≠ .conf :=
      andAll_status_ne_conf rest (fun w hw => hNoConf w (List.mem_cons_of_mem v hw))
    rcases hViol with ⟨w, hMem, hwViol⟩
    cases hMem with
    | head =>
      rw [hwViol]
      exact statusAnd_viol_left_of_ne_conf _ hRestNoConf
    | tail _ hIn =>
      have hRestViol : (Verdict.andAll rest).status = .viol :=
        ih (fun u hu => hNoConf u (List.mem_cons_of_mem v hu)) ⟨w, hIn, hwViol⟩
      rw [hRestViol]
      exact statusAnd_viol_right_of_ne_conf v.status (hNoConf v (List.mem_cons_self ..))

private theorem m107_2Checks_no_conf (inp : M107_2QuantificationInput) :
    ∀ v ∈ m107_2Checks inp, v.status ≠ .conf := by
  intro v hv
  unfold m107_2Checks at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · split <;> decide
  · cases inp.party with
    | none => decide
    | some p => cases p <;> decide
  · cases inp.isUnquantifiedM107Action <;> decide
  · cases inp.claimBecameDeterminable <;> decide
  · cases inp.investigationClosed <;> decide
  · split
    · cases inp.withinJudicialPeriod <;> decide
    · decide

private theorem m109_4Checks_no_conf (r : PartialAmendmentReading) (inp : M109_4IncreaseInput) :
    ∀ v ∈ m109_4Checks r inp, v.status ≠ .conf := by
  intro v hv
  unfold m109_4Checks at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · split <;> decide
  · cases inp.party with
    | none => decide
    | some p => cases p <;> decide
  · cases inp.isPartialAction <;> decide
  · cases inp.claimDivisible <;> decide
  · cases inp.expressWaiverAtFiling <;> decide
  · cases inp.remainderWaivedAfterFiling <;> decide
  · cases inp.priorM109_4IncreaseUsed <;> decide
  · cases inp.investigationClosed <;> decide
  · split
    · decide
    · cases inp.priorIslahCountByParty with
      | none => decide
      | some n => cases n <;> simp [Verdict.mkSat, Verdict.mkViol]

private theorem evalM109_4_status (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hf : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate inp.filingDate = true)
    (hi : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate inp.increaseDate = true)
    (hle : lexDateLe inp.filingDate inp.increaseDate = true) :
    (evalM109_4ClaimIncrease r inp).verdict.status = (Verdict.andAll (m109_4Checks r inp)).status := by
  unfold evalM109_4ClaimIncrease
  simp only [hf, hi, hle, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem evalM107_2_status (inp : M107_2QuantificationInput)
    (hf : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate inp.filingDate = true)
    (hq : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate inp.quantificationDate = true)
    (hle : lexDateLe inp.filingDate inp.quantificationDate = true)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true) :
    (evalM107_2ClaimQuantification inp).verdict.status = (Verdict.andAll (m107_2Checks inp)).status := by
  unfold evalM107_2ClaimQuantification
  simp only [hf, hq, hle, hHmk, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private theorem lexDateLt_false_of_lexDateLe (a b : SimpleDate)
    (h : lexDateLe b a = true) : lexDateLt a b = false := by
  rcases a with ⟨ay, am, ad⟩
  rcases b with ⟨by_, bm, bd⟩
  unfold lexDateLe at h
  unfold lexDateLt
  dsimp only at h ⊢
  by_cases hy : ay = by_
  · subst hy
    by_cases hm : am = bm
    · subst hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      omega
    · have h1 : (bm != am) = true := bne_iff_ne.mpr (Ne.symm hm)
      have h2 : (am != bm) = true := bne_iff_ne.mpr hm
      simp only [bne_self_eq_false, Bool.false_eq_true, h1, h2, ↓reduceIte,
        decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      omega
  · have h1 : (by_ != ay) = true := bne_iff_ne.mpr (Ne.symm hy)
    have h2 : (ay != by_) = true := bne_iff_ne.mpr hy
    simp only [h1, h2, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega

private theorem evalTemporalRegime_no_conf (inp : TemporalRegimeInput) :
    (evalTemporalRegime inp).verdict.status ≠ .conf := by
  unfold evalTemporalRegime
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · cases inp.filingForm <;> simp [Verdict.mkSat, Verdict.mkViol]
      · cases inp.filingForm with
        | unquantifiedM107 => simp [Verdict.mkSat]
        | partialM109 =>
          dsimp only
          repeat' split
          all_goals simp [Verdict.mkSat]
        | fullClaim => simp [Verdict.mkSat]

/-- Evrensel bilesim saglamligi teoremi (HMK 7589): herhangi bir gecerli zaman baglami,
    okuma, dava turu, islem turu ve maddi olgu paketi icin `normApplicabilityStatus` ile
    `substantiveSatisfaction` bilesenlerinin `statusAnd` birlesimi daima `combinedVerdictStatus`
    degerine birebir esittir (7251 m. 7 oncesi 28.07.2020 siniri dahil). -/
theorem hmk7589_separated_composition_sound
    (ctx : TemporalAuditContext)
    (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm)
    (actionKind : HmkDiffActionKind)
    (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat)
    (substantive : HmkSubstantiveFacts)
    (sep : SeparatedHmkAssessment)
    (hSep : evalHmk7589Separated ctx reading filingForm actionKind
      actCompletedBeforeCut priorIslahCount substantive = some sep) :
    statusAnd sep.normApplicabilityStatus sep.substantiveSatisfaction = sep.combinedVerdictStatus := by
  unfold evalHmk7589Separated at hSep
  cases hV : ctx.datesValid
  · simp [hV] at hSep
  · simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSep
    cases hDiff : evalHmkTemporalDiff reading filingForm actionKind
        ctx.eventOrFilingDate ctx.actOrDecisionDate ctx.evaluationDate
        actCompletedBeforeCut priorIslahCount substantive with
    | none => simp [hDiff] at hSep
    | some diffRes =>
      simp only [hDiff] at hSep
      have hEqSep := Option.some.inj hSep
      subst hEqSep
      unfold TemporalAuditContext.datesValid at hV
      simp only [Bool.and_eq_true] at hV
      have hfV : isValidDiffDate ctx.eventOrFilingDate = true := hV.1.1.1.1
      have haV : isValidDiffDate ctx.actOrDecisionDate = true := hV.1.1.1.2
      have heV : isValidDiffDate ctx.evaluationDate = true := hV.1.1.2
      have hfS : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate ctx.eventOrFilingDate = true :=
        isValidDiffDate_implies_isValidSimpleDate _ hfV
      have haS : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate ctx.actOrDecisionDate = true :=
        isValidDiffDate_implies_isValidSimpleDate _ haV
      have heS : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate ctx.evaluationDate = true :=
        isValidDiffDate_implies_isValidSimpleDate _ heV
      unfold evalHmkTemporalDiff at hDiff
      simp only [hfV, haV, heV, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte] at hDiff
      cases hfa : diffDateLe ctx.eventOrFilingDate ctx.actOrDecisionDate
      · simp [hfa] at hDiff
      · cases hae : diffDateLe ctx.actOrDecisionDate ctx.evaluationDate
        · simp [hfa, hae] at hDiff
        · simp only [hfa, hae, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte] at hDiff
          cases hHmk : lexDateLe hmk6100EffectiveDate ctx.eventOrFilingDate
          · simp [hHmk] at hDiff
          simp only [hHmk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDiff
          cases hM448 : (evalHmkM448ProceduralAct {
              filingDate := ctx.eventOrFilingDate
              proceduralActDate := ctx.actOrDecisionDate
              amendmentEffectiveDate := law7589CutoffDate
              actCompletedBeforeCut := actCompletedBeforeCut
            }).outcome == .invalidDateOrChronology
          · simp only [hM448, Bool.false_eq_true, ↓reduceIte] at hDiff
            have hResEq := Option.some.inj hDiff
            subst hResEq
            have hfaLex : lexDateLe ctx.eventOrFilingDate ctx.actOrDecisionDate = true := by
              rw [← diffDateLe_eq_lexDateLe _ _ hfV haV]; exact hfa
            have hfeDiff : diffDateLe ctx.eventOrFilingDate ctx.evaluationDate = true := by
              unfold diffDateLe at hfa hae ⊢
              simp only [decide_eq_true_eq] at hfa hae ⊢
              omega
            have hfeLex : lexDateLe ctx.eventOrFilingDate ctx.evaluationDate = true := by
              rw [← diffDateLe_eq_lexDateLe _ _ hfV heV]; exact hfeDiff
            have hCutV : isValidDiffDate law7589CutoffDate = true := by decide
            have h7251V : isValidDiffDate law7251M7EffectiveDate = true := by decide
            have hPreV : isValidDiffDate ⟨2026, 7, 30⟩ = true := by decide
            have hRegNoConf := evalTemporalRegime_no_conf {
              filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
              filingForm := filingForm, pendingAtCutoff := .yes,
              actCompletedBefore7589Cutoff := actCompletedBeforeCut
            }
            dsimp only
            cases actionKind
            · exact statusAnd_sat_right _
            · -- m109_4Increase
              have hRefPostS : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate ⟨2026, 7, 31⟩ = true := by decide
              have hRefPostLe : lexDateLe ⟨2026, 7, 31⟩ ⟨2026, 7, 31⟩ = true := by decide
              have hRefPostCut : lexDateLe law7589CutoffDate ⟨2026, 7, 31⟩ = true := by decide
              simp only [Verdict.and]
              rw [evalM109_4_status reading
                    { party := some .plaintiff, filingDate := ⟨2026, 7, 31⟩, increaseDate := ⟨2026, 7, 31⟩,
                      isPartialAction := if filingForm == .partialM109 then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount } hRefPostS hRefPostS hRefPostLe,
                  evalM109_4_status reading
                    { party := some .plaintiff, filingDate := ctx.eventOrFilingDate, increaseDate := ctx.actOrDecisionDate,
                      isPartialAction := if filingForm == .partialM109 then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount } hfS haS hfaLex]
              have hSubstNoConf := andAll_status_ne_conf _ (m109_4Checks_no_conf reading {
                party := some .plaintiff, filingDate := ⟨2026, 7, 31⟩, increaseDate := ⟨2026, 7, 31⟩,
                isPartialAction := if filingForm == .partialM109 then .yes else .no,
                claimDivisible := substantive.claimDivisible,
                expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                investigationClosed := substantive.investigationClosed,
                defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                priorIslahCountByParty := priorIslahCount
              })
              cases haCut : diffDateLe law7589CutoffDate ctx.actOrDecisionDate
              · have haCutLex : lexDateLe law7589CutoffDate ctx.actOrDecisionDate = false := by
                  rw [← diffDateLe_eq_lexDateLe _ _ hCutV haV]; exact haCut
                have hIncViol : (Verdict.andAll (m109_4Checks reading {
                    party := some .plaintiff, filingDate := ctx.eventOrFilingDate, increaseDate := ctx.actOrDecisionDate,
                    isPartialAction := if filingForm == .partialM109 then .yes else .no,
                    claimDivisible := substantive.claimDivisible,
                    expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                    investigationClosed := substantive.investigationClosed,
                    defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                    priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                    priorIslahCountByParty := priorIslahCount
                  })).status = .viol := by
                  apply andAll_status_eq_viol_of_mem _ (m109_4Checks_no_conf _ _)
                  refine ⟨Verdict.mkViol "hmk6100_m109_4_not_in_force_before_2026_07_31", ?_, rfl⟩
                  unfold m109_4Checks; simp [haCutLex]
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hIncViol,
                    statusAnd_viol_right_of_ne_conf _ hRegNoConf]
              · have haCutLex : lexDateLe law7589CutoffDate ctx.actOrDecisionDate = true := by
                  rw [← diffDateLe_eq_lexDateLe _ _ hCutV haV]; exact haCut
                have heCutDiff : diffDateLe law7589CutoffDate ctx.evaluationDate = true := by
                  unfold diffDateLe at haCut hae ⊢
                  simp only [decide_eq_true_eq] at haCut hae ⊢
                  omega
                have heNotLt : lexDateLt ctx.evaluationDate law7589CutoffDate = false := by
                  have hLe : lexDateLe law7589CutoffDate ctx.evaluationDate = true := by
                    rw [← diffDateLe_eq_lexDateLe _ _ hCutV heV]; exact heCutDiff
                  exact lexDateLt_false_of_lexDateLe ctx.evaluationDate law7589CutoffDate hLe
                cases filingForm
                · have hAvailF : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .unquantifiedM107, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).m109_4Available = false := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split <;> rfl
                  have hIncViol : (Verdict.andAll (m109_4Checks reading {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, increaseDate := ctx.actOrDecisionDate,
                      isPartialAction := if (ActionFilingForm.unquantifiedM107 == .partialM109) then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount
                    })).status = .viol := by
                    apply andAll_status_eq_viol_of_mem _ (m109_4Checks_no_conf _ _)
                    refine ⟨Verdict.mkViol "hmk6100_m109_4_requires_partial_action", ?_, rfl⟩
                    unfold m109_4Checks; simp
                  simp only [hAvailF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hIncViol,
                      statusAnd_viol_right_of_ne_conf _ hRegNoConf]
                · have hRegSat : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .partialM109, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).verdict.status = .sat := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split
                    · rfl
                    · have hpc : (TriBool.yes == TriBool.no) = false := rfl
                      simp only [heNotLt, hpc, Bool.false_eq_true, ↓reduceIte]; rfl
                  have hAvailT : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .partialM109, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).m109_4Available = true := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split
                    · rfl
                    · have hpc : (TriBool.yes == TriBool.no) = false := rfl
                      simp only [heNotLt, hpc, Bool.false_eq_true, ↓reduceIte]
                  have hChecksEq : m109_4Checks reading {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, increaseDate := ctx.actOrDecisionDate,
                      isPartialAction := if (ActionFilingForm.partialM109 == .partialM109) then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount
                    } = m109_4Checks reading {
                      party := some .plaintiff, filingDate := ⟨2026, 7, 31⟩, increaseDate := ⟨2026, 7, 31⟩,
                      isPartialAction := if (ActionFilingForm.partialM109 == .partialM109) then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount
                    } := by
                    unfold m109_4Checks; simp [haCutLex, hRefPostCut]
                  simp only [hAvailT, hRegSat, Bool.true_and, ↓reduceIte, statusAnd_sat_left, hChecksEq]
                · have hAvailF : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .fullClaim, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).m109_4Available = false := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split <;> rfl
                  have hIncViol : (Verdict.andAll (m109_4Checks reading {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, increaseDate := ctx.actOrDecisionDate,
                      isPartialAction := if (ActionFilingForm.fullClaim == .partialM109) then .yes else .no,
                      claimDivisible := substantive.claimDivisible,
                      expressWaiverAtFiling := substantive.expressWaiverAtFiling,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorM109_4IncreaseUsed := substantive.priorM109_4IncreaseUsed,
                      priorIslahCountByParty := priorIslahCount
                    })).status = .viol := by
                    apply andAll_status_eq_viol_of_mem _ (m109_4Checks_no_conf _ _)
                    refine ⟨Verdict.mkViol "hmk6100_m109_4_requires_partial_action", ?_, rfl⟩
                    unfold m109_4Checks; simp
                  simp only [hAvailF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hIncViol,
                      statusAnd_viol_right_of_ne_conf _ hRegNoConf]
            · -- m107_2Quantification
              generalize hRQ :
                (if diffDateLe ctx.actOrDecisionDate ⟨2026, 7, 30⟩ = true then ctx.actOrDecisionDate else ⟨2026, 7, 30⟩) = refQuant
              have hRefQDiffV : isValidDiffDate refQuant = true := by
                rw [← hRQ]
                split
                · exact haV
                · exact hPreV
              have hRefQS : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate refQuant = true :=
                isValidDiffDate_implies_isValidSimpleDate _ hRefQDiffV
              have hRefQLe : lexDateLe refQuant refQuant = true := by
                rw [← diffDateLe_eq_lexDateLe _ _ hRefQDiffV hRefQDiffV]
                unfold diffDateLe; exact decide_eq_true (Nat.le_refl _)
              have hRefQPreCut : lexDateLe law7589CutoffDate refQuant = false := by
                rw [← diffDateLe_eq_lexDateLe _ _ hCutV hRefQDiffV, ← hRQ]
                split
                · rename_i hle
                  unfold diffDateLe diffDateKey at hle ⊢
                  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hle ⊢
                  have hCutKey : law7589CutoffDate.year * 10000 + law7589CutoffDate.month * 100 + law7589CutoffDate.day = 20260731 := rfl
                  omega
                · decide
              have hRefQ7251Eq : lexDateLe law7251M7EffectiveDate refQuant =
                  lexDateLe law7251M7EffectiveDate ctx.actOrDecisionDate := by
                rw [← diffDateLe_eq_lexDateLe _ _ h7251V hRefQDiffV,
                    ← diffDateLe_eq_lexDateLe _ _ h7251V haV, ← hRQ]
                split
                · rfl
                · rename_i hgt
                  unfold diffDateLe diffDateKey at hgt ⊢
                  have h7251Key : law7251M7EffectiveDate.year * 10000 + law7251M7EffectiveDate.month * 100 + law7251M7EffectiveDate.day = 20200728 := rfl
                  dsimp only at hgt ⊢
                  simp only [decide_eq_true_eq] at hgt
                  rw [h7251Key]
                  have h1 : 20200728 ≤ 2026 * 10000 + 7 * 100 + 30 := by decide
                  have h2 : 20200728 ≤ ctx.actOrDecisionDate.year * 10000 + ctx.actOrDecisionDate.month * 100 + ctx.actOrDecisionDate.day := by
                    exact Nat.le_trans h1 (Nat.le_of_not_ge hgt)
                  simp [h1, h2]
              have hRefQHmk : lexDateLe hmk6100EffectiveDate refQuant = true := by
                rw [← hRQ]
                split
                · exact lexDateLe_trans _ ctx.eventOrFilingDate _ hHmk hfaLex
                · decide
              simp only [Verdict.and]
              rw [evalM107_2_status
                    { party := some .plaintiff, filingDate := refQuant, quantificationDate := refQuant,
                      isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount } hRefQS hRefQS hRefQLe hRefQHmk,
                  evalM107_2_status
                    { party := some .plaintiff, filingDate := ctx.eventOrFilingDate, quantificationDate := ctx.actOrDecisionDate,
                      isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount } hfS haS hfaLex hHmk]
              have hSubstNoConf := andAll_status_ne_conf _ (m107_2Checks_no_conf {
                party := some .plaintiff, filingDate := refQuant, quantificationDate := refQuant,
                isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no,
                claimBecameDeterminable := substantive.claimBecameDeterminable,
                withinJudicialPeriod := substantive.withinJudicialPeriod,
                investigationClosed := substantive.investigationClosed,
                defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                priorIslahCountByParty := priorIslahCount
              })
              cases hfCut : lexDateLe law7589CutoffDate ctx.eventOrFilingDate
              · cases filingForm
                · have hLegT : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .unquantifiedM107, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).legacyM107Allowed = true := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, hfCut, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hRegSat : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .unquantifiedM107, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).verdict.status = .sat := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, hfCut, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rfl
                  have hChecksEq : m107_2Checks {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, quantificationDate := ctx.actOrDecisionDate,
                      isUnquantifiedM107Action := if (ActionFilingForm.unquantifiedM107 == .unquantifiedM107) then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount
                    } = m107_2Checks {
                      party := some .plaintiff, filingDate := refQuant, quantificationDate := refQuant,
                      isUnquantifiedM107Action := if (ActionFilingForm.unquantifiedM107 == .unquantifiedM107) then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount
                    } := by
                    unfold m107_2Checks; simp [hfCut, hRefQPreCut, hRefQ7251Eq]
                  simp only [hLegT, hRegSat, ↓reduceIte, statusAnd_sat_left, hChecksEq]
                · have hLegF : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .partialM109, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).legacyM107Allowed = false := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, hfCut, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    split <;> rfl
                  have hQViol : (Verdict.andAll (m107_2Checks {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, quantificationDate := ctx.actOrDecisionDate,
                      isUnquantifiedM107Action := if (ActionFilingForm.partialM109 == .unquantifiedM107) then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount
                    })).status = .viol := by
                    apply andAll_status_eq_viol_of_mem _ (m107_2Checks_no_conf _)
                    refine ⟨Verdict.mkViol "hmk6100_m107_2_requires_unquantified_m107_action", ?_, rfl⟩
                    unfold m107_2Checks; simp
                  simp only [hLegF, Bool.false_eq_true, ↓reduceIte]
                  rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hQViol,
                      statusAnd_viol_right_of_ne_conf _ hRegNoConf]
                · have hLegF : (evalTemporalRegime {
                      filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                      filingForm := .fullClaim, pendingAtCutoff := .yes,
                      actCompletedBefore7589Cutoff := actCompletedBeforeCut
                    }).legacyM107Allowed = false := by
                    unfold evalTemporalRegime
                    simp only [hfS, heS, hfeLex, hfCut, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hQViol : (Verdict.andAll (m107_2Checks {
                      party := some .plaintiff, filingDate := ctx.eventOrFilingDate, quantificationDate := ctx.actOrDecisionDate,
                      isUnquantifiedM107Action := if (ActionFilingForm.fullClaim == .unquantifiedM107) then .yes else .no,
                      claimBecameDeterminable := substantive.claimBecameDeterminable,
                      withinJudicialPeriod := substantive.withinJudicialPeriod,
                      investigationClosed := substantive.investigationClosed,
                      defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                      priorIslahCountByParty := priorIslahCount
                    })).status = .viol := by
                    apply andAll_status_eq_viol_of_mem _ (m107_2Checks_no_conf _)
                    refine ⟨Verdict.mkViol "hmk6100_m107_2_requires_unquantified_m107_action", ?_, rfl⟩
                    unfold m107_2Checks; simp
                  simp only [hLegF, Bool.false_eq_true, ↓reduceIte]
                  rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hQViol,
                      statusAnd_viol_right_of_ne_conf _ hRegNoConf]
              · have hLegF : (evalTemporalRegime {
                    filingDate := ctx.eventOrFilingDate, evaluationDate := ctx.evaluationDate,
                    filingForm := filingForm, pendingAtCutoff := .yes,
                    actCompletedBefore7589Cutoff := actCompletedBeforeCut
                  }).legacyM107Allowed = false := by
                  unfold evalTemporalRegime
                  simp only [hfS, heS, hfeLex, hfCut, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases filingForm <;> rfl
                have hQViol : (Verdict.andAll (m107_2Checks {
                    party := some .plaintiff, filingDate := ctx.eventOrFilingDate, quantificationDate := ctx.actOrDecisionDate,
                    isUnquantifiedM107Action := if filingForm == .unquantifiedM107 then .yes else .no,
                    claimBecameDeterminable := substantive.claimBecameDeterminable,
                    withinJudicialPeriod := substantive.withinJudicialPeriod,
                    investigationClosed := substantive.investigationClosed,
                    defendantConsentToExpansion := substantive.defendantConsentToExpansion,
                    priorIslahCountByParty := priorIslahCount
                  })).status = .viol := by
                  apply andAll_status_eq_viol_of_mem _ (m107_2Checks_no_conf _)
                  refine ⟨Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19", ?_, rfl⟩
                  unfold m107_2Checks; simp [hfCut]
                simp only [hLegF, Bool.false_eq_true, ↓reduceIte]
                rw [statusAnd_viol_left_of_ne_conf _ hSubstNoConf, hQViol,
                    statusAnd_viol_right_of_ne_conf _ hRegNoConf]
          · simp [hM448] at hDiff

/-- 7251 sayili Kanun m. 7 (28.07.2020) esigi regresyon teoremi:
    27.07.2020 tarihli talep belirlemesinde iki haftalik sure sarti henuz yururlukte
    olmadigindan `withinJudicialPeriod = .no`/`.unknown` iken hem `substantiveSatisfaction`
    hem `combinedVerdictStatus` `.sat` cikar; 28.07.2020 tarihinde ise her ikisi `.viol` olur. -/
theorem hmk7589_pre7251_m107_2_separated_consistent :
    let ctxPre7251 : TemporalAuditContext := {
      eventOrFilingDate := ⟨2020, 1, 2⟩
      actOrDecisionDate := ⟨2020, 7, 27⟩
      knowledgeDate := none
      evaluationDate := ⟨2020, 7, 27⟩
      recordingDate := ⟨2026, 8, 1⟩
    }
    let ctxPost7251 : TemporalAuditContext := {
      eventOrFilingDate := ⟨2020, 1, 2⟩
      actOrDecisionDate := ⟨2020, 7, 28⟩
      knowledgeDate := none
      evaluationDate := ⟨2020, 7, 28⟩
      recordingDate := ⟨2026, 8, 1⟩
    }
    (evalHmk7589Separated ctxPre7251 r_separateRights .unquantifiedM107 .m107_2Quantification
      .yes (some 0) { HmkSubstantiveFacts.allMet with withinJudicialPeriod := .no }).map
      (fun s => (s.normApplicabilityStatus, s.substantiveSatisfaction, s.combinedVerdictStatus)) =
      some (.sat, .sat, .sat) ∧
    (evalHmk7589Separated ctxPre7251 r_separateRights .unquantifiedM107 .m107_2Quantification
      .yes (some 0) { HmkSubstantiveFacts.allMet with withinJudicialPeriod := .unknown }).map
      (fun s => (s.normApplicabilityStatus, s.substantiveSatisfaction, s.combinedVerdictStatus)) =
      some (.sat, .sat, .sat) ∧
    (evalHmk7589Separated ctxPost7251 r_separateRights .unquantifiedM107 .m107_2Quantification
      .yes (some 0) { HmkSubstantiveFacts.allMet with withinJudicialPeriod := .no }).map
      (fun s => (s.normApplicabilityStatus, s.substantiveSatisfaction, s.combinedVerdictStatus)) =
      some (.sat, .viol, .viol) := by
  decide

/-- Esik gecisi teoremi: herhangi bir gecerli `recordingDate` ve `knowledgeDate` sabit tutularak
    dava tarihinin `2026-07-30` → `2026-07-31` gecisi maddi kosulu `.sat` tutarken norm
    uygulanabilirligini `.pre7589LegacyM107Protected` (`.sat`) → `.post7589NewRegimeOnly` (`.viol`)
    cevirmekte ve genel sonucu `.sat` → `.viol` yapmaktadir. -/
theorem hmk7589_filingDate_crossing_flips_applicability
    (recDate : SimpleDate) (knowDate : Option SimpleDate)
    (hRec : isValidDiffDate recDate = true) (hKnow : optDiffDateValid knowDate = true) :
    let ctxPre : TemporalAuditContext := {
      eventOrFilingDate := ⟨2026, 7, 30⟩
      actOrDecisionDate := ⟨2026, 9, 1⟩
      knowledgeDate := knowDate
      evaluationDate := ⟨2026, 10, 1⟩
      recordingDate := recDate
    }
    let ctxPost : TemporalAuditContext := { ctxPre with eventOrFilingDate := ⟨2026, 7, 31⟩ }
    evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .m107_2Quantification .no (some 0) HmkSubstantiveFacts.allMet =
      some {
        normApplicability := .pre7589LegacyM107Protected
        normApplicabilityStatus := .sat
        substantiveSatisfaction := .sat
        combinedVerdictStatus := .sat
        legacyM107Applicable := true
        m109_4Applicable := false
      } ∧
    evalHmk7589Separated ctxPost r_separateRights .unquantifiedM107 .m107_2Quantification .no (some 0) HmkSubstantiveFacts.allMet =
      some {
        normApplicability := .post7589NewRegimeOnly
        normApplicabilityStatus := .viol
        substantiveSatisfaction := .sat
        combinedVerdictStatus := .viol
        legacyM107Applicable := false
        m109_4Applicable := false
      } := by
  have hRef : isValidDiffDate ⟨2026, 10, 1⟩ = true := by decide
  constructor
  · rw [hmk7589_separated_recordingDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := knowDate, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := recDate }
      recDate ⟨2026, 10, 1⟩ hRec hRef]
    rw [hmk7589_separated_knowledgeDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := knowDate, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ }
      knowDate none hKnow rfl]
    dsimp only
    have hV : TemporalAuditContext.datesValid
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ } = true := by decide
    have hD : (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
      ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) HmkSubstantiveFacts.allMet).map (·.applicableOutcome.verdictStatus) = some .sat := by decide
    cases hEq : evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
        ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) HmkSubstantiveFacts.allMet with
    | none => rw [hEq] at hD; cases hD
    | some res =>
      rw [hEq] at hD
      have hSt : res.applicableOutcome.verdictStatus = .sat := Option.some.inj hD
      unfold evalHmk7589Separated
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEq, hSt]
      exact congrArg some (by
        simp only [SeparatedHmkAssessment.mk.injEq]
        exact ⟨by decide, by decide, by decide, trivial, by decide, by decide⟩)
  · rw [hmk7589_separated_recordingDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 31⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := knowDate, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := recDate }
      recDate ⟨2026, 10, 1⟩ hRec hRef]
    rw [hmk7589_separated_knowledgeDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 31⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := knowDate, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ }
      knowDate none hKnow rfl]
    dsimp only
    have hV : TemporalAuditContext.datesValid
      { eventOrFilingDate := ⟨2026, 7, 31⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ } = true := by decide
    have hD : (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
      ⟨2026, 7, 31⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) HmkSubstantiveFacts.allMet).map (·.applicableOutcome.verdictStatus) = some .viol := by decide
    cases hEq : evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
        ⟨2026, 7, 31⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) HmkSubstantiveFacts.allMet with
    | none => rw [hEq] at hD; cases hD
    | some res =>
      rw [hEq] at hD
      have hSt : res.applicableOutcome.verdictStatus = .viol := Option.some.inj hD
      unfold evalHmk7589Separated
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEq, hSt]
      exact congrArg some (by
        simp only [SeparatedHmkAssessment.mk.injEq]
        exact ⟨by decide, by decide, by decide, trivial, by decide, by decide⟩)

/-- Norm uygulanabilirligi ile maddi kosul saglanmasinin cift yonlu bagimsizligi:
    (1) Maddi kosullar tam (`.sat`) olsa da norm uygulanabilir degilse (`.viol`) birlesik sonuc `.viol` olur;
    (2) 7589 Gecici m. 1/10 normu uygulanabilir (`.sat`) olsa da maddi kosul bozuksa (`.viol`) birlesik sonuc `.viol` olur;
    (3) Norm uygulanabilir (`.sat`) iken maddi kosul bilinmiyorsa (`.undet`) birlesik sonuc `.undet` olur. -/
theorem hmk7589_applicability_and_substantive_strictly_orthogonal
    (recDate : SimpleDate) (hRec : isValidDiffDate recDate = true) :
    let ctxPre : TemporalAuditContext := {
      eventOrFilingDate := ⟨2026, 7, 30⟩
      actOrDecisionDate := ⟨2026, 9, 1⟩
      knowledgeDate := none
      evaluationDate := ⟨2026, 10, 1⟩
      recordingDate := recDate
    }
    let ctxPost : TemporalAuditContext := { ctxPre with eventOrFilingDate := ⟨2026, 7, 31⟩ }
    let substFail : HmkSubstantiveFacts := { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .no }
    let substUnk  : HmkSubstantiveFacts := { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .unknown }
    -- (1) Substantive `.sat`, Norm applicability `.viol`
    (evalHmk7589Separated ctxPost r_separateRights .unquantifiedM107 .m107_2Quantification .no (some 0) HmkSubstantiveFacts.allMet =
      some {
        normApplicability := .post7589NewRegimeOnly
        normApplicabilityStatus := .viol
        substantiveSatisfaction := .sat
        combinedVerdictStatus := .viol
        legacyM107Applicable := false
        m109_4Applicable := false
      }) ∧
    -- (2) Norm applicability `.sat`, Substantive `.viol`
    (evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .m107_2Quantification .no (some 0) substFail =
      some {
        normApplicability := .pre7589LegacyM107Protected
        normApplicabilityStatus := .sat
        substantiveSatisfaction := .viol
        combinedVerdictStatus := .viol
        legacyM107Applicable := true
        m109_4Applicable := false
      }) ∧
    -- (3) Norm applicability `.sat`, Substantive `.undet`
    (evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .m107_2Quantification .no (some 0) substUnk =
      some {
        normApplicability := .pre7589LegacyM107Protected
        normApplicabilityStatus := .sat
        substantiveSatisfaction := .undet
        combinedVerdictStatus := .undet
        legacyM107Applicable := true
        m109_4Applicable := false
      }) := by
  have hRef : isValidDiffDate ⟨2026, 10, 1⟩ = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · exact (hmk7589_filingDate_crossing_flips_applicability recDate none hRec rfl).2
  · rw [hmk7589_separated_recordingDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := recDate }
      recDate ⟨2026, 10, 1⟩ hRec hRef]
    dsimp only
    have hV : TemporalAuditContext.datesValid
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ } = true := by decide
    have hD : (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
      ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .no }).map
      (·.applicableOutcome.verdictStatus) = some .viol := by decide
    cases hEq : evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
        ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .no } with
    | none => rw [hEq] at hD; cases hD
    | some res =>
      rw [hEq] at hD
      have hSt : res.applicableOutcome.verdictStatus = .viol := Option.some.inj hD
      unfold evalHmk7589Separated
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEq, hSt]
      exact congrArg some (by
        simp only [SeparatedHmkAssessment.mk.injEq]
        exact ⟨by decide, by decide, by decide, trivial, by decide, by decide⟩)
  · rw [hmk7589_separated_recordingDate_invariant
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := recDate }
      recDate ⟨2026, 10, 1⟩ hRec hRef]
    dsimp only
    have hV : TemporalAuditContext.datesValid
      { eventOrFilingDate := ⟨2026, 7, 30⟩, actOrDecisionDate := ⟨2026, 9, 1⟩
        knowledgeDate := none, evaluationDate := ⟨2026, 10, 1⟩, recordingDate := ⟨2026, 10, 1⟩ } = true := by decide
    have hD : (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
      ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .unknown }).map
      (·.applicableOutcome.verdictStatus) = some .undet := by decide
    cases hEq : evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
        ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ ⟨2026, 10, 1⟩ .no (some 0) { HmkSubstantiveFacts.allMet with claimBecameDeterminable := .unknown } with
    | none => rw [hEq] at hD; cases hD
    | some res =>
      rw [hEq] at hD
      have hSt : res.applicableOutcome.verdictStatus = .undet := Option.some.inj hD
      unfold evalHmk7589Separated
      simp only [hV, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEq, hSt]
      exact congrArg some (by
        simp only [SeparatedHmkAssessment.mk.injEq]
        exact ⟨by decide, by decide, by decide, trivial, by decide, by decide⟩)

/-! ### 12. Ilgili Eksik Olgu (`Relevance`) ve Etkisiz Alan Degismezligi Teoremleri -/

/-- HMK 7589 degerlendirmesinde maddi olgu veya islah gecmisi alan kimlikleri. -/
inductive HmkFactField where
  | priorIslahCount
  | claimBecameDeterminable
  | withinJudicialPeriod
  | investigationClosed
  | defendantConsentToExpansion
  | claimDivisible
  | expressWaiverAtFiling
  | priorM109_4IncreaseUsed
  deriving DecidableEq, Repr

def HmkFactField.toCode : HmkFactField → String
  | .priorIslahCount             => "prior_islah_count"
  | .claimBecameDeterminable     => "claim_became_determinable"
  | .withinJudicialPeriod        => "within_judicial_period"
  | .investigationClosed         => "investigation_closed"
  | .defendantConsentToExpansion => "defendant_consent_to_expansion"
  | .claimDivisible              => "claim_divisible"
  | .expressWaiverAtFiling       => "express_waiver_at_filing"
  | .priorM109_4IncreaseUsed     => "prior_m109_4_increase_used"

/-- Verilen HMK islem turu (`actionKind`) ve yorum (`reading`) icin yalnizca sonucu gercekten
    etkileyebilen ve henuz bilinmeyen (`.unknown` / `none`) alanlari dondurur.
    - `.filingOnly` icin `priorIslahCount` ve maddi olgu alanlari sonuca hic katilmaz (`[]`).
    - `.m107_2Quantification` icin yalniz m. 107/2 alanlari incelenir; m. 109/4'e ozgu alanlar,
      `priorIslahCount` ve `defendantConsentToExpansion` (m. 107/2 kanunen iddianin genisletilmesi
      yasagina tabi degildir) dislanir.
    - `.m109_4Increase` icin m. 109/4 alanlari incelenir; m. 107/2'ye ozgu alanlar ve
      `defendantConsentToExpansion` (7589 sonrasi bir defalik artirimda davali rizasi aranmaz)
      dislanir; `priorIslahCount` yalniz `r_sharedBudget` okumasinda sorulur. -/
def relevantMissingHmkFacts
    (reading : PartialAmendmentReading)
    (actionKind : HmkDiffActionKind)
    (priorIslahCount : Option Nat)
    (subst : HmkSubstantiveFacts) : List HmkFactField :=
  match actionKind with
  | .filingOnly => []
  | .m107_2Quantification =>
    (if subst.claimBecameDeterminable == .unknown then [.claimBecameDeterminable] else []) ++
    (if subst.withinJudicialPeriod == .unknown then [.withinJudicialPeriod] else []) ++
    (if subst.investigationClosed == .unknown then [.investigationClosed] else [])
  | .m109_4Increase =>
    (if subst.claimDivisible == .unknown then [.claimDivisible] else []) ++
    (if subst.expressWaiverAtFiling == .unknown then [.expressWaiverAtFiling] else []) ++
    (if subst.investigationClosed == .unknown then [.investigationClosed] else []) ++
    (if subst.priorM109_4IncreaseUsed == .unknown then [.priorM109_4IncreaseUsed] else []) ++
    (if reading == r_sharedBudget && priorIslahCount.isNone then [.priorIslahCount] else [])

/-- **Evrensel Etkisiz Olgu Teoremi 1 (`filingOnly` -> `priorIslahCount` tamamen etkisiz)**:
    Yalnizca dava acilisi (`.filingOnly`) degerlendirilirken onceki islah sayisi (`p1` vs `p2`,
    `none` dahil) HMK 7589 zamansal farkini ve ayrik degerlendirmeyi hicbir kosulda degistirmez. -/
theorem hmk7589_filingOnly_priorIslah_irrelevant
    (ctx : TemporalAuditContext) (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm) (actCompletedBeforeCut : TriBool)
    (p1 p2 : Option Nat) (subst : HmkSubstantiveFacts) :
    evalHmk7589Separated ctx reading filingForm .filingOnly actCompletedBeforeCut p1 subst =
    evalHmk7589Separated ctx reading filingForm .filingOnly actCompletedBeforeCut p2 subst := by
  rfl

/-- **Evrensel Etkisiz Olgu Teoremi 2 (`filingOnly` -> `HmkSubstantiveFacts` tamamen etkisiz)**:
    Yalnizca dava acilisi (`.filingOnly`) degerlendirilirken maddi olgu alani (`s1` vs `s2`)
    HMK 7589 ayrik degerlendirmesini hicbir kosulda degistirmez. -/
theorem hmk7589_filingOnly_substantiveFacts_irrelevant
    (ctx : TemporalAuditContext) (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (s1 s2 : HmkSubstantiveFacts) :
    evalHmk7589Separated ctx reading filingForm .filingOnly actCompletedBeforeCut priorIslahCount s1 =
    evalHmk7589Separated ctx reading filingForm .filingOnly actCompletedBeforeCut priorIslahCount s2 := by
  rfl

/-- **Evrensel Soru Suzgeci Teoremi (`filingOnly`)**:
    Yalnizca dava acilisi degerlendirilirken `relevantMissingHmkFacts` her zaman bos liste (`[]`)
    dondurur; `priorIslahCount = none` zorunlu soru olarak uretilmez. -/
theorem hmk7589_filingOnly_relevant_missing_facts_empty
    (reading : PartialAmendmentReading) (priorIslahCount : Option Nat)
    (subst : HmkSubstantiveFacts) :
    relevantMissingHmkFacts reading .filingOnly priorIslahCount subst = [] := rfl

/-- **Evrensel Capraz-Alan Izolasyonu 1 (`m107_2Quantification` -> m. 109/4 alanlari etkisiz)**:
    m. 107/2 talep belirlemesi degerlendirilirken yalniz m. 109/4'e ozgu alanlarin (`claimDivisible`,
    `expressWaiverAtFiling`, `priorM109_4IncreaseUsed`) degismesi sonucu hicbir kosulda degistirmez. -/
theorem hmk7589_m107_2_m109OnlyFields_irrelevant
    (ctx : TemporalAuditContext) (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (s : HmkSubstantiveFacts)
    (cd ew pm : TriBool) :
    evalHmk7589Separated ctx reading filingForm .m107_2Quantification actCompletedBeforeCut priorIslahCount
      { s with claimDivisible := cd, expressWaiverAtFiling := ew, priorM109_4IncreaseUsed := pm } =
    evalHmk7589Separated ctx reading filingForm .m107_2Quantification actCompletedBeforeCut priorIslahCount s := by
  rfl

/-- **Evrensel Capraz-Alan Izolasyonu 2 (`m109_4Increase` -> m. 107/2 alanlari etkisiz)**:
    m. 109/4 talep artirimi degerlendirilirken yalniz m. 107/2'ye ozgu alanlarin
    (`claimBecameDeterminable`, `withinJudicialPeriod`) degismesi sonucu hicbir kosulda degistirmez. -/
theorem hmk7589_m109_4_m107OnlyFields_irrelevant
    (ctx : TemporalAuditContext) (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm) (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat) (s : HmkSubstantiveFacts)
    (cbd wjp : TriBool) :
    evalHmk7589Separated ctx reading filingForm .m109_4Increase actCompletedBeforeCut priorIslahCount
      { s with claimBecameDeterminable := cbd, withinJudicialPeriod := wjp } =
    evalHmk7589Separated ctx reading filingForm .m109_4Increase actCompletedBeforeCut priorIslahCount s := by
  rfl

/-- **Evrensel Etkisiz Olgu Teoremi 3 (`defendantConsentToExpansion` Tum HMK Islem Turlerinde Etkisizdir)**:
    HMK m. 107/2 belirlemesi ve 7589 sonrasi m. 109/4 bir defalik talep artirimi iddianin
    genisletilmesi yasagina tabi olmadigindan `defendantConsentToExpansion` degeri tum islem
    turlerinde (`filingOnly`, `m107_2Quantification`, `m109_4Increase`) sonucu degistirmez. -/
theorem hmk7589_defendantConsent_irrelevant
    (ctx : TemporalAuditContext) (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm) (actionKind : HmkDiffActionKind)
    (actCompletedBeforeCut : TriBool) (priorIslahCount : Option Nat)
    (s : HmkSubstantiveFacts) (dc : TriBool) :
    evalHmk7589Separated ctx reading filingForm actionKind actCompletedBeforeCut priorIslahCount
      { s with defendantConsentToExpansion := dc } =
    evalHmk7589Separated ctx reading filingForm actionKind actCompletedBeforeCut priorIslahCount s := by
  cases actionKind <;> rfl

/-- **Evrensel Etkisiz Olgu Teoremi 4 (`r_separateRights` Okumasinda `priorIslahCount` m. 109/4 Icin Etkisizdir)**:
    Ayrık haklar okumasinda (`r_separateRights`) m. 109/4 talep artirimi islah hakkini tuketmez;
    `priorIslahCount` (`p1` vs `p2`, `none` dahil) sonucu degistirmez. -/
theorem hmk7589_m109_4_separateRights_priorIslah_irrelevant
    (ctx : TemporalAuditContext) (filingForm : ActionFilingForm)
    (actCompletedBeforeCut : TriBool) (p1 p2 : Option Nat)
    (s : HmkSubstantiveFacts) :
    evalHmk7589Separated ctx r_separateRights filingForm .m109_4Increase actCompletedBeforeCut p1 s =
    evalHmk7589Separated ctx r_separateRights filingForm .m109_4Increase actCompletedBeforeCut p2 s := by
  rfl

/-- **Tanik: `filingOnly` Icin `filingDate` Sonucu Belirlerken `priorIslahCount` Etkisizdir**:
    `priorIslahCount = none` ve tum maddi alanlar `.unknown` iken dahi:
    (1) `relevantMissingHmkFacts` bos (`[]`) doner (`priorIslahCount` sorulmaz);
    (2) `filingDate` `2026-07-30` (esik oncesi) ile `2026-07-31` (esik gunu) arasinda
        `normApplicability` ve `legacyM107Applicable` degerlerini tersine cevirir (`true` -> `false`). -/
theorem witness_hmk7589_filingDate_relevant_while_priorIslah_irrelevant :
    let allUnknown : HmkSubstantiveFacts := {
      claimBecameDeterminable := .unknown
      withinJudicialPeriod := .unknown
      investigationClosed := .unknown
      defendantConsentToExpansion := .unknown
      claimDivisible := .unknown
      expressWaiverAtFiling := .unknown
      priorM109_4IncreaseUsed := .unknown
    }
    let ctxPre : TemporalAuditContext := {
      eventOrFilingDate := ⟨2026, 7, 30⟩
      actOrDecisionDate := ⟨2026, 9, 1⟩
      knowledgeDate := none
      evaluationDate := ⟨2026, 10, 1⟩
      recordingDate := ⟨2026, 10, 1⟩
    }
    let ctxPost : TemporalAuditContext := { ctxPre with eventOrFilingDate := ⟨2026, 7, 31⟩ }
    relevantMissingHmkFacts r_separateRights .filingOnly none allUnknown = [] ∧
    (evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .filingOnly .no none allUnknown).map
      (·.legacyM107Applicable) = some true ∧
    (evalHmk7589Separated ctxPost r_separateRights .unquantifiedM107 .filingOnly .no none allUnknown).map
      (·.legacyM107Applicable) = some false ∧
    evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .filingOnly .no none allUnknown =
    evalHmk7589Separated ctxPre r_separateRights .unquantifiedM107 .filingOnly .no (some 5) allUnknown := by
  decide

/-- Maddi olgular verilmezse m. 109/4 ve m. 107/2 degerlendirmesi `.sat` uretmez. -/
theorem hmk7589_omitted_facts_never_sat :
    (evalHmkTemporalDiff r_separateRights .partialM109 .m109_4Increase
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .no (some 0)).map
        (fun r => r.applicableOutcome.verdictStatus) = some .undet ∧
    (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .m107_2Quantification
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .no (some 0)).map
        (fun r => r.applicableOutcome.verdictStatus) = some .undet := by
  decide

end TrLaw.TemporalDiff

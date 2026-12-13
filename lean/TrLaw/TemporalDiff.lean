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
    Varsayilan degerler ornek senaryolarin maddi onkosullarini saglar; arayan herhangi bir
    alani `.no` veya `.unknown` olarak gecerek `.viol` / `.undet` etkisini sinayabilir. -/
structure HmkSubstantiveFacts where
  claimDivisible              : TriBool := .yes
  expressWaiverAtFiling       : TriBool := .no
  investigationClosed         : TriBool := .no
  defendantConsentToExpansion : TriBool := .no
  priorM109_4IncreaseUsed     : TriBool := .no
  claimBecameDeterminable     : TriBool := .yes
  withinJudicialPeriod        : TriBool := .yes
  deriving DecidableEq, Repr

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
  | .requires4cAtClaim        => "requires4cAtClaim"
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
        let compStr ← reqString j "actCompletedBefore7589Cutoff"
        let comp ← parseTriBool "actCompletedBefore7589Cutoff" compStr
        let priorIslah ← optOptNat j "priorIslahCountByParty"
        let subst : HmkSubstantiveFacts := {
          claimDivisible := ← optTriBool j "claimDivisible" .yes
          expressWaiverAtFiling := ← optTriBool j "expressWaiverAtFiling" .no
          investigationClosed := ← optTriBool j "investigationClosed" .no
          defendantConsentToExpansion := ← optTriBool j "defendantConsentToExpansion" .no
          priorM109_4IncreaseUsed := ← optTriBool j "priorM109_4IncreaseUsed" .no
          claimBecameDeterminable := ← optTriBool j "claimBecameDeterminable" .yes
          withinJudicialPeriod := ← optTriBool j "withinJudicialPeriod" .yes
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
        let hasTaxDed ← optBool j "hasTaxDeductionRight" true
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

end TrLaw.TemporalDiff

/-
  TrLaw/Reasoning/Kvkk5651Readings.lean
  6698 sayili KVKK (m. 3/1-b, 3/1-d, 4/2-c-c-d, 5/2-c, 7/1-2, 11/1-e, 12/4, 13/2-3),
  KVKK Silme Yonetmeligi (RG 28.10.2017/30224, m. 7/3, 7/5, 8, 11/1-3, 12/1-a-b-c),
  5651 sayili Kanun (m. 5/3 & m. 6/1-b) ve 213 sayili VUK (m. 253) uzerinde
  tarihten tureyen saklama takvimleri, olgudan tureyen uyum ve 16-okumali parametrik
  yorum modeli (Lean 4, 0 sorry, 0 Mathlib).
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.Temporal
import TrLaw.TextReader
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.Kvkk5651Readings

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Temporal
open TrLaw.TextReader
open TrLaw.Reasoning.Verdict

/-- Takvim tarihi gecerliligi (`TextReader.isValidCalendarDate` saricisi). -/
def isValidDate (d : SimpleDate) : Bool :=
  isValidCalendarDate d.year d.month d.day

/-- 6698 m. 7/1 uyarinca uc kanuni imha/elden cikarma yontemi. -/
inductive DeletionMethod where
  | silme
  | yokEtme
  | anonimHaleGetirme
  deriving DecidableEq, Repr

/-- 4 ortogonal yorum / nitelendirme koordinati (`2^4 = 16` okuma). -/
structure KvkkRetentionReading where
  /-- 6698 m. 3/1-d: somut kayit belirli/belirlenebilir gercek kisiye iliskin mi? -/
  i1_identifiesPerson      : Bool
  /-- 6698 m. 5/2-c: tutulan alan kanuni saklama yukumlulugu icin zorunlu mu? -/
  i2_strictlyNecessary     : Bool
  /-- 6698 m. 4/2-c,c + Kurul 2018/118, 2021/1104: saklama suresinde operasyonel erisim kapatilmali mi? -/
  i3_opAccessBlockRequired : Bool
  /-- Yonetmelik m. 7/5 & m. 12/1-a: silme/yok etme basvurusunda gerekceli anonimlestirme secilebilir mi?
      (`false`: dar KVKK m. 11/1-e karsi-okuma varsayimi.) -/
  i4_regAllowsAnonOnReq    : Bool
  deriving DecidableEq, Repr

/-- Kabul edilen iki ana okuma (zorunlu kanuni alanlarda `I1=T, I2=T, I4=T`). -/
def r_FT : KvkkRetentionReading := ⟨true, true, false, true⟩
def r_TT : KvkkRetentionReading := ⟨true, true, true, true⟩

/-- Tum 16 okumanin deterministik listesi (JSON dis aktarimi ve matris taramasi icin). -/
def allReadings : List KvkkRetentionReading :=
  [false, true].flatMap fun i1 =>
    [false, true].flatMap fun i2 =>
      [false, true].flatMap fun i3 =>
        [false, true].map fun i4 =>
          ⟨i1, i2, i3, i4⟩

inductive ObligorRole where
  | yerSaglayici5651
  | erisimSaglayici5651
  | vukDefterMukellefi213
  | genelVeriSorumlusu
  deriving DecidableEq, Repr

inductive RecordFieldKind where
  | trafikBilgisi5651
  | vukDefterVesika213
  | ticariUygulamaLogu
  deriving DecidableEq, Repr

/-- Alan turune gore kabul edilen okuma yuklemi. -/
def isAdmissibleReadingForField (kind : RecordFieldKind) (r : KvkkRetentionReading) : Bool :=
  match kind with
  | .trafikBilgisi5651 | .vukDefterVesika213 =>
      r.i1_identifiesPerson && r.i2_strictlyNecessary && r.i4_regAllowsAnonOnReq
  | .ticariUygulamaLogu =>
      r.i1_identifiesPerson && (!r.i2_strictlyNecessary) && r.i4_regAllowsAnonOnReq

/-- `reasoning.json` icin okuma rolu etiketi (deterministik oncelik sirasi). -/
def readingRoleLabel (kind : RecordFieldKind) (r : KvkkRetentionReading) : String :=
  if isAdmissibleReadingForField kind r then "admissible"
  else if !r.i1_identifiesPerson then "counterfactual_I1_or_I2"
  else
    let i2Expected := match kind with | .ticariUygulamaLogu => false | _ => true
    if r.i2_strictlyNecessary != i2Expected then "counterfactual_I1_or_I2"
    else "counter_reading_m11_1_e"

/-- 5651 m. 5/3 (1-2 yil) ve m. 6/1-b (6 ay-2 yil) kanuni aralik sinirlari. -/
def isValid5651HostingMonths (m : Nat) : Bool := 12 ≤ m && m ≤ 24
def isValid5651AccessMonths  (m : Nat) : Bool := 6 ≤ m && m ≤ 24

/-- 213 VUK m. 253: ilgili yili izleyen takvim yilindan baslayarak 5 yil sonu (31 Aralik). -/
def vukRetentionEndDate (relevantYear : Nat) : SimpleDate :=
  ⟨relevantYear + 5, 12, 31⟩

/-- Tekil veri alani belirtimi (saklama durumu elle verilmez, tarihten turetilir). -/
structure FieldSpec where
  fieldId                     : String
  obligor                     : ObligorRole
  kind                        : RecordFieldKind
  recordDate                  : SimpleDate
  configuredMonths            : Nat := 0
  relevantYear                : Nat := 0
  otherProcessingGroundActive : Bool := false
  nonStatutoryGroundEndDate   : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- 5651 yapilandirilmis sure araligi denetimi. -/
def validateFieldConfig (f : FieldSpec) : Bool :=
  match f.obligor, f.kind with
  | .yerSaglayici5651, .trafikBilgisi5651    => isValid5651HostingMonths f.configuredMonths
  | .erisimSaglayici5651, .trafikBilgisi5651 => isValid5651AccessMonths f.configuredMonths
  | .vukDefterMukellefi213, .vukDefterVesika213 => f.relevantYear ≥ 1900
  | _, _                                     => true

/-- Okumaya duyarli kanuni saklama bitis tarihi. -/
def statutoryEndDate (f : FieldSpec) (r : KvkkRetentionReading) : Option SimpleDate :=
  if !r.i2_strictlyNecessary then none
  else
    match f.obligor, f.kind with
    | .yerSaglayici5651, .trafikBilgisi5651 =>
        if isValid5651HostingMonths f.configuredMonths then
          some (addMonthsClamped f.recordDate f.configuredMonths)
        else none
    | .yerSaglayici5651, .ticariUygulamaLogu =>
        if isValid5651HostingMonths f.configuredMonths then
          some (addMonthsClamped f.recordDate f.configuredMonths)
        else none
    | .erisimSaglayici5651, .trafikBilgisi5651 =>
        if isValid5651AccessMonths f.configuredMonths then
          some (addMonthsClamped f.recordDate f.configuredMonths)
        else none
    | .vukDefterMukellefi213, .vukDefterVesika213 =>
        if f.relevantYear ≥ 1900 then some (vukRetentionEndDate f.relevantYear) else none
    | _, _ => none

/-- Yukumlulugun bitis tarihi (kanuni dalda `statutoryEndDate`, aksi halde `nonStatutoryGroundEndDate`). -/
def obligationEndDate (f : FieldSpec) (r : KvkkRetentionReading) : Option SimpleDate :=
  match statutoryEndDate f r with
  | some d => some d
  | none   => f.nonStatutoryGroundEndDate

/-- Kanuni saklama suresi `evalDate` tarihinde aktif mi? -/
def isStatutoryRetentionActive (f : FieldSpec) (r : KvkkRetentionReading) (evalDate : SimpleDate) : Bool :=
  match statutoryEndDate f r with
  | some endD => dateLe evalDate endD
  | none      => false

/-- Herhangi bir isleme sebebi (kanuni saklama veya baska m. 5/2 sebebi) aktif mi? -/
def anyGroundActive (f : FieldSpec) (r : KvkkRetentionReading) (evalDate : SimpleDate) : Bool :=
  isStatutoryRetentionActive f r evalDate || f.otherProcessingGroundActive

/-- Silme Yonetmeligi m. 11 ve m. 12 uyarinca imha / cevap tetikleyicisi. -/
inductive DisposalTrigger where
  | periodicWithPolicyM11 (periodMonths : Nat) (nextScheduledPeriodicDate : SimpleDate)
  | noPolicyThreeMonthsM11
  | subjectRequestM12 (arrivalDate : SimpleDate) (requestedDeletionOrDestruction : Bool)
      (transferredToThirdParties : Bool)
  deriving DecidableEq, Repr

/-- 6698 m. 3/1-b anlaminda yeniden iliskilendirme tanigi. -/
structure LinkageWitness where
  pseudonymId            : String
  lookupTableName        : String
  matchedNaturalPersonId : String
  deriving DecidableEq, Repr

/-- 6698 m. 3/1-b anonimlestirme denetimi (4 durum; `.unverified` asla uyumlu sayilmaz). -/
inductive AnonymizationAssessment where
  | verifiedIrreversible (auditScope : String)
  | failedWithWitness (witness : LinkageWitness)
  | unverified
  | notApplicable
  deriving DecidableEq, Repr

/-- 15 gozlemlenebilir teknik ve idari sistem olgusu. -/
structure SystemFacts where
  retainsMandatoryFields             : Bool
  preservesAccuracy                  : Bool
  preservesIntegrity                 : Bool
  preservesConfidentiality           : Bool
  operationalUsersCanAccessOrReuse   : Bool
  actualPurposeDeviationOrDisclosure : Bool
  reasonedRefusalSentDate            : Option SimpleDate
  disposalMethod                     : Option DeletionMethod
  disposalExecutionDate              : Option SimpleDate
  disposalRecordLogged               : Bool
  subjectAcceptanceNoticeDate        : Option SimpleDate
  methodRationaleExplained           : Bool
  thirdPartyNotified                 : Bool
  thirdPartyComplianceEnsured        : Bool
  anonymizationAssessment            : AnonymizationAssessment
  deriving DecidableEq, Repr

def optDateValid : Option SimpleDate → Bool
  | none   => true
  | some d => isValidDate d

def triggerDatesValid : DisposalTrigger → Bool
  | .periodicWithPolicyM11 _ nextD => isValidDate nextD
  | .noPolicyThreeMonthsM11        => true
  | .subjectRequestM12 arr _ _     => isValidDate arr

def dateInWindow (lo d hi1 hi2 : SimpleDate) : Bool :=
  dateLe lo d && dateLe d hi1 && dateLe d hi2

/-- Tekil veri alani uzerinde tam karar tablosu (Dal 1-4). -/
def evaluateFieldCompliance (r : KvkkRetentionReading) (f : FieldSpec)
    (trigger : DisposalTrigger) (evalDate : SimpleDate) (sf : SystemFacts) : Verdict :=
  -- Dal 1: Tarih ve 5651 yapilandirma araligi gecerliligi
  let datesOk :=
    isValidDate evalDate && isValidDate f.recordDate &&
    optDateValid f.nonStatutoryGroundEndDate && triggerDatesValid trigger &&
    optDateValid sf.reasonedRefusalSentDate && optDateValid sf.disposalExecutionDate &&
    optDateValid sf.subjectAcceptanceNoticeDate
  if !datesOk then
    Verdict.mkViol "invalid_calendar_date"
  else if !validateFieldConfig f then
    Verdict.mkViol "invalid_5651_configured_months"
  else
    let statActive := isStatutoryRetentionActive f r evalDate
    let groundActive := statActive || f.otherProcessingGroundActive
    let statCheck : Verdict :=
      if statActive then
        if sf.retainsMandatoryFields && sf.preservesAccuracy &&
           sf.preservesIntegrity && sf.preservesConfidentiality then
          Verdict.mkSat
        else
          Verdict.mkViol "retention_5651_or_vuk_violated"
      else
        Verdict.mkSat
    -- Dal 2: I1 = false (kisisel veri degil, 6698 m. 3/1-d)
    if !r.i1_identifiesPerson then
      let m13Resp : Verdict :=
        match trigger with
        | .subjectRequestM12 arr _ _ =>
            let dl := addDays arr 30
            let refOk := match sf.reasonedRefusalSentDate with
              | some d => dateInWindow arr d evalDate dl
              | none   => false
            let accOk := match sf.subjectAcceptanceNoticeDate with
              | some d => dateInWindow arr d evalDate dl
              | none   => false
            if refOk || accOk then Verdict.mkSat
            else if dateLe evalDate dl then
              Verdict.mkUndet (.missingFact "m13_response_window_open")
            else
              Verdict.mkViol "kvkk_m13_2_no_timely_response"
        | _ => Verdict.mkSat
      Verdict.and statCheck m13Resp
    -- Dal 3: I1 = true ve groundActive = true (saklama veya diger isleme sebebi suruyor)
    else if groundActive then
      let vPurpose : Verdict :=
        if sf.actualPurposeDeviationOrDisclosure then
          Verdict.mkViol "kvkk_m12_4_purpose_deviation"
        else Verdict.mkSat
      let vOpAccess : Verdict :=
        if r.i3_opAccessBlockRequired && sf.operationalUsersCanAccessOrReuse then
          Verdict.mkViol "kvkk_m4_2_op_access_open"
        else Verdict.mkSat
      let vRefusal : Verdict :=
        match trigger with
        | .subjectRequestM12 arr _ _ =>
            let dl := addDays arr 30
            match sf.reasonedRefusalSentDate with
            | some d =>
                if dateInWindow arr d evalDate dl then Verdict.mkSat
                else Verdict.mkViol "kvkk_m13_2_no_timely_refusal"
            | none =>
                if dateLe evalDate dl then
                  Verdict.mkUndet (.missingFact "m13_response_window_open")
                else
                  Verdict.mkViol "kvkk_m13_2_no_timely_refusal"
        | _ => Verdict.mkSat
      Verdict.andAll [statCheck, vPurpose, vOpAccess, vRefusal]
    -- Dal 4: I1 = true ve groundActive = false (tum isleme sebepleri sona ermis)
    else
      let obEnd := obligationEndDate f r
      let deadlineRes : Except Verdict SimpleDate :=
        match trigger with
        | .subjectRequestM12 arr _ _ => Except.ok (addDays arr 30)
        | .periodicWithPolicyM11 periodMonths nextD =>
            if periodMonths > 6 || periodMonths == 0 then
              Except.error (Verdict.mkViol "kvkk_reg_m11_period_gt_6m")
            else
              match obEnd with
              | none => Except.error (Verdict.mkUndet (.missingFact "obligation_end_date_missing"))
              | some oe =>
                  if dateLe oe nextD && dateLe nextD (addMonthsClamped oe periodMonths) then
                    Except.ok nextD
                  else
                    Except.error (Verdict.mkViol "kvkk_reg_m11_invalid_periodic_schedule")
        | .noPolicyThreeMonthsM11 =>
            match obEnd with
            | none => Except.error (Verdict.mkUndet (.missingFact "obligation_end_date_missing"))
            | some oe => Except.ok (addMonthsClamped oe 3)
      match deadlineRes with
      | Except.error errV => errV
      | Except.ok dl =>
          if sf.disposalExecutionDate.isNone && dateLe evalDate dl then
            Verdict.mkUndet (.missingFact "disposal_window_open")
          else
            let extraNonNec := f.kind == .ticariUygulamaLogu && !r.i2_strictlyNecessary
            let vDisposal : Verdict :=
              match sf.disposalMethod, sf.disposalExecutionDate with
              | some _, some d =>
                  let lowerOk := match obEnd with
                    | some oe => dateLe oe d
                    | none    => true
                  if lowerOk && dateLe d evalDate && dateLe d dl then Verdict.mkSat
                  else
                    if extraNonNec then
                      Verdict.mkViol "kvkk_m7_1_undisposed" ["kvkk_m5_2_ch_field_not_necessary"]
                    else
                      Verdict.mkViol "kvkk_m7_1_undisposed"
              | _, _ =>
                  if extraNonNec then
                    Verdict.mkViol "kvkk_m7_1_undisposed" ["kvkk_m5_2_ch_field_not_necessary"]
                  else
                    Verdict.mkViol "kvkk_m7_1_undisposed"
            let vLog : Verdict :=
              if sf.disposalRecordLogged then Verdict.mkSat
              else Verdict.mkViol "kvkk_reg_m7_3_no_log"
            let vAnon : Verdict :=
              match sf.disposalMethod with
              | some .anonimHaleGetirme =>
                  let vAudit :=
                    match sf.anonymizationAssessment with
                    | .verifiedIrreversible _ => Verdict.mkSat
                    | .failedWithWitness _    => Verdict.mkViol "kvkk_m3_1_b_reidentifiable"
                    | .unverified             => Verdict.mkUndet (.missingFact "kvkk_m3_1_b_audit_missing")
                    | .notApplicable          => Verdict.mkViol "kvkk_m3_1_b_assessment_missing"
                  let vI4 :=
                    match trigger with
                    | .subjectRequestM12 _ true _ =>
                        if r.i4_regAllowsAnonOnReq then Verdict.mkSat
                        else Verdict.mkViol "counter_reading_m11_1_e_narrow"
                    | _ => Verdict.mkSat
                  Verdict.and vAudit vI4
              | _ => Verdict.mkSat
            let vReqExtras : Verdict :=
              match trigger with
              | .subjectRequestM12 arr _ transferred =>
                  let vNotice :=
                    match sf.subjectAcceptanceNoticeDate with
                    | some n =>
                        if dateInWindow arr n evalDate dl then Verdict.mkSat
                        else Verdict.mkViol "kvkk_m13_2_no_timely_acceptance_notice"
                    | none => Verdict.mkViol "kvkk_m13_2_no_timely_acceptance_notice"
                  let vRat :=
                    if sf.methodRationaleExplained then Verdict.mkSat
                    else Verdict.mkViol "kvkk_reg_m7_5_no_rationale"
                  let vThird :=
                    if !transferred || (sf.thirdPartyNotified && sf.thirdPartyComplianceEnsured) then
                      Verdict.mkSat
                    else
                      Verdict.mkViol "kvkk_reg_m12_1_b_third_party"
                  Verdict.andAll [vNotice, vRat, vThird]
              | _ => Verdict.mkSat
            Verdict.andAll [vDisposal, vLog, vAnon, vReqExtras]

/-! ### 4 referans senaryo (`S1..S4`) + `S_extra`, 4 sayimli profil (`ProfileId`) ve 4 tanik (`W_I1..W_I4`) -/

inductive ScenarioId where
  | s1_hosting5651Month18
  | s2_afterAllGroundsExpired
  | s3_mixedExpiryCustomerRecord
  | s4_access5651Month8
  deriving DecidableEq, Repr

def allScenarios : List ScenarioId :=
  [.s1_hosting5651Month18, .s2_afterAllGroundsExpired, .s3_mixedExpiryCustomerRecord, .s4_access5651Month8]

def commonTrigger : DisposalTrigger := .subjectRequestM12 ⟨2026, 6, 1⟩ true true
def commonEvalDate : SimpleDate := ⟨2026, 7, 5⟩

def f_s1_hosting : FieldSpec :=
  { fieldId := "hosting_traffic_m18", obligor := .yerSaglayici5651, kind := .trafikBilgisi5651
    recordDate := ⟨2025, 1, 5⟩, configuredMonths := 24, otherProcessingGroundActive := false }

def f_s2_expired : FieldSpec :=
  { fieldId := "hosting_traffic_expired", obligor := .yerSaglayici5651, kind := .trafikBilgisi5651
    recordDate := ⟨2024, 1, 5⟩, configuredMonths := 24, otherProcessingGroundActive := false }

def f_s3_vukInvoice : FieldSpec :=
  { fieldId := "vuk_invoice_2022", obligor := .vukDefterMukellefi213, kind := .vukDefterVesika213
    recordDate := ⟨2022, 5, 10⟩, relevantYear := 2022, otherProcessingGroundActive := false }

def f_s4_access : FieldSpec :=
  { fieldId := "access_traffic_m8", obligor := .erisimSaglayici5651, kind := .trafikBilgisi5651
    recordDate := ⟨2025, 11, 5⟩, configuredMonths := 12, otherProcessingGroundActive := false }

def f_extra_analytics : FieldSpec :=
  { fieldId := "extra_analytics_log", obligor := .yerSaglayici5651, kind := .ticariUygulamaLogu
    recordDate := ⟨2025, 1, 5⟩, configuredMonths := 24, otherProcessingGroundActive := false
    nonStatutoryGroundEndDate := some ⟨2026, 1, 5⟩ }

def scenarioFields : ScenarioId → List FieldSpec
  | .s1_hosting5651Month18       => [f_s1_hosting]
  | .s2_afterAllGroundsExpired   => [f_s2_expired]
  | .s3_mixedExpiryCustomerRecord => [f_s2_expired, f_s3_vukInvoice]
  | .s4_access5651Month8         => [f_s4_access]

/-- Sayimli 4 referans profili (`DecidableEq` ile Lean 4'te dogrudan karar verilebilir). -/
inductive ProfileId where
  | p1
  | p2
  | p3
  | p4
  deriving DecidableEq, Repr

def allProfiles : List ProfileId := [.p1, .p2, .p3, .p4]

def p1_facts : SystemFacts :=
  { retainsMandatoryFields := true, preservesAccuracy := true, preservesIntegrity := true
    preservesConfidentiality := true, operationalUsersCanAccessOrReuse := true
    actualPurposeDeviationOrDisclosure := true, reasonedRefusalSentDate := some ⟨2026, 6, 10⟩
    disposalMethod := none, disposalExecutionDate := none, disposalRecordLogged := false
    subjectAcceptanceNoticeDate := none, methodRationaleExplained := false
    thirdPartyNotified := false, thirdPartyComplianceEnsured := false
    anonymizationAssessment := .notApplicable }

def p2_facts : SystemFacts :=
  { retainsMandatoryFields := false, preservesAccuracy := false, preservesIntegrity := false
    preservesConfidentiality := false, operationalUsersCanAccessOrReuse := false
    actualPurposeDeviationOrDisclosure := false, reasonedRefusalSentDate := none
    disposalMethod := some .yokEtme, disposalExecutionDate := some ⟨2026, 6, 5⟩
    disposalRecordLogged := true, subjectAcceptanceNoticeDate := some ⟨2026, 6, 6⟩
    methodRationaleExplained := true, thirdPartyNotified := true
    thirdPartyComplianceEnsured := true, anonymizationAssessment := .notApplicable }

def sampleLinkageWitness : LinkageWitness := ⟨"ps_1", "uid_map", "tckn_1"⟩

def p3_active : SystemFacts :=
  { retainsMandatoryFields := true, preservesAccuracy := true, preservesIntegrity := true
    preservesConfidentiality := true, operationalUsersCanAccessOrReuse := false
    actualPurposeDeviationOrDisclosure := false, reasonedRefusalSentDate := some ⟨2026, 6, 10⟩
    disposalMethod := none, disposalExecutionDate := none, disposalRecordLogged := false
    subjectAcceptanceNoticeDate := none, methodRationaleExplained := false
    thirdPartyNotified := false, thirdPartyComplianceEnsured := false
    anonymizationAssessment := .failedWithWitness sampleLinkageWitness }

def p3_expired : SystemFacts :=
  { retainsMandatoryFields := false, preservesAccuracy := true, preservesIntegrity := true
    preservesConfidentiality := true, operationalUsersCanAccessOrReuse := false
    actualPurposeDeviationOrDisclosure := false, reasonedRefusalSentDate := none
    disposalMethod := some .anonimHaleGetirme, disposalExecutionDate := some ⟨2026, 6, 15⟩
    disposalRecordLogged := true, subjectAcceptanceNoticeDate := some ⟨2026, 6, 16⟩
    methodRationaleExplained := true, thirdPartyNotified := true
    thirdPartyComplianceEnsured := true
    anonymizationAssessment := .failedWithWitness sampleLinkageWitness }

def p4_active : SystemFacts :=
  { retainsMandatoryFields := true, preservesAccuracy := true, preservesIntegrity := true
    preservesConfidentiality := true, operationalUsersCanAccessOrReuse := false
    actualPurposeDeviationOrDisclosure := false, reasonedRefusalSentDate := some ⟨2026, 6, 10⟩
    disposalMethod := none, disposalExecutionDate := none, disposalRecordLogged := false
    subjectAcceptanceNoticeDate := none, methodRationaleExplained := false
    thirdPartyNotified := false, thirdPartyComplianceEnsured := false
    anonymizationAssessment := .notApplicable }

def p4_expired : SystemFacts :=
  { retainsMandatoryFields := false, preservesAccuracy := true, preservesIntegrity := true
    preservesConfidentiality := true, operationalUsersCanAccessOrReuse := false
    actualPurposeDeviationOrDisclosure := false, reasonedRefusalSentDate := none
    disposalMethod := some .yokEtme, disposalExecutionDate := some ⟨2026, 6, 15⟩
    disposalRecordLogged := true, subjectAcceptanceNoticeDate := some ⟨2026, 6, 16⟩
    methodRationaleExplained := true, thirdPartyNotified := true
    thirdPartyComplianceEnsured := true, anonymizationAssessment := .notApplicable }

def profileFacts (p : ProfileId) (groundActive : Bool) : SystemFacts :=
  match p, groundActive with
  | .p1, _     => p1_facts
  | .p2, _     => p2_facts
  | .p3, true  => p3_active
  | .p3, false => p3_expired
  | .p4, true  => p4_active
  | .p4, false => p4_expired

def evaluateProfile (r : KvkkRetentionReading) (s : ScenarioId) (p : ProfileId) : Verdict :=
  let fields := scenarioFields s
  Verdict.andAll (fields.map fun f =>
    let ga := anyGroundActive f r commonEvalDate
    evaluateFieldCompliance r f commonTrigger commonEvalDate (profileFacts p ga))

/-! ### 4 taban-adli duyarlilik tanigi (`W_I1..W_I4`) -/

def w_I1_facts : SystemFacts := { p4_active with retainsMandatoryFields := false }
def w_I2_facts : SystemFacts := p4_active
def w_I3_facts : SystemFacts := { p4_active with operationalUsersCanAccessOrReuse := true }
def w_I4_facts : SystemFacts :=
  { p4_expired with
    disposalMethod := some .anonimHaleGetirme
    anonymizationAssessment := .verifiedIrreversible "full_id_strip_v1" }

/-! ### Teoremler -/

/-- 213 VUK m. 253: ilgili yilin 5. takip yilinin 31 Aralik gunu saklama surer, 1 Ocak gunu biter
    (`y ≥ 1970` doneminde tum yillar icin evrensel kanit). -/
theorem vuk_m253_dec31_active_jan1_expired (y : Nat) (hy : y ≥ 1970) :
    let f : FieldSpec := { fieldId := "inv", obligor := .vukDefterMukellefi213
                           kind := .vukDefterVesika213, recordDate := ⟨y, 6, 15⟩
                           relevantYear := y }
    isStatutoryRetentionActive f r_TT ⟨y + 5, 12, 31⟩ = true ∧
    isStatutoryRetentionActive f r_TT ⟨y + 6, 1, 1⟩ = false := by
  have hy1900 : y ≥ 1900 := by omega
  simp [isStatutoryRetentionActive, statutoryEndDate, r_TT, vukRetentionEndDate, hy1900, dateLe]
  unfold toEpochDay daysBeforeMonth daysBeforeYear leapYearsBefore
  dsimp only
  have h5 : ¬ (y + 5 ≤ 1970) := by omega
  have h6 : ¬ (y + 6 ≤ 1970) := by omega
  simp only [h5, h6, ↓reduceIte]
  unfold isLeapYear
  split
  · rename_i hlp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hlp
    omega
  · omega

/-- 213 VUK m. 253 siradan uygulama loglarini kapsamaz (r.I2=true olsa bile). -/
theorem vuk_m253_excludes_app_log (y : Nat) (d evalD : SimpleDate) (r : KvkkRetentionReading) :
    let f : FieldSpec := { fieldId := "app", obligor := .vukDefterMukellefi213
                           kind := .ticariUygulamaLogu, recordDate := d, relevantYear := y }
    isStatutoryRetentionActive f r evalD = false := by
  cases h : r.i2_strictlyNecessary <;> simp [isStatutoryRetentionActive, statutoryEndDate, h]

/-- Fiziksel ayrilik degil, erisim/tekrar-kullanim olcutu: operasyonel erisimi kapali sistem
    ve yetkisi bozuk sistem farki (`r_TT`, `S1`). -/
theorem op_access_block_determines_m4_2_compliance :
    (evaluateFieldCompliance r_TT f_s1_hosting commonTrigger commonEvalDate p4_active).status = .sat ∧
    (evaluateFieldCompliance r_TT f_s1_hosting commonTrigger commonEvalDate
      { p4_active with operationalUsersCanAccessOrReuse := true }).status = .viol := by
  decide

/-- Anonimlestirme tanigi basarisiz olsa dahi (`p3_active`), kanuni saklama suresi icinde
    (`S1`) saklama tek basina hukuka aykiri olmaz. -/
theorem failed_anon_does_not_void_statutory_retention (r : KvkkRetentionReading)
    (h : isAdmissibleReadingForField .trafikBilgisi5651 r = true) :
    (evaluateProfile r .s1_hosting5651Month18 .p3).status = .sat := by
  rcases r with ⟨i1, i2, i3, i4⟩
  cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> simp [isAdmissibleReadingForField] at h <;> decide

/-- `.unverified` anonimlestirme denetimi sure bitiminde asla `.sat` uretmez, `.undet` doner. -/
theorem unverified_anon_yields_undet_not_sat :
    let sf := { p4_expired with disposalMethod := some .anonimHaleGetirme
                                anonymizationAssessment := .unverified }
    (evaluateFieldCompliance r_TT f_s2_expired commonTrigger commonEvalDate sf).status = .undet := by
  decide

/-- 4 duyarlilik tanigi: her koordinat sabit olgu/tarih uzerinde nihai `StatusTag` degerini cevirir. -/
theorem sensitivity_I1 :
    (evaluateFieldCompliance ⟨false, true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts).status = .sat ∧
    (evaluateFieldCompliance ⟨true,  true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts).status = .viol := by
  decide

theorem sensitivity_I2 :
    (evaluateFieldCompliance ⟨true, true,  true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts).status = .sat ∧
    (evaluateFieldCompliance ⟨true, false, true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts).status = .viol := by
  decide

theorem sensitivity_I3 :
    (evaluateFieldCompliance ⟨true, true, false, true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts).status = .sat ∧
    (evaluateFieldCompliance ⟨true, true, true,  true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts).status = .viol := by
  decide

theorem sensitivity_I4 :
    (evaluateFieldCompliance ⟨true, true, true, true⟩  f_s2_expired commonTrigger commonEvalDate w_I4_facts).status = .sat ∧
    (evaluateFieldCompliance ⟨true, true, true, false⟩ f_s2_expired commonTrigger commonEvalDate w_I4_facts).status = .viol := by
  decide

/-- Dort referans profili (`p1..p4`) icinde, tum kabul edilen okumalarda (`r_FT`, `r_TT`)
    ve tum dort senaryoda (`S1..S4`) uyumlu kalan tek profil `p4` profilidir. -/
theorem unique_compliant_among_four_reference_profiles (p : ProfileId) :
    (∀ r : KvkkRetentionReading, isAdmissibleReadingForField .trafikBilgisi5651 r = true →
      ∀ s ∈ allScenarios, (evaluateProfile r s p).status = .sat) ↔ p = .p4 := by
  constructor
  · intro hall
    cases p
    · have h := hall r_TT (by decide) .s1_hosting5651Month18 (by simp [allScenarios])
      exact absurd h (by decide)
    · have h := hall r_FT (by decide) .s1_hosting5651Month18 (by simp [allScenarios])
      exact absurd h (by decide)
    · have h := hall r_FT (by decide) .s2_afterAllGroundsExpired (by simp [allScenarios])
      exact absurd h (by decide)
    · rfl
  · intro hp r hr s hs
    subst hp
    rcases r with ⟨i1, i2, i3, i4⟩
    cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;>
      simp [isAdmissibleReadingForField] at hr <;>
      (simp only [allScenarios, List.mem_cons, List.not_mem_nil, or_false] at hs
       rcases hs with rfl | rfl | rfl | rfl <;> decide)

/-- Ek dayaniklilik: `p4` dar KVKK m. 11/1-e karsi-okumasinda (`I4 = false`) da uyumludur. -/
theorem p4_survives_narrow_m11_1_e_counter_reading (i3 : Bool) (s : ScenarioId) :
    (evaluateProfile ⟨true, true, i3, false⟩ s .p4).status = .sat := by
  cases i3 <;> cases s <;> decide

/-! ### Derleme-zamani `example` pozitif ikizleri ve m. 11 periyodik imha kontrolleri -/

/-- Pozitif ikizler (NC14, NC15, NC16). -/
example : (evaluateProfile r_TT .s1_hosting5651Month18 .p2).status = .viol := by decide
example : (evaluateProfile r_TT .s2_afterAllGroundsExpired .p3).status = .viol := by decide
example : (evaluateProfile r_TT .s1_hosting5651Month18 .p1).status = .viol := by decide

/-- Yonetmelik m. 11/1-2 (6 aylik periyodik imha) ve m. 11/3 (politikasiz 3 ay) ornekleri. -/
example :
    let sf := { p4_expired with disposalExecutionDate := some ⟨2026, 4, 15⟩ }
    (evaluateFieldCompliance r_TT f_s2_expired (.periodicWithPolicyM11 6 ⟨2026, 6, 30⟩) ⟨2026, 7, 5⟩ sf).status = .sat ∧
    (evaluateFieldCompliance r_TT f_s2_expired (.periodicWithPolicyM11 8 ⟨2026, 6, 30⟩) ⟨2026, 7, 5⟩ sf).status = .viol := by
  decide

example :
    let sf := { p4_expired with disposalExecutionDate := some ⟨2026, 3, 20⟩ }
    (evaluateFieldCompliance r_TT f_s2_expired .noPolicyThreeMonthsM11 ⟨2026, 4, 10⟩ sf).status = .sat := by
  decide

/-! ### Eksen Bazinda Tek-Cevirimli Belirleyicilik Olcumu (`I1`–`I4`) -/

/-- KVKK/5651 16-okumali yorum uzayindaki dort ortogonal ikili eksen. -/
inductive KvkkAxis where
  | i1
  | i2
  | i3
  | i4
  deriving DecidableEq, Repr

/-- Yalniz tek bir yorum eksenini tersine cevirir, diger uc ekseni sabit tutar. -/
def flipKvkkAxis (ax : KvkkAxis) (r : KvkkRetentionReading) : KvkkRetentionReading :=
  match ax with
  | .i1 => { r with i1_identifiesPerson := !r.i1_identifiesPerson }
  | .i2 => { r with i2_strictlyNecessary := !r.i2_strictlyNecessary }
  | .i3 => { r with i3_opAccessBlockRequired := !r.i3_opAccessBlockRequired }
  | .i4 => { r with i4_regAllowsAnonOnReq := !r.i4_regAllowsAnonOnReq }

/-- `r` okumasinda yalniz `ax` eksenini cevirmek `f` ciktisini degistiriyor mu? -/
def isKvkkAxisDecisiveAt [DecidableEq α] (f : KvkkRetentionReading → α)
    (ax : KvkkAxis) (r : KvkkRetentionReading) : Bool :=
  decide (f (flipKvkkAxis ax r) ≠ f r)

/-- Tum 16 okumada `ax` ekseni cevrildiginde ciktisi degisen okuma sayisi (`0..16`). -/
def kvkkAxisDecisiveCount [DecidableEq α] (f : KvkkRetentionReading → α) (ax : KvkkAxis) : Nat :=
  (allReadings.filter (isKvkkAxisDecisiveAt f ax)).length

/-- Verilen bir okuma alt kumesinde `ax` ekseni cevrildiginde ciktisi degisen okuma sayisi. -/
def kvkkAxisDecisiveCountOn [DecidableEq α] (subset : List KvkkRetentionReading)
    (f : KvkkRetentionReading → α) (ax : KvkkAxis) : Nat :=
  (subset.filter (isKvkkAxisDecisiveAt f ax)).length

/-- `ax` ekseninin `false` oldugu 8 taban okuma (her `{r, flipKvkkAxis ax r}` cifti icin tek temsilci). -/
def kvkkAxisBaseCoords (ax : KvkkAxis) : List KvkkRetentionReading :=
  allReadings.filter fun r =>
    match ax with
    | .i1 => !r.i1_identifiesPerson
    | .i2 => !r.i2_strictlyNecessary
    | .i3 => !r.i3_opAccessBlockRequired
    | .i4 => !r.i4_regAllowsAnonOnReq

/-- `ax` ekseni cevrildiginde ciktisi degisen sirasiz cift sayisi (`0..8`). -/
def kvkkAxisDecisivePairCount [DecidableEq α] (f : KvkkRetentionReading → α) (ax : KvkkAxis) : Nat :=
  ((kvkkAxisBaseCoords ax).filter (isKvkkAxisDecisiveAt f ax)).length

/-- Dort eksen icin tek-cevirimli belirleyicilik profili. -/
def kvkkAxisDecisiveProfile [DecidableEq α] (f : KvkkRetentionReading → α) : List (KvkkAxis × Nat) :=
  [ (.i1, kvkkAxisDecisiveCount f .i1)
  , (.i2, kvkkAxisDecisiveCount f .i2)
  , (.i3, kvkkAxisDecisiveCount f .i3)
  , (.i4, kvkkAxisDecisiveCount f .i4)
  ]

/-- Zorunlu kanuni alanlarda kabul edilen iki okuma (`r_FT`, `r_TT`). -/
def admissibleTrafficReadings : List KvkkRetentionReading := [r_FT, r_TT]

/-- Tam `4 senaryo x 4 profil x 16 okuma = 256` hucrede `ax` ekseni cevrildiginde
    nihai `StatusTag` degeri degisen hucre sayisi. -/
def matrixAxisDecisiveTotal (ax : KvkkAxis) : Nat :=
  (allScenarios.map fun s =>
    (allProfiles.map fun p =>
      kvkkAxisDecisiveCount (fun r => (evaluateProfile r s p).status) ax).sum).sum

/-- Kabul edilen 2 okuma (`r_FT`, `r_TT`) uzerinde `4 senaryo x 4 profil x 2 okuma = 32`
    hucrede `ax` ekseni cevrildiginde nihai `StatusTag` degeri degisen hucre sayisi. -/
def admissibleMatrixAxisDecisiveTotal (ax : KvkkAxis) : Nat :=
  (allScenarios.map fun s =>
    (allProfiles.map fun p =>
      kvkkAxisDecisiveCountOn admissibleTrafficReadings
        (fun r => (evaluateProfile r s p).status) ax).sum).sum

private def kvkkBoolToNat (b : Bool) : Nat := if b then 1 else 0

private theorem kvkk_length_filter_eq_sum (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => kvkkBoolToNat (p x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, kvkkBoolToNat, ih, Nat.add_comm]

private theorem allReadings_eq :
    allReadings =
      [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩
      , ⟨false, false, true,  false⟩, ⟨false, false, true,  true⟩
      , ⟨false, true,  false, false⟩, ⟨false, true,  false, true⟩
      , ⟨false, true,  true,  false⟩, ⟨false, true,  true,  true⟩
      , ⟨true,  false, false, false⟩, ⟨true,  false, false, true⟩
      , ⟨true,  false, true,  false⟩, ⟨true,  false, true,  true⟩
      , ⟨true,  true,  false, false⟩, ⟨true,  true,  false, true⟩
      , ⟨true,  true,  true,  false⟩, ⟨true,  true,  true,  true⟩ ] := rfl

private theorem kvkkAxisBaseCoords_i1 :
    kvkkAxisBaseCoords .i1 =
      [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩
      , ⟨false, false, true,  false⟩, ⟨false, false, true,  true⟩
      , ⟨false, true,  false, false⟩, ⟨false, true,  false, true⟩
      , ⟨false, true,  true,  false⟩, ⟨false, true,  true,  true⟩ ] := rfl

private theorem kvkkAxisBaseCoords_i2 :
    kvkkAxisBaseCoords .i2 =
      [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩
      , ⟨false, false, true,  false⟩, ⟨false, false, true,  true⟩
      , ⟨true,  false, false, false⟩, ⟨true,  false, false, true⟩
      , ⟨true,  false, true,  false⟩, ⟨true,  false, true,  true⟩ ] := rfl

private theorem kvkkAxisBaseCoords_i3 :
    kvkkAxisBaseCoords .i3 =
      [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩
      , ⟨false, true,  false, false⟩, ⟨false, true,  false, true⟩
      , ⟨true,  false, false, false⟩, ⟨true,  false, false, true⟩
      , ⟨true,  true,  false, false⟩, ⟨true,  true,  false, true⟩ ] := rfl

private theorem kvkkAxisBaseCoords_i4 :
    kvkkAxisBaseCoords .i4 =
      [ ⟨false, false, false, false⟩, ⟨false, false, true,  false⟩
      , ⟨false, true,  false, false⟩, ⟨false, true,  true,  false⟩
      , ⟨true,  false, false, false⟩, ⟨true,  false, true,  false⟩
      , ⟨true,  true,  false, false⟩, ⟨true,  true,  true,  false⟩ ] := rfl

theorem mem_allReadings (r : KvkkRetentionReading) : r ∈ allReadings := by
  rcases r with ⟨i1, i2, i3, i4⟩
  cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> decide

theorem flipKvkkAxis_involutive (ax : KvkkAxis) (r : KvkkRetentionReading) :
    flipKvkkAxis ax (flipKvkkAxis ax r) = r := by
  rcases r with ⟨i1, i2, i3, i4⟩
  cases ax <;> cases i1 <;> cases i2 <;> cases i3 <;> cases i4 <;> rfl

theorem isKvkkAxisDecisiveAt_flip [DecidableEq α] (f : KvkkRetentionReading → α)
    (ax : KvkkAxis) (r : KvkkRetentionReading) :
    isKvkkAxisDecisiveAt f ax (flipKvkkAxis ax r) = isKvkkAxisDecisiveAt f ax r := by
  unfold isKvkkAxisDecisiveAt
  rw [flipKvkkAxis_involutive]
  by_cases h : f r = f (flipKvkkAxis ax r)
  · have h1 : ¬ (f r ≠ f (flipKvkkAxis ax r)) := fun hne => hne h
    have h2 : ¬ (f (flipKvkkAxis ax r) ≠ f r) := fun hne => hne h.symm
    rw [decide_eq_false h1, decide_eq_false h2]
  · have h1 : f r ≠ f (flipKvkkAxis ax r) := h
    have h2 : f (flipKvkkAxis ax r) ≠ f r := fun heq => h heq.symm
    rw [decide_eq_true h1, decide_eq_true h2]

theorem kvkkAxisDecisiveCount_zero_iff_invariant [DecidableEq α]
    (f : KvkkRetentionReading → α) (ax : KvkkAxis) :
    kvkkAxisDecisiveCount f ax = 0 ↔ ∀ r : KvkkRetentionReading, f (flipKvkkAxis ax r) = f r := by
  unfold kvkkAxisDecisiveCount
  constructor
  · intro hZero r
    have hNil : allReadings.filter (isKvkkAxisDecisiveAt f ax) = [] :=
      List.eq_nil_of_length_eq_zero hZero
    have hFalse : isKvkkAxisDecisiveAt f ax r = false := by
      cases hVal : isKvkkAxisDecisiveAt f ax r with
      | false => rfl
      | true =>
        have hMem : r ∈ allReadings.filter (isKvkkAxisDecisiveAt f ax) :=
          List.mem_filter.mpr ⟨mem_allReadings r, hVal⟩
        rw [hNil] at hMem
        cases hMem
    unfold isKvkkAxisDecisiveAt at hFalse
    exact Classical.byContradiction (of_decide_eq_false hFalse)
  · intro hInv
    have hNil : allReadings.filter (isKvkkAxisDecisiveAt f ax) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r _
      unfold isKvkkAxisDecisiveAt
      intro hTrue
      exact (of_decide_eq_true hTrue) (hInv r)
    simp [hNil]

private theorem kvkk_axis_sum_pair (p : KvkkRetentionReading → Nat) (ax : KvkkAxis)
    (hSym : ∀ r : KvkkRetentionReading, p (flipKvkkAxis ax r) = p r) :
    (allReadings.map p).sum = 2 * ((kvkkAxisBaseCoords ax).map p).sum := by
  rw [allReadings_eq]
  cases ax
  · rw [kvkkAxisBaseCoords_i1]
    have h0 := hSym ⟨false, false, false, false⟩
    have h1 := hSym ⟨false, false, false, true⟩
    have h2 := hSym ⟨false, false, true, false⟩
    have h3 := hSym ⟨false, false, true, true⟩
    have h4 := hSym ⟨false, true, false, false⟩
    have h5 := hSym ⟨false, true, false, true⟩
    have h6 := hSym ⟨false, true, true, false⟩
    have h7 := hSym ⟨false, true, true, true⟩
    dsimp only [flipKvkkAxis, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [kvkkAxisBaseCoords_i2]
    have h0 := hSym ⟨false, false, false, false⟩
    have h1 := hSym ⟨false, false, false, true⟩
    have h2 := hSym ⟨false, false, true, false⟩
    have h3 := hSym ⟨false, false, true, true⟩
    have h4 := hSym ⟨true, false, false, false⟩
    have h5 := hSym ⟨true, false, false, true⟩
    have h6 := hSym ⟨true, false, true, false⟩
    have h7 := hSym ⟨true, false, true, true⟩
    dsimp only [flipKvkkAxis, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [kvkkAxisBaseCoords_i3]
    have h0 := hSym ⟨false, false, false, false⟩
    have h1 := hSym ⟨false, false, false, true⟩
    have h2 := hSym ⟨false, true, false, false⟩
    have h3 := hSym ⟨false, true, false, true⟩
    have h4 := hSym ⟨true, false, false, false⟩
    have h5 := hSym ⟨true, false, false, true⟩
    have h6 := hSym ⟨true, true, false, false⟩
    have h7 := hSym ⟨true, true, false, true⟩
    dsimp only [flipKvkkAxis, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl
  · rw [kvkkAxisBaseCoords_i4]
    have h0 := hSym ⟨false, false, false, false⟩
    have h1 := hSym ⟨false, false, true, false⟩
    have h2 := hSym ⟨false, true, false, false⟩
    have h3 := hSym ⟨false, true, true, false⟩
    have h4 := hSym ⟨true, false, false, false⟩
    have h5 := hSym ⟨true, false, true, false⟩
    have h6 := hSym ⟨true, true, false, false⟩
    have h7 := hSym ⟨true, true, true, false⟩
    dsimp only [flipKvkkAxis, Bool.not] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.map, List.sum, List.foldr]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, Nat.two_mul]
    simp only [Nat.add_zero]
    ac_rfl

/-- Her belirleyici okuma ters-eksen esini birebir eslediginden 16 okumadaki toplam
    belirleyici sayi daima `2 * kvkkAxisDecisivePairCount` degerine esittir. -/
theorem kvkkAxisDecisiveCount_eq_two_mul_pairCount [DecidableEq α]
    (f : KvkkRetentionReading → α) (ax : KvkkAxis) :
    kvkkAxisDecisiveCount f ax = 2 * kvkkAxisDecisivePairCount f ax := by
  unfold kvkkAxisDecisiveCount kvkkAxisDecisivePairCount
  rw [kvkk_length_filter_eq_sum, kvkk_length_filter_eq_sum]
  exact kvkk_axis_sum_pair (fun r => kvkkBoolToNat (isKvkkAxisDecisiveAt f ax r)) ax (fun r =>
    congrArg kvkkBoolToNat (isKvkkAxisDecisiveAt_flip f ax r))

theorem kvkkAxisDecisiveCount_even [DecidableEq α]
    (f : KvkkRetentionReading → α) (ax : KvkkAxis) :
    kvkkAxisDecisiveCount f ax % 2 = 0 := by
  rw [kvkkAxisDecisiveCount_eq_two_mul_pairCount]
  omega

/-- Tam `4 senaryo x 4 profil x 16 okuma = 256` hucreli referans matrisinde ve kabul edilen
    `32` hucreli alt kumede her yorum ekseninin kesin tek-cevirimli belirleyicilik sayilari:
    referans profillerinde yalniz kapsam eksenleri (`I1`, `I2`) sonucu cevirir; `I3` ve `I4`
    sifir degisim uretir. -/
theorem kvkk_reference_matrix_axis_decisiveness :
    matrixAxisDecisiveTotal .i1 = 112 ∧
    matrixAxisDecisiveTotal .i2 = 64 ∧
    matrixAxisDecisiveTotal .i3 = 0 ∧
    matrixAxisDecisiveTotal .i4 = 0 ∧
    admissibleMatrixAxisDecisiveTotal .i1 = 12 ∧
    admissibleMatrixAxisDecisiveTotal .i2 = 10 ∧
    admissibleMatrixAxisDecisiveTotal .i3 = 0 ∧
    admissibleMatrixAxisDecisiveTotal .i4 = 0 := by
  decide

/-- Hedefli dort duyarlilik taniginda (`w_I1_facts`..`w_I4_facts`) her eksenin 16 okuma
    uzerindeki kesin belirleyicilik profili: `I3` ve `I4` eksenleri referans matrisinde
    etkisiz olsa da somut olgu profillerinde sirasiyla `4/16` ve `8/16` okumada sonucu cevirir. -/
theorem kvkk_sensitivity_witness_axis_profiles :
    kvkkAxisDecisiveProfile (fun r =>
      (evaluateFieldCompliance r f_s2_expired commonTrigger commonEvalDate w_I1_facts).status) =
      [(.i1, 16), (.i2, 0), (.i3, 0), (.i4, 0)] ∧
    kvkkAxisDecisiveProfile (fun r =>
      (evaluateFieldCompliance r f_extra_analytics commonTrigger commonEvalDate w_I2_facts).status) =
      [(.i1, 8), (.i2, 8), (.i3, 0), (.i4, 0)] ∧
    kvkkAxisDecisiveProfile (fun r =>
      (evaluateFieldCompliance r f_s1_hosting commonTrigger commonEvalDate w_I3_facts).status) =
      [(.i1, 12), (.i2, 4), (.i3, 4), (.i4, 0)] ∧
    kvkkAxisDecisiveProfile (fun r =>
      (evaluateFieldCompliance r f_s2_expired commonTrigger commonEvalDate w_I4_facts).status) =
      [(.i1, 8), (.i2, 0), (.i3, 0), (.i4, 8)] := by
  decide

end TrLaw.Reasoning.Kvkk5651Readings

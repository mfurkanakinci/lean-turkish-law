/-
  TrLaw/Reasoning/NormHierarchyTemporal.lean
  2709 Anayasa m. 11, m. 90/5, m. 104/17 (6 ayri dal & merci ayrimi), m. 152 (5 ay & 10 yil),
  m. 153/3-5 (kesin 1 takvim yili erteleme, kismi fikra/ibare ayrimi, geriye yurumezlik) ve
  5237 TCK m. 7/1-4 + 5275 m. 98/1-a-b & m. 101 + 5252 m. 9/1-3 ceza zaman modeli
  (Lean 4, 0 sorry, 0 Mathlib).
-/

import TrLaw.Schema
import TrLaw.Temporal
import TrLaw.TextReader
import TrLaw.Codes.Tatiller2429
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.NormHierarchyTemporal

open TrLaw
open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.TextReader
open TrLaw.Codes.Tatiller2429
open TrLaw.Reasoning.Verdict

def isValidDate (d : SimpleDate) : Bool :=
  isValidCalendarDate d.year d.month d.day

/-- Kesin 1 takvim yili yil donumu (29 Subat -> ertesi yil 28 Subat). -/
def addOneCalendarYear (d : SimpleDate) : SimpleDate :=
  if d.month == 2 && d.day == 29 then ⟨d.year + 1, 2, 28⟩
  else ⟨d.year + 1, d.month, d.day⟩

/-- AY m. 153/3 erteleme ve tarih tutarliligi denetimi:
    tum tarihler gecerli, `decisionDate ≤ rgDate ≤ effectiveDate ≤ addOneCalendarYear rgDate`. -/
def isValidAymEvent (ev : AymAnnulmentEvent) : Bool :=
  isValidDate ev.decisionDate &&
  isValidDate ev.rgDate &&
  isValidDate ev.effectiveDate &&
  dateLe ev.decisionDate ev.rgDate &&
  dateLe ev.rgDate ev.effectiveDate &&
  dateLe ev.effectiveDate (addOneCalendarYear ev.rgDate)

/-- Mevcut `AymAnnulmentEvent.fikra := none` kayitlarinin tam madde mi ibare mi belirsiz mi
    oldugunu ayiran acik ayrinti duzeyi. -/
inductive AnnulmentGranularity where
  | wholeArticle
  | paragraph (k : Nat)
  | phrase (desc : String)
  | unknownGranularity
  deriving DecidableEq, Repr

structure TypedAymEvent where
  event       : AymAnnulmentEvent
  granularity : AnnulmentGranularity
  deriving DecidableEq, Repr

structure ReplacementStatute where
  lawNo         : String
  effectiveDate : SimpleDate
  deriving DecidableEq, Repr

inductive AymTemporalPhase where
  | preDecision
  | decidedUnpublished
  | deferredInForce (tbmmPriorityDutyM153_4 : Bool)
  | effectiveAnnulled
  deriving DecidableEq, Repr

inductive NormValidityStatus where
  | invalidInput
  | inForceUnrelatedArticle
  | inForceUnaffectedSiblingParagraph
  | inForcePreDecision
  | decidedUnpublished
  | deferredInForce (tbmmPriorityDutyM153_4 : Bool)
  | partiallyAnnulled (scopeDesc : String) (phase : AymTemporalPhase)
  | annulledScopeUnspecified (phase : AymTemporalPhase)
  | annulledReplaced (lawNo : String)
  | annulledFallbackApplies
  | annulledNormVacuum
  deriving DecidableEq, Repr

def aymPhaseAt (ev : AymAnnulmentEvent) (asOf : SimpleDate) : AymTemporalPhase :=
  if dateLt asOf ev.decisionDate then .preDecision
  else if dateLt asOf ev.rgDate then .decidedUnpublished
  else if dateLt asOf ev.effectiveDate then .deferredInForce true
  else .effectiveAnnulled

/-- Normun `asOf` tarihindeki objektif yururluk durumu (davadan bagimsiz). -/
def evaluateNormValidityAt (tev : TypedAymEvent) (queryTarget : ArticleId)
    (queryFikra : Option Nat) (asOf : SimpleDate)
    (replacement : Option ReplacementStatute) (fallbackRuleExists : Bool) : NormValidityStatus :=
  let ev := tev.event
  let replDateOk := match replacement with | none => true | some r => isValidDate r.effectiveDate
  if !(isValidAymEvent ev && isValidDate asOf && replDateOk) then
    .invalidInput
  else if ev.target != queryTarget then
    .inForceUnrelatedArticle
  else
    let phase := aymPhaseAt ev asOf
    let resolveFull : NormValidityStatus :=
      match phase with
      | .preDecision         => .inForcePreDecision
      | .decidedUnpublished  => .decidedUnpublished
      | .deferredInForce d   => .deferredInForce d
      | .effectiveAnnulled   =>
          match replacement with
          | some rep =>
              if dateLe rep.effectiveDate asOf then .annulledReplaced rep.lawNo
              else if fallbackRuleExists then .annulledFallbackApplies
              else .annulledNormVacuum
          | none =>
              if fallbackRuleExists then .annulledFallbackApplies
              else .annulledNormVacuum
    match tev.granularity, queryFikra with
    | .wholeArticle, _ => resolveFull
    | .paragraph k, some c =>
        if k == c then resolveFull else .inForceUnaffectedSiblingParagraph
    | .paragraph k, none =>
        .partiallyAnnulled s!"fikra_{k}" phase
    | .phrase desc, _ =>
        .partiallyAnnulled desc phase
    | .unknownGranularity, _ =>
        .annulledScopeUnspecified phase

/-! ### Ceza hukuku zaman kurallari (TCK m. 7/1-4, 5275 m. 98/1-a-b & 101, 5252 m. 9/1-3) -/

inductive NormChangeEvent where
  | subsequentStatute (lawNo : String) (effectiveDate : SimpleDate)
  | aymAnnulment (tev : TypedAymEvent) (replacement : Option ReplacementStatute)
  deriving DecidableEq, Repr

inductive CriminalRegimeOutcome where
  | decriminalized
  | lackOfCriminalCapacity (reason : String)
  | personalImmunity (reason : String)
  | punishable (days : Nat)
  | uncomputed (reason : String)
  deriving DecidableEq, Repr

structure CriminalChangeInput where
  changeSource                    : NormChangeEvent
  priorLawTemporaryOrTimeLimited  : Bool := false -- TCK m. 7/4
  isExecutionRegimeOnly           : Bool := false -- TCK m. 7/3
  affectsSuspensionCrOrRecidivism : Bool := false -- TCK m. 7/3 istisnasi
  finalizedConviction             : Bool := false
  isPureComputationDispute        : Bool := false -- 5275 m. 98/1-b vs m. 98/1-a
  offenseOutcome                  : CriminalRegimeOutcome
  postChangeOutcome               : CriminalRegimeOutcome
  deriving DecidableEq, Repr

inductive CriminalChangeOutcome where
  | decriminalizedIpsoJureM7_1
  | favorableCriminalAppliedM7_2
  | sentencingCourtAdaptationM98_1_a
  | executionJudgeComputationM98_1_b
  | executionRegimeImmediateM7_3
  | priorTemporaryLawRetainedM7_4
  | offenseLawRetained
  | aymFinalizedCriminalOpenTexture
  | missingComparisonFact (reason : String)
  deriving DecidableEq, Repr

/-- TCK m. 7/1-4, 5275 m. 98/1-a-b + 101 ve 5252 m. 9/3 ceza zaman degerlendiricisi. -/
def evaluateCriminalChange (inp : CriminalChangeInput) : CriminalChangeOutcome :=
  if inp.priorLawTemporaryOrTimeLimited then
    .priorTemporaryLawRetainedM7_4
  else if inp.isExecutionRegimeOnly && !inp.affectsSuspensionCrOrRecidivism then
    .executionRegimeImmediateM7_3
  else
    match inp.changeSource with
    | .aymAnnulment _ _ =>
        if inp.finalizedConviction then
          .aymFinalizedCriminalOpenTexture
        else
          match inp.offenseOutcome, inp.postChangeOutcome with
          | .uncomputed r, _ | _, .uncomputed r => .missingComparisonFact r
          | _, .decriminalized                  => .favorableCriminalAppliedM7_2
          | .punishable d1, .punishable d2      =>
              if d2 < d1 then .favorableCriminalAppliedM7_2 else .offenseLawRetained
          | .punishable _, .lackOfCriminalCapacity _ | .punishable _, .personalImmunity _ =>
              .favorableCriminalAppliedM7_2
          | _, _ => .offenseLawRetained
    | .subsequentStatute _ _ =>
        if inp.finalizedConviction && inp.isPureComputationDispute then
          .executionJudgeComputationM98_1_b
        else
          match inp.offenseOutcome, inp.postChangeOutcome with
          | .uncomputed r, _ | _, .uncomputed r => .missingComparisonFact r
          | .punishable _, .decriminalized      => .decriminalizedIpsoJureM7_1
          | .punishable d1, .punishable d2      =>
              if d2 < d1 then
                if inp.finalizedConviction then .sentencingCourtAdaptationM98_1_a
                else .favorableCriminalAppliedM7_2
              else .offenseLawRetained
          | .punishable _, .lackOfCriminalCapacity _ | .punishable _, .personalImmunity _ =>
              if inp.finalizedConviction then .sentencingCourtAdaptationM98_1_a
              else .favorableCriminalAppliedM7_2
          | _, _ => .offenseLawRetained

/-! ### Somut dosya uygulamasi (AY m. 152/3-4 & AY m. 153/5) -/

inductive LegalBranch where
  | civilOrAdmin
  | criminal
  deriving DecidableEq, Repr

inductive ProceduralStage where
  | finalizedPreEffective
  | pendingRegular
  | pendingConcreteNormReviewM152
  | criminalExecutionOngoing
  deriving DecidableEq, Repr

/-- Itiraz yoluyla denetlenen normun turu. AY m. 152/1 hem kanunu hem Cumhurbaskanligi
    kararnamesini kapsar; m. 152/4 ve 6216 m. 41/1 on yil yasagini yalniz "kanun hukmu"
    icin ongorur. -/
inductive M152ReviewedNorm where
  | statute
  | presidentialDecree
  deriving DecidableEq, Repr

structure M152Posture where
  fiveMonthsElapsed          : Bool
  aymDecisionArrived         : Bool
  mainJudgmentFinalized      : Bool
  /-- AY m. 152/4: ayni hukum hakkinda esastan red kararinin Resmi Gazetede yayimlanmasindan
      sonra on yil gecmedi mi? -/
  priorRejectionWithinTenYrs : Bool := false
  reviewedNorm               : M152ReviewedNorm := .statute
  deriving DecidableEq, Repr

structure CasePosture where
  branch                   : LegalBranch
  stage                    : ProceduralStage
  m152                     : Option M152Posture := none
  annulledProvisionApplies : Bool := true
  deriving DecidableEq, Repr

inductive CaseApplicationOutcome where
  | nonRetroactiveUnaffectedM153_5
  | annulledNormDisapplied
  | deferredPendingOpenTexture
  | mustApplyAymDecisionM152_3
  | pendingUnderExistingLawAwaitingAym
  /-- AY m. 152/3: bes ay icinde karar gelmedi; mahkeme davayi yururlukteki kanuna gore
      sonuclandirir (kesinlesmeden once gelen AYM kararina uyulur). -/
  | decideUnderExistingLawFiveMonthsElapsedM152_3
  | barredByTenYearRuleM152_4
  | finalizedUnderExistingLaw
  | criminalOutcome (r : CriminalChangeOutcome)
  | invalidInput
  deriving DecidableEq, Repr

def evaluateCaseApplication (posture : CasePosture) (tev : TypedAymEvent)
    (evalDate : SimpleDate) (crim : Option CriminalChangeInput) : CaseApplicationOutcome :=
  if !(isValidAymEvent tev.event && isValidDate evalDate) then
    .invalidInput
  else if !posture.annulledProvisionApplies then
    .nonRetroactiveUnaffectedM153_5
  else
    match posture.stage, posture.m152 with
    | .pendingConcreteNormReviewM152, some m =>
        -- Kararname icin itiraz yolu 6771 sayili Kanunla 09.07.2018'de acildi.
        if decide (m.reviewedNorm = .presidentialDecree) && !dateLe ⟨2018, 7, 9⟩ evalDate then
          .invalidInput
        else if m.priorRejectionWithinTenYrs && decide (m.reviewedNorm = .statute) then
          .barredByTenYearRuleM152_4
        else if m.aymDecisionArrived && !m.mainJudgmentFinalized then .mustApplyAymDecisionM152_3
        else if !m.mainJudgmentFinalized then
          if m.fiveMonthsElapsed then .decideUnderExistingLawFiveMonthsElapsedM152_3
          else .pendingUnderExistingLawAwaitingAym
        else .finalizedUnderExistingLaw
    | .pendingConcreteNormReviewM152, none => .invalidInput
    | .finalizedPreEffective, _ =>
        match posture.branch with
        | .civilOrAdmin => .nonRetroactiveUnaffectedM153_5
        | .criminal =>
            match crim with
            | some c => .criminalOutcome (evaluateCriminalChange { c with finalizedConviction := true })
            | none   => .criminalOutcome (.missingComparisonFact "missing_criminal_comparison")
    | .criminalExecutionOngoing, _ =>
        match crim with
        | some c => .criminalOutcome (evaluateCriminalChange { c with finalizedConviction := true })
        | none   => .criminalOutcome (.missingComparisonFact "missing_criminal_comparison")
    | .pendingRegular, _ =>
        match aymPhaseAt tev.event evalDate with
        | .preDecision | .decidedUnpublished => .pendingUnderExistingLawAwaitingAym
        | .deferredInForce _                 => .deferredPendingOpenTexture
        | .effectiveAnnulled                 =>
            match posture.branch, crim with
            | .criminal, some c => .criminalOutcome (evaluateCriminalChange c)
            | _, _              => .annulledNormDisapplied

/-! ### Anayasal oncelik: AY m. 11 vs m. 152, AY m. 90/5, AY m. 104/17 (6 dal) ve esit kademe -/

structure Ay90_5Input where
  dulyEnacted              : Bool
  fundamentalRightsSubject : Bool
  conflictsWithKanun       : Bool -- Yalniz kanun ile catisma (alt duzenleme/Anayasa degil)
  sameSubject              : Bool
  conflictingProvision     : Bool
  deriving DecidableEq, Repr

inductive Ay90_5Outcome where
  | treatyPrevailsOverKanunM90_5
  | m90_5NotTriggered
  deriving DecidableEq, Repr

def evaluateAy90_5 (inp : Ay90_5Input) : Ay90_5Outcome :=
  if inp.dulyEnacted && inp.fundamentalRightsSubject &&
     inp.conflictsWithKanun && inp.sameSubject && inp.conflictingProvision then
    .treatyPrevailsOverKanunM90_5
  else
    .m90_5NotTriggered

/-- AY m. 104/17 olagan CBK yetki ve catisma girdisi (OHAL CBK m. 119/6 kapsam disi). -/
structure CbkAssessmentInput where
  inExecutivePower             : Bool
  prohibitedRightsDomain       : Bool -- c. 2: temel haklar, kisi haklari, siyasi haklar
  exclusivePresidentialDomain  : Bool -- Yalniz AY m. 104/9, 106/11, 108/4, 118/6
  exclusiveStatuteDomain       : Bool -- c. 3: munhasiran kanun alani
  explicitlyRegulatedByStatute : Bool -- c. 4: kanunda acikca duzenlenen konu
  conflictingStatuteProvision  : Bool -- c. 5: kanunla farkli hukum
  subsequentStatuteEnacted     : Bool -- c. 6: sonradan ayni konuda kanun
  deriving DecidableEq, Repr

inductive CbkAssessmentOutcome where
  | cbkConstitutionalReviewGroundM104_17 (clause : String)
  | cbkExclusiveConstitutionalDomain
  | cbkIpsoJureVoidM104_17
  | applyKanunOverConflictingCbkM104_17
  | cbkValidInExecutiveDomain
  deriving DecidableEq, Repr

def evaluateCbkM104_17 (inp : CbkAssessmentInput) : CbkAssessmentOutcome :=
  if !inp.inExecutivePower then
    .cbkConstitutionalReviewGroundM104_17 "m104_17_c1_outside_executive_power"
  else if inp.prohibitedRightsDomain then
    .cbkConstitutionalReviewGroundM104_17 "m104_17_c2_prohibited_rights_domain"
  else if inp.exclusivePresidentialDomain then
    .cbkExclusiveConstitutionalDomain
  else if inp.exclusiveStatuteDomain then
    .cbkConstitutionalReviewGroundM104_17 "m104_17_c3_exclusive_statute_domain"
  else if inp.subsequentStatuteEnacted then
    .cbkIpsoJureVoidM104_17
  else if inp.explicitlyRegulatedByStatute && !inp.conflictingStatuteProvision then
    .cbkConstitutionalReviewGroundM104_17 "m104_17_c4_explicitly_regulated_by_statute"
  else if inp.conflictingStatuteProvision then
    .applyKanunOverConflictingCbkM104_17
  else
    .cbkValidInExecutiveDomain

/-- Yargi mercii onunde genel norm catismasi (AY m. 11 vs m. 152, lex superior/specialis/posterior). -/
inductive NormTier where
  | anayasa
  | kanun
  | yonetmelik
  | tebligGenelge
  deriving DecidableEq, Repr

def NormTier.rank : NormTier → Nat
  | .anayasa       => 4
  | .kanun         => 3
  | .yonetmelik    => 2
  | .tebligGenelge => 1

structure SimpleNorm where
  id           : String
  tier         : NormTier
  enactedDate  : SimpleDate
  isMoreSpecial : Bool := false
  deriving DecidableEq, Repr

inductive NormPriorityResult where
  | winner (normId : String) (principle : String)
  | referToAymM152 (statuteId : String)
  | openTextureConflict (reason : OpenTextureReason)
  deriving DecidableEq, Repr

def resolveNormPriority (a b : SimpleNorm) : NormPriorityResult :=
  if a.tier == .anayasa && b.tier == .kanun then .referToAymM152 b.id
  else if b.tier == .anayasa && a.tier == .kanun then .referToAymM152 a.id
  else if a.tier.rank > b.tier.rank then .winner a.id "lex_superior"
  else if b.tier.rank > a.tier.rank then .winner b.id "lex_superior"
  else
    let aNewer := dateLt b.enactedDate a.enactedDate
    let bNewer := dateLt a.enactedDate b.enactedDate
    match a.isMoreSpecial, b.isMoreSpecial with
    | true, false =>
        if bNewer then .openTextureConflict .lexSpecialisVsPosterior
        else .winner a.id "lex_specialis"
    | false, true =>
        if aNewer then .openTextureConflict .lexSpecialisVsPosterior
        else .winner b.id "lex_specialis"
    | _, _ =>
        if aNewer then .winner a.id "lex_posterior"
        else if bNewer then .winner b.id "lex_posterior"
        else .openTextureConflict .lexSpecialisVsPosterior

/-! ### Sabit ornekler (`NC17`, `NC18`, `NC19` hedefleri) -/

def finalizedCivilCase : CasePosture :=
  { branch := .civilOrAdmin, stage := .finalizedPreEffective
    m152 := none, annulledProvisionApplies := true }

def sampleAymEvent : TypedAymEvent :=
  { event :=
      { target := ⟨"cbk-4", .madde, 52, ""⟩, fikra := some 4
        caseNo := "E.2024/62, K.2024/130", decisionDate := ⟨2024, 6, 27⟩
        rgNo := 32744, rgDate := ⟨2024, 12, 6⟩, effectiveDate := ⟨2025, 9, 6⟩, note := "" }
    granularity := .paragraph 4 }

def sample366DayDeferralEvent : AymAnnulmentEvent :=
  { target := ⟨"9999", .madde, 1, ""⟩, fikra := none, caseNo := "SYN-366"
    decisionDate := ⟨2025, 2, 1⟩, rgNo := 32828, rgDate := ⟨2025, 3, 1⟩
    effectiveDate := ⟨2026, 3, 2⟩, note := "synthetic 366-day calendar-year test" }

def tempLawM7_4Sample : CriminalChangeInput :=
  { changeSource := .subsequentStatute "9998" ⟨2026, 5, 1⟩
    priorLawTemporaryOrTimeLimited := true, isExecutionRegimeOnly := false
    affectsSuspensionCrOrRecidivism := false, finalizedConviction := false
    isPureComputationDispute := false
    offenseOutcome := .punishable 730, postChangeOutcome := .punishable 365 }

/-! ### Evrensel teoremler -/

/-- AY m. 153/5: gecerli AYM iptali kesinlesmis hukuk/idare islemine geriye yurumez. -/
theorem aym_m153_5_finalized_civil_non_retroactive (tev : TypedAymEvent) (evalD : SimpleDate)
    (h1 : isValidAymEvent tev.event = true) (h2 : isValidDate evalD = true) :
    evaluateCaseApplication finalizedCivilCase tev evalD none = .nonRetroactiveUnaffectedM153_5 := by
  simp [evaluateCaseApplication, finalizedCivilCase, h1, h2]

/-- TCK m. 7/4: gecici/sureli kanun doneminde islenen fiile sonraki lehe kanun uygulanmaz. -/
theorem tck_m7_4_temporary_law_retained (inp : CriminalChangeInput)
    (h : inp.priorLawTemporaryOrTimeLimited = true) :
    evaluateCriminalChange inp = .priorTemporaryLawRetainedM7_4 := by
  simp [evaluateCriminalChange, h]

/-- TCK m. 7/3: erteleme, kosullu saliverilme ve tekerrur disindaki infaz degisiklikleri derhal uygulanir. -/
theorem tck_m7_3_execution_regime_immediate (inp : CriminalChangeInput)
    (ht : inp.priorLawTemporaryOrTimeLimited = false)
    (he : inp.isExecutionRegimeOnly = true)
    (hx : inp.affectsSuspensionCrOrRecidivism = false) :
    evaluateCriminalChange inp = .executionRegimeImmediateM7_3 := by
  simp [evaluateCriminalChange, ht, he, hx]

/-- AY m. 152/4 ve 6216 m. 41/1: red kararinin Resmi Gazetede yayimlanmasindan itibaren on yil
    gecmeden ayni kanun hukmu icin yeniden basvuru yapilamaz. -/
theorem ay_m152_4_ten_year_bar (tev : TypedAymEvent) (evalD : SimpleDate) (m : M152Posture)
    (h1 : isValidAymEvent tev.event = true) (h2 : isValidDate evalD = true)
    (ht : m.priorRejectionWithinTenYrs = true) (hk : m.reviewedNorm = .statute) :
    evaluateCaseApplication
      { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152, m152 := some m }
      tev evalD none = .barredByTenYearRuleM152_4 := by
  simp [evaluateCaseApplication, h1, h2, ht, hk]

/-- On yil yasagi metinde kanun hukmuyle sinirlidir: Cumhurbaskanligi kararnamesi hukmu icin
    onceki red kararina dayanilarak basvuru engellenmez. -/
theorem ay_m152_4_ten_year_bar_not_for_decree (tev : TypedAymEvent) (evalD : SimpleDate)
    (m : M152Posture) (hk : m.reviewedNorm = .presidentialDecree) :
    evaluateCaseApplication
      { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152, m152 := some m }
      tev evalD none ≠ .barredByTenYearRuleM152_4 := by
  unfold evaluateCaseApplication
  repeat' split
  all_goals simp_all

/-- 09.07.2018 oncesinde Cumhurbaskanligi kararnamesi icin itiraz basvurusu girdisi gecersizdir. -/
theorem ay_m152_decree_review_before_20180709_invalid (tev : TypedAymEvent)
    (evalD : SimpleDate) (m : M152Posture)
    (h1 : isValidAymEvent tev.event = true) (h2 : isValidDate evalD = true)
    (hk : m.reviewedNorm = .presidentialDecree) (hold : dateLe ⟨2018, 7, 9⟩ evalD = false) :
    evaluateCaseApplication
      { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152, m152 := some m }
      tev evalD none = .invalidInput := by
  simp [evaluateCaseApplication, h1, h2, hk, hold]

/-- AY m. 152/3: bes ay dolup karar gelmediyse dava yururlukteki kanuna gore sonuclandirilir;
    sure dolmadiysa beklenir. -/
theorem ay_m152_3_five_months_elapsed_decides_under_existing_law (tev : TypedAymEvent)
    (evalD : SimpleDate) (h1 : isValidAymEvent tev.event = true) (h2 : isValidDate evalD = true)
    (elapsed : Bool) :
    evaluateCaseApplication
      { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152,
        m152 := some { fiveMonthsElapsed := elapsed, aymDecisionArrived := false,
                       mainJudgmentFinalized := false } }
      tev evalD none =
      (if elapsed then .decideUnderExistingLawFiveMonthsElapsedM152_3
       else .pendingUnderExistingLawAwaitingAym) := by
  cases elapsed <;> simp [evaluateCaseApplication, h1, h2]

/-- Alt kademedeki yonetmelik `lex posterior` ile ust kademedeki kanunu yenemez. -/
theorem yonetmelik_never_beats_kanun (a b : SimpleNorm)
    (ha : a.tier = .kanun) (hb : b.tier = .yonetmelik) :
    resolveNormPriority a b = .winner a.id "lex_superior" := by
  simp [resolveNormPriority, ha, hb, NormTier.rank]

/-- Esit kademede eski ozel kanun ile yeni genel kanun catismasi otomatik cozulmez: `.openTextureConflict`. -/
theorem equal_tier_old_special_vs_new_general_is_open_texture (a b : SimpleNorm)
    (ht : a.tier = .kanun) (ht2 : b.tier = .kanun)
    (hs1 : a.isMoreSpecial = true) (hs2 : b.isMoreSpecial = false)
    (hd : dateLt a.enactedDate b.enactedDate = true) :
    resolveNormPriority a b = .openTextureConflict .lexSpecialisVsPosterior := by
  simp [resolveNormPriority, ht, ht2, NormTier.rank, hs1, hs2, hd]

/-- 2025-03-01 -> 2026-03-01 gecerli (1 takvim yili), 2025-03-01 -> 2026-03-02 gecersiz (366 gun asimi). -/
theorem aym_m153_3_exact_calendar_year_boundary :
    isValidAymEvent { sample366DayDeferralEvent with effectiveDate := ⟨2026, 3, 1⟩ } = true ∧
    isValidAymEvent sample366DayDeferralEvent = false := by
  decide

/-- Kismi fikra iptalinde madde-duzeyi sorgu (`queryFikra = none`) kismi iptali gizlemez. -/
theorem partial_paragraph_whole_article_query_visible :
    evaluateNormValidityAt sampleAymEvent ⟨"cbk-4", .madde, 52, ""⟩ none ⟨2025, 10, 1⟩ none false =
      .partiallyAnnulled "fikra_4" .effectiveAnnulled ∧
    evaluateNormValidityAt sampleAymEvent ⟨"cbk-4", .madde, 52, ""⟩ (some 3) ⟨2025, 10, 1⟩ none false =
      .inForceUnaffectedSiblingParagraph := by
  decide

/-! ### Derleme-zamani `example` pozitif ikizleri (`NC17`, `NC18`, `NC19`) -/

example : evaluateCaseApplication finalizedCivilCase sampleAymEvent ⟨2026, 12, 10⟩ none =
    .nonRetroactiveUnaffectedM153_5 := by decide

example : isValidAymEvent sample366DayDeferralEvent = false := by decide

example : evaluateCriminalChange tempLawM7_4Sample = .priorTemporaryLawRetainedM7_4 := by decide

end TrLaw.Reasoning.NormHierarchyTemporal

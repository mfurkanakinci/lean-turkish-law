/-
  TrLaw/Reasoning/Export.lean
  Duzey 3 muhakeme (`TrLaw.Reasoning.*`) icin JSON dis aktarim (`lake exe trlaw reasoning`)
  ve 40 yapisal parite vektoru (`R01`..`R40`, `lake exe trlaw golden`) serilestiricisi.
-/

import TrLaw.Reasoning.Verdict
import TrLaw.Reasoning.Kvkk5651Readings
import TrLaw.Reasoning.NormHierarchyTemporal
import TrLaw.Reasoning.DefeasibleDeontic
import TrLaw.Reasoning.LaborTerminationDefeasible
import TrLaw.Reasoning.ContractsObligationsDefeasible
import TrLaw.Reasoning.AdminJudicialReviewDefeasible
import TrLaw.Reasoning.HumanRightsIndividualAppDefeasible
import TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible
import TrLaw.Reasoning.CommercialCorporateTaxDefeasible
import TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible
import TrLaw.Reasoning.ExecutionEnforcementDefeasible
import TrLaw.Reasoning.CivilProcedureRemediesDefeasible
import TrLaw.Reasoning.ConcordatStayDefeasible
import TrLaw.Reasoning.PartialClaimAmendmentDefeasible
import TrLaw.Reasoning.FraudulentConveyanceDefeasible
import TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible
import TrLaw.Reasoning.ProvisionalAttachmentDefeasible
import TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible

namespace TrLaw.Reasoning.Export

open TrLaw
open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.Kvkk5651Readings
open TrLaw.Reasoning.NormHierarchyTemporal

def jsonEsc (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map fun s => "\"" ++ jsonEsc s ++ "\"") ++ "]"

def statusTagStr : StatusTag → String
  | .sat   => "sat"
  | .viol  => "viol"
  | .undet => "undet"
  | .conf  => "conf"

def openTextureStr : OpenTextureReason → String
  | .hakliNeden4857           => "hakliNeden4857"
  | .mesruMenfaatDengesi6698  => "mesruMenfaatDengesi6698"
  | .orantililikAnayasa       => "orantililikAnayasa"
  | .lexSpecialisVsPosterior  => "lexSpecialisVsPosterior"
  | .ertelemeDonemiDerdestDava => "ertelemeDonemiDerdestDava"
  | .cezaLeheUyarlamaSiniri   => "cezaLeheUyarlamaSiniri"
  | .custom lbl               => "custom:" ++ lbl

def uncertaintyStr : UncertaintyItem → String
  | .missingFact lbl => "missingFact:" ++ lbl
  | .openTexture r   => "openTexture:" ++ openTextureStr r

def collisionStr (c : NormativeCollision) : String :=
  c.normA ++ "|" ++ c.normB ++ "@" ++ c.ctx.actor ++ "/" ++ c.ctx.action

def entitlementStr : EntitlementOutcome → String
  | .entitled           => "entitled"
  | .notEntitled code   => "notEntitled:" ++ code
  | .undetermined h _   => "undetermined:" ++ uncertaintyStr h

def tckCulpStr : TckCulpabilityStatus → String
  | .penaltyComputed d             => s!"penaltyComputed:{d}"
  | .noCriminalLiability           => "noCriminalLiability"
  | .missingForensicAssessment c   => "missingForensicAssessment:" ++ c

def crimOutcomeStr : CriminalChangeOutcome → String
  | .decriminalizedIpsoJureM7_1       => "decriminalizedIpsoJureM7_1"
  | .favorableCriminalAppliedM7_2     => "favorableCriminalAppliedM7_2"
  | .sentencingCourtAdaptationM98_1_a => "sentencingCourtAdaptationM98_1_a"
  | .executionJudgeComputationM98_1_b => "executionJudgeComputationM98_1_b"
  | .executionRegimeImmediateM7_3     => "executionRegimeImmediateM7_3"
  | .priorTemporaryLawRetainedM7_4    => "priorTemporaryLawRetainedM7_4"
  | .offenseLawRetained               => "offenseLawRetained"
  | .aymFinalizedCriminalOpenTexture  => "aymFinalizedCriminalOpenTexture"
  | .missingComparisonFact r          => "missingComparisonFact:" ++ r

def caseAppStr : CaseApplicationOutcome → String
  | .nonRetroactiveUnaffectedM153_5      => "nonRetroactiveUnaffectedM153_5"
  | .annulledNormDisapplied              => "annulledNormDisapplied"
  | .deferredPendingOpenTexture          => "deferredPendingOpenTexture"
  | .mustApplyAymDecisionM152_3          => "mustApplyAymDecisionM152_3"
  | .pendingUnderExistingLawAwaitingAym  => "pendingUnderExistingLawAwaitingAym"
  | .decideUnderExistingLawFiveMonthsElapsedM152_3 => "decideUnderExistingLawFiveMonthsElapsedM152_3"
  | .barredByTenYearRuleM152_4           => "barredByTenYearRuleM152_4"
  | .finalizedUnderExistingLaw           => "finalizedUnderExistingLaw"
  | .criminalOutcome r                   => "criminalOutcome:" ++ crimOutcomeStr r
  | .invalidInput                        => "invalidInput"

def phaseStr : AymTemporalPhase → String
  | .preDecision       => "preDecision"
  | .decidedUnpublished => "decidedUnpublished"
  | .deferredInForce _ => "deferredInForce"
  | .effectiveAnnulled => "effectiveAnnulled"

def normValStr : NormValidityStatus → String
  | .invalidInput                     => "invalidInput"
  | .inForceUnrelatedArticle          => "inForceUnrelatedArticle"
  | .inForceUnaffectedSiblingParagraph => "inForceUnaffectedSiblingParagraph"
  | .inForcePreDecision               => "inForcePreDecision"
  | .decidedUnpublished               => "decidedUnpublished"
  | .deferredInForce _                => "deferredInForce"
  | .partiallyAnnulled sc ph          => "partiallyAnnulled:" ++ sc ++ ":" ++ phaseStr ph
  | .annulledScopeUnspecified ph      => "annulledScopeUnspecified:" ++ phaseStr ph
  | .annulledReplaced l               => "annulledReplaced:" ++ l
  | .annulledFallbackApplies          => "annulledFallbackApplies"
  | .annulledNormVacuum               => "annulledNormVacuum"

def cbkStr : CbkAssessmentOutcome → String
  | .cbkConstitutionalReviewGroundM104_17 c => "constitutionalReview:" ++ c
  | .cbkExclusiveConstitutionalDomain       => "cbkExclusiveConstitutionalDomain"
  | .cbkIpsoJureVoidM104_17                 => "cbkIpsoJureVoidM104_17"
  | .applyKanunOverConflictingCbkM104_17    => "applyKanunOverConflictingCbkM104_17"
  | .cbkValidInExecutiveDomain              => "cbkValidInExecutiveDomain"

def ay90Str : Ay90_5Outcome → String
  | .treatyPrevailsOverKanunM90_5 => "treatyPrevailsOverKanunM90_5"
  | .m90_5NotTriggered            => "m90_5NotTriggered"

def readingKey (r : KvkkRetentionReading) : String :=
  (if r.i1_identifiesPerson then "1" else "0") ++
  (if r.i2_strictlyNecessary then "1" else "0") ++
  (if r.i3_opAccessBlockRequired then "1" else "0") ++
  (if r.i4_regAllowsAnonOnReq then "1" else "0")

def scenarioKey : ScenarioId → String
  | .s1_hosting5651Month18       => "S1"
  | .s2_afterAllGroundsExpired   => "S2"
  | .s3_mixedExpiryCustomerRecord => "S3"
  | .s4_access5651Month8         => "S4"

def profileKey : ProfileId → String
  | .p1 => "p1"
  | .p2 => "p2"
  | .p3 => "p3"
  | .p4 => "p4"

def verdictJsonFields (v : Verdict) : String :=
  let viols := jsonStrList v.violations
  let uncs  := jsonStrList (v.uncertain.map uncertaintyStr)
  let cols  := jsonStrList (v.collisions.map collisionStr)
  s!"\"status\": \"{statusTagStr v.status}\", \"violations\": {viols}, \"uncertain\": {uncs}, \"collisions\": {cols}"

def mkVec (vid kind payload expected : String) : String :=
  s!"    \{\"id\": \"{vid}\", \"kind\": \"{kind}\", \"input\": {payload}, \"expected\": {expected}}"

/-- 40 yapisal Duzey 3 muhakeme parite vektoru (`R01`..`R40`). -/
def reasoningGoldenJsonEntries : List String :=
  -- R01-R04: Verdict & NormativeCollision
  let ctx1 : NormContext := ⟨"controller", "retain_log", "2026-06-15"⟩
  let ctx2 : NormContext := ⟨"controller", "other_action", "2026-06-15"⟩
  let col1 : NormativeCollision := ⟨ctx1, "SYN_A", "SYN_B"⟩
  let r01 := Verdict.and (Verdict.mkConf col1) (Verdict.mkViol "V_EXTRA")
  let r02 := Verdict.or Verdict.mkSat (Verdict.mkViol "V_IGNORED")
  let r03 := detectNormativeCollision ⟨"SYN_A", ctx1, .obligatory, .applicable⟩ ⟨"SYN_B", ctx1, .prohibited, .applicable⟩
  let r04 := detectNormativeCollision ⟨"SYN_A", ctx1, .obligatory, .applicable⟩ ⟨"SYN_B", ctx2, .prohibited, .applicable⟩

  -- R05-R08: KVKK m. 5 & m. 6 processing ground
  let g05 : KvkkGeneralGroundInput := { m5_1_explicitConsent := .yes, m5_2_f_hasLegitimateInterest := .no }
  let r05 := evalKvkkProcessingGround (.general g05)
  let s06 : KvkkSpecialGroundInput := { m6_3_f_employmentSocialSecurity := .yes, m6_4_boardSufficientMeasures := .unknown }
  let r06 := evalKvkkProcessingGround (.special s06)
  let s07 : KvkkSpecialGroundInput := { m6_4_boardSufficientMeasures := .yes, claimedM5_2_f_legitimateInterest := true }
  let r07 := evalKvkkProcessingGround (.special s07)
  let s08 : KvkkSpecialGroundInput := { m6_3_f_employmentSocialSecurity := .yes, m6_4_boardSufficientMeasures := .yes }
  let r08 := evalKvkkProcessingGround (.special s08)

  -- R09-R13: Severance 4 dispute classes + TCK m. 31/2 culpability
  let r09 := evalSeveranceEntitlement { tenureDays := 500, claimA := .employerWithoutJustCause, claimB := .employeeJustCauseM24 }
  let r10 := evalSeveranceEntitlement { tenureDays := 500, claimA := .employerJustCauseM25_II, claimB := .employeeResignationOrdinary }
  let r11 := evalSeveranceEntitlement { tenureDays := 500, missingNoticeOrFact := some "fesih_bildirimi_eksik", claimA := .employerJustCauseM25_II, claimB := .employerWithoutJustCause }
  let r12 := evalSeveranceEntitlement { tenureDays := 500, claimA := .employerJustCauseM25_II, claimB := .employerWithoutJustCause }
  let r13 := evalTckCulpabilityStatus { baseDays := 3650, age := 13, culpability12to14 := .undetermined }

  -- R14-R21: 4 sensitivity witnesses x 2 directions
  let r14 := evaluateFieldCompliance ⟨false, true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts
  let r15 := evaluateFieldCompliance ⟨true,  true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts
  let r16 := evaluateFieldCompliance ⟨true, true,  true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts
  let r17 := evaluateFieldCompliance ⟨true, false, true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts
  let r18 := evaluateFieldCompliance ⟨true, true, false, true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts
  let r19 := evaluateFieldCompliance ⟨true, true, true,  true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts
  let r20 := evaluateFieldCompliance ⟨true, true, true, true⟩  f_s2_expired commonTrigger commonEvalDate w_I4_facts
  let r21 := evaluateFieldCompliance ⟨true, true, true, false⟩ f_s2_expired commonTrigger commonEvalDate w_I4_facts

  -- R22-R28: Profiles x Scenarios + VUK Dec31/Jan1 + pre-request response date rejection
  let r22 := evaluateProfile r_TT .s1_hosting5651Month18 .p1
  let r23 := evaluateProfile r_TT .s1_hosting5651Month18 .p2
  let r24 := evaluateProfile r_TT .s2_afterAllGroundsExpired .p3
  let r25 := evaluateProfile r_TT .s3_mixedExpiryCustomerRecord .p4
  let r26 := evaluateProfile r_TT .s4_access5651Month8 .p4
  let r27_dec31 := isStatutoryRetentionActive f_s3_vukInvoice r_TT ⟨2027, 12, 31⟩
  let r27_jan01 := isStatutoryRetentionActive f_s3_vukInvoice r_TT ⟨2028, 1, 1⟩
  let r28 := evaluateFieldCompliance r_TT f_s1_hosting commonTrigger commonEvalDate
               { p4_active with reasonedRefusalSentDate := some ⟨2026, 5, 31⟩ }

  -- R29-R33: Criminal temporal rules (TCK m. 7/1, 7/2+5275 m. 98/1-a, 5275 m. 98/1-b, m. 7/3, m. 7/4)
  let r29 := evaluateCriminalChange { changeSource := .subsequentStatute "7600" ⟨2026, 5, 1⟩, offenseOutcome := .punishable 730, postChangeOutcome := .decriminalized }
  let r30 := evaluateCriminalChange { changeSource := .subsequentStatute "7600" ⟨2026, 5, 1⟩, finalizedConviction := true, offenseOutcome := .punishable 1095, postChangeOutcome := .punishable 730 }
  let r31 := evaluateCriminalChange { changeSource := .subsequentStatute "7600" ⟨2026, 5, 1⟩, finalizedConviction := true, isPureComputationDispute := true, offenseOutcome := .punishable 1095, postChangeOutcome := .punishable 1095 }
  let r32 := evaluateCriminalChange { changeSource := .subsequentStatute "7600" ⟨2026, 5, 1⟩, isExecutionRegimeOnly := true, affectsSuspensionCrOrRecidivism := false, offenseOutcome := .punishable 1095, postChangeOutcome := .punishable 1095 }
  let r33 := evaluateCriminalChange tempLawM7_4Sample

  -- R34-R40: AYM 366d, partial paragraph, AY m. 153/5, AY m. 152/3, AY m. 152/4, AY m. 104/17 c.4 vs c.5, AY m. 90/5
  let r34 := isValidAymEvent sample366DayDeferralEvent
  let r35 := evaluateNormValidityAt sampleAymEvent ⟨"cbk-4", .madde, 52, ""⟩ none ⟨2025, 10, 1⟩ none false
  let r36 := evaluateCaseApplication finalizedCivilCase sampleAymEvent ⟨2026, 12, 10⟩ none
  let r37 := evaluateCaseApplication
    { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152
      m152 := some { fiveMonthsElapsed := true, aymDecisionArrived := true, mainJudgmentFinalized := false, priorRejectionWithinTenYrs := false } }
    sampleAymEvent ⟨2026, 12, 10⟩ none
  let r38 := evaluateCaseApplication
    { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152
      m152 := some { fiveMonthsElapsed := false, aymDecisionArrived := false, mainJudgmentFinalized := false, priorRejectionWithinTenYrs := true } }
    sampleAymEvent ⟨2026, 12, 10⟩ none
  let r39_c4 := evaluateCbkM104_17 { inExecutivePower := true, prohibitedRightsDomain := false, exclusivePresidentialDomain := false, exclusiveStatuteDomain := false, explicitlyRegulatedByStatute := true, conflictingStatuteProvision := false, subsequentStatuteEnacted := false }
  let r39_c5 := evaluateCbkM104_17 { inExecutivePower := true, prohibitedRightsDomain := false, exclusivePresidentialDomain := false, exclusiveStatuteDomain := false, explicitlyRegulatedByStatute := true, conflictingStatuteProvision := true, subsequentStatuteEnacted := false }
  let r40 := evaluateAy90_5 { dulyEnacted := true, fundamentalRightsSubject := true, conflictsWithKanun := true, sameSubject := true, conflictingProvision := true }

  [
    mkVec "R01" "verdict_and_mixed" "{\"op\": \"and\", \"left\": \"conf\", \"right\": \"viol:V_EXTRA\"}" ("{" ++ verdictJsonFields r01 ++ "}"),
    mkVec "R02" "verdict_or_sat" "{\"op\": \"or\", \"left\": \"sat\", \"right\": \"viol:V_IGNORED\"}" ("{" ++ verdictJsonFields r02 ++ "}"),
    mkVec "R03" "collision_same_ctx" "{\"sameCtx\": true}" s!"\{\"collision\": {r03.isSome}}",
    mkVec "R04" "collision_diff_ctx" "{\"sameCtx\": false}" s!"\{\"collision\": {r04.isSome}}",
    mkVec "R05" "kvkk_ground" "{\"scenario\": \"m5_consent_dominates_m5_2_f\"}" ("{" ++ verdictJsonFields r05 ++ "}"),
    mkVec "R06" "kvkk_ground" "{\"scenario\": \"m6_3_f_with_m6_4_unknown\"}" ("{" ++ verdictJsonFields r06 ++ "}"),
    mkVec "R07" "kvkk_ground" "{\"scenario\": \"m6_only_m5_2_f_claimed\"}" ("{" ++ verdictJsonFields r07 ++ "}"),
    mkVec "R08" "kvkk_ground" "{\"scenario\": \"m6_3_f_with_m6_4_yes\"}" ("{" ++ verdictJsonFields r08 ++ "}"),
    mkVec "R09" "severance_dispute" "{\"tenureDays\": 500, \"claimA\": \"employerWithoutJustCause\", \"claimB\": \"employeeJustCauseM24\", \"missingFact\": null}" s!"\{\"outcome\": \"{entitlementStr r09}\"}",
    mkVec "R10" "severance_dispute" "{\"tenureDays\": 500, \"claimA\": \"employerJustCauseM25_II\", \"claimB\": \"employeeResignationOrdinary\", \"missingFact\": null}" s!"\{\"outcome\": \"{entitlementStr r10}\"}",
    mkVec "R11" "severance_dispute" "{\"tenureDays\": 500, \"claimA\": \"employerJustCauseM25_II\", \"claimB\": \"employerWithoutJustCause\", \"missingFact\": \"fesih_bildirimi_eksik\"}" s!"\{\"outcome\": \"{entitlementStr r11}\"}",
    mkVec "R12" "severance_dispute" "{\"tenureDays\": 500, \"claimA\": \"employerJustCauseM25_II\", \"claimB\": \"employerWithoutJustCause\", \"missingFact\": null}" s!"\{\"outcome\": \"{entitlementStr r12}\"}",
    mkVec "R13" "tck_culpability" "{\"baseDays\": 3650, \"age\": 13, \"culpability\": \"undetermined\"}" s!"\{\"outcome\": \"{tckCulpStr r13}\"}",
    mkVec "R14" "sensitivity" "{\"witness\": \"W_I1\", \"reading\": \"0111\"}" ("{" ++ verdictJsonFields r14 ++ "}"),
    mkVec "R15" "sensitivity" "{\"witness\": \"W_I1\", \"reading\": \"1111\"}" ("{" ++ verdictJsonFields r15 ++ "}"),
    mkVec "R16" "sensitivity" "{\"witness\": \"W_I2\", \"reading\": \"1111\"}" ("{" ++ verdictJsonFields r16 ++ "}"),
    mkVec "R17" "sensitivity" "{\"witness\": \"W_I2\", \"reading\": \"1011\"}" ("{" ++ verdictJsonFields r17 ++ "}"),
    mkVec "R18" "sensitivity" "{\"witness\": \"W_I3\", \"reading\": \"1101\"}" ("{" ++ verdictJsonFields r18 ++ "}"),
    mkVec "R19" "sensitivity" "{\"witness\": \"W_I3\", \"reading\": \"1111\"}" ("{" ++ verdictJsonFields r19 ++ "}"),
    mkVec "R20" "sensitivity" "{\"witness\": \"W_I4\", \"reading\": \"1111\"}" ("{" ++ verdictJsonFields r20 ++ "}"),
    mkVec "R21" "sensitivity" "{\"witness\": \"W_I4\", \"reading\": \"1110\"}" ("{" ++ verdictJsonFields r21 ++ "}"),
    mkVec "R22" "kvkk_profile" "{\"reading\": \"1111\", \"scenario\": \"S1\", \"profile\": \"p1\"}" ("{" ++ verdictJsonFields r22 ++ "}"),
    mkVec "R23" "kvkk_profile" "{\"reading\": \"1111\", \"scenario\": \"S1\", \"profile\": \"p2\"}" ("{" ++ verdictJsonFields r23 ++ "}"),
    mkVec "R24" "kvkk_profile" "{\"reading\": \"1111\", \"scenario\": \"S2\", \"profile\": \"p3\"}" ("{" ++ verdictJsonFields r24 ++ "}"),
    mkVec "R25" "kvkk_profile" "{\"reading\": \"1111\", \"scenario\": \"S3\", \"profile\": \"p4\"}" ("{" ++ verdictJsonFields r25 ++ "}"),
    mkVec "R26" "kvkk_profile" "{\"reading\": \"1111\", \"scenario\": \"S4\", \"profile\": \"p4\"}" ("{" ++ verdictJsonFields r26 ++ "}"),
    mkVec "R27" "vuk_boundary" "{\"relevantYear\": 2022}" s!"\{\"dec31Active\": {r27_dec31}, \"jan01Active\": {r27_jan01}}",
    mkVec "R28" "pre_request_response" "{\"arrivalDate\": \"2026-06-01\", \"refusalDate\": \"2026-05-31\"}" ("{" ++ verdictJsonFields r28 ++ "}"),
    mkVec "R29" "criminal_temporal" "{\"case\": \"m7_1_decriminalized\"}" s!"\{\"outcome\": \"{crimOutcomeStr r29}\"}",
    mkVec "R30" "criminal_temporal" "{\"case\": \"m7_2_m98_1_a_finalized_milder\"}" s!"\{\"outcome\": \"{crimOutcomeStr r30}\"}",
    mkVec "R31" "criminal_temporal" "{\"case\": \"m98_1_b_computation\"}" s!"\{\"outcome\": \"{crimOutcomeStr r31}\"}",
    mkVec "R32" "criminal_temporal" "{\"case\": \"m7_3_execution_immediate\"}" s!"\{\"outcome\": \"{crimOutcomeStr r32}\"}",
    mkVec "R33" "criminal_temporal" "{\"case\": \"m7_4_temporary_law\"}" s!"\{\"outcome\": \"{crimOutcomeStr r33}\"}",
    mkVec "R34" "aym_calendar_year" "{\"rgDate\": \"2025-03-01\", \"effectiveDate\": \"2026-03-02\"}" s!"\{\"valid\": {r34}}",
    mkVec "R35" "aym_partial_article" "{\"queryFikra\": null, \"asOf\": \"2025-10-01\"}" s!"\{\"outcome\": \"{normValStr r35}\"}",
    mkVec "R36" "case_application" "{\"case\": \"ay_m153_5_finalized_civil\"}" s!"\{\"outcome\": \"{caseAppStr r36}\"}",
    mkVec "R37" "case_application" "{\"case\": \"ay_m152_3_arrived_before_final\"}" s!"\{\"outcome\": \"{caseAppStr r37}\"}",
    mkVec "R38" "case_application" "{\"case\": \"ay_m152_4_ten_year_bar\"}" s!"\{\"outcome\": \"{caseAppStr r38}\"}",
    mkVec "R39" "cbk_m104_17" "{\"compare\": \"c4_vs_c5\"}" s!"\{\"c4\": \"{cbkStr r39_c4}\", \"c5\": \"{cbkStr r39_c5}\"}",
    mkVec "R40" "ay_m90_5" "{\"allConditionsMet\": true}" s!"\{\"outcome\": \"{ay90Str r40}\"}"
  ]

/-- Tam `16 × 4 × 4 = 256` matris hucresi + 4 duyarlilik tanigi + anayasal/ceza ornekleri JSON ciktisi. -/
def renderReasoningExportJson : String :=
  let matrixRows : List String :=
    allReadings.flatMap fun r =>
      allScenarios.flatMap fun s =>
        allProfiles.map fun p =>
          let v := evaluateProfile r s p
          let rk := readingKey r
          let sk := scenarioKey s
          let pk := profileKey p
          let adm := isAdmissibleReadingForField .trafikBilgisi5651 r
          let role := readingRoleLabel .trafikBilgisi5651 r
          s!"    \{\"key\": \"{rk}:{sk}:{pk}\", \"readingKey\": \"{rk}\", \"i1\": {r.i1_identifiesPerson}, \"i2\": {r.i2_strictlyNecessary}, \"i3\": {r.i3_opAccessBlockRequired}, \"i4\": {r.i4_regAllowsAnonOnReq}, \"admissible\": {adm}, \"readingRole\": \"{role}\", \"scenario\": \"{sk}\", \"profile\": \"{pk}\", {verdictJsonFields v}}"

  let witnesses : List String := [
    let vF := evaluateFieldCompliance ⟨false, true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts
    let vT := evaluateFieldCompliance ⟨true,  true, true, true⟩ f_s2_expired commonTrigger commonEvalDate w_I1_facts
    s!"    \{\"coordinate\": \"I1\", \"statute\": \"6698 m. 3/1-d\", \"witnessProfile\": \"W_I1\", \"scenario\": \"S2\", \"falseStatus\": \"{statusTagStr vF.status}\", \"trueStatus\": \"{statusTagStr vT.status}\"}",
    let vT := evaluateFieldCompliance ⟨true, true,  true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts
    let vF := evaluateFieldCompliance ⟨true, false, true, true⟩ f_extra_analytics commonTrigger commonEvalDate w_I2_facts
    s!"    \{\"coordinate\": \"I2\", \"statute\": \"6698 m. 5/2-ç\", \"witnessProfile\": \"W_I2\", \"scenario\": \"S_extra\", \"falseStatus\": \"{statusTagStr vF.status}\", \"trueStatus\": \"{statusTagStr vT.status}\"}",
    let vF := evaluateFieldCompliance ⟨true, true, false, true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts
    let vT := evaluateFieldCompliance ⟨true, true, true,  true⟩ f_s1_hosting commonTrigger commonEvalDate w_I3_facts
    s!"    \{\"coordinate\": \"I3\", \"statute\": \"6698 m. 4/2-c,ç + Kurul 2018/118, 2021/1104\", \"witnessProfile\": \"W_I3\", \"scenario\": \"S1\", \"falseStatus\": \"{statusTagStr vF.status}\", \"trueStatus\": \"{statusTagStr vT.status}\"}",
    let vT := evaluateFieldCompliance ⟨true, true, true, true⟩  f_s2_expired commonTrigger commonEvalDate w_I4_facts
    let vF := evaluateFieldCompliance ⟨true, true, true, false⟩ f_s2_expired commonTrigger commonEvalDate w_I4_facts
    s!"    \{\"coordinate\": \"I4\", \"statute\": \"Silme Yön. m. 7/5 + m. 12/1-a vs. 6698 m. 11/1-e\", \"witnessProfile\": \"W_I4\", \"scenario\": \"S2\", \"falseStatus\": \"{statusTagStr vF.status}\", \"trueStatus\": \"{statusTagStr vT.status}\"}"
  ]

  let constitutionalCases : List String := [
    s!"    \{\"id\": \"AY-153-3-366d\", \"statute\": \"2709 AY m. 153/3\", \"result\": \"{isValidAymEvent sample366DayDeferralEvent}\", \"note\": \"2025-03-01 -> 2026-03-02 (366 gun) 1 takvim yili sinirini asar\"}",
    s!"    \{\"id\": \"AY-153-5-CIV\", \"statute\": \"2709 AY m. 153/5\", \"result\": \"{caseAppStr (evaluateCaseApplication finalizedCivilCase sampleAymEvent ⟨2026, 12, 10⟩ none)}\", \"note\": \"Kesinlesmis hukuk/idare islemine geriye yurumez\"}",
    s!"    \{\"id\": \"AY-152-3-5M\", \"statute\": \"2709 AY m. 152/3\", \"result\": \"{caseAppStr (evaluateCaseApplication { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152, m152 := some { fiveMonthsElapsed := true, aymDecisionArrived := true, mainJudgmentFinalized := false, priorRejectionWithinTenYrs := false } } sampleAymEvent ⟨2026, 12, 10⟩ none)}\", \"note\": \"5 ay gecse de esas hukum kesinlesmeden gelen AYM kararina uymak zorunludur\"}",
    s!"    \{\"id\": \"AY-152-4-10Y\", \"statute\": \"2709 AY m. 152/4\", \"result\": \"{caseAppStr (evaluateCaseApplication { branch := .civilOrAdmin, stage := .pendingConcreteNormReviewM152, m152 := some { fiveMonthsElapsed := false, aymDecisionArrived := false, mainJudgmentFinalized := false, priorRejectionWithinTenYrs := true } } sampleAymEvent ⟨2026, 12, 10⟩ none)}\", \"note\": \"Red kararindan itibaren 10 yil gecmeden yeniden basvuru yapilamaz\"}",
    s!"    \{\"id\": \"AY-104-17-C4\", \"statute\": \"2709 AY m. 104/17 c.4\", \"result\": \"{cbkStr (evaluateCbkM104_17 { inExecutivePower := true, prohibitedRightsDomain := false, exclusivePresidentialDomain := false, exclusiveStatuteDomain := false, explicitlyRegulatedByStatute := true, conflictingStatuteProvision := false, subsequentStatuteEnacted := false })}\", \"note\": \"Kanunda acikca duzenlenen konuda celiski olmasa dahi AYM denetimine tabi yetki siniri\"}",
    s!"    \{\"id\": \"AY-104-17-C5\", \"statute\": \"2709 AY m. 104/17 c.5\", \"result\": \"{cbkStr (evaluateCbkM104_17 { inExecutivePower := true, prohibitedRightsDomain := false, exclusivePresidentialDomain := false, exclusiveStatuteDomain := false, explicitlyRegulatedByStatute := true, conflictingStatuteProvision := true, subsequentStatuteEnacted := false })}\", \"note\": \"Ayni konuda farkli hukum varsa uygulayici kanunu uygular\"}",
    s!"    \{\"id\": \"TCK-7-4-TEMP\", \"statute\": \"5237 TCK m. 7/4\", \"result\": \"{crimOutcomeStr (evaluateCriminalChange tempLawM7_4Sample)}\", \"note\": \"Gecici veya sureli kanun doneminde islenen fiile sonraki lehe kanun uygulanmaz\"}",
    s!"    \{\"id\": \"INFAZ-98-1A\", \"statute\": \"5275 m. 98/1-a + m. 101\", \"result\": \"{crimOutcomeStr (evaluateCriminalChange { changeSource := .subsequentStatute "7600" ⟨2026, 5, 1⟩, finalizedConviction := true, offenseOutcome := .punishable 1095, postChangeOutcome := .punishable 730 })}\", \"note\": \"Kesinlesmis mahkumiyette TCK m. 7/2 lehe kanun uyarlamasi hukmu veren mahkemeye aittir\"}"
  ]

  let expandedModules : List String :=
    let dd := TrLaw.Reasoning.DefeasibleDeontic.evalComplianceWithDefeasibleRules
    let ddCtx : NormContext := ⟨"kurum", "bildirim", "2026-06-15"⟩
    let ddReinst :=
      dd [
        { ruleId := "SYN_A", ctx := ddCtx, modality := .obligatory, origin := { hierarchyRank := 4 } },
        { ruleId := "SYN_B", ctx := ddCtx, modality := .prohibited, origin := { hierarchyRank := 3 } },
        { ruleId := "SYN_C", ctx := ddCtx, modality := .obligatory, origin := { hierarchyRank := 2 } }
      ] [("SYN_A", .yes), ("SYN_B", .yes), ("SYN_C", .yes)] [] .no
    let ddCyc :=
      dd [
        { ruleId := "SYN_CYC_A", ctx := ddCtx, modality := .obligatory, origin := { hierarchyRank := 3, overrides := ["SYN_CYC_B"] } },
        { ruleId := "SYN_CYC_B", ctx := ddCtx, modality := .prohibited, origin := { hierarchyRank := 3, overrides := ["SYN_CYC_C"] } },
        { ruleId := "SYN_CYC_C", ctx := ddCtx, modality := .obligatory, origin := { hierarchyRank := 3, overrides := ["SYN_CYC_D"] } },
        { ruleId := "SYN_CYC_D", ctx := ddCtx, modality := .prohibited, origin := { hierarchyRank := 3, overrides := ["SYN_CYC_A"] } }
      ] [("SYN_CYC_A", .yes), ("SYN_CYC_B", .yes), ("SYN_CYC_C", .yes), ("SYN_CYC_D", .yes)] [] .yes
    let ddDefeatedUnc :=
      dd [
        { ruleId := "SYN_X", ctx := ddCtx, modality := .permitted, explicitPermission := true, strength := .exception, origin := { hierarchyRank := 4 } },
        { ruleId := "SYN_U", ctx := ddCtx, modality := .prohibited, origin := { hierarchyRank := 3 } },
        { ruleId := "SYN_A", ctx := ddCtx, modality := .obligatory, origin := { hierarchyRank := 2 } }
      ] [("SYN_X", .yes), ("SYN_U", .unknown), ("SYN_A", .yes)] [] .no

    let labM26 := TrLaw.Reasoning.LaborTerminationDefeasible.evaluateTermination
      TrLaw.Reasoning.LaborTerminationDefeasible.r_statutory
      { scope := TrLaw.Reasoning.LaborTerminationDefeasible.baseProtectedScope
        groundKind := .immediateEmployerM25_II
        workingDaysSinceLearned := 7
        actDate := ⟨2024, 1, 10⟩
        terminationDate := ⟨2025, 3, 1⟩
        workerGainedMaterialBenefit := true
        substantiveCause := .yes }
    let labOpen := TrLaw.Reasoning.LaborTerminationDefeasible.evaluateTermination
      TrLaw.Reasoning.LaborTerminationDefeasible.r_organicTie
      { scope := TrLaw.Reasoning.LaborTerminationDefeasible.baseProtectedScope
        groundKind := .validCauseConductOrPerformance
        writtenNotice := true
        reasonClearAndPrecise := true
        defenseTaken := true
        substantiveCause := .unknown }
    let labMed := TrLaw.Reasoning.LaborTerminationDefeasible.evalReinstatementProcedure
      { mediationApplied := true, finalMinutesDate := ⟨2026, 4, 9⟩, lawsuitFilingDate := ⟨2026, 4, 24⟩ }

    let conM115 := TrLaw.Reasoning.ContractsObligationsDefeasible.evalContractClause
      TrLaw.Reasoning.ContractsObligationsDefeasible.r_prudentMerchant
      TrLaw.Reasoning.ContractsObligationsDefeasible.witnessMerchantGrossNegligenceWaiver
    let conM5 := TrLaw.Reasoning.ContractsObligationsDefeasible.evalContractClause
      TrLaw.Reasoning.ContractsObligationsDefeasible.r_mainstream
      TrLaw.Reasoning.ContractsObligationsDefeasible.witnessConsumerSingleContractUnfair
    let conM28Holiday := TrLaw.Reasoning.ContractsObligationsDefeasible.evalExcessiveExploitationM28
      { obviousDisproportion := .yes
        exploitedDistressThoughtlessnessOrInexperience := .yes
        cause := .thoughtlessnessOrInexperience
        contractFormationDate := ⟨2024, 4, 1⟩
        learningDate := some ⟨2024, 4, 23⟩
        claimDate := ⟨2025, 4, 24⟩ }

    let admMerit := TrLaw.Reasoning.AdminJudicialReviewDefeasible.evalJudicialReviewBoundary .expediencyMeritSubstitution
    let admStaySingle := TrLaw.Reasoning.AdminJudicialReviewDefeasible.evalStayOfExecution
      TrLaw.Reasoning.AdminJudicialReviewDefeasible.r_orthodox {}
      { irreparableOrHardToRepairHarm := .no, manifestIllegality := .yes }
    let admStayWait := TrLaw.Reasoning.AdminJudicialReviewDefeasible.evalStayOfExecution
      TrLaw.Reasoning.AdminJudicialReviewDefeasible.r_orthodox {}
      { irreparableOrHardToRepairHarm := .yes, manifestIllegality := .yes,
        defenseReceivedOrExpired := false, effectExhaustedUponExecution := .notUrgent }

    -- Module E: HumanRightsIndividualAppDefeasible
    let hrCoreOhal := TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.evalCoreRightMeasure
      TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.r_orthodox {
        rightKind := .freedomOfConscienceAndOpinionForumInternum
        regime := .stateOfEmergency
        isDerogationOrUnlawfulInterference := true
        emergencyProportionality := .yes
        internationalLawObligationsMet := .yes
      }
    let hrUnexhausted := TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.evalAymAdmissibility
      TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.r_orthodox {
        ordinaryRemediesExhausted := false
        finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
        remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
        filingDate := ⟨2026, 1, 20⟩
        constitutionalImportance := .yes
        manifestlyIllFounded := .no
        abuseOfApplicationRightM51 := .no
      }
    let hrTimely := TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.evalAymAdmissibility
      TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.r_orthodox {
        ordinaryRemediesExhausted := true
        finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
        remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
        filingDate := ⟨2026, 1, 20⟩
        constitutionalImportance := .yes
        manifestlyIllFounded := .no
        abuseOfApplicationRightM51 := .no
      }

    -- Module F: StatutoryGapsPrecedentDefeasible
    let gapCrimAnalogy := TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.evalGapMethodology
      TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.r_teleologicalWithinWording {
        field := .criminalSubstantiveLaw
        situation := .trueStatutoryGap
        action := .applyAnalogy
        customaryLawExists := .no
        criminalProvisionScope := some .crimeOrPenaltyNorm
      }
    let gapCivilJudge := TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.evalGapMethodology
      TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.r_teleologicalWithinWording {
        field := .civilPrivateLaw
        situation := .trueStatutoryGap
        action := .createJudgeMadeRule
        customaryLawExists := .no
      }
    let gapHgkClaim := TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.evalPrecedentCompliance {
        source := .yargitayHgkOrCgkGeneral
        target := .judicialCourtAdliye
        sameLegalIssue := .yes
        organFollowedPrecedent := .no
        claimedAsGenerallyBinding := true
      }

    -- Module G: CommercialCorporateTaxDefeasible
    let comQuorum := TrLaw.Reasoning.CommercialCorporateTaxDefeasible.evalGeneralAssemblyQuorum
      TrLaw.Reasoning.CommercialCorporateTaxDefeasible.witnessTtkM421LoweredQuorum
    let comVuk114 := TrLaw.Reasoning.CommercialCorporateTaxDefeasible.evalTaxAssessmentPrescriptionM114
      TrLaw.Reasoning.CommercialCorporateTaxDefeasible.r_dominant
      TrLaw.Reasoning.CommercialCorporateTaxDefeasible.witnessVukM114PrescribedAssessment
    let comM18_3 := TrLaw.Reasoning.CommercialCorporateTaxDefeasible.evalMerchantNoticeM18_3
      TrLaw.Reasoning.CommercialCorporateTaxDefeasible.r_dominant
      TrLaw.Reasoning.CommercialCorporateTaxDefeasible.witnessMerchantEmailTerminationWithProof

    -- Module H: ConsumerLeasePrescriptionIpDefeasible
    let clpWithdraw := TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.evalDistanceWithdrawalM48_4
      TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.witnessMissingNoticeDay30Withdrawal
    let clpLease := TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.evalLeaseRenewalM344
      TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.witnessLeaseExceedingCpiM344
    let clpFsek := TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.evalCopyrightUse
      TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.r_mainstream
      TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.witnessOfficialStatuteUseM31

    -- Module I: ExecutionEnforcementDefeasible
    let exeLateObj := TrLaw.Reasoning.ExecutionEnforcementDefeasible.evalPaymentOrderObjection
      TrLaw.Reasoning.ExecutionEnforcementDefeasible.r_currentYargitay {
        noticeStatus := .formalService ⟨2026, 4, 1⟩
        filingDate := ⟨2026, 4, 10⟩
        forum := .trackingEnforcementOffice
        scope := .fullDebt
      }
    let exeTimelyObj := TrLaw.Reasoning.ExecutionEnforcementDefeasible.evalPaymentOrderObjection
      TrLaw.Reasoning.ExecutionEnforcementDefeasible.r_currentYargitay {
        noticeStatus := .formalService ⟨2026, 4, 1⟩
        filingDate := ⟨2026, 4, 8⟩
        forum := .trackingEnforcementOffice
        scope := .fullDebt
      }
    let exeWaiver := TrLaw.Reasoning.ExecutionEnforcementDefeasible.evalExemptionWaiverM83a
      TrLaw.Reasoning.ExecutionEnforcementDefeasible.r_currentYargitay {
        assetCategory := .m82FullExemption true
        timing := .beforeSeizure
        explicitPostSeizureConsent := .yes
      }

    -- Module J: CivilProcedureRemediesDefeasible
    let civResJud := TrLaw.Reasoning.CivilProcedureRemediesDefeasible.evalActionConditions
      TrLaw.Reasoning.CivilProcedureRemediesDefeasible.r_orthodox {
        priorProceeding := .priorFinalJudgment
        tripleIdentity := {
          partyIdentity := .sameOriginalParties
          sameOperativePartAndClaimResult := true
          claimActuallyAdjudicatedM303_2 := .yes
          causeOfAction := .identicalMaterialFacts
        }
      }
    let civM397Lapse := TrLaw.Reasoning.CivilProcedureRemediesDefeasible.evalM397ComplementaryAction {
        isPreSuitMeasure := true
        executionRequestDate := ⟨2026, 3, 2⟩
        evalDate := ⟨2026, 3, 20⟩
        mainLawsuitFiled := false
        proofSubmittedToExecutingOfficer := false
      }
    let civArbMerits := TrLaw.Reasoning.CivilProcedureRemediesDefeasible.evalArbitrationAnnulment
      TrLaw.Reasoning.CivilProcedureRemediesDefeasible.r_orthodox {
        regime := .domesticHmkM439
        notifyDate := ⟨2026, 3, 2⟩
        filingDate := ⟨2026, 3, 20⟩
        meritsErrorOnly := true
        nonArbitrableSubject := .no
        publicOrderViolation := .no
      }

    -- Module K: ConcordatStayDefeasible
    let cncPledgeCustody := TrLaw.Reasoning.ConcordatStayDefeasible.evalPledgedClaimM295
      TrLaw.Reasoning.ConcordatStayDefeasible.r_canonical2026 {
        moratoriumStage := some .definitive
        action := some .takeCustodyMeasure
        isValidPledgedClaim := .yes
      }
    let cncPledgeSale := TrLaw.Reasoning.ConcordatStayDefeasible.evalPledgedClaimM295
      TrLaw.Reasoning.ConcordatStayDefeasible.r_canonical2026 {
        moratoriumStage := some .temporary
        action := some .sellPledgedAsset
        isValidPledgedClaim := .yes
        assetDepreciatingInValue := .yes
        commissionerOpinionObtained := .yes
        courtPermissionGranted := .no
      }
    let cncSurety := TrLaw.Reasoning.ConcordatStayDefeasible.evalSuretyRecourseM585 {
        suretyType := some .simpleSurety
        principalMoratoriumStage := some .temporary
        principalDebtorBankrupt := .no
        principalActuallyPursued := .no
        otherM585_1DirectGround := .no
        claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes
        pledgeAlreadyRealized := .no
      }

    -- Module L: PartialClaimAmendmentDefeasible
    let pcaRemand := TrLaw.Reasoning.PartialClaimAmendmentDefeasible.evalIslah
      TrLaw.Reasoning.PartialClaimAmendmentDefeasible.r_separateRights
      TrLaw.Reasoning.PartialClaimAmendmentDefeasible.witnessPostRemandIslahWithoutInvestigation
    let pcaFiling := TrLaw.Reasoning.PartialClaimAmendmentDefeasible.evalPartialActionFilingM109
      TrLaw.Reasoning.PartialClaimAmendmentDefeasible.witnessPost7589PartialFilingNoWaiver
    let pcaSecond := TrLaw.Reasoning.PartialClaimAmendmentDefeasible.evalM109_4ClaimIncrease
      TrLaw.Reasoning.PartialClaimAmendmentDefeasible.r_separateRights
      TrLaw.Reasoning.PartialClaimAmendmentDefeasible.witnessPost7589SecondM109_4Increase

    -- Module M: FraudulentConveyanceDefeasible
    let fcvLookback := TrLaw.Reasoning.FraudulentConveyanceDefeasible.evalFraudulentConveyance
      TrLaw.Reasoning.FraudulentConveyanceDefeasible.r_orthodox
      TrLaw.Reasoning.FraudulentConveyanceDefeasible.witnessM278OutsideOneYearWithinM284FiveYear
    let fcvCashCap := TrLaw.Reasoning.FraudulentConveyanceDefeasible.evalRestitutionM283
      TrLaw.Reasoning.FraudulentConveyanceDefeasible.witnessM283CashExceedsClaim
    let fcvTitle := TrLaw.Reasoning.FraudulentConveyanceDefeasible.evalRestitutionM283
      TrLaw.Reasoning.FraudulentConveyanceDefeasible.witnessM283RequiresTitleChange

    -- Module N: SuretySpousalConsentAvalDefeasible
    let surValid := TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.evalPersonalSecurity
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.r_bindingIbbgk2018
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.witnessValidMarriedSimpleSurety
    let surNoConsent := TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.evalPersonalSecurity
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.r_bindingIbbgk2018
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.witnessSuretyMissingSpousalConsent
    let surAval := TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.evalPersonalSecurity
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.r_bindingIbbgk2018
      TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.witnessMarriedAvalWithoutSpousalConsent

    -- Module O: ProvisionalAttachmentDefeasible
    let paPledged := TrLaw.Reasoning.ProvisionalAttachmentDefeasible.evalEligibility
      TrLaw.Reasoning.ProvisionalAttachmentDefeasible.r_orthodox {
        isMonetaryClaim := .yes
        securedByPledge := .yes
        pledgeClearlyInsufficientForBalance := .no
        debtMatured := .yes
        approxProofOfClaim := .yes
      }
    let paUnmatured := TrLaw.Reasoning.ProvisionalAttachmentDefeasible.evalEligibility
      TrLaw.Reasoning.ProvisionalAttachmentDefeasible.r_orthodox {
        isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .no
        approxProofOfClaim := .yes
        noFixedDomicile := .no
        evasionPurposeToEscapeObligations := .yes
        concealmentFlightOrCreditorRightsFraudAct := .yes
        attachmentActuallyLevied := .yes
      }
    let paAccelSurety := TrLaw.Reasoning.ProvisionalAttachmentDefeasible.evalAccelerationClaim paUnmatured .surety
    let paLapse261 := TrLaw.Reasoning.ProvisionalAttachmentDefeasible.evalComplementaryLifecycle {
        context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 12⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 13⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 15⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := TrLaw.Reasoning.ProvisionalAttachmentDefeasible.noLapseTriggers
      }

    -- Module P: ForeignJudgmentRecognitionDefeasible
    let fjrRecogNoRecip := TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.evalForeignJudgmentRequest
      TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.r_orthodox {
        requestKind := .recognitionTanima
        decisionKind := .civilCourtJudgment
        finalUnderForeignLaw := .yes
        treatyOrStatutoryReciprocity := .no
        deFactoReciprocityStatus := .absent
        inTurkishExclusiveJurisdiction := .no
        exorbitantJurisdiction := .no
        defendantObjectedExorbitantJurisdiction := .no
        manifestlyContraryToPublicOrder := .no
        defenseRightsViolatedUnderForeignLaw := .no
        defendantObjectedDefenseRights := .no
      }
    let fjrEnfNoRecip := TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.evalForeignJudgmentRequest
      TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.r_orthodox {
        requestKind := .enforcementTenfiz
        decisionKind := .civilCourtJudgment
        finalUnderForeignLaw := .yes
        containsExecutableOrder := .yes
        treatyOrStatutoryReciprocity := .no
        deFactoReciprocityStatus := .absent
        inTurkishExclusiveJurisdiction := .no
        exorbitantJurisdiction := .no
        defendantObjectedExorbitantJurisdiction := .no
        manifestlyContraryToPublicOrder := .no
        defenseRightsViolatedUnderForeignLaw := .no
        defendantObjectedDefenseRights := .no
      }
    let fjrRetro := TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.evalResJudicataTemporalEffect {
        foreignFinalizationDate := ⟨2024, 3, 15⟩
        turkishDecisionDate := ⟨2026, 6, 20⟩
        queryDate := ⟨2025, 1, 10⟩
        recognitionOrEnforcementGranted := .yes
      }

    let optStatusStr : Option StatusTag → String
      | some s => statusTagStr s
      | none   => "outside_scope"

    let verdictReasonsJson (v : Verdict) : String :=
      jsonStrList (v.violations ++ v.uncertain.map uncertaintyStr ++ v.collisions.map collisionStr)

    let optVerdictReasonsJson : Option Verdict → String
      | some v => verdictReasonsJson v
      | none   => "[]"

    let optDateStr : Option SimpleDate → String
      | some d => s!"{d.year}-{if d.month < 10 then "0" else ""}{d.month}-{if d.day < 10 then "0" else ""}{d.day}"
      | none   => "none"

    [
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.DefeasibleDeontic\", \"statute\": \"Deontic / Hohfeld / Dung Grounded Fixpoint\", \"readingSpaceSize\": 1, \"cases\": [\{\"id\": \"DD-REINST\", \"labelTr\": \"Yeniden canlanma (A -> B -> C)\", \"labelEn\": \"Reinstatement chain (A -> B -> C)\", \"status\": \"{statusTagStr ddReinst.status}\", \"reasons\": {verdictReasonsJson ddReinst}, \"detail\": \"violations={ddReinst.violations.length}\"}, \{\"id\": \"DD-CYCLE4\", \"labelTr\": \"4lu yenme dongusu (A->B->C->D->A)\", \"labelEn\": \"4-rule defeat cycle (A->B->C->D->A)\", \"status\": \"{statusTagStr ddCyc.status}\", \"reasons\": {verdictReasonsJson ddCyc}, \"detail\": \"collisions={ddCyc.collisions.length}\"}, \{\"id\": \"DD-UNCRT-DEF\", \"labelTr\": \"Kesin kabul edilen kuralin yendigi belirsiz ara kural (X -> U -> A)\", \"labelEn\": \"Uncertain intermediary defeated by accepted rule (X -> U -> A)\", \"status\": \"{statusTagStr ddDefeatedUnc.status}\", \"reasons\": {verdictReasonsJson ddDefeatedUnc}, \"detail\": \"violations={ddDefeatedUnc.violations.length}, uncertain={ddDefeatedUnc.uncertain.length}\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.LaborTerminationDefeasible\", \"statute\": \"4857 m. 18-26 + 7036 m. 3\", \"readingSpaceSize\": {TrLaw.Reasoning.LaborTerminationDefeasible.allReadings.length}, \"cases\": [\{\"id\": \"LAB-M26-6D\", \"labelTr\": \"4857 m. 26/1 alti is gunu hak dusumu (maddi cikar olsa bile)\", \"labelEn\": \"Law 4857 Art. 26/1 6-workday forfeiture (even with material benefit)\", \"status\": \"{optStatusStr labM26.status?}\", \"reasons\": {optVerdictReasonsJson labM26.verdict?}, \"detail\": \"workingDays=7\"}, \{\"id\": \"LAB-M18-OT\", \"labelTr\": \"4857 m. 18/1 gecerli neden acik doku korunumu\", \"labelEn\": \"Law 4857 Art. 18/1 valid-cause open-texture boundary\", \"status\": \"{optStatusStr labOpen.status?}\", \"reasons\": {optVerdictReasonsJson labOpen.verdict?}, \"detail\": \"substantiveCause=unknown\"}, \{\"id\": \"LAB-M20-HOL\", \"labelTr\": \"4857 m. 20/1 + HMK m. 93 tatil uzamali 2 hafta (23 Nisan -> 24 Nisan)\", \"labelEn\": \"Law 4857 Art. 20/1 + HMK Art. 93 holiday rollover (Apr 23 -> Apr 24)\", \"status\": \"{statusTagStr labMed.status}\", \"reasons\": {verdictReasonsJson labMed}, \"detail\": \"deadline=2026-04-24\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ContractsObligationsDefeasible\", \"statute\": \"6098 TBK m. 20-28, 92-93, 115, 138 + 6502 TKHK m. 5 + 6102 TTK m. 18/2\", \"readingSpaceSize\": {TrLaw.Reasoning.ContractsObligationsDefeasible.allContractReadings.length}, \"cases\": [\{\"id\": \"CON-M115-1\", \"labelTr\": \"TBK m. 115/1 tacirler arasi agir kusur sorumsuzluk yasagi\", \"labelEn\": \"TBK Art. 115/1 gross-negligence waiver bar between merchants\", \"status\": \"{statusTagStr conM115.status}\", \"reasons\": {verdictReasonsJson conM115}, \"detail\": \"all 16 readings\"}, \{\"id\": \"CON-TKHK-M5\", \"labelTr\": \"6502 TKHK m. 5/1 tekil sozlesmede tuketici haksiz sarti\", \"labelEn\": \"Law 6502 Art. 5/1 single-contract unfair consumer term\", \"status\": \"{statusTagStr conM5.status}\", \"reasons\": {verdictReasonsJson conM5}, \"detail\": \"consumerNonGikM5Track\"}, \{\"id\": \"CON-M28-93\", \"labelTr\": \"TBK m. 28/2 + m. 93 23 Nisan tatil uzamasi\", \"labelEn\": \"TBK Art. 28/2 + Art. 93 Apr 23 holiday rollover\", \"status\": \"{statusTagStr conM28Holiday.status}\", \"reasons\": {verdictReasonsJson conM28Holiday}, \"detail\": \"2024-04-23 -> 2025-04-24\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.AdminJudicialReviewDefeasible\", \"statute\": \"2577 IYUK m. 2, 11-15, 27 + 2709 AY m. 125/4-6\", \"readingSpaceSize\": {TrLaw.Reasoning.AdminJudicialReviewDefeasible.allAdminReadings.length}, \"cases\": [\{\"id\": \"ADM-AY125-4\", \"labelTr\": \"AY m. 125/4 ve IYUK m. 2/2 yerindelik denetimi yasagi\", \"labelEn\": \"Const. Art. 125/4 & IYUK Art. 2/2 expediency review bar\", \"status\": \"{statusTagStr admMerit.verdict.status}\", \"reasons\": {verdictReasonsJson admMerit.verdict}, \"detail\": \"merit substitution barred\"}, \{\"id\": \"ADM-M27-1PR\", \"labelTr\": \"IYUK m. 27/2 tek kosulla YD verilemez\", \"labelEn\": \"IYUK Art. 27/2 single-prong stay denied\", \"status\": \"{statusTagStr admStaySingle.verdict.status}\", \"reasons\": {verdictReasonsJson admStaySingle.verdict}, \"detail\": \"harm=no, illegality=yes\"}, \{\"id\": \"ADM-M27-DEF\", \"labelTr\": \"IYUK m. 27/2 savunma alinmadan ret degil savunma bekleme\", \"labelEn\": \"IYUK Art. 27/2 awaiting defense (not denial) when prongs hold\", \"status\": \"{statusTagStr admStayWait.verdict.status}\", \"reasons\": {verdictReasonsJson admStayWait.verdict}, \"detail\": \"awaitingDefenseBeforeStayDecision\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.HumanRightsIndividualAppDefeasible\", \"statute\": \"2709 AY m. 15, 90/5, 148 + 6216 m. 45-51 + CMK m. 311 + HMK m. 377\", \"readingSpaceSize\": {TrLaw.Reasoning.HumanRightsIndividualAppDefeasible.allHrReadings.length}, \"cases\": [\{\"id\": \"HR-AY15-CORE\", \"labelTr\": \"AY m. 15/2 OHAL'de dahi dokunulamaz cekirdek hak ihlali\", \"labelEn\": \"Const. Art. 15/2 non-derogable core right even in OHAL\", \"status\": \"{statusTagStr hrCoreOhal.status}\", \"reasons\": {verdictReasonsJson hrCoreOhal}, \"detail\": \"forumInternum in stateOfEmergency\"}, \{\"id\": \"HR-6216-EXH\", \"labelTr\": \"6216 m. 45/2 olagan basvuru yollari tuketilmeden bireysel basvuru\", \"labelEn\": \"Law 6216 Art. 45/2 domestic remedies not exhausted\", \"status\": \"{statusTagStr hrUnexhausted.status}\", \"reasons\": {verdictReasonsJson hrUnexhausted}, \"detail\": \"ordinaryRemediesExhausted=false\"}, \{\"id\": \"HR-6216-ADM\", \"labelTr\": \"6216 m. 45-48 suresinde ve kosullari tamam bireysel basvuru\", \"labelEn\": \"Law 6216 Arts. 45-48 timely and admissible application\", \"status\": \"{statusTagStr hrTimely.status}\", \"reasons\": {verdictReasonsJson hrTimely}, \"detail\": \"10d filing, all gates met\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible\", \"statute\": \"4721 TMK m. 1-4 + 6102 TTK m. 1/2 + 5237 TCK m. 2 + 5326 m. 4 + 2797 m. 45/5 + 2575 m. 40/4\", \"readingSpaceSize\": {TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible.allMethodologyReadings.length}, \"cases\": [\{\"id\": \"GAP-TCK2\", \"labelTr\": \"TCK m. 2/3 ceza hukukunda kiyas yasagi\", \"labelEn\": \"TCK Art. 2/3 prohibition of criminal analogy\", \"status\": \"{statusTagStr gapCrimAnalogy.verdict.status}\", \"reasons\": {verdictReasonsJson gapCrimAnalogy.verdict}, \"detail\": \"crimeOrPenaltyNorm analogy barred\"}, \{\"id\": \"GAP-TMK1\", \"labelTr\": \"TMK m. 1/2 kanun ve orf-adet boslugunda hakimin hukuk yaratmasi\", \"labelEn\": \"TMK Art. 1/2 judicial lawmaking in true civil gap\", \"status\": \"{statusTagStr gapCivilJudge.verdict.status}\", \"reasons\": {verdictReasonsJson gapCivilJudge.verdict}, \"detail\": \"customaryLawExists=no\"}, \{\"id\": \"GAP-HGK\", \"labelTr\": \"2797 m. 45/5 genel HGK karari IBK gibi genel baglayici sayilamaz\", \"labelEn\": \"Law 2797 Art. 45/5 general HGK ruling is not IBK-binding\", \"status\": \"{statusTagStr gapHgkClaim.verdict.status}\", \"reasons\": {verdictReasonsJson gapHgkClaim.verdict}, \"detail\": \"falseGeneralBindingClaim\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.CommercialCorporateTaxDefeasible\", \"statute\": \"6102 TTK m. 18/3, 82, 418-447, 1186-1188 + 213 VUK m. 114, 253, 344 + 3065 KDV m. 28-29\", \"readingSpaceSize\": 4, \"cases\": [\{\"id\": \"COM-TTK421\", \"labelTr\": \"TTK m. 421/1 esas sozlesme degisikliginde nisap dusurulemez\", \"labelEn\": \"TTK Art. 421/1 charter amendment quorum cannot be lowered\", \"status\": \"{statusTagStr comQuorum.resolutionQuorumValidity.status}\", \"reasons\": {verdictReasonsJson comQuorum.resolutionQuorumValidity}, \"detail\": \"30% present vs 50% statutory floor\"}, \{\"id\": \"COM-VUK114\", \"labelTr\": \"VUK m. 114 bes yillik tarh zamanasimi asimi\", \"labelEn\": \"VUK Art. 114 five-year tax assessment prescription\", \"status\": \"{statusTagStr comVuk114.status}\", \"reasons\": {verdictReasonsJson comVuk114}, \"detail\": \"2020 event notified 2026-01-05\"}, \{\"id\": \"COM-TTK18\", \"labelTr\": \"TTK m. 18/3 baskin ispat sarti okumasinda e-posta fesih bildirimi\", \"labelEn\": \"TTK Art. 18/3 email notice under dominant proof-condition reading\", \"status\": \"{statusTagStr comM18_3.status}\", \"reasons\": {verdictReasonsJson comM18_3}, \"detail\": \"r_dominant proofConditionOnly\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible\", \"statute\": \"6502 TKHK m. 8-12, 48 + 6098 TBK m. 72, 151-166, 344 + 5846 FSEK m. 27, 31, 35, 38\", \"readingSpaceSize\": {TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible.allPrivateLawReadings.length}, \"cases\": [\{\"id\": \"CLP-TKHK48\", \"labelTr\": \"6502 m. 48 on bilgilendirme eksikse 30. gunde cayma hakki surer\", \"labelEn\": \"Law 6502 Art. 48 day-30 withdrawal valid if notice omitted\", \"status\": \"{statusTagStr clpWithdraw.status}\", \"reasons\": {verdictReasonsJson clpWithdraw}, \"detail\": \"1-year extended withdrawal window\"}, \{\"id\": \"CLP-TBK344\", \"labelTr\": \"TBK m. 344 TUFE 12 aylik ortalama tavanini asan kira artisi\", \"labelEn\": \"TBK Art. 344 rent renewal exceeding 12-month CPI cap\", \"status\": \"{statusTagStr clpLease.status}\", \"reasons\": {verdictReasonsJson clpLease}, \"detail\": \"cap breach blocked\"}, \{\"id\": \"CLP-FSEK31\", \"labelTr\": \"5846 FSEK m. 31 resmi mevzuat ve karar metinlerinin serbest kullanimi\", \"labelEn\": \"FSEK Art. 31 free use of official statutes and court decisions\", \"status\": \"{statusTagStr clpFsek.status}\", \"reasons\": {verdictReasonsJson clpFsek}, \"detail\": \"officialLegislation exception\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ExecutionEnforcementDefeasible\", \"statute\": \"2004 IIK m. 16, 19, 62-72, 82-83/a\", \"readingSpaceSize\": {TrLaw.Reasoning.ExecutionEnforcementDefeasible.allExecutionReadings.length}, \"cases\": [\{\"id\": \"EXE-M62-LATE\", \"labelTr\": \"IIK m. 62 yedi gunu asan odeme emri itirazi takibi durdurmaz\", \"labelEn\": \"IIK Art. 62 late payment-order objection does not stay enforcement\", \"status\": \"{statusTagStr exeLateObj.verdict.status}\", \"reasons\": {verdictReasonsJson exeLateObj.verdict}, \"detail\": \"2026-04-01 -> 2026-04-10 (9d)\"}, \{\"id\": \"EXE-M62-OK\", \"labelTr\": \"IIK m. 62 yedi gun icinde borca itiraz takibi tamamen durdurur\", \"labelEn\": \"IIK Art. 62 timely full-debt objection stays enforcement\", \"status\": \"{statusTagStr exeTimelyObj.verdict.status}\", \"reasons\": {verdictReasonsJson exeTimelyObj.verdict}, \"detail\": \"2026-04-01 -> 2026-04-08 (7d)\"}, \{\"id\": \"EXE-M83A\", \"labelTr\": \"IIK m. 83/a hacizden once haczedilmezlikten feragat gecersizdir\", \"labelEn\": \"IIK Art. 83/a prior waiver of homestead exemption is void\", \"status\": \"{statusTagStr exeWaiver.verdict.status}\", \"reasons\": {verdictReasonsJson exeWaiver.verdict}, \"detail\": \"timing=beforeSeizure\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.CivilProcedureRemediesDefeasible\", \"statute\": \"6100 HMK m. 114-115, 303, 341-366 (7589/25), 394-397, 439 + 4686 MTK m. 15/A\", \"readingSpaceSize\": {TrLaw.Reasoning.CivilProcedureRemediesDefeasible.allCivilReadings.length}, \"cases\": [\{\"id\": \"CIV-M303\", \"labelTr\": \"HMK m. 114/1-i ve m. 303 uclu ozdeslikte kesin hukum engeli\", \"labelEn\": \"HMK Arts. 114/1-i & 303 triple-identity res judicata bar\", \"status\": \"{statusTagStr civResJud.verdict.status}\", \"reasons\": {verdictReasonsJson civResJud.verdict}, \"detail\": \"priorFinalJudgment\"}, \{\"id\": \"CIV-M397\", \"labelTr\": \"HMK m. 397 iki haftada esas dava acilmazsa tedbir kendiliginden kalkar\", \"labelEn\": \"HMK Art. 397 interim injunction lapses after 2 weeks without main suit\", \"status\": \"{statusTagStr civM397Lapse.verdict.status}\", \"reasons\": {verdictReasonsJson civM397Lapse.verdict}, \"detail\": \"2026-03-02 -> 2026-03-20\"}, \{\"id\": \"CIV-M439\", \"labelTr\": \"HMK m. 439 hakem karari salt esasa iliskin hata ile iptal edilemez\", \"labelEn\": \"HMK Art. 439 arbitral award cannot be annulled on pure merits error\", \"status\": \"{statusTagStr civArbMerits.verdict.status}\", \"reasons\": {verdictReasonsJson civArbMerits.verdict}, \"detail\": \"meritsErrorOnly=true\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ConcordatStayDefeasible\", \"statute\": \"2004 IIK m. 206, 288-297 (AYM K.2024/97), 308/c + 6098 TBK m. 585\", \"readingSpaceSize\": {TrLaw.Reasoning.ConcordatStayDefeasible.allConcordatReadings.length}, \"cases\": [\{\"id\": \"CNC-M295-C\", \"labelTr\": \"IIK m. 295 konkordato muhletinde rehinli malda muhafaza yasagi\", \"labelEn\": \"IIK Art. 295 custody measure barred on pledged asset during moratorium\", \"status\": \"{statusTagStr cncPledgeCustody.verdict.status}\", \"reasons\": {verdictReasonsJson cncPledgeCustody.verdict}, \"detail\": \"definitive moratorium\"}, \{\"id\": \"CNC-M295-S\", \"labelTr\": \"IIK m. 295 mahkeme izni olmadan rehinli mal satisi yasagi\", \"labelEn\": \"IIK Art. 295 sale of pledged asset barred without court leave\", \"status\": \"{statusTagStr cncPledgeSale.verdict.status}\", \"reasons\": {verdictReasonsJson cncPledgeSale.verdict}, \"detail\": \"courtPermissionGranted=no\"}, \{\"id\": \"CNC-TBK585\", \"labelTr\": \"TBK m. 585/1-4 konkordato muhleti adi kefile dogrudan basvuruyu acar\", \"labelEn\": \"TBK Art. 585/1-4 moratorium opens direct recourse against simple surety\", \"status\": \"{statusTagStr cncSurety.verdict.status}\", \"reasons\": {verdictReasonsJson cncSurety.verdict}, \"detail\": \"temporary moratorium lifts defenses\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.PartialClaimAmendmentDefeasible\", \"statute\": \"6100 HMK m. 107, 109 (7589/19-20), 176-177, 448 + 7589 Gecici m. 1/10\", \"readingSpaceSize\": {TrLaw.Reasoning.PartialClaimAmendmentDefeasible.allPartialAmendmentReadings.length}, \"cases\": [\{\"id\": \"PCA-M177\", \"labelTr\": \"HMK m. 177/2 bozma sonrasi tahkikat yapilmadan islah yasagi\", \"labelEn\": \"HMK Art. 177/2 post-remand islah barred without investigation step\", \"status\": \"{statusTagStr pcaRemand.verdict.status}\", \"reasons\": {verdictReasonsJson pcaRemand.verdict}, \"detail\": \"witnessPostRemandIslahWithoutInvestigation\"}, \{\"id\": \"PCA-M109-1\", \"labelTr\": \"7589 sonrasi HMK m. 109 kismi dava kalan alacaktan feragat sayilmaz\", \"labelEn\": \"Post-Law 7589 HMK Art. 109 partial action does not waive remainder\", \"status\": \"{statusTagStr pcaFiling.verdict.status}\", \"reasons\": {verdictReasonsJson pcaFiling.verdict}, \"detail\": \"remainderWaived={pcaFiling.remainderWaived}\"}, \{\"id\": \"PCA-M109-4\", \"labelTr\": \"7589 sonrasi HMK m. 109/4 ikinci kismi talep artirimi yasagi\", \"labelEn\": \"Post-Law 7589 HMK Art. 109/4 second partial-claim increase barred\", \"status\": \"{statusTagStr pcaSecond.verdict.status}\", \"reasons\": {verdictReasonsJson pcaSecond.verdict}, \"detail\": \"one-time increase limit\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.FraudulentConveyanceDefeasible\", \"statute\": \"2004 IIK m. 277, 278 (7571/2), 279, 280, 283, 284\", \"readingSpaceSize\": {TrLaw.Reasoning.FraudulentConveyanceDefeasible.allConveyanceReadings.length}, \"cases\": [\{\"id\": \"FCV-M278\", \"labelTr\": \"7571/2 sonrasi IIK m. 278 bir yillik geriye donuk sinir asimi (m. 284 icinde olsa bile)\", \"labelEn\": \"Post-Law 7571/2 IIK Art. 278 1-year lookback exceeded despite Art. 284\", \"status\": \"{statusTagStr fcvLookback.overallVerdict.status}\", \"reasons\": {verdictReasonsJson fcvLookback.overallVerdict}, \"detail\": \"m. 278 vs m. 284 separation\"}, \{\"id\": \"FCV-M283-C\", \"labelTr\": \"IIK m. 283/2 nakdi tazminat alacaklinin alacagini asamaz\", \"labelEn\": \"IIK Art. 283/2 cash restitution cannot exceed creditor claim\", \"status\": \"{statusTagStr fcvCashCap.status}\", \"reasons\": {verdictReasonsJson fcvCashCap}, \"detail\": \"claim cap enforced\"}, \{\"id\": \"FCV-M283-T\", \"labelTr\": \"IIK m. 283/1 tasarrufun iptali tapu tashihi olmadan cebri icra verir\", \"labelEn\": \"IIK Art. 283/1 avoidance grants execution without title transfer\", \"status\": \"{statusTagStr fcvTitle.status}\", \"reasons\": {verdictReasonsJson fcvTitle}, \"detail\": \"title rectification prohibited\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible\", \"statute\": \"6098 TBK m. 582-585, 590/1, 603 + 6102 TTK m. 700-702 + Yargitay IBBGK 2018/5\", \"readingSpaceSize\": {TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible.allSuretyAvalReadings.length}, \"cases\": [\{\"id\": \"SUR-M583-OK\", \"labelTr\": \"TBK m. 583-584 el yazisi ve es rizasi tam evli adi kefalet\", \"labelEn\": \"TBK Arts. 583-584 valid married simple surety with consent\", \"status\": \"{statusTagStr surValid.verdict.status}\", \"reasons\": {verdictReasonsJson surValid.verdict}, \"detail\": \"all formal & consent gates met\"}, \{\"id\": \"SUR-M584-NO\", \"labelTr\": \"TBK m. 584 istisna disinda es rizasi olmadan kefalet gecersizdir\", \"labelEn\": \"TBK Art. 584 surety void without non-exempt spousal consent\", \"status\": \"{statusTagStr surNoConsent.verdict.status}\", \"reasons\": {verdictReasonsJson surNoConsent.verdict}, \"detail\": \"missing spousal consent\"}, \{\"id\": \"SUR-AVAL\", \"labelTr\": \"Yargitay IBBGK 2018/5 avalde TBK m. 584 es rizasi aranmaz\", \"labelEn\": \"Yargitay IBBGK 2018/5 aval does not require TBK Art. 584 consent\", \"status\": \"{statusTagStr surAval.verdict.status}\", \"reasons\": {verdictReasonsJson surAval.verdict}, \"detail\": \"binding IBBGK 2018/5\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ProvisionalAttachmentDefeasible\", \"statute\": \"2004 IIK m. 19, 257, 258/1, 261, 264, 265\", \"readingSpaceSize\": {TrLaw.Reasoning.ProvisionalAttachmentDefeasible.allAttachmentReadings.length}, \"cases\": [\{\"id\": \"PA-M257-PLG\", \"labelTr\": \"IIK m. 257/1 rehinle temin edilmis alacakta ihtiyati haciz engeli\", \"labelEn\": \"IIK Art. 257/1 pledged monetary debt barred from provisional attachment\", \"status\": \"{statusTagStr paPledged.verdict.status}\", \"reasons\": {verdictReasonsJson paPledged.verdict}, \"detail\": \"securedByPledge=yes\"}, \{\"id\": \"PA-M257-ACC\", \"labelTr\": \"IIK m. 257/3 vadesi gelmemis alacakta muacceliyet kefile sirayet etmez\", \"labelEn\": \"IIK Art. 257/3 unmatured acceleration does not extend to surety\", \"status\": \"{statusTagStr paAccelSurety.status}\", \"reasons\": {verdictReasonsJson paAccelSurety}, \"detail\": \"debtor-only acceleration\"}, \{\"id\": \"PA-M261-10D\", \"labelTr\": \"IIK m. 261 on gun icinde infaz istenmezse karar kendiliginden kalkar\", \"labelEn\": \"IIK Art. 261 order lapses if execution not requested within 10 days\", \"status\": \"{statusTagStr paLapse261.overallVerdict.status}\", \"reasons\": {verdictReasonsJson paLapse261.overallVerdict}, \"detail\": \"2026-06-01 -> 2026-06-12 (11d)\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible\", \"statute\": \"5718 MOHUK m. 50, 54-56, 58-59 + 5490 m. 27/A-3 + Yargitay IBBGK 2012/1\", \"readingSpaceSize\": {TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible.allMohukReadings.length}, \"cases\": [\{\"id\": \"FJR-M58-REC\", \"labelTr\": \"MOHUK m. 58/1 c.2 tanimada karsiliklilik sarti aranmaz\", \"labelEn\": \"MOHUK Art. 58/1 s.2 reciprocity not required for recognition\", \"status\": \"{statusTagStr fjrRecogNoRecip.verdict.status}\", \"reasons\": {verdictReasonsJson fjrRecogNoRecip.verdict}, \"detail\": \"recognitionTanima, reciprocity=no\"}, \{\"id\": \"FJR-M54-ENF\", \"labelTr\": \"MOHUK m. 54/1-a karsiliklilik yoksa tenfiz reddedilir\", \"labelEn\": \"MOHUK Art. 54/1-a enforcement denied without reciprocity\", \"status\": \"{statusTagStr fjrEnfNoRecip.verdict.status}\", \"reasons\": {verdictReasonsJson fjrEnfNoRecip.verdict}, \"detail\": \"enforcementTenfiz, reciprocity=no\"}, \{\"id\": \"FJR-M59-RET\", \"labelTr\": \"MOHUK m. 59 kesin hukum etkisi yabanci karar kesinlesme anindan baslar\", \"labelEn\": \"MOHUK Art. 59 res judicata operates retroactively from foreign finality\", \"status\": \"{statusTagStr fjrRetro.verdict.status}\", \"reasons\": {verdictReasonsJson fjrRetro.verdict}, \"detail\": \"effectiveStart={optDateStr fjrRetro.effectiveStartDate}\"}]}"
    ]

  "{\n" ++
  "  \"source\": \"lake exe trlaw reasoning\",\n" ++
  "  \"leanVersion\": \"4.36.0\",\n" ++
  "  \"dimensions\": {\"readings\": 16, \"scenarios\": 4, \"profiles\": 4, \"totalCells\": " ++ toString matrixRows.length ++ "},\n" ++
  "  \"admissibleReadings\": [\"1101\", \"1111\"],\n" ++
  "  \"uniqueCompliantProfile\": \"p4\",\n" ++
  "  \"sensitivityWitnesses\": [\n" ++ String.intercalate ",\n" witnesses ++ "\n  ],\n" ++
  "  \"constitutionalAndCriminalCases\": [\n" ++ String.intercalate ",\n" constitutionalCases ++ "\n  ],\n" ++
  "  \"expandedReasoningModules\": [\n" ++ String.intercalate ",\n" expandedModules ++ "\n  ],\n" ++
  "  \"matrix\": [\n" ++ String.intercalate ",\n" matrixRows ++ "\n  ]\n" ++
  "}"

end TrLaw.Reasoning.Export

/-
  TrLaw/Reasoning/Export.lean
  Route C (`TrLaw.Reasoning.*`) icin JSON dis aktarim (`lake exe trlaw reasoning`)
  ve 40 yapisal parite vektoru (`R01`..`R40`, `lake exe trlaw golden`) serilestiricisi.
-/

import TrLaw.Reasoning.Verdict
import TrLaw.Reasoning.Kvkk5651Readings
import TrLaw.Reasoning.NormHierarchyTemporal
import TrLaw.Reasoning.DefeasibleDeontic
import TrLaw.Reasoning.LaborTerminationDefeasible
import TrLaw.Reasoning.ContractsObligationsDefeasible
import TrLaw.Reasoning.AdminJudicialReviewDefeasible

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

/-- 40 yapisal Route C parite vektoru (`R01`..`R40`). -/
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

    let optStatusStr : Option StatusTag → String
      | some s => statusTagStr s
      | none   => "outside_scope"

    [
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.DefeasibleDeontic\", \"statute\": \"Deontic / Hohfeld / Dung Grounded Fixpoint\", \"readingSpaceSize\": 1, \"cases\": [\{\"id\": \"DD-REINST\", \"labelTr\": \"Yeniden canlanma (A -> B -> C)\", \"labelEn\": \"Reinstatement chain (A -> B -> C)\", \"status\": \"{statusTagStr ddReinst.status}\", \"detail\": \"violations={ddReinst.violations.length}\"}, \{\"id\": \"DD-CYCLE4\", \"labelTr\": \"4lu yenme dongusu (A->B->C->D->A)\", \"labelEn\": \"4-rule defeat cycle (A->B->C->D->A)\", \"status\": \"{statusTagStr ddCyc.status}\", \"detail\": \"collisions={ddCyc.collisions.length}\"}, \{\"id\": \"DD-UNCRT-DEF\", \"labelTr\": \"Kesin kabul edilen kuralin yendigi belirsiz ara kural (X -> U -> A)\", \"labelEn\": \"Uncertain intermediary defeated by accepted rule (X -> U -> A)\", \"status\": \"{statusTagStr ddDefeatedUnc.status}\", \"detail\": \"violations={ddDefeatedUnc.violations.length}, uncertain={ddDefeatedUnc.uncertain.length}\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.LaborTerminationDefeasible\", \"statute\": \"4857 m. 18-26 + 7036 m. 3\", \"readingSpaceSize\": {TrLaw.Reasoning.LaborTerminationDefeasible.allReadings.length}, \"cases\": [\{\"id\": \"LAB-M26-6D\", \"labelTr\": \"4857 m. 26/1 alti is gunu hak dusumu (maddi cikar olsa bile)\", \"labelEn\": \"Law 4857 Art. 26/1 6-workday forfeiture (even with material benefit)\", \"status\": \"{optStatusStr labM26.status?}\", \"detail\": \"workingDays=7\"}, \{\"id\": \"LAB-M18-OT\", \"labelTr\": \"4857 m. 18/1 gecerli neden acik doku korunumu\", \"labelEn\": \"Law 4857 Art. 18/1 valid-cause open-texture boundary\", \"status\": \"{optStatusStr labOpen.status?}\", \"detail\": \"substantiveCause=unknown\"}, \{\"id\": \"LAB-M20-HOL\", \"labelTr\": \"4857 m. 20/1 + HMK m. 93 tatil uzamali 2 hafta (23 Nisan -> 24 Nisan)\", \"labelEn\": \"Law 4857 Art. 20/1 + HMK Art. 93 holiday rollover (Apr 23 -> Apr 24)\", \"status\": \"{statusTagStr labMed.status}\", \"detail\": \"deadline=2026-04-24\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.ContractsObligationsDefeasible\", \"statute\": \"6098 TBK m. 20-28, 92-93, 115, 138 + 6502 TKHK m. 5 + 6102 TTK m. 18/2\", \"readingSpaceSize\": {TrLaw.Reasoning.ContractsObligationsDefeasible.allContractReadings.length}, \"cases\": [\{\"id\": \"CON-M115-1\", \"labelTr\": \"TBK m. 115/1 tacirler arasi agir kusur sorumsuzluk yasagi\", \"labelEn\": \"TBK Art. 115/1 gross-negligence waiver bar between merchants\", \"status\": \"{statusTagStr conM115.status}\", \"detail\": \"all 16 readings\"}, \{\"id\": \"CON-TKHK-M5\", \"labelTr\": \"6502 TKHK m. 5/1 tekil sozlesmede tuketici haksiz sarti\", \"labelEn\": \"Law 6502 Art. 5/1 single-contract unfair consumer term\", \"status\": \"{statusTagStr conM5.status}\", \"detail\": \"consumerNonGikM5Track\"}, \{\"id\": \"CON-M28-93\", \"labelTr\": \"TBK m. 28/2 + m. 93 23 Nisan tatil uzamasi\", \"labelEn\": \"TBK Art. 28/2 + Art. 93 Apr 23 holiday rollover\", \"status\": \"{statusTagStr conM28Holiday.status}\", \"detail\": \"2024-04-23 -> 2025-04-24\"}]}",
      s!"    \{\"moduleId\": \"TrLaw.Reasoning.AdminJudicialReviewDefeasible\", \"statute\": \"2577 IYUK m. 2, 11-15, 27 + 2709 AY m. 125/4-6\", \"readingSpaceSize\": {TrLaw.Reasoning.AdminJudicialReviewDefeasible.allAdminReadings.length}, \"cases\": [\{\"id\": \"ADM-AY125-4\", \"labelTr\": \"AY m. 125/4 ve IYUK m. 2/2 yerindelik denetimi yasagi\", \"labelEn\": \"Const. Art. 125/4 & IYUK Art. 2/2 expediency review bar\", \"status\": \"{statusTagStr admMerit.verdict.status}\", \"detail\": \"merit substitution barred\"}, \{\"id\": \"ADM-M27-1PR\", \"labelTr\": \"IYUK m. 27/2 tek kosulla YD verilemez\", \"labelEn\": \"IYUK Art. 27/2 single-prong stay denied\", \"status\": \"{statusTagStr admStaySingle.verdict.status}\", \"detail\": \"harm=no, illegality=yes\"}, \{\"id\": \"ADM-M27-DEF\", \"labelTr\": \"IYUK m. 27/2 savunma alinmadan ret degil savunma bekleme\", \"labelEn\": \"IYUK Art. 27/2 awaiting defense (not denial) when prongs hold\", \"status\": \"{statusTagStr admStayWait.verdict.status}\", \"detail\": \"awaitingDefenseBeforeStayDecision\"}]}"
    ]

  "{\n" ++
  "  \"source\": \"lake exe trlaw reasoning\",\n" ++
  "  \"leanVersion\": \"4.36.0\",\n" ++
  "  \"dimensions\": {\"readings\": 16, \"scenarios\": 4, \"profiles\": 4, \"totalCells\": " ++ toString matrixRows.length ++ "},\n" ++
  "  \"admissibleReadings\": [\"1101\", \"1111\"],\n" ++
  "  \"uniqueCompliantProfile\": \"p4\",\n" ++
  "  \"sensitivityWitnesses\": [\n" ++ String.intercalate ",\n" witnesses ++ "\n  ],\n" ++
  "  \"constitutionalAndCriminalCases\": [\n" ++ String.intercalate ",\n" constitutionalCases ++ "\n  ],\n" ++
  "  \"expandedRouteCModules\": [\n" ++ String.intercalate ",\n" expandedModules ++ "\n  ],\n" ++
  "  \"matrix\": [\n" ++ String.intercalate ",\n" matrixRows ++ "\n  ]\n" ++
  "}"

end TrLaw.Reasoning.Export

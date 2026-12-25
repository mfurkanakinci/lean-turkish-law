#!/usr/bin/env node
/**
 * Lean 4 ikilisinden (`lake exe trlaw golden`) uretilen altin test vektorlerini
 * `tools/leanCalculators.ts` TypeScript cekirdegiyle birebir karsilastirir.
 *
 * Kullanim:
 *   node tools/verify_golden.mjs
 */

import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import * as calc from './leanCalculators.ts';

const rootDir = dirname(dirname(fileURLToPath(import.meta.url)));
const goldenVectors = JSON.parse(readFileSync(join(rootDir, 'results/golden_vectors.json'), 'utf8'));

function assert(cond, msg) {
  if (!cond) {
    console.error(`FAIL: ${msg}`);
    process.exit(1);
  }
}

let checked = 0;

for (const v of goldenVectors.iyuk) {
  const res = calc.calculateProceduralDeadline({
    regime: 'iyuk',
    startDateIso: v.startDate,
    iyukSuit: v.suit,
    iyukCustomDays: v.customDays,
    iyukFlow: v.flow,
    iyukElapsedBeforeAppeal: v.elapsed,
    hmkKind: 'istinafBasvurusu',
  });
  assert(res.finalIso === v.expectedFinalDate, `IYUK (${v.id}): expected ${v.expectedFinalDate}, got ${res.finalIso}`);
  checked += 1;
}

for (const v of goldenVectors.hmk) {
  const res = calc.calculateProceduralDeadline({
    regime: 'hmk',
    startDateIso: v.startDate,
    iyukSuit: 'vergi',
    iyukCustomDays: 30,
    iyukFlow: 'dogrudan',
    iyukElapsedBeforeAppeal: 0,
    hmkKind: v.kind,
    hmkCustomDays: v.customDays,
  });
  assert(res.finalIso === v.expectedFinalDate, `HMK (${v.id}): expected ${v.expectedFinalDate}, got ${res.finalIso}`);
  checked += 1;
}

for (const v of goldenVectors.labor) {
  const nw = calc.noticeWeeks(v.tenureMonths);
  const bf = nw * 3;
  const lv = calc.annualLeaveDays(Math.floor(v.tenureMonths / 12), v.age, v.underground);
  const sv = calc.computeSeveranceKurus(v.grossMonthlyKurus, v.capKurus, v.tenureDays, v.reason);
  assert(
    nw === v.expectedNoticeWeeks &&
      bf === v.expectedBadFaithWeeks &&
      lv === v.expectedAnnualLeaveDays &&
      sv === v.expectedSeveranceKurus,
    `Labor (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.tck) {
  const res = calc.computeTckChain({
    baseDays: v.baseDays,
    age: v.age,
    isAttempt: v.isAttempt,
    attemptQuarter: v.attemptQuarter,
    isAiding: v.isAiding,
    applyM62: v.applyM62,
    applyM31F4: v.applyM31F4,
    ceiling: v.ceiling,
  });
  assert(
    res.finalDays === v.expectedFinalDays && res.minorLimMonths === v.expectedLimitationMonths,
    `TCK (${v.id}): expected ${v.expectedFinalDays}/${v.expectedLimitationMonths}, got ${res.finalDays}/${res.minorLimMonths}`,
  );
  checked += 1;
}

for (const v of goldenVectors.gvk) {
  const tariff =
    v.year === 2025
      ? v.mode === 'wage'
        ? calc.TARIFF_2025_WAGE
        : calc.TARIFF_2025_NON_WAGE
      : v.mode === 'wage'
        ? calc.TARIFF_2026_WAGE
        : calc.TARIFF_2026_NON_WAGE;
  const res = calc.computeGvkTax(tariff, v.income);
  assert(
    res.tax === v.expectedTax && res.net === v.expectedNet,
    `GVK (${v.id}): expected ${v.expectedTax}/${v.expectedNet}, got ${res.tax}/${res.net}`,
  );
  checked += 1;
}

for (const v of goldenVectors.etebAndMonth || []) {
  if (v.mode === 'monthly') {
    const raw = calc.toIsoDate(calc.addMonthsClamped(calc.fromIsoDate(v.startDate), v.months));
    const full = calc.computeHmkMonthlyDeadline(calc.fromIsoDate(v.startDate), v.months, Boolean(v.urgent));
    const fin = calc.toIsoDate(full.finalDate);
    assert(
      raw === v.expectedRawDate && fin === v.expectedFinalDate,
      `HMK monthly (${v.id}): expected ${v.expectedRawDate}/${v.expectedFinalDate}, got ${raw}/${fin}`,
    );
  } else if (v.mode === 'etebligat_iyuk') {
    const served = calc.toIsoDate(calc.eTebligatServedDate(calc.fromIsoDate(v.arrivedDate)));
    const res = calc.calculateProceduralDeadline({
      regime: 'iyuk',
      startDateIso: served,
      iyukSuit: v.suit,
      iyukCustomDays: 30,
      iyukFlow: 'dogrudan',
      iyukElapsedBeforeAppeal: 0,
      hmkKind: 'istinafBasvurusu',
      hmkCustomDays: 14,
    });
    assert(
      served === v.expectedServedDate && res.finalIso === v.expectedFinalDate,
      `IYUK e-Tebligat (${v.id}): expected ${v.expectedServedDate}/${v.expectedFinalDate}, got ${served}/${res.finalIso}`,
    );
  } else {
    const served = calc.toIsoDate(calc.eTebligatServedDate(calc.fromIsoDate(v.arrivedDate)));
    const res = calc.calculateProceduralDeadline({
      regime: 'hmk',
      startDateIso: served,
      iyukSuit: 'vergi',
      iyukCustomDays: 30,
      iyukFlow: 'dogrudan',
      iyukElapsedBeforeAppeal: 0,
      hmkKind: v.kind,
      hmkCustomDays: 14,
    });
    assert(
      served === v.expectedServedDate && res.finalIso === v.expectedFinalDate,
      `HMK e-Tebligat (${v.id}): expected ${v.expectedServedDate}/${v.expectedFinalDate}, got ${served}/${res.finalIso}`,
    );
  }
  checked += 1;
}

for (const v of goldenVectors.tmk || []) {
  const res = calc.computeTmkInheritance({
    hasSpouse: v.hasSpouse,
    zumre: v.zumre,
    heads: v.heads,
    motherSide: v.motherSide,
    fatherSide: v.fatherSide,
  });
  assert(
    calc.fracToString(res.spouseLegal) === v.expectedSpouseLegal &&
      calc.fracToString(res.kinGroupTotalLegal) === v.expectedKinTotalLegal &&
      calc.fracToString(res.perKinHeadLegal) === v.expectedPerHeadLegal &&
      calc.fracToString(res.stateLegal) === v.expectedStateLegal &&
      calc.fracToString(res.spouseReserved) === v.expectedSpouseReserved &&
      calc.fracToString(res.kinGroupTotalReserved) === v.expectedKinTotalReserved &&
      calc.fracToString(res.perKinHeadReserved) === v.expectedPerHeadReserved &&
      calc.fracToString(res.motherSideLegal) === v.expectedMotherLegal &&
      calc.fracToString(res.motherSideReserved) === v.expectedMotherReserved &&
      calc.fracToString(res.fatherSideLegal) === v.expectedFatherLegal &&
      calc.fracToString(res.fatherSideReserved) === v.expectedFatherReserved &&
      calc.fracToString(res.totalReserved) === v.expectedTotalReserved &&
      calc.fracToString(res.disposablePortion) === v.expectedDisposable,
    `TMK (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.tckTemporal || []) {
  const res = calc.computeTck7_2Temporal({
    baseDays: v.baseDays,
    age: v.age,
    isAttempt: false,
    attemptQuarter: 2,
    isAiding: false,
    applyM62: v.applyM62,
    eligibleM31F4: v.eligibleM31F4,
    offenseDateIso: v.offenseDate,
    decisionDateIso: v.decisionDate,
  });
  assert(
    res.offenseVersion === v.expectedOffenseVersion &&
      res.decisionVersion === v.expectedDecisionVersion &&
      res.appliedVersion === v.expectedAppliedVersion &&
      res.offenseFinalDays === v.expectedOffenseDays &&
      res.decisionFinalDays === v.expectedDecisionDays &&
      res.appliedFinalDays === v.expectedAppliedDays &&
      res.harsherBlockedByM7_2 === v.expectedHarsherBlocked &&
      res.retroactiveMilderApplied === v.expectedRetroactiveMilder,
    `TCK m.7/2 (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.calendarDates || []) {
  const ok = calc.isValidCalendarDateString(v.rawDate);
  assert(
    ok === v.expectedValid,
    `Calendar date (${v.id}): expected ${v.expectedValid}, got ${ok}`,
  );
  checked += 1;
}

for (const v of goldenVectors.infaz5275 || []) {
  const res = calc.computeInfaz5275({
    sentenceKind: v.sentenceKind,
    sentenceDays: v.sentenceDays,
    offense: v.offense,
    offenseDateIso: v.offenseDate,
    evaluationDateIso: v.evaluationDate,
    isChildAtOffense: v.isChildAtOffense,
    inOrganization: v.inOrganization,
    recidivismKind: v.recidivismKind,
    priorSentenceDays: v.priorSentenceDays,
    victimIsChild: v.victimIsChild,
    terrorDisqualified: v.terrorDisqualified,
    commutedFromDeathPenalty: v.commutedFromDeathPenalty,
    convictAge: v.convictAge,
    isWomanWithChild0to6: v.isWomanWithChild0to6,
    medicalInability: v.medicalInability,
    daysCapUnder15: v.daysCapUnder15,
    daysCap15To18: v.daysCap15To18,
    gecici10Path: v.gecici10Path,
  });
  assert(
    res.conditionalReleaseBarred === v.expectedBarred &&
      res.isConvertedFine === v.expectedIsConvertedFine &&
      res.communityWorkPrecedesImprisonment === (v.expectedIsConvertedFine && !v.expectedChildFineDisallowed) &&
      res.childConvertedFineDisallowed === v.expectedChildFineDisallowed &&
      res.conditionalReleaseCreditDays === v.expectedCrCreditDays &&
      res.allInPrisonPhysicalDays === v.expectedAllInPrisonPhysicalDays &&
      res.earnedInstitutionalCreditDays === v.expectedEarnedInstitutionalCreditDays &&
      res.baseDsWindowDays === v.expectedBaseDsWindowDays &&
      res.gecici10BonusDays === v.expectedGecici10BonusDays &&
      res.minInstitutionalFloorDays === v.expectedMinFloorDays &&
      res.effectiveRecidivism === v.expectedEffectiveRecidivism &&
      res.appliedDsDays === v.expectedAppliedDsDays &&
      res.netPrisonDays === v.expectedNetPrisonDays &&
      res.law7550FloorApplied === v.expectedLaw7550Floor &&
      res.gecici6Applied === v.expectedGecici6 &&
      res.gecici10Applied === v.expectedGecici10,
    `Infaz5275 (${v.id}): expected ${v.expectedNetPrisonDays}/${v.expectedAppliedDsDays}/${v.expectedBaseDsWindowDays}, got ${res.netPrisonDays}/${res.appliedDsDays}/${res.baseDsWindowDays}`,
  );
  checked += 1;
}

for (const v of goldenVectors.infazIctima || []) {
  const res = calc.aggregateInfaz5275(
    v.items.map((it) => ({
      sentenceKind: it.sentenceKind,
      sentenceDays: it.sentenceDays,
      offense: it.offense,
      offenseDateIso: it.offenseDate,
      evaluationDateIso: it.evaluationDate,
      isChildAtOffense: it.isChildAtOffense,
      inOrganization: it.inOrganization,
      recidivismKind: it.recidivismKind,
      priorSentenceDays: it.priorSentenceDays,
      victimIsChild: it.victimIsChild,
      terrorDisqualified: it.terrorDisqualified,
      commutedFromDeathPenalty: it.commutedFromDeathPenalty,
    })),
  );
  assert(
    res.outcomeKind === v.expectedKind &&
      res.rawSumDays === v.expectedRawCrSumDays &&
      res.ceilingDays === v.expectedCeilingDays &&
      res.effectiveCrDays === v.expectedEffectiveCrDays &&
      res.convertedFineDays === v.expectedConvertedFineDays,
    `Infaz5275 ictima (${v.id}): expected ${v.expectedKind}/${v.expectedEffectiveCrDays}/${v.expectedConvertedFineDays}, got ${res.outcomeKind}/${res.effectiveCrDays}/${res.convertedFineDays}`,
  );
  checked += 1;
}

for (const v of goldenVectors.emeklilik5510 || []) {
  const res = calc.computeEmeklilik5510({
    gender: v.gender,
    birthDateIso: v.birthDate,
    firstInsuranceDateIso: v.firstInsuranceDate,
    firstEntryStatus: v.firstEntryStatus,
    hasPre2008Law5434Status: v.hasPre2008Law5434Status,
    paidOn15th: v.paidOn15th,
    emancipatedMinorStart: v.emancipatedMinorStart,
    preStartBorrowDays: v.preStartBorrowDays,
    path: v.path,
    disabilityBeforeWork: v.disabilityBeforeWork,
    hasTaxDeductionRight: v.hasTaxDeductionRight,
    last7y4a: v.last7y4a,
    last7y4b: v.last7y4b,
    last7y4c: v.last7y4c,
    total4a: v.total4a,
    total4b: v.total4b,
    total4c: v.total4c,
    lastStatus: v.lastStatus,
    secondLastStatus: v.secondLastStatus,
    premiumFulfillmentDateIso: v.premiumFulfillmentDate,
    claimDateIso: v.claimDate,
    serviceDaysAt2002Ref: v.serviceDaysAt2002Ref,
    serviceDaysAt1999Ref: v.serviceDaysAt1999Ref,
    hasSeverelyDisabledChild: v.hasSeverelyDisabledChild,
    post2008CareDays: v.post2008CareDays,
  });
  assert(
    res.outcomeKind === v.expectedOutcomeKind &&
      res.effectiveStartIso === v.expectedEffectiveStart &&
      res.insurancePeriodStartIso === v.expectedPeriodStart &&
      res.cohort === v.expectedCohort &&
      res.statusRule === v.expectedStatusRule &&
      res.determinedStatus === v.expectedStatus &&
      res.eytApplies === v.expectedEytApplies &&
      res.april30TextOverlapFlag === v.expectedApril30Overlap &&
      res.gecici7_7BlockedBorrow === v.expectedGecici7_7Blocked &&
      res.law5434BorrowNoBackshift === v.expectedLaw5434BorrowNoBackshift &&
      res.pre7538TaxRegimeApplied === v.expectedPre7538Applied &&
      res.requiredPremiumDays === v.expectedRequiredPremium &&
      res.requiredInsuranceYears === v.expectedRequiredYears &&
      res.statutoryAgeYears === v.expectedStatutoryAge &&
      res.careChildBonusDays === v.expectedCareBonusDays &&
      res.effectiveTotalPremiumDays === v.expectedEffectiveTotalDays &&
      res.eligibleNow === v.expectedEligibleNow &&
      res.earliestAgeDateIso === v.expectedEarliestAgeDate &&
      res.earliestPeriodDateIso === v.expectedEarliestPeriodDate &&
      res.emancipationExceptionReadingApplied === v.expectedEmancipationReading &&
      res.eytBoundaryDayFlag === v.expectedEytBoundaryDay &&
      res.partialAgeAlternativeReadingYears === v.expectedPartialAlternativeAge &&
      res.gecici4StatusReadingFlag === v.expectedGecici4StatusReading &&
      res.fullAgeLastRowReadingFlag === v.expectedFullAgeLastRowReading,
    `Emeklilik5510 (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.mirasTenkis4721 || []) {
  const res = calc.computeMirasTenkis4721({
    tree: {
      spouse: v.spouse,
      firstZumre: v.firstZumre,
      secondMother: v.secondMother,
      secondFather: v.secondFather,
      thirdMatGm: v.thirdMatGm,
      thirdMatGf: v.thirdMatGf,
      thirdPatGm: v.thirdPatGm,
      thirdPatGf: v.thirdPatGf,
    },
    deathDateIso: v.deathDate,
    grossAssets: v.grossAssets,
    debtsAndExpenses: v.debtsAndExpenses,
    dispositions: v.dispositions,
  });
  const entriesMatch =
    res.entries.length === v.expectedEntries.length &&
    res.entries.every(
      (e, idx) =>
        e.id === v.expectedEntries[idx].id &&
        e.kind === v.expectedEntries[idx].kind &&
        e.original === v.expectedEntries[idx].original &&
        e.abatedM519 === v.expectedEntries[idx].abatedM519 &&
        e.abatedM560 === v.expectedEntries[idx].abatedM560 &&
        e.abated === v.expectedEntries[idx].abated &&
        e.remaining === v.expectedEntries[idx].remaining,
    );
  assert(
    res.shares.outcomeKind === v.expectedOutcome &&
      calc.fracToString(res.shares.spouseLegal) === v.expectedSpouseLegal &&
      calc.fracToString(res.shares.spouseReserved) === v.expectedSpouseReserved &&
      calc.fracToString(res.shares.firstZumreTotalLegal) === v.expectedFirstLegal &&
      calc.fracToString(res.shares.firstZumreTotalRes) === v.expectedFirstReserved &&
      calc.fracToString(res.shares.secondMotherLegal) === v.expectedMotherLegal &&
      calc.fracToString(res.shares.secondMotherReserved) === v.expectedMotherReserved &&
      calc.fracToString(res.shares.secondFatherLegal) === v.expectedFatherLegal &&
      calc.fracToString(res.shares.secondFatherReserved) === v.expectedFatherReserved &&
      calc.fracToString(res.shares.thirdTotalLegal) === v.expectedThirdLegal &&
      calc.fracToString(res.shares.thirdMatGmLegal) === v.expectedThirdMatGm &&
      calc.fracToString(res.shares.thirdMatGfLegal) === v.expectedThirdMatGf &&
      calc.fracToString(res.shares.thirdPatGmLegal) === v.expectedThirdPatGm &&
      calc.fracToString(res.shares.thirdPatGfLegal) === v.expectedThirdPatGf &&
      calc.fracToString(res.shares.stateLegal) === v.expectedStateLegal &&
      calc.fracToString(res.shares.totalReserved) === v.expectedTotalReserved &&
      calc.fracToString(res.shares.disposablePortion) === v.expectedDisposable &&
      res.calculationBaseEstateBig.toString() === v.expectedBaseEstateStr &&
      res.totalReservedAmountBig.toString() === v.expectedReservedAmtStr &&
      res.disposableAmountBig.toString() === v.expectedDisposableAmtStr &&
      res.unfundedWillExcess === v.expectedUnfundedWillExcess &&
      res.pureReservedDeficit === v.expectedPureReservedDeficit &&
      res.violationDeficit === v.expectedDeficit &&
      res.totalAbatedM519 === v.expectedTotalAbatedM519 &&
      res.totalAbated === v.expectedTotalAbated &&
      res.totalReduction === v.expectedTotalReduction &&
      res.abatedFromPrivateWills === v.expectedAbatedPrivWills &&
      res.abatedFromPrivateGifts === v.expectedAbatedPrivGifts &&
      res.abatedFromPublicWills === v.expectedAbatedPubWills &&
      res.abatedFromPublicGifts === v.expectedAbatedPubGifts &&
      res.abatablePrivateWillsBig.toString() === v.expectedAbatablePrivWillsStr &&
      res.tenkisApplicable === v.expectedTenkisApplicable &&
      entriesMatch,
    `MirasTenkis4721 (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.isKanunuM31 || []) {
  const dep = calc.fromIsoDate(v.departureDate);
  assert(Boolean(dep), `IsKanunuM31 (${v.id}) invalid departureDate`);
  const res = calc.evalIsKanunuM31({
    dutyKind: v.dutyKind,
    departureDate: dep,
    tenureYears: v.tenureYears,
    isFixedTermContract: v.isFixedTermContract,
    contractEndsWithinWaitWindow: v.contractEndsWithinWaitWindow,
    hasSpecialLawWageRule: v.hasSpecialLawWageRule,
    statutoryGroundTerminationNotified: v.statutoryGroundTerminationNotified,
    rehireApplication: v.rehireApplication,
    vacancyAction: v.vacancyAction,
    monthlyWageKurus: v.monthlyWageKurus,
  });
  assert(
    res.regime === v.expectedRegime &&
      res.baseTwoMonthDays === v.expectedBaseTwoMonthDays &&
      res.waitingDays === v.expectedWaitingDays &&
      res.deemedTerminationDateIso === v.expectedDeemedTerminationDate &&
      res.wageDuringWaiting === v.expectedWageStatus &&
      res.otherStatutoryNoticeDeferred === v.expectedOtherStatutoryNoticeDeferred &&
      res.rehireStatus === v.expectedRehireStatus &&
      res.rehireBreachCompensationKurus === v.expectedRehireCompensationKurus,
    `IsKanunuM31 (${v.id}) mismatch`,
  );
  checked += 1;
}

for (const v of goldenVectors.gvkM23_18 || []) {
  const tariff =
    v.year === 2025
      ? v.isWageIncome
        ? calc.TARIFF_2025_WAGE
        : calc.TARIFF_2025_NON_WAGE
      : v.isWageIncome
        ? calc.TARIFF_2026_WAGE
        : calc.TARIFF_2026_NON_WAGE;
  const res = calc.computeGvkWageTaxWithExemption({
    tariff,
    annualTaxBase: v.annualTaxBase,
    minWageAnnualBase: v.minWageAnnualBase,
    isWageIncome: v.isWageIncome,
    isHighestWageEmployer: v.isHighestWageEmployer,
  });
  assert(
    res.grossTax === v.expectedGrossTax &&
      res.exemptionTax === v.expectedExemptionTax &&
      res.payableTax === v.expectedPayableTax &&
      res.netAfterTax === v.expectedNetAfterTax,
    `GVK m.23/18 (${v.id}) mismatch: expected ${v.expectedPayableTax}/${v.expectedExemptionTax}, got ${res.payableTax}/${res.exemptionTax}`,
  );
  checked += 1;
}

for (const v of goldenVectors.tckOffenseGuard || []) {
  const res = calc.computeTypedTckPenaltyOutcome({
    baseDays: v.baseDays,
    age: v.age,
    offense: v.offense,
    culpability: v.culpability,
    judgeAppliesM31F4: v.judgeAppliesM31F4,
  });
  assert(
    res.encodedOutcome === v.expectedOutcome,
    `TCK m.31/4 offense guard (${v.id}) mismatch: expected ${v.expectedOutcome}, got ${res.encodedOutcome}`,
  );
  checked += 1;
}

const reasoningSeen = new Set();
for (const v of goldenVectors.reasoning || []) {
  assert(!reasoningSeen.has(v.id), `Duplicate reasoning vector id: ${v.id}`);
  reasoningSeen.add(v.id);
  const res = calc.evaluateReasoningGoldenVectorTs(v.kind, v.input);
  assert(
    JSON.stringify(res) === JSON.stringify(v.expected),
    `Reasoning (${v.id}/${v.kind}) mismatch: expected ${JSON.stringify(v.expected)}, got ${JSON.stringify(res)}`,
  );
  checked += 1;
}
assert(
  reasoningSeen.size === 40,
  `Expected 40 unique reasoning vectors, got ${reasoningSeen.size}`,
);

const nonTemporalExpected = goldenVectors.totalVectors - (goldenVectors.temporal?.length ?? 0);
assert(checked === nonTemporalExpected, `Expected ${nonTemporalExpected} calculator+reasoning vectors, checked ${checked}`);

// Direct single-step month-addition calendar regression (no step-by-step Jan 31 -> Feb 28/29 -> May 28/29 drift!)
const addSingle2025 = calc.toIsoDate(calc.addMonthsClamped(calc.fromIsoDate('2025-01-31'), 4));
const addSingle2024 = calc.toIsoDate(calc.addMonthsClamped(calc.fromIsoDate('2024-01-31'), 4));
let step2025 = calc.fromIsoDate('2025-01-31');
let step2024 = calc.fromIsoDate('2024-01-31');
for (let i = 0; i < 4; i += 1) {
  step2025 = calc.addMonthsClamped(step2025, 1);
  step2024 = calc.addMonthsClamped(step2024, 1);
}
assert(addSingle2025 === '2025-05-31', `Calendar regression 2025-01-31 + 4m expected 2025-05-31, got ${addSingle2025}`);
assert(addSingle2024 === '2024-05-31', `Calendar regression 2024-01-31 + 4m expected 2024-05-31, got ${addSingle2024}`);
assert(calc.toIsoDate(step2025) === '2025-05-28', `Expected step-by-step drift witness 2025-05-28, got ${calc.toIsoDate(step2025)}`);
assert(calc.toIsoDate(step2024) === '2024-05-29', `Expected step-by-step drift witness 2024-05-29, got ${calc.toIsoDate(step2024)}`);

// Direct TS regressions for TCK m.66/2, m.33, m.67/4, m.31 life ranges and the m.50/3, m.51/1 age limbs
// (Lean side: TrLaw.Codes.Tck5237.tck_m33_m31life_m67_m50_m51_witnesses).
const tckBase = { isAttempt: false, attemptQuarter: 2, isAiding: false, applyM62: false, ceiling: 'yearsGt5Lt20' };
assert(
  calc.computeTckChain({ ...tckBase, baseDays: 3650, age: 13, culpability12to14: 'absent' }).minorLimMonths === 90,
  'TCK m.66/2: 12-14 limitation halving does not depend on capacity',
);
for (const [age, days] of [[14, 0], [16, 9 * 365], [20, 15 * 365], [21, 24 * 365]]) {
  const got = calc.computeTckChain({ ...tckBase, baseDays: 24 * 365, age, deafMute: true }).finalDays;
  assert(got === days, `TCK m.33 age ${age}: expected ${days}, got ${got}`);
}
assert(calc.maxExtendedLimitationMonths(96) === 144, 'TCK m.67/4 ceiling');
assert(calc.tck51SuspensionCeilingYears(65) === 3 && calc.tck51SuspensionCeilingYears(64) === 2, 'TCK m.51/1 age limb');
assert(
  calc.tck50_3MandatoryConversion(365, 65, false) && !calc.tck50_3MandatoryConversion(365, 64, false),
  'TCK m.50/3 age limb',
);
assert(
  JSON.stringify(calc.m31LifeRange('v2026_7593', 16, 'aggravatedLife')) ===
    JSON.stringify({ kind: 'range', minYears: 19, maxYears: 27 }),
  'TCK m.31/3 aggravated life range',
);

// 3713 Gecici m.7: no m.17 bar for offences before the Law (Lean: infaz_3713_commencement_and_m106_witnesses).
const terror = {
  sentenceKind: 'aggravatedLife', sentenceDays: 0, offense: 'terrorism3713', inOrganization: true,
};
assert(!calc.computeInfaz5275({ ...terror, offenseDateIso: '1990-06-01' }).conditionalReleaseBarred, '3713 m.17 before 1991-04-12');
assert(calc.computeInfaz5275({ ...terror, offenseDateIso: '1991-04-12' }).conditionalReleaseBarred, '3713 m.17 from 1991-04-12');

// TMK m.561 reserved beneficiary and 4722 m.17 date of death
// (Lean: m561_reserved_beneficiary_witnesses, tenkis_death_date_witnesses, tmk_cousins_only_and_empty_first_zumre).
const emptyGp = { kind: 'empty' };
const tenkisTree = (firstZumre, secondMother) => ({
  spouse: 'none', firstZumre, secondMother, secondFather: { status: 'predeceased' },
  thirdMatGm: emptyGp, thirdMatGf: emptyGp, thirdPatGm: emptyGp, thirdPatGf: emptyGp,
});
for (const [amount, abated] of [[100, 25], [60, 5]]) {
  const got = calc.computeMirasTenkis4721({
    tree: tenkisTree([{ status: 'alive' }, { status: 'alive' }], { status: 'predeceased' }),
    deathDateIso: '2024-01-01', grossAssets: 100, debtsAndExpenses: 0,
    dispositions: [{ id: 1, kind: 'willPrivate', amount, dateKey: 0, beneficiary: 'child:0' }],
  }).totalAbated;
  assert(got === abated, `TMK m.561 will ${amount}: expected ${abated}, got ${got}`);
}
for (const [deathDateIso, abated, kind] of [
  ['2007-05-09', 100, 'normalSecondZumre'],
  ['2007-05-10', 0, 'normalSecondZumre'],
  ['2001-12-31', 0, 'deathDateNotCovered'],
]) {
  const r = calc.computeMirasTenkis4721({
    tree: tenkisTree([], { status: 'predeceased', activeSiblingCount: 2 }),
    deathDateIso, grossAssets: 800, debtsAndExpenses: 0,
    dispositions: [{ id: 1, kind: 'willPrivate', amount: 800, dateKey: 0 }],
  });
  assert(r.totalAbated === abated && r.shares.outcomeKind === kind, `TMK death date ${deathDateIso}`);
}
const cousins = calc.computeTmkInheritance({ hasSpouse: false, zumre: 'cousinsOnly', heads: 0 });
assert(calc.fracToString(cousins.kinGroupTotalLegal) === '1/1' && calc.fracToString(cousins.stateLegal) === '0/1', 'TMK m.497 cousins only');
assert(calc.computeTmkInheritance({ hasSpouse: true, zumre: 'first', heads: 0 }).invalidInput === true, 'TMK first zumre with 0 heads');

// MCP/CLI tool regressions (tools/trlaw-tool.mjs): monthly HMK path and labor extra days.
const callTool = (name, args) =>
  JSON.parse(
    execFileSync(process.execPath, [join(rootDir, 'tools/trlaw-tool.mjs'), 'call', name, JSON.stringify(args)], {
      encoding: 'utf8',
    }),
  );
const monthly = { regime: 'hmk', startDateIso: '2026-07-01', hmkMonths: 1 };
const judgePeriod = callTool('trlaw_deadline', { ...monthly, hmkKind: 'ozelGun' });
assert(
  judgePeriod.finalDateIso === '2026-08-03' && judgePeriod.ordinaryRecessIso === undefined,
  `HMK m.104 does not extend a non-HMK monthly period, got ${judgePeriod.finalDateIso}`,
);
const unknownClass = callTool('trlaw_deadline', monthly);
assert(
  unknownClass.finalDateIso === '2026-08-03' && unknownClass.ordinaryRecessIso === '2026-09-07',
  `Unknown recess class keeps the earlier monthly date, got ${unknownClass.finalDateIso}`,
);
const listedOut = callTool('trlaw_deadline', { ...monthly, hmkRecessClass: 'notListed' });
assert(
  listedOut.finalDateIso === '2026-09-07' && listedOut.m103ExemptIso === '2026-08-03',
  `Ordinary monthly HMK period extends to 7 September, got ${listedOut.finalDateIso}`,
);
const labor = {
  workerAge: 30, grossMonthlyTl: 36500, severanceCapTl: 100000, terminationReason: 'employerWithoutJustCause',
};
const overDay = callTool('trlaw_labor', { ...labor, tenureMonths: 18, tenureExtraDays: 1 });
assert(
  overDay.tenureDays === 549 && overDay.noticeWeeks === 6 && overDay.noticeWeeksOtherReading === undefined,
  `18 months 1 day: severance days from actual days, next notice bracket; got ${overDay.tenureDays}/${overDay.noticeWeeks}`,
);
assert(callTool('trlaw_labor', { ...labor, tenureMonths: 18 }).noticeWeeks === 4, '18 months: 4 weeks by default');
assert(callTool('trlaw_labor', { ...labor, tenureMonths: 5, tenureExtraDays: 29 }).noticeWeeks === 2, 'under 6 months');
assert(callTool('trlaw_labor', { ...labor, tenureMonths: 11, tenureExtraDays: 30 }).severanceKurus === 0, 'under 1 year');

// Emeklilik5510: under 3 full years of service the age is not graded (58); literal-reading flag for 4/b only.
for (const status of ['s4b', 's4c']) {
  for (const [d2002, age, flag] of [[960, 58, status === 's4b'], [1080, 55, false]]) {
    const r = calc.computeEmeklilik5510({
      gender: 'female', birthDateIso: '1965-01-01', firstInsuranceDateIso: '1990-01-01', firstEntryStatus: status,
      [status === 's4b' ? 'total4b' : 'total4c']: 7200, [status === 's4b' ? 'last7y4b' : 'last7y4c']: 2520,
      lastStatus: status, serviceDaysAt2002Ref: d2002, serviceDaysAt1999Ref: 360,
      premiumFulfillmentDateIso: '2021-01-01', claimDateIso: '2022-01-01',
    });
    assert(
      r.statutoryAgeYears === age && r.fullAgeLastRowReadingFlag === flag,
      `Emeklilik5510 last-row flag ${status}/${d2002}: ${r.statutoryAgeYears}/${r.fullAgeLastRowReadingFlag}`,
    );
  }
}

console.log(`OK: ${checked}/${nonTemporalExpected} Lean 4 golden calculator+reasoning vectors match TypeScript 1:1 (including ${reasoningSeen.size} Level 3 reasoning vectors; plus ${goldenVectors.temporal?.length ?? 0} temporal vectors in Lean and 2 Jan-31+4m calendar regressions).`);

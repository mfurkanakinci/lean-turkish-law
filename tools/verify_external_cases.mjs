#!/usr/bin/env node
/**
 * Dissal hukuki referans vakalarini (`results/external_legal_cases.json`)
 * iki ayri katmanda dogrular:
 *   1. `direct_input_calculator` (23 vaka): Lean 4 ile 1:1 pariteye sahip
 *      hesap cekirdeklerine (`leanCalculators.ts`) dogrudan girdi verilerek.
 *   2. `compiled_lean_showcase` (24 vaka): `--check-lean` ile canli derlenmis
 *      Lean 4 ikilisi (`trlaw reasoning`) calistirilarak (bayrak verilmezse
 *      `results/reasoning.json` uzerinden) durum, cekirdek gerekceleri ve
 *      hesap ayrintisi kontrol edilerek.
 *
 * Kullanim:
 *   node tools/verify_external_cases.mjs
 *   node tools/verify_external_cases.mjs --check-lean
 */

import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import * as calc from './leanCalculators.ts';

const here = dirname(fileURLToPath(import.meta.url));
const rootDir = dirname(here);
const checkLean = process.argv.includes('--check-lean');

const data = JSON.parse(readFileSync(join(rootDir, 'results/external_legal_cases.json'), 'utf8'));
const committedReasoning = JSON.parse(readFileSync(join(rootDir, 'results/reasoning.json'), 'utf8'));

function loadLiveReasoning() {
  const binPath = join(rootDir, 'lean/.lake/build/bin/trlaw');
  let raw;
  if (existsSync(binPath)) {
    raw = execFileSync(binPath, ['reasoning'], {
      cwd: join(rootDir, 'lean'),
      encoding: 'utf8',
      maxBuffer: 64 * 1024 * 1024,
    });
  } else {
    raw = execFileSync('lake', ['exe', 'trlaw', 'reasoning'], {
      cwd: join(rootDir, 'lean'),
      encoding: 'utf8',
      maxBuffer: 64 * 1024 * 1024,
    });
  }
  const live = JSON.parse(raw);
  if (JSON.stringify(live) !== JSON.stringify(committedReasoning)) {
    console.error('FAIL: Live `trlaw reasoning` output drifted from results/reasoning.json');
    process.exit(1);
  }
  return live;
}

const reasoningData = checkLean ? loadLiveReasoning() : committedReasoning;
const showcaseByKey = new Map();
for (const mod of reasoningData.expandedReasoningModules || []) {
  for (const sc of mod.cases || []) {
    showcaseByKey.set(`${mod.moduleId}::${sc.id}`, sc);
  }
}

function assertEq(caseId, field, actual, expected) {
  if (actual !== expected) {
    console.error(`FAIL [${caseId}] ${field}: expected=${JSON.stringify(expected)} got=${JSON.stringify(actual)}`);
    process.exit(1);
  }
}

const VALID_LAYERS = new Set(['direct_input_calculator', 'compiled_lean_showcase']);
const seenIds = new Set();
let directCount = 0;
let showcaseCount = 0;
let passed = 0;

for (const c of data.cases) {
  if (typeof c.id !== 'string' || c.id.length === 0) {
    console.error('FAIL: case missing id');
    process.exit(1);
  }
  if (seenIds.has(c.id)) {
    console.error(`FAIL [${c.id}]: duplicate case id`);
    process.exit(1);
  }
  seenIds.add(c.id);

  if (!VALID_LAYERS.has(c.verificationLayer)) {
    console.error(`FAIL [${c.id}]: invalid or missing verificationLayer=${JSON.stringify(c.verificationLayer)}`);
    process.exit(1);
  }
  const expectedLayer = c.engine === 'lean_reasoning_showcase' ? 'compiled_lean_showcase' : 'direct_input_calculator';
  assertEq(c.id, 'verificationLayer', c.verificationLayer, expectedLayer);
  if (expectedLayer === 'compiled_lean_showcase') {
    showcaseCount += 1;
  } else {
    directCount += 1;
  }

  const inp = c.input;
  const exp = c.expected;

  if (c.engine === 'gvk_m23_18') {
    const tariff =
      inp.year === 2025
        ? inp.isWageIncome
          ? calc.TARIFF_2025_WAGE
          : calc.TARIFF_2025_NON_WAGE
        : inp.isWageIncome
          ? calc.TARIFF_2026_WAGE
          : calc.TARIFF_2026_NON_WAGE;
    const minWageAnnualBase =
      inp.year === 2025 ? calc.MIN_WAGE_ANNUAL_BASE_2025 : calc.MIN_WAGE_ANNUAL_BASE_2026;
    const res = calc.computeGvkWageTaxWithExemption({
      tariff,
      annualTaxBase: inp.annualTaxBase,
      minWageAnnualBase,
      isWageIncome: inp.isWageIncome,
      isHighestWageEmployer: inp.isHighestWageEmployer,
    });
    assertEq(c.id, 'grossTax', res.grossTax, exp.grossTax);
    assertEq(c.id, 'exemptionTax', res.exemptionTax, exp.exemptionTax);
    assertEq(c.id, 'payableTax', res.payableTax, exp.payableTax);
    assertEq(c.id, 'netAfterTax', res.netAfterTax, exp.netAfterTax);
  } else if (c.engine === 'tck_offense_guard') {
    const res = calc.computeTypedTckPenaltyOutcome({
      baseDays: inp.baseDays,
      age: inp.age,
      offense: inp.offense,
      culpability: inp.culpability,
      judgeAppliesM31F4: inp.judgeAppliesM31F4,
    });
    assertEq(c.id, 'outcome', res.encodedOutcome, exp.outcome);
  } else if (c.engine === 'tck_temporal') {
    const res = calc.computeTck7_2Temporal({
      baseDays: inp.baseDays,
      age: inp.age,
      isAttempt: false,
      attemptQuarter: 2,
      isAiding: false,
      applyM62: false,
      eligibleM31F4: inp.eligibleM31F4,
      offenseDateIso: inp.offenseDateIso,
      decisionDateIso: inp.decisionDateIso,
    });
    assertEq(c.id, 'appliedVersion', res.appliedVersion, exp.appliedVersion);
    assertEq(c.id, 'appliedFinalDays', res.appliedFinalDays, exp.appliedFinalDays);
    assertEq(c.id, 'harsherBlockedByM7_2', res.harsherBlockedByM7_2, exp.harsherBlockedByM7_2);
  } else if (c.engine === 'miras_tenkis_4721') {
    const res = calc.computeMirasTenkis4721({
      tree: {
        spouse: inp.spouse,
        firstZumre: inp.firstZumre,
        secondMother: inp.secondMother,
        secondFather: inp.secondFather,
        thirdMatGm: inp.thirdMatGm,
        thirdMatGf: inp.thirdMatGf,
        thirdPatGm: inp.thirdPatGm,
        thirdPatGf: inp.thirdPatGf,
      },
      deathDateIso: inp.deathDate,
      grossAssets: inp.grossAssets,
      debtsAndExpenses: inp.debtsAndExpenses,
      dispositions: inp.dispositions,
    });
    if (exp.outcome !== undefined) assertEq(c.id, 'outcome', res.shares.outcomeKind, exp.outcome);
    if (exp.spouseLegal !== undefined) assertEq(c.id, 'spouseLegal', calc.fracToString(res.shares.spouseLegal), exp.spouseLegal);
    if (exp.spouseReserved !== undefined) assertEq(c.id, 'spouseReserved', calc.fracToString(res.shares.spouseReserved), exp.spouseReserved);
    if (exp.totalReserved !== undefined) assertEq(c.id, 'totalReserved', calc.fracToString(res.shares.totalReserved), exp.totalReserved);
    if (exp.disposable !== undefined) assertEq(c.id, 'disposable', calc.fracToString(res.shares.disposablePortion), exp.disposable);
  } else if (c.engine === 'emeklilik_5510') {
    const res = calc.computeEmeklilik5510({
      gender: inp.gender,
      birthDateIso: inp.birthDate,
      firstInsuranceDateIso: inp.firstInsuranceDate,
      firstEntryStatus: inp.firstEntryStatus,
      hasPre2008Law5434Status: inp.hasPre2008Law5434Status,
      paidOn15th: inp.paidOn15th,
      emancipatedMinorStart: inp.emancipatedMinorStart,
      preStartBorrowDays: inp.preStartBorrowDays,
      path: inp.path,
      disabilityBeforeWork: inp.disabilityBeforeWork,
      hasTaxDeductionRight: inp.hasTaxDeductionRight,
      last7y4a: inp.last7y4a,
      last7y4b: inp.last7y4b,
      last7y4c: inp.last7y4c,
      total4a: inp.total4a,
      total4b: inp.total4b,
      total4c: inp.total4c,
      lastStatus: inp.lastStatus,
      secondLastStatus: inp.secondLastStatus,
      premiumFulfillmentDateIso: inp.premiumFulfillmentDate,
      claimDateIso: inp.claimDate,
      serviceDaysAt2002Ref: inp.serviceDaysAt2002Ref,
      serviceDaysAt1999Ref: inp.serviceDaysAt1999Ref,
      hasSeverelyDisabledChild: inp.hasSeverelyDisabledChild,
      post2008CareDays: inp.post2008CareDays,
    });
    if (exp.cohort !== undefined) assertEq(c.id, 'cohort', res.cohort, exp.cohort);
    if (exp.eytApplies !== undefined) assertEq(c.id, 'eytApplies', res.eytApplies, exp.eytApplies);
    if (exp.requiredPremium !== undefined) assertEq(c.id, 'requiredPremium', res.requiredPremiumDays, exp.requiredPremium);
    if (exp.statutoryAge !== undefined) assertEq(c.id, 'statutoryAge', res.statutoryAgeYears, exp.statutoryAge);
    if (exp.eligibleNow !== undefined) assertEq(c.id, 'eligibleNow', res.eligibleNow, exp.eligibleNow);
    if (exp.status !== undefined) assertEq(c.id, 'status', res.determinedStatus, exp.status);
    if (exp.statusRule !== undefined) assertEq(c.id, 'statusRule', res.statusRule, exp.statusRule);
  } else if (c.engine === 'infaz_5275') {
    const res = calc.computeInfaz5275({
      sentenceKind: inp.sentenceKind,
      sentenceDays: inp.sentenceDays,
      offense: inp.offense,
      offenseDateIso: inp.offenseDate,
      evaluationDateIso: inp.evaluationDate,
      isChildAtOffense: inp.isChildAtOffense,
      inOrganization: inp.inOrganization,
      recidivismKind: inp.recidivismKind,
      priorSentenceDays: inp.priorSentenceDays,
      victimIsChild: inp.victimIsChild,
      terrorDisqualified: inp.terrorDisqualified,
      commutedFromDeathPenalty: inp.commutedFromDeathPenalty,
      convictAge: inp.convictAge,
      isWomanWithChild0to6: inp.isWomanWithChild0to6,
      medicalInability: inp.medicalInability,
      daysCapUnder15: inp.daysCapUnder15,
      daysCap15To18: inp.daysCap15To18,
      gecici10Path: inp.gecici10Path,
    });
    if (exp.isConvertedFine !== undefined) assertEq(c.id, 'isConvertedFine', res.isConvertedFine, exp.isConvertedFine);
    if (exp.crCreditDays !== undefined) assertEq(c.id, 'crCreditDays', res.conditionalReleaseCreditDays, exp.crCreditDays);
    if (exp.appliedDsDays !== undefined) assertEq(c.id, 'appliedDsDays', res.appliedDsDays, exp.appliedDsDays);
    if (exp.netPrisonDays !== undefined) assertEq(c.id, 'netPrisonDays', res.netPrisonDays, exp.netPrisonDays);
  } else if (c.engine === 'hmk_6100') {
    const res = calc.computeHmkMonthlyDeadline(calc.fromIsoDate(inp.startDate), inp.months, !inp.subjectToRecess);
    assertEq(c.id, 'finalDate', calc.toIsoDate(res.finalDate), exp.finalDate);
  } else if (c.engine === 'hmk_6100_eteb') {
    const res = calc.eTebligatServedDate(calc.fromIsoDate(inp.arrivedDate));
    assertEq(c.id, 'servedDate', calc.toIsoDate(res), exp.servedDate);
  } else if (c.engine === 'iyuk_2577') {
    const res = calc.calculateProceduralDeadline({
      regime: 'iyuk',
      startDateIso: inp.startDate,
      iyukSuit: inp.suit,
      iyukCustomDays: 60,
      iyukFlow: inp.flow,
      iyukElapsedBeforeAppeal: inp.elapsed,
      hmkKind: 'istinafBasvurusu',
    });
    assertEq(c.id, 'finalDate', res.finalIso, exp.finalDate);
  } else if (c.engine === 'is_4857') {
    const days = calc.annualLeaveDays(inp.tenureYears, inp.age, inp.underground);
    assertEq(c.id, 'annualLeaveDays', days, exp.annualLeaveDays);
  } else if (c.engine === 'is_m31') {
    const res = calc.evalIsKanunuM31({
      ...inp,
      departureDate: calc.fromIsoDate(inp.departureDate),
    });
    assertEq(c.id, 'regime', res.regime, exp.regime);
    assertEq(c.id, 'waitingDays', res.waitingDays, exp.waitingDays);
    assertEq(
      c.id,
      'deemedTerminationDate',
      res.deemedTerminationDate ? calc.toIsoDate(res.deemedTerminationDate) : null,
      exp.deemedTerminationDate,
    );
  } else if (c.engine === 'reasoning') {
    const res = calc.evaluateReasoningGoldenVectorTs(inp.kind, inp.payload);
    for (const [k, v] of Object.entries(exp)) {
      assertEq(c.id, k, JSON.stringify(res[k]), JSON.stringify(v));
    }
  } else if (c.engine === 'lean_reasoning_showcase') {
    const hit = showcaseByKey.get(`${inp.moduleId}::${inp.caseId}`);
    if (!hit) {
      console.error(`FAIL [${c.id}] missing compiled Lean showcase ${inp.moduleId}::${inp.caseId}`);
      process.exit(1);
    }
    assertEq(c.id, 'status', hit.status, exp.status);
    if (!Array.isArray(hit.reasons)) {
      console.error(`FAIL [${c.id}] compiled Lean showcase missing kernel reasons array`);
      process.exit(1);
    }
    if (!Array.isArray(exp.requiredReasons)) {
      console.error(`FAIL [${c.id}] expected.requiredReasons must be an array`);
      process.exit(1);
    }
    if ((exp.status !== 'sat' || hit.reasons.length > 0) && exp.requiredReasons.length === 0) {
      console.error(`FAIL [${c.id}] showcase case with non-sat status or non-empty kernel reasons must assert requiredReasons`);
      process.exit(1);
    }
    for (const reqReason of exp.requiredReasons) {
      if (!hit.reasons.includes(reqReason)) {
        console.error(`FAIL [${c.id}] missing expected kernel reason=${reqReason}; got=${JSON.stringify(hit.reasons)}`);
        process.exit(1);
      }
    }
    if (typeof exp.detail !== 'string' || exp.detail.length === 0) {
      console.error(`FAIL [${c.id}] expected.detail must be a non-empty string`);
      process.exit(1);
    }
    assertEq(c.id, 'detail', hit.detail, exp.detail);
  } else {
    console.error(`Unknown engine: ${c.engine}`);
    process.exit(1);
  }
  passed += 1;
}

assertEq('METADATA', 'totalCases', passed, data.totalCases);
assertEq('METADATA', 'directInputCalculatorCases', directCount, data.directInputCalculatorCases);
assertEq('METADATA', 'compiledLeanShowcaseCases', showcaseCount, data.compiledLeanShowcaseCases);
assertEq('METADATA', 'layerSum', directCount + showcaseCount, passed);

const showcaseMode = checkLean ? 'canli Lean 4 ikilisi vitrin' : 'derlenmis Lean 4 vitrin';
console.log(
  `✓ Dissal hukuki referans dogrulamasi gecti: ${passed}/${data.cases.length} vaka (${directCount} dogrudan girdi hesaplayici + ${showcaseCount} ${showcaseMode} kontrolu)`,
);

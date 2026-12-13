#!/usr/bin/env node
/**
 * Deterministik Turk Hukuku Hesap ve Taslak Denetim Araci (CLI + stdio MCP sunucusu).
 *
 * Lean 4 ikilisinden uretilen 95 altin test vektoruyle birebir dogrulanmis
 * `src/lib/leanCalculators.ts` ve `src/lib/draftingChecker.ts` cekirdeklerini
 * sifir harici bagimlilikla hem komut satirindan (JSON) hem de standart MCP
 * (JSON-RPC 2.0 stdio) uzerinden disari acar.
 *
 * Kullanim:
 *   node scripts/trlaw-tool.mjs list
 *   node scripts/trlaw-tool.mjs call trlaw_tmk_inheritance '{"hasSpouse":true,"zumre":"second","heads":1,"motherSide":"alive","fatherSide":"descendantsOnly"}'
 *   node scripts/trlaw-tool.mjs --mcp
 */

import { spawnSync } from 'node:child_process';
import { existsSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';
import {
  annualLeaveDays,
  calculateProceduralDeadline,
  computeGvkTax,
  computeHmkMonthlyDeadline,
  computeSeveranceKurus,
  computeTck7_2Temporal,
  computeTckChain,
  computeTmkInheritance,
  eTebligatServedDate,
  fracToString,
  fromIsoDate,
  noticeWeeks,
  TARIFF_2025_NON_WAGE,
  TARIFF_2025_WAGE,
  TARIFF_2026_NON_WAGE,
  TARIFF_2026_WAGE,
  toIsoDate,
} from './leanCalculators.ts';
import { checkDraftingTechnique } from './draftingChecker.ts';
import { evalBillTimelineTs, parseBillText } from './billParser.ts';

const TOOLS = [
  {
    name: 'trlaw_deadline',
    description:
      '2577 IYUK, 6100 HMK, 7201 m.7/a e-Tebligat (+5 gun) ve 2429 sayili Kanun tatilleri (2020-2035 Diyanet dini bayramlari ve yarim gun arefeler dahil) ile usul suresi hesaplar.',
    inputSchema: {
      type: 'object',
      required: ['regime', 'startDateIso'],
      properties: {
        regime: { type: 'string', enum: ['hmk', 'iyuk'] },
        startDateIso: { type: 'string', description: 'YYYY-MM-DD biciminde teblig veya UETS ulasma tarihi.' },
        useETebligat: { type: 'boolean', description: 'true ise 7201 m.7/a uyarinca +5 takvim gunu eklenir.' },
        hmkKind: {
          type: 'string',
          enum: ['cevapSuresi', 'istinafBasvurusu', 'temyizBasvurusu', 'ihtiyatiTedbirItiraz', 'ozelGun'],
        },
        hmkCustomDays: { type: 'integer' },
        hmkMonths: { type: 'integer', description: 'HMK m.92/2 takvim ayi hesabi istenirse ay sayisi.' },
        iyukSuit: { type: 'string', enum: ['idareDanistay', 'vergi', 'ozel'] },
        iyukCustomDays: { type: 'integer' },
        iyukFlow: { type: 'string', enum: ['dogrudan', 'm10_basvuru', 'm11_ust_makam'] },
        iyukElapsedBeforeAppeal: { type: 'integer' },
      },
    },
  },
  {
    name: 'trlaw_labor',
    description: '4857 sayili Is Kanunu ihbar oneli, yillik izin ve 1475 m.14 kidem tazminati hesabi.',
    inputSchema: {
      type: 'object',
      required: ['tenureMonths', 'workerAge', 'grossMonthlyTl', 'severanceCapTl', 'terminationReason'],
      properties: {
        tenureMonths: { type: 'integer' },
        workerAge: { type: 'integer' },
        underground: { type: 'boolean' },
        grossMonthlyTl: { type: 'number' },
        severanceCapTl: { type: 'number' },
        terminationReason: {
          type: 'string',
          enum: ['employerWithoutJustCause', 'employerJustCause', 'employeeResignation', 'employeeJustCause', 'retirementOrMilitary'],
        },
      },
    },
  },
  {
    name: 'trlaw_tck',
    description: '5237 sayili TCK m.31 (7593/2 dahil), m.35, m.39, m.62 ceza indirim zinciri ve m.66 dava zamanasimi hesabi.',
    inputSchema: {
      type: 'object',
      required: ['baseDays', 'age'],
      properties: {
        baseDays: { type: 'integer' },
        age: { type: 'integer' },
        culpability12to14: { type: 'string', enum: ['present', 'absent'] },
        isAttempt: { type: 'boolean' },
        attemptQuarter: { type: 'integer' },
        isAiding: { type: 'boolean' },
        applyM62: { type: 'boolean' },
        applyM31F4: { type: 'boolean' },
        offenseDateIso: { type: 'string', description: 'Opsiyonel suc tarihi (YYYY-MM-DD, TCK m.7/2 lehe kanun hesabi icin).' },
        decisionDateIso: { type: 'string', description: 'Opsiyonel karar tarihi (YYYY-MM-DD, TCK m.7/2 icin).' },
        ceiling: { type: 'string', enum: ['aggravatedLife', 'life', 'years20Plus', 'yearsGt5Lt20', 'yearsLe5'] },
      },
    },
  },
  {
    name: 'trlaw_gvk',
    description: '193 sayili GVK m.103 2025 veya 2026 ucret / ucret disi gelir vergisi tarifesi hesabi.',
    inputSchema: {
      type: 'object',
      required: ['incomeTl'],
      properties: {
        year: { type: 'integer', enum: [2025, 2026] },
        mode: { type: 'string', enum: ['wage', 'nonWage'] },
        incomeTl: { type: 'number' },
      },
    },
  },
  {
    name: 'trlaw_tmk_inheritance',
    description: '4721 sayili TMK m.495-506 tam kesir aritmetigiyle yasal miras, sakli pay ve tasarruf nisabi hesabi.',
    inputSchema: {
      type: 'object',
      required: ['hasSpouse', 'zumre'],
      properties: {
        hasSpouse: { type: 'boolean' },
        zumre: { type: 'string', enum: ['first', 'second', 'third', 'none'] },
        heads: { type: 'integer' },
        motherSide: { type: 'string', enum: ['alive', 'descendantsOnly', 'empty'] },
        fatherSide: { type: 'string', enum: ['alive', 'descendantsOnly', 'empty'] },
      },
    },
  },
  {
    name: 'trlaw_drafting_check',
    description:
      'Mevzuat Hazirlama Usul ve Esaslari Hakkinda Yonetmelik m.13 fikra, bent ve alt bent denetimi (m.1/3 belge turu ayrimiyla).',
    inputSchema: {
      type: 'object',
      required: ['text'],
      properties: {
        text: { type: 'string' },
        docKind: { type: 'string', enum: ['yonetmelik_cbk', 'kanun_teklifi', 'konsolide_kanun'] },
      },
    },
  },
  {
    name: 'trlaw_lint_bill',
    description:
      'TBMM kanun teklifi veya degisiklik kanunu cerceve maddelerini ayristirir; hedef kanun/madde/fikra/bent, islem turu (26 atomik tur), teselsul kaymasi ve CBK 10 m.7 / AY m.153/3-4 yururluk zaman cizelgesini denetler.',
    inputSchema: {
      type: 'object',
      required: ['text'],
      properties: {
        text: { type: 'string', description: 'Kanun teklifi veya degisiklik kanunu tam metni.' },
        publicationDate: { type: 'string', description: 'Opsiyonel Resmi Gazete yayim tarihi (YYYY-MM-DD).' },
        enactmentDate: { type: 'string', description: 'Opsiyonel TBMM kabul tarihi (YYYY-MM-DD).' },
        explicitEffectiveDate: { type: 'string', description: 'Opsiyonel acik yururluk tarihi (YYYY-MM-DD); yoksa CBK 10 m.7 geregi publicationDate kullanilir.' },
        repealDate: { type: 'string', description: 'Opsiyonel ilga yururluk tarihi (YYYY-MM-DD).' },
        replacementDate: { type: 'string', description: 'Opsiyonel yeni ikame duzenleme yururluk tarihi (YYYY-MM-DD).' },
        aymAnnulmentPublicationDate: { type: 'string', description: 'Opsiyonel AYM iptal karari Resmi Gazete yayim tarihi (YYYY-MM-DD).' },
        aymAnnulmentEffectiveDate: { type: 'string', description: 'Opsiyonel AYM iptal karari ertelenmis yururluk tarihi (YYYY-MM-DD, AY m.153/3 ust siniri 1 yil).' },
        coveredByTransitionalRule: { type: 'boolean', description: 'Yalniz somut ilga/iptal boslugunu acikca kapatan bir gecici madde dogrulandiysa true verilmelidir (varsayilan false).' },
      },
    },
  },
  {
    name: 'trlaw_temporal_diff',
    description:
      '6 mevzuat rejiminde (TCK m.31 7593/2, HMK m.109/4 7589, 5275 CGTIK 7242/7550/7593, 5510 Gecici m.95 EYT ve 7538, GVK m.103+m.23/18 2025 vs 2026 ve 5651 Ek m.3 TIB->BTK/Siber Guvenlik Baskanligi 7590) eski/yeni/uygulanacak hukuk uclu zamansal farkini Lean 4 cekirdegi uzerinden calistirir.',
    inputSchema: {
      type: 'object',
      properties: {
        regime: {
          type: 'string',
          enum: [
            'tck_31_law5377_and_7593',
            'hmk_109_4_law7589',
            'infaz_5275_law7242_and_7550',
            'emeklilik_5510_law7438_eyt_and_7538',
            'gvk_193_m23_18_2025_vs_2026',
            'tib_5651_law7590',
          ],
          description: 'Tekil sorgu icin mevzuat rejimi kimligi (batch verilmediginde zorunludur).',
        },
        batch: {
          type: 'array',
          description: 'Bos olmayan toplu sorgu dizisi; her oge tekil zamansal fark sorgusu bicimindedir.',
          items: { type: 'object' },
        },
        expected: {
          type: 'object',
          description: 'Opsiyonel beklenen old/new/applicable/classification parite denetimi nesnesi.',
        },
        transition: { type: 'string', description: 'Gecis kuralinin adi (orn. law7593_2026, law7242, law7550, law7593, law7438_eyt, law7538_disability).' },
        offenseDate: { type: 'string', description: 'YYYY-MM-DD biciminde suc tarihi.' },
        decisionDate: { type: 'string', description: 'YYYY-MM-DD biciminde karar tarihi.' },
        evaluationDate: { type: 'string', description: 'YYYY-MM-DD biciminde degerlendirme tarihi.' },
        filingDate: { type: 'string', description: 'YYYY-MM-DD biciminde dava acma tarihi (HMK).' },
        actDate: { type: 'string', description: 'YYYY-MM-DD biciminde islem tarihi (HMK).' },
        asOfDate: { type: 'string', description: 'YYYY-MM-DD biciminde halefiyet degerlendirme tarihi (TIB >= 2016-08-17).' },
        subjectScope: { type: 'string', enum: ['tib_agency_reference', 'tib_head_reference'], description: 'TIB atif kapsami.' },
        mentionContext: {
          type: 'string',
          enum: ['activeAuthorityGrant', 'activeProvisionalTransfer', 'explicitHistoricalOrMulga'],
          description: 'TIB metin baglami.',
        },
        annualTaxBase: { type: 'integer', description: 'Yillik gelir vergisi matrahi (TL, GVK).' },
        isWageIncome: { type: 'boolean', description: 'Ucret geliri ise true (GVK).' },
        isHighestWageEmployer: { type: 'boolean', description: 'En yuksek ucret alinan isveren ise true (GVK).' },
        taxYear: { type: 'integer', enum: [2025, 2026], description: 'Vergilendirme yili (GVK).' },
      },
    },
  },
];

const SCRIPT_DIR = dirname(fileURLToPath(import.meta.url));
const LEAN_TRLAW_BIN = resolve(SCRIPT_DIR, '../lean/.lake/build/bin/trlaw');

function isValidIsoCalendarDate(raw) {
  if (typeof raw !== 'string') return false;
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(raw);
  if (!m) return false;
  const year = Number(m[1]);
  const month = Number(m[2]);
  const day = Number(m[3]);
  if (year < 1 || month < 1 || month > 12 || day < 1) return false;
  const isLeap = (year % 4 === 0 && year % 100 !== 0) || year % 400 === 0;
  const dim = [0, 31, isLeap ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][month];
  return day <= dim;
}

function runTemporalDiffFallback(args) {
  if (!args || typeof args !== 'object' || Array.isArray(args)) {
    throw new Error('temporal_diff_error:expected_json_object');
  }
  if ('batch' in args) {
    throw new Error('temporal_diff_error:lean_binary_required_for_batch');
  }
  const regime = args.regime;
  if (regime === 'tib_5651_law7590') {
    const allowed = new Set(['regime', 'expected', 'subjectScope', 'mentionContext', 'asOfDate']);
    for (const k of Object.keys(args)) {
      if (!allowed.has(k)) throw new Error(`temporal_diff_error:unknown_or_unsupported_field:${k}`);
    }
    const { subjectScope, mentionContext, asOfDate } = args;
    if (subjectScope !== 'tib_agency_reference' && subjectScope !== 'tib_head_reference') {
      throw new Error(`temporal_diff_error:invalid_tib_scope:${String(subjectScope)}`);
    }
    if (
      mentionContext !== 'activeAuthorityGrant' &&
      mentionContext !== 'activeProvisionalTransfer' &&
      mentionContext !== 'explicitHistoricalOrMulga'
    ) {
      throw new Error(`temporal_diff_error:invalid_mention_context:${String(mentionContext)}`);
    }
    if (!isValidIsoCalendarDate(asOfDate)) {
      throw new Error(`temporal_diff_error:invalid_date:${String(asOfDate)}`);
    }
    if (asOfDate < '2016-08-17') {
      throw new Error('temporal_diff_error:out_of_scope_pre_671khk_asof_date:requires_ge_2016_08_17');
    }
    const isAgency = subjectScope === 'tib_agency_reference';
    const mkOutcome = (dateIso) => {
      if (mentionContext === 'explicitHistoricalOrMulga') {
        return { resolvedSuccessor: null, subjectScope, verdictStatus: 'sat' };
      }
      const successor =
        dateIso >= '2026-07-31'
          ? isAgency
            ? 'siber-guvenlik-baskanligi'
            : 'siber-guvenlik-baskani'
          : isAgency
            ? 'btk'
            : 'btk-baskani';
      return { resolvedSuccessor: successor, subjectScope, verdictStatus: 'undet' };
    };
    const oldOutcome = mkOutcome('2026-07-30');
    const newOutcome = mkOutcome('2026-07-31');
    const applicable = mkOutcome(asOfDate);
    const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
    const classification = same(oldOutcome, newOutcome)
      ? same(applicable, oldOutcome)
        ? 'unchanged'
        : 'transitional_divergent'
      : same(applicable, oldOutcome)
        ? 'transitional_protected'
        : same(applicable, newOutcome)
          ? 'outcome_changed'
          : 'transitional_divergent';
    const result = { old: oldOutcome, new: newOutcome, applicable, classification };
    const canonical = (v) => {
      if (v === null || typeof v !== 'object') return JSON.stringify(v);
      if (Array.isArray(v)) return `[${v.map(canonical).join(',')}]`;
      const keys = Object.keys(v).sort();
      return `{${keys.map((k) => `${JSON.stringify(k)}:${canonical(v[k])}`).join(',')}}`;
    };
    let parity = 'unverified_no_expected';
    const mismatches = [];
    if ('expected' in args && args.expected !== undefined) {
      const exp = args.expected;
      if (!exp || typeof exp !== 'object' || Array.isArray(exp)) {
        throw new Error('temporal_diff_error:expected_must_be_json_object');
      }
      const expKeys = Object.keys(exp);
      if (expKeys.length === 0) {
        throw new Error('temporal_diff_error:empty_expected_object');
      }
      const allowedExp = new Set(['old', 'new', 'applicable', 'classification']);
      for (const k of expKeys) {
        if (!allowedExp.has(k)) {
          throw new Error(`temporal_diff_error:unknown_expected_field:${k}`);
        }
        if (canonical(result[k]) !== canonical(exp[k])) {
          mismatches.push(`${k}: expected ${canonical(exp[k])}, got ${canonical(result[k])}`);
        }
      }
      if (mismatches.length > 0) {
        const mismatchPayload = {
          status: 'mismatch',
          regime,
          changeKind: 'statutory_institutional_succession',
          parity: 'mismatch',
          mismatches,
          result,
          engine: 'js_fallback',
        };
        const err = new Error(JSON.stringify(mismatchPayload));
        err.exitCode = 2;
        throw err;
      }
      parity = 'matched';
    }
    return {
      status: 'ok',
      regime,
      changeKind: 'statutory_institutional_succession',
      parity,
      mismatches: [],
      result,
      engine: 'js_fallback',
    };
  }
  throw new Error(`temporal_diff_error:lean_binary_required_for_regime:${String(regime ?? 'missing')}`);
}

function executeTool(name, args = {}) {
  switch (name) {
    case 'trlaw_deadline': {
      const regime = args.regime ?? 'hmk';
      const useETebligat = Boolean(args.useETebligat);
      const servedIso = useETebligat
        ? toIsoDate(eTebligatServedDate(fromIsoDate(args.startDateIso)))
        : args.startDateIso;

      if (regime === 'hmk' && typeof args.hmkMonths === 'number' && args.hmkMonths > 0) {
        const urgent = args.hmkKind === 'ihtiyatiTedbirItiraz';
        const res = computeHmkMonthlyDeadline(fromIsoDate(servedIso), args.hmkMonths, urgent);
        return {
          regime: 'hmk_monthly',
          inputDateIso: args.startDateIso,
          servedDateIso: servedIso,
          useETebligat,
          months: args.hmkMonths,
          urgent,
          rawEndIso: toIsoDate(res.rawEnd),
          hitRecess: res.hitRecess,
          finalDateIso: toIsoDate(res.finalDate),
          religiousCalendarVerified: res.religiousCalendarVerified,
        };
      }

      const res = calculateProceduralDeadline({
        regime,
        startDateIso: servedIso,
        iyukSuit: args.iyukSuit ?? 'vergi',
        iyukCustomDays: args.iyukCustomDays ?? 30,
        iyukFlow: args.iyukFlow ?? 'dogrudan',
        iyukElapsedBeforeAppeal: args.iyukElapsedBeforeAppeal ?? 0,
        includeNationalHolidays: true,
        hmkKind: args.hmkKind ?? 'istinafBasvurusu',
        hmkCustomDays: args.hmkCustomDays ?? 14,
      });
      return {
        inputDateIso: args.startDateIso,
        servedDateIso: servedIso,
        useETebligat,
        ...res,
      };
    }

    case 'trlaw_labor': {
      const tenureMonths = Number(args.tenureMonths ?? 0);
      const tYears = Math.floor(tenureMonths / 12);
      const tDays = Math.round((tenureMonths * 365) / 12);
      const nw = noticeWeeks(tenureMonths);
      const leave = annualLeaveDays(tYears, Number(args.workerAge ?? 30), Boolean(args.underground));
      const sevKurus = computeSeveranceKurus(
        Math.round(Number(args.grossMonthlyTl ?? 0) * 100),
        Math.round(Number(args.severanceCapTl ?? 0) * 100),
        tDays,
        args.terminationReason ?? 'employerWithoutJustCause',
      );
      return {
        tenureYears: tYears,
        tenureDays: tDays,
        noticeWeeks: nw,
        badFaithWeeks: nw * 3,
        annualLeaveDays: leave,
        severanceKurus: sevKurus,
        severanceTl: sevKurus / 100,
      };
    }

    case 'trlaw_tck': {
      const baseRes = computeTckChain({
        baseDays: Number(args.baseDays ?? 0),
        age: Number(args.age ?? 18),
        culpability12to14: args.culpability12to14 ?? 'present',
        isAttempt: Boolean(args.isAttempt),
        attemptQuarter: Number(args.attemptQuarter ?? 2),
        isAiding: Boolean(args.isAiding),
        applyM62: args.applyM62 !== undefined ? Boolean(args.applyM62) : true,
        applyM31F4: Boolean(args.applyM31F4),
        ceiling: args.ceiling ?? 'yearsGt5Lt20',
      });
      if (args.offenseDateIso) {
        const temporal = computeTck7_2Temporal({
          baseDays: Number(args.baseDays ?? 0),
          age: Number(args.age ?? 18),
          isAttempt: Boolean(args.isAttempt),
          attemptQuarter: Number(args.attemptQuarter ?? 2),
          isAiding: Boolean(args.isAiding),
          applyM62: args.applyM62 !== undefined ? Boolean(args.applyM62) : true,
          eligibleM31F4: Boolean(args.applyM31F4),
          offenseDateIso: String(args.offenseDateIso),
          decisionDateIso: String(args.decisionDateIso ?? '2026-12-09'),
        });
        return { ...baseRes, temporal };
      }
      return baseRes;
    }

    case 'trlaw_gvk': {
      const year = args.year === 2025 ? 2025 : 2026;
      const mode = args.mode === 'nonWage' ? 'nonWage' : 'wage';
      const tariff =
        year === 2026
          ? mode === 'wage'
            ? TARIFF_2026_WAGE
            : TARIFF_2026_NON_WAGE
          : mode === 'wage'
            ? TARIFF_2025_WAGE
            : TARIFF_2025_NON_WAGE;
      return {
        year,
        mode,
        ...computeGvkTax(tariff, Number(args.incomeTl ?? 0)),
      };
    }

    case 'trlaw_tmk_inheritance': {
      const res = computeTmkInheritance({
        hasSpouse: Boolean(args.hasSpouse),
        zumre: args.zumre ?? 'first',
        heads: Number(args.heads ?? 1),
        motherSide: args.motherSide ?? 'alive',
        fatherSide: args.fatherSide ?? 'alive',
      });
      return {
        spouseLegal: fracToString(res.spouseLegal),
        spouseReserved: fracToString(res.spouseReserved),
        kinGroupTotalLegal: fracToString(res.kinGroupTotalLegal),
        perKinHeadLegal: fracToString(res.perKinHeadLegal),
        perKinHeadReserved: fracToString(res.perKinHeadReserved),
        motherSideLegal: fracToString(res.motherSideLegal),
        motherSideReserved: fracToString(res.motherSideReserved),
        fatherSideLegal: fracToString(res.fatherSideLegal),
        fatherSideReserved: fracToString(res.fatherSideReserved),
        stateLegal: fracToString(res.stateLegal),
        totalReserved: fracToString(res.totalReserved),
        disposablePortion: fracToString(res.disposablePortion),
      };
    }

    case 'trlaw_drafting_check': {
      return checkDraftingTechnique(String(args.text ?? ''), args.docKind ?? 'yonetmelik_cbk');
    }

    case 'trlaw_lint_bill': {
      const parsed = parseBillText(String(args.text ?? ''));
      const opKindCounts = {};
      for (const op of parsed.ops) {
        opKindCounts[op.opKind] = (opKindCounts[op.opKind] ?? 0) + 1;
      }
      const hasTransitional = parsed.ops.some(
        (o) => o.opKind === 'transitional_rule' || o.opKind === 'add_provisional',
      );
      const timeline = args.publicationDate
        ? evalBillTimelineTs({
            publicationDate: String(args.publicationDate),
            enactmentDate: args.enactmentDate ? String(args.enactmentDate) : undefined,
            explicitEffectiveDate: args.explicitEffectiveDate ? String(args.explicitEffectiveDate) : undefined,
            repealDate: args.repealDate ? String(args.repealDate) : undefined,
            replacementDate: args.replacementDate ? String(args.replacementDate) : undefined,
            aymAnnulmentPublicationDate: args.aymAnnulmentPublicationDate
              ? String(args.aymAnnulmentPublicationDate)
              : undefined,
            aymAnnulmentEffectiveDate: args.aymAnnulmentEffectiveDate
              ? String(args.aymAnnulmentEffectiveDate)
              : undefined,
            coveredByTransitionalRule: args.coveredByTransitionalRule === true,
          })
        : null;
      return {
        ...parsed,
        timeline,
        summary: {
          frameArticleCount: parsed.frameCount,
          operationCount: parsed.ops.length,
          teselsulShiftHazardCount: parsed.ops.filter((o) => o.renumbersFollowing).length,
          effectiveArticleCount: parsed.ops.filter((o) => o.opKind === 'effective_date_rule').length,
          hasTransitionalClause: hasTransitional,
          opKindCounts,
        },
      };
    }

    case 'trlaw_temporal_diff': {
      if (existsSync(LEAN_TRLAW_BIN)) {
        const res = spawnSync(LEAN_TRLAW_BIN, ['temporal-diff', '--stdin'], {
          input: JSON.stringify(args ?? {}),
          encoding: 'utf8',
          maxBuffer: 16 * 1024 * 1024,
        });
        const rawOut = (res.stdout || '').trim();
        let parsedOut = null;
        if (rawOut) {
          try {
            parsedOut = JSON.parse(rawOut);
          } catch {
            parsedOut = null;
          }
        }
        if (res.status === 0 && parsedOut !== null) {
          return parsedOut;
        }
        const errCode = typeof res.status === 'number' ? res.status : 1;
        const errDetail = parsedOut
          ? JSON.stringify(parsedOut)
          : (res.stderr || rawOut || `lean_trlaw_exit_${errCode}`).trim();
        const err = new Error(errDetail);
        err.exitCode = errCode;
        throw err;
      }
      return runTemporalDiffFallback(args);
    }

    default:
      throw new Error(`Bilinmeyen arac: ${name}`);
  }
}

function runMcpStdio() {
  const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
  const send = (obj) => {
    process.stdout.write(`${JSON.stringify(obj)}\n`);
  };

  rl.on('line', (line) => {
    const trimmed = line.trim();
    if (!trimmed) return;
    let req;
    try {
      req = JSON.parse(trimmed);
    } catch {
      return;
    }
    const { id, method, params } = req;
    if (method === 'notifications/initialized') return;

    try {
      if (method === 'initialize') {
        send({
          jsonrpc: '2.0',
          id,
          result: {
            protocolVersion: '2024-11-05',
            capabilities: { tools: {} },
            serverInfo: { name: 'derleme-trlaw', version: '1.0.0' },
          },
        });
      } else if (method === 'tools/list') {
        send({ jsonrpc: '2.0', id, result: { tools: TOOLS } });
      } else if (method === 'tools/call') {
        const result = executeTool(params?.name, params?.arguments ?? {});
        send({
          jsonrpc: '2.0',
          id,
          result: {
            content: [{ type: 'text', text: JSON.stringify(result, null, 2) }],
          },
        });
      } else if (id !== undefined) {
        send({
          jsonrpc: '2.0',
          id,
          error: { code: -32601, message: `Desteklenmeyen yontem: ${method}` },
        });
      }
    } catch (err) {
      if (id !== undefined) {
        send({
          jsonrpc: '2.0',
          id,
          error: { code: -32000, message: err instanceof Error ? err.message : String(err) },
        });
      }
    }
  });
}

const argv = process.argv.slice(2);
if (argv[0] === '--mcp') {
  runMcpStdio();
} else if (argv[0] === 'list') {
  console.log(JSON.stringify(TOOLS.map((t) => ({ name: t.name, description: t.description })), null, 2));
} else if (argv[0] === 'call' && argv[1]) {
  try {
    const payload = argv[2] ? JSON.parse(argv[2]) : {};
    console.log(JSON.stringify(executeTool(argv[1], payload), null, 2));
  } catch (err) {
    console.error(err instanceof Error ? err.message : String(err));
    process.exit(typeof err?.exitCode === 'number' && err.exitCode > 0 ? err.exitCode : 1);
  }
} else {
  console.error('Kullanim: node scripts/trlaw-tool.mjs [list | call <arac> <json> | --mcp]');
  process.exit(1);
}

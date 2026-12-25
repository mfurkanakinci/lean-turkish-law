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
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readdirSync, readFileSync, renameSync, statSync, writeFileSync } from 'node:fs';
import { dirname, resolve, sep } from 'node:path';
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
  effectiveTckAge,
  computeTmkInheritance,
  eTebligatServedDate,
  fracToString,
  fromIsoDate,
  halfDayEveRollAlternative,
  hmkLatestReadingDeadline,
  noticeWeeks,
  noticeWeeksDuration,
  SEVERANCE_REASONS,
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
      '2577 IYUK, 6100 HMK, 7201 m.7/a e-Tebligat (+5 gun) ve 2429 sayili Kanun tatilleri (2020-2035 Diyanet dini bayramlari) ile usul suresi hesaplar. Varsayilan erken tarihtir; yarim gun arefe, adli tatil ve is sinifi okumalarinin daha gec tarihleri ayrica bildirilir.',
    inputSchema: {
      type: 'object',
      required: ['regime', 'startDateIso'],
      properties: {
        regime: { type: 'string', enum: ['hmk', 'iyuk'] },
        startDateIso: { type: 'string', description: 'YYYY-MM-DD biciminde teblig veya UETS ulasma tarihi.' },
        useETebligat: { type: 'boolean', description: 'true ise 7201 m.7/a uyarinca +5 takvim gunu eklenir.' },
        hmkKind: {
          type: 'string',
          enum: ['cevapSuresi', 'istinafBasvurusu', 'temyizBasvurusu', 'ihtiyatiTedbirItiraz', 'ozelGun', 'hmkKanuniGun'],
          description: 'ozelGun: hakim veya baska kanun suresi (m.104 uzatmaz); hmkKanuniGun: HMK nin tayin ettigi gun suresi.',
        },
        hmkRecessClass: {
          type: 'string',
          enum: ['notListed', 'exempt', 'unknown'],
          description: 'HMK m.103: exempt = adli tatilde gorulen is (nafaka, isci davasi, iflas vb.). Verilmezse unknown: erken tarih ve uzamali tarih birlikte bildirilir.',
        },
        hmkCustomDays: { type: 'integer' },
        hmkMonths: {
          type: 'integer',
          description: 'HMK m.92/2 takvim ayi hesabi istenirse ay sayisi. hmkKind ozelGun ise sure HMK suresi sayilmaz ve m.104 uzatmaz; is sinifi bilinmiyorsa finalDateIso uzamasiz tarihtir, uzamali tarih ordinaryRecessIso alanindadir.',
        },
        iyukSuit: { type: 'string', enum: ['idareDanistay', 'vergi', 'ozel', 'ivedi', 'merkeziSinav', 'ozelOtherStatute'] },
        iyukRollAnswerWindow: { type: 'boolean', description: 'm.10/m.11 30 gunluk cevap suresi tatilde uzar okumasi.' },
        iyukCustomDays: { type: 'integer' },
        iyukFlow: { type: 'string', enum: ['dogrudan', 'm10_sukut', 'm11_ust_makam'] },
        iyukElapsedBeforeAppeal: { type: 'integer', description: 'm.11 akisinda zorunlu: tebligden basvuruya kadar gecen gun.' },
        iyukRefusalNotificationDateIso: { type: 'string', description: 'm.11: acik ret teblig tarihi (varsa).' },
      },
    },
  },
  {
    name: 'trlaw_labor',
    description: '4857 sayili Is Kanunu ihbar oneli, yillik izin ve 1475 m.14 kidem tazminati hesabi. tenureMonths tamamlanan aydir, artan gunler tenureExtraDays alanina girilir (ay yukari yuvarlanmaz): kidem gunu tarihlerden degil ay x 365/12 + artan gun olarak yaklasik hesaplanir, artan gun yalniz 18 ve 36 ay ihbar sinirlarinda ust dilime gecirir. 4857 m.25/I, III, IV ile isveren feshinde employerWithoutJustCause kullanilir.',
    inputSchema: {
      type: 'object',
      required: ['tenureMonths', 'workerAge', 'grossMonthlyTl', 'severanceCapTl', 'terminationReason'],
      properties: {
        tenureMonths: { type: 'integer', description: 'Tamamlanan tam ay sayisi.' },
        tenureExtraDays: { type: 'integer', description: 'Tam aylardan artan gun (0-30).' },
        workerAge: { type: 'integer' },
        underground: { type: 'boolean' },
        grossMonthlyTl: { type: 'number' },
        severanceCapTl: { type: 'number' },
        terminationReason: {
          type: 'string',
          enum: Object.keys(SEVERANCE_REASONS),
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
        deafMute: { type: 'boolean', description: 'Sagir ve dilsiz fail (TCK m.33): yas grubu uc yas kaydirilir.' },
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
        zumre: { type: 'string', enum: ['first', 'second', 'third', 'none', 'cousinsOnly'] },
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
        claimDivisible: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        expressWaiverAtFiling: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        investigationClosed: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        defendantConsentToExpansion: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        priorM109_4IncreaseUsed: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        claimBecameDeterminable: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
        withinJudicialPeriod: { type: 'string', enum: ['yes', 'no', 'unknown'], description: 'HMK maddi olgusu; verilmezse unknown (sonuc .sat olmaz).' },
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
  {
    name: 'trlaw_validate_proposal',
    description:
      'Norm catismasi, zimni istisna, yetki dayanagi ve karsilastirmali islevsel esdegerlik aday kayitlarini schemas/proposal.schema.json kurallarina, Kelsen kademe sirasina ve yerel mevzuat dizinine gore diske yazmadan dogrular.',
    inputSchema: {
      type: 'object',
      additionalProperties: false,
      required: [
        'proposalKind',
        'asOfDate',
        'sourceProvision',
        'targetProvision',
        'sourceExcerpt',
        'confidence',
        'rationale',
      ],
      properties: {
        proposalKind: {
          type: 'string',
          enum: ['norm_conflict', 'implicit_exception', 'enabling_basis', 'functional_equivalence'],
          description: 'Aday iliski turu.',
        },
        asOfDate: {
          type: 'string',
          description: 'YYYY-MM-DD biciminde degerlendirme tarihi (1920-01-01..2100-12-31).',
        },
        sourceProvision: {
          type: 'object',
          description: 'Kaynak hukum kimligi (jurisdiction, instrumentType, instrumentNumber, article, opsiyonel paragraph/clause/title).',
        },
        targetProvision: {
          type: 'object',
          description: 'Hedef hukum kimligi (jurisdiction, instrumentType, instrumentNumber, article, opsiyonel paragraph/clause/title).',
        },
        conflictCriterion: {
          type: 'string',
          enum: [
            'lex_superior',
            'lex_specialis',
            'lex_posterior',
            'ay_m90_5_fundamental_rights',
            'ay_m104_17_statute_over_cbk',
            'unresolved_open_texture',
          ],
          description: 'Yalniz proposalKind=norm_conflict icin zorunlu catisma cozum ilkesi.',
        },
        sourceExcerpt: {
          type: 'string',
          description: 'Kaynak hukmun dogrudan metin alintisi (12-2000 karakter).',
        },
        targetExcerpt: {
          type: 'string',
          description: 'Opsiyonel hedef hukum dogrudan metin alintisi (12-2000 karakter).',
        },
        confidence: {
          type: 'string',
          enum: ['high', 'medium', 'exploratory'],
        },
        rationale: {
          type: 'string',
          description: 'Hukuki gerekce ve inceleme notu (15-3000 karakter).',
        },
      },
    },
  },
  {
    name: 'trlaw_stage_proposal',
    description:
      'Sema ve Kelsen kademe dogrulamasindan gecen norm iliskisi adayini dogrudan veri tabanina yazmadan proposals/ inceleme kuyruguna reviewStatus=pending_human_review ile kaydeder (icerik SHA-256 ile tekillestirir).',
    inputSchema: {
      type: 'object',
      additionalProperties: false,
      required: [
        'proposalKind',
        'asOfDate',
        'sourceProvision',
        'targetProvision',
        'sourceExcerpt',
        'confidence',
        'rationale',
      ],
      properties: {
        proposalKind: {
          type: 'string',
          enum: ['norm_conflict', 'implicit_exception', 'enabling_basis', 'functional_equivalence'],
        },
        asOfDate: { type: 'string', description: 'YYYY-MM-DD biciminde degerlendirme tarihi.' },
        sourceProvision: { type: 'object' },
        targetProvision: { type: 'object' },
        conflictCriterion: {
          type: 'string',
          enum: [
            'lex_superior',
            'lex_specialis',
            'lex_posterior',
            'ay_m90_5_fundamental_rights',
            'ay_m104_17_statute_over_cbk',
            'unresolved_open_texture',
          ],
        },
        sourceExcerpt: { type: 'string' },
        targetExcerpt: { type: 'string' },
        confidence: { type: 'string', enum: ['high', 'medium', 'exploratory'] },
        rationale: { type: 'string' },
      },
    },
  },
  {
    name: 'trlaw_list_proposals',
    description:
      'proposals/ inceleme kuyrugunda bekleyen aday norm iliskilerini listeler ve tur, hukuk duzeni veya mevzuat numarasina gore filtreler.',
    inputSchema: {
      type: 'object',
      additionalProperties: false,
      properties: {
        proposalKind: {
          type: 'string',
          enum: ['norm_conflict', 'implicit_exception', 'enabling_basis', 'functional_equivalence'],
        },
        jurisdiction: {
          type: 'string',
          enum: ['TR', 'ECHR', 'EU', 'UN_ICCPR', 'COE'],
        },
        instrumentNumber: {
          type: 'string',
          description: 'Kaynak veya hedef mevzuat numarasi filtresi (orn. 4857, 2709, ECHR).',
        },
        limit: {
          type: 'integer',
          description: 'Dondurulecek azami kayit sayisi (1-200, varsayilan 50).',
        },
      },
    },
  },
];

const SCRIPT_DIR = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(SCRIPT_DIR, '..');
const LEAN_TRLAW_BIN = resolve(REPO_ROOT, 'lean/.lake/build/bin/trlaw');
const DEFAULT_PROPOSALS_DIR = resolve(REPO_ROOT, 'proposals');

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

const PROPOSAL_KINDS = new Set([
  'norm_conflict',
  'implicit_exception',
  'enabling_basis',
  'functional_equivalence',
]);
const PROPOSAL_JURISDICTIONS = new Set(['TR', 'ECHR', 'EU', 'UN_ICCPR', 'COE']);
const PROPOSAL_INSTRUMENT_TYPES = new Set([
  'anayasa',
  'kanun',
  'khk',
  'cbk',
  'tuzuk',
  'yonetmelik',
  'teblig',
  'treaty',
  'supranational_act',
]);
const CONFLICT_CRITERIA = new Set([
  'lex_superior',
  'lex_specialis',
  'lex_posterior',
  'ay_m90_5_fundamental_rights',
  'ay_m104_17_statute_over_cbk',
  'unresolved_open_texture',
]);
const PROPOSAL_CONFIDENCE = new Set(['high', 'medium', 'exploratory']);
const KELSEN_TIER_RANK = {
  teblig: 1,
  yonetmelik: 2,
  tuzuk: 3,
  cbk: 4,
  kanun: 5,
  khk: 5,
  anayasa: 6,
  treaty: 6,
  supranational_act: 6,
};

const PROPOSAL_TOP_KEYS = new Set([
  'proposalKind',
  'asOfDate',
  'sourceProvision',
  'targetProvision',
  'conflictCriterion',
  'sourceExcerpt',
  'targetExcerpt',
  'confidence',
  'rationale',
]);
const PROVISION_REF_KEYS = new Set([
  'jurisdiction',
  'instrumentType',
  'instrumentNumber',
  'article',
  'paragraph',
  'clause',
  'title',
]);

let cachedCorpusInstruments = null;

function stripLeadingPrefix(rawId) {
  return String(rawId)
    .trim()
    .replace(/^t[0-9]+-/i, '')
    .toLowerCase();
}

function loadKnownCorpusInstruments() {
  if (cachedCorpusInstruments !== null) return cachedCorpusInstruments;
  const known = new Set();
  let indexed = false;

  const addLawKey = (rawKey, defaultType = 'kanun') => {
    if (!rawKey) return;
    const clean = stripLeadingPrefix(rawKey);
    if (clean === '2709') {
      known.add('TR:anayasa:2709');
      known.add('TR:kanun:2709');
    } else if (clean.startsWith('cbk-')) {
      const num = clean.slice(4);
      known.add(`TR:cbk:${num}`);
      known.add(`TR:cbk:${clean}`);
    } else if (clean.startsWith('khk-')) {
      const num = clean.slice(4);
      known.add(`TR:khk:${num}`);
      known.add(`TR:khk:${clean}`);
    } else if (clean.startsWith('yon-') || clean.startsWith('yon:')) {
      const num = clean.slice(4);
      known.add(`TR:yonetmelik:${num}`);
      known.add(`TR:yonetmelik:yon-${num}`);
    } else {
      known.add(`TR:${defaultType}:${clean}`);
    }
  };

  const resultsDir = existsSync(resolve(REPO_ROOT, 'results'))
    ? resolve(REPO_ROOT, 'results')
    : resolve(REPO_ROOT, 'out');
  const anchorsPath = resolve(resultsDir, 'statute_anchors.json');
  if (existsSync(anchorsPath)) {
    try {
      const doc = JSON.parse(readFileSync(anchorsPath, 'utf8'));
      indexed = true;
      for (const a of doc.anchors ?? doc.items ?? []) {
        const law = String(a.law ?? '').trim();
        const st = String(a.sourceType ?? 'primary_statute');
        if (st === 'international_treaty') {
          if (law.toUpperCase() === 'ECHR') known.add('ECHR:treaty:echr');
          if (law.toUpperCase() === 'ICCPR') known.add('UN_ICCPR:treaty:iccpr');
        } else if (st === 'secondary_regulation') {
          addLawKey(law, 'yonetmelik');
        } else {
          addLawKey(law, 'kanun');
        }
      }
    } catch {
      // Fall through cleanly if optional file is malformed
    }
  }

  for (const [relFile, extractFn] of [
    [
      resolve(resultsDir, 'secondary_dayanak_audit.json'),
      (doc) => [
        ...(doc.topEnablingPrimaryLaws ?? []).map((x) => x.lawNumber),
        ...(doc.topEnablingPrimaryArticles ?? []).map((x) => x.lawNumber),
      ],
    ],
    [
      resolve(resultsDir, 'fault_triage_and_age.json'),
      (doc) =>
        (doc.records ?? []).flatMap((r) => [
          String(r.sourceId ?? '').split(':')[0],
          String(r.targetId ?? '').split(':')[0],
        ]),
    ],
    [
      resolve(resultsDir, 'verified_cases_primary.json'),
      (doc) => (doc.cases ?? doc.verified20 ?? []).flatMap((c) => [c.sourceLaw, c.targetLaw]),
    ],
    [
      resolve(REPO_ROOT, 'public/data/linter-index.json'),
      (doc) => Object.keys(doc.laws ?? {}),
    ],
  ]) {
    const p = relFile;
    if (existsSync(p)) {
      try {
        const doc = JSON.parse(readFileSync(p, 'utf8'));
        indexed = true;
        for (const k of extractFn(doc)) addLawKey(k);
      } catch {
        // Ignore optional index errors
      }
    }
  }

  cachedCorpusInstruments = { indexed, known };
  return cachedCorpusInstruments;
}

function canonicalJson(val) {
  if (val === null || typeof val !== 'object') return JSON.stringify(val);
  if (Array.isArray(val)) return `[${val.map(canonicalJson).join(',')}]`;
  const keys = Object.keys(val).sort();
  return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalJson(val[k])}`).join(',')}}`;
}

function hasControlChars(str) {
  return /[\u0000-\u0008\u000B\u000C\u000E-\u001F\u007F]/.test(str);
}

function buildCanonicalProvisionId(prov) {
  const num = prov.instrumentNumber.toLowerCase();
  const artRaw = prov.article.trim().replace(/\s+/g, ' ');
  const artLower = artRaw.toLowerCase();
  let artSegment = `madde:${artLower}`;
  if (artLower.startsWith('ek ')) {
    artSegment = `ek:${artLower.slice(3).trim()}`;
  } else if (artLower.startsWith('gecici ')) {
    artSegment = `gecici:${artLower.slice(7).trim()}`;
  }
  const sub = [
    prov.paragraph ? `f${prov.paragraph.toLowerCase()}` : '',
    prov.clause ? `b${prov.clause.toLowerCase()}` : '',
  ]
    .filter(Boolean)
    .join(':');
  const suffix = sub ? `:${sub}` : '';
  if (prov.jurisdiction === 'TR') {
    const prefix =
      prov.instrumentType === 'cbk' && !num.startsWith('cbk-')
        ? `cbk-${num}`
        : prov.instrumentType === 'khk' && !num.startsWith('khk-')
          ? `khk-${num}`
          : prov.instrumentType === 'yonetmelik' || prov.instrumentType === 'tuzuk' || prov.instrumentType === 'teblig'
            ? `${prov.instrumentType}:${num}`
            : num;
    return `TR:${prefix}:${artSegment}${suffix}`;
  }
  return `${prov.jurisdiction}:${prov.instrumentType}:${num}:art:${artLower}${suffix}`;
}

function validateProvisionRef(raw, fieldName, errors) {
  if (!raw || typeof raw !== 'object' || Array.isArray(raw)) {
    errors.push(`${fieldName}:expected_object`);
    return null;
  }
  for (const k of Object.keys(raw)) {
    if (!PROVISION_REF_KEYS.has(k)) {
      errors.push(`${fieldName}:unknown_field:${k}`);
    }
  }
  const { jurisdiction, instrumentType, instrumentNumber, article, paragraph, clause, title } = raw;
  if (typeof jurisdiction !== 'string' || !PROPOSAL_JURISDICTIONS.has(jurisdiction)) {
    errors.push(`${fieldName}.jurisdiction:invalid_enum:${String(jurisdiction)}`);
  }
  if (typeof instrumentType !== 'string' || !PROPOSAL_INSTRUMENT_TYPES.has(instrumentType)) {
    errors.push(`${fieldName}.instrumentType:invalid_enum:${String(instrumentType)}`);
  }
  if (
    typeof instrumentNumber !== 'string' ||
    !/^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$/.test(instrumentNumber)
  ) {
    errors.push(`${fieldName}.instrumentNumber:invalid_pattern`);
  }
  if (
    typeof article !== 'string' ||
    article !== article.trim() ||
    /\s{2,}/.test(article) ||
    !/^[A-Za-z0-9][A-Za-z0-9/_ -]{0,39}$/.test(article)
  ) {
    errors.push(`${fieldName}.article:invalid_pattern`);
  }
  if (paragraph !== undefined) {
    if (typeof paragraph !== 'string' || !/^[A-Za-z0-9/_-]{1,16}$/.test(paragraph)) {
      errors.push(`${fieldName}.paragraph:invalid_pattern`);
    }
  }
  if (clause !== undefined) {
    if (typeof clause !== 'string' || !/^[A-Za-z0-9/_-]{1,16}$/.test(clause)) {
      errors.push(`${fieldName}.clause:invalid_pattern`);
    }
  }
  if (title !== undefined) {
    if (
      typeof title !== 'string' ||
      hasControlChars(title) ||
      title.trim().length < 2 ||
      title.trim().length > 240
    ) {
      errors.push(`${fieldName}.title:invalid_length_or_chars`);
    }
  }

  if (typeof jurisdiction === 'string' && typeof instrumentType === 'string') {
    if (instrumentType === 'anayasa' && jurisdiction !== 'TR') {
      errors.push(`${fieldName}:anayasa_requires_TR_jurisdiction`);
    }
    if (
      jurisdiction !== 'TR' &&
      instrumentType !== 'treaty' &&
      instrumentType !== 'supranational_act'
    ) {
      errors.push(`${fieldName}:foreign_jurisdiction_requires_treaty_or_supranational_act`);
    }
  }

  if (errors.some((e) => e.startsWith(`${fieldName}`))) {
    return null;
  }

  const normalized = {
    jurisdiction,
    instrumentType,
    instrumentNumber,
    article,
  };
  if (paragraph !== undefined) normalized.paragraph = paragraph;
  if (clause !== undefined) normalized.clause = clause;
  if (title !== undefined) normalized.title = title.trim();
  return normalized;
}

function validateProposalPayload(rawArgs) {
  const errors = [];
  if (!rawArgs || typeof rawArgs !== 'object' || Array.isArray(rawArgs)) {
    return { valid: false, errors: ['payload:expected_json_object'] };
  }

  for (const k of Object.keys(rawArgs)) {
    if (k === 'reviewStatus') {
      errors.push('reviewStatus:caller_override_forbidden_always_pending_human_review');
    } else if (!PROPOSAL_TOP_KEYS.has(k)) {
      errors.push(`payload:unknown_field:${k}`);
    }
  }

  const {
    proposalKind,
    asOfDate,
    sourceProvision: rawSource,
    targetProvision: rawTarget,
    conflictCriterion,
    sourceExcerpt,
    targetExcerpt,
    confidence,
    rationale,
  } = rawArgs;

  if (typeof proposalKind !== 'string' || !PROPOSAL_KINDS.has(proposalKind)) {
    errors.push(`proposalKind:invalid_enum:${String(proposalKind)}`);
  }

  if (!isValidIsoCalendarDate(asOfDate)) {
    errors.push(`asOfDate:invalid_iso_calendar_date:${String(asOfDate)}`);
  } else if (asOfDate < '1920-01-01' || asOfDate > '2100-12-31') {
    errors.push(`asOfDate:out_of_supported_range:${asOfDate}`);
  }

  const sourceProvision = validateProvisionRef(rawSource, 'sourceProvision', errors);
  const targetProvision = validateProvisionRef(rawTarget, 'targetProvision', errors);

  if (proposalKind === 'norm_conflict') {
    if (typeof conflictCriterion !== 'string' || !CONFLICT_CRITERIA.has(conflictCriterion)) {
      errors.push(`conflictCriterion:required_valid_enum_for_norm_conflict:${String(conflictCriterion)}`);
    } else if (sourceProvision && targetProvision) {
      const types = new Set([sourceProvision.instrumentType, targetProvision.instrumentType]);
      if (conflictCriterion === 'ay_m90_5_fundamental_rights') {
        const hasTreaty = types.has('treaty');
        const hasPrimaryLaw =
          (sourceProvision.jurisdiction === 'TR' &&
            (sourceProvision.instrumentType === 'kanun' || sourceProvision.instrumentType === 'khk')) ||
          (targetProvision.jurisdiction === 'TR' &&
            (targetProvision.instrumentType === 'kanun' || targetProvision.instrumentType === 'khk'));
        if (!hasTreaty || !hasPrimaryLaw) {
          errors.push('conflictCriterion:ay_m90_5_requires_treaty_and_TR_kanun_or_khk');
        }
      } else if (conflictCriterion === 'ay_m104_17_statute_over_cbk') {
        const bothTr = sourceProvision.jurisdiction === 'TR' && targetProvision.jurisdiction === 'TR';
        const hasCbk = types.has('cbk');
        const hasLawOrConst = types.has('kanun') || types.has('anayasa');
        if (!bothTr || !hasCbk || !hasLawOrConst) {
          errors.push('conflictCriterion:ay_m104_17_requires_TR_cbk_and_TR_kanun_or_anayasa');
        }
      }
    }
  } else if (conflictCriterion !== undefined) {
    errors.push('conflictCriterion:forbidden_unless_norm_conflict');
  }

  if (sourceProvision && targetProvision) {
    const srcId = buildCanonicalProvisionId(sourceProvision);
    const tgtId = buildCanonicalProvisionId(targetProvision);
    if (srcId === tgtId) {
      errors.push(`self_loop_forbidden:${srcId}`);
    }

    if (proposalKind === 'enabling_basis') {
      if (sourceProvision.jurisdiction !== 'TR' || targetProvision.jurisdiction !== 'TR') {
        errors.push('enabling_basis:requires_TR_jurisdiction_on_both_sides');
      } else {
        const srcRank = KELSEN_TIER_RANK[sourceProvision.instrumentType] ?? 0;
        const tgtRank = KELSEN_TIER_RANK[targetProvision.instrumentType] ?? 0;
        if (!(srcRank < tgtRank)) {
          errors.push(
            `enabling_basis:kelsen_tier_inversion:${sourceProvision.instrumentType}_cannot_derive_authority_from_${targetProvision.instrumentType}`,
          );
        }
      }
    }

    if (proposalKind === 'functional_equivalence') {
      const sameInstrument =
        sourceProvision.jurisdiction === targetProvision.jurisdiction &&
        sourceProvision.instrumentType === targetProvision.instrumentType &&
        sourceProvision.instrumentNumber.toLowerCase() === targetProvision.instrumentNumber.toLowerCase();
      if (sameInstrument) {
        errors.push('functional_equivalence:requires_distinct_instruments_or_jurisdictions');
      }
    }
  }

  if (typeof sourceExcerpt !== 'string' || hasControlChars(sourceExcerpt)) {
    errors.push('sourceExcerpt:expected_clean_string');
  } else {
    const trimmed = sourceExcerpt.trim();
    if (trimmed.length < 12 || trimmed.length > 2000) {
      errors.push(`sourceExcerpt:length_must_be_12_to_2000_got_${trimmed.length}`);
    }
  }

  if (targetExcerpt !== undefined) {
    if (typeof targetExcerpt !== 'string' || hasControlChars(targetExcerpt)) {
      errors.push('targetExcerpt:expected_clean_string');
    } else {
      const trimmedTgt = targetExcerpt.trim();
      if (trimmedTgt.length < 12 || trimmedTgt.length > 2000) {
        errors.push(`targetExcerpt:length_must_be_12_to_2000_got_${trimmedTgt.length}`);
      }
    }
  }

  if (typeof confidence !== 'string' || !PROPOSAL_CONFIDENCE.has(confidence)) {
    errors.push(`confidence:invalid_enum:${String(confidence)}`);
  }

  if (typeof rationale !== 'string' || hasControlChars(rationale)) {
    errors.push('rationale:expected_clean_string');
  } else {
    const trimmedRat = rationale.trim();
    if (trimmedRat.length < 15 || trimmedRat.length > 3000) {
      errors.push(`rationale:length_must_be_15_to_3000_got_${trimmedRat.length}`);
    }
  }

  if (errors.length > 0 || !sourceProvision || !targetProvision) {
    return { valid: false, errors };
  }

  const cleanSourceExcerpt = sourceExcerpt.trim();
  const cleanTargetExcerpt = targetExcerpt !== undefined ? targetExcerpt.trim() : undefined;
  const cleanRationale = rationale.trim();

  const hashBasis = {
    asOfDate,
    conflictCriterion: conflictCriterion ?? null,
    proposalKind,
    sourceExcerpt: cleanSourceExcerpt,
    sourceProvision: {
      article: sourceProvision.article.toLowerCase(),
      clause: sourceProvision.clause ? sourceProvision.clause.toLowerCase() : null,
      instrumentNumber: sourceProvision.instrumentNumber.toLowerCase(),
      instrumentType: sourceProvision.instrumentType,
      jurisdiction: sourceProvision.jurisdiction,
      paragraph: sourceProvision.paragraph ? sourceProvision.paragraph.toLowerCase() : null,
    },
    targetProvision: {
      article: targetProvision.article.toLowerCase(),
      clause: targetProvision.clause ? targetProvision.clause.toLowerCase() : null,
      instrumentNumber: targetProvision.instrumentNumber.toLowerCase(),
      instrumentType: targetProvision.instrumentType,
      jurisdiction: targetProvision.jurisdiction,
      paragraph: targetProvision.paragraph ? targetProvision.paragraph.toLowerCase() : null,
    },
  };
  const contentSha256 = createHash('sha256').update(canonicalJson(hashBasis), 'utf8').digest('hex');

  const corpus = loadKnownCorpusInstruments();
  const lookupInstrument = (prov) => {
    const key = `${prov.jurisdiction}:${prov.instrumentType}:${stripLeadingPrefix(prov.instrumentNumber)}`;
    if (corpus.known.has(key)) return true;
    if (!corpus.indexed || prov.jurisdiction !== 'TR') return null;
    if (
      prov.instrumentType === 'yonetmelik' ||
      prov.instrumentType === 'tuzuk' ||
      prov.instrumentType === 'teblig' ||
      prov.instrumentType === 'treaty'
    ) {
      return null;
    }
    return false;
  };

  const corpusCheck = {
    corpusIndexed: corpus.indexed,
    sourceInstrumentFound: lookupInstrument(sourceProvision),
    targetInstrumentFound: lookupInstrument(targetProvision),
    sourceCanonicalId: buildCanonicalProvisionId(sourceProvision),
    targetCanonicalId: buildCanonicalProvisionId(targetProvision),
  };

  const normalizedInput = {
    proposalKind,
    asOfDate,
    sourceProvision,
    targetProvision,
    ...(conflictCriterion !== undefined ? { conflictCriterion } : {}),
    sourceExcerpt: cleanSourceExcerpt,
    ...(cleanTargetExcerpt !== undefined ? { targetExcerpt: cleanTargetExcerpt } : {}),
    confidence,
    rationale: cleanRationale,
  };

  return {
    valid: true,
    errors: [],
    contentSha256,
    corpusCheck,
    normalizedInput,
  };
}

function resolveProposalsDir() {
  const override = process.env.TRLAW_PROPOSALS_DIR;
  if (override && override.trim()) {
    const raw = override.trim();
    if (hasControlChars(raw)) {
      throw new Error('proposal_queue_error:invalid_proposals_dir_env');
    }
    return resolve(raw);
  }
  return DEFAULT_PROPOSALS_DIR;
}

function formatUtcTimestamp(now = new Date()) {
  const pad = (n) => String(n).padStart(2, '0');
  const y = now.getUTCFullYear();
  const m = pad(now.getUTCMonth() + 1);
  const d = pad(now.getUTCDate());
  const hh = pad(now.getUTCHours());
  const mm = pad(now.getUTCMinutes());
  const ss = pad(now.getUTCSeconds());
  return {
    isoUtc: `${y}-${m}-${d}T${hh}:${mm}:${ss}Z`,
    compactUtc: `${y}${m}${d}T${hh}${mm}${ss}Z`,
  };
}

function readStagedProposals(proposalsDir) {
  if (!existsSync(proposalsDir)) return [];
  const entries = readdirSync(proposalsDir).filter((f) => f.endsWith('.json') && !f.startsWith('.'));
  const items = [];
  for (const fname of entries) {
    const full = resolve(proposalsDir, fname);
    if (!full.startsWith(`${proposalsDir}${sep}`)) continue;
    try {
      if (!statSync(full).isFile()) continue;
      const doc = JSON.parse(readFileSync(full, 'utf8'));
      if (doc && typeof doc === 'object' && typeof doc.proposalId === 'string') {
        items.push(doc);
      }
    } catch {
      // Skip unreadable file
    }
  }
  items.sort((a, b) => {
    const c = String(b.createdAt ?? '').localeCompare(String(a.createdAt ?? ''));
    return c !== 0 ? c : String(b.proposalId).localeCompare(String(a.proposalId));
  });
  return items;
}

function stageProposalToQueue(rawArgs) {
  const check = validateProposalPayload(rawArgs);
  if (!check.valid) {
    throw new Error(`proposal_validation_error:${check.errors.join(';')}`);
  }
  const proposalsDir = resolveProposalsDir();
  mkdirSync(proposalsDir, { recursive: true });

  const existingItems = readStagedProposals(proposalsDir);
  const dup = existingItems.find((it) => it.contentSha256 === check.contentSha256);
  if (dup) {
    return {
      status: 'ok',
      staged: true,
      deduplicated: true,
      proposalId: dup.proposalId,
      reviewStatus: 'pending_human_review',
      contentSha256: dup.contentSha256,
      fileName: `${dup.proposalId}.json`,
      proposal: dup,
    };
  }

  const { isoUtc, compactUtc } = formatUtcTimestamp();
  const { normalizedInput } = check;
  const proposalId = `prop-${normalizedInput.proposalKind}-${compactUtc}-${check.contentSha256.slice(0, 12)}`;
  if (!/^prop-(norm_conflict|implicit_exception|enabling_basis|functional_equivalence)-[0-9]{8}T[0-9]{6}Z-[0-9a-f]{12}$/.test(proposalId)) {
    throw new Error('proposal_queue_error:generated_id_failed_pattern');
  }

  const outPath = resolve(proposalsDir, `${proposalId}.json`);
  const tmpPath = resolve(proposalsDir, `.${proposalId}.${process.pid}.tmp`);
  if (!outPath.startsWith(`${proposalsDir}${sep}`) || !tmpPath.startsWith(`${proposalsDir}${sep}`)) {
    throw new Error('proposal_queue_error:path_escape_blocked');
  }

  const envelope = {
    schemaVersion: '1.0.0',
    proposalId,
    proposalKind: normalizedInput.proposalKind,
    reviewStatus: 'pending_human_review',
    createdAt: isoUtc,
    asOfDate: normalizedInput.asOfDate,
    sourceProvision: normalizedInput.sourceProvision,
    targetProvision: normalizedInput.targetProvision,
    ...(normalizedInput.conflictCriterion !== undefined
      ? { conflictCriterion: normalizedInput.conflictCriterion }
      : {}),
    sourceExcerpt: normalizedInput.sourceExcerpt,
    ...(normalizedInput.targetExcerpt !== undefined
      ? { targetExcerpt: normalizedInput.targetExcerpt }
      : {}),
    confidence: normalizedInput.confidence,
    rationale: normalizedInput.rationale,
    corpusCheck: check.corpusCheck,
    contentSha256: check.contentSha256,
  };

  writeFileSync(tmpPath, `${JSON.stringify(envelope, null, 2)}\n`, 'utf8');
  renameSync(tmpPath, outPath);

  return {
    status: 'ok',
    staged: true,
    deduplicated: false,
    proposalId,
    reviewStatus: 'pending_human_review',
    contentSha256: check.contentSha256,
    fileName: `${proposalId}.json`,
    proposal: envelope,
  };
}

function listProposalsFromQueue(rawArgs = {}) {
  if (!rawArgs || typeof rawArgs !== 'object' || Array.isArray(rawArgs)) {
    throw new Error('proposal_list_error:expected_json_object');
  }
  const allowed = new Set(['proposalKind', 'jurisdiction', 'instrumentNumber', 'limit']);
  for (const k of Object.keys(rawArgs)) {
    if (!allowed.has(k)) {
      throw new Error(`proposal_list_error:unknown_field:${k}`);
    }
  }
  if (rawArgs.proposalKind !== undefined && !PROPOSAL_KINDS.has(rawArgs.proposalKind)) {
    throw new Error(`proposal_list_error:invalid_proposalKind:${String(rawArgs.proposalKind)}`);
  }
  if (rawArgs.jurisdiction !== undefined && !PROPOSAL_JURISDICTIONS.has(rawArgs.jurisdiction)) {
    throw new Error(`proposal_list_error:invalid_jurisdiction:${String(rawArgs.jurisdiction)}`);
  }
  if (
    rawArgs.instrumentNumber !== undefined &&
    (typeof rawArgs.instrumentNumber !== 'string' || !/^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$/.test(rawArgs.instrumentNumber))
  ) {
    throw new Error('proposal_list_error:invalid_instrumentNumber');
  }
  let limit = 50;
  if (rawArgs.limit !== undefined) {
    if (!Number.isInteger(rawArgs.limit) || rawArgs.limit < 1 || rawArgs.limit > 200) {
      throw new Error(`proposal_list_error:invalid_limit:${String(rawArgs.limit)}`);
    }
    limit = rawArgs.limit;
  }

  const proposalsDir = resolveProposalsDir();
  const allItems = readStagedProposals(proposalsDir);
  const countsByKind = {
    norm_conflict: 0,
    implicit_exception: 0,
    enabling_basis: 0,
    functional_equivalence: 0,
  };
  for (const it of allItems) {
    if (Object.hasOwn(countsByKind, it.proposalKind)) {
      countsByKind[it.proposalKind] += 1;
    }
  }

  const instFilter =
    rawArgs.instrumentNumber !== undefined ? rawArgs.instrumentNumber.toLowerCase() : null;
  const filtered = allItems.filter((it) => {
    if (rawArgs.proposalKind && it.proposalKind !== rawArgs.proposalKind) return false;
    if (
      rawArgs.jurisdiction &&
      it.sourceProvision?.jurisdiction !== rawArgs.jurisdiction &&
      it.targetProvision?.jurisdiction !== rawArgs.jurisdiction
    ) {
      return false;
    }
    if (
      instFilter &&
      String(it.sourceProvision?.instrumentNumber ?? '').toLowerCase() !== instFilter &&
      String(it.targetProvision?.instrumentNumber ?? '').toLowerCase() !== instFilter
    ) {
      return false;
    }
    return true;
  });

  return {
    status: 'ok',
    totalCount: allItems.length,
    filteredCount: filtered.length,
    countsByKind,
    items: filtered.slice(0, limit),
  };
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
        // m.104 yalniz HMK'nin tayin ettigi sureyi uzatir (gun bazli yol ile ayni kural).
        const hmkPeriod = args.hmkKind !== 'ozelGun' && args.hmkKind !== 'ihtiyatiTedbirItiraz';
        const recessClass = args.hmkRecessClass ?? 'unknown';
        const subject = hmkPeriod && recessClass === 'notListed';
        const served = fromIsoDate(servedIso);
        const res = computeHmkMonthlyDeadline(served, args.hmkMonths, !subject);
        const finalDateIso = toIsoDate(res.finalDate);
        const otherIso = (urgent) => {
          const iso = toIsoDate(computeHmkMonthlyDeadline(served, args.hmkMonths, urgent).finalDate);
          return iso === finalDateIso ? undefined : iso;
        };
        const eveAlt = halfDayEveRollAlternative(res.afterRecess);
        const eveIso = eveAlt ? toIsoDate(eveAlt) : undefined;
        const latestIso = toIsoDate(
          hmkLatestReadingDeadline(res.rawEnd, hmkPeriod && recessClass !== 'exempt'),
        );
        return {
          regime: 'hmk_monthly',
          inputDateIso: args.startDateIso,
          servedDateIso: servedIso,
          useETebligat,
          months: args.hmkMonths,
          urgent: args.hmkKind === 'ihtiyatiTedbirItiraz' || recessClass === 'exempt',
          recessClass,
          rawEndIso: toIsoDate(res.rawEnd),
          hitRecess: res.hitRecess,
          finalDateIso,
          religiousCalendarVerified: res.religiousCalendarVerified,
          // Is sinifi m.103 disinda varsayildiysa, m.103 isi icin uzamasiz tarih de bildirilir.
          m103ExemptIso: subject ? otherIso(true) : undefined,
          // Is sinifi bilinmiyorsa uzamali tarih yalniz bilgi olarak verilir.
          ordinaryRecessIso: hmkPeriod && recessClass === 'unknown' ? otherIso(false) : undefined,
          eveAlternativeIso: eveIso,
          recessAlternativeIso: latestIso === (eveIso ?? finalDateIso) ? undefined : latestIso,
        };
      }

      const res = calculateProceduralDeadline({
        regime,
        startDateIso: servedIso,
        iyukSuit: args.iyukSuit ?? 'vergi',
        iyukCustomDays: args.iyukCustomDays ?? 30,
        iyukFlow: args.iyukFlow ?? 'dogrudan',
        iyukElapsedBeforeAppeal: args.iyukElapsedBeforeAppeal,
        iyukRefusalNotificationDateIso: args.iyukRefusalNotificationDateIso,
        includeNationalHolidays: true,
        hmkKind: args.hmkKind ?? 'istinafBasvurusu',
        hmkCustomDays: args.hmkCustomDays ?? 14,
        hmkRecessClass: args.hmkRecessClass ?? 'unknown',
        iyukRollAnswerWindow: args.iyukRollAnswerWindow === true,
      });
      return {
        inputDateIso: args.startDateIso,
        servedDateIso: servedIso,
        useETebligat,
        ...res,
      };
    }

    case 'trlaw_labor': {
      for (const k of ['tenureMonths', 'workerAge', 'grossMonthlyTl', 'severanceCapTl']) {
        if (typeof args[k] !== 'number' || !Number.isFinite(args[k]) || args[k] < 0) {
          throw new Error(`labor_error:missing_or_invalid:${k}`);
        }
      }
      if (!Object.hasOwn(SEVERANCE_REASONS, String(args.terminationReason))) {
        throw new Error(`labor_error:invalid_terminationReason:${String(args.terminationReason)}`);
      }
      const tenureMonths = args.tenureMonths;
      const extraDays = args.tenureExtraDays ?? 0;
      if (!Number.isInteger(extraDays) || extraDays < 0 || extraDays > 30) {
        throw new Error('labor_error:missing_or_invalid:tenureExtraDays');
      }
      const tYears = Math.floor(tenureMonths / 12);
      // Artan gun, tamamlanmamis bir sonraki hizmet yilini doldurmus sayilmaz.
      const tDays = Math.min(
        Math.round((tenureMonths * 365) / 12) + extraDays,
        extraDays > 0 ? (tYears + 1) * 365 - 1 : Number.POSITIVE_INFINITY,
      );
      const nw = noticeWeeksDuration(tenureMonths, extraDays);
      const underground = Boolean(args.underground);
      const leave = annualLeaveDays(tYears, args.workerAge, underground);
      const leaveOther = annualLeaveDays(tYears, args.workerAge, underground, 'addThenFloor');
      const sevKurus = computeSeveranceKurus(
        Math.round(args.grossMonthlyTl * 100),
        Math.round(args.severanceCapTl * 100),
        tDays,
        args.terminationReason,
      );
      return {
        tenureYears: tYears,
        tenureDays: tDays,
        noticeWeeks: nw,
        // Tam 18 ayda diger okuma ((c) bendi).
        noticeWeeksOtherReading:
          tenureMonths === 18 && extraDays === 0 ? noticeWeeks(18, 'bracketC') : undefined,
        // 4857 m.17/6: yalniz is guvencesi disindaki isci ve kotuye kullanilan fesih icin.
        badFaithWeeksIfOutsideJobSecurityAndAbusive: nw * 3,
        annualLeaveDays: leave,
        // Yer alti eklemesi ile yas tabaninin ters sirayla uygulandigi okuma.
        annualLeaveDaysOtherReading: leaveOther !== leave ? leaveOther : undefined,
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
        deafMute: Boolean(args.deafMute),
      });
      if (args.offenseDateIso) {
        const temporal = computeTck7_2Temporal({
          baseDays: Number(args.baseDays ?? 0),
          age: effectiveTckAge(Number(args.age ?? 18), Boolean(args.deafMute)),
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
      if (!['first', 'second', 'third', 'none', 'cousinsOnly'].includes(args.zumre)) {
        throw new Error('zumre zorunludur: first | second | third | none | cousinsOnly');
      }
      if (args.zumre === 'first' && !(Number.isInteger(args.heads) && args.heads >= 1)) {
        throw new Error('1. zumrede heads (altsoy kok sayisi, en az 1) zorunludur.');
      }
      if (args.zumre === 'second' && (args.motherSide === undefined || args.fatherSide === undefined)) {
        throw new Error('2. zumrede motherSide ve fatherSide zorunludur.');
      }
      const res = computeTmkInheritance({
        hasSpouse: Boolean(args.hasSpouse),
        zumre: args.zumre,
        heads: Number(args.heads ?? 0),
        motherSide: args.motherSide,
        fatherSide: args.fatherSide,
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

    case 'trlaw_validate_proposal': {
      return validateProposalPayload(args);
    }

    case 'trlaw_stage_proposal': {
      return stageProposalToQueue(args);
    }

    case 'trlaw_list_proposals': {
      return listProposalsFromQueue(args);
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

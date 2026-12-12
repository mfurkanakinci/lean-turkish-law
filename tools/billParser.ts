// Türk yasama tekniği çerçeve madde ayrıştırıcısı ve 5 katmanlı Yeni Kanun Ön-Denetim motoru.
// Python `derleme/bill_preaudit.py` ile 1:1 altın vektör paritesine sahiptir
// (`derleme/schemas/bill_parser_golden.json`, 18/18 ortak test vektörü).

export type BillOpKind =
  | 'amend_article'
  | 'amend_fikra'
  | 'amend_bent'
  | 'amend_subbent'
  | 'amend_sentence'
  | 'amend_heading'
  | 'amend_annex'
  | 'replace_phrase'
  | 'delete_phrase'
  | 'insert_phrase'
  | 'repeal_article'
  | 'repeal_fikra'
  | 'repeal_bent'
  | 'repeal_subbent'
  | 'add_article'
  | 'add_provisional'
  | 'reenact'
  | 'insert_before'
  | 'insert_after'
  | 'append'
  | 'renumber'
  | 'transitional_rule'
  | 'effective_date_rule'
  | 'application_date_rule'
  | 'execution_rule'
  | 'unsupported_operation';

export interface BillFrame {
  frameArticle: string;
  frameKind: 'madde' | 'gecici' | 'ek';
  text: string;
}

export interface BillOp {
  frameArticle: string;
  opKind: BillOpKind;
  targetLaw?: string | null;
  targetKind?: 'madde' | 'ek' | 'gecici' | 'ek-gecici';
  targetArticle?: string | null;
  targetFikra?: number | null;
  targetBent?: string | null;
  targetSubBent?: string | null;
  oldPhrase?: string;
  newPhrase?: string;
  anchorPhrase?: string;
  refersToPreRenumberOrdinal?: boolean;
  splitExecution?: boolean;
  renumbersFollowing: boolean;
  rawHeader?: string;
}

export interface ParsedBillResult {
  frameCount: number;
  frames: BillFrame[];
  ops: BillOp[];
}

export function trLower(s: string): string {
  return s
    .replace(/İ/g, 'i')
    .replace(/I/g, 'ı')
    .replace(/Ş/g, 'ş')
    .replace(/Ğ/g, 'ğ')
    .replace(/Ü/g, 'ü')
    .replace(/Ö/g, 'ö')
    .replace(/Ç/g, 'ç')
    .toLowerCase();
}

const ORDINAL_WORDS: Record<string, number> = {
  birinci: 1,
  ilk: 1,
  ikinci: 2,
  'üçüncü': 3,
  ucuncu: 3,
  'dördüncü': 4,
  dorduncu: 4,
  'beşinci': 5,
  besinci: 5,
  'altıncı': 6,
  altinci: 6,
  yedinci: 7,
  sekizinci: 8,
  dokuzuncu: 9,
  onuncu: 10,
  onbirinci: 11,
  'on birinci': 11,
  onikinci: 12,
  'on ikinci': 12,
  'onüçüncü': 13,
  'on üçüncü': 13,
  'ondördüncü': 14,
  'on dördüncü': 14,
  'onbeşinci': 15,
  'on beşinci': 15,
  'onaltıncı': 16,
  'on altıncı': 16,
  onyedinci: 17,
  'on yedinci': 17,
  onsekizinci: 18,
  'on sekizinci': 18,
  ondokuzuncu: 19,
  'on dokuzuncu': 19,
  yirminci: 20,
  yirmibirinci: 21,
  'yirmi birinci': 21,
};

const ORD_ALT = Object.keys(ORDINAL_WORDS)
  .sort((a, b) => b.length - a.length)
  .join('|');

function parseFikraToken(numS?: string, wordS?: string): number | null {
  if (numS && /^\d+$/.test(numS)) return parseInt(numS, 10);
  if (wordS) return ORDINAL_WORDS[trLower(wordS)] ?? null;
  return null;
}

export function splitFrameArticles(billText: string): BillFrame[] {
  const lines = billText.replace(/\r\n/g, '\n').replace(/\r/g, '\n').split('\n');
  const frames: BillFrame[] = [];
  let inQuote = false;
  let curNum: string | null = null;
  let curKind: 'madde' | 'gecici' | 'ek' = 'madde';
  let curLines: string[] = [];

  const reFrame = /^(?:(GEÇİCİ|GECICI|EK)\s+)?MADDE\s+(\d{1,3})\s*[-\u2013\u2014.:]\s*(.*)$/i;

  for (const ln of lines) {
    const s = ln.trim();
    if (!s) {
      if (curNum !== null) curLines.push('');
      continue;
    }
    if (!inQuote) {
      const m = s.match(reFrame);
      if (m) {
        if (curNum !== null) {
          frames.push({ frameArticle: curNum, frameKind: curKind, text: curLines.join('\n').trim() });
        }
        const kRaw = trLower(m[1] || '');
        curKind = kRaw.includes('geçici') || kRaw.includes('gecici') ? 'gecici' : kRaw === 'ek' ? 'ek' : 'madde';
        curNum = m[2];
        curLines = [s];
        const qCount = (s.match(/["“”]/g) || []).length;
        if (qCount % 2 === 1) inQuote = !inQuote;
        continue;
      }
    }
    if (curNum !== null) curLines.push(s);
    if (s.includes('“') || s.includes('”')) {
      for (const ch of s) {
        if (ch === '“') inQuote = true;
        else if (ch === '”') inQuote = false;
      }
    } else if ((s.match(/"/g) || []).length % 2 === 1) {
      inQuote = !inQuote;
    }
  }
  if (curNum !== null) {
    frames.push({ frameArticle: curNum, frameKind: curKind, text: curLines.join('\n').trim() });
  }
  return frames;
}

function extractHeaderBeforeQuote(frameText: string): string {
  const out: string[] = [];
  let inBlockQuote = false;
  for (const ln of frameText.split('\n')) {
    const s = ln.trim();
    if (!s) continue;
    const isInlinePhrase = /["”]\s+(?:ibare|şeklinde)/i.test(s);
    if (inBlockQuote) {
      if (/^[a-zçğıöşü]\)\s+(?:\d+|(?:Ek|Geçici)\s+\d+)/i.test(s)) {
        inBlockQuote = false;
        out.push(s);
        continue;
      }
      if ((s.endsWith('"') || s.endsWith('”')) && !(s.startsWith('"') || s.startsWith('“'))) {
        inBlockQuote = false;
      }
      continue;
    }
    if ((s.startsWith('"') || s.startsWith('“')) && !isInlinePhrase) {
      if (!((s.endsWith('"') || s.endsWith('”')) && s.length > 1)) {
        inBlockQuote = true;
      }
      continue;
    }
    out.push(s);
  }
  return out.join(' ');
}

const ORD_ITEM_PAT = `(?:(\\d{1,2})\\s*(?:inci|ıncı|üncü|uncu|nci|ncı|ncü|ncu|\\.)?|(${ORD_ALT}))`;
const ORD_LIST_PAT = `((?:${ORD_ITEM_PAT})(?:\\s*(?:,|ve)\\s*(?:${ORD_ITEM_PAT}))*)`;
const RE_ORD_ITEM = new RegExp(ORD_ITEM_PAT, 'gi');

function extractOrdinalList(s: string): number[] {
  const out: number[] = [];
  for (const m of s.matchAll(RE_ORD_ITEM)) {
    const v = parseFikraToken(m[1], m[2]);
    if (v !== null) out.push(v);
  }
  return out;
}

const RE_TARGET_LAW =
  /\b(\d{2,4})\s+sayılı\s+([^,.;:\n]{0,220}?Kanun(?:un|unun|una|u|a)?|[^,.;:\n]{0,220}?Kararname(?:nin|sine|si)?)\b/i;
const RE_EFFECTIVE = /\byürürlüğe\s+girer\b/i;
const RE_EXECUTION = /\bhükümlerini\b.{0,120}\byürütür\b/i;
const RE_TESELSUL = /(?:teselsül\s+ettirilmiştir|teselsül\s+ettirilmiş|yeniden\s+numaralandırılmıştır)/i;
const RE_ARTICLE_REF =
  /(?:(mülga|mulga)\s+)?(?:(ek\s+geçici|ek|geçici|gecici)\s+)?(\d{1,4})(?:\/([A-ZÇĞİÖŞÜa-z]))?\s*(?:inci|ıncı|üncü|uncu|nci|ncı|ncü|ncu|\.)?\s*madde(?:si|sinin|sine|sinde|sini)?/i;
const RE_FIKRA_REF = new RegExp(
  `(mevcut\\s+)?(?:(\\d{1,2})\\s*(?:inci|ıncı|üncü|uncu|nci|ncı|ncü|ncu|\\.)?|(${ORD_ALT}))\\s*fıkra(?:sı|sının|sına|sında|sından|ları|larının|larına|larında|larından)`,
  'gi',
);
const RE_BENT_REF = /\(([a-zçğıöşü]{1,2}|[A-ZÇĞİÖŞÜ]|I|II|III|IV|V|VI|\d{1,2})\)\s*(?:numaralı\s+)?(alt\s+bend|bent|bend)/gi;
const RE_REPLACE_PHRASE =
  /(?:yer\s+alan\s+)?["“]([^"”]{1,240})["”]\s+ibare(?:si|leri)\s+["“]([^"”]{1,240})["”](?:\s+şeklinde(?:\s+değiştiril(?:miş|miştir))?|(?=\s+ve\s+["“]))/gi;
const RE_DELETE_PHRASE =
  /(?:yer\s+alan\s+)?["“]([^"”]{1,240})["”]\s+ibare(?:si|leri)\s+(?:madde\s+metninden|metinden|fıkra\s+metninden)?\s*çıkarıl(?:mış|mıştır)/gi;
const RE_INSERT_PHRASE =
  /["“]([^"”]{1,240})["”]\s+ibaresinden\s+(?:sonra|önce)\s+gelmek\s+üzere\s+["“]([^"”]{1,240})["”]\s+ibare(?:si|leri)\s+eklen(?:miş|miştir)/gi;
const RE_CO_REPEAL_BENT =
  /\(([a-zçğıöşü]{1,2}|\d{1,2})\)\s*(?:numaralı\s+)?bendi\s+yürürlükten\s+kaldırıl(?:mış|mıştır)/gi;
const RE_CO_REPEAL_FIKRA = new RegExp(
  `${ORD_LIST_PAT}\\s*fıkra(?:sı|ları)\\s+yürürlükten\\s+kaldırıl(?:mış|mıştır)`,
  'gi',
);
const RE_QUOTED_ADDED_ART = /["“]\s*(GEÇİCİ|GECICI|EK)\s+MADDE\s+(\d{1,3})\b/i;
const RE_INSERT_AFTER = new RegExp(
  `${ORD_LIST_PAT}\\s*fıkra(?:sından|larından)\\s+sonra\\s+gelmek\\s+üzere(?:\\s+sırasıyla)?\\s+aşağıdaki\\s+fıkra(?:lar)?\\s+eklen`,
  'i',
);
const RE_INSERT_BEFORE = new RegExp(
  `${ORD_LIST_PAT}\\s*fıkra(?:sından|larından)\\s+önce\\s+gelmek\\s+üzere(?:\\s+sırasıyla)?\\s+aşağıdaki\\s+fıkra(?:lar)?\\s+eklen`,
  'i',
);

function parseSingleClauseOps(
  fnum: string,
  ftext: string,
  clause: string,
  inheritedLaw: string | null = null,
): BillOp[] {
  const hLow = trLower(clause);
  const lawM = clause.match(RE_TARGET_LAW);
  const targetLaw = lawM ? lawM[1] : inheritedLaw;
  const rest = lawM && lawM.index !== undefined ? clause.slice(lawM.index + lawM[0].length) : clause;

  const artM = rest.match(RE_ARTICLE_REF);
  let targetKind: 'madde' | 'ek' | 'gecici' | 'ek-gecici' = 'madde';
  let targetArticle: string | null = null;
  let isMulgaTarget = false;
  if (artM) {
    isMulgaTarget = Boolean(artM[1]);
    const kRaw = trLower(artM[2] || '');
    if (kRaw.includes('ek') && (kRaw.includes('geçici') || kRaw.includes('gecici'))) targetKind = 'ek-gecici';
    else if (kRaw.includes('geçici') || kRaw.includes('gecici')) targetKind = 'gecici';
    else if (kRaw === 'ek') targetKind = 'ek';
    targetArticle = artM[3] + (artM[4] ? `/${artM[4].toUpperCase()}` : '');
  }

  const qa = ftext.match(RE_QUOTED_ADDED_ART);
  if (targetArticle === null && qa) {
    const qk = trLower(qa[1]);
    targetKind = qk.includes('geçici') || qk.includes('gecici') ? 'gecici' : 'ek';
    targetArticle = qa[2];
  }

  const renumbers = RE_TESELSUL.test(clause);
  const ops: BillOp[] = [];

  const insAfter = rest.match(RE_INSERT_AFTER);
  const insBefore = rest.match(RE_INSERT_BEFORE);
  if (insAfter) {
    for (const fk of extractOrdinalList(insAfter[1])) {
      ops.push({
        frameArticle: fnum,
        opKind: 'insert_after',
        targetLaw,
        targetKind,
        targetArticle,
        targetFikra: fk,
        renumbersFollowing: renumbers,
      });
    }
  } else if (insBefore) {
    for (const fk of extractOrdinalList(insBefore[1])) {
      ops.push({
        frameArticle: fnum,
        opKind: 'insert_before',
        targetLaw,
        targetKind,
        targetArticle,
        targetFikra: fk,
        renumbersFollowing: renumbers,
      });
    }
  }

  const findLastFikra = (sub: string): { fk: number | null; existing: boolean } => {
    const matches = Array.from(sub.matchAll(RE_FIKRA_REF));
    if (matches.length === 0) return { fk: null, existing: false };
    const last = matches[matches.length - 1];
    return { fk: parseFikraToken(last[2], last[3]), existing: Boolean(last[1]) };
  };

  for (const pm of rest.matchAll(RE_REPLACE_PHRASE)) {
    const idx = pm.index ?? 0;
    const { fk, existing } = findLastFikra(rest.slice(Math.max(0, idx - 260), idx));
    const opP: BillOp = {
      frameArticle: fnum,
      opKind: 'replace_phrase',
      targetLaw,
      targetKind,
      targetArticle,
      targetFikra: fk,
      oldPhrase: pm[1].trim(),
      newPhrase: pm[2].trim(),
      renumbersFollowing: false,
    };
    if (existing) opP.refersToPreRenumberOrdinal = true;
    ops.push(opP);
  }
  for (const dm of rest.matchAll(RE_DELETE_PHRASE)) {
    const idx = dm.index ?? 0;
    const { fk } = findLastFikra(rest.slice(Math.max(0, idx - 260), idx));
    ops.push({
      frameArticle: fnum,
      opKind: 'delete_phrase',
      targetLaw,
      targetKind,
      targetArticle,
      targetFikra: fk,
      oldPhrase: dm[1].trim(),
      renumbersFollowing: false,
    });
  }
  for (const im of rest.matchAll(RE_INSERT_PHRASE)) {
    const idx = im.index ?? 0;
    const { fk } = findLastFikra(rest.slice(Math.max(0, idx - 260), idx));
    ops.push({
      frameArticle: fnum,
      opKind: 'insert_phrase',
      targetLaw,
      targetKind,
      targetArticle,
      targetFikra: fk,
      anchorPhrase: im[1].trim(),
      newPhrase: im[2].trim(),
      renumbersFollowing: false,
    });
  }

  if (ops.length > 0) {
    for (const rbm of rest.matchAll(RE_CO_REPEAL_BENT)) {
      const idx = rbm.index ?? 0;
      const { fk } = findLastFikra(rest.slice(Math.max(0, idx - 260), idx));
      const rbOp: BillOp = {
        frameArticle: fnum,
        opKind: 'repeal_bent',
        targetLaw,
        targetKind,
        targetArticle,
        targetBent: rbm[1],
        renumbersFollowing: false,
      };
      if (fk !== null) rbOp.targetFikra = fk;
      ops.push(rbOp);
    }
    for (const rfm of rest.matchAll(RE_CO_REPEAL_FIKRA)) {
      for (const fk of extractOrdinalList(rfm[1])) {
        ops.push({
          frameArticle: fnum,
          opKind: 'repeal_fikra',
          targetLaw,
          targetKind,
          targetArticle,
          targetFikra: fk,
          renumbersFollowing: false,
        });
      }
    }
    if (!insAfter && !insBefore && /aşağıdaki\s+(?:fıkra(?:lar)?|bent(?:ler)?)\s+eklen(?:miş|miştir)/i.test(hLow)) {
      ops.push({
        frameArticle: fnum,
        opKind: 'append',
        targetLaw,
        targetKind,
        targetArticle,
        renumbersFollowing: false,
      });
    }
    return ops;
  }

  const { fk } = findLastFikra(rest);
  let bentVal: string | null = null;
  let subBentVal: string | null = null;
  for (const bm of rest.matchAll(RE_BENT_REF)) {
    if (trLower(bm[2]).includes('alt')) subBentVal = bm[1];
    else if (bentVal === null) bentVal = bm[1];
    else subBentVal = bm[1];
  }

  let opKind: BillOpKind = 'unsupported_operation';
  if (/yeniden\s+düzenlenmiştir/i.test(hLow) || (isMulgaTarget && hLow.includes('değiştirilmiştir'))) {
    opKind = 'reenact';
  } else if (/geçici\s+madde\s+eklenmiştir/i.test(hLow)) {
    opKind = 'add_provisional';
  } else if (/ek\s+madde\s+eklenmiştir/i.test(hLow)) {
    opKind = 'add_article';
  } else if (/yürürlükten\s+kaldırılmıştır/i.test(hLow)) {
    if (subBentVal !== null) opKind = 'repeal_subbent';
    else if (bentVal !== null) opKind = 'repeal_bent';
    else if (fk !== null) opKind = 'repeal_fikra';
    else opKind = 'repeal_article';
  } else if (/aşağıdaki\s+fıkra(?:lar)?\s+eklenmiştir/i.test(hLow) || /fıkra\s+eklenmiştir/i.test(hLow)) {
    opKind = 'append';
  } else if (/başlığı(?:yla)?\s+birlikte\s+aşağıdaki\s+şekilde\s+değiştirilmiştir/i.test(hLow) || /aşağıdaki\s+şekilde\s+değiştirilmiştir/i.test(hLow)) {
    if (subBentVal !== null) opKind = 'amend_subbent';
    else if (bentVal !== null) opKind = 'amend_bent';
    else if (fk !== null) opKind = 'amend_fikra';
    else if (hLow.includes('cümlesi')) opKind = 'amend_sentence';
    else if (hLow.includes('başlığı') && targetArticle !== null) opKind = 'amend_heading';
    else opKind = 'amend_article';
  } else if (hLow.includes('eklenmiştir')) {
    opKind = 'append';
  }

  const out: BillOp = {
    frameArticle: fnum,
    opKind,
    targetLaw,
    targetKind,
    targetArticle,
    renumbersFollowing: renumbers,
  };
  if (fk !== null) out.targetFikra = fk;
  if (bentVal !== null) out.targetBent = bentVal;
  if (subBentVal !== null) out.targetSubBent = subBentVal;
  return [out];
}

function expandSubclauses(clause: string): Array<[string, string | null]> {
  const mSemi = clause.match(/(?:Kanun(?:un|unun|una)|Kararname(?:nin|sinin))\s*;\s*/i);
  if (!mSemi || mSemi.index === undefined) return [[clause, null]];
  const intro = clause.slice(0, mSemi.index + mSemi[0].length);
  const tail = clause.slice(mSemi.index + mSemi[0].length);
  const lawM = intro.match(RE_TARGET_LAW);
  const inherited = lawM ? lawM[1] : null;
  const parts = tail
    .split(/(?:^|\s)(?=[a-zçğıöşü]\)\s+)/)
    .map((p) => p.trim())
    .filter(Boolean);
  const letterParts = parts.filter((p) => /^[a-zçğıöşü]\)\s+/.test(p));
  if (inherited && letterParts.length >= 2) {
    return letterParts.map((p) => [p, inherited]);
  }
  return [[clause, null]];
}

export function parseFrameToOps(frame: BillFrame): BillOp[] {
  const fnum = frame.frameArticle;
  const ftext = frame.text;
  const header = extractHeaderBeforeQuote(ftext);

  if (RE_EFFECTIVE.test(ftext) && !RE_TARGET_LAW.test(header)) {
    return [{ frameArticle: fnum, opKind: 'effective_date_rule', renumbersFollowing: false, rawHeader: header.slice(0, 220) }];
  }
  if (RE_EXECUTION.test(ftext) && !RE_TARGET_LAW.test(header)) {
    const tLow = trLower(ftext);
    const splitExec = tLow.includes('meclisi başkanı') && tLow.includes('cumhurbaşkanı');
    return [{ frameArticle: fnum, opKind: 'execution_rule', splitExecution: splitExec, renumbersFollowing: false, rawHeader: header.slice(0, 220) }];
  }
  if (frame.frameKind === 'gecici' && !RE_TARGET_LAW.test(header)) {
    return [{ frameArticle: fnum, opKind: 'transitional_rule', renumbersFollowing: false, rawHeader: header.slice(0, 220) }];
  }

  const paraChunks = header
    .split(/(?=\(\d{1,2}\)\s+)/)
    .map((c) => c.trim())
    .filter(Boolean);
  const lawChunks = paraChunks.filter((c) => RE_TARGET_LAW.test(c));
  const topChunks = lawChunks.length >= 2 ? lawChunks : [header];

  const allOps: BillOp[] = [];
  for (const chunk of topChunks) {
    for (const [subClause, inhLaw] of expandSubclauses(chunk)) {
      allOps.push(...parseSingleClauseOps(fnum, ftext, subClause, inhLaw));
    }
  }
  return allOps;
}

export function parseBillText(billText: string): ParsedBillResult {
  const frames = splitFrameArticles(billText);
  const ops: BillOp[] = [];
  for (const fr of frames) ops.push(...parseFrameToOps(fr));
  return { frameCount: frames.length, frames, ops };
}

/** Excel CSV formül enjeksiyonuna karşı güvenli hücre kaçışı (baştaki boşluk/satır sonu dahil, UTF-8 BOM uyumlu). */
export function escapeCsvCell(value: unknown): string {
  let s = value === null || value === undefined ? '' : String(value);
  if (/^[\s\u00A0]*[=+\-@]|^[\t\r\n]/.test(s)) {
    s = `'${s}`;
  }
  if (/[",\r\n]/.test(s)) {
    return `"${s.replace(/"/g, '""')}"`;
  }
  return s;
}

export interface BillTimelineCheckInput {
  publicationDate: string;
  enactmentDate?: string;
  explicitEffectiveDate?: string;
  repealDate?: string;
  replacementDate?: string;
  aymAnnulmentPublicationDate?: string;
  aymAnnulmentEffectiveDate?: string;
  coveredByTransitionalRule?: boolean;
}

export interface BillTimelineCheckResult {
  outcome:
    | 'coherent'
    | 'coveredByTransitionalRegime'
    | 'invalidDateInput'
    | 'aymPostponementExceedsOneYear'
    | 'unbridgedRepealGap'
    | 'aymLegalVacuumRisk'
    | 'potentialOverlap';
  verdictStatus: 'sat' | 'viol' | 'undet';
  effectiveDate: string | null;
  reason?: string;
}

function parseIsoValid(iso: string | undefined): [number, number, number] | null {
  if (!iso) return null;
  const m = iso.match(/^(\d{4})-(\d{2})-(\d{2})$/);
  if (!m) return null;
  const y = Number(m[1]);
  const mo = Number(m[2]);
  const d = Number(m[3]);
  if (y < 1 || mo < 1 || mo > 12 || d < 1) return null;
  const leap = (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
  const maxD = mo === 2 ? (leap ? 29 : 28) : [4, 6, 9, 11].includes(mo) ? 30 : 31;
  if (d > maxD) return null;
  return [y, mo, d];
}

function addOneYearIso(iso: string): string {
  const p = parseIsoValid(iso)!;
  const y2 = p[0] + 1;
  const leap = (y2 % 4 === 0 && y2 % 100 !== 0) || y2 % 400 === 0;
  const maxD = p[1] === 2 ? (leap ? 29 : 28) : [4, 6, 9, 11].includes(p[1]) ? 30 : 31;
  const d2 = Math.min(p[2], maxD);
  return `${String(y2).padStart(4, '0')}-${String(p[1]).padStart(2, '0')}-${String(d2).padStart(2, '0')}`;
}

/** TrLaw.BillPreAudit.evalBillTimeline ile birebir esdeger TypeScript zaman cizelgesi denetimi. */
export function evalBillTimelineTs(inp: BillTimelineCheckInput): BillTimelineCheckResult {
  const optFields = [
    inp.publicationDate,
    inp.enactmentDate,
    inp.explicitEffectiveDate,
    inp.repealDate,
    inp.replacementDate,
    inp.aymAnnulmentPublicationDate,
    inp.aymAnnulmentEffectiveDate,
  ];
  if (!parseIsoValid(inp.publicationDate) || optFields.slice(1).some((v) => v !== undefined && !parseIsoValid(v))) {
    return { outcome: 'invalidDateInput', verdictStatus: 'undet', effectiveDate: null, reason: 'invalid_calendar_date' };
  }
  if (inp.enactmentDate && inp.publicationDate < inp.enactmentDate) {
    return { outcome: 'invalidDateInput', verdictStatus: 'undet', effectiveDate: null, reason: 'publication_before_enactment' };
  }
  const eff = inp.explicitEffectiveDate ?? inp.publicationDate;
  if (inp.aymAnnulmentPublicationDate && inp.aymAnnulmentEffectiveDate) {
    if (inp.aymAnnulmentEffectiveDate < inp.aymAnnulmentPublicationDate) {
      return {
        outcome: 'invalidDateInput',
        verdictStatus: 'undet',
        effectiveDate: null,
        reason: 'aym_effective_before_publication',
      };
    }
    if (inp.aymAnnulmentEffectiveDate > addOneYearIso(inp.aymAnnulmentPublicationDate)) {
      return {
        outcome: 'aymPostponementExceedsOneYear',
        verdictStatus: 'viol',
        effectiveDate: eff,
        reason: 'aym_m153_3_postponement_exceeds_one_year',
      };
    }
  }
  const covered = Boolean(inp.coveredByTransitionalRule);
  const repealGap = Boolean(inp.repealDate && inp.replacementDate && inp.repealDate < inp.replacementDate);
  const repealOverlap = Boolean(inp.repealDate && inp.replacementDate && inp.replacementDate < inp.repealDate);
  const aymVacuum = Boolean(inp.aymAnnulmentEffectiveDate && inp.aymAnnulmentEffectiveDate < eff);

  if (repealGap) {
    return covered
      ? { outcome: 'coveredByTransitionalRegime', verdictStatus: 'sat', effectiveDate: eff }
      : { outcome: 'unbridgedRepealGap', verdictStatus: 'viol', effectiveDate: eff, reason: 'unbridged_repeal_replacement_gap' };
  }
  if (aymVacuum) {
    return covered
      ? { outcome: 'coveredByTransitionalRegime', verdictStatus: 'sat', effectiveDate: eff }
      : { outcome: 'aymLegalVacuumRisk', verdictStatus: 'undet', effectiveDate: eff, reason: 'aym_m153_4_post_annulment_vacuum_review' };
  }
  if (repealOverlap) {
    return covered
      ? { outcome: 'coveredByTransitionalRegime', verdictStatus: 'sat', effectiveDate: eff }
      : { outcome: 'potentialOverlap', verdictStatus: 'undet', effectiveDate: eff, reason: 'potential_dual_regime_overlap' };
  }
  return { outcome: 'coherent', verdictStatus: 'sat', effectiveDate: eff };
}

export function buildSafeCsv(headers: string[], rows: Array<Array<unknown>>): string {
  const lines = [headers.map(escapeCsvCell).join(',')];
  for (const r of rows) {
    lines.push(r.map(escapeCsvCell).join(','));
  }
  return `\uFEFF${lines.join('\r\n')}\r\n`;
}

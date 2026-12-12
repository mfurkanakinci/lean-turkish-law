#!/usr/bin/env node
/**
 * Python `bill_preaudit.py` ile TypeScript `billParser.ts` arasindaki
 * 1:1 altin vektor paritesini dogrular (`../schemas/bill_parser_golden.json`).
 */
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseBillText, escapeCsvCell, evalBillTimelineTs } from './billParser.ts';

const here = dirname(fileURLToPath(import.meta.url));
const golden = JSON.parse(readFileSync(join(here, '../schemas/bill_parser_golden.json'), 'utf8'));

let failures = 0;
for (const v of golden.vectors) {
  const res = parseBillText(v.billText);
  if (res.frameCount !== v.expectedFrameCount) {
    console.error(`FAIL [${v.id}] frameCount expected=${v.expectedFrameCount} got=${res.frameCount}`);
    failures += 1;
    continue;
  }
  if (res.ops.length !== v.expectedOps.length) {
    console.error(`FAIL [${v.id}] ops.length expected=${v.expectedOps.length} got=${res.ops.length}`);
    failures += 1;
    continue;
  }
  for (let i = 0; i < v.expectedOps.length; i += 1) {
    const exp = v.expectedOps[i];
    const got = res.ops[i];
    for (const [k, ev] of Object.entries(exp)) {
      if (got[k] !== ev) {
        console.error(`FAIL [${v.id}] op[${i}].${k} expected=${JSON.stringify(ev)} got=${JSON.stringify(got[k])}`);
        failures += 1;
      }
    }
  }
}

// Formula injection guard sanity check (including leading spaces, tabs, and newlines)
for (const payload of ['=1+1', '+CMD()', '-2+3', '@SUM(A1:A2)', ' =1', '\n=1', '\t+CMD()', '  -2+3']) {
  const escaped = escapeCsvCell(payload);
  const inner = escaped.startsWith('"') ? escaped.slice(1) : escaped;
  if (!inner.startsWith("'")) {
    console.error(`FAIL CSV formula guard did not neutralize ${JSON.stringify(payload)} -> ${JSON.stringify(escaped)}`);
    failures += 1;
  }
}

// Timeline sanity checks (AY m. 153/3-4 & CBK 10 m. 7 Lean parity)
const tBeforePub = evalBillTimelineTs({
  publicationDate: '2026-07-31',
  aymAnnulmentPublicationDate: '2026-03-01',
  aymAnnulmentEffectiveDate: '2026-02-01',
});
if (tBeforePub.outcome !== 'invalidDateInput' || tBeforePub.verdictStatus !== 'undet' || tBeforePub.reason !== 'aym_effective_before_publication') {
  console.error('FAIL timeline aym_effective_before_publication:', tBeforePub);
  failures += 1;
}
const tOverYear = evalBillTimelineTs({
  publicationDate: '2026-07-31',
  aymAnnulmentPublicationDate: '2026-03-01',
  aymAnnulmentEffectiveDate: '2027-03-02',
});
if (tOverYear.outcome !== 'aymPostponementExceedsOneYear' || tOverYear.verdictStatus !== 'viol' || tOverYear.reason !== 'aym_m153_3_postponement_exceeds_one_year') {
  console.error('FAIL timeline aym_m153_3_postponement_exceeds_one_year:', tOverYear);
  failures += 1;
}

if (failures > 0) process.exit(1);
console.log(`✓ TypeScript bill parser golden suite + CSV guard + timeline parity gecti: ${golden.vectors.length}/${golden.vectors.length} vektor`);

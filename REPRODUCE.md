# Reproduction and Independent Verification Guide

This guide explains how to rebuild every Lean 4 theorem in `lean-turkish-law` (242 theorems, 0 `sorry`), verify the 252 golden test vectors and 39 statute anchors, run the deterministic CLI/MCP tool, and independently audit any published finding against official Turkish legal sources.

## 1. Prerequisites

- **Lean 4** (`v4.36.0` as pinned in `lean/lean-toolchain`) and `lake`
- **Node.js 22+** (native TypeScript type stripping, zero npm packages required)
- **Python 3.11+**

## 2. Rebuild Lean 4 and regenerate golden vectors

```bash
cd lean
lake build
lake exe trlaw golden > ../results/golden_vectors.json
```

The build must finish with **0 errors**, **0 warnings**, and **0 `sorry`** across all 126 Lake build jobs.

## 3. Verify Lean-to-TypeScript equivalence and statute anchors

```bash
node tools/verify_golden.mjs
python3 tools/verify_statute_anchors.py
```

If you maintain your own local Markdown copy of Turkish statutes (structured as `<lawNo>-<slug>/articles/madde-XXX.md`), you can also verify every anchor phrase directly against statutory text:

```bash
python3 tools/verify_statute_anchors.py --archive-dir /path/to/canonical/laws
```

## 4. Run the deterministic calculator CLI / MCP server

```bash
node tools/trlaw-tool.mjs list
node tools/trlaw-tool.mjs call trlaw_deadline \
  '{"regime":"hmk","startDateIso":"2026-03-01","useETebligat":true,"hmkKind":"istinafBasvurusu"}'
node tools/trlaw-tool.mjs --mcp
```

## 5. Independent verification of findings against official sources

Full raw statutory texts are not redistributed in this repository. Any verified finding (`TR-V01` through `TR-V20` in `results/verified_cases_primary.json` and `results/provenance_corrections.json`) can be checked independently without local archives:

1. Open the citing law and article on [Mevzuat Bilgi Sistemi](https://www.mevzuat.gov.tr/).
2. Confirm that the quoted citation appears in the active operative body (outside consolidation footnotes or amendment headers).
3. Open the cited target article on the same portal (or look up the Constitutional Court decision on [AYM Norm Kararlar Bilgi Bankası](https://normkararlarbilgibankasi.anayasa.gov.tr/)) to confirm repeal or annulment dates.
4. For citations to superseded codes (e.g., 1086 HUMK, 765 TCK, 6762 TTK, 818 BK), check the corresponding general transition bridge (e.g., HMK m. 447/2, 5252 m. 3/1, 6103 m. 7/1, 6101 m. 8/1) and whether its scope covers all legislation or laws only.

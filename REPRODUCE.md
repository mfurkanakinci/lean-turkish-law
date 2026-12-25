# Reproduction and Independent Verification Guide

<!-- AUTO:REPRODUCE_HEADER:START -->
This guide explains how to rebuild every Lean 4 theorem in `lean-turkish-law` (**1832** axiom-clean public theorems + **140** compile-time examples, **0** `sorry`, **225** Lake build jobs), verify **71/71** kernel-rejected negative controls, **40/40** Blueprint nodes (`results/blueprint.json`), **326** Lean golden vectors (**318** Lean–TypeScript parity including **40** Level 3 reasoning vectors + **8** Lean temporal vectors), **256**-cell `results/reasoning.json`, **47** external legal benchmark cases (23 direct-input + 24 compiled Lean showcase verdict/reason checks), **158** statute/regulation/treaty/comment anchors (154 primary + 1 secondary reg + 2 international treaties + 1 UN treaty-body comment; `158/158` `excerptSha256`), and **16/16** 1921–2026 Official Gazette archive SHA-256 digests, run the deterministic CLI/MCP tool, and independently audit any published finding against official Turkish legal sources.
<!-- AUTO:REPRODUCE_HEADER:END -->

## 1. Prerequisites

- **Lean 4** (`v4.36.0` as pinned in `lean-toolchain` and `lean/lean-toolchain`) and `lake`
- **Node.js 22+** (native TypeScript type stripping, zero npm packages required)
- **Python 3.11+**

## 2. Rebuild Lean 4, regenerate golden vectors, and run axiom & negative-control checks

```bash
cd lean
lake build --wfail
lake exe trlaw golden > ../results/golden_vectors.json
cd ..
python3 tools/audit_axioms.py
python3 tools/run_negative_controls.py --check
```

The build must finish with **0 errors**, **0 warnings**, and **0 `sorry`**; every public theorem must pass `#print axioms` using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`); and every negative control under `lean/NegativeControls/*.lean` must be rejected by the Lean 4 kernel.

## 3. Verify Lean–TypeScript parity, external legal oracle, statute anchors, and doc sync

```bash
node tools/verify_golden.mjs
node tools/verify_external_cases.mjs --check-lean
python3 tools/verify_statute_anchors.py
python3 tools/render_docs.py --check
```

If you maintain your own local Markdown copy of Turkish statutes (structured as `<lawNo>-<slug>/articles/madde-XXX.md`), you can also verify every anchor phrase and SHA-256 hash directly against statutory text:

```bash
python3 tools/verify_statute_anchors.py --archive-dir /path/to/canonical/laws --require-archive
```

## 4. Run the deterministic calculator CLI / MCP server

```bash
node tools/trlaw-tool.mjs list
node tools/trlaw-tool.mjs call trlaw_deadline \
  '{"regime":"hmk","startDateIso":"2026-03-01","useETebligat":true,"hmkKind":"istinafBasvurusu"}'
node tools/trlaw-tool.mjs --mcp
```

## 5. Independent verification of findings against official sources

Full raw statutory texts are not redistributed in this repository. Any verified finding (`TR-V01` through `TR-V20` in `results/verified_cases_primary.json`, `results/verified_cases_secondary.json`, `results/logical_errors_verified.json`, and `results/provenance_corrections.json`) can be checked independently without local archives:

1. Open the citing law and article on [Mevzuat Bilgi Sistemi](https://www.mevzuat.gov.tr/).
2. Confirm that the quoted citation appears in the active operative body (outside consolidation footnotes or amendment headers).
3. Open the cited target article on the same portal (or look up the Constitutional Court decision on [AYM Norm Kararlar Bilgi Bankası](https://normkararlarbilgibankasi.anayasa.gov.tr/)) to confirm repeal or annulment dates.
4. For citations to superseded codes (e.g., 1086 HUMK, 765 TCK, 6762 TTK, 818 BK), check the corresponding general transition bridge (e.g., HMK m. 447/2, 5252 m. 3/1, 6103 m. 7/1, 6101 m. 8/1) and whether its scope covers all legislation or laws only.

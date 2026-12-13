# What Lean 4 Proves (and Does Not Prove) in `lean-turkish-law`

Formalizing statutory law across thousands of articles mixes three very different kinds of software assurance: **Lean 4 kernel proofs**, **compiled deterministic runtime checks**, and **manual/archival legal verification**. This note draws the exact line between them for `lean-turkish-law`.

## 1. What the Lean 4 Kernel Actually Proves

Every claim below is verified directly by the Lean 4.36.0 kernel (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms; verified on every push by `python3 tools/audit_axioms.py --check`):

- **1,630 public axiom-clean theorems across 45 Blueprint-mapped modules (`116` zero-axiom):**
  - **Level 2 executable legal calculators (`161` theorems: `112` universal + `49` concrete `decide`):** Exact integer/calendar invariants across 10 statutory calculation engines — procedural deadlines (HMK, CMK, IYUK, IIK, Tebligat Kanunu), Law No. 5510 retirement & EYT eligibility, TMK 4721 intestate succession & reserved-share abatement (`sakli pay` / `tenkis`), Law No. 5275 sentence enforcement & conditional release, TCK 5237 sentencing steps (including Law No. 7593 Art. 2 age-group reforms & Art. 7/2 *lex mitior*), Law No. 4857 severance/notice/leave calculations, TBK 6098 interest & prescription, and VUK 213 tax deadlines.
  - **Level 3 defeasible legal reasoning (`1,310` theorems: `948` universal + `109` finite exhaustive + `253` concrete `decide`):** 19 defeasible reasoning modules (using Dung grounded semantics and explicit multi-reading matrices rather than forcing a single contested doctrinal reading), including the 256-cell KVKK m. 7 × Law 5651 / VUK reading matrix, Constitutional Court (AYM) / TCK showcases, and 4-valued `Verdict` monotonicity/non-override invariants.
  - **Level 1 structural, temporal & spotlight-graph invariants (`159` theorems: `91` universal + `68` concrete `decide`):**
    - Exact spotlight fault-list equality theorems (`TrLaw.ExactFaultLists.exact_repealed_list_spotlight_all`: 8 kernel-proved spotlight faults) and 28 compile-time logical-error fixtures (`TrLaw.LogicalErrors`).
    - Subclause impact trees (`TrLaw.SubclauseImpact`), TBMM bill pre-audit (`TrLaw.BillPreAudit`), dated obsolete-institution succession (`TrLaw.InstitutionSuccession`, including the dual-date TIB -> BTK -> Siber Guvenlik Baskanligi witness under Law No. 7590 Art. 27/2-i), and triple-outcome temporal legislative diff (`TrLaw.TemporalDiff` + `TrLaw.TemporalWitnesses`: `12` universal temporal theorems + `21` closed `by decide` witnesses across 5 statutory regimes).
- **61 kernel-rejected negative controls (`NC01`–`NC61`):** Deliberately false statutory claims (e.g., skipping TCK Art. 7/2 *lex mitior*, violating reserved-share caps, misapplying HMK Art. 448 chronology) that the Lean 4 kernel MUST reject by proof failure (`run_negative_controls.py --check`).

## 2. What Compiled Deterministic Runtime & SMT Tooling Checks (Not Kernel-Proved)

- **Full-corpus citation linter (`TrLaw.FullCorpus`, `lake exe trlaw`):** Runs as a **compiled deterministic binary** over `35,025` canonical primary article nodes (`29,204` active; `136,859` subclause nodes, `38,147` checked primary + secondary citations, `2,584` flagged anomalies). These full-corpus scan totals are deterministic runtime outputs — they are **not** claimed as kernel-proved full-corpus theorems.
- **Lean + Z3/SMT differential temporal diff (`tools/smt_temporal_diff.py`):** Verifies `1,250/1,250` triple-outcome (`old` / `new` / `applicable`) parity cases between independent Z3/SMT models and the compiled Lean 4 `lake exe trlaw temporal-diff --stdin` executable, plus `4` Z3 boundary syntheses, `5/5` fault-injection mutation checks, `15/15` invalid-input rejections, and `16/16` 3-way TypeScript parity checks.
- **TBMM 5-layer bill pre-auditor (`tools/billParser.ts`, `trlaw_lint_bill`):** Deterministic Python–TypeScript parity (`18/18` golden suite) backtested against `14` enacted 2024–2026 Official Gazette laws (`696` operations, `26/26` pre-amendment matches, `533` paragraph-shift barriers).
- **Bidirectional statute, regulation & treaty text checks (`tools/verify_statute_anchors.py`):** Verifies `158/158` comment-stripped Lean definitions against verbatim `excerptSha256` digests and `16/16` 1921–2026 Official Gazette / TBMM archive SHA-256 records.
- **Lean–TypeScript golden parity (`tools/verify_golden.mjs`, `tools/verify_external_cases.mjs`):** Verifies `323` Lean golden vectors (`315` Lean–TS parity + `8` Lean temporal) and `47` external legal benchmark cases.

## 3. What Manual & Archival Verification Covers (Not Proved)

- **Confirmed genuine faults (`results/summary.json["faultSplit"]`):** `72` flagged faults manually verified case-by-case against `mevzuat.gov.tr` and Constitutional Court (AYM) records (`20` primary spotlight + `20` secondary spotlight + `32` logical-error cases), plus `4` faults found by manual reading only (`0` unverified LLM-as-judge faults).
- **Extractor blind benchmarks (`results/extractor_eval.json`, `results/subclause_eval.json`):** Frozen precision/recall evaluations against hand-checked statutory samples.

## 4. What Lean 4 Does Not Prove

- **Unencoded statutory exceptions or judicial discretion:** Every calculator and defeasible module proves properties of the explicitly encoded statutory rules and reading assumptions; open-textured judicial evaluation (e.g., equitable discretion, evidentiary weight, uncodified Court of Cassation distinctions) remains outside the kernel.
- **Complete legal currency beyond `as_of`:** Official Gazette amendments enacted after `as_of` (`2026-12-13`) are not reflected until ingested and re-verified.
- **Official legal authority or legal advice:** Authoritative Turkish legislation is published on [mevzuat.gov.tr](https://www.mevzuat.gov.tr/) and the Official Gazette ([resmigazete.gov.tr](https://www.resmigazete.gov.tr/)).

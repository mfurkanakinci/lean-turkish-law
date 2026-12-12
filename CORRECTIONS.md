# Corrections and Rejected Candidates Ledger

Errors discovered during code, legal, and source-text audits are recorded here rather than silently overwritten, together with representative automated candidates rejected after full-text legal review.

## Recorded Corrections

### CORR-01 — 2026-12-09 — TCK m. 31 juvenile sentence caps (`TrLaw/Codes/Tck5237.lean`)
- **Before:** The initial version encoded the 2005 original caps of **7 years** (ages 12–15) and **12 years** (ages 15–18) and proved them in Lean 4 with zero `sorry`.
- **After:** Updated to the current statutory caps amended by Law 5377 m. 5 (**9 years** and **15 years**) and added the Law 7593 m. 2 exception (`TCK m. 31/4`), along with build-time statute anchors (`tools/verify_statute_anchors.py`).
- **Takeaway:** Formal proof guarantees internal consistency of the encoded rule, not alignment with the current statutory text.

### CORR-02 — 2026-12-09 — TMK m. 495–506 inheritance & reserved shares (`TrLaw/Codes/Tmk4721.lean`)
- **Before:** Second-zumre mother and father sides shared a single boolean flag (producing the wrong disposable portion when one parent survived and the other was represented by siblings), and third-zumre shares unconditionally divided by 4.
- **After:** Modeled mother and father sides independently (`alive | descendantsOnly | empty`), proving the mixed case (spouse + living mother + predeceased father's child → `7/16` disposable). Removed hardcoded `/4` in third zumre and explicitly noted TMK m. 499/3 exclusion of cousins when a spouse survives.
- **Takeaway:** A conservation theorem (`sum = 1`) still holds on an incorrect legal split; individual legal scenarios must be checked against statutory text.

### CORR-03 — 2026-12-09 — Secondary document-level transition provision transfer
- **Before:** None of the 661 secondary document-level stale-code mentions received matched transition provisions, and unmatched entries displayed `"Genel geçiş hükmü yok"`.
- **After:** Expanded verified transition bridges to 18 repealed codes (17 distinct provisions) with explicit scope (`all_mevzuat` vs `laws_only`), matching 236/243 primary and 476/661 secondary mentions and relabeling unmatched entries as `"Bu taramada geçiş hükmü eşleştirilmedi"`.
- **Takeaway:** Statutory transition bridges written for `"diğer kanunlarda"` must not be blindly extrapolated to secondary regulations.

### CORR-04 — 2026-12-09 — AYM deferral period discrepancy (7 months vs 9 months)
- **Before:** Four pending AYM rows (`1512 m.148`, `4458 m.216`, `4737 m.4`, `5174 m.53`) displayed only the 7-month summary metadata without surfacing the 9-month footnote in consolidated statute texts.
- **After:** Surfaced both figures explicitly with a verification note pointing to the Official Gazette decision text.

<!-- AUTO:CORR_LATEST:START -->
### CORR-05 — 2026-12-09 (updated 2026-12-12) — Honest proof classification & full axiom audit
- **Before:** Executable calculator theorems, graph/audit checks, and hardcoded list `by decide` checks were reported as a single combined count, and `#print axioms` covered only 59 theorems.
- **After:** Hardcoded record checks in `LogicalErrors.lean`, `EnhancementsAudit.lean`, and `TextReader.lean` were demoted from `theorem` to compile-time `example` (**119** examples, excluded from theorem totals). All **1523** remaining public theorems are automatically checked by `tools/audit_axioms.py` (**1523/1523** axiom-clean: **155** executable + **1310** Level 3 reasoning + **58** graph/audit).

### CORR-06 — 2026-12-11 — GVK m. 23/18 exemption, TCK m. 31/4 offense guard, boilerplate isolation, negative controls, fault-split & CI
- **Before:** `Gvk193.lean` modeled Art. 103 brackets without the Art. 23/18 minimum-wage income tax exemption; `Tck5237.lean` accepted a raw `applyM31F4 : Bool` without constraining to the statutory catalog offenses (Arts. 81, 82, 87/2, 87/4); primary fault counts mixed effective-date/repeal boilerplate clauses (`535` edges) into substantive citations; `Tmk4721.lean` and `MirasTenkis4721.lean` were counted as two separate engines; `summary.json` lacked an explicit proved-vs-read fault split; and the repository had no GitHub Actions CI or negative-control suite.
- **After:** Formalized GVK m. 23/18, added `Tck31OffenseCategory`, consolidated TMK 4721 into a single unified engine (`10` total engines), separated amending (`991`) and boilerplate (`535`) clauses, added explicit `faultSplit` reporting (`8` kernel-proved spotlight / `2,584` compiled runtime-linter flagged / `72` text-confirmed genuine / `4` reading-only / `0` LLM-only), and added automated GitHub Actions CI (`.github/workflows/ci.yml`).

### CORR-07 — 2026-12-11 — Level 3 legal reasoning: four-valued verdicts, KVKK × 5651/VUK reading space & constitutional/criminal hierarchy
- **Scope:** Added three formally verified Level 3 modules (`TrLaw.Reasoning.Verdict`, `TrLaw.Reasoning.Kvkk5651Readings`, `TrLaw.Reasoning.NormHierarchyTemporal`, plus `TrLaw.Reasoning.Export`) totaling **1310** axiom-clean theorems (**948** universal + **109** finite exhaustive + **253** concrete `decide`).
- **Key guarantees:** Proof-carrying four-valued `Verdict` (`sat`/`viol`/`undet`/`conf`) that preserves all reasons across mixed `and`/`or` cells and never collapses open texture or missing facts into violations; exact **256**-cell (`16×4×4`) KVKK m. 7 × 5651 m. 5/3–6/1-b × VUK m. 253 × Silme Yönetmeliği interpretation space (`results/reasoning.json`, 4 sensitivity witnesses, unique compliant reference profile `p4`); constitutional norm hierarchy and dual-axis time (`AY m. 11, 13, 90/5, 104/17, 152/3–4, 153/3–5`, `TCK m. 7/1–4`, `5275 m. 98/1-a–b, 101`, `5252 m. 9/3`); **51/51** kernel-rejected negative controls (`NC01`–`NC51`); **323** Lean–TS parity vectors (40 reasoning); **23** external benchmark cases; and **111** statute/regulation text anchors.

### CORR-08 — 2026-12-11 — 1921–2011 Official Gazette first-print SHA-256 verification & historical repeal/AYM date coverage
- **Before:** Historical repeal and AYM annulment dates were missing on `86` enabling-clause edges (`date_unknown`), `57` of `176` AYM-annulled primary nodes (`67.6%` coverage), and `82` of `3,323` repealed primary nodes; broken primary citations had dates on `463` edges; and `statute_anchors.json` only checked consolidated texts.
- **After:** Filled `34` Official Gazette–verified whole-law repeal dates and tightened semicolon-bounded `RE_MULGA`/`RE_IPTAL` extraction (eliminating re-enactment false positives on `2872:madde:4` and `3254:madde:17`), cutting unknown enabling-clause dates from `86` to **`16`** (`-81.4%`), lifting AYM date coverage to **`172/176`** (`97.7%`), repealed node coverage to **`3,285/3,323`** (`98.9%`), and dated broken primary citations from `463` to **`558`**. Added **`15/15`** SHA-256–verified original Official Gazette / TBMM first-print checks spanning `1921-04-04` (RG No. 9) through `2011-02-04` (RG No. 27836) in `results/statute_anchors.json`, plus a 1921–2026 diachronic norm-grammar scan across **`991`** provenance-verified single-law first prints (`3,880,394` words) and **`164`** same-law `v0 → 2026` matches (`45.8 → 59.0` patterns per 10k words, rising across all 8 families) in `results/norm_grammar.json`.

### CORR-09 — 2026-12-12 — Expanded Level 3 legal reasoning: defeasible Dung/Hohfeld kernel + Labor, Contracts/Consumer, and Administrative Judicial Review
- **Scope:** Added four formally verified Level 3 modules (`TrLaw.Reasoning.DefeasibleDeontic`, `TrLaw.Reasoning.LaborTerminationDefeasible`, `TrLaw.Reasoning.ContractsObligationsDefeasible`, `TrLaw.Reasoning.AdminJudicialReviewDefeasible`) plus eight kernel-rejected negative controls (`NC20`–`NC27`) and 19 statute anchors, expanding Level 3 from `3` to **`19`** modules (`39 → 1310` reasoning theorems: **`948`** universal + **`109`** finite exhaustive + **`253`** concrete `decide`; **`1523/1523`** total axiom-clean public theorems; **`51/51`** negative controls; **`111/111`** statute/regulation anchors).
- **Key guarantees:** Exact finite Dung grounded-extension fixpoint (reinstatement `A → B → C`, 4-cycle `.conf` detection, defeated uncertain intermediary cleanup) + directional Hohfeldian positions; Law 4857 Arts. 18–26 & Law 7036 Art. 3 job-security/forfeiture/mediation model with exact calendar-year & HMK Art. 93 holiday rollovers; TBK 6098 Arts. 20–28/92–93/115/138, TKHK 6502 Art. 5 & TTK 6102 Art. 18/2 contracts/consumer model with 2020–2035 religious-holiday coverage guards; and IYUK 2577 Arts. 2/11–15/27 & Constitution Art. 125/4–6 administrative judicial review model separating preliminary order, standing by suit type, expediency bar, awaiting defense, and cumulative stay conditions.

### CORR-10 — 2026-12-12 — Full 19-module Level 3 defeasible statutory library, 51/51 kernel-rejected negative controls, and verified Blueprint matrix
- **Scope:** Added twelve book-grounded, independently reviewed Level 3 reasoning modules (`HumanRightsIndividualAppDefeasible`, `StatutoryGapsPrecedentDefeasible`, `CommercialCorporateTaxDefeasible`, `ConsumerLeasePrescriptionIpDefeasible`, `ExecutionEnforcementDefeasible`, `CivilProcedureRemediesDefeasible`, `ConcordatStayDefeasible`, `PartialClaimAmendmentDefeasible`, `FraudulentConveyanceDefeasible`, `SuretySpousalConsentAvalDefeasible`, `ProvisionalAttachmentDefeasible`, `ForeignJudgmentRecognitionDefeasible`) plus twenty-four kernel-rejected negative controls (`NC28`–`NC51`), twenty-four new SHA-256 canonical statute anchors (`87 → 111`), and an automatically verified statutory Blueprint checker (`tools/check_blueprint.py` + `results/blueprint.json`).
- **Key guarantees:** Total axiom-clean public theorems expanded to **`1523/1523`** (`155` executable + `1310` Level 3 reasoning [`948` universal + `109` finite exhaustive + `253` concrete `decide`] + `58` graph/audit, plus `119` compile-time examples), **`51/51`** kernel-rejected negative controls, **`31/31`** verified Blueprint nodes covering 100% of theorem-bearing Lean modules (`40` modules, `68` verified key theorem links), and Unicode identifier coverage in `tools/audit_axioms.py` so every public theorem is audited by `#print axioms`.
<!-- AUTO:CORR_LATEST:END -->

---

## Representative Rejected Candidates (Not Legal Faults)

- **REJ-01 (`2577 İYUK m.31 -> 1086 HUMK`):** Flagged as a superseded-code mention, bridged by HMK m. 447/2 to corresponding HMK provisions; classified as a bridged reference rather than a broken link.
- **REJ-02 (`2547 m.36 <-> 2914 m.11`):** Flagged as a cross-law 2-cycle; full-text reading shows one governs academic teaching load and the other extra-course pay, not a circular definition.
- **REJ-03 (`6083 m.12 -> 'M 15,00--TL' / 'M 81,00--TL'`):** Flagged as missing articles in raw scanning; full-text reading revealed fee-schedule codes (`M 15,00 TL`) and rejected them.
- **REJ-04 (`Resmi İlan Yönetmeliği m.77 -> 2942 m.10/4`):** Matched at article level to AYM E.2025/190, K.2026/38; the annulment affects only paragraph 8, leaving paragraph 4 intact.
- **REJ-05 (`'otuz (1) gün'`, `'yedi (80) iş günü'`):** Flagged as figure-word mismatch candidates; full-text reading showed `(1)` and `(80)` were consolidation footnote markers, leaving only the historical (later corrected) 2004/8 Communique `"bir (2) yıl"` record.

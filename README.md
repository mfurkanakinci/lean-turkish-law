# lean-turkish-law

[![Lean 4 & Differential CI](https://github.com/mfurkanakinci/lean-turkish-law/actions/workflows/ci.yml/badge.svg)](https://github.com/mfurkanakinci/lean-turkish-law/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0_(zero_Mathlib)-4b6cb7.svg)](lean-toolchain)
[![Code License: Apache 2.0](https://img.shields.io/badge/Code_License-Apache_2.0-blue.svg)](LICENSE)
[![Data & Docs: CC BY 4.0](https://img.shields.io/badge/Data_%26_Docs-CC_BY_4.0-lightgrey.svg)](LICENSE-DATA)

Formal verification experiments, statutory citation-graph auditing, and executable deterministic legal calculators for Turkish legislation in **Lean 4 (v4.36.0)**, zero `sorry`, zero Mathlib dependencies.

Live interactive explorer: **[derleme.mfurkan.dev/en/](https://derleme.mfurkan.dev/en/)** (English) · **[derleme.mfurkan.dev](https://derleme.mfurkan.dev)** (Turkish) · Project note (Turkish): **[mfurkan.dev/projeler/mevzuat-derlemesi](https://mfurkan.dev/projeler/mevzuat-derlemesi/)**

> **Disclaimer:** This repository is an independent academic research project. It is not an official source and does not provide legal advice. Authoritative Turkish legislation is published on [mevzuat.gov.tr](https://www.mevzuat.gov.tr/) and the Official Gazette (Resmi Gazete).

| [Stale citations & board layers](https://derleme.mfurkan.dev/en/eskiyen-atiflar/) | [Constitutional Court timeline](https://derleme.mfurkan.dev/en/iptal-takvimi/) |
| --- | --- |
| [![Stale citations](assets/kapak-dayanak-en.jpg)](https://derleme.mfurkan.dev/en/eskiyen-atiflar/) | [![Annulment timeline](assets/kapak-iptal-en.jpg)](https://derleme.mfurkan.dev/en/iptal-takvimi/) |
| [Amendment impact & depth](https://derleme.mfurkan.dev/en/madde-etkisi/) | [Lean-proved calculators](https://derleme.mfurkan.dev/en/sure-ve-hesap/) |
| [![Amendment impact](assets/kapak-etki-en.jpg)](https://derleme.mfurkan.dev/en/madde-etkisi/) | [![Procedural deadline calculators](assets/kapak-sure-en.jpg)](https://derleme.mfurkan.dev/en/sure-ve-hesap/) |
| [Law No. 5510 retirement & EYT](https://derleme.mfurkan.dev/en/emeklilik-eyt/) | [TMK 4721 succession & abatement](https://derleme.mfurkan.dev/en/miras-tenkis/) |
| [![Law No. 5510 retirement and EYT](assets/kapak-emeklilik-en.jpg)](https://derleme.mfurkan.dev/en/emeklilik-eyt/) | [![TMK 4721 succession and abatement](assets/kapak-miras-en.jpg)](https://derleme.mfurkan.dev/en/miras-tenkis/) |
| [Law No. 5275 enforcement](https://derleme.mfurkan.dev/en/infaz-hesabi/) | [Legal operators & exceptions](https://derleme.mfurkan.dev/en/istisna-ve-islecler/) |
| [![Law No. 5275 Sentence Enforcement Model](assets/kapak-infaz-en.jpg)](https://derleme.mfurkan.dev/en/infaz-hesabi/) | [![Legal operators and exception anatomy](assets/kapak-istisna-en.jpg)](https://derleme.mfurkan.dev/en/istisna-ve-islecler/) |

*Interactive formal models: [Law 5275 Enforcement](https://derleme.mfurkan.dev/en/infaz-hesabi/) · [Law 5510 Retirement & EYT](https://derleme.mfurkan.dev/en/emeklilik-eyt/) · [TMK 4721 Succession & Abatement](https://derleme.mfurkan.dev/en/miras-tenkis/) · [Operators & Exceptions (4857 Art. 31)](https://derleme.mfurkan.dev/en/istisna-ve-islecler/)*

---

## Scope and Three Levels of Formalization

In informal, interpretation-heavy domains like law, "formalizing legislation" can mean three very different things. This repository explicitly separates them (these three layers are this repository's own internal architectural scope division, not a self-rating against external project taxonomies):

<!-- AUTO:METRICS_TABLE:START -->
### Verified Snapshot (2026-12-16 — auto-rendered from `results/*.json`)

| Layer | Metric | Value | Source |
| --- | --- | ---: | --- |
| **Axiom & build hygiene** | Public Lean 4 theorems audited by `#print axioms` | **1840 / 1840** (0 `sorry`, 0 `native_decide`, 0 custom axioms; 141 zero-axiom) | `results/axiom_audit.json` |
| **Proof split (Executable)** | Executable universal invariants (`∀`) / concrete `decide` checks | **125** universal + **83** `decide` (= **208**) | `results/axiom_audit.json` |
| **Proof split (Level 3 Reasoning)** | Reasoning universal (`∀`) / finite exhaustive / concrete `decide` checks | **963** universal + **116** finite + **271** `decide` (= **1350**) | `results/axiom_audit.json` |
| **Proof split (Graph & Audit)** | Graph/audit universal invariants (`∀`) / concrete `decide` checks | **184** universal + **98** `decide` (= **282**) | `results/axiom_audit.json` |
| **Compile-time examples** | Hardcoded record/regression `example` checks (excluded from theorem count) | **140** | `results/axiom_audit.json` |
| **Negative controls** | Deliberately false legal claims rejected by the Lean 4 kernel | **71 / 71** (`lean/NegativeControls/NC01..NC71.lean`) | `results/negative_controls.json` |
| **Statutory Blueprint** | Automatically verified domain-to-theorem & NC coverage matrix | **40 / 40** nodes, **51** Lean modules (100%), **151** verified key theorems | `results/blueprint.json` |
| **Executable & reasoning scope** | Unified calculation engines + Level 3 reasoning modules (`TrLaw.ScopeManifest`) | **10** engines + **19** reasoning modules (16 expanded defeasible showcases) | `lean/TrLaw/ScopeManifest.lean` |
| **Interpretation space (Level 3)** | KVKK m. 7 × 5651/VUK reading matrix + sensitivity witnesses + AY/TCK showcases | **256** cells (16×4×4; unique compliant `p4`, 4 witnesses, 8 AY/TCK cases) | `results/reasoning.json` |
| **Golden parity & external oracle** | Lean golden vectors (`Lean–TS` parity + Lean temporal) / External legal benchmarks | **326** Lean vectors (**318** `Lean–TS` parity [40 reasoning] + **8** Lean temporal) / **47** external cases (23 direct-input + 24 compiled Lean showcase verdict/reason checks) | `results/golden_vectors.json`, `results/external_legal_cases.json` |
| **Statute, reg & treaty checks** | Comment-stripped Lean + SHA-256 archived & excerpt-pinned checks | **158 / 158** (154 primary + 1 secondary reg + 2 treaties + 1 UN treaty-body comment; `158/158` `excerptSha256`, mode: `archive_sha256`) | `results/statute_anchors.json` |
| **Historical RG archive** | Original 1921–2026 Official Gazette / TBMM SHA-256 checks | **16 / 16** (1921-04-04–2026-07-31; 7 unchanged, 7 amended/added, 1 repealed target) | `results/statute_anchors.json` |
| **Subclause tree & eval** | General `ProvisionNode` tree across all primary articles + 3-sample blind eval | **136,859** nodes (36,938 fıkra, 40,340 bent, 4,791 sub-bent); **8,778** refs (25.0% honest unresolved; Sample 1 frozen broad recall **4/14** [28.6%]; Sample 2 stratified offset consistency **40/40** & archive check **39/40**); **139** structural findings (Sample 3 unit-specific raw-text check: **76.7%**) | `results/subclause_audit.json`, `results/subclause_eval.json` |
| **TBMM Bill Pre-Audit** | 5-layer bill parser (Python–TS 18/18 golden suite + trim-aware CSV guard + timeline parity) + 2024–2026 RG backtest | **14** enacted laws (438 frames, 696 ops, 89.1% defined), **12** teselsül shift hazards (linked to 533 `zaman` barriers), **26/26** leak-free exact-key pre-amendment matches (impact radius evaluated over 2026 consolidated graph) | `results/bill_preaudit.json`, `tools/billParser.ts` |
| **Institution succession** | Dated & subject-scoped obsolete institution audit (incl. TİB dual-date witness) | **19** dated records across 29,204 active articles: **1,027** bridged (`.undet`), **302** ambiguous (`.undet`), **0** defunct risk (`.viol`), **14** historical (`.sat`) | `results/institutions_audit.json`, `schemas/institution_registry.json` |
| **Temporal legislative diff (Lean + Z3)** | Triple-outcome (`old`/`new`/`applicable`) SMT search + Lean kernel verification across 5 statutory regimes | **1,250/1,250** Lean–Z3 parity (0 drift), **30** closed `by decide` Lean witnesses, **18** universal Lean theorems, **4** Z3 boundary syntheses, **7/7** mutations caught, **20/20** 3-way TS parity | `results/temporal_impact_witnesses.json`, `tools/smt_temporal_diff.py` |
| **Verified Legislative Patch Compiler** | Lean 4 `apply-bill` (`TrLaw.LegislativePatch`) zero-oracle backtest on real Official Gazette amending laws | **50** RG laws (**1,104** clauses [1,019 unique] / **1,137** ops): **532/536** exact clauses (**99.25%**), **564/569** exact ops (**99.12%**), **18** fail-closed rejected, **550** explicit `unsupportedOp`, **0** measured silent misapplications, **42/42** adversarial pass | `results/legislative_patch_eval.json`, `benchmarks/legislative_patch_50_rg_laws.json` |
| **Complete Cohort Characterization (Lean + Z3)** | Universal `↔` 3-way cohort partitions (`TCK 7593`, `HMK 7589`, `EYT 7438`) + Z3 equivalence/exclusivity | **3** statutory reforms (Z3 equivalence `UNSAT`, partition exclusivity `UNSAT`), **20/20** boundary witnesses verified against compiled `trlaw temporal-diff` | `results/cohort_characterization.json`, `tools/smt_cohort_characterization.py` |
| **Proof-Carrying Claim Bundles** | Offline Lean 4 `verify-bundle` (`TrLaw.ClaimBundle`) across 6 statutory claim kinds + corruption suite | **160/160** real bundles verified (6 claim kinds), **600/600** corrupted bundles rejected (**100.0%**, **0** false accepts) | `results/claim_bundles_eval.json`, `schemas/claim_bundle.schema.json` |
| **Historical date coverage** | Repeal/AYM dates & enabling-clause birth audit | **172/176** AYM (**97.7%**), **3,285/3,323** repealed (**98.9%**), **558** dated broken links, **16** unknown enabling dates | `results/summary.json` |
| **Diachronic pattern scan** | 1921–2026 single-law first prints & same-law `v0 → 2026` creep | **991** laws (3,880,394 words, 19,361 matches); same **164** laws: **45.8 → 59.0** / 10k words (**+13.24**, all 8 families up) | `results/norm_grammar.json` |
| **Level 1 citation linter** | Checked citations (949 primary + 9,451 secondary) | **38,147** (15,029 primary + 23,118 secondary; 991 amending + 535 boilerplate excluded) | `results/summary.json` |
| **Extractor evaluation** | Primary frozen benchmark (`n=35`, `seed=20261209`) v1 → v2 | Precision **85.7% → 100.0%**, Recall **37.5% → 93.8%**, F1 **52.2% → 96.8%** (15/15 regression tests) | `results/extractor_eval.json` |
| **Secondary & board eval** | Blind samples (`seed=20261211`): secondary (`n=25`) & board decisions (`n=20`) | Secondary precision **100%** (flagged genuine stale/risk **8/10** = 80%); Board precision **100%** | `results/extractor_eval.json` |
| **Simplification & chains** | Active primary articles with cross-law chains / max reachable laws | **2,440** articles (up to **55** reachable laws, depth **11**; 1,382 repealed-article mentions) | `results/simplification.json` |

#### Proved vs. Runtime-Checked vs. Confirmed-Genuine Fault Split (`results/summary.json["faultSplit"]`)

| Fault category | Count | Verification status |
| --- | ---: | --- |
| **Kernel-proved spotlight faults** | **8** | Locked by exact equality theorems in `TrLaw.ExactFaultLists.exact_repealed_list_spotlight_all` (plus **28** compile-time logical-error fixtures in `TrLaw.LogicalErrors`). |
| **Compiled runtime linter anomalies (primary / secondary)** | **1,141** / **1,443** (total **2,584**) | Produced by the compiled deterministic citation linter (`lake exe trlaw`) over parsed corpus shards — **not** claimed as kernel-proved full-corpus theorems. |
| **Confirmed genuine against official enacted text** | **72** | Manually verified case-by-case against `mevzuat.gov.tr` and AYM records (**20** primary spotlight + **20** secondary spotlight + **32** logical-error cases). |
| **Found by manual reading only** | **4** | Targeted manual corpus scan (`results/logical_errors_verified.json`), not Lean-proved. |
| **Unverified LLM-as-judge readings** | **0** | None. No LLM judge is used to declare statutory faults. |

> **Full-corpus runtime linter note:** `TrLaw.FullCorpus` (35,025 nodes, 15,029 active substantive primary edges) runs as a compiled deterministic citation linter binary (`lake exe trlaw`), not as kernel-proved full-corpus theorems. Exact fault-list kernel theorems (`TrLaw.ExactFaultLists`) lock the spotlight subgraph. Note also that `tools/verify_statute_anchors.py` runs in `lean_and_excerpt_sha256_ci` mode on GitHub Actions (verifying comment-stripped Lean patterns, all **158/158** verbatim `excerptSha256` digests, and all **16/16** 1921–2026 RG archive SHA-256 records), while `results/statute_anchors.json` records local `archive_sha256` verification hashes against full canonical statute files.
<!-- AUTO:METRICS_TABLE:END -->

1. **Level 1 — Structural representation (broad coverage, compiled linter):** A deterministic citation graph extracted from **949 primary instruments** (Constitution, laws, KHKs, CBKs; **35,025 articles**) and **9,451 secondary regulations** (regulations, communiques, bylaws), totaling **38,147 checked substantive citations** and **8,309 direct enabling-authority (`dayanak`) edges** (amending clauses and effective-date/repeal boilerplate are excluded from fault totals and tracked separately). Used as a diagnostic linter for stale citations, repealed targets, Constitutional Court (AYM) deferred annulment cliffs, paragraph-level amendment impact, and structural drafting defects.
2. **Level 1.5 & Level 2 — Temporal applicability and propositional translation of closed rules (narrow, bounded):** **10 unified executable Turkish statutory calculation engines** written directly in Lean 4 (with explicit modeled-scope and excluded-rules declarations in `TrLaw/ScopeManifest.lean`), backed by **155 executable theorem declarations** (**106** universal invariants + **49** concrete `decide` checks), **275** Lean–TypeScript calculator parity vectors (+ **8** Lean temporal vectors), and **17 calculator external benchmark cases**:
   - **2429** National Holidays and General Holidays Act (fixed holidays, 2020–2035 religious holidays, half-day eves from 13:00)
   - **2577 İYUK** Administrative Procedure deadlines (m. 7, 8, 10, 11, 61 judicial recess)
   - **6100 HMK** Civil Procedure deadlines (m. 90–94, m. 92/2 month-end clamping, m. 102–104 judicial recess) + **7201 m. 7/a** e-Tebligat (+5 days)
   - **4857 İş Kanunu** notice & annual leave + **1475 m. 14** severance pay cap (exact kurus arithmetic)
   - **4857 İş Kanunu m. 31 Multi-Operator Exception Model (`TrLaw.Codes.IsKanunuM31Istisna`)**: five interacting statutory operators in a single article (carve-out `"dışında"`, legal fiction `"sayılır"`, calendar 2-month base `[59..62]` + `"Şu kadar ki"` 90-day cap, special-law wage saving clause `"hükümleri saklıdır"`, and full-article fixed-term exclusion `"bu madde hükümleri uygulanmaz"`, plus para. 4 rehire priority queue and exact kurus 3-month compensation).
   - **5237 TCK** juvenile sentence reductions (m. 31/1–4 including Law 7593/2 and typed `Tck31OffenseCategory` catalog-offense guard blocking m. 31/4 on non-catalog crimes), **m. 7/2 temporal applicability** (non-retroactivity of harsher amendments and milder-law selection across offense vs. decision dates), attempt/aiding/m. 62 chain, and m. 66 statute of limitations
   - **193 GVK m. 103 & m. 23/18** progressive income tax brackets (2025 & 2026 wage / non-wage), net-income monotonicity, 40% ceiling, and **Art. 23/18 minimum-wage income tax exemption** (bracket-inclusion superadditivity theorem, cap, and highest-employer rule)
   - **4721 TMK Unified Succession, Renunciation & Abatement (`TrLaw.Codes.MirasTenkis4721` + rational-fraction foundation `TrLaw.Codes.Tmk4721`)** (`m. 495–508`, `m. 511`, `m. 519`, `m. 528`, `m. 560–570`, `m. 578–579`, `m. 611–613`): three-zumre root-level legal & reserved shares, nearest-heir renunciation (`m. 611–613`), and two-stage four-tier abatement (`m. 519`, `m. 560/570`, exact BigInt arithmetic)
   - **5275 Sentence Enforcement Act (`TrLaw.Codes.Infaz5275`)** (`m. 99`, `m. 105/A`, `m. 106/4-7-9`, `m. 107`, `m. 108`, `Geçici m. 6, 9/4, 10/6, 11`, plus `5237 TCK m. 7/2-3, m. 58/5` and `3713 TMK m. 17`): conditional release ratios, supervised release windows, converted-fine isolation, juvenile credit conservation, Law 7550/13–14 floors & second recidivism, historical TCK m. 7/2–3 regime selection, and `m. 99` aggregation
   - **5510 Social Insurance & EYT Matrix (`TrLaw.Codes.Emeklilik5510`)** (`m. 28`, `m. 38/2`, `m. 41`, `m. 53/6`, `m. 108/d`, `Geçici m. 4/4-6, 6, 7/7, 9, 95`, `506 Geçici m. 81`, `1479 Geçici m. 10`, `5434`, `2829 m. 8`, `Law 7538/14`): EYT 08.09.1999 cutoff, 1,260 vs 1,261-day status trap, 30.04.2008 transition, SGK 30/360 borrowing & non-backshift for 4/c, disability paths, and m. 28/8 severely disabled child credit
3. **Level 3 — Defeasible legal reasoning, parametric interpretation spaces, and open-texture boundaries (`TrLaw.Reasoning.*`, bounded):** Nineteen formally verified reasoning modules (**1,310 theorems**: **948** universal invariants + **109** finite exhaustive + **253** `decide`, **40** Lean–TS reasoning parity vectors, **30** Level 3 external benchmark cases [6 direct-input + 24 compiled Lean showcase verdict & kernel-reason checks], **256** KVKK × 5651/VUK cells, and **16** live-evaluated expanded defeasible showcases in `results/reasoning.json`):
   - Core kernels: `Verdict` (proof-carrying 4-valued `sat`/`viol`/`undet`/`conf`), `Kvkk5651Readings` (16-reading matrix + unique compliant `p4`), `NormHierarchyTemporal` (Constitution Arts. 11/90-5/104-17/152–153 & TCK Art. 7/1–4), and `DefeasibleDeontic` (directional Hohfeldian positions + finite Dung grounded-extension fixpoint).
   - Turkish statutory defeasible domains: labor termination (`4857`/`7036`), contracts & consumer unfair terms (`6098 TBK`/`6502 TKHK`), administrative judicial review (`2577 İYUK`/`AY m. 125`), fundamental rights & AYM individual application (`AY m. 15/90/148`, `6216`), statutory gaps & precedent bindingness (`4721 TMK m. 1–4`, `TCK m. 2`, `5326 m. 4`, `2797`/`2575`), commercial/corporate/tax (`6102 TTK`, `6362 SPKn`, `213 VUK`, `3065 KDV`), consumer/lease/prescription/copyright (`6502`, `6098`, `5846 FSEK`), execution & enforcement (`2004 İİK m. 16–83/a`), civil procedure & arbitration (`6100 HMK`, `7589/25`, `4686 MTK`), concordat moratorium (`2004 İİK m. 288–297`, `TBK m. 585`), partial claims & post-remand *islah* (`6100 HMK m. 107/109/176–177`, `7589`), fraudulent conveyance (`2004 İİK m. 277–284`, `7571/2`), surety/spousal consent/aval (`6098 TBK m. 582–603`, `TTK m. 700–702`, `İBBGK 2018/5`), provisional attachment (`2004 İİK m. 257–265`), and foreign judgment recognition/enforcement (`5718 MÖHUK m. 50–59`, `İBBGK 2012/1`).
   - **Explicit boundary:** Open-textured judicial discretion (just cause weighting, good faith, proportionality, culpability discretion, state-of-emergency CBKs under Art. 119/6) remains explicitly out of scope and marked `.undet`. Mathematical proof guarantees internal consistency of the encoded rules, never that the encoding replaces judicial interpretation or supersedes statutory text.

<!-- AUTO:BLUEPRINT_TABLE:START -->
### Independent Kernel Verification & Statutory Blueprint (`results/blueprint.json`)

- **Zero-Mathlib Lean 4.36.0 kernel:** **1840/1840** public theorems audited by `#print axioms` (0 `sorry`, 0 `native_decide`, 0 custom axioms; 141 zero-axiom).
- **Kernel rejection matrix:** **71/71** deliberately false statutory claims (`NC01`–`NC71`) rejected strictly by the Lean 4 kernel.
- **Differential & text verification:** **326** Lean golden vectors (**318** Lean–TypeScript parity + **8** Lean temporal), **47** external legal benchmarks (23 direct-input + 24 compiled Lean showcase verdict/reason checks), **158** current statute/regulation/treaty checks (`158/158` `excerptSha256`), and **16/16** 1921–2026 Official Gazette archive SHA-256 digests.
- **Zero-drift Blueprint coverage:** **40/40** nodes across **51** theorem-bearing Lean modules (**100%** module & NC coverage, **151** key theorem citations checked in CI by `tools/check_blueprint.py --check`).

| Level | Legal Domain & Statutes | Lean 4 Modules | Theorems | Negative Controls |
| --- | --- | --- | ---: | --- |
| **L1** | Primary Statutory Graph, Temporal Validity, and AYM Annulment Boundaries (`1921-2026 Temel Mevzuat Korpusu; AYM İptal Rejimi; KHK/CBK`) | `Schema`, `Temporal`, `CoreCodes`, `Linter`, `ParagraphImpact` | **34** | - |
| **L1** | Secondary Legislation Enabling Audit, Text Reader, and Exact Fault Lists (`Yönetmelik / Tebliğ / Tüzük; 7201 m. 7/a; 2935 OHAL`) | `Secondary`, `LogicalErrors`, `EnhancementsAudit`, `TextReader`, `ExactFaultLists` | **24** | `NC11` |
| **L1** | Subclause-Resolution ProvisionNode Tree and Impact Analysis (`35.025 Kanonik Madde; 136.859 ProvisionNode; Yönetmelik m. 13 Bent/Alt-Bent`) | `SubclauseImpact` | **19** | `NC52`, `NC53` |
| **L1** | Five-Layer TBMM Bill Pre-Audit, Renumbering Shift, and Effective-Date Kernel (`10 CBK m. 7; 2709 AY m. 153/3-4; 2024-2026 14 Kanun Geriye Dönük Testi`) | `BillPreAudit` | **32** | `NC54`, `NC55`, `NC58`, `NC59` |
| **L1** | Dated and Subject-Scoped Obsolete Institution Succession Registry and Audit (`2709 AY Geçici m. 21/G; 703 KHK m. 216-218; 7590 m. 27/2-ı (TİB)`) | `InstitutionSuccession` | **16** | `NC56`, `NC57` |
| **L1** | Lean 4 + Z3/SMT 6-Regime Temporal Legislative Change Impact Analysis and Triple-Outcome Witnesses (`5237 TCK m. 7/2 & m. 31; 6100 HMK 7589/19-20; 5275 7242, 7550 & 7593/7`) | `TemporalDiff`, `TemporalWitnesses` | **78** | `NC60`, `NC61`, `NC66`, `NC67` |
| **L1** | Verified Legislative Patch Compiler (Frame Preservation, Unique Match, Ordinal Shift) (`Resmi Gazete 50 Değişiklik Kanunu (1.104 Madde); 10 CBK m. 7; Teselsül / Kırık Atıf`) | `LegislativePatch` | **22** | `NC62`, `NC63` |
| **L1** | Complete Necessary-and-Sufficient (iff) Statutory Reform Cohort Characterization (Lean + Z3) (`5237 TCK m. 31 / 7593; 6100 HMK m. 107 & 109/4 / 7589; 5510 EYT / 7438 & 506 Geçici m. 81/A`) | `CohortCharacterization` | **9** | `NC64` |
| **L1** | Offline Proof-Carrying Legal Claim Bundles (Zero-Default Provenance & Kernel Replay) (`6 İddia Türü (TCK, HMK, İnfaz, Emeklilik, RG Patch, Kurum Halefiyeti); SHA-256 Metin Kökeni`) | `ClaimBundle` | **11** | `NC65` |
| **L1** | Declarative Unordered Rule-Group Semantics and Gap / Conflict / Dead-Rule Audit (Lean 4 + Z3) (`4857 m. 17 & m. 53; 6098 TBK m. 344 & Geçici m. 1-2; 193 GVK m. 103`) | `RuleGroupAudit` | **16** | `NC71` |
| **L1** | Mandatory-Statute vs. Contract Pre-Audit Engine (TBK Lease, 4857 Labor, Interest, KVKK) (`6098 TBK m. 88, 120, 342, 344, Geçici m. 1-2, 346, 444-445, 648; 4857 m. 15, 17, 41-43, 53, 71; 6102 TTK m. 8/1`) | `ContractAudit` | **21** | `NC70` |
| **L2** | Law No. 2429 Public Holidays, Religious Calendar, and Half-Day Eve Core (`2429 m. 1-2; 2020-2035 Dini Bayram Takvimi`) | `Codes.Tatiller2429` | **19** | `NC01` |
| **L2** | Law No. 2577 IYUK Deadlines, Judicial Recess, and Arts. 10-11 Petition Flow (`2577 İYUK m. 7, 8, 10, 11, 61`) | `ExecutablePilot` | **14** | - |
| **L2** | Law No. 6100 HMK Deadlines, Judicial Recess, and Law 7201 Art. 7/a e-Service (`6100 HMK m. 90-94, 102-104; 7201 m. 7/a`) | `Codes.Hmk6100` | **16** | `NC02` |
| **L2** | Law No. 4857 Notice/Leave Floors and Law No. 1475 Art. 14 Severance Cap (`4857 m. 17, 41, 53; 1475 m. 14`) | `Codes.IsKanunu4857` | **14** | `NC07` |
| **L2** | Law No. 4857 Art. 31 Multi-Pattern Statutory Carve-Out Core (`4857 m. 31/1-4`) | `Codes.IsKanunuM31Istisna` | **6** | - |
| **L2** | Law No. 5237 Penal Code Juvenile Caps (Art. 31, Law 7593/2), Art. 7/2, and Limitation (`5237 TCK m. 7/2, 31, 35, 39, 49/1, 52/1, 62, 66, 76-345; 7593/2`) | `Codes.Tck5237`, `Codes.TckPenalties5237` | **34** | `NC03`, `NC04`, `NC12`, `NC69` |
| **L2** | Law No. 193 Income Tax Art. 103 Progressive Tariff and Art. 23/18 Exemption (`193 GVK m. 23/18, 103 (2025-2026)`) | `Codes.Gvk193` | **14** | `NC05`, `NC06` |
| **L2** | Law No. 4721 Civil Code Root-Level Succession, Reserved Shares, and Four-Tier Abatement (`4721 TMK m. 495-508, 519, 560-570, 611-613`) | `Codes.Tmk4721`, `Codes.MirasTenkis4721` | **35** | `NC08`, `NC68` |
| **L2** | Law No. 5275 Sentence Execution, Conditional Release, Aggregation, and Recidivism (`5275 m. 99, 105/A, 106, 107, 108, Geçici m. 6/9/10/11`) | `Codes.Infaz5275` | **29** | `NC09` |
| **L2** | Law No. 5510 Social Security, EYT Cutoff (Law 7438/1), and Law 2829 Status Matrix (`5510 Geçici m. 95; 7438/1; 2829 m. 8`) | `Codes.Emeklilik5510` | **27** | `NC10` |
| **L3** | Four-Valued Verdict Kernel (sat/viol/undet/conf), Open Texture, and Legal Bridges (`6698 m. 5-6 (7499/33); 1475 m. 14; 4857 m. 24-25`) | `Reasoning.Verdict` | **20** | `NC13` |
| **L3** | KVKK Art. 7 x Law 5651/VUK 256-Cell Parametric Interpretation Space (`6698 KVKK m. 3-13; Silme Yön.; 5651 m. 5/3, 6/1-b`) | `Reasoning.Kvkk5651Readings` | **19** (16 readings) | `NC14`, `NC15`, `NC16` |
| **L3** | Constitutional Hierarchy, AYM Arts. 152-153, and Criminal Temporal Rules (`2709 AY m. 11, 90/5, 104/17, 152-153; 5237 TCK m. 7/1-4; 5275 m. 98-101`) | `Reasoning.NormHierarchyTemporal` | **11** | `NC17`, `NC18`, `NC19` |
| **L3** | Defeasible Deontic Logic, Directional Hohfeldian Positions, and Dung Grounded Fixpoint (`Genel Deontik / Hohfeld / Dung Çekirdeği`) | `Reasoning.DefeasibleDeontic` | **55** | `NC20`, `NC21` |
| **L3** | Job Security, Termination Procedure, Art. 26 Forfeiture, and Mandatory Mediation (`4857 İşK m. 18-26; 7036 İMK m. 3`) | `Reasoning.LaborTerminationDefeasible` | **61** (16 readings) | `NC22`, `NC23` |
| **L3** | Contract Nullity, Standard Terms (GIK), Consumer Unfair Terms, Exploitation, and Hardship (`6098 TBK m. 20-28, 92-93, 115, 138; 6502 TKHK m. 5; 6102 TTK m. 18/2`) | `Reasoning.ContractsObligationsDefeasible` | **57** (16 readings) | `NC24`, `NC25` |
| **L3** | Administrative Review Preliminary Order, Expediency Bar, and Stay of Execution (`2577 İYUK m. 2, 11-15, 27; 2709 AY m. 125/4-6`) | `Reasoning.AdminJudicialReviewDefeasible` | **48** (8 readings) | `NC26`, `NC27` |
| **L3** | Fundamental Rights, Art. 15 Core Zone, Art. 90/5 Primacy, and AYM Individual Application (`2709 AY m. 15, 90/5, 148; 6216 m. 45-51; CMK m. 311`) | `Reasoning.HumanRightsIndividualAppDefeasible` | **79** (16 readings) | `NC28`, `NC29` |
| **L3** | Statutory Gaps, Criminal/Tax/Misdemeanor Legality, and Precedent Bindingness (`4721 TMK m. 1-4; 6102 TTK m. 1/2; 5237 TCK m. 2`) | `Reasoning.StatutoryGapsPrecedentDefeasible` | **76** (4 readings) | `NC30`, `NC31` |
| **L3** | Commercial Notice, Book Retention, Joint-Stock Quorums, Maritime Liability, and VUK/KDV (`6102 TTK m. 18/3, 82, 418-447, 1186-1188; 6362 SPKn m. 29/6; 213 VUK m. 114, 253, 344`) | `Reasoning.CommercialCorporateTaxDefeasible` | **95** (4 readings) | `NC32`, `NC33` |
| **L3** | Consumer Withdrawal/Defect, Lease CPI Cap, Prescription/Joint Debtors, and Copyright Carve-Outs (`6502 TKHK m. 8-12, 48; 6098 TBK m. 72, 151-166, 344; 5846 FSEK m. 27, 31, 35, 38`) | `Reasoning.ConsumerLeasePrescriptionIpDefeasible` | **98** (8 readings) | `NC34`, `NC35` |
| **L3** | Enforcement Complaints, Payment-Order Objections, Cancellation/Removal, and Homestead Exemptions (`2004 İİK m. 16, 19 (7499/1), 62, 65-72, 82-83/a`) | `Reasoning.ExecutionEnforcementDefeasible` | **91** (2 readings) | `NC36`, `NC37` |
| **L3** | HMK Action Conditions, Res Judicata, Appeals (Law 7589/25), Injunctions, and Arbitral Annulment (`6100 HMK m. 114-115, 303, 341-366, 394-397, 439; 4686 MTK m. 15/A; 6325 m. 18/A`) | `Reasoning.CivilProcedureRemediesDefeasible` | **76** (16 readings) | `NC38`, `NC39` |
| **L3** | Concordat Moratorium, Enforcement Stay, Pledge Boundaries, and Surety Recourse (`2004 İİK m. 206, 288-297 (AYM K.2024/97), 308/c; 6098 TBK m. 585-586`) | `Reasoning.ConcordatStayDefeasible` | **122** (4 readings) | `NC40`, `NC41` |
| **L3** | Partial Actions (Law 7589/19-20), Unquantified Claims, and Post-Remand Islah (`6100 HMK m. 107, 109 (7589/19-20), 176-177, 448; 7589 Geçici m. 1/10`) | `Reasoning.PartialClaimAmendmentDefeasible` | **106** (2 readings) | `NC42`, `NC43` |
| **L3** | Fraudulent Conveyance Actions, Law 7571/2 Art. 278 Bounds, Art. 283, and 5-Year Forfeiture (`2004 İİK m. 277, 278 (7571/2), 279, 280, 283, 284`) | `Reasoning.FraudulentConveyanceDefeasible` | **82** (8 readings) | `NC44`, `NC45` |
| **L3** | Surety Formalities, Spousal-Consent Carve-Outs, Personal Guarantees, and Aval Separation (`6098 TBK m. 582-585, 590/1, 603; 6102 TTK m. 700-702; Yargıtay İBBGK 2018/5`) | `Reasoning.SuretySpousalConsentAvalDefeasible` | **86** (16 readings) | `NC46`, `NC47` |
| **L3** | Provisional Attachment Eligibility, Unmatured Acceleration, and 10/7-Day Lapse Gates (`2004 İİK m. 19, 257, 258/1, 261, 264, 265`) | `Reasoning.ProvisionalAttachmentDefeasible` | **84** (8 readings) | `NC48`, `NC49` |
| **L3** | Foreign Judgment Recognition/Enforcement, Art. 58 Reciprocity Carve-Out, and Art. 59 Retroactivity (`5718 MÖHUK m. 50, 54-56, 58-59; 5490 m. 27/A-3; Yargıtay İBBGK 2012/1`) | `Reasoning.ForeignJudgmentRecognitionDefeasible` | **84** (4 readings) | `NC50`, `NC51` |
<!-- AUTO:BLUEPRINT_TABLE:END -->

In addition to the 208 executable calculator theorems and 1,350 Level 3 reasoning theorems, **282 graph, subclause, bill pre-audit, institution-succession, text-reader, and audit theorem declarations** (**1,840/1,840** public theorems verified axiom-clean by `tools/audit_axioms.py`, plus **140** compile-time `example` regression checks excluded from theorem totals, **225** Lake build jobs, **326** Lean golden vectors [**318** Lean–TypeScript parity + **8** Lean temporal], **47** external legal benchmark cases [23 direct-input + 24 compiled Lean showcase verdict/reason checks], **71** kernel-rejected negative controls, **40** verified Blueprint nodes across **51** Lean modules, and **158** statute/constitution/KHK/CBK/RG/regulation/treaty/comment anchors with CI `excerptSha256` & metadata verification) compile with zero `sorry` and zero warnings, including:
- `results/norm_grammar.json`: empirical taxonomy of **25 legal operator sub-functions** across **29,111 active substantive articles in 944 primary instruments** (**18,951** extracted matches; audited on **176** instrument-stratified evaluation-pool items -> **164/176 = 93.2%** unweighted, **136/147 = 92.5%** on strictly non-overlapping fresh items, and **92.4%** occurrence-weighted composite).
- `TrLaw.TextReader`: pure Lean 4 kernel text-to-value pilot reading verbatim clauses of **7201 m. 7/a**, **2577 İYUK m. 7/1**, historical corrected **2004/8 Communique** `"bir (2)"`, and universal calendar-validity theorems (`isValidCalendarDate_rejects_*`) backed by compile-time `example` checks on 7 secondary-legislation and 5 board-decision impossible dates.
- `TrLaw.ExactFaultLists`: exact sorted `(source, target)` equality theorems locking the spotlight subgraph against silent drift.
- `results/simplification.json`: cross-law citation-chain depth across **2,440** active primary articles (up to **55** reachable laws and depth **11**), bulk-repair clusters, and **303** time-bounded expired-window simplification candidates (2022 and earlier, subject to vested-rights review).
- `results/boards_summary.json`: separate tertiary administrative-board layer covering **382 KVKK decisions** (including **19 principle decisions**, separated by the 2024 Law 7499 reform) and **10,358 Turkish Competition Authority (Rekabet Kurulu) decisions** (244,595 passages, 1997–2026).

---

## Repository Layout

```text
lean/
  lakefile.toml              # Lean 4.36.0 package (zero Mathlib)
  lean-toolchain
  Main.lean                  # CLI binary (`lake exe trlaw golden` / audit / linter)
  TrLaw.lean
  TrLaw/
    Schema.lean              # Statutory graph types and 6 decidability equivalences
    Temporal.lean            # Paragraph- and date-aware AYM annulment evaluator
    Linter.lean              # Repeal impact & orphan analysis
    ParagraphImpact.lean     # Direct / general / neighbor paragraph impact classifier
    SubclauseImpact.lean     # ProvisionNode subclause-tree impact & well-formed path kernel
    BillPreAudit.lean        # TBMM bill teselsul shift, CBK 10 m.7 & AY m.153/3-4 timeline kernel
    InstitutionSuccession.lean # Dated & subject-scoped obsolete-institution succession kernel
    LogicalErrors.lean       # 8 structural fault checkers & extracted record checks
    EnhancementsAudit.lean   # Birth-time validity, event ledger & orphan delegations
    TextReader.lean          # Verbatim Turkish text-to-value pilot (pure kernel)
    ExactFaultLists.lean     # Exact fault-list equality theorems (spotlight subgraph)
    ScopeManifest.lean       # Explicit modeled scope & excluded rules (10 engines + 19 reasoning modules)
    ExecutablePilot.lean     # 2577 IYUK deadline engine
    Codes/                   # Tatiller2429, Hmk6100, IsKanunu4857, IsKanunuM31Istisna, Tck5237, Gvk193, Tmk4721, Infaz5275, Emeklilik5510, MirasTenkis4721
    Reasoning/               # 19 Level 3 defeasible reasoning modules + Export.lean
    NegativeControls/        # 59 deliberately false statutory claims (NC01..NC59) rejected by the Lean 4 kernel
    Corpus/Shard0..7.lean    # Compiled primary graph (35,025 nodes)
    Secondary/Shard0..7.lean # Compiled secondary graph (9,451 docs, 23,118 edges)
results/
  summary.json               # Aggregate corpus and audit counts
  axiom_audit.json           # Full `#print axioms` & 3-layer proof breakdown (1,585/1,585 clean)
  blueprint.json             # Verified 34-node Turkish statutory Blueprint & theorem coverage matrix
  negative_controls.json     # 59/59 kernel-rejected negative control audit results
  reasoning.json             # 256-cell KVKK x 5651/VUK matrix + 16 expanded Level 3 showcases
  golden_vectors.json        # 326 Lean golden vectors (318 Lean-TS parity + 8 Lean temporal)
  external_legal_cases.json  # 47 external legal benchmark cases (23 direct-input + 24 compiled Lean showcase verdict/reason checks)
  statute_anchors.json       # 158 SHA-256 & excerptSha256 verified checks (154 primary + 1 reg + 2 treaties + 1 UN comment) + 16 RG archive digests
  subclause_audit.json       # 35,025-article ProvisionNode tree (136,859 nodes) & subclause audit
  subclause_eval.json        # 3-sample deterministic evaluation (0 LLM judge)
  bill_preaudit.json         # 14-law 2024-2026 RG bill pre-audit backtest (696 ops, 26/26 pre-amendment matches, 533 barriers)
  institutions_audit.json    # 19-record dated obsolete-institution succession audit (incl. TIB dual-date witness)
  norm_grammar.json          # 25 legal operator sub-functions across 944 primary instruments & audit stats
  extractor_eval.json        # Primary (v1->v2, 15 regression tests), secondary (n=25), & board (n=20) eval
  provenance_corrections.json # TR-V01..TR-V20 provenance, corrections log & rejected candidates
  verified_cases_primary.json # 20 manually verified primary cases with stable IDs
  verified_cases_secondary.json # 20 manually verified secondary cases
  logical_errors_verified.json # 32 verified structural/logical fault records (incl. 7 impossible dates)
  simplification.json        # Citation-chain depth, bulk-repair clusters & expired-window candidates
  boards_summary.json        # KVKK (382) & Competition Authority (10,358) tertiary board-decision stats
schemas/
  bill_ops_schema.json       # Versioned contract for 26 atomic bill ops, tree & institution relations
  bill_parser_golden.json    # 18 shared bill parser golden vectors (incl. omnibus multi-target & compound frames)
  claim_bundle.schema.json   # Draft 2020-12 offline proof-carrying claim bundle schema
  contract_audit.schema.json # Draft 2020-12 mandatory-statute contract pre-audit schema
  institution_registry.json  # 19 dated & subject-scoped obsolete institution succession records
  proposal.schema.json       # Draft 2020-12 human-reviewable normative proposal staging schema (4 kinds)
proposals/
  .gitkeep                   # Local staging queue directory (reviewStatus='pending_human_review', never auto-merged)
tools/
  leanCalculators.ts         # Browser/Node TypeScript calculators verified against Lean golden vectors
  billParser.ts              # TBMM frame-article parser, Lean-parity timeline check & trim-aware CSV guard
  draftingChecker.ts         # Document-type-aware drafting checker (Yonetmelik m.13 multi-letter bents & m.1/3)
  trlaw-tool.mjs             # Zero-dependency CLI JSON + stdio MCP server (Node 22+, incl. trlaw_lint_bill & proposal queue)
  verify_proposals.py        # Verifies proposal.schema.json, 8 valid proposals + dedup, 16 fail-closed cases & MCP stdio
  verify_golden.mjs          # Verifies 318/318 Lean-TS parity vectors (+ 8 Lean temporal vectors = 326 total)
  verify_external_cases.mjs  # Verifies 47 external legal benchmark cases (status, kernel reasons & computed details)
  verify_bill_parser_parity.mjs # Verifies 18/18 TypeScript bill parser golden suite + trim-aware CSV guard + timeline parity
  verify_statute_anchors.py  # Verifies all 158 anchors (Lean patterns, metadata parity, CI excerptSha256 & --archive-dir/--rg-dir)
  audit_axioms.py            # Runs `#print axioms` & zero-`sorry`/`native_decide` audit on all theorems
  run_negative_controls.py   # Runs all 59 negative controls and asserts strict Lean 4 kernel rejection
  check_blueprint.py         # Verifies 100% module/NC coverage and every Blueprint key theorem citation
  render_docs.py             # Auto-renders & checks README.md / CORRECTIONS.md / REPRODUCE.md from `results/*.json`
formalisation.json           # Machine-readable project metadata & pinned Official Gazette SHA-256 manifest
WHAT_LEAN_PROVES.md          # Explicit scope boundary: kernel proofs vs runtime checks vs manual verification
REPRODUCE.md                 # Step-by-step reproduction and official verification guide
CORRECTIONS.md               # Transparent log of historical corrections and rejected candidates
```

---

## Quick Start

### 1. Build Lean 4 proofs (0 `sorry`, 0 warnings)

```bash
cd lean
lake build --wfail
lake exe trlaw golden > ../results/golden_vectors.json
```

### 2. Verify axioms, golden parity, external legal benchmarks, anchors, and doc sync

```bash
python3 tools/audit_axioms.py --check
python3 tools/run_negative_controls.py --check
python3 tools/check_blueprint.py --check
node tools/verify_golden.mjs
node tools/verify_external_cases.mjs --check-lean
python3 tools/verify_statute_anchors.py
python3 tools/render_docs.py --check
```

### 3. Use as a deterministic CLI or MCP server (Node 22+, zero dependencies)

```bash
node tools/trlaw-tool.mjs list
node tools/trlaw-tool.mjs call trlaw_tmk_inheritance \
  '{"hasSpouse":true,"zumre":"second","heads":1,"motherSide":"alive","fatherSide":"descendantsOnly"}'

# Stage or dry-run validate a human-reviewable normative relation proposal (never auto-merged):
node tools/trlaw-tool.mjs call trlaw_validate_proposal \
  '{"proposalKind":"enabling_basis","asOfDate":"2026-12-18","sourceProvision":{"jurisdiction":"TR","instrumentType":"yonetmelik","instrumentNumber":"30224","article":"2"},"targetProvision":{"jurisdiction":"TR","instrumentType":"kanun","instrumentNumber":"6698","article":"7","paragraph":"3"},"sourceExcerpt":"Bu Yonetmelik 24/3/2016 tarihli ve 6698 sayili Kisisel Verilerin Korunmasi Kanununun 7 nci maddesinin ucuncu fikrasina dayanilarak hazirlanmistir.","confidence":"high","rationale":"Yonetmelik Dayanak maddesi ile 6698 m. 7/3 yetki hukmu eslestirmesi."}'

# Run as a stdio MCP JSON-RPC 2.0 server:
node tools/trlaw-tool.mjs --mcp
```

---

## Türkçe Özet

Bu depo, Türk mevzuatı üzerinde Lean 4 (v4.36.0) ile yürütülen iki ayrı katmanı açık biçimde paylaşır:

<!-- AUTO:TR_SUMMARY:START -->
- **Metin taraması ve atıf linter'ı (Düzey 1):** 949 temel mevzuat (35,025 madde) ile 9,451 ikincil düzenlemedeki **38,147** atıf (15,029 birincil + 23,118 ikincil) incelendi; **991** değişiklik maddesi kenarı ile **535** yürürlük/yürütme/ilga kenarı kusur grafından ayrı tutuldu. Bulgular açıkça ayrıştırıldı: **8** çekirdek-kanıtlı vitrin ihlali (`TrLaw.ExactFaultLists`), **1,141** birincil + **1,443** ikincil derlenmiş çalışma-zamanı linter bulgusu, resmi metinden tek tek doğrulanmış **72** gerçek vaka (20 birincil + 20 ikincil + 32 yapısal/mantıksal vaka), yalnız okumayla bulunan **4** vaka ve **0** doğrulanmamış LLM okuması. Sabit tohumlu (`seed=20261209`) 35 maddelik birincil ölçümde v2 iyileştirmesiyle kesinlik **%100.0**, duyarlılık **%93.8** (v1 başlangıç: %85,7 / %37,5) ölçüldü; ayrıca ikincil mevzuatta 25 kenarlık kör örneklemde kesinlik **%100** (işaretli kenarlarda gerçek risk **8/10**) ve kurul kararlarında 20 pasajlık kör örneklemde kesinlik **%100** elde edildi (`results/extractor_eval.json`).
- **Çalıştırılabilir hesap çekirdekleri ve Düzey 3 hukuki muhakeme (Düzey 1.5, 2 ve 3):** **10** birleşik hesap çekirdeği ile **19** Düzey 3 hukuki muhakeme modülünde (`Verdict`, `Kvkk5651Readings`, `NormHierarchyTemporal`, `DefeasibleDeontic`, iş güvencesi, sözleşmeler/GİK/TKHK, idari yargı/YD, temel haklar/AYM bireysel başvuru, kanun boşluğu/içtihat bağlayıcılığı, ticaret/genel kurul/VUK/KDV, tüketici/kira/zamanaşımı/FSEK, icra şikayet/itiraz/haczedilmezlik, HMK dava şartları/istinaf-temyiz/tahkim, konkordato mühleti, kısmi dava/7589/ıslah, tasarrufun iptali/7571, kefalet/eş rızası/aval, ihtiyati haciz ve MÖHUK tanıma/tenfiz) toplam **1840** açık teoremin tamamı (**1840/1840**) `#print axioms` ile aksiyom-temiz doğrulandı (**208** hesap + **1350** muhakeme [**963** evrensel + **116** sonlu tüketici + **271** `decide`] + **282** graf/denetim teoremi; ayrıca **140** derleme-zamanı `example` kaydı ayrı tutulur). Bilerek yanlış kurulan **71/71** negatif kontrol (`lean/NegativeControls/`) Lean 4 çekirdeği tarafından reddedildi. **40/40** düğümlük mevzuat Blueprint matrisi (**51** modül, **151** doğrulanmış kilit teorem bağlantısı), **326** Lean altın vektörü (**318** Lean–TypeScript parite [**40** muhakeme dahil] + **8** Lean zamansal), **47** dış hukuki referans vakası (23 doğrudan girdili + 24 derlenmiş Lean vitrin hüküm/gerekçe kodu kontrolü), **158** SHA-256 ve `excerptSha256` destekli güncel metin kontrolü (154 kanun + 1 yönetmelik + 2 uluslararası sözleşme + 1 BM komite genel yorumu) ve 1921–2026 arası **16/16** Resmi Gazete/TBMM arşivi SHA-256 doğrulaması (tarihsel yürürlük kapsamı: **172/176** AYM iptal, **3,285/3,323** mülga düğüm, **558** tarihli kırık atıf, **16** bilinmeyen dayanak tarihi) GitHub Actions CI hattında sıfır açık kanıt ve sıfır uyarıyla derlendi.
- **Düzey 1 bent çözünürlüğü, TBMM teklif ön-denetimi ve kurum halefiyeti:** 35.025 kanonik madde **136,859** `ProvisionNode` düğümüne ayrıştırıldı (**8,778** alt-birim atfı, **%25.0** belirsiz oranı, **139** yapısal bulgu; 3 örneklemli değerlendirmede Örneklem 1 geniş kapsama **4/14** [%28.6], Örneklem 2 ofset iç-tutarlılığı **40/40** ve arşiv varlık kontrolü **39/40**, Örneklem 3 birim-özgü ham metin teyidi **%76.7**). 5 katmanlı TBMM teklif ön-denetçisi (`tools/billParser.ts` + `trlaw_lint_bill`, **18/18** altın vektör + baştaki boşluk/satır-sonu dahil CSV formül koruması) 2024–2026 arası **14** gerçek RG kanunu üzerinde sınandı (**438** çerçeve madde, **696** işlem, **12** teselsül kayması, **533** `zaman` bariyeri, **26/26** sızıntısız değişiklik-öncesi kesin-anahtar eşleşmesi; etki yarıçapı güncel 2026 grafı üzerinden hesaplanır). Tarihli kurum halefiyeti denetimi (**19** sicil kaydı, 30.07.2026 BTK → 31.07.2026 7590 m. 27/2-ı Siber Güvenlik Başkanlığı TİB çift-tarih tanığı dahil) **1,027** geçişle köprülenen (`.undet`), **302** çoklu/görev-alanı halefi (`.undet`) ve **0** halefsiz yetki riski (`.viol`) ayırdı.
<!-- AUTO:TR_SUMMARY:END -->
- **Sınırlar ve şeffaflık:** Düzeltilen önceki hatalar ve elenen adaylar `CORRECTIONS.md` dosyasında kayıtlıdır. Etkileşimli web arayüzü [derleme.mfurkan.dev](https://derleme.mfurkan.dev) (Türkçe) ve [derleme.mfurkan.dev/en/](https://derleme.mfurkan.dev/en/) (İngilizce) adreslerindedir ([5275 İnfaz](https://derleme.mfurkan.dev/infaz-hesabi/), [5510 Emeklilik ve EYT](https://derleme.mfurkan.dev/emeklilik-eyt/), [4721 Miras ve Tenkis](https://derleme.mfurkan.dev/miras-tenkis/), [İstisnalar ve kalıplar](https://derleme.mfurkan.dev/istisna-ve-islecler/)).

---

## License and Attribution / Lisans ve Atıf

- **Software & Lean 4 formalizations (`lean/`, `tools/`):** Licensed under the **[Apache License, Version 2.0](LICENSE)**. Redistributions and derivative works must retain the attribution notices in **[NOTICE](NOTICE)** pursuant to Section 4(d).
- **Datasets, verified audit findings, golden vectors & documentation (`results/`, `assets/`, `*.md`):** Licensed under **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-DATA)**. Official Turkish legislation texts are outside copyright under Law No. 5846 Art. 31; any public distribution, interface, dataset, or publication using or adapting this repository's structured compilations, findings, or documentation must provide visible attribution (`CITATION.cff`) and indicate if changes were made.
- **Türkçe özet:** Depodaki Lean 4 modülleri ve betikler **[Apache 2.0](LICENSE)** ([NOTICE](NOTICE) bildirimini koruma şartıyla), yapılandırılmış veri tabloları, doğrulanmış bulgu kümeleri, altın vektörler, görseller ve belgeler ise **[CC BY 4.0](LICENSE-DATA)** (görünür kaynak ve yazar atfı ile değişiklik bildirimi şartıyla) lisansı altındadır. Atıf bilgileri için [CITATION.cff](CITATION.cff) dosyasına bakınız.

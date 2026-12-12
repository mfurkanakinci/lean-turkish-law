# lean-turkish-law

[![Lean 4 & Differential CI](https://github.com/mfurkanakinci/lean-turkish-law/actions/workflows/ci.yml/badge.svg)](https://github.com/mfurkanakinci/lean-turkish-law/actions/workflows/ci.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0_(zero_Mathlib)-4b6cb7.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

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

In informal, interpretation-heavy domains like law, "formalizing legislation" can mean three very different things. This repository explicitly separates them:

<!-- AUTO:METRICS_TABLE:START -->
### Verified Snapshot (2026-12-12 — auto-rendered from `results/*.json`)

| Layer | Metric | Value | Source |
| --- | --- | ---: | --- |
| **Axiom & build hygiene** | Public Lean 4 theorems audited by `#print axioms` | **463 / 463** (0 `sorry`, 0 `native_decide`, 0 custom axioms; 56 zero-axiom) | `results/axiom_audit.json` |
| **Proof split (Executable)** | Executable universal invariants (`∀`) / concrete `decide` checks | **106** universal + **49** `decide` (= **155**) | `results/axiom_audit.json` |
| **Proof split (Level 3 Reasoning)** | Reasoning universal (`∀`) / finite exhaustive / concrete `decide` checks | **198** universal + **29** finite + **23** `decide` (= **250**) | `results/axiom_audit.json` |
| **Proof split (Graph & Audit)** | Graph/audit universal invariants (`∀`) / concrete `decide` checks | **28** universal + **30** `decide` (= **58**) | `results/axiom_audit.json` |
| **Compile-time examples** | Hardcoded record/regression `example` checks (excluded from theorem count) | **56** | `results/axiom_audit.json` |
| **Negative controls** | Deliberately false legal claims rejected by the Lean 4 kernel | **27 / 27** (`lean/NegativeControls/NC01..NC27.lean`) | `results/negative_controls.json` |
| **Executable & reasoning scope** | Unified calculation engines + Level 3 reasoning modules (`TrLaw.ScopeManifest`) | **10** engines + **7** reasoning modules | `lean/TrLaw/ScopeManifest.lean` |
| **Interpretation space (Level 3)** | KVKK m. 7 × 5651/VUK reading matrix + sensitivity witnesses + AY/TCK showcases | **256** cells (16×4×4; unique compliant `p4`, 4 witnesses, 8 AY/TCK cases) | `results/reasoning.json` |
| **Parity & external oracle** | Lean–TypeScript parity vectors / Independent external legal benchmark cases | **323** parity (40 reasoning) / **23** external legal cases | `results/golden_vectors.json`, `results/external_legal_cases.json` |
| **Statute & regulation checks** | Comment-stripped Lean + SHA-256 archived statute checks | **87 / 87** (86 primary + 1 secondary reg; mode: `archive_sha256`) | `results/statute_anchors.json` |
| **Historical first-print RG** | Original 1921–2011 Official Gazette / TBMM first-print SHA-256 checks | **15 / 15** (1921-04-04–2011-02-04; 7 unchanged, 6 amended/added, 1 repealed target) | `results/statute_anchors.json` |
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

> **Full-corpus runtime linter note:** `TrLaw.FullCorpus` (35,025 nodes, 15,029 active substantive primary edges) runs as a compiled deterministic citation linter binary (`lake exe trlaw`), not as kernel-proved full-corpus theorems. Exact fault-list kernel theorems (`TrLaw.ExactFaultLists`) lock the spotlight subgraph. Note also that `tools/verify_statute_anchors.py` runs in `lean_only_ci` mode on GitHub Actions (where the external statute archive is not bundled), while `results/statute_anchors.json` records local `archive_sha256` verification hashes.
<!-- AUTO:METRICS_TABLE:END -->

1. **Level 1 — Structural representation (broad coverage, compiled linter):** A deterministic citation graph extracted from **949 primary instruments** (Constitution, laws, KHKs, CBKs; **35,025 articles**) and **9,451 secondary regulations** (regulations, communiques, bylaws), totaling **38,147 checked substantive citations** and **8,309 direct enabling-authority (`dayanak`) edges** (amending clauses and effective-date/repeal boilerplate are excluded from fault totals and tracked separately). Used as a diagnostic linter for stale citations, repealed targets, Constitutional Court (AYM) deferred annulment cliffs, paragraph-level amendment impact, and structural drafting defects.
2. **Level 1.5 & Level 2 — Temporal applicability and propositional translation of closed rules (narrow, bounded):** **10 unified executable Turkish statutory calculation engines** written directly in Lean 4 (with explicit modeled-scope and excluded-rules declarations in `TrLaw/ScopeManifest.lean`), backed by **155 executable theorem declarations** (**106** universal invariants + **49** concrete `decide` checks), **283 calculator parity vectors**, and **17 calculator external benchmark cases**:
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
3. **Level 3 — Parametric interpretation space, open-texture boundary & norm hierarchy (`TrLaw.Reasoning.*`, bounded):** Three formally verified reasoning modules (**39 theorems**: **21** universal invariants + **10** finite exhaustive + **8** `decide`, **40** additional Lean–TS parity vectors, **6** additional external benchmark cases, and **256** exported cells in `results/reasoning.json`):
   - `TrLaw.Reasoning.Verdict`: proof-carrying four-valued `Verdict` (`sat`, `viol`, `undet`, `conf`) that preserves all reasons across mixed `and`/`or` cells and keeps open-textured legal standards (e.g., Law 4857 just cause) explicitly undetermined rather than collapsing them to violations.
   - `TrLaw.Reasoning.Kvkk5651Readings`: 16-reading interpretation space over KVKK Art. 7, Law 5651 Arts. 5/3 & 6/1-b, VUK Art. 253, and the KVKK Deletion Regulation (`RG 28.10.2017/30224`), with 4 sensitivity witnesses (`W_I1`–`W_I4`) and a proved unique compliant reference profile (`p4`) across all four scenarios under both admissible statutory readings.
   - `TrLaw.Reasoning.NormHierarchyTemporal`: Constitution Arts. 11, 13, 90/5, 104/17, 152/3–4, and 153/3–5, dual-axis AYM annulment validity vs. case application, and TCK Arts. 7/1–4 + Law 5275 Arts. 98/1-a–b & 101 + Law 5252 Art. 9/3.
   - **Explicit boundary:** Open-textured judicial discretion (just cause weighting, good faith, proportionality, culpability discretion, state-of-emergency CBKs under Art. 119/6) remains explicitly out of scope. Mathematical proof guarantees internal consistency of the encoded rules, never that the encoding replaces judicial interpretation or supersedes statutory text.

In addition to the 155 executable calculator theorems and 39 Level 3 reasoning theorems, **58 graph, text-reader, and audit theorem declarations** (28 universal invariants + 30 concrete `decide` checks; **252/252** public theorems verified axiom-clean by `tools/audit_axioms.py`, plus **29** compile-time `example` regression checks excluded from theorem totals, **144** Lake build jobs, **323** total parity vectors, **23** external legal benchmark cases, **19** kernel-rejected negative controls, and **68** statute/regulation anchors) compile with zero `sorry` and zero warnings, including:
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
    LogicalErrors.lean       # 8 structural fault checkers & extracted record checks
    EnhancementsAudit.lean   # Birth-time validity, event ledger & orphan delegations
    TextReader.lean          # Verbatim Turkish text-to-value pilot (pure kernel)
    ExactFaultLists.lean     # Exact fault-list equality theorems (spotlight subgraph)
    ScopeManifest.lean       # Explicit modeled scope & excluded rules for all 10 engines
    ExecutablePilot.lean     # 2577 IYUK deadline engine
    Codes/                   # Tatiller2429, Hmk6100, IsKanunu4857, IsKanunuM31Istisna, Tck5237, Gvk193, Tmk4721, Infaz5275, Emeklilik5510, MirasTenkis4721
    Corpus/Shard0..7.lean    # Compiled primary graph (35,025 nodes)
    Secondary/Shard0..7.lean # Compiled secondary graph (9,451 docs, 23,118 edges)
results/
  summary.json               # Aggregate corpus and audit counts
  axiom_audit.json           # Full `#print axioms` & 3-layer proof breakdown (213/213 clean)
  golden_vectors.json        # 283 parity vectors generated by `lake exe trlaw golden`
  external_legal_cases.json  # 17 independent external legal benchmark cases (official sources)
  statute_anchors.json       # 42 SHA-256 verified statute-to-Lean checks
  norm_grammar.json          # 25 legal operator sub-functions across 944 primary instruments & audit stats
  extractor_eval.json        # Primary (v1->v2, 15 regression tests), secondary (n=25), & board (n=20) eval
  provenance_corrections.json # TR-V01..TR-V20 provenance, corrections log & rejected candidates
  verified_cases_primary.json # 20 manually verified primary cases with stable IDs
  verified_cases_secondary.json # 20 manually verified secondary cases
  logical_errors_verified.json # 32 verified structural/logical fault records (incl. 7 impossible dates)
  simplification.json        # Citation-chain depth, bulk-repair clusters & expired-window candidates
  boards_summary.json        # KVKK (382) & Competition Authority (10,358) tertiary board-decision stats
tools/
  leanCalculators.ts         # Browser/Node TypeScript calculators verified against Lean golden vectors
  draftingChecker.ts         # Document-type-aware drafting checker (Yonetmelik m.13 & m.1/3)
  trlaw-tool.mjs             # Zero-dependency CLI JSON + stdio MCP server (Node 22+)
  verify_golden.mjs          # Verifies all 283 Lean golden vectors against TypeScript 1:1
  verify_external_cases.mjs  # Verifies 17 independent external legal benchmark cases
  verify_statute_anchors.py  # Verifies all 42 statute checks against comment-stripped Lean code
  audit_axioms.py            # Runs `#print axioms` & zero-`sorry`/`native_decide` audit on all theorems
  render_docs.py             # Auto-renders & checks README.md / CORRECTIONS.md from `results/*.json`
REPRODUCE.md                 # Step-by-step reproduction and official verification guide
CORRECTIONS.md               # Transparent log of historical corrections and rejected candidates
```

---

## Quick Start

### 1. Build Lean 4 proofs (0 `sorry`, 0 warnings)

```bash
cd lean
lake build
lake exe trlaw golden > ../results/golden_vectors.json
```

### 2. Verify axioms, golden parity, external legal benchmarks, anchors, and doc sync

```bash
python3 tools/audit_axioms.py
node tools/verify_golden.mjs
node tools/verify_external_cases.mjs
python3 tools/verify_statute_anchors.py
python3 tools/render_docs.py --check
```

### 3. Use as a deterministic CLI or MCP server (Node 22+, zero dependencies)

```bash
node tools/trlaw-tool.mjs list
node tools/trlaw-tool.mjs call trlaw_tmk_inheritance \
  '{"hasSpouse":true,"zumre":"second","heads":1,"motherSide":"alive","fatherSide":"descendantsOnly"}'

# Run as a stdio MCP JSON-RPC 2.0 server:
node tools/trlaw-tool.mjs --mcp
```

---

## Türkçe Özet

Bu depo, Türk mevzuatı üzerinde Lean 4 (v4.36.0) ile yürütülen iki ayrı katmanı açık biçimde paylaşır:

<!-- AUTO:TR_SUMMARY:START -->
- **Metin taraması ve atıf linter'ı (Düzey 1):** 949 temel mevzuat (35,025 madde) ile 9,451 ikincil düzenlemedeki **38,147** atıf (15,029 birincil + 23,118 ikincil) incelendi; **991** değişiklik maddesi kenarı ile **535** yürürlük/yürütme/ilga kenarı kusur grafından ayrı tutuldu. Bulgular açıkça ayrıştırıldı: **8** çekirdek-kanıtlı vitrin ihlali (`TrLaw.ExactFaultLists`), **1,141** birincil + **1,443** ikincil derlenmiş çalışma-zamanı linter bulgusu, resmi metinden tek tek doğrulanmış **72** gerçek vaka (20 birincil + 20 ikincil + 32 yapısal/mantıksal vaka), yalnız okumayla bulunan **4** vaka ve **0** doğrulanmamış LLM okuması. Sabit tohumlu (`seed=20261209`) 35 maddelik birincil ölçümde v2 iyileştirmesiyle kesinlik **%100.0**, duyarlılık **%93.8** (v1 başlangıç: %85,7 / %37,5) ölçüldü; ayrıca ikincil mevzuatta 25 kenarlık kör örneklemde kesinlik **%100** (işaretli kenarlarda gerçek risk **8/10**) ve kurul kararlarında 20 pasajlık kör örneklemde kesinlik **%100** elde edildi (`results/extractor_eval.json`).
- **Çalıştırılabilir hesap çekirdekleri ve Düzey 3 hukuki muhakeme (Düzey 1.5, 2 ve 3):** **10** birleşik hesap çekirdeği ile **7** Düzey 3 hukuki muhakeme modülünde (`TrLaw.Reasoning.Verdict`, `Kvkk5651Readings`, `NormHierarchyTemporal`, `DefeasibleDeontic`, `LaborTerminationDefeasible`, `ContractsObligationsDefeasible`, `AdminJudicialReviewDefeasible`: dört değerli karar tipi ve açık doku, KVKK m. 7 × 5651/VUK **256** hücreli yorum uzayı, AY m. 11/90-5/104-17/152-153 ve TCK m. 7/1–4 + 5275 m. 98, yönlü Hohfeld ve sonlu Dung temel uzantı sabit noktası, 4857/7036 iş güvencesi, 6098 TBK/6502 TKHK sözleşme geçerliliği, 2577 İYUK/AY m. 125 idari yargı) toplam **463** açık teoremin tamamı (**463/463**) `#print axioms` ile aksiyom-temiz doğrulandı (**155** hesap + **250** muhakeme [**198** evrensel + **29** sonlu tüketici + **23** `decide`] + **58** graf/denetim teoremi; ayrıca **56** derleme-zamanı `example` kaydı ayrı tutulur). Bilerek yanlış kurulan **27/27** negatif kontrol (`lean/NegativeControls/`) Lean 4 çekirdeği tarafından reddedildi. **323** Lean–TypeScript parite vektörü (**40** muhakeme vektörü dahil), **23** bağımsız dış hukuki referans vakası, **87** SHA-256 destekli güncel kanun/yönetmelik metni kontrolü ve 1921–2011 arası **15/15** ilk Resmi Gazete/TBMM baskısı SHA-256 doğrulaması (tarihsel yürürlük kapsamı: **172/176** AYM iptal, **3,285/3,323** mülga düğüm, **558** tarihli kırık atıf, **16** bilinmeyen dayanak tarihi) GitHub Actions CI hattında sıfır açık kanıt ve sıfır uyarıyla derlendi.
<!-- AUTO:TR_SUMMARY:END -->
- **Sınırlar ve şeffaflık:** Düzeltilen önceki hatalar ve elenen adaylar `CORRECTIONS.md` dosyasında kayıtlıdır. Etkileşimli web arayüzü [derleme.mfurkan.dev](https://derleme.mfurkan.dev) (Türkçe) ve [derleme.mfurkan.dev/en/](https://derleme.mfurkan.dev/en/) (İngilizce) adreslerindedir ([5275 İnfaz](https://derleme.mfurkan.dev/infaz-hesabi/), [5510 Emeklilik ve EYT](https://derleme.mfurkan.dev/emeklilik-eyt/), [4721 Miras ve Tenkis](https://derleme.mfurkan.dev/miras-tenkis/), [İstisnalar ve kalıplar](https://derleme.mfurkan.dev/istisna-ve-islecler/)).

# lean-turkish-law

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

1. **Level 1 — Structural representation (broad coverage):** A deterministic citation graph extracted from **949 primary instruments** (Constitution, laws, KHKs, CBKs; **35,025 articles**) and **9,451 secondary regulations** (regulations, communiques, bylaws), totaling **37,986 checked citations** and **8,309 direct enabling-authority (`dayanak`) edges**. Used as a diagnostic lens for stale citations, repealed targets, Constitutional Court (AYM) deferred annulment cliffs, paragraph-level amendment impact, and structural drafting defects.
2. **Level 1.5 & Level 2 — Temporal applicability and propositional translation of closed rules (narrow, bounded):** Eleven executable Turkish statutory calculation engines written directly in Lean 4 with **145 theorem declarations** (universal invariants, fixed rule checks, and boundary examples), **267 Lean-generated golden test vectors** verified 1:1 against TypeScript, and **40 statute-text anchors**:
   - **2429** National Holidays and General Holidays Act (fixed holidays, 2020–2035 religious holidays, half-day eves from 13:00)
   - **2577 İYUK** Administrative Procedure deadlines (m. 7, 8, 10, 11, 61 judicial recess)
   - **6100 HMK** Civil Procedure deadlines (m. 90–94, m. 92/2 month-end clamping, m. 102–104 judicial recess) + **7201 m. 7/a** e-Tebligat (+5 days)
   - **4857 İş Kanunu** notice & annual leave + **1475 m. 14** severance pay cap (exact kurus arithmetic)
   - **4857 İş Kanunu m. 31 Multi-Operator Exception Model (`TrLaw.Codes.IsKanunuM31Istisna`)**: five interacting statutory operators in a single article (carve-out `"dışında"`, legal fiction `"sayılır"`, calendar 2-month base `[59..62]` + `"Şu kadar ki"` 90-day cap, special-law wage saving clause `"hükümleri saklıdır"`, and full-article fixed-term exclusion `"bu madde hükümleri uygulanmaz"`, plus para. 4 rehire priority queue and exact kurus 3-month compensation). **6 theorem declarations**, **15** golden vectors, and **1** 11-phrase statute anchor.
   - **5237 TCK** juvenile sentence reductions (m. 31/1–4 including Law 7593/2, Official Gazette 18 Aug 2026), **m. 7/2 temporal applicability** (non-retroactivity of harsher amendments and milder-law selection across offense vs. decision dates), attempt/aiding/m. 62 chain, and m. 66 statute of limitations
   - **193 GVK m. 103** progressive income tax brackets (2025 & 2026 wage / non-wage), net-income monotonicity, and 40% ceiling
   - **4721 TMK m. 495–506** intestate inheritance shares, separate mother/father parent sides in 2nd zumre, reserved shares (`saklı pay`), and disposable portion (exact rational arithmetic)
   - **5275 Sentence Enforcement Act (`TrLaw.Codes.Infaz5275`)** (`m. 99`, `m. 105/A`, `m. 106/4-7-9`, `m. 107`, `m. 108`, `Geçici m. 6, 9/4, 10/6, 11`, plus `5237 TCK m. 7/2-3, m. 58/5` and `3713 TMK m. 17`): conditional release ratios, supervised release windows, converted-fine isolation (`3y`/`5y` caps, no CR/DS), juvenile credit conservation & Law 7593/7 scope, Law 7550/13–14 floors & second recidivism, historical TCK m. 7/2–3 regime selection (including KHK-671/32, Law 6545, Law 7242, Law 7550), and `m. 99` aggregation (`28y`/`32y` ceilings). **28 theorem declarations**, **64** dedicated golden vectors, and **9** statute anchors.
   - **5510 Social Insurance & EYT Matrix (`TrLaw.Codes.Emeklilik5510`)** (`m. 28`, `m. 38/2`, `m. 41`, `m. 53/6`, `m. 108/d`, `Geçici m. 4/4-6, 6, 7/7, 9, 95 (Law 7438/1 EYT)`, `506 Geçici m. 81 & former 87`, `1479 Geçici m. 10`, `5434 m. 39/(c)-(d) & Geçici m. 205`, `2829 m. 8`, `Law 7538/14`): EYT 08.09.1999 vs 09.09.1999 cutoff, 1,260 vs 1,261-day status trap & three-way tie, 30.04.2008 statutory text overlap, 01.05.2008–Oct 2008 Law 5434 window, SGK 30/360 borrowing & non-backshift for 4/c (SGK Circular 2023/13 & Prov. art. 7/7), Law 7538/14 (15.01.2025) & Prov. art. 4/6 disability paths, and m. 28/8 severely disabled child credit. **22 theorem declarations** (`14` universal invariants + `8` statutory threshold cliffs), **45** golden vectors, and **8** statute anchors.
   - **4721 TMK Root-Level Succession, Renunciation & Abatement (`TrLaw.Codes.MirasTenkis4721`)** (`m. 495–508`, `m. 511`, `m. 519`, `m. 528`, `m. 560–570`, `m. 578–579`, `m. 611–613`): three-zumre root-level legal & reserved shares (all 4 grandparent roots, adoption, disinheritance, unworthiness, waiver for value with optional descendant clause), nearest-heir renunciation (`m. 611`, `m. 612` insolvency liquidation, `m. 613` spouse takes all), and two-stage abatement (`m. 519` unfunded will cap strictly from wills + `m. 560/570` four-tier order: private wills -> newest private gifts -> public wills -> public gifts, exact BigInt arithmetic). **16 theorem declarations** (`10` core properties + `6` boundary cases), **28** golden vectors, and **7** statute anchors.
3. **Level 3 — Semantic and judicial interpretation (explicitly out of scope):** Open-textured legal standards (just cause, good faith, proportionality, culpability discretion) are not formalized. Mathematical proof guarantees internal consistency of the encoded rules, never that the encoding captures judicial interpretation or supersedes statutory text.

In addition to the 145 calculator theorems, **103 graph, text-reader, and audit verifications** compile with zero `sorry` and zero warnings (total **248** theorem declarations, **129** Lake build jobs), including:
- `results/norm_grammar.json`: empirical taxonomy of **25 legal operator sub-functions** across **29,111 active substantive articles in 944 primary instruments** (**18,951** extracted matches; audited on **176** instrument-stratified evaluation-pool items -> **164/176 = 93.2%** unweighted, **136/147 = 92.5%** on strictly non-overlapping fresh items, and **92.4%** occurrence-weighted composite), contrasting five surface expressions (`aksi/aksine`, `-maksızın`, `saklıdır`, `Ancak/ancak`, `sayılır/karine`) across their divergent legal effects.
- `TrLaw.TextReader`: pure Lean 4 kernel text-to-value parser reading verbatim clauses of **7201 m. 7/a** (`"izleyen beşinci günün sonunda"` → `5`), **2577 İYUK m. 7/1** (`"altmış"` / `"otuz"` → `(60, 30)`), the historical corrected **2004/8 Communique** phrase `"bir (2)"`, **7 verified impossible calendar dates** in active Turkish secondary legislation (`26/16/2021`, `29.02.2007`, `31/6/2013`, `33/8/2010`, `31/11/1973`, `28/0/2011`, `01/0/1983`), and **5 verified impossible calendar dates in administrative board decisions** (`KVKK 2019/387` `31.09.2020`, `Rekabet Kurulu 26-13/381-150` `31.04.2026`, `19-06/60-24` `31.02.2018`, `22-54/823-336` `31.11.2022`, `19-21/309-134` `29.02.2013`), all backed by universal calendar-validity theorems.
- `TrLaw.ExactFaultLists`: exact sorted `(source, target)` equality theorems preventing silent regressions where fault totals stay constant while individual findings drift.
- `results/simplification.json`: cross-law citation-chain depth across **2,142** active primary articles (up to **41** reachable laws and depth **11**), bulk-repair clusters (top 5 repealed laws account for **60.4%** and top 10 for **82.2%** of all 904 stale law mentions), and **303** time-bounded expired-window simplification candidates (2022 and earlier, subject to vested-rights review).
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
    ExactFaultLists.lean     # Exact fault-list equality theorems
    ExecutablePilot.lean     # 2577 IYUK deadline engine
    Codes/                   # Tatiller2429, Hmk6100, IsKanunu4857, IsKanunuM31Istisna, Tck5237, Gvk193, Tmk4721, Infaz5275, Emeklilik5510, MirasTenkis4721
    Corpus/Shard0..7.lean    # Compiled primary graph (35,025 nodes, 14,868 edges)
    Secondary/Shard0..7.lean # Compiled secondary graph (9,451 docs, 23,118 edges)
results/
  summary.json               # Aggregate corpus and audit counts
  golden_vectors.json        # 267 golden vectors generated by `lake exe trlaw golden`
  statute_anchors.json       # 40 verified statute-to-Lean anchors
  norm_grammar.json          # 25 legal operator sub-functions across 944 primary instruments & audit stats
  extractor_eval.json        # Seeded (20261209) 50-item stratified extractor evaluation + 12 regression tests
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
  verify_golden.mjs          # Verifies Lean golden vectors against TypeScript 1:1
  verify_statute_anchors.py  # Verifies all 40 statute anchors against comment-stripped Lean code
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

### 2. Verify golden vectors and statute anchors

```bash
node tools/verify_golden.mjs
python3 tools/verify_statute_anchors.py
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

- **Metin taraması ve atıf grafı (Düzey 1):** 949 temel mevzuat (35.025 madde) ile 9.451 ikincil düzenlemedeki 37.986 atıf incelendi. Birincil çıkarıcının başarımı sabit tohumlu (`seed=20261209`) 50 örneklik katmanlı taramayla (35 koşulsuz maddede %85,7 kesinlik ve %37,5 duyarlılık; 15 ham kusur kenarında 9 gerçek atıf ve 4 gerçek kusur) ve 12 sabit regresyon testiyle ayrı ölçüldü (`results/extractor_eval.json`).
- **Çalıştırılabilir hesap çekirdekleri ve zaman bakımından uygulama (Düzey 1.5 ve 2):** İYUK, HMK, 7201 m. 7/a e-Tebligat, 2429 tatiller, 4857 İş / 1475 m. 14 kıdem, 4857 m. 31 çok katmanlı istisna modeli (`TrLaw.Codes.IsKanunuM31Istisna`), 5237 TCK (m. 7/2 aleyhe kanunun geriye yürümezliği ve lehe kanun dahil), 193 GVK m. 103, 5275 İnfaz Kanunu, 5510 Emeklilik ve EYT Matrisi (`TrLaw.Codes.Emeklilik5510`) ve 4721 TMK Kök Bazlı Miras, Red ve Tenkis (`TrLaw.Codes.MirasTenkis4721`) 145 hesap teoremi (toplam 248 teorem), 40 kanun metni kontrolü ve 267 altın test vektörüyle sıfır açık kanıt ve sıfır uyarıyla derlendi.
- **Sınırlar ve şeffaflık:** Düzeltilen önceki hatalar ve elenen adaylar `CORRECTIONS.md` dosyasında kayıtlıdır. Etkileşimli web arayüzü [derleme.mfurkan.dev](https://derleme.mfurkan.dev) (Türkçe) ve [derleme.mfurkan.dev/en/](https://derleme.mfurkan.dev/en/) (İngilizce) adreslerindedir ([5275 İnfaz](https://derleme.mfurkan.dev/infaz-hesabi/), [5510 Emeklilik ve EYT](https://derleme.mfurkan.dev/emeklilik-eyt/), [4721 Miras ve Tenkis](https://derleme.mfurkan.dev/miras-tenkis/), [İstisnalar ve kalıplar](https://derleme.mfurkan.dev/istisna-ve-islecler/)).

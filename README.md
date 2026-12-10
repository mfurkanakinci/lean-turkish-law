# lean-turkish-law

Formal verification experiments, statutory citation-graph auditing, and executable deterministic legal calculators for Turkish legislation in **Lean 4 (v4.36.0)**, zero `sorry`, zero Mathlib dependencies.

Live interactive explorer: **[derleme.mfurkan.dev/?lang=en](https://derleme.mfurkan.dev/?lang=en)** (English) · **[derleme.mfurkan.dev](https://derleme.mfurkan.dev)** (Turkish) · Project note (Turkish): **[mfurkan.dev/projeler/mevzuat-derlemesi](https://mfurkan.dev/projeler/mevzuat-derlemesi/)**

> **Disclaimer:** This repository is an independent academic research project. It is not an official source and does not provide legal advice. Authoritative Turkish legislation is published on [mevzuat.gov.tr](https://www.mevzuat.gov.tr/) and the Official Gazette (Resmi Gazete).

| [Stale citations & board layers](https://derleme.mfurkan.dev/?lang=en#eskiyen-atiflar) | [Constitutional Court timeline](https://derleme.mfurkan.dev/?lang=en#iptal-takvimi) |
| --- | --- |
| [![Stale citations](assets/kapak-dayanak-en.jpg)](https://derleme.mfurkan.dev/?lang=en#eskiyen-atiflar) | [![Annulment timeline](assets/kapak-iptal-en.jpg)](https://derleme.mfurkan.dev/?lang=en#iptal-takvimi) |
| [Amendment impact & depth](https://derleme.mfurkan.dev/?lang=en#madde-etkisi) | [Lean-proved calculators](https://derleme.mfurkan.dev/?lang=en#sure-ve-hesap) |
| [![Amendment impact](assets/kapak-etki-en.jpg)](https://derleme.mfurkan.dev/?lang=en#madde-etkisi) | [![Procedural deadline calculators](assets/kapak-sure-en.jpg)](https://derleme.mfurkan.dev/?lang=en#sure-ve-hesap) |

[![Law No. 5275 Sentence Enforcement Model](assets/kapak-infaz-en.jpg)](https://derleme.mfurkan.dev/?lang=en#infaz-hesabi)
*Interactive Law No. 5275 sentence enforcement explorer: [derleme.mfurkan.dev/?lang=en#infaz-hesabi](https://derleme.mfurkan.dev/?lang=en#infaz-hesabi) (English) · [derleme.mfurkan.dev/#infaz-hesabi](https://derleme.mfurkan.dev/#infaz-hesabi) (Turkish)*

---

## Scope and Three Levels of Formalization

In informal, interpretation-heavy domains like law, "formalizing legislation" can mean three very different things. This repository explicitly separates them:

1. **Level 1 — Structural representation (broad coverage):** A deterministic citation graph extracted from **949 primary instruments** (Constitution, laws, KHKs, CBKs; **35,025 articles**) and **9,451 secondary regulations** (regulations, communiques, bylaws), totaling **37,986 checked citations** and **8,309 direct enabling-authority (`dayanak`) edges**. Used as a diagnostic lens for stale citations, repealed targets, Constitutional Court (AYM) deferred annulment cliffs, paragraph-level amendment impact, and structural drafting defects.
2. **Level 1.5 & Level 2 — Temporal applicability and propositional translation of closed rules (narrow, bounded):** Eight executable Turkish statutory calculation engines written directly in Lean 4 with **101 theorem declarations** (universal invariants, fixed rule checks, and boundary examples), **179 Lean-generated golden test vectors** verified 1:1 against TypeScript, and **24 statute-text anchors**:
   - **2429** National Holidays and General Holidays Act (fixed holidays, 2020–2035 religious holidays, half-day eves from 13:00)
   - **2577 İYUK** Administrative Procedure deadlines (m. 7, 8, 10, 11, 61 judicial recess)
   - **6100 HMK** Civil Procedure deadlines (m. 90–94, m. 92/2 month-end clamping, m. 102–104 judicial recess) + **7201 m. 7/a** e-Tebligat (+5 days)
   - **4857 İş Kanunu** notice & annual leave + **1475 m. 14** severance pay cap (exact kurus arithmetic)
   - **5237 TCK** juvenile sentence reductions (m. 31/1–4 including Law 7593/2, Official Gazette 18 Aug 2026), **m. 7/2 temporal applicability** (non-retroactivity of harsher amendments and milder-law selection across offense vs. decision dates), attempt/aiding/m. 62 chain, and m. 66 statute of limitations
   - **193 GVK m. 103** progressive income tax brackets (2025 & 2026 wage / non-wage), net-income monotonicity, and 40% ceiling
   - **4721 TMK m. 495–506** intestate inheritance shares, separate mother/father parent sides in 2nd zumre, reserved shares (`saklı pay`), and disposable portion (exact rational arithmetic)
   - **5275 Sentence Enforcement Act (`TrLaw.Codes.Infaz5275`)** (`m. 99`, `m. 105/A`, `m. 106/4-7-9`, `m. 107`, `m. 108`, `Geçici m. 6, 9/4, 10/6, 11`, plus `5237 TCK m. 7/2-3, m. 58/5` and `3713 TMK m. 17`): conditional release ratios, supervised release windows, converted-fine isolation (`3y`/`5y` caps, no CR/DS), juvenile credit conservation & Law 7593/7 scope, Law 7550/13–14 floors & second recidivism, historical TCK m. 7/2–3 regime selection (including KHK-671/32, Law 6545, Law 7242, Law 7550), and `m. 99` aggregation (`28y`/`32y` ceilings). **28 theorem declarations** (`16` universal invariants, `5` fixed rule checks, `7` statutory threshold anomalies), **64** dedicated golden vectors (`55` single + `9` aggregation), and **9** statute anchors.
3. **Level 3 — Semantic and judicial interpretation (explicitly out of scope):** Open-textured legal standards (just cause, good faith, proportionality, culpability discretion) are not formalized. Mathematical proof guarantees internal consistency of the encoded rules, never that the encoding captures judicial interpretation or supersedes statutory text.

In addition to the 101 calculator theorems, **103 graph, text-reader, and audit verifications** compile with zero `sorry` and zero warnings (total **204** theorem declarations, **120** Lake build jobs), including:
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
    Codes/                   # Tatiller2429, Hmk6100, IsKanunu4857, Tck5237, Gvk193, Tmk4721, Infaz5275
    Corpus/Shard0..7.lean    # Compiled primary graph (35,025 nodes, 14,868 edges)
    Secondary/Shard0..7.lean # Compiled secondary graph (9,451 docs, 23,118 edges)
results/
  summary.json               # Aggregate corpus and audit counts
  golden_vectors.json        # 179 golden vectors generated by `lake exe trlaw golden`
  statute_anchors.json       # 24 verified statute-to-Lean anchors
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
  verify_statute_anchors.py  # Verifies all 24 statute anchors against comment-stripped Lean code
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
- **Çalıştırılabilir hesap çekirdekleri ve zaman bakımından uygulama (Düzey 1.5 ve 2):** İYUK, HMK, 7201 m. 7/a e-Tebligat, 2429 tatiller, 4857 İş / 1475 m. 14 kıdem, 5237 TCK (m. 7/2 aleyhe kanunun geriye yürümezliği ve lehe kanun dahil), 193 GVK m. 103, 4721 TMK miras kuralları ve 5275 sayılı Ceza ve Güvenlik Tedbirlerinin İnfazı Hakkında Kanun (`m. 99`, `m. 105/A`, `m. 106/4-7-9`, `m. 107`, `m. 108`, `Geçici m. 6, 9/4, 10/6, 11`, `3713 m. 17`) 101 teorem bildirimi, 24 kanun çıpası ve 179 altın test vektörüyle sıfır açık kanıtla derlendi.
- **Sınırlar ve şeffaflık:** Düzeltilen önceki hatalar (örneğin TCK m. 31'deki 7/12 → 9/15 güncellemesi ve TMK ikinci zümre ayrımı) ile tam metin okumasında hukuki kusur sayılmadığı için elenen adaylar `CORRECTIONS.md` dosyasında açıkça kayıtlıdır. Etkileşimli web arayüzü [derleme.mfurkan.dev](https://derleme.mfurkan.dev) (Türkçe), [derleme.mfurkan.dev/?lang=en](https://derleme.mfurkan.dev/?lang=en) (İngilizce) ve 5275 İnfaz sekmesi [derleme.mfurkan.dev/#infaz-hesabi](https://derleme.mfurkan.dev/#infaz-hesabi) / [derleme.mfurkan.dev/?lang=en#infaz-hesabi](https://derleme.mfurkan.dev/?lang=en#infaz-hesabi) adreslerindedir.

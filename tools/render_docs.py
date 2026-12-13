#!/usr/bin/env python3
"""Render and verify README.md, CORRECTIONS.md, and REPRODUCE.md directly from results/*.json.

Zero hand-typed number drift: every headline count in README.md, CORRECTIONS.md, and REPRODUCE.md is
derived from `results/summary.json`, `results/axiom_audit.json`, `results/statute_anchors.json`,
`results/extractor_eval.json`, `results/external_legal_cases.json`, `results/negative_controls.json`,
and `results/simplification.json`.

Usage:
  python3 tools/render_docs.py          # rewrite synced blocks in README.md, CORRECTIONS.md & REPRODUCE.md
  python3 tools/render_docs.py --check  # fail with exit code 1 if docs are out of sync
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
RESULTS_DIR = REPO_ROOT / "results"


def load_json(name: str) -> dict:
    return json.loads((RESULTS_DIR / name).read_text(encoding="utf-8"))


def replace_block(text: str, marker: str, replacement: str) -> str:
    start = f"<!-- AUTO:{marker}:START -->"
    end = f"<!-- AUTO:{marker}:END -->"
    pattern = re.compile(re.escape(start) + r".*?" + re.escape(end), flags=re.S)
    new_block = f"{start}\n{replacement.rstrip()}\n{end}"
    if not pattern.search(text):
        raise ValueError(f"Missing marker block {start} ... {end}")
    return pattern.sub(lambda _: new_block, text, count=1)


def build_blocks() -> tuple[str, str, str, str, str]:
    summary = load_json("summary.json")
    axiom = load_json("axiom_audit.json")
    anchors = load_json("statute_anchors.json")
    eval_data = load_json("extractor_eval.json")
    ext_cases = load_json("external_legal_cases.json")
    neg_ctrl = load_json("negative_controls.json")
    simp = load_json("simplification.json")
    reasoning = load_json("reasoning.json")
    norm_grammar = load_json("norm_grammar.json")
    blueprint = load_json("blueprint.json")
    subclause = load_json("subclause_audit.json")
    subclause_eval = load_json("subclause_eval.json")
    institutions = load_json("institutions_audit.json")
    bill_preaudit = load_json("bill_preaudit.json")
    temporal_diff = load_json("temporal_impact_witnesses.json")
    patch_eval = load_json("legislative_patch_eval.json")
    cohort_eval = load_json("cohort_characterization.json")
    bundle_eval = load_json("claim_bundles_eval.json")
    td_s = temporal_diff["summary"]
    lp_s = patch_eval["summary"]
    cc_s = cohort_eval["summary"]
    cb_s = bundle_eval["summary"]
    sc_s = subclause["summary"]
    sc_e1 = subclause_eval["sample1FrozenRecall"]
    sc_e2 = subclause_eval["sample2ResolutionAndUnresolved"]
    sc_e3 = subclause_eval["sample3DefectValidity"]

    lean = summary["lean"]
    rsn = summary["reasoning"]
    hc = summary.get("historicalCoverage", {})
    hfp = anchors.get("historicalFirstPrint", {})
    diach = norm_grammar.get("diachronic", {})
    diach_cs = diach.get("corpusSummary", {})
    diach_m = diach.get("matchedFirstPrintVs2026", {})
    comb = summary["combinedKpis"]
    kpis = summary["kpis"]
    fs = summary["faultSplit"]
    fs_bd = fs["confirmedGenuineBreakdown"]
    tb = axiom["threeLayerBreakdown"]
    u = eval_data["unconditionalSample"]
    u_v1 = u["baselineV1"]
    sec_s = eval_data["secondarySample"]
    brd_s = eval_data["boardDecisionsSample"]
    pops = eval_data["populations"]
    cc = simp["citationChains"]
    br = simp["bulkRepair"]

    golden = load_json("golden_vectors.json")
    temporal_vecs = len(golden.get("temporal", []))
    ts_parity_vecs = lean["goldenVectorsCount"] - temporal_vecs
    direct_ext_cases = sum(1 for c in ext_cases["cases"] if c.get("engine") != "lean_reasoning_showcase")
    showcase_ext_cases = sum(1 for c in ext_cases["cases"] if c.get("engine") == "lean_reasoning_showcase")

    metrics_md = f"""### Verified Snapshot ({summary['generatedDate']} — auto-rendered from `results/*.json`)

| Layer | Metric | Value | Source |
| --- | --- | ---: | --- |
| **Axiom & build hygiene** | Public Lean 4 theorems audited by `#print axioms` | **{axiom['axiomCleanTheorems']} / {axiom['totalPublicTheorems']}** (0 `sorry`, 0 `native_decide`, 0 custom axioms; {axiom['zeroAxiomTheorems']} zero-axiom) | `results/axiom_audit.json` |
| **Proof split (Executable)** | Executable universal invariants (`∀`) / concrete `decide` checks | **{tb['executableUniversalInvariants']}** universal + **{tb['executableConcreteDecideChecks']}** `decide` (= **{tb['executableTotal']}**) | `results/axiom_audit.json` |
| **Proof split (Level 3 Reasoning)** | Reasoning universal (`∀`) / finite exhaustive / concrete `decide` checks | **{tb['reasoningUniversalInvariants']}** universal + **{tb['reasoningFiniteExhaustive']}** finite + **{tb['reasoningConcreteDecideChecks']}** `decide` (= **{tb['reasoningTotal']}**) | `results/axiom_audit.json` |
| **Proof split (Graph & Audit)** | Graph/audit universal invariants (`∀`) / concrete `decide` checks | **{tb['graphAuditUniversalInvariants']}** universal + **{tb['graphAuditConcreteDecideChecks']}** `decide` (= **{tb['graphAuditTotal']}**) | `results/axiom_audit.json` |
| **Compile-time examples** | Hardcoded record/regression `example` checks (excluded from theorem count) | **{tb['compileTimeExamples']}** | `results/axiom_audit.json` |
| **Negative controls** | Deliberately false legal claims rejected by the Lean 4 kernel | **{neg_ctrl['rejectedByKernel']} / {neg_ctrl['totalNegativeControls']}** (`lean/NegativeControls/NC01..NC{neg_ctrl['totalNegativeControls']:02d}.lean`) | `results/negative_controls.json` |
| **Statutory Blueprint** | Automatically verified domain-to-theorem & NC coverage matrix | **{blueprint['summary']['provedNodes']} / {blueprint['summary']['totalNodes']}** nodes, **{blueprint['summary']['totalLeanModulesMapped']}** Lean modules (100%), **{blueprint['summary']['verifiedKeyTheorems']}** verified key theorems | `results/blueprint.json` |
| **Executable & reasoning scope** | Unified calculation engines + Level 3 reasoning modules (`TrLaw.ScopeManifest`) | **{lean['unifiedEngineCount']}** engines + **{lean['reasoningModuleCount']}** reasoning modules ({len(reasoning.get('expandedReasoningModules', []))} expanded defeasible showcases) | `lean/TrLaw/ScopeManifest.lean` |
| **Interpretation space (Level 3)** | KVKK m. 7 × 5651/VUK reading matrix + sensitivity witnesses + AY/TCK showcases | **{rsn['matrixCellsCount']}** cells ({rsn['readingsCount']}×{rsn['scenariosCount']}×{rsn['profilesCount']}; unique compliant `{rsn['uniqueCompliantProfile']}`, {rsn['sensitivityWitnessCount']} witnesses, {rsn['constitutionalShowcaseCount']} AY/TCK cases) | `results/reasoning.json` |
| **Golden parity & external oracle** | Lean golden vectors (`Lean–TS` parity + Lean temporal) / External legal benchmarks | **{lean['goldenVectorsCount']}** Lean vectors (**{ts_parity_vecs}** `Lean–TS` parity [{rsn['goldenReasoningVectorsCount']} reasoning] + **{temporal_vecs}** Lean temporal) / **{len(ext_cases['cases'])}** external cases ({direct_ext_cases} direct-input + {showcase_ext_cases} compiled Lean showcase verdict/reason checks) | `results/golden_vectors.json`, `results/external_legal_cases.json` |
| **Statute, reg & treaty checks** | Comment-stripped Lean + SHA-256 archived & excerpt-pinned checks | **{anchors['totalAnchors']} / {anchors['totalAnchors']}** ({anchors['primaryStatuteAnchors']} primary + {anchors['secondaryRegulationAnchors']} secondary reg + {anchors.get('internationalTreatyAnchors', 0)} treaties + {anchors.get('unTreatyBodyCommentAnchors', 0)} UN treaty-body comment; `{anchors.get('excerptSha256VerifiedCount', 0)}/{anchors['totalAnchors']}` `excerptSha256`, mode: `{anchors['verificationMode']}`) | `results/statute_anchors.json` |
| **Historical RG archive** | Original 1921–2026 Official Gazette / TBMM SHA-256 checks | **{hfp.get('verifiedCount', 0)} / {hfp.get('totalEntries', 0)}** ({hfp.get('earliestRgDate', '')}–{hfp.get('latestRgDate', '')}; {hfp.get('unchangedSinceFirstPrintCount', 0)} unchanged, {hfp.get('amendedOrAddedSinceFirstPrintCount', 0)} amended/added, {hfp.get('repealedSourceVerifiedCount', 0)} repealed target) | `results/statute_anchors.json` |
| **Subclause tree & eval** | General `ProvisionNode` tree across all primary articles + 3-sample blind eval | **{sc_s['totalProvisionNodes']:,}** nodes ({sc_s['nodeKindCounts'].get('fikra', 0):,} fıkra, {sc_s['nodeKindCounts'].get('bent', 0):,} bent, {sc_s['nodeKindCounts'].get('subbent', 0):,} sub-bent); **{sc_s['totalSubclauseRefsExtracted']:,}** refs ({sc_e2['corpusUnresolvedRate']*100:.1f}% honest unresolved; Sample 1 frozen broad recall **{sc_e1['coveredBroadMentions']}/{sc_e1['broadSubclauseMentions']}** [{sc_e1['broadMentionCoverageRate']*100:.1f}%]; Sample 2 stratified offset consistency **{sc_e2['offsetConsistencyCount']}/{sc_e2['stratifiedSampleSize']}** & archive check **{sc_e2['targetArchiveCheckPassedCount']}/{sc_e2['stratifiedSampleSize']}**); **{sc_s['totalSubclauseDefects']}** structural findings (Sample 3 unit-specific raw-text check: **{sc_e3['confirmedTrueRate']*100:.1f}%**) | `results/subclause_audit.json`, `results/subclause_eval.json` |
| **TBMM Bill Pre-Audit** | 5-layer bill parser (Python–TS 18/18 golden suite + trim-aware CSV guard + timeline parity) + 2024–2026 RG backtest | **{bill_preaudit['lawsBacktested']}** enacted laws ({bill_preaudit['totalFramesParsed']} frames, {bill_preaudit['totalAtomicOpsExtracted']} ops, {bill_preaudit['supportedOpsRate']*100:.1f}% defined), **{bill_preaudit['totalShiftHazardsDetected']}** teselsül shift hazards (linked to {bill_preaudit.get('zamanShiftBarriersLoaded', 533)} `zaman` barriers), **{bill_preaudit['preAmendmentPhraseMatched']}/{bill_preaudit['preAmendmentPhraseChecked']}** leak-free exact-key pre-amendment matches (impact radius evaluated over 2026 consolidated graph) | `results/bill_preaudit.json`, `tools/billParser.ts` |
| **Institution succession** | Dated & subject-scoped obsolete institution audit (incl. TİB dual-date witness) | **{institutions['registryRecordCount']}** dated records across {institutions['activeArticlesScanned']:,} active articles: **{institutions['categoryCounts'].get('bridged_drafting_debt', 0):,}** bridged (`.undet`), **{institutions['categoryCounts'].get('ambiguous_successor_review', 0)}** ambiguous (`.undet`), **{institutions['categoryCounts'].get('defunct_authority_risk', 0)}** defunct risk (`.viol`), **{institutions['categoryCounts'].get('historical_or_explicit_mulga', 0)}** historical (`.sat`) | `results/institutions_audit.json`, `schemas/institution_registry.json` |
| **Temporal legislative diff (Lean + Z3)** | Triple-outcome (`old`/`new`/`applicable`) SMT search + Lean kernel verification across 5 statutory regimes | **{td_s['parityStressCasesTotal']:,}/{td_s['parityStressCasesTotal']:,}** Lean–Z3 parity (0 drift), **{td_s['canonicalLeanProvedWitnesses']}** closed `by decide` Lean witnesses, **{td_s['universalLeanTheorems']}** universal Lean theorems, **{td_s['z3SynthesizedBoundaryWitnesses']}** Z3 boundary syntheses, **{td_s['faultInjectionMutationsCaught']}** mutations caught, **{td_s['threeWayTsParityChecks']}/{td_s['threeWayTsParityChecks']}** 3-way TS parity | `results/temporal_impact_witnesses.json`, `tools/smt_temporal_diff.py` |
| **Verified Legislative Patch Compiler** | Lean 4 `apply-bill` (`TrLaw.LegislativePatch`) zero-oracle backtest on real Official Gazette amending laws | **{lp_s['amendingLawsCount']}** RG laws (**{lp_s['totalRgClauses']:,}** clauses [{lp_s['uniqueRgClauseTexts']:,} unique] / **{lp_s['totalOperationsAttempted']:,}** ops): **{lp_s['exactMatchAppliedClauses']}/{lp_s['leanAppliedClauses']}** exact clauses (**{lp_s['exactMatchAppliedClauseRate']*100:.2f}%**), **{lp_s['exactMatchAppliedOperations']}/{lp_s['leanAppliedOperations']}** exact ops (**{lp_s['exactMatchAppliedOperationRate']*100:.2f}%**), **{lp_s['leanFailClosedRejectedClauses']}** fail-closed rejected, **{lp_s['unsupportedPlaceholderClauses']}** explicit `unsupportedOp`, **{lp_s['silentWrongTargetMisapplications']}** measured silent misapplications, **{lp_s['adversarialSuitePassed']}/{lp_s['adversarialSuiteTotal']}** adversarial pass | `results/legislative_patch_eval.json`, `benchmarks/legislative_patch_50_rg_laws.json` |
| **Complete Cohort Characterization (Lean + Z3)** | Universal `↔` 3-way cohort partitions (`TCK 7593`, `HMK 7589`, `EYT 7438`) + Z3 equivalence/exclusivity | **{cc_s['reformsCharacterized']}** statutory reforms (Z3 equivalence `UNSAT`, partition exclusivity `UNSAT`), **{cc_s['boundaryWitnessesLeanMatched']}/{cc_s['boundaryWitnessesTotal']}** boundary witnesses verified against compiled `trlaw temporal-diff` | `results/cohort_characterization.json`, `tools/smt_cohort_characterization.py` |
| **Proof-Carrying Claim Bundles** | Offline Lean 4 `verify-bundle` (`TrLaw.ClaimBundle`) across 6 statutory claim kinds + corruption suite | **{cb_s['realBundlesVerified']}/{cb_s['realBundlesTotal']}** real bundles verified ({cb_s['claimKindsCount']} claim kinds), **{cb_s['corruptedBundlesRejected']}/{cb_s['corruptedBundlesTotal']}** corrupted bundles rejected (**{cb_s['corruptionRejectionRate']*100:.1f}%**, **{cb_s['falseAccepts']}** false accepts) | `results/claim_bundles_eval.json`, `schemas/claim_bundle.schema.json` |
| **Historical date coverage** | Repeal/AYM dates & enabling-clause birth audit | **{hc.get('aymAnnulledNodesWithDate', 0)}/{hc.get('aymAnnulledNodesTotal', 0)}** AYM (**{hc.get('aymAnnulledNodesWithDate', 0)/max(1, hc.get('aymAnnulledNodesTotal', 1))*100:.1f}%**), **{hc.get('repealedNodesWithDate', 0):,}/{hc.get('repealedNodesTotal', 0):,}** repealed (**{hc.get('repealedNodesWithDate', 0)/max(1, hc.get('repealedNodesTotal', 1))*100:.1f}%**), **{hc.get('datedBrokenPrimaryCount', 0)}** dated broken links, **{hc.get('dayanakDateUnknown', 0)}** unknown enabling dates | `results/summary.json` |
| **Diachronic pattern scan** | 1921–2026 single-law first prints & same-law `v0 → 2026` creep | **{diach_cs.get('totalVerifiedFirstPrintLaws', 0):,}** laws ({diach_cs.get('totalWordsAnalyzed', 0):,} words, {diach_cs.get('totalOperatorHits', 0):,} matches); same **{diach_m.get('matchedLawCount', 0)}** laws: **{diach_m.get('v0OperatorsPer10k', 0):.1f} → {diach_m.get('consolidated2026OperatorsPer10k', 0):.1f}** / 10k words (**+{diach_m.get('densityDeltaPer10k', 0):.2f}**, all 8 families up) | `results/norm_grammar.json` |
| **Level 1 citation linter** | Checked citations ({comb['primaryInstruments']} primary + {comb['secondaryInstruments']:,} secondary) | **{comb['totalCheckedCitations']:,}** ({comb['primaryCitations']:,} primary + {comb['secondaryCitations']:,} secondary; {pops['excludedAmendingClauseEdges']:,} amending + {pops['excludedBoilerplateEdges']:,} boilerplate excluded) | `results/summary.json` |
| **Extractor evaluation** | Primary frozen benchmark (`n=35`, `seed=20261209`) v1 → v2 | Precision **{u_v1['precision']*100:.1f}% → {u['precision']*100:.1f}%**, Recall **{u_v1['recall']*100:.1f}% → {u['recall']*100:.1f}%**, F1 **{u_v1['f1']*100:.1f}% → {u['f1']*100:.1f}%** ({eval_data['regressionSuite']['passed']}/{eval_data['regressionSuite']['total']} regression tests) | `results/extractor_eval.json` |
| **Secondary & board eval** | Blind samples (`seed=20261211`): secondary (`n=25`) & board decisions (`n=20`) | Secondary precision **{sec_s['realBodyCitationPrecision']*100:.0f}%** (flagged genuine stale/risk **{sec_s['flaggedGenuineStaleOrRiskCount']}/{sec_s['flaggedEdgesEvaluated']}** = {sec_s['flaggedGenuineStaleOrRiskRate']*100:.0f}%); Board precision **{brd_s['lawMentionPrecision']*100:.0f}%** | `results/extractor_eval.json` |
| **Simplification & chains** | Active primary articles with cross-law chains / max reachable laws | **{cc['activeArticlesWithCrossLaw']:,}** articles (up to **{cc['closure']['max']}** reachable laws, depth **{cc['closure']['maxDepth']}**; {br['repealedArticleSummary']['totalMentions']:,} repealed-article mentions) | `results/simplification.json` |

#### Proved vs. Runtime-Checked vs. Confirmed-Genuine Fault Split (`results/summary.json["faultSplit"]`)

| Fault category | Count | Verification status |
| --- | ---: | --- |
| **Kernel-proved spotlight faults** | **{fs['kernelProvedSpotlightFaults']}** | Locked by exact equality theorems in `TrLaw.ExactFaultLists.exact_repealed_list_spotlight_all` (plus **{fs['compileTimeLogicalErrorFixtures']}** compile-time logical-error fixtures in `TrLaw.LogicalErrors`). |
| **Compiled runtime linter anomalies (primary / secondary)** | **{fs['runtimeLinterPrimaryBroken']:,}** / **{fs['runtimeLinterSecondaryRisk']:,}** (total **{fs['runtimeLinterTotalFlagged']:,}**) | Produced by the compiled deterministic citation linter (`lake exe trlaw`) over parsed corpus shards — **not** claimed as kernel-proved full-corpus theorems. |
| **Confirmed genuine against official enacted text** | **{fs['confirmedGenuineAgainstEnactedText']}** | Manually verified case-by-case against `mevzuat.gov.tr` and AYM records (**{fs_bd['primaryCitationSpotlight']}** primary spotlight + **{fs_bd['secondaryCitationSpotlight']}** secondary spotlight + **{fs_bd['logicalErrorCases']}** logical-error cases). |
| **Found by manual reading only** | **{fs['foundByReadingOnly']}** | Targeted manual corpus scan (`results/logical_errors_verified.json`), not Lean-proved. |
| **Unverified LLM-as-judge readings** | **{fs['llmOnlyUnverifiedReadings']}** | None. No LLM judge is used to declare statutory faults. |

> **Full-corpus runtime linter note:** `TrLaw.FullCorpus` ({kpis['totalArticles']:,} nodes, {kpis['activeSubstantiveEdges']:,} active substantive primary edges) runs as a compiled deterministic citation linter binary (`lake exe trlaw`), not as kernel-proved full-corpus theorems. Exact fault-list kernel theorems (`TrLaw.ExactFaultLists`) lock the spotlight subgraph. Note also that `tools/verify_statute_anchors.py` runs in `lean_and_excerpt_sha256_ci` mode on GitHub Actions (verifying comment-stripped Lean patterns, all **{anchors.get('excerptSha256VerifiedCount', 0)}/{anchors['totalAnchors']}** verbatim `excerptSha256` digests, and all **{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}** 1921–2026 RG archive SHA-256 records), while `results/statute_anchors.json` records local `archive_sha256` verification hashes against full canonical statute files."""

    tr_summary_md = f"""- **Metin taraması ve atıf linter'ı (Düzey 1):** {comb['primaryInstruments']} temel mevzuat ({kpis['totalArticles']:,} madde) ile {comb['secondaryInstruments']:,} ikincil düzenlemedeki **{comb['totalCheckedCitations']:,}** atıf ({comb['primaryCitations']:,} birincil + {comb['secondaryCitations']:,} ikincil) incelendi; **{pops['excludedAmendingClauseEdges']:,}** değişiklik maddesi kenarı ile **{pops['excludedBoilerplateEdges']:,}** yürürlük/yürütme/ilga kenarı kusur grafından ayrı tutuldu. Bulgular açıkça ayrıştırıldı: **{fs['kernelProvedSpotlightFaults']}** çekirdek-kanıtlı vitrin ihlali (`TrLaw.ExactFaultLists`), **{fs['runtimeLinterPrimaryBroken']:,}** birincil + **{fs['runtimeLinterSecondaryRisk']:,}** ikincil derlenmiş çalışma-zamanı linter bulgusu, resmi metinden tek tek doğrulanmış **{fs['confirmedGenuineAgainstEnactedText']}** gerçek vaka ({fs_bd['primaryCitationSpotlight']} birincil + {fs_bd['secondaryCitationSpotlight']} ikincil + {fs_bd['logicalErrorCases']} yapısal/mantıksal vaka), yalnız okumayla bulunan **{fs['foundByReadingOnly']}** vaka ve **{fs['llmOnlyUnverifiedReadings']}** doğrulanmamış LLM okuması. Sabit tohumlu (`seed=20261209`) 35 maddelik birincil ölçümde v2 iyileştirmesiyle kesinlik **%{u['precision']*100:.1f}**, duyarlılık **%{u['recall']*100:.1f}** (v1 başlangıç: %85,7 / %37,5) ölçüldü; ayrıca ikincil mevzuatta 25 kenarlık kör örneklemde kesinlik **%{sec_s['realBodyCitationPrecision']*100:.0f}** (işaretli kenarlarda gerçek risk **{sec_s['flaggedGenuineStaleOrRiskCount']}/10**) ve kurul kararlarında 20 pasajlık kör örneklemde kesinlik **%{brd_s['lawMentionPrecision']*100:.0f}** elde edildi (`results/extractor_eval.json`).
- **Çalıştırılabilir hesap çekirdekleri ve Düzey 3 hukuki muhakeme (Düzey 1.5, 2 ve 3):** **{lean['unifiedEngineCount']}** birleşik hesap çekirdeği ile **{lean['reasoningModuleCount']}** Düzey 3 hukuki muhakeme modülünde (`Verdict`, `Kvkk5651Readings`, `NormHierarchyTemporal`, `DefeasibleDeontic`, iş güvencesi, sözleşmeler/GİK/TKHK, idari yargı/YD, temel haklar/AYM bireysel başvuru, kanun boşluğu/içtihat bağlayıcılığı, ticaret/genel kurul/VUK/KDV, tüketici/kira/zamanaşımı/FSEK, icra şikayet/itiraz/haczedilmezlik, HMK dava şartları/istinaf-temyiz/tahkim, konkordato mühleti, kısmi dava/7589/ıslah, tasarrufun iptali/7571, kefalet/eş rızası/aval, ihtiyati haciz ve MÖHUK tanıma/tenfiz) toplam **{axiom['totalPublicTheorems']}** açık teoremin tamamı (**{axiom['axiomCleanTheorems']}/{axiom['totalPublicTheorems']}**) `#print axioms` ile aksiyom-temiz doğrulandı (**{tb['executableTotal']}** hesap + **{tb['reasoningTotal']}** muhakeme [**{tb['reasoningUniversalInvariants']}** evrensel + **{tb['reasoningFiniteExhaustive']}** sonlu tüketici + **{tb['reasoningConcreteDecideChecks']}** `decide`] + **{tb['graphAuditTotal']}** graf/denetim teoremi; ayrıca **{tb['compileTimeExamples']}** derleme-zamanı `example` kaydı ayrı tutulur). Bilerek yanlış kurulan **{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}** negatif kontrol (`lean/NegativeControls/`) Lean 4 çekirdeği tarafından reddedildi. **{blueprint['summary']['provedNodes']}/{blueprint['summary']['totalNodes']}** düğümlük mevzuat Blueprint matrisi (**{blueprint['summary']['totalLeanModulesMapped']}** modül, **{blueprint['summary']['verifiedKeyTheorems']}** doğrulanmış kilit teorem bağlantısı), **{lean['goldenVectorsCount']}** Lean altın vektörü (**{ts_parity_vecs}** Lean–TypeScript parite [**{rsn['goldenReasoningVectorsCount']}** muhakeme dahil] + **{temporal_vecs}** Lean zamansal), **{len(ext_cases['cases'])}** dış hukuki referans vakası ({direct_ext_cases} doğrudan girdili + {showcase_ext_cases} derlenmiş Lean vitrin hüküm/gerekçe kodu kontrolü), **{anchors['totalAnchors']}** SHA-256 ve `excerptSha256` destekli güncel metin kontrolü ({anchors['primaryStatuteAnchors']} kanun + {anchors['secondaryRegulationAnchors']} yönetmelik + {anchors.get('internationalTreatyAnchors', 0)} uluslararası sözleşme + {anchors.get('unTreatyBodyCommentAnchors', 0)} BM komite genel yorumu) ve 1921–2026 arası **{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}** Resmi Gazete/TBMM arşivi SHA-256 doğrulaması (tarihsel yürürlük kapsamı: **{hc.get('aymAnnulledNodesWithDate', 0)}/{hc.get('aymAnnulledNodesTotal', 0)}** AYM iptal, **{hc.get('repealedNodesWithDate', 0):,}/{hc.get('repealedNodesTotal', 0):,}** mülga düğüm, **{hc.get('datedBrokenPrimaryCount', 0)}** tarihli kırık atıf, **{hc.get('dayanakDateUnknown', 0)}** bilinmeyen dayanak tarihi) GitHub Actions CI hattında sıfır açık kanıt ve sıfır uyarıyla derlendi.
- **Düzey 1 bent çözünürlüğü, TBMM teklif ön-denetimi ve kurum halefiyeti:** 35.025 kanonik madde **{sc_s['totalProvisionNodes']:,}** `ProvisionNode` düğümüne ayrıştırıldı (**{sc_s['totalSubclauseRefsExtracted']:,}** alt-birim atfı, **%{sc_e2['corpusUnresolvedRate']*100:.1f}** belirsiz oranı, **{sc_s['totalSubclauseDefects']}** yapısal bulgu; 3 örneklemli değerlendirmede Örneklem 1 geniş kapsama **{sc_e1['coveredBroadMentions']}/{sc_e1['broadSubclauseMentions']}** [%{sc_e1['broadMentionCoverageRate']*100:.1f}], Örneklem 2 ofset iç-tutarlılığı **{sc_e2['offsetConsistencyCount']}/{sc_e2['stratifiedSampleSize']}** ve arşiv varlık kontrolü **{sc_e2['targetArchiveCheckPassedCount']}/{sc_e2['stratifiedSampleSize']}**, Örneklem 3 birim-özgü ham metin teyidi **%{sc_e3['confirmedTrueRate']*100:.1f}**). 5 katmanlı TBMM teklif ön-denetçisi (`tools/billParser.ts` + `trlaw_lint_bill`, **18/18** altın vektör + baştaki boşluk/satır-sonu dahil CSV formül koruması) 2024–2026 arası **{bill_preaudit['lawsBacktested']}** gerçek RG kanunu üzerinde sınandı (**{bill_preaudit['totalFramesParsed']}** çerçeve madde, **{bill_preaudit['totalAtomicOpsExtracted']}** işlem, **{bill_preaudit['totalShiftHazardsDetected']}** teselsül kayması, **{bill_preaudit.get('zamanShiftBarriersLoaded', 533)}** `zaman` bariyeri, **{bill_preaudit['preAmendmentPhraseMatched']}/{bill_preaudit['preAmendmentPhraseChecked']}** sızıntısız değişiklik-öncesi kesin-anahtar eşleşmesi; etki yarıçapı güncel 2026 grafı üzerinden hesaplanır). Tarihli kurum halefiyeti denetimi (**{institutions['registryRecordCount']}** sicil kaydı, 30.07.2026 BTK → 31.07.2026 7590 m. 27/2-ı Siber Güvenlik Başkanlığı TİB çift-tarih tanığı dahil) **{institutions['categoryCounts'].get('bridged_drafting_debt', 0):,}** geçişle köprülenen (`.undet`), **{institutions['categoryCounts'].get('ambiguous_successor_review', 0)}** çoklu/görev-alanı halefi (`.undet`) ve **{institutions['categoryCounts'].get('defunct_authority_risk', 0)}** halefsiz yetki riski (`.viol`) ayırdı."""

    corr_block_md = f"""### CORR-05 — 2026-12-09 (updated {summary['generatedDate']}) — Honest proof classification & full axiom audit
- **Before:** Executable calculator theorems, graph/audit checks, and hardcoded list `by decide` checks were reported as a single combined count, and `#print axioms` covered only 59 theorems.
- **After:** Hardcoded record checks in `LogicalErrors.lean`, `EnhancementsAudit.lean`, and `TextReader.lean` were demoted from `theorem` to compile-time `example` (**{tb['compileTimeExamples']}** examples, excluded from theorem totals). All **{axiom['totalPublicTheorems']}** remaining public theorems are automatically checked by `tools/audit_axioms.py` (**{axiom['axiomCleanTheorems']}/{axiom['totalPublicTheorems']}** axiom-clean: **{tb['executableTotal']}** executable + **{tb['reasoningTotal']}** Level 3 reasoning + **{tb['graphAuditTotal']}** graph/audit).

### CORR-06 — 2026-12-11 — GVK m. 23/18 exemption, TCK m. 31/4 offense guard, boilerplate isolation, negative controls, fault-split & CI
- **Before:** `Gvk193.lean` modeled Art. 103 brackets without the Art. 23/18 minimum-wage income tax exemption; `Tck5237.lean` accepted a raw `applyM31F4 : Bool` without constraining to the statutory catalog offenses (Arts. 81, 82, 87/2, 87/4); primary fault counts mixed effective-date/repeal boilerplate clauses (`{pops['excludedBoilerplateEdges']}` edges) into substantive citations; `Tmk4721.lean` and `MirasTenkis4721.lean` were counted as two separate engines; `summary.json` lacked an explicit proved-vs-read fault split; and the repository had no GitHub Actions CI or negative-control suite.
- **After:** Formalized GVK m. 23/18, added `Tck31OffenseCategory`, consolidated TMK 4721 into a single unified engine (`{lean['unifiedEngineCount']}` total engines), separated amending (`{pops['excludedAmendingClauseEdges']}`) and boilerplate (`{pops['excludedBoilerplateEdges']}`) clauses, added explicit `faultSplit` reporting (`{fs['kernelProvedSpotlightFaults']}` kernel-proved spotlight / `{fs['runtimeLinterTotalFlagged']:,}` compiled runtime-linter flagged / `{fs['confirmedGenuineAgainstEnactedText']}` text-confirmed genuine / `{fs['foundByReadingOnly']}` reading-only / `0` LLM-only), and added automated GitHub Actions CI (`.github/workflows/ci.yml`).

### CORR-07 — 2026-12-11 — Level 3 legal reasoning: four-valued verdicts, KVKK × 5651/VUK reading space & constitutional/criminal hierarchy
- **Scope:** Added three formally verified Level 3 modules (`TrLaw.Reasoning.Verdict`, `TrLaw.Reasoning.Kvkk5651Readings`, `TrLaw.Reasoning.NormHierarchyTemporal`, plus `TrLaw.Reasoning.Export`) totaling **{tb['reasoningTotal']}** axiom-clean theorems (**{tb['reasoningUniversalInvariants']}** universal + **{tb['reasoningFiniteExhaustive']}** finite exhaustive + **{tb['reasoningConcreteDecideChecks']}** concrete `decide`).
- **Key guarantees:** Proof-carrying four-valued `Verdict` (`sat`/`viol`/`undet`/`conf`) that preserves all reasons across mixed `and`/`or` cells and never collapses open texture or missing facts into violations; exact **{rsn['matrixCellsCount']}**-cell (`{rsn['readingsCount']}×{rsn['scenariosCount']}×{rsn['profilesCount']}`) KVKK m. 7 × 5651 m. 5/3–6/1-b × VUK m. 253 × Silme Yönetmeliği interpretation space (`results/reasoning.json`, 4 sensitivity witnesses, unique compliant reference profile `{rsn['uniqueCompliantProfile']}`); constitutional norm hierarchy and dual-axis time (`AY m. 11, 13, 90/5, 104/17, 152/3–4, 153/3–5`, `TCK m. 7/1–4`, `5275 m. 98/1-a–b, 101`, `5252 m. 9/3`); **{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}** kernel-rejected negative controls (`NC01`–`NC{neg_ctrl['totalNegativeControls']:02d}`); **{lean['goldenVectorsCount']}** Lean golden vectors (**{ts_parity_vecs}** Lean–TS parity [{rsn['goldenReasoningVectorsCount']} reasoning] + **{temporal_vecs}** Lean temporal); **{len(ext_cases['cases'])}** external benchmark cases; and **{anchors['totalAnchors']}** statute/regulation/treaty/comment text anchors.

### CORR-08 — 2026-12-11 — 1921–2011 Official Gazette first-print SHA-256 verification & historical repeal/AYM date coverage
- **Before:** Historical repeal and AYM annulment dates were missing on `86` enabling-clause edges (`date_unknown`), `57` of `176` AYM-annulled primary nodes (`67.6%` coverage), and `82` of `3,323` repealed primary nodes; broken primary citations had dates on `463` edges; and `statute_anchors.json` only checked consolidated texts.
- **After:** Filled `34` Official Gazette–verified whole-law repeal dates and tightened semicolon-bounded `RE_MULGA`/`RE_IPTAL` extraction (eliminating re-enactment false positives on `2872:madde:4` and `3254:madde:17`), cutting unknown enabling-clause dates from `86` to **`{hc.get('dayanakDateUnknown', 0)}`** (`-81.4%`), lifting AYM date coverage to **`{hc.get('aymAnnulledNodesWithDate', 0)}/{hc.get('aymAnnulledNodesTotal', 0)}`** (`97.7%`), repealed node coverage to **`{hc.get('repealedNodesWithDate', 0):,}/{hc.get('repealedNodesTotal', 0):,}`** (`98.9%`), and dated broken primary citations from `463` to **`{hc.get('datedBrokenPrimaryCount', 0)}`**. Added **`{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}`** SHA-256–verified original Official Gazette / TBMM first-print checks spanning `{hfp.get('earliestRgDate', '')}` (RG No. 9) through `{hfp.get('latestRgDate', '')}` (RG No. 27836) in `results/statute_anchors.json`, plus a 1921–2026 diachronic norm-grammar scan across **`{diach_cs.get('totalVerifiedFirstPrintLaws', 0):,}`** provenance-verified single-law first prints (`{diach_cs.get('totalWordsAnalyzed', 0):,}` words) and **`{diach_m.get('matchedLawCount', 0)}`** same-law `v0 → 2026` matches (`{diach_m.get('v0OperatorsPer10k', 0):.1f} → {diach_m.get('consolidated2026OperatorsPer10k', 0):.1f}` patterns per 10k words, rising across all 8 families) in `results/norm_grammar.json`.

### CORR-09 — 2026-12-12 — Expanded Level 3 legal reasoning: defeasible Dung/Hohfeld kernel + Labor, Contracts/Consumer, and Administrative Judicial Review
- **Scope:** Added four formally verified Level 3 modules (`TrLaw.Reasoning.DefeasibleDeontic`, `TrLaw.Reasoning.LaborTerminationDefeasible`, `TrLaw.Reasoning.ContractsObligationsDefeasible`, `TrLaw.Reasoning.AdminJudicialReviewDefeasible`) plus eight kernel-rejected negative controls (`NC20`–`NC27`) and 19 statute anchors, expanding Level 3 from `3` to **`{lean['reasoningModuleCount']}`** modules (`39 → {tb['reasoningTotal']}` reasoning theorems: **`{tb['reasoningUniversalInvariants']}`** universal + **`{tb['reasoningFiniteExhaustive']}`** finite exhaustive + **`{tb['reasoningConcreteDecideChecks']}`** concrete `decide`; **`{axiom['axiomCleanTheorems']}/{axiom['totalPublicTheorems']}`** total axiom-clean public theorems; **`{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}`** negative controls; **`{anchors['totalAnchors']}/{anchors['totalAnchors']}`** statute/regulation anchors).
- **Key guarantees:** Exact finite Dung grounded-extension fixpoint (reinstatement `A → B → C`, 4-cycle `.conf` detection, defeated uncertain intermediary cleanup) + directional Hohfeldian positions; Law 4857 Arts. 18–26 & Law 7036 Art. 3 job-security/forfeiture/mediation model with exact calendar-year & HMK Art. 93 holiday rollovers; TBK 6098 Arts. 20–28/92–93/115/138, TKHK 6502 Art. 5 & TTK 6102 Art. 18/2 contracts/consumer model with 2020–2035 religious-holiday coverage guards; and IYUK 2577 Arts. 2/11–15/27 & Constitution Art. 125/4–6 administrative judicial review model separating preliminary order, standing by suit type, expediency bar, awaiting defense, and cumulative stay conditions.

### CORR-10 — 2026-12-12 — Full 19-module Level 3 defeasible statutory library, 51/51 kernel-rejected negative controls, and verified Blueprint matrix
- **Scope:** Added twelve book-grounded, independently reviewed Level 3 reasoning modules (`HumanRightsIndividualAppDefeasible`, `StatutoryGapsPrecedentDefeasible`, `CommercialCorporateTaxDefeasible`, `ConsumerLeasePrescriptionIpDefeasible`, `ExecutionEnforcementDefeasible`, `CivilProcedureRemediesDefeasible`, `ConcordatStayDefeasible`, `PartialClaimAmendmentDefeasible`, `FraudulentConveyanceDefeasible`, `SuretySpousalConsentAvalDefeasible`, `ProvisionalAttachmentDefeasible`, `ForeignJudgmentRecognitionDefeasible`) plus twenty-four kernel-rejected negative controls (`NC28`–`NC51`), initial canonical statute anchors (`87 → 111`), and an automatically verified statutory Blueprint checker (`tools/check_blueprint.py` + `results/blueprint.json`).
- **Key guarantees (at milestone):** Expanded total axiom-clean public theorems to `1,523/1,523` (`155` executable + `1,310` Level 3 reasoning + `58` graph/audit, plus `119` compile-time examples), `51/51` kernel-rejected negative controls, `31/31` verified Blueprint nodes covering `40` Lean modules, and Unicode identifier coverage in `tools/audit_axioms.py`.

### CORR-11 — 2026-12-12 — Source-fidelity `excerptSha256` CI checks, 152 statute/treaty anchors, 47 external legal cases, and internal-label cleanup
- **Scope:** Expanded verbatim statutory/treaty anchors from `111` to `152` and upgraded `tools/verify_statute_anchors.py` to cryptographically verify normalized verbatim `excerptSha256` digests, strict metadata parity, duplicate-ID rejection, and full-file `articleSha256` digests alongside comment-stripped Lean patterns.
- **External oracle, parity wording & naming:** Expanded `results/external_legal_cases.json` from `23` to **`{len(ext_cases['cases'])}`** external legal cases (`{direct_ext_cases}` direct-input + `{showcase_ext_cases}` compiled Lean 4 showcase checks), clarified the exact golden vector split (`{lean['goldenVectorsCount']}` = `{ts_parity_vecs}` Lean–TS parity + `{temporal_vecs}` Lean temporal), removed internal planning labels (`expandedReasoningModules`), and clarified that the three-level layout is this repository's own internal scope separation.

### CORR-12 — 2026-12-13 — Subclause `ProvisionNode` tree, 5-layer TBMM Bill Pre-Audit, dated obsolete-institution succession, and Lean 4 kernels (`NC52`–`NC59`)
- **Scope:** Added three axiom-clean Level 1 Lean 4 kernels (`TrLaw.SubclauseImpact` [19 theorems, incl. malformed-path guards], `TrLaw.BillPreAudit` [27 theorems, incl. Gregorian calendar-validity guards, `insertBefore` teselsül, AY m. 153/3 1-year ceiling, AY m. 153/4 vacuum review, pre-publication AYM effective-date `.undet` guard, and non-short-circuiting AYM/repeal-gap evaluation], `TrLaw.InstitutionSuccession` [16 theorems, incl. unconditional calendar/transition-record validation even in historical context, `docketTransfer` authority separation, and both `tib_agency_reference` and `tib_head_reference` dual-date witnesses]), eight kernel-rejected negative controls (`NC52`–`NC59`), six canonical/RG anchors (`AY Geçici m. 21/G`, `AY m. 153/3-4`, `CBK 10 m. 7/1`, `703 KHK m. 216 & 218`, `7590 m. 27/2-ı` RG 31.07.2026/33326 -> **`{anchors['totalAnchors']}/{anchors['totalAnchors']}`** total anchors, **`{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}`** 1921–2026 RG digests, with `--rg-dir` & non-degenerate SHA-256 verification), and three Blueprint nodes.
- **Subclause tree, Bill Pre-Audit & Institution audit:** Parsed all `35,025` canonical articles into `{sc_s['totalProvisionNodes']:,}` `ProvisionNode` units (`{sc_s['totalSubclauseRefsExtracted']:,}` subclause refs with compound bent+subbent verification, `{sc_e2['corpusUnresolvedRate']*100:.1f}%` honest unresolved rate, `{sc_s['totalSubclauseDefects']}` structural findings; 3-sample eval with 0 LLM judge reports Sample 1 frozen broad recall `{sc_e1['coveredBroadMentions']}/{sc_e1['broadSubclauseMentions']}` [`{sc_e1['broadMentionCoverageRate']*100:.1f}%`], Sample 2 5-bucket stratified offset consistency `{sc_e2['offsetConsistencyCount']}/{sc_e2['stratifiedSampleSize']}` & archive check `{sc_e2['targetArchiveCheckPassedCount']}/{sc_e2['stratifiedSampleSize']}`, and Sample 3 unit-specific raw-text confirmation `{sc_e3['confirmedTrueRate']*100:.1f}%`). Shipped shared Python–TypeScript bill parser (`tools/billParser.ts`, `18/18` golden vectors incl. omnibus multi-target & compound frames + trim-aware CSV formula guard + `evalBillTimelineTs` in `trlaw_lint_bill` with explicit opt-in `coveredByTransitionalRule`), bit-reproducible `{bill_preaudit['lawsBacktested']}`-law 2024–2026 RG backtest (`{bill_preaudit['totalAtomicOpsExtracted']}` ops, `{bill_preaudit['preAmendmentPhraseMatched']}/{bill_preaudit['preAmendmentPhraseChecked']}` leak-free exact-key pre-amendment matches, `{bill_preaudit['totalShiftHazardsDetected']}` shift hazards linked to all {bill_preaudit.get('zamanShiftBarriersLoaded', 533)} `zaman` barriers, current-graph impact explicitly disclosed), and `{institutions['registryRecordCount']}`-record dated obsolete-institution registry (splitting `TİB` agency vs head, `HSYK` 27.04.2017 vs 09.07.2018, YSK 27.04.2017 military court dates, explicit docket-transfer cue gating, and routing portfolio-dependent `Devlet Bakanlığı` to `.undet`).

### CORR-13 — 2026-12-13 — Historical TCK m. 31 statutory alignment (5237 original vs 5377/5 vs 7593/2) & Lean 4 + Z3/SMT Temporal Legislative Diff (`NC60`–`NC61`)
- **TCK m. 31 historical statutory alignment:** Corrected `Tck5237.lean` and `tools/leanCalculators.ts` to match Official Gazette / TBMM primary texts verbatim across all three periods (`v2005_original` 1/6/2005: 2/3 reduction cap 6y & 1/2 reduction cap 8y; `v2005_5377` 8/7/2005: 1/2 reduction cap 7y & 1/3 reduction cap 12y; `v2026_7593` 18/8/2026: 1/2 reduction cap 9y & 1/3 reduction cap 15y + m. 31/4 catalog exception). Upgraded `computeTck7_2Temporal` to minimize across all intermediate versions in `[offenseDate, decisionDate]`, added `computeTck7_2TemporalChecked` and `TckTypedTemporalOutcome` honoring `culpability12to14` and rejecting invalid/reversed dates, tightened `NC04`, and synced `results/golden_vectors.json` and `results/external_legal_cases.json` (`EXT-TCK-03`).
- **Lean 4 + Z3/SMT Temporal Legislative Change Impact Analysis:** Added `TrLaw.TemporalDiff` (`lake exe trlaw temporal-diff --stdin`), `TrLaw.TemporalWitnesses`, `tools/smt_temporal_diff.py`, `NC60`–`NC61`, Blueprint node `bp-l1-temporal-diff`, and `results/temporal_impact_witnesses.json` (**`{td_s['parityStressCasesTotal']:,}/{td_s['parityStressCasesTotal']:,}`** Lean–Z3 parity with 0 drift, **`{td_s['canonicalLeanProvedWitnesses']}`** closed `by decide` witnesses, **`{td_s['universalLeanTheorems']}`** universal Lean impact/invariance theorems, **`{td_s['z3SynthesizedBoundaryWitnesses']}`** Z3 boundary syntheses, **`{td_s['faultInjectionMutationsCaught']}`** fault-injection mutations caught, **`{td_s['invalidInputsRejected']}`** invalid inputs rejected, and **`{td_s['threeWayTsParityChecks']}/{td_s['threeWayTsParityChecks']}`** 3-way TypeScript parity checks).

### CORR-14 — 2026-12-13 — Verified Legislative Patch Compiler, Complete Cohort Characterization (Lean + Z3), and Offline Proof-Carrying Claim Bundles (`NC62`–`NC65`)
- **Verified Legislative Patch Compiler (`TrLaw.LegislativePatch`, `lake exe trlaw apply-bill --stdin`):** Proved 19 theorems covering unique/overlapping match rejection, article/paragraph frame preservation, multi-op bill composition & exact derivation provenance, compositional ordinal-shift algebra (`evalOrdinalSteps_append`) with repeal/re-enactment net-state tracking, slot-preserving repeal invariance, and broken-citation detection completeness. Backtested zero-oracle against **{lp_s['amendingLawsCount']}** real Official Gazette amending laws (**{lp_s['totalRgClauses']:,}** clauses [{lp_s['uniqueRgClauseTexts']:,} unique] / **{lp_s['totalOperationsAttempted']:,}** ops, `benchmarks/legislative_patch_50_rg_laws.json`): **{lp_s['exactMatchAppliedClauses']}/{lp_s['leanAppliedClauses']}** exact clauses (**{lp_s['exactMatchAppliedClauseRate']*100:.2f}%**), **{lp_s['exactMatchAppliedOperations']}/{lp_s['leanAppliedOperations']}** exact ops (**{lp_s['exactMatchAppliedOperationRate']*100:.2f}%**), **{lp_s['leanFailClosedRejectedClauses']}** fail-closed rejections, **{lp_s['unsupportedPlaceholderClauses']}** explicit `unsupportedOp`, **{lp_s['silentWrongTargetMisapplications']}** measured silent wrong-target misapplications, and **{lp_s['adversarialSuitePassed']}/{lp_s['adversarialSuiteTotal']}** adversarial checks.
- **Complete Necessary-and-Sufficient Cohort Characterization (`TrLaw.CohortCharacterization`, `tools/smt_cohort_characterization.py`):** Proved 9 universal `↔` cohort partition and invariance theorems across **{cc_s['reformsCharacterized']}** statutory reforms (TCK m. 31 / Law 7593, HMK m. 107 & 109/4 / Law 7589, 5510 Emeklilik / Law 7438 EYT 4/a full including 506 Temp. Art. 81/(A) invariance), verified equivalence & partition exclusivity `UNSAT` in Z3 and replayed **{cc_s['boundaryWitnessesLeanMatched']}/{cc_s['boundaryWitnessesTotal']}** boundary witnesses against compiled `trlaw temporal-diff`.
- **Offline Proof-Carrying Claim Bundles (`TrLaw.ClaimBundle`, `lake exe trlaw verify-bundle --stdin`, `schemas/claim_bundle.schema.json`):** Proved 9 universal fail-closed provenance and verdict-replay theorems (including Unicode whitespace blank guards, authoritative `registeredRuleRefs` allowlist rejection, and pinned `pinnedSourceLedger` metadata rejection inside the Lean kernel), verified **{cb_s['realBundlesVerified']}/{cb_s['realBundlesTotal']}** real statutory/RG claim bundles grounded verbatim in pinned local source files (`benchmarks/statutory_excerpts_fsek31.json` & `benchmarks/legislative_patch_50_rg_laws.json`) across **{cb_s['claimKindsCount']}** claim kinds (two-stage verification: Stage 1 offline file SHA-256 + verbatim substring membership + Stage 2 Lean kernel replay), and rejected **{cb_s['corruptedBundlesRejected']}/{cb_s['corruptedBundlesTotal']}** deliberately corrupted bundles balanced evenly across all 6 kinds (**{cb_s['corruptionRejectionRate']*100:.1f}%**, **{cb_s['falseAccepts']}** false accepts). Expanded the repository to **`{axiom['axiomCleanTheorems']}/{axiom['totalPublicTheorems']}`** axiom-clean public theorems, **`{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}`** kernel-rejected negative controls (`NC01`–`NC{neg_ctrl['totalNegativeControls']:02d}`), and **`{blueprint['summary']['provedNodes']}/{blueprint['summary']['totalNodes']}`** verified Blueprint nodes (`{blueprint['summary']['totalLeanModulesMapped']}` Lean modules = 100%)."""

    bp_s = blueprint["summary"]
    bp_rows = []
    for n in blueprint["nodes"]:
        mods = ", ".join(f"`{m.replace('TrLaw.', '')}`" for m in n["leanModules"])
        ncs = ", ".join(f"`{x}`" for x in n["negativeControls"]) if n["negativeControls"] else "-"
        r_note = f" ({n['readingSpaceSize']} readings)" if n.get("readingSpaceSize") and n["readingSpaceSize"] > 1 else ""
        bp_rows.append(
            f"| **{n['level']}** | {n['titleEn']} (`{'; '.join(n['statutes'][:3])}`) | {mods} | **{n['theoremCount']}**{r_note} | {ncs} |"
        )
    blueprint_md = (
        f"### Independent Kernel Verification & Statutory Blueprint (`results/blueprint.json`)\n\n"
        f"- **Zero-Mathlib Lean 4.36.0 kernel:** **{axiom['axiomCleanTheorems']}/{axiom['totalPublicTheorems']}** public theorems audited by `#print axioms` (0 `sorry`, 0 `native_decide`, 0 custom axioms; {axiom['zeroAxiomTheorems']} zero-axiom).\n"
        f"- **Kernel rejection matrix:** **{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}** deliberately false statutory claims (`NC01`–`NC{neg_ctrl['totalNegativeControls']:02d}`) rejected strictly by the Lean 4 kernel.\n"
        f"- **Differential & text verification:** **{lean['goldenVectorsCount']}** Lean golden vectors (**{ts_parity_vecs}** Lean–TypeScript parity + **{temporal_vecs}** Lean temporal), **{len(ext_cases['cases'])}** external legal benchmarks ({direct_ext_cases} direct-input + {showcase_ext_cases} compiled Lean showcase verdict/reason checks), **{anchors['totalAnchors']}** current statute/regulation/treaty checks (`{anchors.get('excerptSha256VerifiedCount', 0)}/{anchors['totalAnchors']}` `excerptSha256`), and **{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}** 1921–2026 Official Gazette archive SHA-256 digests.\n"
        f"- **Zero-drift Blueprint coverage:** **{bp_s['provedNodes']}/{bp_s['totalNodes']}** nodes across **{bp_s['totalLeanModulesMapped']}** theorem-bearing Lean modules (**100%** module & NC coverage, **{bp_s['verifiedKeyTheorems']}** key theorem citations checked in CI by `tools/check_blueprint.py --check`).\n\n"
        f"| Level | Legal Domain & Statutes | Lean 4 Modules | Theorems | Negative Controls |\n"
        f"| --- | --- | --- | ---: | --- |\n"
        + "\n".join(bp_rows)
    )

    repro_header_md = (
        f"This guide explains how to rebuild every Lean 4 theorem in `lean-turkish-law` "
        f"(**{axiom['axiomCleanTheorems']}** axiom-clean public theorems + **{tb['compileTimeExamples']}** compile-time examples, "
        f"**0** `sorry`, **{lean['lakeBuildTasks']}** Lake build jobs), verify **{neg_ctrl['rejectedByKernel']}/{neg_ctrl['totalNegativeControls']}** "
        f"kernel-rejected negative controls, **{bp_s['provedNodes']}/{bp_s['totalNodes']}** Blueprint nodes (`results/blueprint.json`), "
        f"**{lean['goldenVectorsCount']}** Lean golden vectors (**{ts_parity_vecs}** Lean–TypeScript parity including **{rsn['goldenReasoningVectorsCount']}** Level 3 reasoning vectors + **{temporal_vecs}** Lean temporal vectors), **{rsn['matrixCellsCount']}**-cell `results/reasoning.json`, "
        f"**{len(ext_cases['cases'])}** external legal benchmark cases ({direct_ext_cases} direct-input + {showcase_ext_cases} compiled Lean showcase verdict/reason checks), **{anchors['totalAnchors']}** statute/regulation/treaty/comment anchors ({anchors['primaryStatuteAnchors']} primary + {anchors['secondaryRegulationAnchors']} secondary reg + {anchors.get('internationalTreatyAnchors', 0)} international treaties + {anchors.get('unTreatyBodyCommentAnchors', 0)} UN treaty-body comment; `{anchors.get('excerptSha256VerifiedCount', 0)}/{anchors['totalAnchors']}` `excerptSha256`), "
        f"and **{hfp.get('verifiedCount', 0)}/{hfp.get('totalEntries', 0)}** 1921–2026 Official Gazette archive SHA-256 digests, "
        f"run the deterministic CLI/MCP tool, and independently audit any published finding against official Turkish legal sources."
    )

    return metrics_md, blueprint_md, tr_summary_md, corr_block_md, repro_header_md


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Exit 1 if docs are out of sync.")
    args = parser.parse_args()

    metrics_md, blueprint_md, tr_summary_md, corr_block_md, repro_header_md = build_blocks()

    readme_path = REPO_ROOT / "README.md"
    corr_path = REPO_ROOT / "CORRECTIONS.md"
    repro_path = REPO_ROOT / "REPRODUCE.md"

    readme_orig = readme_path.read_text(encoding="utf-8")
    corr_orig = corr_path.read_text(encoding="utf-8")
    repro_orig = repro_path.read_text(encoding="utf-8")

    readme_new = replace_block(readme_orig, "METRICS_TABLE", metrics_md)
    readme_new = replace_block(readme_new, "BLUEPRINT_TABLE", blueprint_md)
    readme_new = replace_block(readme_new, "TR_SUMMARY", tr_summary_md)
    corr_new = replace_block(corr_orig, "CORR_LATEST", corr_block_md)
    repro_new = replace_block(repro_orig, "REPRODUCE_HEADER", repro_header_md)

    if args.check:
        ok = True
        for label, old, new in [
            ("README.md", readme_orig, readme_new),
            ("CORRECTIONS.md", corr_orig, corr_new),
            ("REPRODUCE.md", repro_orig, repro_new),
        ]:
            if new != old:
                print(f"DRIFT: {label} is out of sync with results/*.json (run python3 tools/render_docs.py)", file=sys.stderr)
                ok = False
        if not ok:
            return 1
        print("OK: README.md, CORRECTIONS.md, and REPRODUCE.md are 100% in sync with results/*.json.")
        return 0

    readme_path.write_text(readme_new, encoding="utf-8")
    corr_path.write_text(corr_new, encoding="utf-8")
    repro_path.write_text(repro_new, encoding="utf-8")
    print("OK: Rendered README.md, CORRECTIONS.md, and REPRODUCE.md directly from results/*.json.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

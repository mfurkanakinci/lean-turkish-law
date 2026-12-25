#!/usr/bin/env python3
"""Offline Proof-Carrying Legal Claim Bundle Verifier & Adversarial Corruption Suite (`--check` mode).

Verifies 160 real Turkish statutory claim bundles across 6 claim kinds
(`tck_temporal_diff`, `hmk_temporal_diff`, `infaz_temporal_diff`,
`emeklilik_temporal_diff`, `legislative_patch`, `institution_succession`) and
600 deliberately corrupted bundles balanced evenly across ALL 6 claim kinds
(100 per claim kind across 10 corruption families):
  Stage 1 (Offline Cryptographic, Source-Text Membership & Theorem Registry Check):
          loads pinned local statutory/RG source files (`benchmarks/statutory_excerpts_fsek31.json`,
          `benchmarks/legislative_patch_50_rg_laws.json`), checks live file SHA-256 against
          both `formalisation.json` and `anchor.sourceSha256`, checks exact `sourceVersion`,
          checks that `anchor.provisionRef` exists in the pinned file and `anchor.verbatimSpan`
          is a verbatim substring of that record's official text, checks `spanSha256 == sha256(verbatimSpan)`,
          and verifies `(ruleModule, ruleTheorem)` exists in `results/axiom_audit.json`.
  Stage 2 (Lean 4 Kernel Derivation): executes every bundle through compiled
          `lake exe trlaw verify-bundle --stdin` (enforcing `isRegisteredRuleRef`, Unicode
          whitespace rejection, 64-hex SHA-256 format, zero-default premise validation,
          and exact kernel verdict replay).

Scope note: Verbatim span membership certifies textual provenance only, NOT
semantic legal support of a claim by the cited statutory provision.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TRLAW_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "trlaw"
FORMALISATION_PATH = REPO_ROOT / "formalisation.json"
STATUTORY_EXCERPTS_PATH = REPO_ROOT / "benchmarks" / "statutory_excerpts_fsek31.json"
BENCHMARK_PATH = REPO_ROOT / "benchmarks" / "legislative_patch_50_rg_laws.json"
AXIOM_AUDIT_PATH = REPO_ROOT / "results" / "axiom_audit.json"
RESULT_PATH = REPO_ROOT / "results" / "claim_bundles_eval.json"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load_verified_sources() -> dict[str, dict[str, Any]]:
    """Load pinned local official-text ledgers and verify their live SHA-256 against formalisation.json.

    Returns map: sourceId -> {
      "version": expected sourceVersion string,
      "sha256": live file SHA-256 (verified == formalisation.json),
      "texts": { provisionRef -> verbatim official text }
    }
    """
    f = json.loads(FORMALISATION_PATH.read_text(encoding="utf-8"))
    form_by_id = {src["id"]: src for src in f.get("sources", [])}

    sources: dict[str, dict[str, Any]] = {}

    # 1. Official Gazette reform & core statutory excerpts (FSEK Art. 31 public domain)
    if "statutory_excerpts_fsek31" not in form_by_id:
        raise RuntimeError("Missing required pinned source 'statutory_excerpts_fsek31' in formalisation.json")
    ex_sha = sha256_file(STATUTORY_EXCERPTS_PATH)
    if form_by_id["statutory_excerpts_fsek31"].get("sha256") != ex_sha:
        raise RuntimeError("SHA-256 mismatch between formalisation.json and benchmarks/statutory_excerpts_fsek31.json")
    ex_doc = json.loads(STATUTORY_EXCERPTS_PATH.read_text(encoding="utf-8"))
    ex_texts = {p["provisionRef"]: p["verbatimText"] for p in ex_doc["provisions"]}
    sources["statutory_excerpts_fsek31"] = {
        "version": f"FSEK-31 Official Gazette Excerpts ({ex_doc['generatedDate']})",
        "sha256": ex_sha,
        "texts": ex_texts,
    }

    # 2. 50-law Official Gazette amending clauses benchmark (FSEK Art. 31 public domain)
    if "legislative_patch_50_rg_laws" not in form_by_id:
        raise RuntimeError("Missing required pinned source 'legislative_patch_50_rg_laws' in formalisation.json")
    bench_sha = sha256_file(BENCHMARK_PATH)
    if form_by_id["legislative_patch_50_rg_laws"].get("sha256") != bench_sha:
        raise RuntimeError("SHA-256 mismatch between formalisation.json and benchmarks/legislative_patch_50_rg_laws.json")
    bench_doc = json.loads(BENCHMARK_PATH.read_text(encoding="utf-8"))
    bench_texts: dict[str, str] = {}
    for law in bench_doc["laws"]:
        lno = law["amendingLaw"]
        for cl in law["clauses"]:
            pref = f"{lno}/{cl['amendingArticle']}:{cl['targetArticle']}"
            bench_texts[pref] = cl["rgClauseText"]
    sources["legislative_patch_50_rg_laws"] = {
        "version": f"50-Law Official Gazette Benchmark (schema {bench_doc.get('schemaVersion', '1.0.0')})",
        "sha256": bench_sha,
        "texts": bench_texts,
    }

    return sources


def load_audited_theorems() -> set[tuple[str, str]]:
    """Extract all (moduleName, theoremName) pairs verified axiom-clean in lean/TrLaw/*.lean
    using audit_axioms.parse_module_decls (strictly comment- & string-stripped!) and cross-check
    counts against results/axiom_audit.json plus TrLaw/ClaimBundle.lean registeredRuleRefs."""
    import re
    sys.path.insert(0, str(REPO_ROOT / "tools"))
    import audit_axioms as aa  # type: ignore

    ax = json.loads(AXIOM_AUDIT_PATH.read_text(encoding="utf-8"))
    pairs: set[tuple[str, str]] = set()
    lean_dir = REPO_ROOT / "lean"
    for m in ax.get("modules", []):
        mod = m["module"]
        p = lean_dir / (mod.replace(".", "/") + ".lean")
        if not p.exists():
            raise RuntimeError(f"Audited module missing on disk: {p}")
        decls = aa.parse_module_decls(p, mod)
        for t in decls["theorems"]:
            pairs.add((mod, t["shortName"]))
        if len(decls["theorems"]) != m.get("theoremCount"):
            raise RuntimeError(
                f"Theorem count drift for {mod}: parsed {len(decls['theorems'])} vs axiom_audit {m.get('theoremCount')}"
            )
    # Cross-check EVERY (claimKind, ruleModule, ruleTheorem) in TrLaw/ClaimBundle.lean registeredRuleRefs (comment-stripped!)
    cb_txt = aa.strip_lean_comments((lean_dir / "TrLaw" / "ClaimBundle.lean").read_text(encoding="utf-8"))
    reg_m = re.search(r"def\s+registeredRuleRefs\s*:.*?\[\s*(.*?)\s*\]", cb_txt, flags=re.S)
    if not reg_m:
        raise RuntimeError("Could not parse registeredRuleRefs from TrLaw/ClaimBundle.lean")
    reg_triples = re.findall(r'\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"\s*\)', reg_m.group(1))
    if not reg_triples:
        raise RuntimeError("Empty registeredRuleRefs in TrLaw/ClaimBundle.lean")
    for kind, mod, thm in reg_triples:
        if (mod, thm) not in pairs:
            raise RuntimeError(
                f"registeredRuleRefs contains unverified/non-existent theorem ({kind}, {mod}, {thm})"
            )
    return pairs


def mk_anchor(sources: dict[str, dict[str, Any]], source_id: str, prov_ref: str, span: str) -> dict[str, str]:
    src = sources[source_id]
    full_txt = src["texts"][prov_ref]
    if span not in full_txt:
        raise AssertionError(f"Verbatim span not found in {source_id}[{prov_ref}]: {span!r}")
    return {
        "sourceId": source_id,
        "sourceVersion": src["version"],
        "sourceSha256": src["sha256"],
        "provisionRef": prov_ref,
        "verbatimSpan": span,
        "spanSha256": sha256_str(span),
    }


def build_real_bundles(sources: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    bundles: list[dict[str, Any]] = []

    # 1. tck_temporal_diff (30 real bundles grounded in verbatim RG 7593 m. 2 & 5237 m. 7)
    tck_anchor_7593 = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7593:m-2",
        "5237 sayılı Türk Ceza Kanununun 31 inci maddesinin ikinci fıkrasında yer alan “oniki yıldan onbeş yıla;” ibaresi “onüç yıldan onsekiz yıla;”, “dokuz yıldan onbir yıla” ibaresi “on yıldan oniki yıla”, “yedi yıldan” ibaresi “dokuz yıldan”",
    )
    tck_anchor_m7 = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "5237:m-7",
        "(2) Suçun işlendiği zaman yürürlükte bulunan kanun ile sonradan yürürlüğe giren kanunların hükümleri farklı ise, failin lehine olan kanun uygulanır ve infaz olunur.",
    )
    tck_specs = [
        (11, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (12, "absent", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (13, "undetermined", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (14, "absent", "neticesiAgirYaralamaM87_2", 16, True, True, "2026-08-18", "2026-11-01", "unchanged"),
        (18, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (25, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (16, "present", "digerSuc", 12, False, False, "2026-08-18", "2026-10-01", "unchanged"),
        (16, "present", "digerSuc", 15, True, False, "2026-08-18", "2026-10-01", "unchanged"),
        (14, "present", "digerSuc", 10, False, False, "2026-08-18", "2026-10-01", "unchanged"),
        (13, "present", "digerSuc", 14, False, False, "2026-08-18", "2026-10-01", "unchanged"),
        (16, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-17", "2026-10-01", "transitional_protected"),
        (17, "present", "neticesiAgirYaralamaM87_4", 18, True, True, "2026-08-17", "2026-10-01", "transitional_protected"),
        (15, "present", "neticesiAgirYaralamaM87_2", 16, True, False, "2026-08-08", "2026-10-01", "transitional_protected"),
        (14, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-17", "2026-10-01", "transitional_protected"),
        (13, "present", "neticesiAgirYaralamaM87_4", 18, True, True, "2026-08-10", "2026-10-01", "transitional_protected"),
        (12, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-07-01", "2026-10-01", "transitional_protected"),
        (16, "present", "digerSuc", 20, False, False, "2026-08-17", "2026-10-01", "transitional_protected"),
        (17, "present", "digerSuc", 22, False, True, "2026-08-01", "2026-10-01", "transitional_protected"),
        (14, "present", "digerSuc", 18, False, False, "2026-08-17", "2026-10-01", "transitional_protected"),
        (13, "present", "digerSuc", 16, False, True, "2025-01-15", "2026-10-01", "transitional_protected"),
        (16, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "outcome_changed"),
        (17, "present", "neticesiAgirYaralamaM87_4", 18, True, True, "2026-08-18", "2026-10-01", "outcome_changed"),
        (15, "present", "neticesiAgirYaralamaM87_2", 16, True, False, "2026-08-19", "2026-10-01", "outcome_changed"),
        (14, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-10-01", "outcome_changed"),
        (13, "present", "neticesiAgirYaralamaM87_4", 18, True, True, "2026-09-01", "2026-11-01", "outcome_changed"),
        (12, "present", "neticesiAgirYaralamaM87_4", 18, True, False, "2026-08-18", "2026-12-01", "outcome_changed"),
        (16, "present", "digerSuc", 20, False, False, "2026-08-18", "2026-10-01", "outcome_changed"),
        (17, "present", "digerSuc", 22, False, True, "2026-08-20", "2026-10-01", "outcome_changed"),
        (14, "present", "digerSuc", 18, False, False, "2026-08-18", "2026-10-01", "outcome_changed"),
        (13, "present", "digerSuc", 16, False, True, "2026-08-18", "2026-10-01", "outcome_changed"),
    ]
    for i, (age, culp, off, by, f4, m62, od, dd, exp) in enumerate(tck_specs, 1):
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"TRLAW-TCK-{i:03d}",
                "claimKind": "tck_temporal_diff",
                "ruleModule": "TrLaw.CohortCharacterization",
                "ruleTheorem": "tck7593_cohort_characterization",
                "transitionOrCounterRule": "TCK m. 7/2 lex mitior non-retroactivity (RG 18.08.2026 #33344)",
                "anchors": [tck_anchor_7593, tck_anchor_m7],
                "premises": {
                    "regime": "tck_31_law5377_and_7593",
                    "transition": "law7593_2026",
                    "offense": off,
                    "baseDays": by * 365,
                    "age": age,
                    "culpability12to14": culp,
                    "applyM62": m62,
                    "judgeAppliesM31F4": f4,
                    "offenseDate": od,
                    "decisionDate": dd,
                },
                "assertedVerdict": exp,
            }
        )

    # 2. hmk_temporal_diff (30 real bundles grounded in verbatim RG 7589 m. 19-20 & Gecici m. 1/10)
    hmk_anchor_19 = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7589:m-19-20",
        "6100 sayılı Hukuk Muhakemeleri Kanununun 107 nci maddesi yürürlükten kaldırılmıştır.",
    )
    hmk_anchor_g10 = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7589:gecici-1-f10",
        "(10) Bu maddeyi ihdas eden Kanunla 6100 sayılı Kanunun yürürlükten kaldırılan 107 nci maddesi, yürürlükten kaldırılma tarihinden önce açılan davalar bakımından uygulanmaya devam olunur.",
    )
    hmk_dates = [
        ("2026-01-15", "2026-03-01", "2026-07-30", "yes"),
        ("2026-05-01", "2026-06-01", "2026-07-30", "yes"),
        ("2026-07-30", "2026-07-30", "2026-07-30", "yes"),
        ("2026-05-01", "2026-06-01", "2026-08-15", "yes"),
        ("2026-07-30", "2026-07-30", "2026-09-01", "yes"),
        ("2026-05-01", "2026-07-31", "2026-08-10", "no"),
        ("2026-07-31", "2026-07-31", "2026-07-31", "no"),
        ("2026-07-31", "2026-08-05", "2026-09-01", "no"),
        ("2026-08-15", "2026-08-20", "2026-10-01", "no"),
        ("2026-09-01", "2026-09-10", "2026-11-01", "no"),
    ]
    hidx = 1
    for form in ("fullClaim", "unquantifiedM107"):
        for fdate, adate, edate, before_flag in hmk_dates:
            if form == "fullClaim":
                exp = "unchanged"
            else:
                exp = "transitional_protected" if fdate < "2026-07-31" else "outcome_changed"
            bundles.append(
                {
                    "schemaVersion": "1.0.0",
                    "bundleId": f"TRLAW-HMK-{hidx:03d}",
                    "claimKind": "hmk_temporal_diff",
                    "ruleModule": "TrLaw.CohortCharacterization",
                    "ruleTheorem": "hmk7589_filing_cohort_characterization",
                    "transitionOrCounterRule": "Law 7589 Temp. Art. 1/10 & HMK m. 448 (RG 31.07.2026 #33326)",
                    "anchors": [hmk_anchor_19, hmk_anchor_g10],
                    "premises": {
                        "regime": "hmk_109_4_law7589",
                        "reading": "separateStatutoryRights",
                        "filingForm": form,
                        "actionKind": "filingOnly",
                        "filingDate": fdate,
                        "actDate": adate,
                        "evaluationDate": edate,
                        "actCompletedBefore7589Cutoff": before_flag,
                    },
                    "assertedVerdict": exp,
                }
            )
            hidx += 1

    # 5 m109_4Increase + 5 m107_2Quantification bundles covering separated normApplicability x substantiveSatisfaction
    hmk_action_specs = [
        # m109_4Increase (5 bundles)
        ("separateStatutoryRights", "partialM109", "m109_4Increase", "2026-05-01", "2026-08-10", "2026-08-10", "no", 1, {}, "outcome_changed"),
        ("sharedBudget", "partialM109", "m109_4Increase", "2026-05-01", "2026-08-10", "2026-08-10", "no", 1, {}, "unchanged"),
        ("separateStatutoryRights", "partialM109", "m109_4Increase", "2026-05-01", "2026-07-15", "2026-07-20", "yes", 0, {}, "transitional_protected"),
        ("separateStatutoryRights", "partialM109", "m109_4Increase", "2026-08-01", "2026-09-01", "2026-10-01", "no", 0, {"claimDivisible": "no"}, "unchanged"),
        ("separateStatutoryRights", "partialM109", "m109_4Increase", "2026-08-01", "2026-09-01", "2026-10-01", "no", 0, {"priorM109_4IncreaseUsed": "no"}, "outcome_changed"),
        # m107_2Quantification (5 bundles, including pre-7251 2020-07-27 and post-7251 2020-07-28)
        ("separateStatutoryRights", "unquantifiedM107", "m107_2Quantification", "2026-07-30", "2026-09-01", "2026-10-01", "no", 0, {}, "transitional_protected"),
        ("separateStatutoryRights", "unquantifiedM107", "m107_2Quantification", "2026-07-31", "2026-09-01", "2026-10-01", "no", 0, {}, "outcome_changed"),
        ("separateStatutoryRights", "unquantifiedM107", "m107_2Quantification", "2026-07-30", "2026-09-01", "2026-10-01", "no", 0, {"claimBecameDeterminable": "no"}, "unchanged"),
        ("separateStatutoryRights", "unquantifiedM107", "m107_2Quantification", "2020-01-02", "2020-07-27", "2020-07-27", "yes", 0, {"withinJudicialPeriod": "no"}, "transitional_divergent"),
        ("separateStatutoryRights", "unquantifiedM107", "m107_2Quantification", "2020-01-02", "2020-07-28", "2020-07-28", "yes", 0, {"withinJudicialPeriod": "no"}, "unchanged"),
    ]
    for rd, form, ak, fdate, adate, edate, before_flag, prior_islah, extra_subst, exp in hmk_action_specs:
        prem: dict[str, Any] = {
            "regime": "hmk_109_4_law7589",
            "reading": rd,
            "filingForm": form,
            "actionKind": ak,
            "filingDate": fdate,
            "actDate": adate,
            "evaluationDate": edate,
            "actCompletedBefore7589Cutoff": before_flag,
            "priorIslahCountByParty": prior_islah,
        }
        # Maddi olgular acikca verilir (verilmeyen olgu "unknown" kalir ve .sat uretmez).
        prem.update(
            {
                "claimDivisible": "yes",
                "expressWaiverAtFiling": "no",
                "investigationClosed": "no",
                "priorM109_4IncreaseUsed": "no",
            }
            if ak == "m109_4Increase"
            else {
                "claimBecameDeterminable": "yes",
                "investigationClosed": "no",
                "withinJudicialPeriod": "yes",
            }
        )
        prem.update(extra_subst)
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"TRLAW-HMK-{hidx:03d}",
                "claimKind": "hmk_temporal_diff",
                "ruleModule": "TrLaw.TemporalDiff",
                "ruleTheorem": "hmk7589_separated_composition_sound",
                "transitionOrCounterRule": "Law 7589 Temp. Art. 1/10, HMK m. 109/4 & Law 7251 m. 7",
                "anchors": [hmk_anchor_19, hmk_anchor_g10],
                "premises": prem,
                "assertedVerdict": exp,
            }
        )
        hidx += 1

    # 3. emeklilik_temporal_diff (30 real bundles grounded in verbatim RG 7438 m. 1 / 5510 Gecici m. 95)
    eyt_anchor = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7438:m-1",
        "GEÇİCİ MADDE 95- Bu maddenin yürürlük tarihinden sonra aylık bağlanması için talepte bulunanlardan 506 sayılı Kanunun geçici 81 inci maddesinin birinci fıkrasının (B) bendi",
    )
    eyt_specs = [
        ("female", "1962-01-10", "1981-09-08", "2023-03-03", "unchanged"),
        ("female", "1960-05-01", "1980-06-15", "2023-06-01", "unchanged"),
        ("male", "1957-03-01", "1976-09-08", "2023-03-03", "unchanged"),
        ("male", "1955-08-01", "1975-01-10", "2023-09-01", "unchanged"),
        ("female", "1980-05-01", "1999-09-09", "2023-03-03", "unchanged"),
        ("male", "1980-05-01", "1999-09-09", "2023-06-01", "unchanged"),
        ("female", "1985-05-01", "2008-05-01", "2024-01-01", "unchanged"),
        ("male", "1985-05-01", "2010-01-01", "2024-01-01", "unchanged"),
        ("female", "1982-04-01", "2000-01-01", "2023-02-01", "unchanged"),
        ("male", "1982-04-01", "2001-01-01", "2023-03-10", "unchanged"),
        ("female", "1970-01-01", "1981-09-09", "2023-03-02", "transitional_protected"),
        ("female", "1975-01-01", "1995-05-01", "2023-03-02", "transitional_protected"),
        ("female", "1978-01-01", "1999-09-08", "2023-03-02", "transitional_protected"),
        ("female", "1976-05-10", "1997-01-01", "2023-01-15", "transitional_protected"),
        ("female", "1974-08-20", "1992-06-01", "2022-12-01", "transitional_protected"),
        ("male", "1968-01-01", "1976-09-09", "2023-03-02", "transitional_protected"),
        ("male", "1972-01-01", "1990-01-01", "2023-03-02", "transitional_protected"),
        ("male", "1975-01-01", "1995-05-01", "2023-03-02", "transitional_protected"),
        ("male", "1978-01-01", "1999-09-08", "2023-03-02", "transitional_protected"),
        ("male", "1976-02-14", "1998-03-01", "2023-02-28", "transitional_protected"),
        ("female", "1970-01-01", "1981-09-09", "2023-03-03", "outcome_changed"),
        ("female", "1975-01-01", "1995-05-01", "2023-03-03", "outcome_changed"),
        ("female", "1978-01-01", "1999-09-08", "2023-03-03", "outcome_changed"),
        ("female", "1976-05-10", "1997-01-01", "2023-04-15", "outcome_changed"),
        ("female", "1974-08-20", "1992-06-01", "2024-01-01", "outcome_changed"),
        ("male", "1968-01-01", "1976-09-09", "2023-03-03", "outcome_changed"),
        ("male", "1972-01-01", "1990-01-01", "2023-03-03", "outcome_changed"),
        ("male", "1975-01-01", "1995-05-01", "2023-03-03", "outcome_changed"),
        ("male", "1978-01-01", "1999-09-08", "2023-03-03", "outcome_changed"),
        ("male", "1976-02-14", "1998-03-01", "2023-05-01", "outcome_changed"),
    ]
    for i, (g, bd, fi, cd, exp) in enumerate(eyt_specs, 1):
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"TRLAW-EYT-{i:03d}",
                "claimKind": "emeklilik_temporal_diff",
                "ruleModule": "TrLaw.CohortCharacterization",
                "ruleTheorem": "eyt7438_4a_full_cohort_characterization",
                "transitionOrCounterRule": "5510 Gecici m. 95 (Law 7438/1 @ 03.03.2023) & 506 Gecici m. 81/(A)-(B)",
                "anchors": [eyt_anchor],
                "premises": {
                    "regime": "emeklilik_5510_law7438_eyt_and_7538",
                    "transition": "law7438_eyt",
                    "gender": g,
                    "birthDate": bd,
                    "firstInsuranceDate": fi,
                    "claimDate": cd,
                    "premiumFulfillmentDate": cd,
                    "path": "full",
                    "firstEntryStatus": "s4a",
                    "last7y4a": 2520,
                    "total4a": 6000,
                },
                "assertedVerdict": exp,
            }
        )

    # 4. infaz_temporal_diff (25 real bundles grounded in verbatim RG 7550 m. 17 / 5275 Gecici m. 11)
    infaz_anchor = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7550:m-17",
        "GEÇİCİ MADDE 11- (1) Bu maddeyi ihdas eden Kanunla 105/A maddesinin birinci fıkrasında yapılan düzenleme, bu maddenin yürürlüğe girdiği tarihten önce işlenen suçlar bakımından uygulanmaz.",
    )
    infaz_specs = [
        ("law7550", "general", 365, "2025-06-03", "2025-07-01"),
        ("law7550", "general", 730, "2025-06-03", "2025-07-01"),
        ("law7550", "general", 1095, "2025-06-03", "2025-07-01"),
        ("law7550", "general", 365, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 730, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 1095, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 180, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 90, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 1825, "2025-06-03", "2025-07-01"),
        ("law7550", "general", 1825, "2025-06-04", "2025-07-01"),
        ("law7242", "general", 730, "2020-03-29", "2020-06-01"),
        ("law7242", "general", 1095, "2020-03-30", "2020-06-01"),
        ("law7242", "general", 1460, "2020-03-31", "2020-06-01"),
        ("law7242", "general", 1825, "2020-04-15", "2020-06-01"),
        ("law7242", "general", 2190, "2020-05-01", "2020-06-01"),
        ("law7242", "homicideSimple", 3650, "2020-03-29", "2020-06-01"),
        ("law7242", "homicideSimple", 3650, "2020-04-15", "2020-06-01"),
        ("law7242", "sexualM102_1", 2920, "2020-03-29", "2020-06-01"),
        ("law7242", "sexualM102_1", 2920, "2020-04-15", "2020-06-01"),
        ("law7242", "tortureTorment", 2555, "2020-03-29", "2020-06-01"),
        ("law7242", "tortureTorment", 2555, "2020-04-15", "2020-06-01"),
        ("law7550", "homicideSimple", 3650, "2025-06-03", "2025-07-01"),
        ("law7550", "homicideSimple", 3650, "2025-06-04", "2025-07-01"),
        ("law7550", "general", 200, "2025-05-01", "2025-07-01"),
        ("law7550", "general", 200, "2025-06-10", "2025-07-01"),
    ]
    infaz_queries = [
        {
            "regime": "infaz_5275_law7242_and_7550",
            "transition": tr,
            "sentenceKind": "determinate",
            "sentenceDays": days,
            "offense": off,
            "offenseDate": od,
            "evaluationDate": ed,
            "recidivism": "none",
        }
        for (tr, off, days, od, ed) in infaz_specs
    ]
    proc_inf = subprocess.run(
        [str(TRLAW_BIN), "temporal-diff", "--stdin"],
        input=json.dumps({"batch": infaz_queries}),
        text=True,
        capture_output=True,
        check=True,
    )
    inf_results = json.loads(proc_inf.stdout)["results"]
    for i, (q, res) in enumerate(zip(infaz_queries, inf_results), 1):
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"TRLAW-INFAZ-{i:03d}",
                "claimKind": "infaz_temporal_diff",
                "ruleModule": "TrLaw.TemporalDiff",
                "ruleTheorem": "classifyTriple_protected_requires_diff",
                "transitionOrCounterRule": "5275 Gecici m. 6 & m. 11 non-retroactivity (Laws 7242 & 7550)",
                "anchors": [infaz_anchor],
                "premises": q,
                "assertedVerdict": res["result"]["classification"],
            }
        )

    # 5. legislative_patch (35 real RG amending-clause bundles grounded verbatim in 50-law RG benchmark)
    import verify_legislative_patch_compiler as vpc  # type: ignore

    bench = json.loads(BENCHMARK_PATH.read_text(encoding="utf-8"))
    patch_count = 0
    for law in bench["laws"]:
        if patch_count >= 35:
            break
        lno = law["amendingLaw"]
        for cl in law["clauses"]:
            if patch_count >= 35:
                break
            if cl["beforeText"] is None:
                continue
            ops, reason = vpc.parse_rg_clause_zero_oracle(
                cl["rgClauseText"], cl["targetArticle"], cl["beforeStatus"], f"{lno}/{cl['amendingArticle']}"
            )
            if reason != "ok" or ops[0]["kind"] == "unsupportedOp":
                continue
            doc_obj = {
                "articles": [
                    {
                        "articleKey": cl["targetArticle"],
                        "heading": "",
                        "status": cl["beforeStatus"],
                        "paragraphs": vpc.split_paragraphs_for_doc(cl["beforeText"]),
                    }
                ]
            }
            bill_payload = {"billId": f"{lno}:{cl['amendingArticle']}", "doc": doc_obj, "ops": ops}
            rc, out = vpc.run_lean_apply_bill(bill_payload)
            if rc != 0:
                continue
            broken_n = len(out.get("brokenCitations", []))
            patch_count += 1
            pref = f"{lno}/{cl['amendingArticle']}:{cl['targetArticle']}"
            span = cl["rgClauseText"].strip()[:240]
            anchor = mk_anchor(sources, "legislative_patch_50_rg_laws", pref, span)
            bundles.append(
                {
                    "schemaVersion": "1.0.0",
                    "bundleId": f"TRLAW-PATCH-{patch_count:03d}",
                    "claimKind": "legislative_patch",
                    "ruleModule": "TrLaw.LegislativePatch",
                    "ruleTheorem": "applyBill_frame_untouched_articles",
                    "transitionOrCounterRule": "10 CBK m. 7 effective-date & unique-match fail-closed semantics",
                    "anchors": [anchor],
                    "premises": bill_payload,
                    "assertedVerdict": f"applied:broken={broken_n}",
                }
            )

    # 6. institution_succession (10 real dated TIB split-date bundles grounded in verbatim RG 7590 m. 26)
    inst_anchor = mk_anchor(
        sources,
        "statutory_excerpts_fsek31",
        "7590:m-26-gecici-2",
        "Bilgi Teknolojileri ve İletişim Kurumuna ve Telekomünikasyon İletişim Başkanlığına yapılan atıflar Siber Güvenlik Başkanlığına; Bilgi Teknolojileri ve İletişim Kuruluna, Telekomünikasyon Kuruluna, Bilgi Teknolojileri ve İletişim Kurumu Başkanına ve Telekomünikasyon İletişim Başkanına yapılan atıflar Siber Güvenlik Başkanına yapılmış sayılır.",
    )
    inst_specs = [
        ("2020-01-01", "activeAuthorityGrant", "tib_agency_reference", "undet:btk", "tib_2026_07_30_resolves_btk"),
        ("2025-06-15", "activeAuthorityGrant", "tib_agency_reference", "undet:btk", "tib_2026_07_30_resolves_btk"),
        ("2026-07-30", "activeAuthorityGrant", "tib_agency_reference", "undet:btk", "tib_2026_07_30_resolves_btk"),
        ("2026-07-31", "activeAuthorityGrant", "tib_agency_reference", "undet:siber-guvenlik-baskanligi", "tib_2026_07_31_resolves_siber_guvenlik"),
        ("2026-08-01", "activeAuthorityGrant", "tib_agency_reference", "undet:siber-guvenlik-baskanligi", "tib_2026_07_31_resolves_siber_guvenlik"),
        ("2026-07-30", "activeAuthorityGrant", "tib_head_reference", "undet:btk-baskani", "tib_2026_07_30_resolves_btk"),
        ("2026-07-31", "activeAuthorityGrant", "tib_head_reference", "undet:siber-guvenlik-baskani", "tib_2026_07_31_resolves_siber_guvenlik"),
        ("2026-07-31", "activeProvisionalTransfer", "tib_agency_reference", "undet:siber-guvenlik-baskanligi", "tib_2026_07_31_resolves_siber_guvenlik"),
        ("2026-07-30", "explicitHistoricalOrMulga", "tib_agency_reference", "sat:none", "asset_transfer_never_resolves_authority_successor"),
        ("2026-07-31", "explicitHistoricalOrMulga", "tib_head_reference", "sat:none", "asset_transfer_never_resolves_authority_successor"),
    ]
    for i, (dt, ctx, sc, exp, thm) in enumerate(inst_specs, 1):
        bundles.append(
            {
                "schemaVersion": "1.0.0",
                "bundleId": f"TRLAW-INST-{i:03d}",
                "claimKind": "institution_succession",
                "ruleModule": "TrLaw.InstitutionSuccession",
                "ruleTheorem": thm,
                "transitionOrCounterRule": "Dated authority succession (671 KHK m. 22 -> 7590 m. 26 & 27/2-i @ 2026-07-31)",
                "anchors": [inst_anchor],
                "premises": {
                    "entityId": "tib_agency_reference",
                    "asOfDate": dt,
                    "mentionContext": ctx,
                    "queryScope": sc,
                },
                "assertedVerdict": exp,
            }
        )

    return bundles


def verify_offline_provenance(
    bundle: dict[str, Any],
    sources: dict[str, dict[str, Any]],
    audited_theorems: set[tuple[str, str]],
) -> str | None:
    """Stage 1 offline verification: file SHA-256, sourceVersion, verbatim substring membership,
    spanSha256, and verified theorem registry membership."""
    rmod = bundle.get("ruleModule")
    rthm = bundle.get("ruleTheorem")
    if not isinstance(rmod, str) or not isinstance(rthm, str) or (rmod, rthm) not in audited_theorems:
        return "unverified_rule_theorem_reference"
    anchors = bundle.get("anchors")
    if not isinstance(anchors, list) or not anchors:
        return "missing_source_anchors"
    for i, a in enumerate(anchors):
        if not isinstance(a, dict):
            return f"anchor_{i}_not_object"
        sid = a.get("sourceId")
        sver = a.get("sourceVersion")
        ssha = a.get("sourceSha256")
        pref = a.get("provisionRef")
        span = a.get("verbatimSpan")
        sp_sha = a.get("spanSha256")
        if not isinstance(span, str) or not span.strip():
            return f"anchor_{i}_empty_span"
        if sha256_str(span) != sp_sha:
            return f"anchor_{i}_span_sha256_mismatch"
        if sid not in sources:
            return f"anchor_{i}_unknown_source_id"
        src = sources[sid]
        if src["version"] != sver:
            return f"anchor_{i}_source_version_mismatch"
        if src["sha256"] != ssha:
            return f"anchor_{i}_pinned_source_sha256_mismatch"
        if not isinstance(pref, str) or pref not in src["texts"]:
            return f"anchor_{i}_unknown_provision_ref"
        if span not in src["texts"][pref]:
            return f"anchor_{i}_span_not_in_source_text"
    return None


def run_lean_verify_batch(bundles: list[dict[str, Any]]) -> dict[str, Any]:
    proc = subprocess.run(
        [str(TRLAW_BIN), "verify-bundle", "--stdin"],
        input=json.dumps({"batch": bundles}, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(f"Lean verify-bundle failed (rc={proc.returncode}): {proc.stderr[:300]}")
    return json.loads(proc.stdout)


def build_corrupted_bundles(real_bundles: list[dict[str, Any]]) -> list[tuple[str, dict[str, Any]]]:
    """Generate 600 deliberately corrupted bundles balanced evenly across ALL 6 claim kinds
    (10 base bundles per kind * 6 kinds * 10 adversarial corruption families = 600)."""
    by_kind: dict[str, list[dict[str, Any]]] = {}
    for b in real_bundles:
        by_kind.setdefault(b["claimKind"], []).append(b)
    bases: list[dict[str, Any]] = []
    for k in sorted(by_kind.keys()):
        bases.extend(by_kind[k][:10])
    assert len(bases) == 60, f"Expected 60 balanced bases (10 per kind), got {len(bases)}"

    def flip_verdict(v: str) -> str:
        if v == "unchanged":
            return "outcome_changed"
        if v == "outcome_changed":
            return "transitional_protected"
        if v == "transitional_protected":
            return "unchanged"
        if v.startswith("applied:"):
            return "rejected:ambiguous_phrase_match"
        return "sat:FORGED"

    corrupted: list[tuple[str, dict[str, Any]]] = []
    for b in bases:
        # 1. Fabricated verbatimSpan WITH recomputed valid spanSha256 (tests real source-text membership!)
        c1 = copy.deepcopy(b)
        fake_span = "Uydurma kanun metni (kaynakta yer almayan sahte alinti)."
        c1["anchors"][0]["verbatimSpan"] = fake_span
        c1["anchors"][0]["spanSha256"] = sha256_str(fake_span)
        corrupted.append(("fabricated_span_with_valid_digest", c1))

        # 2. Tampered sourceVersion against pinned source ledger
        c2 = copy.deepcopy(b)
        c2["anchors"][0]["sourceVersion"] = "Tampered-Version-1999"
        corrupted.append(("tampered_source_version", c2))

        # 3. Fabricated / unregistered ruleTheorem (rejected by BOTH Lean kernel allowlist and Python audit!)
        c3 = copy.deepcopy(b)
        c3["ruleTheorem"] = "fabricated_nonexistent_theorem"
        corrupted.append(("unregistered_rule_theorem", c3))

        # 4. Unicode NBSP-only verbatimSpan (rejected by Lean kernel Unicode whitespace guard!)
        c4 = copy.deepcopy(b)
        nbsp_span = "\u00a0\u200b\u00a0"
        c4["anchors"][0]["verbatimSpan"] = nbsp_span
        c4["anchors"][0]["spanSha256"] = sha256_str(nbsp_span)
        corrupted.append(("unicode_nbsp_blank_span", c4))

        # 5. Tampered pinned sourceSha256 (wrong 64-hex digest vs pinned source)
        c5 = copy.deepcopy(b)
        orig = c5["anchors"][0]["sourceSha256"]
        c5["anchors"][0]["sourceSha256"] = ("0" if orig[0] != "0" else "1") + orig[1:]
        corrupted.append(("tampered_pinned_source_sha256", c5))

        # 6. Malformed 63-hex sourceSha256 (rejected directly by Lean kernel)
        c6 = copy.deepcopy(b)
        c6["anchors"][0]["sourceSha256"] = c6["anchors"][0]["sourceSha256"][:63]
        corrupted.append(("malformed_63hex_source_sha256", c6))

        # 7. Empty anchors array (rejected directly by Lean kernel)
        c7 = copy.deepcopy(b)
        c7["anchors"] = []
        corrupted.append(("empty_anchors", c7))

        # 8. Swapped/contradicted assertedVerdict (rejected directly by Lean kernel)
        c8 = copy.deepcopy(b)
        c8["assertedVerdict"] = flip_verdict(c8["assertedVerdict"])
        corrupted.append(("swapped_asserted_verdict", c8))

        # 9. Dropped required premise field (rejected directly by Lean kernel)
        c9 = copy.deepcopy(b)
        if b["claimKind"] == "legislative_patch":
            del c9["premises"]["doc"]
        else:
            first_key = next(iter(c9["premises"].keys()))
            del c9["premises"][first_key]
        corrupted.append(("dropped_required_premise", c9))

        # 10. Unknown top-level JSON field (rejected directly by Lean kernel)
        c10 = copy.deepcopy(b)
        c10["rogueUncheckedField"] = True
        corrupted.append(("unknown_top_level_field", c10))

    return corrupted


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict zero-drift CI verification mode.")
    args = parser.parse_args()

    sys.path.insert(0, str(REPO_ROOT / "tools"))
    sources = load_verified_sources()
    audited_theorems = load_audited_theorems()
    real_bundles = build_real_bundles(sources)

    # Verify all 160 real bundles through Stage 1 (offline source membership + theorem check) + Stage 2 (Lean kernel)
    stage1_failures = []
    for b in real_bundles:
        err = verify_offline_provenance(b, sources, audited_theorems)
        if err is not None:
            stage1_failures.append((b["bundleId"], err))
    if stage1_failures:
        print(f"ERROR: Real bundle Stage 1 provenance failures: {stage1_failures[:5]}", file=sys.stderr)
        return 1

    lean_real = run_lean_verify_batch(real_bundles)
    if lean_real.get("verified") != len(real_bundles) or lean_real.get("rejected", 0) != 0:
        bad = [r for r in lean_real.get("results", []) if r.get("status") != "verified"]
        print(f"ERROR: Real bundles failed Lean verification: {bad[:5]}", file=sys.stderr)
        return 1

    # Separated normApplicability x substantiveSatisfaction & recordingDate invariance audit
    temporal_kinds = {
        "tck_temporal_diff",
        "hmk_temporal_diff",
        "infaz_temporal_diff",
        "emeklilik_temporal_diff",
    }
    separated_assert_bundles: list[dict[str, Any]] = []
    separated_corrupt_pairs: list[tuple[str, dict[str, Any]]] = []
    hmk_rec_a: list[dict[str, Any]] = []
    hmk_rec_b: list[dict[str, Any]] = []
    hmk_rec_invalid: list[dict[str, Any]] = []

    sep_by_kind_count: Counter[str] = Counter()
    for b, lres in zip(real_bundles, lean_real["results"]):
        if b["claimKind"] in temporal_kinds:
            sep = lres.get("separatedAssessment")
            if not isinstance(sep, dict) or not sep.get("normApplicability") or not sep.get("substantiveSatisfaction"):
                print(f"ERROR: Missing separatedAssessment on {b['bundleId']}: {lres}", file=sys.stderr)
                return 1
            b_with_sep = copy.deepcopy(b)
            b_with_sep["assertedNormApplicability"] = sep["normApplicability"]
            b_with_sep["assertedSubstantiveSatisfaction"] = sep["substantiveSatisfaction"]
            separated_assert_bundles.append(b_with_sep)

            if sep_by_kind_count[b["claimKind"]] < 5:
                # Corrupt ONLY assertedNormApplicability while keeping assertedVerdict + assertedSubstantiveSatisfaction intact
                c_norm = copy.deepcopy(b_with_sep)
                c_norm["assertedNormApplicability"] = "forged_norm_applicability"
                separated_corrupt_pairs.append(("swapped_norm_applicability_with_valid_substantive", c_norm))
                # Corrupt ONLY assertedSubstantiveSatisfaction while keeping assertedVerdict + assertedNormApplicability intact
                c_subst = copy.deepcopy(b_with_sep)
                c_subst["assertedSubstantiveSatisfaction"] = "forged_substantive_satisfaction"
                separated_corrupt_pairs.append(("swapped_substantive_with_valid_norm_applicability", c_subst))
                sep_by_kind_count[b["claimKind"]] += 1

            if b["claimKind"] == "hmk_temporal_diff":
                ba = copy.deepcopy(b_with_sep)
                ba["premises"]["recordingDate"] = "2026-08-01"
                hmk_rec_a.append(ba)
                bb = copy.deepcopy(b_with_sep)
                bb["premises"]["recordingDate"] = "2027-01-15"
                hmk_rec_b.append(bb)
                bi = copy.deepcopy(b_with_sep)
                bi["premises"]["recordingDate"] = "2026-02-30"
                hmk_rec_invalid.append(bi)

    lean_sep_ok = run_lean_verify_batch(separated_assert_bundles)
    if lean_sep_ok.get("verified") != len(separated_assert_bundles):
        print(f"ERROR: Separated assertion replay failed: {lean_sep_ok}", file=sys.stderr)
        return 1

    lean_sep_corrupt = run_lean_verify_batch([b for _, b in separated_corrupt_pairs])
    sep_corrupt_rejected = sum(
        1
        for r in lean_sep_corrupt["results"]
        if r.get("status") == "rejected" and r.get("errorCode") == "separated_assessment_contradicted"
    )
    if sep_corrupt_rejected != len(separated_corrupt_pairs):
        print(
            f"ERROR: Separated component swap corruptions not cleanly rejected: "
            f"{sep_corrupt_rejected}/{len(separated_corrupt_pairs)}",
            file=sys.stderr,
        )
        return 1

    lean_rec_a = run_lean_verify_batch(hmk_rec_a)
    lean_rec_b = run_lean_verify_batch(hmk_rec_b)
    lean_rec_inv = run_lean_verify_batch(hmk_rec_invalid)
    rec_invariant_matches = 0
    for ra, rb in zip(lean_rec_a["results"], lean_rec_b["results"]):
        if (
            ra.get("status") == "verified"
            and rb.get("status") == "verified"
            and ra.get("derivedVerdict") == rb.get("derivedVerdict")
            and ra.get("separatedAssessment") == rb.get("separatedAssessment")
        ):
            rec_invariant_matches += 1
    rec_invalid_rejected = sum(1 for r in lean_rec_inv["results"] if r.get("status") != "verified")
    if rec_invariant_matches != len(hmk_rec_a) or rec_invalid_rejected != len(hmk_rec_invalid):
        print(
            f"ERROR: HMK recordingDate invariance check failed "
            f"(invariant={rec_invariant_matches}/{len(hmk_rec_a)}, invalid_rejected={rec_invalid_rejected}/{len(hmk_rec_invalid)})",
            file=sys.stderr,
        )
        return 1

    # Verify TCK statutory-regime separation even when outcome is unchanged across 2026-08-17 -> 2026-08-18
    tck_same_outcome_pre = copy.deepcopy(real_bundles[6])
    tck_same_outcome_pre["premises"]["offenseDate"] = "2026-08-17"
    tck_same_outcome_post = copy.deepcopy(real_bundles[6])
    tck_same_outcome_post["premises"]["offenseDate"] = "2026-08-18"
    lean_tck_sep = run_lean_verify_batch([tck_same_outcome_pre, tck_same_outcome_post])
    r_pre, r_post = lean_tck_sep["results"][0], lean_tck_sep["results"][1]
    if not (
        r_pre.get("status") == "verified"
        and r_post.get("status") == "verified"
        and r_pre.get("derivedVerdict") == "unchanged"
        and r_post.get("derivedVerdict") == "unchanged"
        and r_pre.get("separatedAssessment", {}).get("normApplicability") == "v2005_5377:m7_2_blocked=false"
        and r_post.get("separatedAssessment", {}).get("normApplicability") == "v2026_7593:m7_2_blocked=false"
    ):
        print(f"ERROR: TCK normApplicability failed to distinguish statutory version across 7593 cutoff: {lean_tck_sep}", file=sys.stderr)
        return 1

    # Verify Law 7524 Art. 30 (2024-09-01) boundary on emeklilik law2024_gecici95_control (2024-08-31 vs 2024-09-01)
    eyt_base = next(b for b in real_bundles if b["claimKind"] == "emeklilik_temporal_diff")
    eyt_2024_pre = copy.deepcopy(eyt_base)
    eyt_2024_pre["premises"]["transition"] = "law2024_gecici95_control"
    eyt_2024_pre["premises"]["claimDate"] = "2024-08-31"
    eyt_2024_pre["assertedVerdict"] = "unchanged"
    eyt_2024_pre["assertedNormApplicability"] = "law2024_gecici95_control:pre_reform_claim:eyt7438=false:pre7538_tax=false"
    eyt_2024_post = copy.deepcopy(eyt_base)
    eyt_2024_post["premises"]["transition"] = "law2024_gecici95_control"
    eyt_2024_post["premises"]["claimDate"] = "2024-09-01"
    eyt_2024_post["assertedVerdict"] = "unchanged"
    eyt_2024_post["assertedNormApplicability"] = "law2024_gecici95_control:post_reform_claim:eyt7438=false:pre7538_tax=false"
    lean_eyt_2024 = run_lean_verify_batch([eyt_2024_pre, eyt_2024_post])
    e_pre, e_post = lean_eyt_2024["results"][0], lean_eyt_2024["results"][1]
    if not (
        e_pre.get("status") == "verified"
        and e_post.get("status") == "verified"
        and e_pre.get("derivedVerdict") == "unchanged"
        and e_post.get("derivedVerdict") == "unchanged"
        and e_pre.get("separatedAssessment", {}).get("normApplicability") == "law2024_gecici95_control:pre_reform_claim:eyt7438=false:pre7538_tax=false"
        and e_post.get("separatedAssessment", {}).get("normApplicability") == "law2024_gecici95_control:post_reform_claim:eyt7438=false:pre7538_tax=false"
    ):
        print(f"ERROR: Emeklilik Law 7524 (2024-09-01) boundary check failed: {lean_eyt_2024}", file=sys.stderr)
        return 1

    # Verify all 600 corrupted bundles (100% rejection across Stage 1 + Stage 2!)
    corrupted_pairs = build_corrupted_bundles(real_bundles)
    corrupted_bundles = [b for _, b in corrupted_pairs]
    lean_corrupt = run_lean_verify_batch(corrupted_bundles)

    family_totals: Counter[str] = Counter()
    family_rejected: Counter[str] = Counter()
    family_lean_rejected: Counter[str] = Counter()
    family_stage1_rejected: Counter[str] = Counter()
    corrupted_by_kind: Counter[str] = Counter()
    false_accepts: list[str] = []

    for (fam, bundle), lres in zip(corrupted_pairs, lean_corrupt["results"]):
        family_totals[fam] += 1
        corrupted_by_kind[bundle["claimKind"]] += 1
        s1_err = verify_offline_provenance(bundle, sources, audited_theorems)
        lean_ok = lres.get("status") == "verified"
        if s1_err is not None:
            family_stage1_rejected[fam] += 1
        if not lean_ok:
            family_lean_rejected[fam] += 1
        if s1_err is not None or not lean_ok:
            family_rejected[fam] += 1
        else:
            false_accepts.append(f"{fam}:{bundle['bundleId']}")

    if false_accepts:
        print(f"ERROR: Corrupted bundles falsely accepted: {false_accepts[:10]}", file=sys.stderr)
        return 1

    kind_counts = Counter(b["claimKind"] for b in real_bundles)
    report = {
        "schemaVersion": "1.1.0",
        "bundleSchema": "schemas/claim_bundle.schema.json",
        "scopeNote": (
            "Offline proof-carrying legal claim bundles verified in two independent stages: "
            "(1) offline cryptographic file SHA-256, pinned sourceVersion, exact verbatim substring membership "
            "against official FSEK Art. 31 public-domain Turkish statutory/Official Gazette texts "
            "(`benchmarks/statutory_excerpts_fsek31.json`, `benchmarks/legislative_patch_50_rg_laws.json`), "
            "spanSha256, and verified Lean theorem registry membership; and "
            "(2) compiled Lean 4 kernel derivation (`lake exe trlaw verify-bundle --stdin`). "
            "Verbatim span membership certifies textual provenance only, NOT semantic legal support."
        ),
        "summary": {
            "claimKindsCount": len(kind_counts),
            "realBundlesTotal": len(real_bundles),
            "realBundlesVerified": lean_real["verified"],
            "corruptedBundlesTotal": len(corrupted_bundles),
            "corruptedBundlesRejected": sum(family_rejected.values()),
            "corruptionRejectionRate": round(sum(family_rejected.values()) / len(corrupted_bundles), 6),
            "falseAccepts": len(false_accepts),
        },
        "separatedAssessmentAudit": {
            "temporalBundlesWithSeparatedFields": len(separated_assert_bundles),
            "separatedAssertionsVerified": lean_sep_ok["verified"],
            "componentSwapCorruptionsTotal": len(separated_corrupt_pairs),
            "componentSwapCorruptionsRejected": sep_corrupt_rejected,
            "hmkActionKindsCovered": sorted({b["premises"]["actionKind"] for b in real_bundles if b["claimKind"] == "hmk_temporal_diff"}),
            "hmkRecordingDateInvariancePairsTotal": len(hmk_rec_a),
            "hmkRecordingDateInvarianceMatches": rec_invariant_matches,
            "hmkInvalidRecordingDateRejected": rec_invalid_rejected,
            "tckStatutoryVersionDistinguishedWhenOutcomeUnchanged": True,
            "emeklilik2024Law7524BoundaryDistinguished": True,
        },
        "realBundlesByKind": dict(sorted(kind_counts.items())),
        "corruptedBundlesByKind": dict(sorted(corrupted_by_kind.items())),
        "corruptionFamilies": [
            {
                "family": fam,
                "total": family_totals[fam],
                "rejectedTotal": family_rejected[fam],
                "rejectedByStage1CryptoOrText": family_stage1_rejected[fam],
                "rejectedByLeanKernel": family_lean_rejected[fam],
            }
            for fam in sorted(family_totals.keys())
        ],
        "sampleVerifiedBundles": [
            {
                "bundleId": b["bundleId"],
                "claimKind": b["claimKind"],
                "ruleModule": b["ruleModule"],
                "ruleTheorem": b["ruleTheorem"],
                "assertedVerdict": b["assertedVerdict"],
                "anchorSourceId": b["anchors"][0]["sourceId"],
                "anchorProvisionRef": b["anchors"][0]["provisionRef"],
                "anchorSpanSha256": b["anchors"][0]["spanSha256"],
            }
            for b in [
                real_bundles[10],
                real_bundles[42],
                real_bundles[70],
                real_bundles[95],
                real_bundles[120],
                real_bundles[153],
            ]
        ],
    }

    if args.check:
        if not RESULT_PATH.exists():
            print(f"ERROR: Missing {RESULT_PATH}", file=sys.stderr)
            return 1
        committed = json.loads(RESULT_PATH.read_text(encoding="utf-8"))
        if committed != report:
            print("ERROR: Drift detected in results/claim_bundles_eval.json", file=sys.stderr)
            return 1
    else:
        RESULT_PATH.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    print(
        f"OK: Claim bundles verified ({report['summary']['realBundlesVerified']}/{report['summary']['realBundlesTotal']} "
        f"real bundles across {report['summary']['claimKindsCount']} claim kinds; "
        f"{report['summary']['corruptedBundlesRejected']}/{report['summary']['corruptedBundlesTotal']} corrupted bundles rejected "
        f"[{report['summary']['corruptionRejectionRate']*100:.1f}%], 0 false accepts)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

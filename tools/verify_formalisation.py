#!/usr/bin/env python3
"""Strict zero-drift verifier for root `formalisation.json` (STANDARDS.md Section 1).

Checks:
  1. All 8 required STANDARDS.md Section 1 fields (`jurisdiction`, `scope`, `as_of`,
     `sources`, `levels`, `prover`, `results`, `licence`).
  2. Dual license exact match (`{"code": "Apache-2.0", "data": "CC-BY-4.0"}`).
  3. Every `sha256` is strictly 64 lowercase hex digits.
  4. Every `localFile` exists on disk and its SHA-256 matches `sha256` exactly.
  5. All 16 historical Official Gazette / TBMM first-print SHA-256 entries match
     `results/statute_anchors.json["historicalFirstPrint"]["items"]` 16/16.
  6. Every `metrics` entry matches committed `results/*.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
HEX64 = re.compile(r"^[0-9a-f]{64}$")
REQUIRED_KEYS = ("jurisdiction", "scope", "as_of", "sources", "levels", "prover", "results", "licence")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict CI mode.")
    _ = parser.parse_args()

    errors: list[str] = []
    fpath = REPO_ROOT / "formalisation.json"
    if not fpath.exists():
        print("ERROR: formalisation.json missing.", file=sys.stderr)
        return 1

    f = json.loads(fpath.read_text(encoding="utf-8"))
    for k in REQUIRED_KEYS:
        if k not in f:
            errors.append(f"Missing required STANDARDS.md field: {k}")

    if f.get("licence") != {"code": "Apache-2.0", "data": "CC-BY-4.0"}:
        errors.append(f"Unexpected licence: {f.get('licence')}")

    sources = f.get("sources", [])
    if not sources:
        errors.append("sources list is empty")

    source_ids = {s.get("id") for s in sources}
    for req_sid in ("mevzuat_consolidated_anchors", "legislative_patch_50_rg_laws", "statutory_excerpts_fsek31"):
        if req_sid not in source_ids:
            errors.append(f"Missing required local pinned source entry in formalisation.json: {req_sid}")

    for s in sources:
        sid = s.get("id", "<unnamed>")
        sha = s.get("sha256", "")
        if not HEX64.match(sha):
            errors.append(f"Source {sid}: invalid 64-hex sha256 ({sha!r})")
        if "localFile" in s:
            lf = REPO_ROOT / s["localFile"]
            if not lf.exists():
                errors.append(f"Source {sid}: missing localFile {s['localFile']}")
            else:
                got = hashlib.sha256(lf.read_bytes()).hexdigest()
                if got != sha:
                    errors.append(f"Source {sid}: SHA-256 mismatch on {s['localFile']}: expected {sha}, got {got}")

    # Verify all 16 historical RG first-print SHA-256 digests against statute_anchors.json
    sa = json.loads((REPO_ROOT / "results" / "statute_anchors.json").read_text(encoding="utf-8"))
    hist_items = sa["historicalFirstPrint"]["items"]
    expected_rg = {
        f"rg-{it['rgDate'][:4]}-law-{it['law']}": it["archiveFileSha256"]
        for it in hist_items
    }
    actual_rg = {s["id"]: s["sha256"] for s in sources if s.get("id", "").startswith("rg-")}
    if actual_rg != expected_rg:
        for k in sorted(set(expected_rg) | set(actual_rg)):
            if actual_rg.get(k) != expected_rg.get(k):
                errors.append(f"RG hash mismatch for {k}: formalisation={actual_rg.get(k)!r} vs anchors={expected_rg.get(k)!r}")

    # Verify metrics against committed results/*.json
    ax = json.loads((REPO_ROOT / "results" / "axiom_audit.json").read_text(encoding="utf-8"))
    nc = json.loads((REPO_ROOT / "results" / "negative_controls.json").read_text(encoding="utf-8"))
    bp = json.loads((REPO_ROOT / "results" / "blueprint.json").read_text(encoding="utf-8"))
    sm = json.loads((REPO_ROOT / "results" / "summary.json").read_text(encoding="utf-8"))
    tm = json.loads((REPO_ROOT / "results" / "temporal_impact_witnesses.json").read_text(encoding="utf-8"))
    lp = json.loads((REPO_ROOT / "results" / "legislative_patch_eval.json").read_text(encoding="utf-8"))
    cc = json.loads((REPO_ROOT / "results" / "cohort_characterization.json").read_text(encoding="utf-8"))
    cb = json.loads((REPO_ROOT / "results" / "claim_bundles_eval.json").read_text(encoding="utf-8"))
    sd = json.loads((REPO_ROOT / "results" / "secondary_dayanak_audit.json").read_text(encoding="utf-8"))

    expected_metrics = {
        "publicTheorems": ax["totalPublicTheorems"],
        "zeroAxiomTheorems": ax["zeroAxiomTheorems"],
        "negativeControls": nc["totalNegativeControls"],
        "statuteTextChecks": sa["totalAnchors"],
        "historicalRgFirstPrintChecks": sa["historicalFirstPrint"]["verifiedCount"],
        "blueprintNodes": bp["summary"]["totalNodes"],
        "blueprintModules": bp["summary"]["totalLeanModulesMapped"],
        "executableEngines": sm["lean"]["unifiedEngineCount"],
        "reasoningModules": sm["lean"]["reasoningModuleCount"],
        "goldenVectors": sm["lean"]["goldenVectorsCount"],
        "externalLegalCases": sm["lean"]["externalLegalCasesCount"],
        "temporalDiffParityCases": tm["summary"]["parityStressCasesTotal"],
        "legislativePatchRgLaws": lp["summary"]["amendingLawsCount"],
        "legislativePatchClauses": lp["summary"]["totalRgClauses"],
        "legislativePatchExactAppliedClauses": lp["summary"]["exactMatchAppliedClauses"],
        "cohortReformsCharacterized": cc["summary"]["reformsCharacterized"],
        "cohortBoundaryWitnesses": cc["summary"]["boundaryWitnessesLeanMatched"],
        "claimBundlesVerified": cb["summary"]["realBundlesVerified"],
        "claimBundlesCorruptedRejected": cb["summary"]["corruptedBundlesRejected"],
        "secondaryEnablingDayanakEdges": sd["referenceKindPartition"]["enablingDayanakEdges"],
        "secondaryOrdinaryMentionEdges": sd["referenceKindPartition"]["ordinaryMentionEdges"],
        "primaryArticlesEnablingMultiRegulations": sd["multiRegulationFanout"]["articlesEnablingAtLeast2Regulations"],
    }
    if f.get("metrics") != expected_metrics:
        errors.append(f"metrics mismatch:\n  formalisation.json={f.get('metrics')}\n  expected={expected_metrics}")

    if errors:
        print("ERROR: formalisation.json verification failed:", file=sys.stderr)
        for e in errors:
            print("  -", e, file=sys.stderr)
        return 1

    print(
        f"OK: formalisation.json verified ({len(sources)} pinned sources, "
        f"{len(actual_rg)}/{len(expected_rg)} 64-hex RG archive SHA-256 & metrics exact, 0 drift)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

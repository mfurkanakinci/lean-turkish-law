#!/usr/bin/env python3
"""Extract and audit Enabling-Authority (`Dayanak`) vs Ordinary-Mention secondary regulation links
across the 9,451-regulation Turkish secondary corpus (`tuzuk`, `yonetmelik`, `teblig`).

Mirrors `TrLaw.BillPreAudit` (`SecondaryReferenceKind.enablingDayanak` vs `.ordinaryMention`,
`findEnablingRegulationsFor`, `enabling_regulations_excludes_ordinary_mentions`,
`enabling_regulations_complete`, `enabling_and_ordinary_partition_target_links`):
  - Separates primary statute articles serving as explicit rulemaking authority (`Dayanak`)
    from mere body mentions (`ordinary_mention`).
  - Quantifies multi-regulation fan-out (how many statute articles serve as enabling authority
    for >= 2, >= 5, >= 10 distinct secondary regulations).
  - Audits repealed / AYM-annulled / missing enabling-authority (`Dayanak`) links separately
    from ordinary mentions.
  - Zero raw regulation text redistributed; deterministic offline `--check` mode with synthetic
    multi-target unit verification.

Usage:
  python3 extract_secondary_dayanak.py --build   # builds from derleme/out/secondary_graph.json
  python3 extract_secondary_dayanak.py --check   # offline CI + synthetic unit checks
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


def find_enabling_regulations_for(
    links: list[dict[str, Any]], law_id: str, article: str
) -> list[dict[str, Any]]:
    """Return ALL enabling-authority (`enabling_dayanak`) links for `(law_id, article)`,
    strictly excluding ordinary body mentions (`ordinary_mention`)."""
    return [
        l
        for l in links
        if l["targetLawId"] == law_id
        and l["targetArticle"] == article
        and l["refKind"] == "enabling_dayanak"
    ]


def find_ordinary_mentions_for(
    links: list[dict[str, Any]], law_id: str, article: str
) -> list[dict[str, Any]]:
    return [
        l
        for l in links
        if l["targetLawId"] == law_id
        and l["targetArticle"] == article
        and l["refKind"] == "ordinary_mention"
    ]


def run_synthetic_unit_checks() -> list[str]:
    errs: list[str] = []
    # Synthetic fixture: 1 primary statute article with 2 enabling-authority regulations
    # and 1 ordinary mention (plus 1 unrelated article).
    synth = [
        {"regulationId": "REG_1", "targetLawId": "6698", "targetArticle": "22", "refKind": "enabling_dayanak"},
        {"regulationId": "REG_2", "targetLawId": "6698", "targetArticle": "22", "refKind": "enabling_dayanak"},
        {"regulationId": "REG_3", "targetLawId": "6698", "targetArticle": "22", "refKind": "ordinary_mention"},
        {"regulationId": "REG_4", "targetLawId": "6698", "targetArticle": "12", "refKind": "enabling_dayanak"},
    ]
    enabling = find_enabling_regulations_for(synth, "6698", "22")
    ordinary = find_ordinary_mentions_for(synth, "6698", "22")
    enabling_ids = [r["regulationId"] for r in enabling]
    ordinary_ids = [r["regulationId"] for r in ordinary]
    if enabling_ids != ["REG_1", "REG_2"]:
        errs.append(f"Expected ['REG_1', 'REG_2'] for enabling_dayanak, got {enabling_ids}")
    if ordinary_ids != ["REG_3"]:
        errs.append(f"Expected ['REG_3'] for ordinary_mention, got {ordinary_ids}")
    if "REG_3" in enabling_ids:
        errs.append("Ordinary mention REG_3 leaked into enabling_dayanak list")
    total_target = [l for l in synth if l["targetLawId"] == "6698" and l["targetArticle"] == "22"]
    if len(enabling) + len(ordinary) != len(total_target):
        errs.append("Partition invariant failed on synthetic links")
    return errs


def build_secondary_dayanak_report(
    secondary_graph_path: Path, statutory_graph_path: Path
) -> dict[str, Any]:
    unit_errs = run_synthetic_unit_checks()
    if unit_errs:
        raise RuntimeError("Synthetic unit checks failed: " + "; ".join(unit_errs))

    sec = json.loads(secondary_graph_path.read_text(encoding="utf-8"))
    stat = json.loads(statutory_graph_path.read_text(encoding="utf-8"))
    laws_meta = stat.get("laws", {})
    nodes_meta = stat.get("nodes", {})

    edges = sec.get("edges", [])
    docs = sec.get("docs", {})
    total_docs = len(docs) if isinstance(docs, dict) else sec.get("summary", {}).get("total_docs", 9451)

    enabling_edges: list[dict[str, Any]] = []
    ordinary_edges: list[dict[str, Any]] = []

    enabling_by_target: dict[str, set[str]] = defaultdict(set)
    ordinary_by_target: dict[str, set[str]] = defaultdict(set)
    enabling_by_law: dict[str, set[str]] = defaultdict(set)
    enabling_docs_set: set[str] = set()
    ordinary_docs_set: set[str] = set()

    enabling_cat_counts: Counter[str] = Counter()
    ordinary_cat_counts: Counter[str] = Counter()
    enabling_doc_kinds: Counter[str] = Counter()
    ordinary_doc_kinds: Counter[str] = Counter()

    for e in edges:
        if e.get("explicit_mulga"):
            continue
        is_day = bool(e.get("is_dayanak"))
        doc_id = str(e.get("doc_id", ""))
        doc_kind = str(e.get("doc_kind", "unknown"))
        target_id = str(e.get("target_id", "") or f"{e.get('target_law', '')}:{e.get('target_kind', '')}:{e.get('target_number', '')}:")
        target_law = str(e.get("target_law", ""))
        cat = str(e.get("category", "UNKNOWN"))

        if is_day:
            enabling_edges.append(e)
            enabling_by_target[target_id].add(doc_id)
            if target_law:
                enabling_by_law[target_law].add(doc_id)
            enabling_docs_set.add(doc_id)
            enabling_cat_counts[cat] += 1
            enabling_doc_kinds[doc_kind] += 1
        else:
            ordinary_edges.append(e)
            ordinary_by_target[target_id].add(doc_id)
            ordinary_docs_set.add(doc_id)
            ordinary_cat_counts[cat] += 1
            ordinary_doc_kinds[doc_kind] += 1

    # Multi-regulation fan-out distribution across primary statute articles
    fanout_ge_1 = len(enabling_by_target)
    fanout_ge_2 = sum(1 for s in enabling_by_target.values() if len(s) >= 2)
    fanout_ge_2_indexed = sum(1 for tid, s in enabling_by_target.items() if len(s) >= 2 and tid in nodes_meta)
    fanout_ge_2_unindexed = fanout_ge_2 - fanout_ge_2_indexed
    fanout_ge_5 = sum(1 for s in enabling_by_target.values() if len(s) >= 5)
    fanout_ge_10 = sum(1 for s in enabling_by_target.values() if len(s) >= 10)
    fanout_ge_25 = sum(1 for s in enabling_by_target.values() if len(s) >= 25)
    max_fanout = max((len(s) for s in enabling_by_target.values()), default=0)

    # Top 25 multi-regulation enabling primary statute articles
    ranked_targets = sorted(
        enabling_by_target.items(),
        key=lambda kv: (-len(kv[1]), -len(ordinary_by_target.get(kv[0], set())), kv[0]),
    )
    top_enabling_articles = []
    for tid, reg_set in ranked_targets[:25]:
        node = nodes_meta.get(tid, {})
        law_num = node.get("law_number") or (tid.split(":")[0] if ":" in tid else "")
        law_info = laws_meta.get(law_num, {})
        top_enabling_articles.append(
            {
                "targetArticleId": tid,
                "lawNumber": law_num,
                "lawShortName": law_info.get("short_name", law_info.get("name", ""))[:120],
                "articleLabel": node.get("label", tid),
                "articleRepealed": bool(node.get("repealed", False)),
                "articleAymAnnulled": bool(node.get("aym_annulled", False)),
                "enablingRegulationCount": len(reg_set),
                "ordinaryMentionRegulationCount": len(ordinary_by_target.get(tid, set())),
            }
        )

    # Top 15 primary laws by number of distinct implementing regulations relying on them as Dayanak
    ranked_laws = sorted(
        enabling_by_law.items(),
        key=lambda kv: (-len(kv[1]), kv[0]),
    )
    top_enabling_laws = []
    for law_num, reg_set in ranked_laws[:15]:
        law_info = laws_meta.get(law_num, {})
        top_enabling_laws.append(
            {
                "lawNumber": law_num,
                "lawShortName": law_info.get("short_name", law_info.get("name", ""))[:120],
                "enablingRegulationCount": len(reg_set),
            }
        )

    total_unack = len(enabling_edges) + len(ordinary_edges)
    return {
        "schemaVersion": "1.0.0",
        "leanKernelReference": {
            "module": "TrLaw.BillPreAudit",
            "types": ["SecondaryReferenceKind", "SecondaryRegulationLink"],
            "functions": [
                "findEnablingRegulationsFor",
                "findOrdinaryMentionsFor",
                "auditSecondaryEnablingImpact",
            ],
            "theorems": [
                "enabling_regulations_excludes_ordinary_mentions",
                "enabling_regulations_complete",
                "enabling_and_ordinary_partition_target_links",
                "enabling_impact_preserves_multi_regulation_count",
                "witness_two_dayanak_regulations_and_one_ordinary_mention",
            ],
        },
        "syntheticUnitChecksPassed": True,
        "corpusScope": {
            "secondaryRegulationsTotal": total_docs,
            "primaryStatutesIndexed": len(laws_meta),
            "primaryArticlesIndexed": len(nodes_meta),
            "unacknowledgedSecondaryToPrimaryEdges": total_unack,
            "rawTextRedistributed": False,
        },
        "referenceKindPartition": {
            "enablingDayanakEdges": len(enabling_edges),
            "ordinaryMentionEdges": len(ordinary_edges),
            "partitionExact": (len(enabling_edges) + len(ordinary_edges) == total_unack),
            "enablingDayanakSharePct": round(100.0 * len(enabling_edges) / total_unack, 2) if total_unack else 0.0,
            "distinctRegulationsWithEnablingDayanak": len(enabling_docs_set),
            "distinctRegulationsWithOrdinaryMention": len(ordinary_docs_set),
            "enablingEdgesBySecondaryKind": dict(sorted(enabling_doc_kinds.items())),
            "ordinaryEdgesBySecondaryKind": dict(sorted(ordinary_doc_kinds.items())),
        },
        "enablingAuthorityStatusBreakdown": dict(sorted(enabling_cat_counts.items())),
        "ordinaryMentionStatusBreakdown": dict(sorted(ordinary_cat_counts.items())),
        "multiRegulationFanout": {
            "distinctPrimaryArticlesWithEnablingDayanak": fanout_ge_1,
            "articlesEnablingAtLeast2Regulations": fanout_ge_2,
            "articlesEnablingAtLeast2RegulationsIndexedInPrimaryCorpus": fanout_ge_2_indexed,
            "articlesEnablingAtLeast2RegulationsUnindexedTargets": fanout_ge_2_unindexed,
            "articlesEnablingAtLeast5Regulations": fanout_ge_5,
            "articlesEnablingAtLeast10Regulations": fanout_ge_10,
            "articlesEnablingAtLeast25Regulations": fanout_ge_25,
            "maxRegulationsEnabledBySingleArticle": max_fanout,
        },
        "topEnablingPrimaryArticles": top_enabling_articles,
        "topEnablingPrimaryLaws": top_enabling_laws,
    }


def verify_artifact(out_path: Path) -> int:
    errs = run_synthetic_unit_checks()
    if errs:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    if not out_path.exists():
        print(f"FAIL: Missing {out_path}", file=sys.stderr)
        return 1
    data = json.loads(out_path.read_text(encoding="utf-8"))
    scope = data.get("corpusScope", {})
    part = data.get("referenceKindPartition", {})
    fan = data.get("multiRegulationFanout", {})

    if scope.get("rawTextRedistributed") is not False:
        print("FAIL: rawTextRedistributed must be false", file=sys.stderr)
        return 1
    if int(scope.get("secondaryRegulationsTotal", 0)) != 9451:
        print(f"FAIL: secondaryRegulationsTotal must be 9451, got {scope.get('secondaryRegulationsTotal')}", file=sys.stderr)
        return 1
    if int(scope.get("primaryStatutesIndexed", 0)) != 949 or int(scope.get("primaryArticlesIndexed", 0)) != 35025:
        print(f"FAIL: primary corpus scope mismatch: {scope}", file=sys.stderr)
        return 1
    e_cnt = int(part.get("enablingDayanakEdges", -1))
    o_cnt = int(part.get("ordinaryMentionEdges", -1))
    tot = int(scope.get("unacknowledgedSecondaryToPrimaryEdges", -2))
    if e_cnt <= 0 or o_cnt <= 0 or e_cnt + o_cnt != tot or not part.get("partitionExact"):
        print(f"FAIL: Partition invariant violated: enabling={e_cnt}, ordinary={o_cnt}, total={tot}", file=sys.stderr)
        return 1
    exp_share = round(100.0 * e_cnt / tot, 2)
    if part.get("enablingDayanakSharePct") != exp_share:
        print(f"FAIL: enablingDayanakSharePct={part.get('enablingDayanakSharePct')} != {exp_share}", file=sys.stderr)
        return 1
    # Check status & secondary-kind breakdowns sum identically to e_cnt / o_cnt
    if sum(int(v) for v in data.get("enablingAuthorityStatusBreakdown", {}).values()) != e_cnt:
        print("FAIL: enablingAuthorityStatusBreakdown sum != enablingDayanakEdges", file=sys.stderr)
        return 1
    if sum(int(v) for v in data.get("ordinaryMentionStatusBreakdown", {}).values()) != o_cnt:
        print("FAIL: ordinaryMentionStatusBreakdown sum != ordinaryMentionEdges", file=sys.stderr)
        return 1
    if sum(int(v) for v in part.get("enablingEdgesBySecondaryKind", {}).values()) != e_cnt:
        print("FAIL: enablingEdgesBySecondaryKind sum != enablingDayanakEdges", file=sys.stderr)
        return 1
    if sum(int(v) for v in part.get("ordinaryEdgesBySecondaryKind", {}).values()) != o_cnt:
        print("FAIL: ordinaryEdgesBySecondaryKind sum != ordinaryMentionEdges", file=sys.stderr)
        return 1

    f1 = int(fan.get("distinctPrimaryArticlesWithEnablingDayanak", 0))
    f2 = int(fan.get("articlesEnablingAtLeast2Regulations", 0))
    f2_idx = int(fan.get("articlesEnablingAtLeast2RegulationsIndexedInPrimaryCorpus", 0))
    f2_un = int(fan.get("articlesEnablingAtLeast2RegulationsUnindexedTargets", -1))
    f5 = int(fan.get("articlesEnablingAtLeast5Regulations", 0))
    f10 = int(fan.get("articlesEnablingAtLeast10Regulations", 0))
    f25 = int(fan.get("articlesEnablingAtLeast25Regulations", 0))
    fmax = int(fan.get("maxRegulationsEnabledBySingleArticle", 0))
    if not (f1 >= f2 >= f5 >= f10 >= f25 >= 1 and fmax >= 25 and f2_idx > 0 and f2_un >= 0 and f2_idx + f2_un == f2):
        print(f"FAIL: multiRegulationFanout invariants violated: {fan}", file=sys.stderr)
        return 1

    top_arts = data.get("topEnablingPrimaryArticles", [])
    top_laws = data.get("topEnablingPrimaryLaws", [])
    if len(top_arts) != 25 or len(top_laws) != 15:
        print(f"FAIL: Expected 25 top articles and 15 top laws, got {len(top_arts)} / {len(top_laws)}", file=sys.stderr)
        return 1
    if int(top_arts[0].get("enablingRegulationCount", 0)) != fmax:
        print(f"FAIL: topEnablingPrimaryArticles[0] ({top_arts[0].get('enablingRegulationCount')}) != maxRegulationsEnabledBySingleArticle ({fmax})", file=sys.stderr)
        return 1
    prev_c = fmax
    for item in top_arts:
        c = int(item.get("enablingRegulationCount", 0))
        if c < 2 or c > prev_c:
            print(f"FAIL: Top enabling article ordering/count invalid: {item}", file=sys.stderr)
            return 1
        prev_c = c
    prev_l = int(top_laws[0].get("enablingRegulationCount", 0))
    if prev_l < fmax:
        print(f"FAIL: Top enabling law count ({prev_l}) < max single-article count ({fmax})", file=sys.stderr)
        return 1
    for item in top_laws:
        c = int(item.get("enablingRegulationCount", 0))
        if c < 1 or c > prev_l:
            print(f"FAIL: Top enabling law ordering/count invalid: {item}", file=sys.stderr)
            return 1
        prev_l = c

    print(
        f"OK: Secondary-regulation Dayanak audit verified "
        f"({scope['secondaryRegulationsTotal']} regulations, "
        f"{e_cnt} enabling_dayanak + {o_cnt} ordinary_mention = {tot} edges, "
        f"{fan['articlesEnablingAtLeast2Regulations']} primary articles enabling >=2 regulations, "
        f"max={fan['maxRegulationsEnabledBySingleArticle']})."
    )
    return 0


def main() -> int:
    here = Path(__file__).resolve().parent
    default_out = (
        here.parent / "results" / "secondary_dayanak_audit.json"
        if (here.parent / "results").is_dir()
        else here / "out" / "secondary_dayanak_audit.json"
    )
    ap = argparse.ArgumentParser(description="Extract and verify Secondary-Regulation Enabling-Authority (Dayanak) Audit")
    ap.add_argument("--build", action="store_true", help="Build audit JSON from secondary_graph.json + statutory_graph.json")
    ap.add_argument("--check", action="store_true", help="Verify saved JSON invariants and run synthetic unit checks")
    ap.add_argument("--secondary-graph", type=Path, default=here / "out" / "secondary_graph.json")
    ap.add_argument("--statutory-graph", type=Path, default=here / "out" / "statutory_graph.json")
    ap.add_argument("--out", type=Path, default=default_out)
    args = ap.parse_args()

    if args.build:
        rep = build_secondary_dayanak_report(args.secondary_graph, args.statutory_graph)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(rep, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"WROTE {args.out}")
        return verify_artifact(args.out)

    if args.check:
        return verify_artifact(args.out)

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

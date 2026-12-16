#!/usr/bin/env python3
"""
Deterministic + Row-by-Row Canonical-Text Primary Fault Triage & Target-Breakage Age Audit.

Classifies ALL 1,221 active primary flagged citation anomalies (1,082 statutory_graph edges +
139 subclause_audit defects) into mutually exclusive, exhaustive classes:
  - real_current_fault           (active unbridged fault candidates surviving triage)
  - pending_future_aym_cliff     (verified AYM annulment effectiveDate strictly > referenceDate)
  - understandable_exception     (transition bridges, repealing/amending clauses, temporary/historical context)
  - suspected_false_alarm        (parser/layout/table/wrong-target/merged-file/homonym artifacts)

Computes target-breakage age distributions (years elapsed since the target provision's
verified repeal/annulment effective date; NOT claiming unbroken citing-article duration)
strictly on already-in-force pinpointed dates (effectiveDate <= referenceDate), reporting
median, mean, atLeast10Years (>= 10.0y), atLeast20Years (>= 20.0y), max, and Top 15 oldest.

Methodological honesty:
  Combines deterministic rule-based classification with documented row-by-row canonical-text
  audit overrides (`classificationBasis` records `deterministic_rule` vs
  `row_by_row_canonical_audit` on every row). Remaining `real_current_fault` rows are
  automated-audit candidates, NOT jurist-certified legal opinions.

Usage:
  python3 tools/audit_fault_triage.py --build --derleme-out <path-to-derleme-out>
  python3 tools/audit_fault_triage.py --check
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULT_PATH = REPO_ROOT / "results" / "fault_triage_and_age.json"
REF_DATE = dt.date(2026, 12, 16)
REF_DATE_ISO = REF_DATE.isoformat()

# Verified statutory general transition bridges (excluding 1475 general-article blind override:
# 4857 Temp. Art. 1 explicitly redirects 1475 Arts. 16, 17, 26, not Art. 13).
VERIFIED_TRANSITION_BRIDGE_CODES: dict[str, str] = {
    "743": "4722 m. 22 (743 TMK -> 4721 TMK)",
    "765": "5252 m. 3 (765 TCK -> 5237 TCK)",
    "818": "6101 m. 6 (818 BK -> 6098 TBK)",
    "1086": "6100 m. 447/2 (1086 HUMK -> 6100 HMK)",
    "1412": "5320 m. 3 (1412 CMUK -> 5271 CMK)",
    "6762": "6103 m. 8 (6762 eTTK -> 6102 TTK)",
    "1475": "4857 Gecici m. 1 / m. 120 (1475 IsK -> 4857 IsK; explicit redirect for m. 16, 17, 26)",
    "506": "5510 m. 104 (506 SSK -> 5510 SSGSSK)",
    "1479": "5510 m. 104 (1479 Bag-Kur -> 5510 SSGSSK)",
    "2925": "5510 m. 104 (2925 Tarim SSK -> 5510 SSGSSK)",
    "2926": "5510 m. 104 (2926 Tarim Bag-Kur -> 5510 SSGSSK)",
    "5434": "5510 m. 104 / Gecici m. 4 (5434 Emekli Sandigi -> 5510 SSGSSK)",
    "647": "5252 m. 3 / 5275 m. 122 (647 CIK -> 5275 CGTIK)",
    "4077": "6502 m. 86 (4077 TKHK -> 6502 TKHK)",
    "2499": "6362 m. 139 (2499 SPK -> 6362 SPK)",
    "2821": "6356 m. 81 (2821 Sendikalar -> 6356 STISK)",
    "2822": "6356 m. 81 (2822 TISGLK -> 6356 STISK)",
    "3167": "5941 m. 9 (3167 Cek -> 5941 Cek)",
    "4817": "6735 m. 27 (4817 Yabancilar Calisma -> 6735 UIK)",
    "khk-190": "CBK 2 m. 16 (190 s. KHK -> 2 s. CBK)",
    "khk-217": "CBK 1 / 703 s. KHK (217 s. KHK -> CBK)",
    "khk-178": "CBK 1 / 703 s. KHK (178 s. KHK -> Hazine ve Maliye)",
}

M_FEE_RE = re.compile(r"^M\s+\d+$")
AY_FALSE_RE = re.compile(r"^ay\s+\d+$", re.I)
TABLE_NOISE_RE = re.compile(r"\d{1,2}/\d{1,2}/\d{4}\s+\d{3,4}\s+\d+")
OTHER_NUMBERED_LAW_IN_RAW_RE = re.compile(r"\b(\d{3,4})\s+sayılı\b", re.I)
RANGE_EXPANSION_RE = re.compile(r"\b\d+\s+(?:il[aâ]|-)\s+\d+", re.I)

REPEAL_HEADER_RE = re.compile(
    r"yürürlükten\s+kaldırılan\s+hükümler|kaldırılan\s+hükümler|değiştirilen\s+hükümler|"
    r"yürürlükten\s+kaldırılan\s+kanun",
    re.I,
)
REPEAL_SNIPPET_RE = re.compile(
    r"yürürlükten\s+kaldırılmıştır|mülga\s+edilmiştir|lağvedilmiştir|"
    r"kanun(?:un|ların)?[^\.\n]{0,80}kaldırılmıştır|aşağıdaki\s+şekilde\s+değiştirilmiştir",
    re.I,
)
# Strictly historical/prior-regime phrases (intentionally EXCLUDES active 'hükümleri saklıdır')
HISTORICAL_SNIPPET_RE = re.compile(
    r"yürürlüğe\s+girdiği\s+tarihten\s+önce|yürürlük\s+tarihinden\s+önce|"
    r"yayımlandığı\s+tarihte\s+görevde\s+bulunan|1970\s+mali\s+yılı|"
    r"önceki\s+(?:kanun|mevzuat|hükümler)|"
    r"yürürlükten\s+kaldırılan|mülga\s+\d+|mülga\s+(?:türk|borçlar|hukuk|ceza|ticaret)",
    re.I,
)
NAMED_CODE_TO_LAWNO: list[tuple[re.Pattern[str], set[str]]] = [
    (re.compile(r"Türk\s+Ticaret\s+Kanun", re.I), {"6102", "6762"}),
    (re.compile(r"Türk\s+Ceza\s+Kanun", re.I), {"5237", "765"}),
    (re.compile(r"Türk\s+Medeni\s+Kanun", re.I), {"4721", "743"}),
    (re.compile(r"Türk\s+Borçlar\s+Kanun|Borçlar\s+Kanun", re.I), {"6098", "818"}),
    (re.compile(r"Vergi\s+Usul\s+Kanun", re.I), {"213"}),
    (re.compile(r"Gelir\s+Vergisi\s+Kanun", re.I), {"193"}),
    (re.compile(r"İcra\s+ve\s+İflas\s+Kanun", re.I), {"2004"}),
    (re.compile(r"İdari\s+Yargılama\s+Usulü\s+Kanun", re.I), {"2577"}),
    (re.compile(r"Ceza\s+Muhakemesi\s+Kanun", re.I), {"5271", "1412"}),
    (re.compile(r"Hukuk\s+(?:Muhakemeleri|Usulü)\s+Kanun", re.I), {"6100", "1086"}),
    (re.compile(r"Devlet\s+Memurları\s+Kanun", re.I), {"657"}),
    (re.compile(r"İş\s+Kanun", re.I), {"4857", "1475"}),
    (re.compile(r"Kamulaştırma\s+Kanun", re.I), {"2942"}),
]

VALID_CLASSES = {
    "real_current_fault",
    "pending_future_aym_cliff",
    "understandable_exception",
    "suspected_false_alarm",
}
VALID_BASES = {"deterministic_rule", "row_by_row_canonical_audit"}


def _expand_ids(specs: list[int | tuple[int, int]]) -> list[str]:
    out: list[str] = []
    for item in specs:
        if isinstance(item, tuple):
            for n in range(item[0], item[1] + 1):
                out.append(f"TR-TRIAGE-{n:04d}")
        else:
            out.append(f"TR-TRIAGE-{item:04d}")
    return out


# Explicit row-by-row canonical-text audit determinations verified against source statute files.
# Each entry maps a stable deterministic rowId (sorted by origin, sourceId, targetId, rawMatch)
# to (triageClass, triageSubReason, auditNote).
def build_audited_row_overrides() -> dict[str, tuple[str, str]]:
    ov: dict[str, tuple[str, str]] = {}

    def register(specs: list[int | tuple[int, int]], cls: str, sub: str) -> None:
        for rid in _expand_ids(specs):
            ov[rid] = (cls, sub)

    # 1. False alarms verified in canonical source text:
    # 1a. Heading, tariff/repeal table, cadastre code, or law-number misparsed as article
    register(
        [200, 211, 327, 407, 458, 763, 764, 817, 861, 869, 870, 922, 951, 980, 986],
        "suspected_false_alarm",
        "heading_table_or_code_misparse",
    )
    # 1b. Wrong target law or wrong preceding-article antecedent attribution
    register(
        [
            (64, 65), 222, (292, 294), 296, 423, (492, 493), (501, 505), 516, 530, 536,
            (747, 748), (752, 757), (768, 770), 835, 843, 859, (890, 891), 904, 908,
            912, 923, 925, 930, (932, 934),
            (1093, 1095), (1123, 1124), 1127, (1134, 1137), (1139, 1143), (1149, 1155),
            1157, (1159, 1160), 1162, 1170, (1172, 1173), (1180, 1183), (1189, 1198),
            (1212, 1215),
        ],
        "suspected_false_alarm",
        "wrong_target_law_or_antecedent_attribution",
    )
    # 1c. Target article/subclause actually exists in canonical text (merged file / formatting artifact)
    register(
        [
            375, 410, (862, 863), 907,
            (1087, 1088), 1091, (1118, 1119), 1146, 1156, 1161, (1163, 1169), 1178,
        ],
        "suspected_false_alarm",
        "target_exists_in_canonical_text_parser_artifact",
    )
    # 1d. Homonymous historical law number collision (old 3392 / 1954 Petrol Law 6326 vs current 3392 / 6326)
    register(
        [290, 738],
        "suspected_false_alarm",
        "homonymous_law_number_collision",
    )
    # 1e. Amendment / annulment footnote or date table extracted by subclause parser
    register(
        [1147, (1199, 1202), (1204, 1209), 1211],
        "suspected_false_alarm",
        "amendment_or_annulment_note_table_noise",
    )
    # 1f. Partial AYM annulment targets a different paragraph/bent than the cited paragraph (HMK m. 369 -> 362/2 vs 362/1-a)
    register(
        [819],
        "suspected_false_alarm",
        "partial_aym_annulment_different_paragraph_scope",
    )

    # 2. Understandable exceptions verified in canonical source text:
    # 2a. Repealing, amending, or text-incorporation clauses whose verb sits outside the short snippet
    register(
        [
            242, 246, 269, (343, 345), 373, 411, (412, 413), 428, (460, 462), 482,
            491, 630, 860, 911, 979, (1001, 1003), 1022, 1024,
        ],
        "understandable_exception",
        "repealing_or_amending_clause_in_body",
    )
    # 2b. Historical initial-application or transitional provisions verified in full article text
    register(
        [126, (874, 876), 886, 909, (947, 949)],
        "understandable_exception",
        "explicit_historical_or_prior_regime_context",
    )

    # 3. Reverse-direction restorations to real_current_fault verified in canonical text:
    # 0919: 7075 Gecici m. 4 citing Pasaport Kanunu ek m. 7 (annulled by AYM in 2022, active substantive ref)
    register(
        [919],
        "real_current_fault",
        "active_unbridged_aym_annulled_target_in_active_gecici",
    )

    return ov


AUDITED_ROW_OVERRIDES = build_audited_row_overrides()


def norm_raw_match(s: str | None) -> str:
    txt = (s or "").strip().lower()
    for a, b in [("â", "a"), ("î", "i"), ("û", "u")]:
        txt = txt.replace(a, b)
    return re.sub(r"\s+", " ", txt)


def parse_iso_date(s: str | None) -> dt.date | None:
    if not s or not isinstance(s, str):
        return None
    m = re.fullmatch(r"(\d{4})-(\d{2})-(\d{2})", s.strip())
    if not m:
        return None
    try:
        return dt.date(int(m.group(1)), int(m.group(2)), int(m.group(3)))
    except ValueError:
        return None


def compute_years_since_target_breakage(eff_iso: str | None, ref: dt.date = REF_DATE) -> float | None:
    d = parse_iso_date(eff_iso)
    if d is None or d > ref:
        return None
    return round((ref - d).days / 365.2425, 2)


def is_wrong_named_code_self_fallback(source_law: str, target_law: str, snippet: str) -> bool:
    if source_law != target_law:
        return False
    for pat, allowed_laws in NAMED_CODE_TO_LAWNO:
        if pat.search(snippet) and source_law not in allowed_laws:
            return True
    return False


def is_cross_law_span_bleed(target_law: str, raw: str) -> bool:
    laws = OTHER_NUMBERED_LAW_IN_RAW_RE.findall(raw)
    if len(laws) >= 2 and laws[-1] != target_law:
        return True
    return False


def source_matches_breaking_act(source_id: str, breaking_act: str | None) -> bool:
    if not breaking_act:
        return False
    parts = source_id.split(":")
    if len(parts) < 3:
        return False
    src_law, src_kind, src_num = parts[0], parts[1], parts[2]
    if src_kind != "madde" or not src_num:
        return False
    m = re.search(r"\b(\d+)\s+sayılı\s+Kanun\s+m\.\s*(\d+)\b", breaking_act, re.I)
    if m and m.group(1) == src_law and m.group(2) == src_num:
        return True
    return False


def resolve_effective_date(
    trace: dict[str, Any] | None,
    target_node: dict[str, Any] | None,
    category: str,
) -> tuple[str | None, str | None]:
    """Return (effectiveDate, breakingAct), falling back to target_node.aym_pending_rows
    only when trace has no resolved effectiveDate on an AYM_CLIFF edge."""
    eff = (trace or {}).get("effectiveDate")
    act = (trace or {}).get("breakingAct")
    if eff is not None:
        return eff, act
    if category == "AYM_CLIFF" and target_node:
        rows = target_node.get("aym_pending_rows") or []
        dates = sorted({r.get("effective_date") for r in rows if parse_iso_date(r.get("effective_date"))})
        if len(dates) == 1:
            dec = rows[0].get("decision") or {}
            esas = dec.get("esas_no")
            karar = dec.get("karar_no")
            act_str = f"AYM E.{esas},K.{karar}" if (esas and karar) else act
            return dates[0], act_str
    return None, act


def classify_graph_edge(
    edge: dict[str, Any],
    eff_date: str | None,
    breaking_act: str | None,
    article_header: str,
) -> tuple[str, str]:
    """Deterministic, mutually exclusive 4-bucket classifier for a primary graph anomaly."""
    cat = edge["category"]
    raw = (edge.get("raw") or "").strip()
    snippet = edge.get("snippet") or ""
    source_id = edge["source_id"]
    source_law = str(edge.get("source_law") or "")
    target_law = str(edge.get("target_law") or "")
    target_num = str(edge.get("target_number") or "")
    source_kind = edge.get("source_kind") or ""

    # 1. Suspected false alarms (parser / layout / wrong-law self-fallback artifacts)
    if M_FEE_RE.match(raw) or AY_FALSE_RE.match(raw):
        return ("suspected_false_alarm", "tariff_or_abbreviation_misparse")
    if TABLE_NOISE_RE.search(snippet):
        return ("suspected_false_alarm", "consolidation_table_noise")
    if is_cross_law_span_bleed(target_law, raw):
        return ("suspected_false_alarm", "cross_law_conjunction_span_bleed")
    if cat == "BROKEN_MISSING_ARTICLE" and is_wrong_named_code_self_fallback(source_law, target_law, snippet):
        return ("suspected_false_alarm", "wrong_target_named_code_self_fallback")

    # 2. Pending future AYM annulment cliffs: STRICTLY effectiveDate > REF_DATE
    eff_d = parse_iso_date(eff_date)
    if eff_d is not None and eff_d > REF_DATE:
        return ("pending_future_aym_cliff", "aym_deferred_annulment_not_yet_in_force")

    # 3. Understandable exceptions
    if source_matches_breaking_act(source_id, breaking_act) or REPEAL_HEADER_RE.search(article_header) or REPEAL_SNIPPET_RE.search(snippet):
        return ("understandable_exception", "repealing_or_amending_clause_in_body")
    if target_law in VERIFIED_TRANSITION_BRIDGE_CODES and cat in ("STALE_SUPERSEDED_LAW", "BROKEN_MISSING_ARTICLE", "BROKEN_REPEALED_TARGET"):
        if target_law == "1475":
            # 4857 Temp. Art. 1 explicitly redirects 1475 Arts. 16, 17, 26 (not Art. 13)
            if cat == "STALE_SUPERSEDED_LAW" or target_num in {"16", "17", "26"}:
                return ("understandable_exception", "general_transition_bridge_redirected")
        elif cat == "STALE_SUPERSEDED_LAW" or target_law in {"506", "1479", "2925", "2926", "5434"}:
            return ("understandable_exception", "general_transition_bridge_redirected")
    if source_kind in ("gecici", "ek-gecici"):
        return ("understandable_exception", "temporary_or_transitional_provision")
    if HISTORICAL_SNIPPET_RE.search(snippet):
        return ("understandable_exception", "explicit_historical_or_prior_regime_context")

    # 4. Active unbridged fault candidate
    return ("real_current_fault", f"active_unbridged_{cat.lower()}")


def classify_subclause_defect(
    item: dict[str, Any],
    eff_date: str | None,
    breaking_act: str | None,
    article_header: str,
) -> tuple[str, str]:
    """Deterministic classifier for the 139 subclause/fikra defects."""
    source_id = item["sourceId"]
    parts = source_id.split(":")
    source_kind = parts[1] if len(parts) > 1 else ""
    defect_kind = item.get("defectKind") or ""
    raw = (item.get("rawMatch") or "").strip()

    eff_d = parse_iso_date(eff_date)
    if eff_d is not None and eff_d > REF_DATE:
        return ("pending_future_aym_cliff", "aym_deferred_annulment_not_yet_in_force")
    if source_matches_breaking_act(source_id, breaking_act) or REPEAL_HEADER_RE.search(article_header):
        return ("understandable_exception", "repealing_or_amending_clause_in_body")
    if source_kind in ("gecici", "ek-gecici"):
        return ("understandable_exception", "temporary_or_transitional_provision")
    if HISTORICAL_SNIPPET_RE.search(raw):
        return ("understandable_exception", "explicit_historical_or_prior_regime_context")
    return ("real_current_fault", f"active_unbridged_subclause_{defect_kind}")


def summarize_ages(rows: list[dict[str, Any]]) -> dict[str, Any]:
    ages = [r["yearsSinceTargetBreakage"] for r in rows if r.get("yearsSinceTargetBreakage") is not None]
    if not ages:
        return {
            "countWithPastPinpointedDate": 0,
            "medianYears": None,
            "meanYears": None,
            "atLeast10Years": 0,
            "atLeast20Years": 0,
            "maxYears": None,
        }
    return {
        "countWithPastPinpointedDate": len(ages),
        "medianYears": round(float(statistics.median(ages)), 2),
        "meanYears": round(sum(ages) / len(ages), 2),
        "atLeast10Years": sum(1 for a in ages if a >= 10.0),
        "atLeast20Years": sum(1 for a in ages if a >= 20.0),
        "maxYears": round(max(ages), 2),
    }


def compute_oldest_top15(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
    real_rows = [r for r in rows if r["triageClass"] == "real_current_fault" and r.get("yearsSinceTargetBreakage") is not None]
    oldest = sorted(
        real_rows,
        key=lambda r: (-r["yearsSinceTargetBreakage"], r["sourceId"], r["targetId"], r["rowId"]),
    )[:15]
    return [
        {
            "rowId": r["rowId"],
            "sourceId": r["sourceId"],
            "targetId": r["targetId"],
            "category": r["category"],
            "breakingAct": r["breakingAct"],
            "effectiveDate": r["effectiveDate"],
            "yearsSinceTargetBreakage": r["yearsSinceTargetBreakage"],
            "rangeExpansion": r["rangeExpansion"],
            "rawMatch": r["rawMatch"],
        }
        for r in oldest
    ]


def read_article_header(path_str: str | None) -> str:
    if not path_str:
        return ""
    p = Path(path_str)
    if not p.is_file():
        return ""
    try:
        lines = p.read_text(encoding="utf-8", errors="ignore").splitlines()[:18]
        return " ".join(lines)
    except OSError:
        return ""


def build_report(derleme_out: Path) -> dict[str, Any]:
    graph_path = derleme_out / "statutory_graph.json"
    cbo_path = derleme_out / "citation_breakage_origins.json"
    sub_path = derleme_out / "subclause_full_defects.json"

    for p in (graph_path, cbo_path, sub_path):
        if not p.is_file():
            raise FileNotFoundError(f"Missing required build input: {p}")

    g = json.loads(graph_path.read_text(encoding="utf-8"))
    cbo = json.loads(cbo_path.read_text(encoding="utf-8"))
    sub = json.loads(sub_path.read_text(encoding="utf-8"))

    nodes = {n["id"]: n for n in g["nodes"]} if isinstance(g["nodes"], list) else g["nodes"]

    # Normalized trace keys:
    # - Graph traces keyed by (sourceId, targetArticleId, norm_raw_match(rawMatch))
    # - Subclause traces keyed by (sourceId, targetArticleId, fikra, bent, norm_raw_match(rawMatch))
    trace_graph: dict[tuple[str, str, str], dict[str, Any]] = {}
    trace_sub: dict[tuple[str, str, str, str, str], dict[str, Any]] = {}
    for t in cbo["traces"]:
        nraw = norm_raw_match(t.get("rawMatch"))
        if t["defectOrigin"] == "statutory_graph":
            trace_graph[(t["sourceId"], t.get("targetArticleId") or "", nraw)] = t
        else:
            k_sub = (
                t["sourceId"],
                t.get("targetArticleId") or "",
                str(t.get("fikra") or ""),
                str(t.get("bent") or ""),
                nraw,
            )
            trace_sub[k_sub] = t

    broken_cats = {
        "BROKEN_REPEALED_TARGET",
        "BROKEN_MISSING_ARTICLE",
        "STALE_SUPERSEDED_LAW",
        "AYM_CLIFF",
        "BROKEN_PARAGRAPH",
    }
    active_edges = [
        e for e in g["edges"]
        if e.get("source_active")
        and not e.get("source_amending")
        and not e.get("source_boilerplate")
        and not e.get("explicit_mulga")
        and e["category"] in broken_cats
    ]

    header_cache: dict[str, str] = {}

    def get_header(src_id: str) -> str:
        if src_id not in header_cache:
            nd = nodes.get(src_id, {})
            header_cache[src_id] = read_article_header(nd.get("path"))
        return header_cache[src_id]

    rows: list[dict[str, Any]] = []
    idx = 0

    for e in sorted(active_edges, key=lambda x: (x["source_id"], x.get("target_id") or "", x.get("raw") or "")):
        idx += 1
        row_id = f"TR-TRIAGE-{idx:04d}"
        src_id = e["source_id"]
        tgt_id = e.get("target_id") or f"{e.get('target_law') or ''}:law"
        raw = (e.get("raw") or "").strip()
        tr = trace_graph.get((src_id, tgt_id, norm_raw_match(raw)))
        eff, act = resolve_effective_date(tr, nodes.get(tgt_id), e["category"])
        tcls, sub_r = classify_graph_edge(e, eff, act, get_header(src_id))
        basis = "deterministic_rule"
        if row_id in AUDITED_ROW_OVERRIDES:
            tcls, sub_r = AUDITED_ROW_OVERRIDES[row_id]
            basis = "row_by_row_canonical_audit"
        age = compute_years_since_target_breakage(eff)
        rows.append({
            "rowId": row_id,
            "origin": "statutory_graph",
            "category": e["category"],
            "sourceId": src_id,
            "sourceKind": e.get("source_kind") or "",
            "targetId": tgt_id,
            "rawMatch": raw[:120],
            "rangeExpansion": bool(RANGE_EXPANSION_RE.search(raw)),
            "triageClass": tcls,
            "triageSubReason": sub_r,
            "classificationBasis": basis,
            "traceStatus": (tr or {}).get("traceStatus"),
            "breakingAct": act,
            "effectiveDate": eff,
            "yearsSinceTargetBreakage": age,
        })

    sub_items = sub.get("defects", []) if isinstance(sub, dict) else sub
    for item in sorted(sub_items, key=lambda x: (x["sourceId"], x.get("targetArticleId") or "", x.get("rawMatch") or "", str(x.get("fikra") or ""), str(x.get("bent") or ""))):
        idx += 1
        row_id = f"TR-TRIAGE-{idx:04d}"
        src_id = item["sourceId"]
        tgt_id = item.get("targetArticleId") or ""
        raw = (item.get("rawMatch") or "").strip()
        k_sub = (src_id, tgt_id, str(item.get("fikra") or ""), str(item.get("bent") or ""), norm_raw_match(raw))
        tr = trace_sub.get(k_sub)
        eff = (tr or {}).get("effectiveDate")
        act = (tr or {}).get("breakingAct")
        tcls, sub_r = classify_subclause_defect(item, eff, act, get_header(src_id))
        basis = "deterministic_rule"
        if row_id in AUDITED_ROW_OVERRIDES:
            tcls, sub_r = AUDITED_ROW_OVERRIDES[row_id]
            basis = "row_by_row_canonical_audit"
        age = compute_years_since_target_breakage(eff)
        parts = src_id.split(":")
        rows.append({
            "rowId": row_id,
            "origin": "subclause_audit",
            "category": f"SUBCLAUSE:{item.get('defectKind') or 'unknown'}",
            "sourceId": src_id,
            "sourceKind": parts[1] if len(parts) > 1 else "",
            "targetId": tgt_id,
            "fikra": item.get("fikra"),
            "bent": item.get("bent"),
            "rawMatch": raw[:120],
            "rangeExpansion": bool(RANGE_EXPANSION_RE.search(raw)),
            "triageClass": tcls,
            "triageSubReason": sub_r,
            "classificationBasis": basis,
            "traceStatus": (tr or {}).get("traceStatus"),
            "breakingAct": act,
            "effectiveDate": eff,
            "yearsSinceTargetBreakage": age,
        })

    by_class = dict(sorted(Counter(r["triageClass"] for r in rows).items()))
    by_basis = dict(sorted(Counter(r["classificationBasis"] for r in rows).items()))
    by_subreason = dict(sorted(Counter(r["triageSubReason"] for r in rows).items(), key=lambda kv: (-kv[1], kv[0])))
    by_origin = dict(sorted(Counter(r["origin"] for r in rows).items()))
    by_category_and_class: dict[str, dict[str, int]] = {}
    for r in rows:
        by_category_and_class.setdefault(r["category"], {})
        by_category_and_class[r["category"]][r["triageClass"]] = by_category_and_class[r["category"]].get(r["triageClass"], 0) + 1
    by_category_and_class = {k: dict(sorted(v.items())) for k, v in sorted(by_category_and_class.items())}

    real_rows = [r for r in rows if r["triageClass"] == "real_current_fault"]
    range_expanded_real = sum(1 for r in real_rows if r["rangeExpansion"])

    return {
        "schemaVersion": "2.0.0",
        "generatedDate": REF_DATE_ISO,
        "referenceDateForAge": REF_DATE_ISO,
        "ageMetricScopeNote": (
            "`yearsSinceTargetBreakage` measures years elapsed since the target provision's "
            "verified repeal/annulment effective date as of 2026-12-16. It does not prove "
            "uninterrupted defect duration when the citing article was amended more recently."
        ),
        "methodology": (
            "Two-layer transparent triage across all 1,221 active primary flagged anomalies "
            "(1,082 statutory_graph edges + 139 subclause_audit defects): deterministic rules "
            "plus row-by-row canonical-text audit overrides recorded explicitly via "
            "`classificationBasis`. Remaining `real_current_fault` rows are surviving "
            "automated-audit candidates (including range-expansion edges flagged by "
            "`rangeExpansion`), NOT jurist-certified legal defects."
        ),
        "summary": {
            "totalActivePrimaryFlagged": len(rows),
            "byOrigin": by_origin,
            "byTriageClass": by_class,
            "byTriageClassRates": {
                k: round(v / len(rows), 4) for k, v in by_class.items()
            },
            "byClassificationBasis": by_basis,
            "byTriageSubReason": by_subreason,
            "byCategoryAndClass": by_category_and_class,
            "realCurrentFaultRangeExpansionCount": range_expanded_real,
            "ageDistributionAllPastPinpointed": summarize_ages(rows),
            "ageDistributionRealCurrentFaults": summarize_ages(real_rows),
            "oldestRealCurrentFaultsTop15": compute_oldest_top15(rows),
        },
        "rows": rows,
    }


def run_synthetic_unit_tests() -> None:
    # 1. Circumflex normalization for trace join ('ilâ' vs 'ila')
    assert norm_raw_match("1389 ilâ 1397 nci maddesi") == norm_raw_match("1389  ila  1397 nci maddesi")

    # 2. Tariff fee false alarm
    c1, s1 = classify_graph_edge(
        {"category": "BROKEN_MISSING_ARTICLE", "raw": "M 631",
         "snippet": "Her kilometre icin M 631,00--TL.", "source_id": "6083:madde:12:",
         "source_law": "6083", "target_law": "6083", "source_kind": "madde"},
        None, None, "",
    )
    assert (c1, s1) == ("suspected_false_alarm", "tariff_or_abbreviation_misparse"), (c1, s1)

    # 3. Named-code self-fallback false alarm
    c2, s2 = classify_graph_edge(
        {"category": "BROKEN_MISSING_ARTICLE", "raw": "1389 ilâ 1397 nci maddesi",
         "snippet": "Türk Ticaret Kanununun 1389 ilâ 1397 nci maddesi hükümlerine tâbidir.",
         "source_id": "2004:madde:144:a", "source_law": "2004", "target_law": "2004", "source_kind": "madde"},
        None, None, "",
    )
    assert (c2, s2) == ("suspected_false_alarm", "wrong_target_named_code_self_fallback"), (c2, s2)

    # 4. Cross-law conjunction span bleed false alarm
    c2b, s2b = classify_graph_edge(
        {"category": "BROKEN_REPEALED_TARGET",
         "raw": "2464 sayılı Belediye Gelirleri Kanununun 81 inci maddesi ile 4054 sayılı Kanunun 7, 10 ve 11",
         "snippet": "2464 sayılı Kanunun 81 inci maddesi ile 4054 sayılı Kanunun 7, 10 ve 11 inci maddeleri",
         "source_id": "5230:madde:4:", "source_law": "5230", "target_law": "2464", "source_kind": "madde"},
        None, None, "",
    )
    assert (c2b, s2b) == ("suspected_false_alarm", "cross_law_conjunction_span_bleed"), (c2b, s2b)

    # 5. Pending future AYM cliff requires STRICT effectiveDate > REF_DATE (never stale tag on past date!)
    assert compute_years_since_target_breakage("2027-04-06") is None
    c3_fut, _ = classify_graph_edge(
        {"category": "AYM_CLIFF", "sub_reason": "target_aym_pending", "raw": "148 inci madde",
         "snippet": "148 inci madde geregince", "source_id": "1512:madde:189:",
         "source_law": "1512", "target_law": "1512", "source_kind": "madde"},
        "2027-04-06", "AYM E.2026/86", "",
    )
    assert c3_fut == "pending_future_aym_cliff"
    c3_past, _ = classify_graph_edge(
        {"category": "AYM_CLIFF", "sub_reason": "target_aym_pending", "raw": "216 nci madde",
         "snippet": "216 nci madde geregince", "source_id": "4458:madde:217:",
         "source_law": "4458", "target_law": "4458", "source_kind": "madde"},
        "2026-09-30", "AYM E.2023/165", "",
    )
    assert c3_past == "real_current_fault", f"Past AYM date must not stay pending_future_aym_cliff: {c3_past}"

    # 6. Repealing clause including archaic 'lağvedilmiştir'
    c4, s4 = classify_graph_edge(
        {"category": "STALE_SUPERSEDED_LAW", "raw": "555 sayili kanun",
         "snippet": "555 sayılı Kanun lağvedilmiştir.",
         "source_id": "9999:madde:1:", "source_law": "9999", "target_law": "555", "source_kind": "madde"},
        None, None, "",
    )
    assert (c4, s4) == ("understandable_exception", "repealing_or_amending_clause_in_body"), (c4, s4)

    # 7. 1475 Art. 13 NOT blindly excused by 4857 Temp. Art. 1 (only Arts. 16, 17, 26 are redirected)
    c5a, _ = classify_graph_edge(
        {"category": "BROKEN_MISSING_ARTICLE", "raw": "13 üncü maddesinde",
         "snippet": "13 üncü maddesinde sözü geçen tazminat", "source_id": "1475:madde:14:",
         "source_law": "1475", "target_law": "1475", "target_number": "13", "source_kind": "madde"},
        None, None, "",
    )
    c5b, _ = classify_graph_edge(
        {"category": "BROKEN_MISSING_ARTICLE", "raw": "26 ncı maddenin",
         "snippet": "26 ncı maddenin birinci fıkrasında", "source_id": "1475:madde:14:",
         "source_law": "1475", "target_law": "1475", "target_number": "26", "source_kind": "madde"},
        None, None, "",
    )
    assert c5a == "real_current_fault" and c5b == "understandable_exception"

    # 8. Active 'hükümleri saklıdır' NOT treated as historical exception
    c6, _ = classify_graph_edge(
        {"category": "BROKEN_REPEALED_TARGET", "raw": "514 ila 528 inci maddeleri",
         "snippet": "514 ila 528 inci maddeleri hükümleri saklıdır.",
         "source_id": "6102:madde:88:", "source_law": "6102", "target_law": "6102", "source_kind": "madde"},
        "2012-07-01", "6335 sayılı Kanun", "",
    )
    assert c6 == "real_current_fault"


def check_report(path: Path) -> int:
    run_synthetic_unit_tests()
    if not path.is_file():
        print(f"FAIL: Missing {path}", file=sys.stderr)
        return 1
    raw_txt = path.read_text(encoding="utf-8")
    if re.search(r"(?:/home/[a-z0-9_-]+/|/mnt/[a-z0-9_-]+/|/Users/[A-Za-z0-9_-]+/)", raw_txt):
        print("FAIL: Local filesystem path leaked into fault_triage_and_age.json", file=sys.stderr)
        return 1

    rep = json.loads(raw_txt)
    s = rep["summary"]
    rows = rep["rows"]
    ref = parse_iso_date(rep["referenceDateForAge"])
    assert ref is not None, "Invalid referenceDateForAge"

    assert len(rows) == s["totalActivePrimaryFlagged"] == 1221, f"Expected 1221 rows, got {len(rows)}"
    seen_ids: set[str] = set()
    for r in rows:
        assert r["rowId"] not in seen_ids, f"Duplicate rowId {r['rowId']}"
        seen_ids.add(r["rowId"])
        assert r["triageClass"] in VALID_CLASSES, f"Invalid class {r['triageClass']}"
        assert r["classificationBasis"] in VALID_BASES, f"Invalid basis {r['classificationBasis']}"
        eff = parse_iso_date(r.get("effectiveDate"))
        if r["triageClass"] == "pending_future_aym_cliff":
            assert eff is not None and eff > ref, f"pending_future_aym_cliff {r['rowId']} must have effectiveDate > {ref}, got {eff}"
            assert r["yearsSinceTargetBreakage"] is None, f"Future pending {r['rowId']} must have yearsSinceTargetBreakage=None"
        elif eff is not None and eff > ref:
            assert r["yearsSinceTargetBreakage"] is None, f"Future effectiveDate {eff} must have yearsSinceTargetBreakage=None ({r['rowId']})"
        elif eff is not None:
            expected_age = compute_years_since_target_breakage(r["effectiveDate"], ref)
            assert r["yearsSinceTargetBreakage"] == expected_age and r["yearsSinceTargetBreakage"] >= 0.0, f"Age mismatch on {r['rowId']}"
        else:
            assert r["yearsSinceTargetBreakage"] is None, f"Missing effectiveDate must have yearsSinceTargetBreakage=None ({r['rowId']})"

    recomp_class = dict(sorted(Counter(r["triageClass"] for r in rows).items()))
    assert recomp_class == s["byTriageClass"], f"byTriageClass mismatch: {recomp_class} != {s['byTriageClass']}"
    assert sum(recomp_class.values()) == len(rows)

    recomp_rates = {k: round(v / len(rows), 4) for k, v in recomp_class.items()}
    assert recomp_rates == s["byTriageClassRates"], f"byTriageClassRates mismatch: {recomp_rates}"

    recomp_basis = dict(sorted(Counter(r["classificationBasis"] for r in rows).items()))
    assert recomp_basis == s["byClassificationBasis"], f"byClassificationBasis mismatch: {recomp_basis}"

    recomp_origin = dict(sorted(Counter(r["origin"] for r in rows).items()))
    assert recomp_origin == s["byOrigin"], f"byOrigin mismatch: {recomp_origin} != {s['byOrigin']}"

    recomp_sub = dict(sorted(Counter(r["triageSubReason"] for r in rows).items(), key=lambda kv: (-kv[1], kv[0])))
    assert recomp_sub == s["byTriageSubReason"], "byTriageSubReason mismatch"

    recomp_cat_cls: dict[str, dict[str, int]] = {}
    for r in rows:
        recomp_cat_cls.setdefault(r["category"], {})
        recomp_cat_cls[r["category"]][r["triageClass"]] = recomp_cat_cls[r["category"]].get(r["triageClass"], 0) + 1
    recomp_cat_cls = {k: dict(sorted(v.items())) for k, v in sorted(recomp_cat_cls.items())}
    assert recomp_cat_cls == s["byCategoryAndClass"], "byCategoryAndClass mismatch"

    recomp_all_age = summarize_ages(rows)
    assert recomp_all_age == s["ageDistributionAllPastPinpointed"], f"All age stats drift: {recomp_all_age}"

    real_rows = [r for r in rows if r["triageClass"] == "real_current_fault"]
    assert s["realCurrentFaultRangeExpansionCount"] == sum(1 for r in real_rows if r["rangeExpansion"]), "rangeExpansionCount drift"

    recomp_real_age = summarize_ages(real_rows)
    assert recomp_real_age == s["ageDistributionRealCurrentFaults"], f"Real age stats drift: {recomp_real_age}"

    recomp_top15 = compute_oldest_top15(rows)
    assert recomp_top15 == s["oldestRealCurrentFaultsTop15"], "oldestRealCurrentFaultsTop15 drifted from rows!"

    print(
        f"OK: Fault triage & age distribution verified ({len(rows)} active primary anomalies: "
        f"real={recomp_class.get('real_current_fault', 0)} [rangeExp={s['realCurrentFaultRangeExpansionCount']}], "
        f"pending_aym={recomp_class.get('pending_future_aym_cliff', 0)}, "
        f"exception={recomp_class.get('understandable_exception', 0)}, "
        f"suspected_false_alarm={recomp_class.get('suspected_false_alarm', 0)}; "
        f"all-past dated={recomp_all_age['countWithPastPinpointedDate']}, "
        f"real-fault dated={recomp_real_age['countWithPastPinpointedDate']}, "
        f"median={recomp_real_age['medianYears']}y, >=10y={recomp_real_age['atLeast10Years']}, "
        f">=20y={recomp_real_age['atLeast20Years']}, max={recomp_real_age['maxYears']}y)."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Deterministic + Audited Primary Fault Triage & Target-Breakage Age Distribution")
    ap.add_argument("--build", action="store_true", help="Build results/fault_triage_and_age.json from local derleme/out")
    ap.add_argument("--check", action="store_true", help="Run unit tests and full zero-drift check on results/fault_triage_and_age.json")
    ap.add_argument("--derleme-out", type=Path, default=REPO_ROOT / "out", help="Directory holding statutory_graph.json, citation_breakage_origins.json, and subclause_full_defects.json")
    ap.add_argument("--out", type=Path, default=RESULT_PATH)
    args = ap.parse_args()

    if args.build:
        rep = build_report(args.derleme_out)
        args.out.write_text(json.dumps(rep, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {args.out}")
        return check_report(args.out)

    if args.check:
        return check_report(args.out)

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

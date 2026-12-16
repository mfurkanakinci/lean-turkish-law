#!/usr/bin/env python3
"""
5237 Sayili Turk Ceza Kanunu Special-Part Penalty-Range Extractor & Verifier.

Extracts all bounded imprisonment ranges (TCK m. 49/1: 1..240 months default) and
bounded judicial-fine ranges (TCK m. 52/1: 5..730 days default) from canonical
5237 TCK Special-Part articles (m. 76-345, preserving lettered articles 123/A,
217/A, 245/A), generates `lean/TrLaw/Codes/TckPenalties5237.lean`, and writes
`results/tck_penalties_audit.json`.

Usage:
  python3 tools/extract_tck_penalties.py --build --tck-dir <path-to-5237-articles>
  python3 tools/extract_tck_penalties.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULT_PATH = REPO_ROOT / "results" / "tck_penalties_audit.json"
LEAN_PATH = REPO_ROOT / "lean" / "TrLaw" / "Codes" / "TckPenalties5237.lean"

ONES = {
    "bir": 1, "iki": 2, "üç": 3, "dört": 4, "beş": 5,
    "altı": 6, "yedi": 7, "sekiz": 8, "dokuz": 9,
}
TENS = {
    "on": 10, "yirmi": 20, "otuz": 30, "kırk": 40, "elli": 50,
    "altmış": 60, "yetmiş": 70, "seksen": 80, "doksan": 90,
}
NUM_ATOM = r"(?:yirmi|otuz|kırk|elli|altmış|yetmiş|seksen|doksan|on|yüz|bin|bir|iki|üç|dört|beş|altı|yedi|sekiz|dokuz)"
NUM_PHRASE = rf"(?:\b(?:{NUM_ATOM})+(?:\s+(?:{NUM_ATOM})+)*\b|\b\d+(?:\.\d{{3}})*\b)"
TOKEN_RE = re.compile(NUM_ATOM, re.I)

DUR_EXPR = rf"(?:({NUM_PHRASE})\s+(?:yıl|sene)\s+({NUM_PHRASE})\s+ay|({NUM_PHRASE})\s+(yıl|sene|ay))"
# Broad Turkish statutory imprisonment duration-range pattern (handles 'kadar hapis',
# 'kadar hapse', 'kadardır', comma-coordinated clauses sharing trailing 'kadar hapis',
# and list items sharing trailing 'Kadar hapis').
IMPRISON_RANGE_RE = re.compile(
    rf"{DUR_EXPR}(?:dan|den|tan|ten)\s+{DUR_EXPR}(?:a|e|ya|ye)(?:\s+kadar(?:dır)?)?(?:\s+(?:hapis|hapse))?",
    re.I,
)
# Independent broad denominator: any '(yıl|sene|ay)(dan|den|tan|ten) ... (yıl|sene|ay)(a|e|ya|ye)' pair
BROAD_DUR_PAIR_RE = re.compile(
    r"(?:yıl|sene|ay)(?:dan|den|tan|ten)\s+[^.;]{1,50}(?:yıl|sene|ay)(?:a|e|ya|ye)",
    re.I,
)
FINE_RANGE_RE = re.compile(
    rf"({NUM_PHRASE})\s+günden\s+({NUM_PHRASE})\s+güne\s+kadar\s+adl[iî]\s+para\s+cezas[ıi]",
    re.I,
)
FINE_UPTO_RE = re.compile(
    rf"({NUM_PHRASE})\s+güne\s+kadar\s+adl[iî]\s+para\s+cezas[ıi]",
    re.I,
)
LIFE_AGG_RE = re.compile(r"ağırlaştırılmış\s+müebbet\s+hapis", re.I)
LIFE_PLAIN_RE = re.compile(r"(?<!ağırlaştırılmış\s)müebbet\s+hapis", re.I)
REPEALED_ARTICLE_RE = re.compile(r"^\s*\(?\s*Mülga\b", re.I)


def parse_tr_number(phrase: str) -> int | None:
    s = phrase.strip().lower().replace("î", "i").replace("â", "a").replace("û", "u")
    if re.fullmatch(r"\d+(?:\.\d{3})*", s):
        return int(s.replace(".", ""))
    cleaned = re.sub(r"\s+", "", s)
    toks = TOKEN_RE.findall(cleaned)
    if "".join(toks) != cleaned or not toks:
        return None
    total = 0
    current = 0
    for t in toks:
        if t in ONES:
            current += ONES[t]
        elif t in TENS:
            current += TENS[t]
        elif t == "yüz":
            current = (current if current > 0 else 1) * 100
        elif t == "bin":
            total += (current if current > 0 else 1) * 1000
            current = 0
    return total + current


def parse_duration_months(y_c: str | None, m_c: str | None, n_s: str | None, u_s: str | None) -> int | None:
    if y_c and m_c:
        y = parse_tr_number(y_c)
        m = parse_tr_number(m_c)
        return y * 12 + m if (y is not None and m is not None) else None
    if not n_s or not u_s:
        return None
    n = parse_tr_number(n_s)
    if n is None:
        return None
    u = u_s.lower()
    return n * 12 if u in ("yıl", "sene") else n


def sha256_short(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def parse_article_filename(name: str) -> tuple[int, str] | None:
    m = re.fullmatch(r"madde-(\d+)(?:-([a-z]))?\.md", name, re.I)
    if not m:
        return None
    return int(m.group(1)), (m.group(2) or "").upper()


def format_article_ref(art: int, letter: str) -> str:
    return f"{art}/{letter}" if letter else str(art)


def format_article_id_tag(art: int, letter: str) -> str:
    return f"{art:03d}{letter}" if letter else f"{art:03d}"


def extract_from_dir(tck_dir: Path) -> dict[str, Any]:
    if not tck_dir.is_dir():
        raise FileNotFoundError(f"TCK articles directory not found: {tck_dir}")

    imprisonment: list[dict[str, Any]] = []
    fines: list[dict[str, Any]] = []
    scanned_articles = 0
    repealed_skipped = 0
    aggravated_life_mentions = 0
    plain_life_mentions = 0
    broad_duration_pair_mentions = 0

    parsed_files: list[tuple[int, str, Path]] = []
    for p in sorted(tck_dir.glob("madde-*.md")):
        parsed = parse_article_filename(p.name)
        if parsed is None:
            continue
        art, letter = parsed
        if art < 76:
            continue
        parsed_files.append((art, letter, p))
    parsed_files.sort(key=lambda x: (x[0], x[1]))

    for art, letter, p in parsed_files:
        art_ref = format_article_ref(art, letter)
        art_tag = format_article_id_tag(art, letter)
        raw = p.read_text(encoding="utf-8")
        body = re.sub(r"^#.*$", "", raw, flags=re.M)
        if REPEALED_ARTICLE_RE.search(body.strip()) and len(body.strip()) < 160:
            repealed_skipped += 1
            continue
        scanned_articles += 1
        clean = re.sub(r"\((?:Değişik|Ek|Mülga|İptal)[^)]*\)", " ", body)
        clean = re.sub(r"\s+", " ", clean).strip()

        aggravated_life_mentions += len(LIFE_AGG_RE.findall(clean))
        plain_life_mentions += len(LIFE_PLAIN_RE.findall(clean))
        broad_duration_pair_mentions += len(BROAD_DUR_PAIR_RE.findall(clean))

        imp_idx = 0
        for m in IMPRISON_RANGE_RE.finditer(clean):
            mn = parse_duration_months(m.group(1), m.group(2), m.group(3), m.group(4))
            mx = parse_duration_months(m.group(5), m.group(6), m.group(7), m.group(8))
            if mn is None or mx is None:
                continue
            imp_idx += 1
            phrase = m.group(0).strip()
            imprisonment.append({
                "id": f"TCK-{art_tag}-IMP-{imp_idx:02d}",
                "article": art,
                "articleLetter": letter,
                "articleRef": art_ref,
                "clauseIndex": imp_idx,
                "minMonths": mn,
                "maxMonths": mx,
                "withinM49Default": 1 <= mn <= mx <= 240,
                "exceedsM49Default20y": mx > 240,
                "matchedPhrase": phrase,
                "phraseSha256Prefix": sha256_short(phrase),
            })

        fine_idx = 0
        rng_spans: list[tuple[int, int]] = []
        for m in FINE_RANGE_RE.finditer(clean):
            mn = parse_tr_number(m.group(1))
            mx = parse_tr_number(m.group(2))
            if mn is None or mx is None:
                continue
            fine_idx += 1
            phrase = m.group(0).strip()
            rng_spans.append((m.start(), m.end()))
            fines.append({
                "id": f"TCK-{art_tag}-FINE-{fine_idx:02d}",
                "article": art,
                "articleLetter": letter,
                "articleRef": art_ref,
                "clauseIndex": fine_idx,
                "explicitLowerBound": True,
                "minDays": mn,
                "maxDays": mx,
                "withinM52Default": 5 <= mn <= mx <= 730,
                "exceedsM52Default730d": mx > 730,
                "matchedPhrase": phrase,
                "phraseSha256Prefix": sha256_short(phrase),
            })

        for m in FINE_UPTO_RE.finditer(clean):
            if any(m.start() >= s and m.end() <= e for s, e in rng_spans):
                continue
            mx = parse_tr_number(m.group(1))
            if mx is None:
                continue
            fine_idx += 1
            phrase = m.group(0).strip()
            fines.append({
                "id": f"TCK-{art_tag}-FINE-{fine_idx:02d}",
                "article": art,
                "articleLetter": letter,
                "articleRef": art_ref,
                "clauseIndex": fine_idx,
                "explicitLowerBound": False,
                "minDays": 5,
                "maxDays": mx,
                "withinM52Default": 5 <= 5 <= mx <= 730,
                "exceedsM52Default730d": mx > 730,
                "matchedPhrase": phrase,
                "phraseSha256Prefix": sha256_short(phrase),
            })

    exceeding_m49 = [r for r in imprisonment if r["exceedsM49Default20y"]]
    exceeding_m52 = [r for r in fines if r["exceedsM52Default730d"]]

    return {
        "schemaVersion": "1.1.0",
        "generatedDate": "2026-12-16",
        "statute": "5237 sayili Turk Ceza Kanunu (Special Part, m. 76-345 incl. 123/A, 217/A, 245/A)",
        "generalPartReferenceBounds": {
            "imprisonmentM49_1": {"minMonths": 1, "defaultMaxMonths": 240, "statuteText": "1 ay .. 20 yil (kanunda aksi belirtilmeyen hallerde)"},
            "judicialFineM52_1": {"minDays": 5, "defaultMaxDays": 730, "statuteText": "5 gun .. 730 gun (kanunda aksine hukum bulunmayan hallerde)"},
        },
        "summary": {
            "specialPartActiveArticlesScanned": scanned_articles,
            "specialPartRepealedArticlesSkipped": repealed_skipped,
            "boundedImprisonmentClauses": len(imprisonment),
            "broadDurationPairMentions": broad_duration_pair_mentions,
            "imprisonmentExtractionCoverageRate": round(len(imprisonment) / broad_duration_pair_mentions, 4) if broad_duration_pair_mentions else 1.0,
            "imprisonmentInvertedMinGtMax": sum(1 for r in imprisonment if r["minMonths"] > r["maxMonths"]),
            "imprisonmentBelowM49Min1m": sum(1 for r in imprisonment if r["minMonths"] < 1),
            "imprisonmentExceedingM49Default20yCount": len(exceeding_m49),
            "imprisonmentExceedingM49Default20yArticles": [r["articleRef"] for r in exceeding_m49],
            "boundedJudicialFineClauses": len(fines),
            "judicialFineExplicitRangeClauses": sum(1 for r in fines if r["explicitLowerBound"]),
            "judicialFineUpperBoundedM52FloorClauses": sum(1 for r in fines if not r["explicitLowerBound"]),
            "judicialFineInvertedMinGtMax": sum(1 for r in fines if r["minDays"] > r["maxDays"]),
            "judicialFineBelowM52Min5d": sum(1 for r in fines if r["minDays"] < 5),
            "judicialFineExceedingM52Default730dCount": len(exceeding_m52),
            "aggravatedLifeImprisonmentMentions": aggravated_life_mentions,
            "plainLifeImprisonmentMentions": plain_life_mentions,
        },
        "imprisonmentExceedingM49Exceptions": exceeding_m49,
        "imprisonmentClauses": imprisonment,
        "judicialFineClauses": fines,
    }


def render_lean_module(rep: dict[str, Any]) -> str:
    imp_lines = [
        f'  ⟨{r["article"]}, "{r["articleLetter"]}", {r["clauseIndex"]}, {r["minMonths"]}, {r["maxMonths"]}⟩'
        for r in rep["imprisonmentClauses"]
    ]
    fine_lines = [
        f'  ⟨{r["article"]}, "{r["articleLetter"]}", {r["clauseIndex"]}, {"true" if r["explicitLowerBound"] else "false"}, {r["minDays"]}, {r["maxDays"]}⟩'
        for r in rep["judicialFineClauses"]
    ]
    exc_articles = ", ".join(f'"{a}"' for a in rep["summary"]["imprisonmentExceedingM49Default20yArticles"])
    exc_articles_plain = ", ".join(rep["summary"]["imprisonmentExceedingM49Default20yArticles"])
    imp_count = len(rep["imprisonmentClauses"])
    fine_count = len(rep["judicialFineClauses"])
    exc_count = rep["summary"]["imprisonmentExceedingM49Default20yCount"]

    return f'''/-!
# TrLaw.Codes.TckPenalties5237

5237 sayili Turk Ceza Kanunu Ozel Hukumler (m. 76-345, harfli maddeler 123/A, 217/A,
245/A dahil) kapsamindaki tum sinirli hapis ({imp_count} hukum) ve sinirli adli para
cezasi ({fine_count} hukum) araliklarinin Lean 4 cekirdeginde tutarlilik ve TCK m. 49/1
(1 ay - 20 yil) ile TCK m. 52/1 (5 gun - 730 gun) genel kisim sinirlarina karsi dogrulanmasi.

Generated deterministically by `tools/extract_tck_penalties.py` and verified for
zero drift in CI (`--check`).
-/

namespace TrLaw.Codes.TckPenalties5237

/-- TCK m. 49/1 genel sureli hapis alt ve varsayilan ust siniri (ay cinsinden). -/
def tckM49MinMonths : Nat := 1
def tckM49DefaultMaxMonths : Nat := 240

/-- TCK m. 52/1 genel adli para cezasi alt ve varsayilan ust siniri (gun cinsinden). -/
def tckM52MinDays : Nat := 5
def tckM52DefaultMaxDays : Nat := 730

/-- Sinirli sureli hapis cezasi araligi (ay cinsinden; `articleLetter` harfli maddeleri ayirir). -/
structure ImprisonmentClause where
  article       : Nat
  articleLetter : String
  clauseIndex   : Nat
  minMonths     : Nat
  maxMonths     : Nat
  deriving DecidableEq, Repr

/-- Madde referansini metin olarak bicimlendirir (`"123/A"` veya `"188"`). -/
def ImprisonmentClause.articleRef (c : ImprisonmentClause) : String :=
  if c.articleLetter.isEmpty then toString c.article else s!"{{c.article}}/{{c.articleLetter}}"

/-- Sinirli adli para cezasi araligi (gun cinsinden; `explicitLowerBound = false` ise
    TCK m. 52/1 geregi 5 gun genel alt siniri esas alinir). -/
structure JudicialFineClause where
  article            : Nat
  articleLetter      : String
  clauseIndex        : Nat
  explicitLowerBound : Bool
  minDays            : Nat
  maxDays            : Nat
  deriving DecidableEq, Repr

/-- Bir hapis araliginin ic tutarliligi ve TCK m. 49/1 alt sinir uygunlugu. -/
def ImprisonmentClause.isWellFormed (c : ImprisonmentClause) : Bool :=
  tckM49MinMonths <= c.minMonths && c.minMonths <= c.maxMonths

/-- Bir hapis araliginin TCK m. 49/1 20 yillik (240 ay) varsayilan ust sinirini asip asmadigi. -/
def ImprisonmentClause.exceedsM49DefaultCap (c : ImprisonmentClause) : Bool :=
  c.maxMonths > tckM49DefaultMaxMonths

/-- Bir adli para cezasi araliginin ic tutarliligi ve TCK m. 52/1 5 gun alt sinir uygunlugu. -/
def JudicialFineClause.isWellFormed (c : JudicialFineClause) : Bool :=
  tckM52MinDays <= c.minDays && c.minDays <= c.maxDays

/-- Bir adli para cezasi araliginin TCK m. 52/1 730 gunluk varsayilan ust sinirini asip asmadigi. -/
def JudicialFineClause.exceedsM52DefaultCap (c : JudicialFineClause) : Bool :=
  c.maxDays > tckM52DefaultMaxDays

/-- Evrensel tutarlilik teoremi: `isWellFormed = true` olan her hapis hukmu `1 <= min <= max` saglar. -/
theorem imprisonment_wellFormed_implies_bounds (c : ImprisonmentClause)
    (h : c.isWellFormed = true) :
    tckM49MinMonths ≤ c.minMonths ∧ c.minMonths ≤ c.maxMonths := by
  simp only [ImprisonmentClause.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Evrensel red teoremi: alt siniri ust sinirindan buyuk (`minMonths > maxMonths`) bir hapis hukmu
    asla `isWellFormed = true` olamaz. -/
theorem imprisonment_inverted_range_rejected (c : ImprisonmentClause)
    (hinv : c.maxMonths < c.minMonths) :
    c.isWellFormed = false := by
  simp only [ImprisonmentClause.isWellFormed, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_le.mpr hinv)

/-- Evrensel tutarlilik teoremi: `isWellFormed = true` olan her adli para cezasi `5 <= min <= max` saglar. -/
theorem judicialFine_wellFormed_implies_bounds (c : JudicialFineClause)
    (h : c.isWellFormed = true) :
    tckM52MinDays ≤ c.minDays ∧ c.minDays ≤ c.maxDays := by
  simp only [JudicialFineClause.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Evrensel red teoremi: alt siniri ust sinirindan buyuk bir adli para cezasi reddedilir. -/
theorem judicialFine_inverted_range_rejected (c : JudicialFineClause)
    (hinv : c.maxDays < c.minDays) :
    c.isWellFormed = false := by
  simp only [JudicialFineClause.isWellFormed, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_le.mpr hinv)

/-- 5237 sayili TCK Ozel Hukumlerden cikarilan tum sinirli hapis araliklari ({imp_count} hukum). -/
def allTck5237ImprisonmentClauses : List ImprisonmentClause := [
{",\n".join(imp_lines)}
]

/-- 5237 sayili TCK Ozel Hukumlerden cikarilan tum sinirli adli para cezasi araliklari ({fine_count} hukum). -/
def allTck5237JudicialFineClauses : List JudicialFineClause := [
{",\n".join(fine_lines)}
]

set_option maxRecDepth 4096 in
/-- 5237 sayili TCK Ozel Hukumlerdeki {imp_count} sinirli hapis hukmunun tamami `1 ay <= min <= max` saglar. -/
theorem tck5237_all_imprisonment_wellFormed :
    allTck5237ImprisonmentClauses.length = {imp_count} ∧
    allTck5237ImprisonmentClauses.all ImprisonmentClause.isWellFormed = true := by
  decide

/-- 5237 sayili TCK Ozel Hukumlerdeki {fine_count} sinirli adli para cezasinin tamami `5 gun <= min <= max` saglar. -/
theorem tck5237_all_judicialFines_wellFormed :
    allTck5237JudicialFineClauses.length = {fine_count} ∧
    allTck5237JudicialFineClauses.all JudicialFineClause.isWellFormed = true := by
  decide

set_option maxRecDepth 4096 in
/-- TCK m. 49/1'deki 20 yillik (240 ay) varsayilan sureli hapis ust sinirini acik kanun istisnasiyla
    asan tum ozel kisim hukumleri tam olarak {exc_count} maddedir: m. {exc_articles_plain}. -/
theorem tck5237_imprisonment_exceeding_m49_exact :
    (allTck5237ImprisonmentClauses.filter ImprisonmentClause.exceedsM49DefaultCap).map ImprisonmentClause.articleRef =
      [{exc_articles}] := by
  decide

/-- 5237 sayili TCK Ozel Hukumlerde acik gun sayisiyla yazilan tum {fine_count} adli para cezasi
    TCK m. 52/1'deki 730 gunluk varsayilan tavani ("kanunda aksine hukum bulunmayan hallerde") asar. -/
theorem tck5237_all_explicit_fines_exceed_m52_default_cap :
    allTck5237JudicialFineClauses.all JudicialFineClause.exceedsM52DefaultCap = true := by
  decide

end TrLaw.Codes.TckPenalties5237
'''


def run_synthetic_unit_tests() -> None:
    assert parse_tr_number("bir") == 1
    assert parse_tr_number("onbeş") == 15
    assert parse_tr_number("on beş") == 15
    assert parse_tr_number("yediyüzotuz") == 730
    assert parse_tr_number("yirmibin") == 20000
    assert parse_tr_number("iki yüz") == 200
    assert parse_tr_number("beşbin") == 5000
    assert parse_tr_number("geçersiz") is None

    assert parse_article_filename("madde-123-a.md") == (123, "A")
    assert parse_article_filename("madde-123.md") == (123, "")
    assert format_article_ref(123, "A") == "123/A"
    assert format_article_id_tag(123, "A") == "123A"
    assert REPEALED_ARTICLE_RE.search("(Mülga – 17/4/2013-6460/13 md.)") is not None

    for sample, exp_min, exp_max in [
        ("bir aydan bir seneye kadar hapis", 1, 12),
        ("üç aydan iki seneye kadar hapse", 3, 24),
        ("verilecek ceza altı aydan iki yıla kadardır.", 6, 24),
        ("beş yıldan sekiz yıla, Kadar hapis", 60, 96),
        ("bir yıl altı aydan dört yıl altı aya kadar hapis", 18, 54),
        ("yirmi yıldan yirmibeş yıla kadar, müebbet hapis yerine", 240, 300),
    ]:
        m = IMPRISON_RANGE_RE.search(sample)
        assert m is not None, f"Failed to match: {sample}"
        assert parse_duration_months(m.group(1), m.group(2), m.group(3), m.group(4)) == exp_min
        assert parse_duration_months(m.group(5), m.group(6), m.group(7), m.group(8)) == exp_max


def check_outputs() -> int:
    run_synthetic_unit_tests()
    if not RESULT_PATH.is_file():
        print(f"FAIL: Missing {RESULT_PATH}", file=sys.stderr)
        return 1
    if not LEAN_PATH.is_file():
        print(f"FAIL: Missing {LEAN_PATH}", file=sys.stderr)
        return 1

    raw_json = RESULT_PATH.read_text(encoding="utf-8")
    if re.search(r"(?:/home/[a-z0-9_-]+/|/mnt/[a-z0-9_-]+/|/Users/[A-Za-z0-9_-]+/)", raw_json):
        print("FAIL: Local path leaked into tck_penalties_audit.json", file=sys.stderr)
        return 1

    rep = json.loads(raw_json)
    s = rep["summary"]
    imp = rep["imprisonmentClauses"]
    fines = rep["judicialFineClauses"]

    assert s["specialPartActiveArticlesScanned"] == 271, f"Expected 271 active articles, got {s['specialPartActiveArticlesScanned']}"
    assert s["specialPartRepealedArticlesSkipped"] == 2, f"Expected 2 repealed articles (m.222, m.263), got {s['specialPartRepealedArticlesSkipped']}"
    assert len(imp) == s["boundedImprisonmentClauses"] == 336, f"Expected 336 imprisonment clauses, got {len(imp)}"
    assert len(fines) == s["boundedJudicialFineClauses"] == 48, f"Expected 48 fine clauses, got {len(fines)}"

    seen_ids: set[str] = set()
    for r in imp:
        assert r["id"] not in seen_ids, f"Duplicate clause id: {r['id']}"
        seen_ids.add(r["id"])
        assert 1 <= r["minMonths"] <= r["maxMonths"], f"Invalid imprisonment bounds: {r['id']}"
        assert r["articleRef"] == format_article_ref(r["article"], r["articleLetter"]), f"Bad articleRef: {r}"
        assert r["withinM49Default"] == (1 <= r["minMonths"] <= r["maxMonths"] <= 240), f"Bad withinM49Default: {r['id']}"
        assert r["exceedsM49Default20y"] == (r["maxMonths"] > 240), f"Bad exceedsM49Default20y: {r['id']}"
        assert r["phraseSha256Prefix"] == sha256_short(r["matchedPhrase"]), f"Bad phraseSha256Prefix: {r['id']}"

    for r in fines:
        assert r["id"] not in seen_ids, f"Duplicate clause id: {r['id']}"
        seen_ids.add(r["id"])
        assert 5 <= r["minDays"] <= r["maxDays"], f"Invalid judicial fine bounds: {r['id']}"
        assert r["articleRef"] == format_article_ref(r["article"], r["articleLetter"]), f"Bad articleRef: {r}"
        assert r["withinM52Default"] == (5 <= r["minDays"] <= r["maxDays"] <= 730), f"Bad withinM52Default: {r['id']}"
        assert r["exceedsM52Default730d"] == (r["maxDays"] > 730), f"Bad exceedsM52Default730d: {r['id']}"
        assert r["phraseSha256Prefix"] == sha256_short(r["matchedPhrase"]), f"Bad phraseSha256Prefix: {r['id']}"

    assert len(seen_ids) == len(imp) + len(fines) == 384, "Total unique IDs mismatch"

    expected_exc = [r for r in imp if r["maxMonths"] > 240]
    assert rep["imprisonmentExceedingM49Exceptions"] == expected_exc, "imprisonmentExceedingM49Exceptions drifted from imprisonmentClauses"
    exc_refs = [r["articleRef"] for r in expected_exc]
    assert exc_refs == ["83", "188", "214", "267", "272", "313"], f"Unexpected M49 exceptions: {exc_refs}"
    assert s["imprisonmentExceedingM49Default20yCount"] == len(expected_exc)
    assert s["imprisonmentExceedingM49Default20yArticles"] == exc_refs
    assert s["imprisonmentInvertedMinGtMax"] == sum(1 for r in imp if r["minMonths"] > r["maxMonths"]) == 0
    assert s["imprisonmentBelowM49Min1m"] == sum(1 for r in imp if r["minMonths"] < 1) == 0
    assert s["judicialFineExplicitRangeClauses"] == sum(1 for r in fines if r["explicitLowerBound"])
    assert s["judicialFineUpperBoundedM52FloorClauses"] == sum(1 for r in fines if not r["explicitLowerBound"])
    assert s["judicialFineInvertedMinGtMax"] == sum(1 for r in fines if r["minDays"] > r["maxDays"]) == 0
    assert s["judicialFineBelowM52Min5d"] == sum(1 for r in fines if r["minDays"] < 5) == 0
    assert s["judicialFineExceedingM52Default730dCount"] == sum(1 for r in fines if r["maxDays"] > 730) == len(fines)

    expected_lean = render_lean_module(rep)
    actual_lean = LEAN_PATH.read_text(encoding="utf-8")
    if expected_lean != actual_lean:
        print(f"FAIL: Drift between {RESULT_PATH} and {LEAN_PATH}", file=sys.stderr)
        return 1

    print(
        f"OK: 5237 TCK penalty-range audit verified ({s['specialPartActiveArticlesScanned']} active + "
        f"{s['specialPartRepealedArticlesSkipped']} repealed articles; {len(imp)} bounded imprisonment "
        f"[0 inverted, {len(exc_refs)} explicit >20y m.49/1 exceptions: {exc_refs}], {len(fines)} bounded "
        f"judicial fines [0 inverted, all >730d m.52/1 default cap], 384/384 unique IDs, zero Lean-JSON drift)."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="5237 TCK Penalty-Range Extractor & Zero-Drift Verifier")
    ap.add_argument("--build", action="store_true", help="Extract from canonical 5237 TCK articles and write JSON + Lean module")
    ap.add_argument("--check", action="store_true", help="Verify synthetic unit tests and JSON-Lean zero drift")
    ap.add_argument("--tck-dir", type=Path, default=None, help="Directory of canonical 5237 TCK madde-*.md files")
    args = ap.parse_args()

    if args.build:
        if args.tck_dir is None:
            print("FAIL: --tck-dir is required for --build", file=sys.stderr)
            return 1
        rep = extract_from_dir(args.tck_dir)
        RESULT_PATH.write_text(json.dumps(rep, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        LEAN_PATH.write_text(render_lean_module(rep), encoding="utf-8")
        print(f"WROTE {RESULT_PATH} and {LEAN_PATH}")
        return check_outputs()

    if args.check:
        return check_outputs()

    ap.print_help()
    return 1


if __name__ == "__main__":
    raise SystemExit(main())

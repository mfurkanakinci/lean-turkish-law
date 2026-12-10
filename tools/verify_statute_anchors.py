#!/usr/bin/env python3
"""Kanun metni cipalarini yorumlardan arindirilmis Lean 4 kodu (ve istege bagli yerel
kanonik arsiv) uzerinde dogrular.

Kullanim:
  python3 tools/verify_statute_anchors.py
  python3 tools/verify_statute_anchors.py --archive-dir /path/to/canonical/laws
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

ANCHORS: list[dict[str, Any]] = [
    {
        "id": "tck5237-m31-f2-cap9",
        "law": "5237",
        "article": "Madde 31/2",
        "articleFile": "madde-031.md",
        "statutePhrases": ["dokuz yıldan fazla olamaz"],
        "leanFile": "TrLaw/Codes/Tck5237.lean",
        "leanPatterns": [r"9\s*\*\s*365"],
    },
    {
        "id": "tck5237-m31-f3-cap15",
        "law": "5237",
        "article": "Madde 31/3",
        "articleFile": "madde-031.md",
        "statutePhrases": ["onbeş yıldan fazla olamaz"],
        "leanFile": "TrLaw/Codes/Tck5237.lean",
        "leanPatterns": [r"15\s*\*\s*365"],
    },
    {
        "id": "tck5237-m31-f4-7593",
        "law": "5237",
        "article": "Madde 31/4 (7593/2 md.)",
        "articleFile": "madde-031.md",
        "statutePhrases": ["7593/2 md."],
        "leanFile": "TrLaw/Codes/Tck5237.lean",
        "leanPatterns": [r"applyM31F4\s*:\s*Bool"],
    },
    {
        "id": "tck5237-m7-f2-temporal",
        "law": "5237",
        "article": "Madde 7/2 (Zaman Bakimindan Uygulama)",
        "articleFile": "madde-007.md",
        "statutePhrases": ["failin lehine olan kanun uygulanır ve infaz olunur"],
        "leanFile": "TrLaw/Codes/Tck5237.lean",
        "leanPatterns": [
            r"def\s+law5377EffectiveDate\s*:\s*SimpleDate\s*:=\s*⟨2005,\s*7,\s*8⟩",
            r"def\s+law7593EffectiveDate\s*:\s*SimpleDate\s*:=\s*⟨2026,\s*8,\s*18⟩",
            r"def\s+computeTck7_2Temporal",
            r"theorem\s+tck7_2_blocks_7593_before_rg_date",
        ],
    },
    {
        "id": "hmk6100-m92-f2-month-end",
        "law": "6100",
        "article": "Madde 92/2",
        "articleFile": "madde-092.md",
        "statutePhrases": ["bu ayın son günü tatil saatinde biter"],
        "leanFile": "TrLaw/Codes/Hmk6100.lean",
        "leanPatterns": [r"def\s+addMonthsClamped", r"if\s+d\.day\s*>\s*maxDay\s+then\s+maxDay"],
    },
    {
        "id": "hmk6100-m93-holiday-roll",
        "law": "6100",
        "article": "Madde 93/1",
        "articleFile": "madde-093.md",
        "statutePhrases": ["tatili takip eden ilk iş günü çalışma saati sonunda biter"],
        "leanFile": "TrLaw/Codes/Hmk6100.lean",
        "leanPatterns": [r"def\s+rollForwardBusinessDay", r"nextBusinessDay"],
    },
    {
        "id": "tebligat7201-m7a-five-days",
        "law": "7201",
        "article": "Madde 7/a f.4",
        "articleFile": "madde-007-a.md",
        "statutePhrases": ["izleyen beşinci günün sonunda yapılmış sayılır"],
        "leanFile": "TrLaw/Codes/Hmk6100.lean",
        "leanPatterns": [r"def\s+eTebligatServedDate\s*\(arrived\s*:\s*SimpleDate\)\s*:\s*SimpleDate\s*:=\s*addDays\s+arrived\s+5"],
    },
    {
        "id": "iyuk2577-m7-days",
        "law": "2577",
        "article": "Madde 7/1",
        "articleFile": "madde-007.md",
        "statutePhrases": ["idare mahkemelerinde altmış ve vergi mahkemelerinde otuz gündür"],
        "leanFile": "TrLaw/ExecutablePilot.lean",
        "leanPatterns": [r"\.idareDanistay\s*=>\s*60", r"\.vergi\s*=>\s*30"],
    },
    {
        "id": "tatil2429-m2-arefe",
        "law": "2429",
        "article": "Madde 2",
        "articleFile": "madde-002.md",
        "statutePhrases": ["saat 13.00'ten itibaren"],
        "leanFile": "TrLaw/Codes/Tatiller2429.lean",
        "leanPatterns": [r"def\s+isHalfDayEve", r"10,\s*28"],
    },
    {
        "id": "isk4857-m53-age-floor",
        "law": "4857",
        "article": "Madde 53/5",
        "articleFile": "madde-053.md",
        "statutePhrases": ["yirmi günden az olamaz"],
        "leanFile": "TrLaw/Codes/IsKanunu4857.lean",
        "leanPatterns": [r"def\s+annualLeaveDays", r"age\s*≤\s*18\s*\|\|\s*age\s*≥\s*50", r"20"],
    },
    {
        "id": "gvk193-m103-rates-and-2026",
        "law": "193",
        "article": "Madde 103",
        "articleFile": "madde-103.md",
        "statutePhrases": ["190.000 tl", "400.000 tl", "1.000.000 tl", "1.500.000 tl", "5.300.000 tl", "% 15", "20", "27", "35", "40"],
        "leanFile": "TrLaw/Codes/Gvk193.lean",
        "leanPatterns": [
            r"190000,\s*400000,\s*1500000,\s*5300000",
            r"190000,\s*400000,\s*1000000,\s*5300000",
            r"15\s*\*\s*s1\s*\+\s*20\s*\*\s*s2\s*\+\s*27\s*\*\s*s3\s*\+\s*35\s*\*\s*s4\s*\+\s*40\s*\*\s*s5",
        ],
    },
    {
        "id": "tmk4721-m499-spouse",
        "law": "4721",
        "article": "Madde 499",
        "articleFile": "madde-499.md",
        "statutePhrases": ["mirasın dörtte biri", "mirasın yarısı", "mirasın dörtte üçü", "mirasın tamamı eşe kalır"],
        "leanFile": "TrLaw/Codes/Tmk4721.lean",
        "leanPatterns": [
            r"\.firstZumre\s*_\s*=>\s*⟨1,\s*4⟩",
            r"\.secondZumre\s*_\s*_\s*=>\s*⟨1,\s*2⟩",
            r"\.thirdZumre\s*=>\s*⟨3,\s*4⟩",
            r"\.noKin\s*=>\s*⟨1,\s*1⟩",
        ],
    },
    {
        "id": "tmk4721-m506-reserved",
        "law": "4721",
        "article": "Madde 506",
        "articleFile": "madde-506.md",
        "statutePhrases": [
            "altsoy için yasal miras payının yarısı",
            "ana ve babadan her biri için yasal miras payının dörtte biri",
            "yasal miras payının tamamı, diğer hâllerde yasal miras payının dörtte üçü",
        ],
        "leanFile": "TrLaw/Codes/Tmk4721.lean",
        "leanPatterns": [
            r"Frac\.mul\s+kinLegal\s+⟨1,\s*2⟩",
            r"Frac\.mul\s+sideLegal\s+⟨1,\s*4⟩",
            r"Frac\.mul\s+legal\s+⟨3,\s*4⟩",
        ],
    },
    {
        "id": "textreader-7201-m7a-verbatim",
        "law": "7201",
        "article": "Madde 7/a (Metinden Degere)",
        "articleFile": "madde-007-a.md",
        "statutePhrases": [
            "Elektronik yolla tebligat, muhatabın elektronik adresine ulaştığı tarihi izleyen beşinci günün sonunda yapılmış sayılır."
        ],
        "leanFile": "TrLaw/TextReader.lean",
        "leanPatterns": [
            r"def\s+clause7201M7a",
            r"izleyen beşinci günün sonunda yapılmış sayılır",
            r"theorem\s+tebligat7201_text_matches_calculator",
        ],
    },
    {
        "id": "textreader-iyuk2577-m7-verbatim",
        "law": "2577",
        "article": "Madde 7/1 (Metinden Degere)",
        "articleFile": "madde-007.md",
        "statutePhrases": ["Danıştayda ve idare mahkemelerinde altmış ve vergi mahkemelerinde otuz gündür."],
        "leanFile": "TrLaw/TextReader.lean",
        "leanPatterns": [
            r"def\s+clauseIyukM7",
            r"idare mahkemelerinde altmış ve vergi mahkemelerinde otuz gündür",
            r"theorem\s+iyuk2577_m7_text_matches_calculator",
        ],
    },
    {
        "id": "infaz5275-m106-f4-f7-f9",
        "law": "5275",
        "article": "Madde 106/4-7-9",
        "articleFile": "madde-106.md",
        "statutePhrases": [
            "Çocuklar hakkında hükmedilen adlî para",
            "Adlî para cezası yerine çektirilen hapis süresi üç yılı geçemez",
            "bunun infazında koşullu salıverilme hükümleri uygulanmaz",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"\|\s*convertedFine\s*\(days\s*:\s*Nat\)",
            r"theorem\s+converted_fine_full_sentence_no_cr_no_ds",
            r"theorem\s+converted_fine_child_disallowed",
        ],
    },
    {
        "id": "infaz5275-m107-f2-f3",
        "law": "5275",
        "article": "Madde 107/2-3",
        "articleFile": "madde-107.md",
        "statutePhrases": [
            "cezalarının yarısını infaz kurumunda çektikleri takdirde",
            "örgütün faaliyeti çerçevesinde işlenen suçlar ile Terörle Mücadele Kanunu kapsamına giren suçlardan mahkûm olan çocuklar",
            "Birden fazla süreli hapis cezasına mahkûmiyet hâlinde en fazla yirmisekiz",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"def\s+ratioHalf\s*:\s*Ratio\s*:=\s*⟨1,\s*2⟩",
            r"theorem\s+ictima_general_respects_ceiling",
            r"28\s*\*\s*daysPerYear",
        ],
    },
    {
        "id": "infaz5275-m107-f5-7593",
        "law": "5275",
        "article": "Madde 107/5 (7593/7)",
        "articleFile": "madde-107.md",
        "statutePhrases": [
            "madde 81, 82 ve 83",
            "madde 102 ve 103",
            "madde 188",
            "madde 220",
            "onbeş yaşını dolduruncaya kadar infaz kurumunda geçirdiği bir gün, iki gün olarak dikkate alınır",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"def\s+dateLaw7593Effective\s*:\s*SimpleDate\s*:=\s*⟨2026,\s*8,\s*18⟩",
            r"def\s+isExcludedFromLaw7593ChildCredit",
            r"theorem\s+m104_2_3_not_excluded_from_7593_child_credit",
            r"theorem\s+anomaly_2026_08_18_law7593_child_cliff",
        ],
    },
    {
        "id": "infaz5275-m105a-f1-7550",
        "law": "5275",
        "article": "Madde 105/A f.1 (7550/13)",
        "articleFile": "madde-105-a.md",
        "statutePhrases": [
            "beş günden az olmamak üzere koşullu salıverilme tarihine kadar ceza infaz kurumunda geçirmesi gereken sürenin en az onda birini",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"def\s+dateLaw7550Effective\s*:\s*SimpleDate\s*:=\s*⟨2025,\s*6,\s*4⟩",
            r"ceilDiv\s+allInPrisonPhys\s+10",
            r"theorem\s+law7550_floor_holds",
        ],
    },
    {
        "id": "infaz5275-m108-f2-f3-7550",
        "law": "5275",
        "article": "Madde 108/2-3 (7550/14)",
        "articleFile": "madde-108.md",
        "statutePhrases": [
            "tekerrüre esas alınan cezanın en ağırından fazla olamaz",
            "süreli hapis cezaları bakımından koşullu salıverilme oranı dörtte üç olarak uygulanır",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"theorem\s+m108_2_caps_first_recidivism",
            r"theorem\s+anomaly_m108_2_recidivism_cap_jump",
            r"ratioThreeQuarters",
        ],
    },
    {
        "id": "infaz5275-m108-f8-child-victim",
        "law": "5275",
        "article": "Madde 108/8",
        "articleFile": "madde-108.md",
        "statutePhrases": [
            "Çocuğa karşı işlenen bir suçtan dolayı ağırlaştırılmış müebbet hapis cezasına veya müebbet hapis cezasına mahkûmiyet hâlinde birinci fıkradaki koşullu salıverilme süreleri uygulanır",
            "Ağırlaştırılmış müebbet hapis cezasının otuzdokuz yılının",
            "Müebbet hapis cezasının otuzüç yılının",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"victimIsChild\s*:\s*Bool",
            r"theorem\s+m108_8_child_victim_life_years",
        ],
    },
    {
        "id": "tmk3713-m17-cr-bars",
        "law": "3713",
        "article": "Madde 17/2-4",
        "articleFile": "madde-017.md",
        "statutePhrases": [
            "firar veya ayaklanma suçundan mahkûm edilmiş bulunanlar ile disiplin cezası olarak üç defa hücre hapsi cezası almış olanlar",
            "hükümlerinin kesinleşme tarihinden sonra bu Kanunun kapsamına giren bir suçu işlemeleri halinde, şartla salıverilmeden yararlanamazlar",
            "müebbet ağır hapis cezasına dönüştürülen terör suçluları",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"terrorDisqualified\s*:\s*Bool",
            r"commutedFromDeathPenalty\s*:\s*Bool",
            r"theorem\s+terror_3713_bars_cr",
        ],
    },
    {
        "id": "infaz5275-gecici10-f6",
        "law": "5275",
        "article": "Gecici Madde 10/6",
        "articleFile": "gecici-madde-010.md",
        "statutePhrases": [
            "31/7/2023 tarihi ve öncesinde işlenmiş suçlar",
            "en az üç ay açık ceza infaz kurumunda kalmış olmak şartıyla",
            "üç yıl erken yararlandırılır",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"def\s+dateGecici10Cutoff\s*:\s*SimpleDate\s*:=\s*⟨2023,\s*7,\s*31⟩",
            r"def\s+isGecici10_6Eligible",
            r"inductive\s+Gecici10Path",
            r"theorem\s+anomaly_gecici6_vs_gecici10_scope_asymmetry",
        ],
    },
    {
        "id": "tck5237-m58-f5-child-recid",
        "law": "5237",
        "article": "Madde 58/5",
        "articleFile": "madde-058.md",
        "statutePhrases": [
            "Fiili işlediği sırada onsekiz yaşını doldurmamış olan kişilerin işlediği suçlar dolayısıyla tekerrür hükümleri uygulanmaz",
        ],
        "leanFile": "TrLaw/Codes/Infaz5275.lean",
        "leanPatterns": [
            r"def\s+effectiveRecidivism",
            r"theorem\s+child_never_recidivist",
        ],
    },
]


def norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip().casefold()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_string = True
        out.append(src[i])
        i += 1
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--archive-dir", type=Path, default=None, help="Opsiyonel yerel kanun arsivi klasoru.")
    args = parser.parse_args()

    failures: list[str] = []
    for anc in ANCHORS:
        lean_path = LEAN_DIR / anc["leanFile"]
        code = strip_lean_comments(lean_path.read_text(encoding="utf-8")) if lean_path.exists() else ""
        missing = [p for p in anc["leanPatterns"] if not re.search(p, code, flags=re.S)]
        if missing:
            failures.append(f"Lean anchor mismatch: {anc['id']} ({missing})")

        if args.archive_dir is not None:
            dirs = [d for d in args.archive_dir.glob(f"{anc['law']}-*") if d.is_dir()]
            if not dirs:
                failures.append(f"Archive law missing: {anc['law']}")
                continue
            art_path = dirs[0] / "articles" / anc["articleFile"]
            if not art_path.exists():
                failures.append(f"Archive article missing: {art_path}")
                continue
            art_text = norm_ws(art_path.read_text(encoding="utf-8"))
            miss_st = [ph for ph in anc["statutePhrases"] if norm_ws(ph) not in art_text]
            if miss_st:
                failures.append(f"Statute text mismatch: {anc['id']} ({miss_st})")

    if failures:
        for f in failures:
            print(f"FAIL: {f}", file=sys.stderr)
        return 1

    mode = "Lean + archive" if args.archive_dir else "Lean code only"
    print(f"OK: {len(ANCHORS)}/{len(ANCHORS)} statute anchors verified ({mode}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Zero-oracle Official Gazette Legislative Patch Compiler verifier (`--check` mode).

Parses 50 real Official Gazette (Resmi Gazete) amending laws (1,104 clauses,
1,139 atomic operations; FSEK Art. 31 copyright-free official statutory texts)
strictly from their RG amending clause text (zero oracle — never inspecting
expected after-texts during parsing), executes all supported patches through
the compiled Lean 4 binary `lake exe trlaw apply-bill --stdin`, verifies
>99% exact word-normalized match against independent historical after-texts,
and runs a 25-case adversarial fail-closed, frame-preservation, teselsul, and
broken-citation verification suite.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
BENCHMARK_PATH = REPO_ROOT / "benchmarks" / "legislative_patch_50_rg_laws.json"
RESULT_PATH = REPO_ROOT / "results" / "legislative_patch_eval.json"
TRLAW_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "trlaw"

def _build_turkish_ordinals() -> dict[str, int]:
    units = [
        ("birinci", 1),
        ("ikinci", 2),
        ("üçüncü", 3),
        ("dördüncü", 4),
        ("beşinci", 5),
        ("altıncı", 6),
        ("yedinci", 7),
        ("sekizinci", 8),
        ("dokuzuncu", 9),
    ]
    tens = [
        ("on", "onuncu", 10),
        ("yirmi", "yirminci", 20),
        ("otuz", "otuzuncu", 30),
        ("kırk", "kırkıncı", 40),
        ("elli", "ellinci", 50),
        ("altmış", "altmışıncı", 60),
        ("yetmiş", "yetmişinci", 70),
        ("seksen", "sekseninci", 80),
        ("doksan", "doksanıncı", 90),
    ]
    m: dict[str, int] = {w: n for w, n in units}
    for t_pre, t_ord, t_val in tens:
        m[t_ord] = t_val
        for u_w, u_val in units:
            m[f"{t_pre} {u_w}"] = t_val + u_val
            m[f"{t_pre}{u_w}"] = t_val + u_val
    return m


ORD_MAP: dict[str, int] = _build_turkish_ordinals()
ORD_RE = (
    r"(?<![A-Za-zÇĞİÖŞÜçğıöşü])(?:"
    + "|".join(k.replace(" ", r"[\s\u00a0\u200b]+") for k in sorted(ORD_MAP.keys(), key=len, reverse=True))
    + r")(?![A-Za-zÇĞİÖŞÜçğıöşü])"
)
TURKISH_NUMERAL_PREFIX_WORDS = {
    "bir", "iki", "üç", "dört", "beş", "altı", "yedi", "sekiz", "dokuz",
    "on", "yirmi", "otuz", "kırk", "elli", "altmış", "yetmiş", "seksen", "doksan",
    "yüz", "bin", "milyon", "milyar",
}


def strip_circumflex(s: str) -> str:
    for a, b in [("â", "a"), ("î", "i"), ("û", "u"), ("Â", "A"), ("Î", "I"), ("Û", "U")]:
        s = s.replace(a, b)
    return s


def norm_words(text: str) -> str:
    t = strip_circumflex(text.replace("\u00a0", " "))
    t = re.sub(r"^#+\s*", "", t, flags=re.M)
    t = t.replace("**", "")
    t = t.replace("“", '"').replace("”", '"').replace("‘", "'").replace("’", "'")
    t = re.sub(r"[–—]", "-", t)
    t = re.sub(
        r"^\s*(?:EK\s+|GEÇİCİ\s+)?MADDE\s+[\d/A-Za-zÇĞİÖŞÜçğıöşü]+\s*[-–—]\s*",
        "",
        t,
        flags=re.I,
    )
    t = t.replace("İ", "I")
    t = re.sub(r"\s+([,;.:])", r"\1", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t


def extract_balanced_quotes(text: str) -> list[str]:
    out: list[str] = []
    depth = 0
    buf: list[str] = []
    for ch in text:
        if ch == "“":
            if depth > 0:
                buf.append(ch)
            depth += 1
        elif ch == "”" and depth > 0:
            depth -= 1
            if depth == 0:
                out.append("".join(buf).strip())
                buf = []
            else:
                buf.append(ch)
        elif depth > 0:
            buf.append(ch)
    return out


def split_paragraphs_for_doc(text: str) -> list[dict[str, Any]]:
    raw_lines = [strip_circumflex(ln.strip()) for ln in (text or "").splitlines() if ln.strip()]
    if not raw_lines:
        return []
    has_numbered = any(re.match(r"^\(\d+\)\s", ln) for ln in raw_lines)
    if has_numbered:
        paras: list[dict[str, Any]] = []
        cur_ord: int | None = None
        cur_buf: list[str] = []
        for ln in raw_lines:
            m = re.match(r"^\((\d+)\)\s", ln)
            if m:
                if cur_ord is not None:
                    paras.append({"ordinal": cur_ord, "text": "\n".join(cur_buf), "status": "active"})
                cur_ord = int(m.group(1))
                cur_buf = [ln]
            else:
                if cur_ord is None:
                    cur_ord = 1
                    cur_buf = [ln]
                else:
                    cur_buf.append(ln)
        if cur_ord is not None:
            paras.append({"ordinal": cur_ord, "text": "\n".join(cur_buf), "status": "active"})
        return paras
    paras = []
    cur_buf = []
    for ln in raw_lines:
        is_sub = bool(re.match(r"^(?:[a-zçğıöşü]{1,2}\)|\d+\)|[ivx]+\)|\d+\.\s)", ln, flags=re.I))
        if is_sub and cur_buf:
            cur_buf.append(ln)
        else:
            if cur_buf:
                paras.append({"ordinal": len(paras) + 1, "text": "\n".join(cur_buf), "status": "active"})
            cur_buf = [ln]
    if cur_buf:
        paras.append({"ordinal": len(paras) + 1, "text": "\n".join(cur_buf), "status": "active"})
    return paras


def extract_article_body_from_quote(q: str) -> tuple[str, list[dict[str, Any]]]:
    lines = [re.sub(r"^#+\s*", "", ln).replace("**", "").strip() for ln in q.splitlines() if ln.strip()]
    heading = ""
    body_lines: list[str] = []
    found_madde = False
    for idx, ln in enumerate(lines):
        m = re.match(r"^(?:EK\s+|GEÇİCİ\s+)?MADDE\s+[\d/A-Za-zÇĞİÖŞÜçğıöşü]+\s*[-–—]\s*(.*)$", ln, flags=re.I)
        if m and not found_madde:
            found_madde = True
            rest = m.group(1).strip()
            if rest:
                body_lines.append(rest)
        elif not found_madde and idx == 0 and len(lines) > 1:
            heading = strip_circumflex(ln)
        else:
            body_lines.append(ln)
    if not body_lines:
        body_lines = lines
    return heading, split_paragraphs_for_doc("\n".join(body_lines))


def parse_rg_clause_zero_oracle(
    clause: str, target_article: str, before_status: str, op_prefix: str
) -> tuple[list[dict[str, Any]], str]:
    """Deterministic zero-oracle RG clause parser -> Lean PatchOp list."""
    c_clean = re.sub(r"^\*\*\s*MADDE\s+\d+\s*[-–—]\s*\*\*\s*", "", clause.strip())
    c_clean = re.sub(r"^MADDE\s+\d+\s*[-–—]\s*", "", c_clean)
    if "|---|" in c_clean or "| --- |" in c_clean:
        return (
            [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "embedded_tabular_annex"}],
            "embedded_tabular_annex",
        )
    if "\n\n" in c_clean:
        first_para, tail_block = c_clean.split("\n\n", 1)
    else:
        parts = c_clean.splitlines()
        first_para, tail_block = parts[0], "\n".join(parts[1:])
    first_para_s = first_para.strip()
    first_low = re.sub(r"[\s\u00a0\u200b]+", " ", strip_circumflex(first_para_s.lower())).strip()
    first_quotes = extract_balanced_quotes(first_para_s)
    tail_quotes = extract_balanced_quotes(tail_block)

    if re.search(r"(?m)^\s*(?:1\)|a\))\s", c_clean):
        return (
            [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "omnibus_multi_target_article"}],
            "omnibus_multi_target_article",
        )

    if (
        not first_quotes
        and len(tail_quotes) == 1
        and re.search(r"kanun(?:a|una)\s+(?:.*?\s+)?aşağıdaki\s+(?:ek\s+|geçici\s+)?madde\s+eklenmiştir\.?$", first_low)
        and "değiştirilmiş" not in first_low
        and "kaldırılmış" not in first_low
    ):
        hdg, paras = extract_article_body_from_quote(tail_quotes[0])
        if paras:
            return (
                [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "addArticle", "heading": hdg, "paragraphs": paras}],
                "ok",
            )

    if (
        not first_quotes
        and not tail_quotes
        and re.search(r"maddesi\s+(?:başlığı\s+ile\s+birlikte\s+)?yürürlükten\s+kaldırılmıştır\.?$", first_low)
        and "fıkra" not in first_low
        and "bend" not in first_low
        and "cümle" not in first_low
        and "ve " not in first_low.split("kanunun")[-1]
    ):
        return ([{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "repealArticle"}], "ok")

    if (
        not first_quotes
        and len(tail_quotes) == 1
        and re.search(
            r"maddesi\s+(?:başlığı\s+ile\s+birlikte\s+)?(?:aşağıdaki\s+şekilde\s+değiştirilmiştir|yeniden\s+düzenlenmiştir)\.?$",
            first_low,
        )
        and "fıkra" not in first_low
        and "bend" not in first_low
        and "cümle" not in first_low
    ):
        hdg, paras = extract_article_body_from_quote(tail_quotes[0])
        if paras:
            if before_status == "repealed":
                return (
                    [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "reenactArticle", "heading": hdg, "paragraphs": paras}],
                    "ok",
                )
            return (
                [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "replaceArticle", "newHeading": hdg, "newParagraphs": paras}],
                "ok",
            )

    m_rp = re.search(rf"maddesinin\s+({ORD_RE})\s+fıkrası\s+aşağıdaki\s+şekilde\s+değiştirilmiştir\.?$", first_low)
    if m_rp and not first_quotes and len(tail_quotes) == 1:
        ord_n = ORD_MAP[m_rp.group(1)]
        new_txt = strip_circumflex("\n".join(ln.strip() for ln in tail_quotes[0].splitlines() if ln.strip()))
        return (
            [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "replaceParagraph", "targetParagraph": ord_n, "newText": new_txt}],
            "ok",
        )

    if (
        not first_quotes
        and len(tail_quotes) >= 1
        and re.search(r"maddesine\s+aşağıdaki\s+fıkra(?:lar)?\s+eklenmiştir\.?$", first_low)
        and "değiştirilmiş" not in first_low
        and "kaldırılmış" not in first_low
        and "başlığı" not in first_low
    ):
        ops: list[dict[str, Any]] = []
        idx = 1
        for tq in tail_quotes:
            if re.search(r"(?m)^\s*(?:EK\s+|GEÇİCİ\s+)?MADDE\s+\d+\s*[-–—]", tq, flags=re.I):
                return (
                    [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "embedded_separate_article_in_quote"}],
                    "embedded_separate_article_in_quote",
                )
            for p in split_paragraphs_for_doc(tq):
                ops.append({"opId": f"{op_prefix}:{idx}", "targetArticle": target_article, "kind": "appendParagraph", "newText": p["text"]})
                idx += 1
        if ops:
            return (ops, "ok")

    m_ins_p = re.search(
        rf"maddesine\s+({ORD_RE})\s+fıkrasından\s+sonra\s+gelmek\s+üzere\s+aşağıdaki\s+fıkra\s+eklenmiştir\.?$",
        first_low,
    )
    if m_ins_p and not first_quotes and len(tail_quotes) == 1:
        after_n = ORD_MAP[m_ins_p.group(1)]
        new_txt = strip_circumflex("\n".join(ln.strip() for ln in tail_quotes[0].splitlines() if ln.strip()))
        return (
            [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "insertParagraphAfter", "afterOrdinal": after_n, "newText": new_txt}],
            "ok",
        )

    m_del_p = re.search(rf"maddesinin\s+({ORD_RE})\s+fıkrası\s+yürürlükten\s+kaldırılmıştır\.?$", first_low)
    if m_del_p and not first_quotes and not tail_quotes:
        ord_n = ORD_MAP[m_del_p.group(1)]
        return (
            [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "repealParagraphPreserveSlot", "targetParagraph": ord_n, "markerText": "(Mülga)"}],
            "ok",
        )

    if first_quotes:
        if re.search(
            r"\bbaşlığ|\bcümle|\bbend|\btablo|\bcetvel|\bfıkraları\b|\bfıkrası\s+aşağıdaki|\bfıkrası\s+yürürlükten|\bfıkrasından\s+sonra",
            first_low,
        ):
            return (
                [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "compound_or_subparagraph_clause"}],
                "compound_or_subparagraph_clause",
            )
        has_tail_append = bool(re.search(r"maddeye\s+aşağıdaki\s+fıkra(?:lar)?\s+eklenmiştir\.?$", first_low))
        if tail_quotes and not has_tail_append:
            return (
                [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "unparsed_tail_quote_block"}],
                "unparsed_tail_quote_block",
            )
        # Guard: if the clause mentions `fıkrasın(daki|da|dan|a)` with an ordinal we cannot parse (e.g., >=100 or malformed),
        # fail closed into unsupportedOp rather than risking a wrong-paragraph target!
        for fm in re.finditer(r"((?:\S+\s+){1,4})fıkrasın(?:daki|da|dan|a)\b", first_low):
            prefix_tokens = fm.group(1).strip().split()
            matched_ord = False
            for k in (2, 1):
                if len(prefix_tokens) >= k:
                    cand = " ".join(prefix_tokens[-k:])
                    if cand in ORD_MAP:
                        # Reject if an extra numeral word sits right before `cand` (e.g. "yüz birinci", "bin birinci")
                        if len(prefix_tokens) > k and prefix_tokens[-k - 1] in TURKISH_NUMERAL_PREFIX_WORDS:
                            matched_ord = False
                        else:
                            matched_ord = True
                        break
            if not matched_ord:
                return (
                    [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "unparsed_paragraph_ordinal"}],
                    "unparsed_paragraph_ordinal",
                )
        ops = []
        cur_para: int | None = None
        idx = 1
        token_pat = re.compile(
            rf"(?P<para>(?:{ORD_RE})[\s\u00a0\u200b]+fıkrasın(?:daki|da|dan|a)\b)"
            r"|(?P<repl>“(?P<old>[^”]+)”\s+ibaresi\s+“(?P<new>[^”]+)”\s*(?:şeklinde|olarak)?)"
            r"|(?P<ins_after>“(?P<anc_a>[^”]+)”\s+ibaresinden\s+sonra\s+gelmek\s+üzere\s+“(?P<ins_a>[^”]+)”\s+ibaresi\s+eklen)"
            r"|(?P<ins_before>“(?P<anc_b>[^”]+)”\s+ibaresinden\s+önce\s+gelmek\s+üzere\s+“(?P<ins_b>[^”]+)”\s+ibaresi\s+eklen)"
            r"|(?P<del>“(?P<del_old>[^”]+)”\s+ibaresi\s+(?:madde\s+metninden|fıkra\s+metninden|metinden)\s+çıkarıl)",
            flags=re.I,
        )
        for m in token_pat.finditer(first_para_s):
            if m.group("para"):
                w = re.sub(r"[\s\u00a0\u200b]+", " ", strip_circumflex(m.group("para").lower())).rsplit(" ", 1)[0].strip()
                cur_para = ORD_MAP.get(w)
                if cur_para is None:
                    return (
                        [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "unparsed_paragraph_ordinal"}],
                        "unparsed_paragraph_ordinal",
                    )
            elif m.group("repl"):
                ops.append(
                    {
                        "opId": f"{op_prefix}:{idx}",
                        "targetArticle": target_article,
                        "kind": "replacePhrase",
                        "targetParagraph": cur_para,
                        "oldPhrase": strip_circumflex(m.group("old")),
                        "newPhrase": strip_circumflex(m.group("new")),
                    }
                )
                idx += 1
            elif m.group("ins_after"):
                ops.append(
                    {
                        "opId": f"{op_prefix}:{idx}",
                        "targetArticle": target_article,
                        "kind": "insertPhraseAfter",
                        "targetParagraph": cur_para,
                        "anchorPhrase": strip_circumflex(m.group("anc_a")),
                        "insertedPhrase": strip_circumflex(m.group("ins_a")),
                    }
                )
                idx += 1
            elif m.group("ins_before"):
                ops.append(
                    {
                        "opId": f"{op_prefix}:{idx}",
                        "targetArticle": target_article,
                        "kind": "insertPhraseBefore",
                        "targetParagraph": cur_para,
                        "anchorPhrase": strip_circumflex(m.group("anc_b")),
                        "insertedPhrase": strip_circumflex(m.group("ins_b")),
                    }
                )
                idx += 1
            elif m.group("del"):
                ops.append(
                    {
                        "opId": f"{op_prefix}:{idx}",
                        "targetArticle": target_article,
                        "kind": "deletePhrase",
                        "targetParagraph": cur_para,
                        "oldPhrase": strip_circumflex(m.group("del_old")),
                    }
                )
                idx += 1
        expected_q = sum(2 if o["kind"] in ("replacePhrase", "insertPhraseAfter", "insertPhraseBefore") else 1 for o in ops)
        if ops and expected_q == len(first_quotes):
            if has_tail_append and tail_quotes:
                for tq in tail_quotes:
                    for p in split_paragraphs_for_doc(tq):
                        ops.append({"opId": f"{op_prefix}:{idx}", "targetArticle": target_article, "kind": "appendParagraph", "newText": p["text"]})
                        idx += 1
            return (ops, "ok")

    return (
        [{"opId": f"{op_prefix}:1", "targetArticle": target_article, "kind": "unsupportedOp", "reason": "clause_outside_supported_grammar"}],
        "clause_outside_supported_grammar",
    )


def run_lean_apply_bill(payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    if not TRLAW_BIN.exists():
        raise FileNotFoundError(f"Compiled Lean binary not found: {TRLAW_BIN}")
    proc = subprocess.run(
        [str(TRLAW_BIN), "apply-bill", "--stdin"],
        input=json.dumps(payload, ensure_ascii=False),
        text=True,
        capture_output=True,
        check=False,
    )
    if not proc.stdout.strip():
        raise RuntimeError(f"Lean apply-bill returned empty stdout (rc={proc.returncode}, stderr={proc.stderr})")
    return proc.returncode, json.loads(proc.stdout)


def run_adversarial_suite() -> dict[str, Any]:
    """25 adversarial fail-closed, frame-preservation, teselsul, and broken-citation probes."""
    base_doc = {
        "articles": [
            {
                "articleKey": "5237:m-31",
                "heading": "Yas kucuklugu",
                "status": "active",
                "paragraphs": [
                    {"ordinal": 1, "text": "(1) Oniki yasini doldurmamis cocuklarin ceza sorumlulugu yoktur.", "status": "active"},
                    {"ordinal": 2, "text": "(2) Suc halinde yedi yildan dokuz yila kadar hapis cezasi veya yedi yildan fazla ceza.", "status": "active"},
                    {"ordinal": 3, "text": "(3) Oniki yildan fazla olamaz.", "status": "active"},
                ],
            },
            {
                "articleKey": "5237:m-32",
                "heading": "Akil hastaligi",
                "status": "active",
                "paragraphs": [
                    {"ordinal": 1, "text": "(1) Akil hastaligi nedeniyle ceza verilmez.", "status": "active"}
                ],
            },
            {
                "articleKey": "6100:m-107",
                "heading": "Belirsiz alacak",
                "status": "repealed",
                "paragraphs": [{"ordinal": 1, "text": "(Mulga)", "status": "repealed"}],
            },
        ]
    }
    probes: list[tuple[str, dict[str, Any], str, Any]] = [
        # Fail-closed ambiguity & target checks (expect status=rejected + specific errorCode)
        (
            "ADV-01-ambiguous-phrase-2-matches",
            {"billId": "adv1", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 2, "oldPhrase": "yedi yildan", "newPhrase": "dokuz yildan"}]},
            "rejected",
            "ambiguous_phrase_match",
        ),
        (
            "ADV-02-overlapping-needle-aaa",
            {
                "billId": "adv2",
                "doc": {"articles": [{"articleKey": "X:m-1", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "aaa", "status": "active"}]}]},
                "ops": [{"opId": "o1", "targetArticle": "X:m-1", "kind": "replacePhrase", "targetParagraph": 1, "oldPhrase": "aa", "newPhrase": "bb"}],
            },
            "rejected",
            "ambiguous_phrase_match",
        ),
        (
            "ADV-03-article-wide-ambiguous-across-paragraphs",
            {"billId": "adv3", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": None, "oldPhrase": "ceza", "newPhrase": "yaptirim"}]},
            "rejected",
            "ambiguous_phrase_match",
        ),
        (
            "ADV-04-phrase-not-found",
            {"billId": "adv4", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 1, "oldPhrase": "olmayan ibare", "newPhrase": "yeni"}]},
            "rejected",
            "phrase_not_found",
        ),
        (
            "ADV-05-empty-needle",
            {"billId": "adv5", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 1, "oldPhrase": "", "newPhrase": "x"}]},
            "rejected",
            "empty_needle",
        ),
        (
            "ADV-06-missing-target-article",
            {"billId": "adv6", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-999", "kind": "repealArticle"}]},
            "rejected",
            "target_article_not_found",
        ),
        (
            "ADV-07-missing-target-paragraph",
            {"billId": "adv7", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replaceParagraph", "targetParagraph": 9, "newText": "x"}]},
            "rejected",
            "target_paragraph_not_found",
        ),
        (
            "ADV-08-duplicate-article-key",
            {"billId": "adv8", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "addArticle", "heading": "dup", "paragraphs": [{"ordinal": 1, "text": "x", "status": "active"}]}]},
            "rejected",
            "duplicate_article_key",
        ),
        (
            "ADV-09-repeal-already-repealed",
            {"billId": "adv9", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "6100:m-107", "kind": "repealArticle"}]},
            "rejected",
            "article_already_repealed",
        ),
        (
            "ADV-10-edit-repealed-article",
            {"billId": "adv10", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "6100:m-107", "kind": "appendParagraph", "newText": "x"}]},
            "rejected",
            "article_already_repealed",
        ),
        (
            "ADV-11-reenact-active-article",
            {"billId": "adv11", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "reenactArticle", "heading": "h", "paragraphs": [{"ordinal": 1, "text": "x", "status": "active"}]}]},
            "rejected",
            "article_not_repealed",
        ),
        (
            "ADV-12-invalid-after-ordinal",
            {"billId": "adv12", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "insertParagraphAfter", "afterOrdinal": 10, "newText": "x"}]},
            "rejected",
            "invalid_after_ordinal",
        ),
        (
            "ADV-13-unsupported-op-fail-closed",
            {"billId": "adv13", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "unsupportedOp", "reason": "omnibus_clause"}]},
            "rejected",
            "unsupported_operation",
        ),
        (
            "ADV-14-delete-ambiguous-phrase",
            {"billId": "adv14", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "deletePhrase", "targetParagraph": 2, "oldPhrase": "yedi yildan"}]},
            "rejected",
            "ambiguous_phrase_match",
        ),
        (
            "ADV-15-insert-after-ambiguous-anchor",
            {"billId": "adv15", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "insertPhraseAfter", "targetParagraph": 2, "anchorPhrase": "yedi yildan", "insertedPhrase": "x"}]},
            "rejected",
            "ambiguous_phrase_match",
        ),
        (
            "ADV-16-insert-before-missing-anchor",
            {"billId": "adv16", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "insertPhraseBefore", "targetParagraph": 1, "anchorPhrase": "bulunmayan_ibare", "insertedPhrase": "x"}]},
            "rejected",
            "phrase_not_found",
        ),
        (
            "ADV-17-second-op-fails-aborts-whole-bill",
            {
                "billId": "adv17",
                "doc": base_doc,
                "ops": [
                    {"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 3, "oldPhrase": "Oniki yildan", "newPhrase": "Onbes yildan"},
                    {"opId": "o2", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 2, "oldPhrase": "yedi yildan", "newPhrase": "x"},
                ],
            },
            "rejected",
            "ambiguous_phrase_match",
        ),
        # Positive structural checks: frame preservation, teselsul shift, broken citation detection, reenactment, punctuation spacing
        (
            "ADV-18-frame-preservation-sibling-article",
            {"billId": "adv18", "doc": base_doc, "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 3, "oldPhrase": "Oniki yildan", "newPhrase": "Onbes yildan"}]},
            "applied_frame_m32",
            None,
        ),
        (
            "ADV-19-teselsul-insert-shifts-citations",
            {
                "billId": "adv19",
                "doc": base_doc,
                "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "insertParagraphAfter", "afterOrdinal": 1, "newText": "(Yeni 2) Ek fikra."}],
                "inboundCitations": [
                    {"citationId": "c1", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 1},
                    {"citationId": "c2", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 2},
                    {"citationId": "c3", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 3},
                ],
            },
            "applied_shifted_2_and_3",
            None,
        ),
        (
            "ADV-20-repeal-preserve-slot-no-shift",
            {
                "billId": "adv20",
                "doc": base_doc,
                "ops": [{"opId": "o1", "targetArticle": "5237:m-31", "kind": "repealParagraphPreserveSlot", "targetParagraph": 2, "markerText": "(Mulga)"}],
                "inboundCitations": [
                    {"citationId": "c2", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 2},
                    {"citationId": "c3", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 3},
                ],
            },
            "applied_repeal_slot_only_c2_broken",
            None,
        ),
        (
            "ADV-21-repeal-article-breaks-citation",
            {
                "billId": "adv21",
                "doc": base_doc,
                "ops": [{"opId": "o1", "targetArticle": "5237:m-32", "kind": "repealArticle"}],
                "inboundCitations": [{"citationId": "c_art", "sourceArticle": "5271:m-223", "targetArticle": "5237:m-32", "targetParagraph": None}],
            },
            "applied_article_repealed_cit",
            None,
        ),
        (
            "ADV-22-reenact-repealed-article",
            {
                "billId": "adv22",
                "doc": base_doc,
                "ops": [{"opId": "o1", "targetArticle": "6100:m-107", "kind": "reenactArticle", "heading": "Yeniden", "paragraphs": [{"ordinal": 1, "text": "(1) Yeni hukum.", "status": "active"}]}],
            },
            "applied_reenacted_active",
            None,
        ),
        (
            "ADV-23-punctuation-comma-no-leading-space",
            {
                "billId": "adv23",
                "doc": {"articles": [{"articleKey": "5275:m-66", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "agir hastalik halinde.", "status": "active"}]}]},
                "ops": [{"opId": "o1", "targetArticle": "5275:m-66", "kind": "insertPhraseAfter", "targetParagraph": 1, "anchorPhrase": "agir hastalik", "insertedPhrase": ", salgin hastalik"}],
            },
            "applied_exact_comma_text",
            "agir hastalik, salgin hastalik halinde.",
        ),
        (
            "ADV-24-unknown-json-field-rejected",
            {"billId": "adv24", "doc": base_doc, "ops": [], "rogueField": 123},
            "schema_error",
            "unknown_or_unsupported_field:rogueField",
        ),
        (
            "ADV-25-provenance-trace-exact-order",
            {
                "billId": "adv25",
                "doc": base_doc,
                "ops": [
                    {"opId": "step-A", "targetArticle": "5237:m-31", "kind": "replacePhrase", "targetParagraph": 3, "oldPhrase": "Oniki yildan", "newPhrase": "Onbes yildan"},
                    {"opId": "step-B", "targetArticle": "5237:m-31", "kind": "appendParagraph", "newText": "(4) Yeni fikra."},
                ],
            },
            "applied_trace_exact",
            ["step-A", "step-B"],
        ),
        (
            "ADV-26-multiop-append-then-repealShift-detects-broken",
            {
                "billId": "adv26",
                "doc": {"articles": [{"articleKey": "5237:m-1", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "A", "status": "active"}, {"ordinal": 2, "text": "B", "status": "active"}]}]},
                "ops": [
                    {"opId": "o1", "targetArticle": "5237:m-1", "kind": "appendParagraph", "newText": "C"},
                    {"opId": "o2", "targetArticle": "5237:m-1", "kind": "repealParagraphShift", "targetParagraph": 1},
                ],
                "inboundCitations": [
                    {"citationId": "c1", "sourceArticle": "5237:m-2", "targetArticle": "5237:m-1", "targetParagraph": 1},
                    {"citationId": "c2", "sourceArticle": "5237:m-2", "targetArticle": "5237:m-1", "targetParagraph": 2},
                ],
            },
            "applied_broken_set",
            {("c1", "target_paragraph_repealed", 1, None), ("c2", "target_paragraph_shifted", 2, 1)},
        ),
        (
            "ADV-27-multiop-double-insert-composes-3-to-5",
            {
                "billId": "adv27",
                "doc": base_doc,
                "ops": [
                    {"opId": "i1", "targetArticle": "5237:m-31", "kind": "insertParagraphAfter", "afterOrdinal": 1, "newText": "X"},
                    {"opId": "i2", "targetArticle": "5237:m-31", "kind": "insertParagraphAfter", "afterOrdinal": 1, "newText": "Y"},
                ],
                "inboundCitations": [
                    {"citationId": "c3", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 3},
                ],
            },
            "applied_broken_set",
            {("c3", "target_paragraph_shifted", 3, 5)},
        ),
        (
            "ADV-28-repeal-then-reenact-no-false-positive",
            {
                "billId": "adv28",
                "doc": base_doc,
                "ops": [
                    {"opId": "r1", "targetArticle": "5237:m-32", "kind": "repealArticle"},
                    {"opId": "r2", "targetArticle": "5237:m-32", "kind": "reenactArticle", "heading": "Yeniden", "paragraphs": [{"ordinal": 1, "text": "(1) Yeni.", "status": "active"}]},
                ],
                "inboundCitations": [
                    {"citationId": "c_art", "sourceArticle": "5271:m-223", "targetArticle": "5237:m-32", "targetParagraph": None},
                ],
            },
            "applied_broken_set",
            set(),
        ),
        (
            "ADV-29-replaceArticle-dropping-paragraph-flags-broken",
            {
                "billId": "adv29",
                "doc": base_doc,
                "ops": [
                    {"opId": "ra1", "targetArticle": "5237:m-31", "kind": "replaceArticle", "newHeading": "", "newParagraphs": [{"ordinal": 1, "text": "(1) Tek.", "status": "active"}]},
                ],
                "inboundCitations": [
                    {"citationId": "c3", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 3},
                ],
            },
            "applied_broken_set",
            {("c3", "target_paragraph_repealed", 3, None)},
        ),
        (
            "ADV-30-duplicate-article-key-rejected",
            {
                "billId": "adv30",
                "doc": {"articles": [
                    {"articleKey": "A", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "x", "status": "active"}]},
                    {"articleKey": "A", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "y", "status": "active"}]},
                ]},
                "ops": [],
            },
            "schema_error",
            "duplicate_article_key_in_doc:A",
        ),
        (
            "ADV-31-duplicate-paragraph-ordinal-rejected",
            {
                "billId": "adv31",
                "doc": {"articles": [
                    {"articleKey": "A", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "x", "status": "active"}, {"ordinal": 1, "text": "y", "status": "active"}]},
                ]},
                "ops": [],
            },
            "schema_error",
            "duplicate_paragraph_ordinal:1",
        ),
        (
            "ADV-32-unknown-doc-field-rejected",
            {"billId": "adv32", "doc": {"articles": [], "rogueDocField": 1}, "ops": []},
            "schema_error",
            "unknown_or_unsupported_field:rogueDocField",
        ),
        (
            "ADV-33-replace-repealed-paragraph-rejected",
            {
                "billId": "adv33",
                "doc": {"articles": [{"articleKey": "A", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "(Mulga)", "status": "repealed"}]}]},
                "ops": [{"opId": "o1", "targetArticle": "A", "kind": "replaceParagraph", "targetParagraph": 1, "newText": "Dirildi"}],
            },
            "rejected",
            "paragraph_already_repealed",
        ),
        (
            "ADV-34-replaceArticle-repealed-article-rejected",
            {
                "billId": "adv34",
                "doc": base_doc,
                "ops": [{"opId": "o1", "targetArticle": "6100:m-107", "kind": "replaceArticle", "newHeading": "X", "newParagraphs": [{"ordinal": 1, "text": "Dirildi", "status": "active"}]}],
            },
            "rejected",
            "article_already_repealed",
        ),
        (
            "ADV-35-insertParagraphAfter-missing-gap-ordinal-rejected",
            {
                "billId": "adv35",
                "doc": {"articles": [{"articleKey": "A", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "p1", "status": "active"}, {"ordinal": 3, "text": "p3", "status": "active"}]}]},
                "ops": [{"opId": "o1", "targetArticle": "A", "kind": "insertParagraphAfter", "afterOrdinal": 2, "newText": "X"}],
            },
            "rejected",
            "invalid_after_ordinal",
        ),
        (
            "ADV-40-moveParagraphSlot-occupied-slot-rejected",
            {
                "billId": "adv40",
                "doc": {"articles": [{"articleKey": "5237:m-10", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "F1", "status": "active"}, {"ordinal": 2, "text": "F2", "status": "active"}, {"ordinal": 3, "text": "F3", "status": "active"}]}]},
                "ops": [
                    {"opId": "m1", "targetArticle": "5237:m-10", "kind": "moveParagraphSlot", "fromOrdinal": 2, "toOrdinal": 3},
                    {"opId": "m2", "targetArticle": "5237:m-10", "kind": "moveParagraphSlot", "fromOrdinal": 3, "toOrdinal": 4},
                ],
            },
            "rejected",
            "target_slot_occupied",
        ),
        (
            "ADV-41-silent-target-shift-with-unrelated-citing-edit",
            {
                "billId": "adv41",
                "doc": {
                    "articles": [
                        {"articleKey": "5237:m-31", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "Birinci.", "status": "active"}, {"ordinal": 2, "text": "Ikinci.", "status": "active"}]},
                        {"articleKey": "5275:m-107", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "5237 m. 31/2 uygulanir; eski sure on gundur.", "status": "active"}]},
                    ]
                },
                "ops": [
                    {"opId": "s1", "targetArticle": "5237:m-31", "kind": "insertParagraphAfter", "afterOrdinal": 1, "newText": "Yeni ikinci."},
                    {"opId": "s2", "targetArticle": "5275:m-107", "kind": "replacePhrase", "targetParagraph": 1, "oldPhrase": "on gundur", "newPhrase": "yirmi gundur"},
                ],
                "inboundCitations": [
                    {"citationId": "c_stale", "sourceArticle": "5275:m-107", "targetArticle": "5237:m-31", "targetParagraph": 2},
                ],
            },
            "applied_broken_set",
            {("c_stale", "target_paragraph_shifted", 2, 3)},
        ),
    ]

    passed = 0
    failures: list[str] = []
    for pid, payload, expect_mode, expect_val in probes:
        rc, out = run_lean_apply_bill(payload)
        ok = False
        if expect_mode == "rejected":
            ok = rc == 2 and out.get("status") == "rejected" and out.get("errorCode") == expect_val
        elif expect_mode == "schema_error":
            ok = rc == 1 and out.get("status") == "error" and out.get("error") == expect_val
        elif expect_mode == "applied_frame_m32":
            arts = {a["articleKey"]: a for a in out.get("doc", {}).get("articles", [])}
            ok = (
                rc == 0
                and arts["5237:m-32"] == base_doc["articles"][1]
                and arts["5237:m-31"]["paragraphs"][0] == base_doc["articles"][0]["paragraphs"][0]
                and "Onbes yildan" in arts["5237:m-31"]["paragraphs"][2]["text"]
            )
        elif expect_mode == "applied_shifted_2_and_3":
            bc = {(b["citationId"], b["reason"], b["oldOrdinal"], b["newOrdinal"]) for b in out.get("brokenCitations", [])}
            ok = rc == 0 and bc == {
                ("c2", "target_paragraph_shifted", 2, 3),
                ("c3", "target_paragraph_shifted", 3, 4),
            }
        elif expect_mode == "applied_broken_set":
            bc = {(b["citationId"], b["reason"], b["oldOrdinal"], b["newOrdinal"]) for b in out.get("brokenCitations", [])}
            ok = rc == 0 and bc == expect_val
        elif expect_mode == "applied_repeal_slot_only_c2_broken":
            bc = [(b["citationId"], b["reason"]) for b in out.get("brokenCitations", [])]
            ok = rc == 0 and bc == [("c2", "target_paragraph_repealed")]
        elif expect_mode == "applied_article_repealed_cit":
            bc = [(b["citationId"], b["reason"]) for b in out.get("brokenCitations", [])]
            ok = rc == 0 and bc == [("c_art", "target_article_repealed")]
        elif expect_mode == "applied_reenacted_active":
            arts = {a["articleKey"]: a for a in out.get("doc", {}).get("articles", [])}
            ok = rc == 0 and arts["6100:m-107"]["status"] == "active"
        elif expect_mode == "applied_exact_comma_text":
            txt = out.get("doc", {}).get("articles", [{}])[0].get("paragraphs", [{}])[0].get("text")
            ok = rc == 0 and txt == expect_val
        elif expect_mode == "applied_trace_exact":
            trace_ids = [s["opId"] for s in out.get("trace", [])]
            ok = rc == 0 and trace_ids == expect_val
        if ok:
            passed += 1
        else:
            failures.append(f"{pid}: unexpected rc={rc} out={out}")

    # ADV-36: Compound Turkish multi-word ordinals (on üçüncü=13, on altıncı=16, yirmi birinci=21)
    # on a 21-paragraph article where every paragraph contains "eski" — MUST edit ONLY exact target!
    synth_paras = [{"ordinal": i, "text": f"({i}) eski metin {i}.", "status": "active"} for i in range(1, 22)]
    compound_cases = [
        ("on üçüncü", 13),
        ("on altıncı", 16),
        ("yirmi birinci", 21),
    ]
    comp_ok = True
    for ord_phrase, expected_ord in compound_cases:
        clause = f"MADDE 1- 5237 sayılı Kanunun 1 inci maddesinin {ord_phrase} fıkrasında yer alan “eski” ibaresi “yeni” şeklinde değiştirilmiştir."
        ops, reason = parse_rg_clause_zero_oracle(clause, "5237:m-1", "active", f"synth-{expected_ord}")
        if reason != "ok" or len(ops) != 1 or ops[0].get("targetParagraph") != expected_ord:
            comp_ok = False
            failures.append(f"ADV-36-compound-ordinal-{expected_ord}: parsed ops={ops}, reason={reason}")
            continue
        rc, out = run_lean_apply_bill({
            "billId": f"adv36-{expected_ord}",
            "doc": {"articles": [{"articleKey": "5237:m-1", "heading": "", "status": "active", "paragraphs": synth_paras}]},
            "ops": ops,
        })
        if rc != 0 or out.get("status") != "applied":
            comp_ok = False
            failures.append(f"ADV-36-compound-ordinal-{expected_ord}: lean rc={rc} out={out}")
            continue
        out_paras = out["doc"]["articles"][0]["paragraphs"]
        changed = [p["ordinal"] for p, b in zip(out_paras, synth_paras) if p["text"] != b["text"]]
        if changed != [expected_ord]:
            comp_ok = False
            failures.append(f"ADV-36-compound-ordinal-{expected_ord}: changed={changed}")
    if comp_ok:
        passed += 1

    # ADV-37: Double-space and NBSP inside compound ordinal ("on  üçüncü", "on\u00a0üçüncü") -> MUST resolve to 13, NEVER 3!
    ws_ok = True
    for variant in ("on  üçüncü", "on\u00a0üçüncü"):
        clause = f"MADDE 1- 5237 sayılı Kanunun 1 inci maddesinin {variant} fıkrasında yer alan “eski” ibaresi “yeni” şeklinde değiştirilmiştir."
        ops, reason = parse_rg_clause_zero_oracle(clause, "5237:m-1", "active", "synth-ws-13")
        if reason != "ok" or len(ops) != 1 or ops[0].get("targetParagraph") != 13:
            ws_ok = False
            failures.append(f"ADV-37-ws-ordinal-{variant!r}: parsed ops={ops}, reason={reason}")
    if ws_ok:
        passed += 1

    # ADV-38: Out-of-range compound ordinals ("bin birinci", "yüz birinci") -> MUST fail closed into unsupportedOp, NEVER 1!
    oor_ok = True
    for bad_ord in ("bin birinci", "yüz birinci"):
        clause = f"MADDE 1- 5237 sayılı Kanunun 1 inci maddesinin {bad_ord} fıkrasında yer alan “eski” ibaresi “yeni” şeklinde değiştirilmiştir."
        ops, reason = parse_rg_clause_zero_oracle(clause, "5237:m-1", "active", "synth-oor")
        if reason != "unparsed_paragraph_ordinal" or ops[0].get("kind") != "unsupportedOp":
            oor_ok = False
            failures.append(f"ADV-38-oor-ordinal-{bad_ord!r}: parsed ops={ops}, reason={reason}")
    if oor_ok:
        passed += 1

    # ADV-39: Inflected suffix "fıkrasındaki" with out-of-range compound ordinals ("yüz birinci fıkrasındaki", "bin birinci fıkrasındaki") -> MUST fail closed!
    oor_daki_ok = True
    for bad_ord in ("yüz birinci", "bin birinci"):
        clause = f"MADDE 1- 5237 sayılı Kanunun 1 inci maddesinin {bad_ord} fıkrasındaki “eski” ibaresi “yeni” şeklinde değiştirilmiştir."
        ops, reason = parse_rg_clause_zero_oracle(clause, "5237:m-1", "active", "synth-oor-daki")
        if reason != "unparsed_paragraph_ordinal" or ops[0].get("kind") != "unsupportedOp":
            oor_daki_ok = False
            failures.append(f"ADV-39-oor-daki-{bad_ord!r}: parsed ops={ops}, reason={reason}")
    if oor_daki_ok:
        passed += 1

    # ADV-42: Ordered multi-move (3->4 then 2->3) succeeds preserving both paragraphs and exact ordinal maps!
    rc42, out42 = run_lean_apply_bill({
        "billId": "adv42",
        "doc": {"articles": [{"articleKey": "5237:m-10", "heading": "", "status": "active", "paragraphs": [{"ordinal": 1, "text": "F1", "status": "active"}, {"ordinal": 2, "text": "F2", "status": "active"}, {"ordinal": 3, "text": "F3", "status": "active"}]}]},
        "ops": [
            {"opId": "m1", "targetArticle": "5237:m-10", "kind": "moveParagraphSlot", "fromOrdinal": 3, "toOrdinal": 4},
            {"opId": "m2", "targetArticle": "5237:m-10", "kind": "moveParagraphSlot", "fromOrdinal": 2, "toOrdinal": 3},
        ],
    })
    p42 = {p["ordinal"]: p["text"] for p in out42.get("doc", {}).get("articles", [{}])[0].get("paragraphs", [])} if rc42 == 0 else {}
    m42 = {(m["oldOrdinal"], m["newOrdinal"]) for m in out42.get("ordinalMaps", [])} if rc42 == 0 else set()
    if rc42 == 0 and out42.get("status") == "applied" and p42 == {1: "F1", 3: "F2", 4: "F3"} and m42 == {(2, 3), (3, 4)}:
        passed += 1
    else:
        failures.append(f"ADV-42-ordered-multi-move: unexpected rc={rc42} p42={p42} m42={m42}")

    return {"total": len(probes) + 5, "passed": passed, "failures": failures}


def run_benchmark() -> dict[str, Any]:
    bench = json.loads(BENCHMARK_PATH.read_text(encoding="utf-8"))
    laws = bench["laws"]

    total_clauses = 0
    unique_clause_texts: set[str] = set()
    supported_clauses = 0
    unsupported_clauses = 0
    supported_ops = 0
    op_kind_counts: Counter[str] = Counter()
    unsupported_reasons: Counter[str] = Counter()

    supported_batch: list[dict[str, Any]] = []
    supported_meta: list[dict[str, Any]] = []
    per_law_stats: list[dict[str, Any]] = []

    for law in laws:
        lno = law["amendingLaw"]
        law_total = 0
        law_sup = 0
        law_unsup = 0
        for cl in law["clauses"]:
            total_clauses += 1
            unique_clause_texts.add(cl["rgClauseText"].strip())
            law_total += 1
            target_art = cl["targetArticle"]
            b_status = cl["beforeStatus"]
            mkey = cl["amendingArticle"]
            ops, reason = parse_rg_clause_zero_oracle(cl["rgClauseText"], target_art, b_status, f"{lno}/{mkey}")
            if ops[0]["kind"] == "unsupportedOp":
                unsupported_clauses += 1
                law_unsup += 1
                unsupported_reasons[reason] += 1
                continue
            supported_clauses += 1
            law_sup += 1
            supported_ops += len(ops)
            for o in ops:
                op_kind_counts[o["kind"]] += 1
            before_paras = [] if cl["beforeText"] is None else split_paragraphs_for_doc(cl["beforeText"])
            articles = (
                []
                if cl["beforeText"] is None
                else [
                    {
                        "articleKey": target_art,
                        "heading": "",
                        "status": b_status,
                        "paragraphs": before_paras,
                    }
                ]
            )
            supported_batch.append({"billId": f"{lno}:{mkey}:{target_art}", "doc": {"articles": articles}, "ops": ops})
            supported_meta.append(
                {
                    "amendingLaw": lno,
                    "amendingArticle": mkey,
                    "targetArticle": target_art,
                    "expectedAfterStatus": cl["expectedAfterStatus"],
                    "expectedAfterNorm": cl["expectedAfterNorm"],
                    "beforeParagraphs": before_paras,
                    "ops": ops,
                    "opKinds": [o["kind"] for o in ops],
                    "opCount": len(ops),
                }
            )
        per_law_stats.append(
            {
                "amendingLaw": lno,
                "rgDate": law["rgDate"],
                "rgSayi": law["rgSayi"],
                "rgDocSha256": law["rgDocSha256"],
                "totalClauses": law_total,
                "supportedClauses": law_sup,
                "unsupportedClauses": law_unsup,
            }
        )

    rc, lean_out = run_lean_apply_bill({"batch": supported_batch})
    if rc != 0 or lean_out.get("status") != "ok":
        raise RuntimeError(f"Lean batch apply-bill failed: rc={rc}, status={lean_out.get('status')}")

    applied_clauses = 0
    exact_clauses = 0
    mismatch_clauses = 0
    applied_ops = 0
    exact_ops = 0
    measured_wrong_targets = 0
    rejected_codes: Counter[str] = Counter()
    mismatches_detail: list[dict[str, Any]] = []

    for r_item, meta in zip(lean_out["results"], supported_meta):
        if r_item["status"] != "applied":
            rejected_codes[r_item.get("errorCode", "unknown")] += 1
            continue
        applied_clauses += 1
        applied_ops += meta["opCount"]
        out_arts = r_item["doc"]["articles"]
        art_out = out_arts[0]
        # Measure frame & target integrity directly on every applied bill!
        if len(out_arts) != 1 or art_out["articleKey"] != meta["targetArticle"]:
            measured_wrong_targets += 1
        else:
            targeted_paras = {o.get("targetParagraph") for o in meta["ops"] if o.get("targetParagraph") is not None}
            if targeted_paras and all(o["kind"] in ("replacePhrase", "deletePhrase", "insertPhraseAfter", "insertPhraseBefore", "appendPhrase", "replaceParagraph") for o in meta["ops"]):
                before_by_ord = {p["ordinal"]: p["text"] for p in meta["beforeParagraphs"]}
                changed_ords = {p["ordinal"] for p in art_out["paragraphs"] if before_by_ord.get(p["ordinal"]) != p["text"]}
                if not changed_ords.issubset(targeted_paras):
                    measured_wrong_targets += 1
        if meta["expectedAfterStatus"] == "repealed":
            matched = art_out["status"] == "repealed"
        else:
            got = norm_words("\n".join(p["text"] for p in art_out["paragraphs"] if p["status"] == "active"))
            matched = got == meta["expectedAfterNorm"]
        if matched:
            exact_clauses += 1
            exact_ops += meta["opCount"]
        else:
            mismatch_clauses += 1
            mismatches_detail.append(
                {
                    "amendingLaw": meta["amendingLaw"],
                    "amendingArticle": meta["amendingArticle"],
                    "targetArticle": meta["targetArticle"],
                    "opKinds": meta["opKinds"],
                }
            )

    adv = run_adversarial_suite()
    bench_sha = hashlib.sha256(BENCHMARK_PATH.read_bytes()).hexdigest()

    return {
        "schemaVersion": "1.1.0",
        "benchmarkFile": "benchmarks/legislative_patch_50_rg_laws.json",
        "benchmarkSha256": bench_sha,
        "scopeNote": (
            "Zero-oracle evaluation of TrLaw.LegislativePatch (`lake exe trlaw apply-bill --stdin`) "
            "against 50 real Official Gazette (Resmi Gazete) amending laws (2005-2026, FSEK Art. 31 public domain). "
            "Target article key and pre-amendment text come from the benchmark record; patch operations are parsed "
            "strictly from Official Gazette amending clause text without inspecting expected after-texts. "
            "Clauses outside the supported formal grammar (omnibus multi-target articles, bent/sentence/heading "
            "compound clauses, tabular annexes) are explicitly classified as unsupportedOp and accounted for separately. "
            "Operation-level exact count sums atomic operations inside clauses whose final normalized article text matches "
            "the independent after-state verbatim. silentWrongTargetMisapplications is measured live across all applied clauses."
        ),
        "summary": {
            "amendingLawsCount": len(laws),
            "totalRgClauses": total_clauses,
            "uniqueRgClauseTexts": len(unique_clause_texts),
            "totalOperationsAttempted": supported_ops + unsupported_clauses,
            "supportedClauses": supported_clauses,
            "supportedAtomicOperations": supported_ops,
            "unsupportedPlaceholderClauses": unsupported_clauses,
            "leanAppliedClauses": applied_clauses,
            "leanAppliedOperations": applied_ops,
            "leanFailClosedRejectedClauses": sum(rejected_codes.values()),
            "exactMatchAppliedClauses": exact_clauses,
            "exactMatchAppliedClauseRate": round(exact_clauses / applied_clauses, 6) if applied_clauses else 0.0,
            "exactMatchAppliedOperations": exact_ops,
            "exactMatchAppliedOperationRate": round(exact_ops / applied_ops, 6) if applied_ops else 0.0,
            "appliedTextMismatches": mismatch_clauses,
            "silentWrongTargetMisapplications": measured_wrong_targets,
            "adversarialSuiteTotal": adv["total"],
            "adversarialSuitePassed": adv["passed"],
        },
        "supportedOpKindBreakdown": dict(sorted(op_kind_counts.items())),
        "unsupportedReasonBreakdown": dict(sorted(unsupported_reasons.items())),
        "failClosedRejectionBreakdown": dict(sorted(rejected_codes.items())),
        "appliedMismatches": mismatches_detail,
        "adversarialSuite": adv,
        "laws": per_law_stats,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict zero-drift CI verification mode.")
    args = parser.parse_args()

    report = run_benchmark()
    s = report["summary"]

    if report["adversarialSuite"]["failures"]:
        print("ERROR: Adversarial suite failures:", file=sys.stderr)
        for f in report["adversarialSuite"]["failures"]:
            print("  -", f, file=sys.stderr)
        return 1

    if s["amendingLawsCount"] < 50 or s["totalOperationsAttempted"] < 1000:
        print(f"ERROR: Benchmark below scale threshold: {s}", file=sys.stderr)
        return 1

    if s["exactMatchAppliedClauseRate"] < 0.99:
        print(f"ERROR: Exact match rate below 99%: {s['exactMatchAppliedClauseRate']}", file=sys.stderr)
        return 1

    if args.check:
        if not RESULT_PATH.exists():
            print(f"ERROR: Missing committed result file {RESULT_PATH}", file=sys.stderr)
            return 1
        committed = json.loads(RESULT_PATH.read_text(encoding="utf-8"))
        if committed != report:
            print("ERROR: Drift detected between live Lean apply-bill run and results/legislative_patch_eval.json", file=sys.stderr)
            return 1
    else:
        RESULT_PATH.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    print(
        f"OK: Legislative patch compiler verified ({s['amendingLawsCount']} RG laws, "
        f"{s['totalRgClauses']} clauses / {s['totalOperationsAttempted']} ops; "
        f"supported applied {s['exactMatchAppliedClauses']}/{s['leanAppliedClauses']} "
        f"[{s['exactMatchAppliedClauseRate']*100:.2f}%], ops {s['exactMatchAppliedOperations']}/{s['leanAppliedOperations']} "
        f"[{s['exactMatchAppliedOperationRate']*100:.2f}%], "
        f"{s['leanFailClosedRejectedClauses']} fail-closed rejected, "
        f"{s['unsupportedPlaceholderClauses']} unsupported, "
        f"wrong-target {s['silentWrongTargetMisapplications']}, "
        f"adversarial {s['adversarialSuitePassed']}/{s['adversarialSuiteTotal']})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

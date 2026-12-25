#!/usr/bin/env python3
"""Mevzuat Derlemesi icin yururluk tarihi 1 gun kaydirma mutasyon testi.

Sentetik mevzuat gecmislerinde bir degisikligin yururluk tarihini +1 gun
geciktirerek veya -1 gun one cekerek denetimin duyarliligini sinar:

1. Derlenmis Lean 4 `trlaw apply-bill --stdin` (`TrLaw.LegislativePatch`)
   ikilisini her tarihli degisiklik adimi icin dogrudan cagirir; golge bir
   metin yamayicisi kurmaz.
2. Cok adimli sentetik gecmislerde (ornegin sure 10 -> 15 -> 20 gun) yalniz
   bir degisikligin yururluk tarihi +/-1 gun kaydirildiginda:
   - Son konsolide metnin iki gecmiste de birebir ayni kaldigini (yalniz son
     metin denetiminin tarih kaymasini kacirdigini),
   - Sinir tarihinde dogru ve bozulmus gecmislerin farkli metin, farkli kural
     parametresi ve farkli hukuki sonuc urettigini ve tarih farkinin acikca
     raporlandigini,
   - Etkilenmeyen onceki, ara ve sonraki tarihlerde her iki gecmisin birebir
     ayni sonucu verdigini dogrular.
3. Ek olarak cok maddeli cerceve korunumu + kirik atif zamanlamasi, kronolojik
   ters cevirmede kapali-hata reddi, artik yil / ay / yil donumu takvim
   sinirlari, duyarsiz kontrol sorgusu ve gercek `trlaw temporal-diff --stdin`
   (`TrLaw.TemporalDiff`) uzerinde kaydirilmis beklenti (`expected`) ile sinirli
   bir proxy sinir kontrolu yurutur (kaynak duzeyi `TemporalDiff.lean` mutasyonu
   degildir; ortamda `lean`/`lake` olmadigindan onceden derlenmis ikili kullanilir).

Kullanim:
    python3 tools/test_effective_date_mutations.py
    python3 tools/test_effective_date_mutations.py --report
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import subprocess
import sys
import unittest
from dataclasses import dataclass, field
from datetime import date, timedelta
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
TRLAW_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "trlaw"

DURATION_DAYS_RE = re.compile(r"\b(\d+)\s+gun\b", flags=re.IGNORECASE)


@dataclass(frozen=True)
class DatedAmendment:
    """Belirli bir yururluk tarihine bagli Lean PatchOp degisiklik adimi."""

    amendment_id: str
    law_label: str
    effective_date: date
    ops: tuple[dict[str, Any], ...]
    inbound_citations: tuple[dict[str, Any], ...] = field(default_factory=tuple)


@dataclass(frozen=True)
class SyntheticStatuteHistory:
    """Baslangic belgesi ve tarihli degisiklik zincirinden olusan sentetik gecmis."""

    history_id: str
    initial_doc: dict[str, Any]
    amendments: tuple[DatedAmendment, ...]
    inbound_citations: tuple[dict[str, Any], ...] = field(default_factory=tuple)


def run_trlaw_json(subcommand: str, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    """Derlenmis Lean 4 `trlaw` ikilisini `--stdin` uzerinden deterministik cagirir."""
    if not TRLAW_BIN.exists():
        raise FileNotFoundError(f"Derlenmis Lean ikilisi bulunamadi: {TRLAW_BIN}")
    proc = subprocess.run(
        [str(TRLAW_BIN), subcommand, "--stdin"],
        input=json.dumps(payload, ensure_ascii=False),
        capture_output=True,
        text=True,
        check=False,
    )
    lines = (proc.stdout or "").strip().splitlines()
    raw = lines[-1] if lines else "{}"
    return proc.returncode, json.loads(raw)


def mutate_effective_date(
    history: SyntheticStatuteHistory,
    amendment_index: int,
    delta_days: int,
) -> SyntheticStatuteHistory:
    """Yalniz `amendment_index` sirasindaki degisikligin yururluk tarihini kaydirir."""
    if not (0 <= amendment_index < len(history.amendments)):
        raise IndexError(f"Gecersiz degisiklik sirasi: {amendment_index}")
    mutated_list = list(history.amendments)
    target = mutated_list[amendment_index]
    mutated_list[amendment_index] = DatedAmendment(
        amendment_id=target.amendment_id,
        law_label=target.law_label,
        effective_date=target.effective_date + timedelta(days=delta_days),
        ops=target.ops,
        inbound_citations=target.inbound_citations,
    )
    sign = "+" if delta_days >= 0 else ""
    return SyntheticStatuteHistory(
        history_id=f"{history.history_id}__mut_{target.amendment_id}_{sign}{delta_days}d",
        initial_doc=copy.deepcopy(history.initial_doc),
        amendments=tuple(mutated_list),
        inbound_citations=history.inbound_citations,
    )


def extract_duration_days(doc: dict[str, Any], article_key: str, paragraph_ordinal: int = 1) -> int | None:
    """Hedef madde/fikra metninden tekil `N gun` suresini cikarir; belirsizse None dondurur."""
    for art in doc.get("articles", []):
        if art.get("articleKey") != article_key:
            continue
        for para in art.get("paragraphs", []):
            if para.get("ordinal") == paragraph_ordinal:
                matches = DURATION_DAYS_RE.findall(para.get("text", ""))
                if len(matches) == 1:
                    return int(matches[0])
                return None
    return None


def evaluate_deadline_rule(limit_days: int | None, elapsed_days: int | None) -> str | None:
    """Cikarilan kanuni sureye gore ornek basvurunun suresinde olup olmadigini olcer."""
    if limit_days is None or elapsed_days is None:
        return None
    return "timely" if elapsed_days <= limit_days else "late"


def _build_apply_bill_payload(
    history: SyntheticStatuteHistory,
    as_of: date,
) -> tuple[dict[str, Any], list[str]]:
    active_indexed = [
        (idx, am)
        for idx, am in enumerate(history.amendments)
        if am.effective_date <= as_of
    ]
    active_indexed.sort(key=lambda item: (item[1].effective_date, item[0]))

    combined_ops: list[dict[str, Any]] = []
    applied_ids: list[str] = []
    citations: list[dict[str, Any]] = list(history.inbound_citations)
    for _, am in active_indexed:
        combined_ops.extend(am.ops)
        applied_ids.append(am.amendment_id)
        citations.extend(am.inbound_citations)

    payload: dict[str, Any] = {
        "billId": f"{history.history_id}@{as_of.isoformat()}",
        "doc": copy.deepcopy(history.initial_doc),
        "ops": combined_ops,
    }
    if citations:
        payload["inboundCitations"] = citations
    return payload, applied_ids


def _interpret_apply_bill_item(
    as_of: date,
    applied_ids: list[str],
    resp: dict[str, Any],
    exit_code: int,
    *,
    extract_article: str | None = None,
    extract_paragraph: int = 1,
    elapsed_days: int | None = None,
) -> dict[str, Any]:
    if resp.get("status") != "applied":
        return {
            "asOf": as_of.isoformat(),
            "status": resp.get("status", "error"),
            "exitCode": exit_code,
            "errorCode": resp.get("errorCode") or resp.get("error"),
            "errorMessage": resp.get("errorMessage") or resp.get("error"),
            "appliedAmendments": applied_ids,
            "doc": None,
            "brokenCitations": [],
            "durationDays": None,
            "ruleVerdict": None,
        }

    doc_out = resp["doc"]
    duration = (
        extract_duration_days(doc_out, extract_article, extract_paragraph)
        if extract_article is not None
        else None
    )
    verdict = evaluate_deadline_rule(duration, elapsed_days)
    return {
        "asOf": as_of.isoformat(),
        "status": "applied",
        "exitCode": exit_code,
        "errorCode": None,
        "errorMessage": None,
        "appliedAmendments": applied_ids,
        "doc": doc_out,
        "brokenCitations": resp.get("brokenCitations", []),
        "durationDays": duration,
        "ruleVerdict": verdict,
    }


def evaluate_history_at(
    history: SyntheticStatuteHistory,
    as_of: date,
    *,
    extract_article: str | None = None,
    extract_paragraph: int = 1,
    elapsed_days: int | None = None,
) -> dict[str, Any]:
    """`as_of` tarihinde yururlukte olan degisiklikleri tarih sirasiyla Lean 4 uzerinde uygular."""
    payload, applied_ids = _build_apply_bill_payload(history, as_of)
    rc, resp = run_trlaw_json("apply-bill", payload)
    return _interpret_apply_bill_item(
        as_of,
        applied_ids,
        resp,
        rc,
        extract_article=extract_article,
        extract_paragraph=extract_paragraph,
        elapsed_days=elapsed_days,
    )


def collect_boundary_probe_dates(
    reference: SyntheticStatuteHistory,
    candidate: SyntheticStatuteHistory,
    extra_dates: list[date] | None = None,
) -> list[date]:
    """Her degisiklik tarihinin (d-1, d, d+1) komsulugunu ve ek tarihleri tekil siralar."""
    dates: set[date] = set(extra_dates or [])
    for hist in (reference, candidate):
        for am in hist.amendments:
            dates.add(am.effective_date - timedelta(days=1))
            dates.add(am.effective_date)
            dates.add(am.effective_date + timedelta(days=1))
    return sorted(dates)


def audit_history_pair(
    reference: SyntheticStatuteHistory,
    candidate: SyntheticStatuteHistory,
    *,
    probe_dates: list[date] | None = None,
    final_date: date | None = None,
    extract_article: str | None = None,
    extract_paragraph: int = 1,
    elapsed_days: int | None = None,
) -> dict[str, Any]:
    """Dogru gecmis ile aday (mutasyonlu) gecmisi son metin ve sinir tarihlerde karsilastirir."""
    all_dates = collect_boundary_probe_dates(reference, candidate, probe_dates)
    if final_date is None:
        max_eff = max(
            [am.effective_date for am in reference.amendments]
            + [am.effective_date for am in candidate.amendments]
        )
        final_date = max_eff + timedelta(days=30)
    if final_date not in all_dates:
        all_dates.append(final_date)
        all_dates.sort()

    # Metadata duzeyindeki yururluk tarihi farklari (raporlama icin)
    date_diffs: list[dict[str, Any]] = []
    ref_by_id = {am.amendment_id: am for am in reference.amendments}
    cand_by_id = {am.amendment_id: am for am in candidate.amendments}
    for aid, ref_am in ref_by_id.items():
        cand_am = cand_by_id.get(aid)
        if cand_am is not None and ref_am.effective_date != cand_am.effective_date:
            date_diffs.append(
                {
                    "amendmentId": aid,
                    "referenceEffectiveDate": ref_am.effective_date.isoformat(),
                    "candidateEffectiveDate": cand_am.effective_date.isoformat(),
                    "deltaDays": (cand_am.effective_date - ref_am.effective_date).days,
                }
            )

    # Tum (tarih, gecmis) ciftlerini tek Lean `apply-bill` batch cagrisinda degerlendir
    batch_items: list[dict[str, Any]] = []
    batch_meta: list[tuple[date, list[str], list[str]]] = []
    for d in all_dates:
        ref_payload, ref_ids = _build_apply_bill_payload(reference, d)
        cand_payload, cand_ids = _build_apply_bill_payload(candidate, d)
        batch_items.append(ref_payload)
        batch_items.append(cand_payload)
        batch_meta.append((d, ref_ids, cand_ids))

    b_rc, b_resp = run_trlaw_json("apply-bill", {"batch": batch_items})
    if b_rc != 0 or b_resp.get("status") != "ok":
        raise RuntimeError(f"Lean apply-bill batch hatasi: rc={b_rc} resp={b_resp}")
    b_results = b_resp["results"]

    per_date: list[dict[str, Any]] = []
    divergent_dates: list[dict[str, Any]] = []
    agreed_dates: list[str] = []
    rejected_dates: list[dict[str, Any]] = []

    for idx, (d, ref_ids, cand_ids) in enumerate(batch_meta):
        raw_ref = b_results[2 * idx]
        raw_cand = b_results[2 * idx + 1]
        ref_code = 0 if raw_ref.get("status") == "applied" else (2 if raw_ref.get("status") == "rejected" else 1)
        cand_code = 0 if raw_cand.get("status") == "applied" else (2 if raw_cand.get("status") == "rejected" else 1)
        ref_res = _interpret_apply_bill_item(
            d,
            ref_ids,
            raw_ref,
            ref_code,
            extract_article=extract_article,
            extract_paragraph=extract_paragraph,
            elapsed_days=elapsed_days,
        )
        cand_res = _interpret_apply_bill_item(
            d,
            cand_ids,
            raw_cand,
            cand_code,
            extract_article=extract_article,
            extract_paragraph=extract_paragraph,
            elapsed_days=elapsed_days,
        )
        same_status = ref_res["status"] == cand_res["status"]
        same_doc = ref_res["doc"] == cand_res["doc"]
        same_broken = ref_res["brokenCitations"] == cand_res["brokenCitations"]
        same_duration = ref_res["durationDays"] == cand_res["durationDays"]
        same_verdict = ref_res["ruleVerdict"] == cand_res["ruleVerdict"]
        exact_match = same_status and same_doc and same_broken and same_duration and same_verdict

        entry = {
            "date": d.isoformat(),
            "match": exact_match,
            "sameDoc": same_doc,
            "sameBrokenCitations": same_broken,
            "sameDuration": same_duration,
            "sameRuleVerdict": same_verdict,
            "reference": ref_res,
            "candidate": cand_res,
        }
        per_date.append(entry)
        if cand_res["status"] != "applied":
            rejected_dates.append(entry)
        if exact_match:
            agreed_dates.append(d.isoformat())
        else:
            divergent_dates.append(entry)

    final_entry = next(e for e in per_date if e["date"] == final_date.isoformat())
    final_text_identical = (
        final_entry["reference"]["status"] == "applied"
        and final_entry["candidate"]["status"] == "applied"
        and final_entry["sameDoc"]
        and final_entry["sameDuration"]
    )

    if rejected_dates:
        overall_status = "patch_chain_rejected"
    elif divergent_dates:
        overall_status = "date_shift_detected"
    else:
        overall_status = "identical"

    return {
        "status": overall_status,
        "referenceHistoryId": reference.history_id,
        "candidateHistoryId": candidate.history_id,
        "finalDate": final_date.isoformat(),
        "finalTextIdentical": final_text_identical,
        "effectiveDateDiffs": date_diffs,
        "divergentDates": [e["date"] for e in divergent_dates],
        "agreedDates": agreed_dates,
        "rejectedDates": [e["date"] for e in rejected_dates],
        "perDate": {e["date"]: e for e in per_date},
    }


def build_three_stage_deadline_history(
    *,
    d1: date = date(2025, 3, 1),
    d2: date = date(2026, 1, 1),
    history_id: str = "synth_deadline_10_15_20",
) -> SyntheticStatuteHistory:
    """LEAN-TAKIP.md 15 Aralik 20.36 onerisindeki 10 -> 15 -> 20 gun gecmisi."""
    initial_doc = {
        "articles": [
            {
                "articleKey": "9001:m-1",
                "heading": "Basvuru suresi",
                "status": "active",
                "paragraphs": [
                    {
                        "ordinal": 1,
                        "text": "Basvuru suresi tebligden itibaren 10 gun olarak uygulanir.",
                        "status": "active",
                    }
                ],
            },
            {
                "articleKey": "9001:m-9",
                "heading": "Degismeyen kontrol maddesi",
                "status": "active",
                "paragraphs": [
                    {
                        "ordinal": 1,
                        "text": "Bu kontrol hukmu hicbir degisiklikten etkilenmez.",
                        "status": "active",
                    }
                ],
            },
        ]
    }
    am1 = DatedAmendment(
        amendment_id="A1_10_to_15",
        law_label="Sentetik Kanun 1 (10 -> 15 gun)",
        effective_date=d1,
        ops=(
            {
                "opId": "a1:op1",
                "targetArticle": "9001:m-1",
                "kind": "replacePhrase",
                "targetParagraph": 1,
                "oldPhrase": "10 gun",
                "newPhrase": "15 gun",
            },
        ),
    )
    am2 = DatedAmendment(
        amendment_id="A2_15_to_20",
        law_label="Sentetik Kanun 2 (15 -> 20 gun)",
        effective_date=d2,
        ops=(
            {
                "opId": "a2:op1",
                "targetArticle": "9001:m-1",
                "kind": "replacePhrase",
                "targetParagraph": 1,
                "oldPhrase": "15 gun",
                "newPhrase": "20 gun",
            },
        ),
    )
    return SyntheticStatuteHistory(
        history_id=history_id,
        initial_doc=initial_doc,
        amendments=(am1, am2),
    )


def build_paragraph_shift_citation_history() -> SyntheticStatuteHistory:
    """Cok maddeli cerceve korunumu + kirik atif zamanlamasi sentetik gecmisi."""
    initial_doc = {
        "articles": [
            {
                "articleKey": "9002:m-1",
                "heading": "Hedef madde",
                "status": "active",
                "paragraphs": [
                    {"ordinal": 1, "text": "Birinci fikra metni.", "status": "active"},
                    {"ordinal": 2, "text": "Ikinci fikra temel kurali.", "status": "active"},
                ],
            },
            {
                "articleKey": "9002:m-2",
                "heading": "Atif yapan madde",
                "status": "active",
                "paragraphs": [
                    {
                        "ordinal": 1,
                        "text": "9002 m. 1/2 hukmu uygulanir; basvuru suresi 10 gun olarak hesaplanir.",
                        "status": "active",
                    }
                ],
            },
            {
                "articleKey": "9002:m-9",
                "heading": "Dokunulmayan madde",
                "status": "active",
                "paragraphs": [
                    {"ordinal": 1, "text": "Cerceve korunumu kontrol fikrasi.", "status": "active"}
                ],
            },
        ]
    }
    am1 = DatedAmendment(
        amendment_id="C1_insert_para_shift",
        law_label="Sentetik Teselsul Kanunu 1",
        effective_date=date(2025, 5, 10),
        ops=(
            {
                "opId": "c1:op1",
                "targetArticle": "9002:m-1",
                "kind": "insertParagraphAfter",
                "afterOrdinal": 1,
                "newText": "Araya eklenen yeni ikinci fikra.",
            },
        ),
    )
    am2 = DatedAmendment(
        amendment_id="C2_unrelated_phrase",
        law_label="Sentetik Sure Kanunu 2",
        effective_date=date(2025, 9, 1),
        ops=(
            {
                "opId": "c2:op1",
                "targetArticle": "9002:m-2",
                "kind": "replacePhrase",
                "targetParagraph": 1,
                "oldPhrase": "10 gun",
                "newPhrase": "15 gun",
            },
        ),
    )
    return SyntheticStatuteHistory(
        history_id="synth_citation_shift_history",
        initial_doc=initial_doc,
        amendments=(am1, am2),
        inbound_citations=(
            {
                "citationId": "cit_m2_to_m1_f2",
                "sourceArticle": "9002:m-2",
                "targetArticle": "9002:m-1",
                "targetParagraph": 2,
            },
        ),
    )


class EffectiveDateShiftMutationTests(unittest.TestCase):
    """Mevzuat Derlemesi icin yururluk tarihi +/-1 gun mutasyon testleri."""

    def test_01_core_10_15_20_delay_first_amendment_by_one_day(self) -> None:
        """10 -> 15 -> 20 gun gecmisinde A1 +1 gun geciktirilirse son metin ayni kalir,
        yalniz 2025-03-01 sinir tarihinde 15 vs 10 gun farki yakalanir."""
        ref = build_three_stage_deadline_history(d1=date(2025, 3, 1), d2=date(2026, 1, 1))
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=+1)

        extra_unaffected = [
            date(2025, 1, 15),
            date(2025, 2, 28),
            date(2025, 3, 2),
            date(2025, 7, 10),
            date(2025, 12, 31),
            date(2026, 1, 1),
            date(2026, 6, 1),
        ]
        report = audit_history_pair(
            ref,
            mut,
            probe_dates=extra_unaffected,
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            extract_paragraph=1,
            elapsed_days=12,
        )

        # 1) Son konsolide metin iki gecmiste de 20 gun (yalniz son metin kontrolu kacirir)
        self.assertTrue(report["finalTextIdentical"])
        self.assertEqual(report["perDate"]["2026-06-01"]["reference"]["durationDays"], 20)
        self.assertEqual(report["perDate"]["2026-06-01"]["candidate"]["durationDays"], 20)

        # 2) Denetim tarih kaymasini yakalar ve yalniz gercek yururluk gununde ayrisma bildirir
        self.assertEqual(report["status"], "date_shift_detected")
        self.assertEqual(report["divergentDates"], ["2025-03-01"])
        self.assertEqual(
            report["effectiveDateDiffs"],
            [
                {
                    "amendmentId": "A1_10_to_15",
                    "referenceEffectiveDate": "2025-03-01",
                    "candidateEffectiveDate": "2025-03-02",
                    "deltaDays": 1,
                }
            ],
        )

        # 3) Sinir gununde (2025-03-01): dogru gecmis 15 gun (timely), bozuk gecmis 10 gun (late)
        boundary = report["perDate"]["2025-03-01"]
        self.assertFalse(boundary["match"])
        self.assertEqual(boundary["reference"]["durationDays"], 15)
        self.assertEqual(boundary["candidate"]["durationDays"], 10)
        self.assertEqual(boundary["reference"]["ruleVerdict"], "timely")
        self.assertEqual(boundary["candidate"]["ruleVerdict"], "late")

        # 4) Etkilenmeyen tum tarihlerde birebir ayni metin, sure ve hukuki sonuc
        for unaffected, expected_days, expected_verdict in [
            ("2025-01-15", 10, "late"),
            ("2025-02-28", 10, "late"),
            ("2025-03-02", 15, "timely"),
            ("2025-07-10", 15, "timely"),
            ("2025-12-31", 15, "timely"),
            ("2026-01-01", 20, "timely"),
            ("2026-06-01", 20, "timely"),
        ]:
            row = report["perDate"][unaffected]
            self.assertTrue(row["match"], f"Etkilenmeyen tarih {unaffected} ayni kalmali")
            self.assertEqual(row["reference"]["durationDays"], expected_days)
            self.assertEqual(row["candidate"]["durationDays"], expected_days)
            self.assertEqual(row["reference"]["ruleVerdict"], expected_verdict)
            self.assertEqual(row["candidate"]["ruleVerdict"], expected_verdict)
            # Dokunulmayan kontrol maddesi tum tarihlerde degismez (cerceve korunumu)
            self.assertEqual(
                row["reference"]["doc"]["articles"][1],
                ref.initial_doc["articles"][1],
            )

    def test_02_advance_first_amendment_by_one_day_across_february(self) -> None:
        """A1 -1 gun one cekilirse (2025-03-01 -> 2025-02-28, Subat-Mart siniri)
        son metin ayni kalir, yalniz 2025-02-28 gununde 10 vs 15 gun farki yakalanir."""
        ref = build_three_stage_deadline_history(d1=date(2025, 3, 1), d2=date(2026, 1, 1))
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=-1)

        report = audit_history_pair(
            ref,
            mut,
            probe_dates=[date(2025, 2, 27), date(2025, 2, 28), date(2025, 3, 1), date(2025, 6, 1)],
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            elapsed_days=12,
        )

        self.assertTrue(report["finalTextIdentical"])
        self.assertEqual(report["status"], "date_shift_detected")
        self.assertEqual(report["divergentDates"], ["2025-02-28"])
        self.assertEqual(report["effectiveDateDiffs"][0]["deltaDays"], -1)

        b = report["perDate"]["2025-02-28"]
        self.assertEqual(b["reference"]["durationDays"], 10)
        self.assertEqual(b["candidate"]["durationDays"], 15)
        self.assertEqual(b["reference"]["ruleVerdict"], "late")
        self.assertEqual(b["candidate"]["ruleVerdict"], "timely")

        for unaffected, exp_days in [
            ("2025-02-27", 10),
            ("2025-03-01", 15),
            ("2025-06-01", 15),
            ("2026-01-01", 20),
            ("2026-06-01", 20),
        ]:
            self.assertTrue(report["perDate"][unaffected]["match"])
            self.assertEqual(report["perDate"][unaffected]["reference"]["durationDays"], exp_days)

    def test_03_shift_second_amendment_both_directions_across_year_rollover(self) -> None:
        """A2 (2026-01-01, yil donumu) icin +1 ve -1 gun kaydirmalari yalniz kendi sinir
        gunlerinde (2026-01-01 ve 2025-12-31) ayrisir; diger tum tarihler aynidir."""
        ref = build_three_stage_deadline_history(d1=date(2025, 3, 1), d2=date(2026, 1, 1))

        # +1 gun geciktirme: 2026-01-01 -> 2026-01-02
        mut_delay = mutate_effective_date(ref, amendment_index=1, delta_days=+1)
        rep_delay = audit_history_pair(
            ref,
            mut_delay,
            probe_dates=[date(2025, 3, 1), date(2025, 12, 31), date(2026, 1, 1), date(2026, 1, 2)],
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            elapsed_days=17,
        )
        self.assertTrue(rep_delay["finalTextIdentical"])
        self.assertEqual(rep_delay["status"], "date_shift_detected")
        self.assertEqual(rep_delay["divergentDates"], ["2026-01-01"])
        self.assertEqual(rep_delay["perDate"]["2026-01-01"]["reference"]["durationDays"], 20)
        self.assertEqual(rep_delay["perDate"]["2026-01-01"]["candidate"]["durationDays"], 15)
        self.assertEqual(rep_delay["perDate"]["2026-01-01"]["reference"]["ruleVerdict"], "timely")
        self.assertEqual(rep_delay["perDate"]["2026-01-01"]["candidate"]["ruleVerdict"], "late")
        for unaffected in ("2025-02-28", "2025-03-01", "2025-12-31", "2026-01-02", "2026-06-01"):
            self.assertTrue(rep_delay["perDate"][unaffected]["match"])

        # -1 gun one cekme: 2026-01-01 -> 2025-12-31
        mut_adv = mutate_effective_date(ref, amendment_index=1, delta_days=-1)
        rep_adv = audit_history_pair(
            ref,
            mut_adv,
            probe_dates=[date(2025, 12, 30), date(2025, 12, 31), date(2026, 1, 1)],
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            elapsed_days=17,
        )
        self.assertTrue(rep_adv["finalTextIdentical"])
        self.assertEqual(rep_adv["status"], "date_shift_detected")
        self.assertEqual(rep_adv["divergentDates"], ["2025-12-31"])
        self.assertEqual(rep_adv["perDate"]["2025-12-31"]["reference"]["durationDays"], 15)
        self.assertEqual(rep_adv["perDate"]["2025-12-31"]["candidate"]["durationDays"], 20)
        self.assertEqual(rep_adv["perDate"]["2025-12-31"]["reference"]["ruleVerdict"], "late")
        self.assertEqual(rep_adv["perDate"]["2025-12-31"]["candidate"]["ruleVerdict"], "timely")
        for unaffected in ("2025-03-01", "2025-12-30", "2026-01-01", "2026-06-01"):
            self.assertTrue(rep_adv["perDate"][unaffected]["match"])

    def test_04_leap_year_feb_29_boundary_shift(self) -> None:
        """Artik yilda (2024-03-01) -1 gun kaydirma 2024-02-29 gunune duser; yalniz o gunde ayrisir."""
        ref = build_three_stage_deadline_history(
            d1=date(2024, 3, 1),
            d2=date(2024, 9, 1),
            history_id="synth_leap_2024",
        )
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=-1)

        report = audit_history_pair(
            ref,
            mut,
            probe_dates=[date(2024, 2, 28), date(2024, 2, 29), date(2024, 3, 1), date(2024, 3, 2)],
            final_date=date(2024, 12, 1),
            extract_article="9001:m-1",
            elapsed_days=12,
        )
        self.assertTrue(report["finalTextIdentical"])
        self.assertEqual(report["divergentDates"], ["2024-02-29"])
        self.assertEqual(report["perDate"]["2024-02-29"]["reference"]["durationDays"], 10)
        self.assertEqual(report["perDate"]["2024-02-29"]["candidate"]["durationDays"], 15)
        for unaffected in ("2024-02-28", "2024-03-01", "2024-03-02", "2024-09-01", "2024-12-01"):
            self.assertTrue(report["perDate"][unaffected]["match"])

    def test_05_broken_citation_timing_and_frame_preservation_under_one_day_shift(self) -> None:
        """Teselsul ile kirilan atifta (2 -> 3) yururluk +1 gun kayinca son metin ve son kirik atif
        ayni kalir; yalniz 2025-05-10 sinir gununde kirik atif uyarisi kaybolur."""
        ref = build_paragraph_shift_citation_history()
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=+1)

        report = audit_history_pair(
            ref,
            mut,
            probe_dates=[date(2025, 5, 9), date(2025, 5, 10), date(2025, 5, 11), date(2025, 9, 1)],
            final_date=date(2025, 10, 1),
        )
        self.assertTrue(report["finalTextIdentical"])
        self.assertEqual(report["status"], "date_shift_detected")
        self.assertEqual(report["divergentDates"], ["2025-05-10"])

        b = report["perDate"]["2025-05-10"]
        self.assertEqual(
            [
                (c["citationId"], c["reason"], c["oldOrdinal"], c["newOrdinal"])
                for c in b["reference"]["brokenCitations"]
            ],
            [("cit_m2_to_m1_f2", "target_paragraph_shifted", 2, 3)],
        )
        self.assertEqual(b["candidate"]["brokenCitations"], [])

        # Etkilenmeyen tarihlerde hem kirik atif hem dokunulmayan 9002:m-9 birebir ayni
        for unaffected in ("2025-05-09", "2025-05-11", "2025-09-01", "2025-10-01"):
            row = report["perDate"][unaffected]
            self.assertTrue(row["match"])
            self.assertEqual(row["reference"]["doc"]["articles"][2], ref.initial_doc["articles"][2])
            self.assertEqual(row["candidate"]["doc"]["articles"][2], ref.initial_doc["articles"][2])

    def test_06_chronological_inversion_fails_closed_in_lean(self) -> None:
        """Tarih kaydirmasi A1'i A2'nin sonrasina atarsa Lean 4 `phrase_not_found` ile
        kapali-hata verir; bozuk zincir sessizce kabul edilmez."""
        ref = build_three_stage_deadline_history(
            d1=date(2025, 6, 1),
            d2=date(2025, 6, 2),
            history_id="synth_adjacent_inversion",
        )
        # A1 2025-06-03'e kayar -> 2025-06-02'de yalniz A2 ("15 gun" -> "20 gun") calismaya kalkar
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=+2)

        report = audit_history_pair(
            ref,
            mut,
            probe_dates=[date(2025, 5, 31), date(2025, 6, 1), date(2025, 6, 2), date(2025, 6, 3)],
            final_date=date(2025, 7, 1),
            extract_article="9001:m-1",
            elapsed_days=12,
        )
        self.assertEqual(report["status"], "patch_chain_rejected")
        self.assertIn("2025-06-02", report["rejectedDates"])
        self.assertEqual(report["perDate"]["2025-06-02"]["candidate"]["status"], "rejected")
        self.assertEqual(report["perDate"]["2025-06-02"]["candidate"]["errorCode"], "phrase_not_found")
        self.assertEqual(report["perDate"]["2025-06-02"]["candidate"]["exitCode"], 2)
        # Etkilenmeyen 2025-05-31 tarihinde iki gecmis de 10 gun olarak aynidir
        self.assertTrue(report["perDate"]["2025-05-31"]["match"])

    def test_07_unmutated_control_and_nondiscriminating_verdict_control(self) -> None:
        """Kontrol 1: Mutasyonsuz gecmis sifir yanlis alarm verir (`identical`).
        Kontrol 2: `elapsed=8` gibi her iki surede de `timely` kalan bir sorguda dahi
        metin ve sure parametresi denetimi 2025-03-01 kaymasini kacirmaz."""
        ref = build_three_stage_deadline_history(d1=date(2025, 3, 1), d2=date(2026, 1, 1))
        same = audit_history_pair(
            ref,
            ref,
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            elapsed_days=12,
        )
        self.assertEqual(same["status"], "identical")
        self.assertEqual(same["divergentDates"], [])
        self.assertTrue(same["finalTextIdentical"])

        # Duyarsiz olay (8 gun <= 10 gun ve 8 gun <= 15 gun -> ikisi de timely)
        mut = mutate_effective_date(ref, amendment_index=0, delta_days=+1)
        rep_insensitive = audit_history_pair(
            ref,
            mut,
            final_date=date(2026, 6, 1),
            extract_article="9001:m-1",
            elapsed_days=8,
        )
        b = rep_insensitive["perDate"]["2025-03-01"]
        self.assertTrue(b["sameRuleVerdict"])
        self.assertFalse(b["sameDuration"])
        self.assertFalse(b["sameDoc"])
        self.assertEqual(rep_insensitive["status"], "date_shift_detected")
        self.assertEqual(rep_insensitive["divergentDates"], ["2025-03-01"])

    def test_08_proxy_temporal_diff_expected_cutoff_mismatch(self) -> None:
        """Proxy beklenti kontrolu (kaynak duzeyi Lean mutasyonu DEGILDIR):
        `TemporalDiff.lean` icindeki yururluk tarihleri sabit kodlandigi ve ortamda
        `lean`/`lake` kurulu olmadigi icin kaynak degistirilip yeniden derlenemez.
        Bu test yalnizca sabit bir olayda `cutoff - 1` ve `cutoff` ciktilarindan
        turetilen +/-1 gun kaydirilmis `expected` beklentisinin onceden derlenmis
        `trlaw temporal-diff --stdin` tarafindan sinir gununde `exitCode=2` ile
        reddedildigini, etkilenmeyen gunlerde ve degismez kontrol vakalarinda
        `exitCode=0` verdigini dogrular. Bu proxy yalnizca secilen iki-rejimli
        sabit kosullarda gecerlidir; kaynak duzeyi `TemporalDiff` mutasyonuyla
        esdeger sayilmaz."""
        regimes = [
            # 1) 7590 s.K. m. 27/2-i TIB halefiyeti: gercek yururluk 2026-07-31
            {
                "name": "7590_tib_agency",
                "cutoff": date(2026, 7, 31),
                "date_field": "asOfDate",
                "base_query": {
                    "regime": "tib_5651_law7590",
                    "subjectScope": "tib_agency_reference",
                    "mentionContext": "activeAuthorityGrant",
                },
                "control_query": {
                    "regime": "tib_5651_law7590",
                    "subjectScope": "tib_agency_reference",
                    "mentionContext": "explicitHistoricalOrMulga",
                },
                "probe_offsets": [-2, -1, 0, +1, +15],
            },
            # 2) 7593 s.K. m. 7 (5275 m. 107/5 cocuk 1=2 istisnasi): gercek yururluk 2026-08-18
            {
                "name": "7593_infaz_child_credit",
                "cutoff": date(2026, 8, 18),
                "date_field": "offenseDate",
                "base_query": {
                    "regime": "infaz_5275_law7242_and_7550",
                    "transition": "law7593",
                    "sentenceKind": "determinate",
                    "sentenceDays": 3650,
                    "offense": "homicideSimple",
                    "evaluationDate": "2026-09-15",
                    "isChildAtOffense": True,
                    "recidivism": "none",
                    "daysCapUnder15": 500,
                },
                "control_query": {
                    "regime": "infaz_5275_law7242_and_7550",
                    "transition": "law7593",
                    "sentenceKind": "determinate",
                    "sentenceDays": 3650,
                    "offense": "sexualMinorM104_2_3",
                    "evaluationDate": "2026-09-15",
                    "isChildAtOffense": True,
                    "recidivism": "none",
                    "daysCapUnder15": 500,
                },
                "probe_offsets": [-2, -1, 0, +1, +10],
            },
            # 3) 7438 s.K. EYT (5510 Gecici m. 95): gercek yururluk 2023-03-03
            {
                "name": "7438_eyt_claim_cutoff",
                "cutoff": date(2023, 3, 3),
                "date_field": "claimDate",
                "base_query": {
                    "regime": "emeklilik_5510_law7438_eyt_and_7538",
                    "transition": "law7438_eyt",
                    "gender": "female",
                    "birthDate": "1978-05-10",
                    "firstInsuranceDate": "1998-06-01",
                    "firstEntryStatus": "s4a",
                    "lastStatus": "s4a",
                    "path": "full",
                    "last7y4a": 2520,
                    "total4a": 6000,
                    "premiumFulfillmentDate": "2022-01-01",
                },
                "control_query": {
                    "regime": "emeklilik_5510_law7438_eyt_and_7538",
                    "transition": "law7438_eyt",
                    "gender": "female",
                    "birthDate": "1978-05-10",
                    "firstInsuranceDate": "2000-06-01",
                    "firstEntryStatus": "s4a",
                    "lastStatus": "s4a",
                    "path": "full",
                    "last7y4a": 2520,
                    "total4a": 7000,
                    "premiumFulfillmentDate": "2022-01-01",
                },
                "probe_offsets": [-2, -1, 0, +1, +10],
            },
        ]

        for spec in regimes:
            cutoff: date = spec["cutoff"]
            date_field: str = spec["date_field"]
            base_q: dict[str, Any] = spec["base_query"]
            ctrl_q: dict[str, Any] = spec["control_query"]

            # Eski (cutoff-1) ve yeni (cutoff) rejim uygulanabilir sonuclarini Lean'den al
            rc_old, resp_old = run_trlaw_json(
                "temporal-diff", {**base_q, date_field: (cutoff - timedelta(days=1)).isoformat()}
            )
            rc_new, resp_new = run_trlaw_json(
                "temporal-diff", {**base_q, date_field: cutoff.isoformat()}
            )
            self.assertEqual(rc_old, 0, spec["name"])
            self.assertEqual(rc_new, 0, spec["name"])
            app_old = resp_old["result"]["applicable"]
            app_new = resp_new["result"]["applicable"]
            self.assertNotEqual(app_old, app_new, f"{spec['name']} sinirda fark uretmeli")

            # +1 gun gecikmis ve -1 gun one cekilmis mutasyonlu yururluk tarihleri
            for shift_days, expected_mismatch_offset in [(+1, 0), (-1, -1)]:
                mutated_cutoff = cutoff + timedelta(days=shift_days)
                for off in spec["probe_offsets"]:
                    probe_d = cutoff + timedelta(days=off)
                    mutated_pred = app_old if probe_d < mutated_cutoff else app_new
                    q = {
                        **base_q,
                        date_field: probe_d.isoformat(),
                        "expected": {"applicable": mutated_pred},
                    }
                    rc, resp = run_trlaw_json("temporal-diff", q)
                    if off == expected_mismatch_offset:
                        self.assertEqual(
                            rc,
                            2,
                            f"{spec['name']} shift={shift_days:+d} sinir gunu ({probe_d}) reddedilmeli: {resp}",
                        )
                        self.assertTrue(resp.get("mismatches"))
                    else:
                        self.assertEqual(
                            rc,
                            0,
                            f"{spec['name']} shift={shift_days:+d} etkilenmeyen gun ({probe_d}) eslesmeli: {resp}",
                        )

            # Kontrol sorgusu (tarihsel / istisna disi): sinirin iki yaninda da sonuc degismez
            rc_c_old, resp_c_old = run_trlaw_json(
                "temporal-diff", {**ctrl_q, date_field: (cutoff - timedelta(days=1)).isoformat()}
            )
            rc_c_new, resp_c_new = run_trlaw_json(
                "temporal-diff", {**ctrl_q, date_field: cutoff.isoformat()}
            )
            self.assertEqual(rc_c_old, 0, spec["name"])
            self.assertEqual(rc_c_new, 0, spec["name"])
            self.assertEqual(resp_c_old["result"]["applicable"], resp_c_new["result"]["applicable"])
            self.assertEqual(resp_c_old["result"]["classification"], "unchanged")
            self.assertEqual(resp_c_new["result"]["classification"], "unchanged")

    def test_09_shared_boundary_inclusive_inforce_vs_strict_waiting_period(self) -> None:
        """Ayni tarih (2020-07-28) hem dahil yururluk baslangici (`d >= T`, 7251 m. 7) hem
        varsayimsal bir bekleme suresinin son gunu (`d > T`, sure ancak ertesi gun dolar)
        oldugunda iki kosul tam olarak 2020-07-28 gununde ayrisir.

        - 2020-07-27: 7251 m. 7 yururlukte=False (`sat`), bekleme doldu=False
        - 2020-07-28: 7251 m. 7 yururlukte=True (`viol`), bekleme doldu=False
        - 2020-07-29: 7251 m. 7 yururlukte=True (`viol`), bekleme doldu=True
        """
        boundary = date(2020, 7, 28)
        matrix = [
            (date(2020, 7, 27), False, False, "sat"),
            (date(2020, 7, 28), True, False, "viol"),
            (date(2020, 7, 29), True, True, "viol"),
        ]
        for query_d, exp_in_force, exp_waiting_elapsed, exp_verdict in matrix:
            # 1. Gercek Lean 4 ikilisi: 7251 m. 7 dahil yururluk siniri (`d >= 2020-07-28`)
            q = {
                "regime": "hmk_109_4_law7589",
                "reading": "separateStatutoryRights",
                "filingForm": "unquantifiedM107",
                "actionKind": "m107_2Quantification",
                "filingDate": "2020-06-01",
                "actDate": query_d.isoformat(),
                "evaluationDate": query_d.isoformat(),
                "actCompletedBefore7589Cutoff": "yes",
                "claimBecameDeterminable": "yes",
                "investigationClosed": "no",
                "withinJudicialPeriod": "no",
            }
            rc, resp = run_trlaw_json("temporal-diff", q)
            self.assertEqual(rc, 0, f"{query_d}: {resp}")
            got_verdict = resp["result"]["applicable"]["verdictStatus"]
            self.assertEqual(got_verdict, exp_verdict, f"{query_d}: {resp}")

            # 2. Dahil yururluk (`>=`) vs kesin sonrasi bekleme suresi tamamlanmasi (`>`)
            in_force = query_d >= boundary
            waiting_elapsed = query_d > boundary
            self.assertEqual(in_force, exp_in_force)
            self.assertEqual(waiting_elapsed, exp_waiting_elapsed)
            self.assertEqual(got_verdict == "viol", in_force)

            # 3. Yanlislikla iki kosulda da ayni karsilastirma kullanilirsa hata tam 2020-07-28'de cikar
            conflated_mismatch = (in_force != waiting_elapsed)
            self.assertEqual(conflated_mismatch, query_d == boundary)


def build_summary_report() -> dict[str, Any]:
    """Baslica sentetik +/-1 gun mutasyon senaryolarinin ozet JSON ciktisini uretir."""
    ref = build_three_stage_deadline_history(d1=date(2025, 3, 1), d2=date(2026, 1, 1))
    r_a1_delay = audit_history_pair(
        ref,
        mutate_effective_date(ref, 0, +1),
        final_date=date(2026, 6, 1),
        extract_article="9001:m-1",
        elapsed_days=12,
    )
    r_a1_adv = audit_history_pair(
        ref,
        mutate_effective_date(ref, 0, -1),
        final_date=date(2026, 6, 1),
        extract_article="9001:m-1",
        elapsed_days=12,
    )
    r_a2_delay = audit_history_pair(
        ref,
        mutate_effective_date(ref, 1, +1),
        final_date=date(2026, 6, 1),
        extract_article="9001:m-1",
        elapsed_days=17,
    )
    cit_ref = build_paragraph_shift_citation_history()
    r_cit_delay = audit_history_pair(
        cit_ref,
        mutate_effective_date(cit_ref, 0, +1),
        final_date=date(2025, 10, 1),
    )
    return {
        "leanBinary": str(TRLAW_BIN),
        "scenarios": [
            {
                "id": "SYNTH-01-10-15-20-A1-delay-1d",
                "status": r_a1_delay["status"],
                "finalTextIdentical": r_a1_delay["finalTextIdentical"],
                "divergentDates": r_a1_delay["divergentDates"],
                "effectiveDateDiffs": r_a1_delay["effectiveDateDiffs"],
                "boundaryRefDuration": r_a1_delay["perDate"]["2025-03-01"]["reference"]["durationDays"],
                "boundaryMutDuration": r_a1_delay["perDate"]["2025-03-01"]["candidate"]["durationDays"],
            },
            {
                "id": "SYNTH-02-10-15-20-A1-advance-1d",
                "status": r_a1_adv["status"],
                "finalTextIdentical": r_a1_adv["finalTextIdentical"],
                "divergentDates": r_a1_adv["divergentDates"],
                "effectiveDateDiffs": r_a1_adv["effectiveDateDiffs"],
                "boundaryRefDuration": r_a1_adv["perDate"]["2025-02-28"]["reference"]["durationDays"],
                "boundaryMutDuration": r_a1_adv["perDate"]["2025-02-28"]["candidate"]["durationDays"],
            },
            {
                "id": "SYNTH-03-10-15-20-A2-delay-1d",
                "status": r_a2_delay["status"],
                "finalTextIdentical": r_a2_delay["finalTextIdentical"],
                "divergentDates": r_a2_delay["divergentDates"],
                "effectiveDateDiffs": r_a2_delay["effectiveDateDiffs"],
                "boundaryRefDuration": r_a2_delay["perDate"]["2026-01-01"]["reference"]["durationDays"],
                "boundaryMutDuration": r_a2_delay["perDate"]["2026-01-01"]["candidate"]["durationDays"],
            },
            {
                "id": "SYNTH-04-citation-shift-delay-1d",
                "status": r_cit_delay["status"],
                "finalTextIdentical": r_cit_delay["finalTextIdentical"],
                "divergentDates": r_cit_delay["divergentDates"],
                "effectiveDateDiffs": r_cit_delay["effectiveDateDiffs"],
            },
        ],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Mevzuat Derlemesi yururluk tarihi +/-1 gun mutasyon testi")
    ap.add_argument("--report", action="store_true", help="Ozet mutasyon denetim raporunu JSON olarak yazdir")
    args, remaining = ap.parse_known_args()

    if args.report:
        print(json.dumps(build_summary_report(), ensure_ascii=False, indent=2))
        return 0

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(EffectiveDateShiftMutationTests)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())

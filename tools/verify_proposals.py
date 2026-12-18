#!/usr/bin/env python3
"""Verifier for schema-validated human-reviewable normative proposal staging queue (`schemas/proposal.schema.json` + `tools/trlaw-tool.mjs`).

Exercises:
  1. Schema integrity of `schemas/proposal.schema.json` (Draft 2020-12).
  2. 8 realistic Turkish & comparative legal proposals across all 4 `proposalKind` values
     (`norm_conflict`, `implicit_exception`, `enabling_basis`, `functional_equivalence`),
     verifying atomic staging, strict schema conformance of every staged JSON envelope,
     `reviewStatus == "pending_human_review"`, local corpus cross-checks, idempotent
     `contentSha256` deduplication, and `trlaw_list_proposals` filtering.
  3. 16 adversarial fail-closed negative test cases (caller `reviewStatus` override attempt,
     path traversal, unknown fields, impossible calendar date, self-loop, missing/forbidden
     `conflictCriterion`, AY m. 90/5 & AY m. 104/17 domain mismatches, Kelsen tier inversion
     in `enabling_basis`, same-instrument `functional_equivalence`, short excerpt), asserting
     non-zero CLI exit and zero files written to disk.
  4. Full JSON-RPC 2.0 stdio MCP server (`node tools/trlaw-tool.mjs --mcp`) round-trip
     (`initialize`, `tools/list`, valid `tools/call`, fail-closed invalid `tools/call`).
  5. Repository hygiene: `proposals/` in the working tree contains no leftover `.json` or `.tmp` files.

Usage:
  python3 tools/verify_proposals.py --check
"""

from __future__ import annotations

import argparse
import copy
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCHEMA_PATH = REPO_ROOT / "schemas" / "proposal.schema.json"
TOOL_PATH = REPO_ROOT / "tools" / "trlaw-tool.mjs"
REPO_PROPOSALS_DIR = REPO_ROOT / "proposals"


VALID_PROPOSALS: list[dict[str, Any]] = [
    {
        "caseId": "PROP-VALID-01",
        "payload": {
            "proposalKind": "norm_conflict",
            "asOfDate": "2026-12-18",
            "conflictCriterion": "ay_m90_5_fundamental_rights",
            "sourceProvision": {
                "jurisdiction": "ECHR",
                "instrumentType": "treaty",
                "instrumentNumber": "ECHR",
                "article": "10",
                "paragraph": "1",
                "title": "Avrupa Insan Haklari Sozlesmesi ifade ozgurlugu",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "5651",
                "article": "8",
                "paragraph": "1",
                "title": "5651 sayili Kanun erisimin engellenmesi karari",
            },
            "sourceExcerpt": "Herkes ifade ozgurlugu hakkina sahiptir; bu hak kamu makamlarinin mudahalesi olmaksizin kanaat sahibi olma özgürlugunu icerir.",
            "targetExcerpt": "Iceriginin asagida sayilan suclari olusturdugu hususunda yeterli suphe sebebi bulunan yayinlarla ilgili olarak erisimin engellenmesine karar verilir.",
            "confidence": "high",
            "rationale": "AY m. 90/5 uyarinca temel hak ve ozgurluklere iliskin milletlerarasi antlasma ile kanun hukmunun ayni konuda farkli sonuclar dogurdugu aday olcululuk incelemesi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-02",
        "payload": {
            "proposalKind": "norm_conflict",
            "asOfDate": "2026-12-18",
            "conflictCriterion": "ay_m104_17_statute_over_cbk",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "657",
                "article": "36",
                "title": "Devlet Memurlari Kanunu hizmet siniflari",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "cbk",
                "instrumentNumber": "1",
                "article": "508",
                "title": "1 sayili Cumhurbaskanligi Teskilati Hakkinda CBK",
            },
            "sourceExcerpt": "Bu Kanuna tabi kurumlarda calistirilan memurlarin siniflari asagida gosterilmistir.",
            "confidence": "medium",
            "rationale": "AY m. 104/17 besinci cumlesi geregince kanunda acikca duzenlenen ve farkli hukum tasiyan alanda kanun hukmunun onceligi adayi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-03",
        "payload": {
            "proposalKind": "implicit_exception",
            "asOfDate": "2026-12-18",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "5953",
                "article": "6",
                "title": "Basin Mesleginde Calisanlarla Calistiranlar Arasindaki Munasebetlerin Tanzimi Hakkinda Kanun",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "4857",
                "article": "17",
                "title": "4857 sayili Is Kanunu sureli fesih",
            },
            "sourceExcerpt": "Meslekte en az bes yil calismis olan gazetecilere kidem hakki taninir ve fesih ihbar suresi ozel kurala tabidir.",
            "confidence": "high",
            "rationale": "Gazetecilerin is sozlesmesi feshinde genel Is Kanunu m. 17 ihbar basamaklarina karsi ozel is rejimi istisnasi.",
        },
        "expectSourceFound": None,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-04",
        "payload": {
            "proposalKind": "implicit_exception",
            "asOfDate": "2023-10-01",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "6098",
                "article": "Gecici 2",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "6098",
                "article": "344",
                "paragraph": "1",
            },
            "sourceExcerpt": "Konut kiralarina iliskin yenilenen kira donemlerinde uygulanacak kira bedeli bir onceki kira yilina ait bedelin yuzde yirmi besini gecemez.",
            "confidence": "high",
            "rationale": "02.07.2023 ile 01.07.2024 arasinda konut kiralarinda genel TUFE on iki aylik ortalama ust sinirina getirilen gecici tavan istisnasi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-05",
        "payload": {
            "proposalKind": "enabling_basis",
            "asOfDate": "2026-12-18",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "yonetmelik",
                "instrumentNumber": "30224",
                "article": "2",
                "title": "Kisisel Verilerin Silinmesi, Yok Edilmesi veya Anonim Hale Getirilmesi Hakkinda Yonetmelik",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "6698",
                "article": "7",
                "paragraph": "3",
                "title": "6698 sayili Kisisel Verilerin Korunmasi Kanunu",
            },
            "sourceExcerpt": "Bu Yonetmelik 24/3/2016 tarihli ve 6698 sayili Kisisel Verilerin Korunmasi Kanununun 7 nci maddesinin ucuncu fikrasina dayanilarak hazirlanmistir.",
            "confidence": "high",
            "rationale": "Yonetmeligin acik Dayanak maddesi ile 6698 sayili Kanun m. 7/3 yetki hukmu arasindaki dikey normatif dayanak baglantisi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-06",
        "payload": {
            "proposalKind": "enabling_basis",
            "asOfDate": "2026-12-18",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "teblig",
                "instrumentNumber": "2024-1",
                "article": "1",
            },
            "targetProvision": {
                "jurisdiction": "TR",
                "instrumentType": "cbk",
                "instrumentNumber": "1",
                "article": "97",
            },
            "sourceExcerpt": "Bu Teblig 1 sayili Cumhurbaskanligi Teskilati Hakkinda Cumhurbaskanligi Kararnamesinin 97 nci maddesine dayanilarak hazirlanmistir.",
            "confidence": "medium",
            "rationale": "Alt duzenleyici teblig metninin Cumhurbaskanligi Kararnamesi teskilat yetki maddesine dayanan dikey yetki kirisi.",
        },
        "expectSourceFound": None,
        "expectTargetFound": True,
    },
    {
        "caseId": "PROP-VALID-07",
        "payload": {
            "proposalKind": "functional_equivalence",
            "asOfDate": "2026-12-18",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "kanun",
                "instrumentNumber": "6698",
                "article": "5",
                "paragraph": "2",
            },
            "targetProvision": {
                "jurisdiction": "EU",
                "instrumentType": "supranational_act",
                "instrumentNumber": "GDPR-2016-679",
                "article": "6",
                "paragraph": "1",
            },
            "sourceExcerpt": "Asagidaki sartlardan birinin varligi halinde ilgili kisinin acik rizasi aranmaksizin kisisel verilerinin islenmesi mumkundur.",
            "targetExcerpt": "Processing shall be lawful only if and to the extent that at least one of the following applies.",
            "confidence": "high",
            "rationale": "6698 sayili KVKK m. 5/2 acik riza disi hukuka uygunluk sebepleri ile AB Genel Veri Koruma Tuzugu m. 6/1 islevsel karsiligi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": None,
    },
    {
        "caseId": "PROP-VALID-08",
        "payload": {
            "proposalKind": "functional_equivalence",
            "asOfDate": "2026-12-18",
            "sourceProvision": {
                "jurisdiction": "TR",
                "instrumentType": "anayasa",
                "instrumentNumber": "2709",
                "article": "15",
                "paragraph": "2",
            },
            "targetProvision": {
                "jurisdiction": "UN_ICCPR",
                "instrumentType": "treaty",
                "instrumentNumber": "ICCPR",
                "article": "4",
                "paragraph": "2",
            },
            "sourceExcerpt": "Savas hukukuna uygun fiiller sonucu meydana gelen olumler disinda kisinin yasama hakki ve maddi ve manevi varliginin butunlugune dokunulamaz.",
            "confidence": "high",
            "rationale": "Anayasa m. 15/2 olaganustu hallerde dahi dokunulamayacak cekirdek haklar listesi ile BM MSHS m. 4/2 askiya alinamaz haklar guvencesi.",
        },
        "expectSourceFound": True,
        "expectTargetFound": True,
    },
]


def build_invalid_cases() -> list[tuple[str, dict[str, Any], str]]:
    base = copy.deepcopy(VALID_PROPOSALS[0]["payload"])
    cases: list[tuple[str, dict[str, Any], str]] = []

    c1 = copy.deepcopy(base)
    c1["reviewStatus"] = "approved"
    cases.append(("N01_caller_reviewStatus_override", c1, "reviewStatus:caller_override_forbidden"))

    c2 = copy.deepcopy(base)
    c2["autoMerge"] = True
    cases.append(("N02_unknown_top_field", c2, "payload:unknown_field:autoMerge"))

    c3 = copy.deepcopy(base)
    c3["sourceProvision"]["rawFile"] = "/etc/passwd"
    cases.append(("N03_unknown_provision_field", c3, "sourceProvision:unknown_field:rawFile"))

    c4 = copy.deepcopy(base)
    c4["targetProvision"]["instrumentNumber"] = "../../etc/passwd"
    cases.append(("N04_path_traversal_instrument_number", c4, "targetProvision.instrumentNumber:invalid_pattern"))

    c5 = copy.deepcopy(base)
    c5["asOfDate"] = "2026-02-29"
    cases.append(("N05_impossible_non_leap_date", c5, "asOfDate:invalid_iso_calendar_date"))

    c6 = copy.deepcopy(base)
    c6["asOfDate"] = "1899-05-01"
    cases.append(("N06_out_of_range_date", c6, "asOfDate:out_of_supported_range"))

    c7 = copy.deepcopy(VALID_PROPOSALS[2]["payload"])
    c7["targetProvision"] = copy.deepcopy(c7["sourceProvision"])
    cases.append(("N07_self_loop", c7, "self_loop_forbidden"))

    c8 = copy.deepcopy(base)
    del c8["conflictCriterion"]
    cases.append(("N08_missing_conflict_criterion", c8, "conflictCriterion:required_valid_enum_for_norm_conflict"))

    c9 = copy.deepcopy(VALID_PROPOSALS[2]["payload"])
    c9["conflictCriterion"] = "lex_specialis"
    cases.append(("N09_forbidden_conflict_criterion_on_exception", c9, "conflictCriterion:forbidden_unless_norm_conflict"))

    c10 = copy.deepcopy(base)
    c10["sourceProvision"] = {
        "jurisdiction": "TR",
        "instrumentType": "kanun",
        "instrumentNumber": "4857",
        "article": "17",
    }
    cases.append(("N10_ay_m90_5_without_treaty", c10, "conflictCriterion:ay_m90_5_requires_treaty"))

    c11 = copy.deepcopy(VALID_PROPOSALS[1]["payload"])
    c11["targetProvision"] = {
        "jurisdiction": "TR",
        "instrumentType": "yonetmelik",
        "instrumentNumber": "30224",
        "article": "2",
    }
    cases.append(("N11_ay_m104_17_without_cbk", c11, "conflictCriterion:ay_m104_17_requires_TR_cbk"))

    c12 = copy.deepcopy(VALID_PROPOSALS[4]["payload"])
    c12["sourceProvision"], c12["targetProvision"] = c12["targetProvision"], c12["sourceProvision"]
    cases.append(("N12_enabling_basis_kelsen_inversion", c12, "enabling_basis:kelsen_tier_inversion"))

    c13 = copy.deepcopy(VALID_PROPOSALS[4]["payload"])
    c13["targetProvision"] = {
        "jurisdiction": "ECHR",
        "instrumentType": "treaty",
        "instrumentNumber": "ECHR",
        "article": "8",
    }
    cases.append(("N13_enabling_basis_foreign_jurisdiction", c13, "enabling_basis:requires_TR_jurisdiction_on_both_sides"))

    c14 = copy.deepcopy(VALID_PROPOSALS[6]["payload"])
    c14["targetProvision"] = {
        "jurisdiction": "TR",
        "instrumentType": "kanun",
        "instrumentNumber": "6698",
        "article": "6",
    }
    cases.append(("N14_functional_equivalence_same_instrument", c14, "functional_equivalence:requires_distinct_instruments"))

    c15 = copy.deepcopy(VALID_PROPOSALS[7]["payload"])
    c15["targetProvision"]["instrumentType"] = "anayasa"
    cases.append(("N15_foreign_anayasa_rejected", c15, "anayasa_requires_TR_jurisdiction"))

    c16 = copy.deepcopy(VALID_PROPOSALS[2]["payload"])
    c16["sourceExcerpt"] = "Cok kisa."
    cases.append(("N16_short_source_excerpt", c16, "sourceExcerpt:length_must_be_12_to_2000"))

    return cases


def validate_against_schema_stdlib(doc: dict[str, Any], schema: dict[str, Any]) -> None:
    """Deterministic zero-dependency check of a staged proposal envelope against proposal.schema.json."""
    req = set(schema["required"])
    props = schema["properties"]
    keys = set(doc.keys())
    missing = req - keys
    extra = keys - set(props.keys())
    if missing:
        raise AssertionError(f"Envelope missing required fields: {sorted(missing)}")
    if extra:
        raise AssertionError(f"Envelope has undeclared fields: {sorted(extra)}")

    if doc["schemaVersion"] != props["schemaVersion"]["const"]:
        raise AssertionError(f"Unexpected schemaVersion: {doc['schemaVersion']}")
    if doc["reviewStatus"] != "pending_human_review":
        raise AssertionError(f"Unexpected reviewStatus: {doc['reviewStatus']}")
    if not re.match(props["proposalId"]["pattern"], doc["proposalId"]):
        raise AssertionError(f"proposalId failed schema regex: {doc['proposalId']}")
    if doc["proposalKind"] not in props["proposalKind"]["enum"]:
        raise AssertionError(f"Invalid proposalKind: {doc['proposalKind']}")
    if not re.match(props["createdAt"]["pattern"], doc["createdAt"]):
        raise AssertionError(f"createdAt failed schema regex: {doc['createdAt']}")
    if not re.match(props["asOfDate"]["pattern"], doc["asOfDate"]):
        raise AssertionError(f"asOfDate failed schema regex: {doc['asOfDate']}")
    if not re.match(props["contentSha256"]["pattern"], doc["contentSha256"]):
        raise AssertionError(f"contentSha256 failed 64-hex regex: {doc['contentSha256']}")
    if doc["confidence"] not in props["confidence"]["enum"]:
        raise AssertionError(f"Invalid confidence: {doc['confidence']}")
    if not (12 <= len(doc["sourceExcerpt"]) <= 2000):
        raise AssertionError("sourceExcerpt length out of bounds")
    if "targetExcerpt" in doc and not (12 <= len(doc["targetExcerpt"]) <= 2000):
        raise AssertionError("targetExcerpt length out of bounds")
    if not (15 <= len(doc["rationale"]) <= 3000):
        raise AssertionError("rationale length out of bounds")

    if doc["proposalKind"] == "norm_conflict":
        if "conflictCriterion" not in doc or doc["conflictCriterion"] not in props["conflictCriterion"]["enum"]:
            raise AssertionError("norm_conflict missing valid conflictCriterion")
    else:
        if "conflictCriterion" in doc:
            raise AssertionError("non-conflict proposal must not contain conflictCriterion")

    pref_schema = schema["$defs"]["ProvisionRef"]
    pref_req = set(pref_schema["required"])
    pref_props = pref_schema["properties"]
    for side in ("sourceProvision", "targetProvision"):
        p = doc[side]
        pkeys = set(p.keys())
        if pref_req - pkeys:
            raise AssertionError(f"{side} missing required keys: {pref_req - pkeys}")
        if pkeys - set(pref_props.keys()):
            raise AssertionError(f"{side} has extra keys: {pkeys - set(pref_props.keys())}")
        if p["jurisdiction"] not in pref_props["jurisdiction"]["enum"]:
            raise AssertionError(f"{side}.jurisdiction invalid")
        if p["instrumentType"] not in pref_props["instrumentType"]["enum"]:
            raise AssertionError(f"{side}.instrumentType invalid")
        if not re.match(pref_props["instrumentNumber"]["pattern"], p["instrumentNumber"]):
            raise AssertionError(f"{side}.instrumentNumber invalid")
        if not re.match(pref_props["article"]["pattern"], p["article"]):
            raise AssertionError(f"{side}.article invalid")

    cc_schema = props["corpusCheck"]
    cc = doc["corpusCheck"]
    if set(cc.keys()) != set(cc_schema["required"]):
        raise AssertionError(f"corpusCheck keys mismatch: {set(cc.keys())}")
    if not isinstance(cc["corpusIndexed"], bool):
        raise AssertionError("corpusCheck.corpusIndexed must be bool")

    # Also run jsonschema Draft202012Validator when installed in environment
    try:
        import jsonschema  # type: ignore

        jsonschema.Draft202012Validator(schema).validate(doc)
    except ImportError:
        pass


def run_cli(tool_name: str, payload: dict[str, Any], proposals_dir: Path) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["TRLAW_PROPOSALS_DIR"] = str(proposals_dir)
    return subprocess.run(
        ["node", str(TOOL_PATH), "call", tool_name, json.dumps(payload, ensure_ascii=False)],
        cwd=str(REPO_ROOT),
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Strict CI verification mode.")
    _ = parser.parse_args()

    if not SCHEMA_PATH.exists():
        print(f"ERROR: Missing schema {SCHEMA_PATH}", file=sys.stderr)
        return 1
    if not TOOL_PATH.exists():
        print(f"ERROR: Missing CLI/MCP tool {TOOL_PATH}", file=sys.stderr)
        return 1

    schema = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    if schema.get("$schema") != "https://json-schema.org/draft/2020-12/schema":
        print("ERROR: proposal.schema.json must target Draft 2020-12", file=sys.stderr)
        return 1

    with tempfile.TemporaryDirectory(prefix="trlaw_proposals_verify_") as tmp:
        tmp_dir = Path(tmp) / "proposals"

        # 1. Stage 8 valid proposals across all 4 kinds
        staged_ids: list[str] = []
        for entry in VALID_PROPOSALS:
            cid = entry["caseId"]
            payload = entry["payload"]

            before_files = set(tmp_dir.glob("*.json")) if tmp_dir.exists() else set()
            dry = run_cli("trlaw_validate_proposal", payload, tmp_dir)
            if dry.returncode != 0:
                print(f"ERROR: {cid} validate CLI failed: {dry.stderr}", file=sys.stderr)
                return 1
            dry_out = json.loads(dry.stdout)
            if not dry_out.get("valid") or dry_out.get("errors"):
                print(f"ERROR: {cid} expected valid=True, got {dry_out}", file=sys.stderr)
                return 1
            after_files = set(tmp_dir.glob("*.json")) if tmp_dir.exists() else set()
            if after_files != before_files:
                print(f"ERROR: trlaw_validate_proposal wrote files to disk on {cid}", file=sys.stderr)
                return 1

            res = run_cli("trlaw_stage_proposal", payload, tmp_dir)
            if res.returncode != 0:
                print(f"ERROR: {cid} stage CLI failed: {res.stderr}", file=sys.stderr)
                return 1
            out = json.loads(res.stdout)
            if not out.get("staged") or out.get("deduplicated") is not False:
                print(f"ERROR: {cid} unexpected stage output: {out}", file=sys.stderr)
                return 1
            if out.get("reviewStatus") != "pending_human_review":
                print(f"ERROR: {cid} reviewStatus is not pending_human_review", file=sys.stderr)
                return 1

            pid = out["proposalId"]
            staged_ids.append(pid)
            disk_file = tmp_dir / f"{pid}.json"
            if not disk_file.exists():
                print(f"ERROR: {cid} expected staged file {disk_file}", file=sys.stderr)
                return 1
            disk_doc = json.loads(disk_file.read_text(encoding="utf-8"))
            validate_against_schema_stdlib(disk_doc, schema)

            if entry["expectSourceFound"] is not None:
                if disk_doc["corpusCheck"]["sourceInstrumentFound"] != entry["expectSourceFound"]:
                    print(
                        f"ERROR: {cid} sourceInstrumentFound={disk_doc['corpusCheck']['sourceInstrumentFound']} "
                        f"!= {entry['expectSourceFound']}",
                        file=sys.stderr,
                    )
                    return 1
            if entry["expectTargetFound"] is not None:
                if disk_doc["corpusCheck"]["targetInstrumentFound"] != entry["expectTargetFound"]:
                    print(
                        f"ERROR: {cid} targetInstrumentFound={disk_doc['corpusCheck']['targetInstrumentFound']} "
                        f"!= {entry['expectTargetFound']}",
                        file=sys.stderr,
                    )
                    return 1

        # 2. Idempotent SHA-256 deduplication check
        dup_res = run_cli("trlaw_stage_proposal", VALID_PROPOSALS[0]["payload"], tmp_dir)
        if dup_res.returncode != 0:
            print(f"ERROR: Deduplication call failed: {dup_res.stderr}", file=sys.stderr)
            return 1
        dup_out = json.loads(dup_res.stdout)
        if not dup_out.get("deduplicated") or dup_out.get("proposalId") != staged_ids[0]:
            print(f"ERROR: Expected idempotent deduplication on PROP-VALID-01, got {dup_out}", file=sys.stderr)
            return 1
        if len(list(tmp_dir.glob("*.json"))) != len(VALID_PROPOSALS):
            print("ERROR: Duplicate file created despite identical contentSha256", file=sys.stderr)
            return 1

        # 3. List & filter verification
        list_all = json.loads(run_cli("trlaw_list_proposals", {}, tmp_dir).stdout)
        if list_all["totalCount"] != 8 or list_all["countsByKind"] != {
            "norm_conflict": 2,
            "implicit_exception": 2,
            "enabling_basis": 2,
            "functional_equivalence": 2,
        }:
            print(f"ERROR: Unexpected list_proposals summary: {list_all}", file=sys.stderr)
            return 1

        list_6698 = json.loads(
            run_cli("trlaw_list_proposals", {"instrumentNumber": "6698"}, tmp_dir).stdout
        )
        if list_6698["filteredCount"] != 2:
            print(f"ERROR: Expected 2 proposals touching 6698, got {list_6698['filteredCount']}", file=sys.stderr)
            return 1

        # 4. 16 adversarial fail-closed negative checks
        neg_dir = Path(tmp) / "neg_proposals"
        invalid_cases = build_invalid_cases()
        for neg_id, bad_payload, expected_err_substr in invalid_cases:
            v_res = run_cli("trlaw_validate_proposal", bad_payload, neg_dir)
            if v_res.returncode != 0:
                print(f"ERROR: {neg_id} validate should return structured JSON, failed with {v_res.stderr}", file=sys.stderr)
                return 1
            v_json = json.loads(v_res.stdout)
            if v_json.get("valid") is not False:
                print(f"ERROR: {neg_id} falsely validated as valid!", file=sys.stderr)
                return 1
            joined_errs = ";".join(v_json.get("errors", []))
            if expected_err_substr not in joined_errs:
                print(
                    f"ERROR: {neg_id} expected substring {expected_err_substr!r} in errors {joined_errs!r}",
                    file=sys.stderr,
                )
                return 1

            s_res = run_cli("trlaw_stage_proposal", bad_payload, neg_dir)
            if s_res.returncode == 0:
                print(f"ERROR: {neg_id} falsely succeeded in trlaw_stage_proposal!", file=sys.stderr)
                return 1
            if expected_err_substr not in s_res.stderr:
                print(
                    f"ERROR: {neg_id} stage stderr {s_res.stderr!r} missing {expected_err_substr!r}",
                    file=sys.stderr,
                )
                return 1
            if neg_dir.exists() and list(neg_dir.glob("*")):
                print(f"ERROR: {neg_id} wrote files to disk despite rejection!", file=sys.stderr)
                return 1

        # 5. JSON-RPC 2.0 stdio MCP server round-trip
        mcp_dir = Path(tmp) / "mcp_proposals"
        mcp_requests = [
            {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}},
            {"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}},
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {
                    "name": "trlaw_stage_proposal",
                    "arguments": VALID_PROPOSALS[4]["payload"],
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 4,
                "method": "tools/call",
                "params": {
                    "name": "trlaw_list_proposals",
                    "arguments": {"proposalKind": "enabling_basis"},
                },
            },
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "tools/call",
                "params": {
                    "name": "trlaw_stage_proposal",
                    "arguments": invalid_cases[11][1],  # Kelsen tier inversion
                },
            },
        ]
        mcp_env = os.environ.copy()
        mcp_env["TRLAW_PROPOSALS_DIR"] = str(mcp_dir)
        mcp_proc = subprocess.run(
            ["node", str(TOOL_PATH), "--mcp"],
            cwd=str(REPO_ROOT),
            env=mcp_env,
            input="\n".join(json.dumps(r, ensure_ascii=False) for r in mcp_requests) + "\n",
            text=True,
            capture_output=True,
            check=False,
        )
        if mcp_proc.returncode != 0:
            print(f"ERROR: MCP stdio server exited non-zero: {mcp_proc.stderr}", file=sys.stderr)
            return 1
        responses = {
            msg["id"]: msg
            for line in mcp_proc.stdout.splitlines()
            if line.strip()
            for msg in [json.loads(line)]
        }
        tool_names = {t["name"] for t in responses[2]["result"]["tools"]}
        for required_tool in (
            "trlaw_validate_proposal",
            "trlaw_stage_proposal",
            "trlaw_list_proposals",
        ):
            if required_tool not in tool_names:
                print(f"ERROR: MCP tools/list missing {required_tool}", file=sys.stderr)
                return 1
        mcp_staged = json.loads(responses[3]["result"]["content"][0]["text"])
        if not mcp_staged.get("staged") or mcp_staged.get("reviewStatus") != "pending_human_review":
            print(f"ERROR: MCP tools/call stage failed: {mcp_staged}", file=sys.stderr)
            return 1
        mcp_listed = json.loads(responses[4]["result"]["content"][0]["text"])
        if mcp_listed.get("filteredCount") != 1:
            print(f"ERROR: MCP tools/call list failed: {mcp_listed}", file=sys.stderr)
            return 1
        if "error" not in responses[5] or "kelsen_tier_inversion" not in responses[5]["error"]["message"]:
            print(f"ERROR: MCP tools/call failed to reject Kelsen inversion: {responses.get(5)}", file=sys.stderr)
            return 1

    # 6. Verify repository proposals/ directory has zero untracked scratch .json/.tmp files
    if REPO_PROPOSALS_DIR.exists():
        stray = [
            p.name
            for p in REPO_PROPOSALS_DIR.iterdir()
            if p.name != ".gitkeep"
        ]
        if stray:
            print(f"ERROR: Working-tree proposals/ contains non-.gitkeep files: {stray}", file=sys.stderr)
            return 1

    print(
        f"OK: Proposal staging queue verified ({len(VALID_PROPOSALS)}/{len(VALID_PROPOSALS)} valid across 4 kinds, "
        f"idempotent SHA-256 dedup, {len(invalid_cases)}/{len(invalid_cases)} fail-closed rejections, "
        f"MCP JSON-RPC 2.0 stdio round-trip & clean working tree)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

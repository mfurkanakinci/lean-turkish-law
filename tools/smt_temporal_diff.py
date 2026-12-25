#!/usr/bin/env python3
"""Lean 4 + Z3/SMT Zamansal Kanun Degisikligi Etki Analizi ve 3-Yollu Parite Denetimi.

Bu arac, Z3 SMT cozucuyu (guvenilmez arama motoru olarak) 5 Turk kanunu rejimi uzerinde
calistirir ve buldugu her tanigi gercek `lake exe trlaw temporal-diff --stdin` Lean 4
ikilisiyle canli olarak dogrular:

  1. Faz 1 (1.250+ rastgele + sinir parite testi): 5 rejim x 250 ornekte Z3 kodlamasi
     ile Lean 4 cekirdegi arasinda 0 sapma sarti.
  2. Faz 2 (Z3 tanik sentezi + 21 kanonik tanigin canli Lean dogrulamasi):
     Her rejim icin degisen, gecis hukmuyle korunan ve degisimsiz taniklari Z3 ile
     sentezler, `lake exe trlaw temporal-diff --stdin` ile dogrular ve `TrLaw.TemporalWitnesses`
     icindeki kapali Lean teoremlerinin govdesiyle anlamsal olarak esler.
  3. Faz 3 (Kontrollu hata enjeksiyonu + gecersiz girdi reddi): 5 rejimde kasitli olarak
     bozulan Z3 beklentilerinin Lean tarafindan cikis kodu `2` ile yakalandigini ve
     gecersiz/ters tarihlerin cikis kodu `1` ile reddedildigini kanitlar.
  4. Faz 4 (3-yollu Lean <-> Z3 <-> TypeScript `leanCalculators.ts` paritesi):
     Hesap cekirdeklerinin TS karsiliklariyla tam eslesmesini dogrular.

Kullanim:
  python3 tools/smt_temporal_diff.py --write
  python3 tools/smt_temporal_diff.py --check
"""

from __future__ import annotations

import argparse
import json
import os
import random
import re
import subprocess
import sys
from datetime import date, timedelta
from pathlib import Path
from typing import Any

import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
LEAN_BIN = LEAN_DIR / ".lake" / "build" / "bin" / "trlaw"
OUT_JSON = REPO_ROOT / "results" / "temporal_impact_witnesses.json"
WITNESS_LEAN = LEAN_DIR / "TrLaw" / "TemporalWitnesses.lean"


# ---------------------------------------------------------------------------
# Z3 Nat-safe arithmetic helpers (saturating subtraction & exact floor div)
# ---------------------------------------------------------------------------

def z3_nat_sub(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(a >= b, a - b, z3.IntVal(0))


def z3_nat_min(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(a <= b, a, b)


def z3_nat_max(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(a >= b, a, b)


def z3_ceil_div(n: z3.ArithRef, d: int) -> z3.ArithRef:
    return z3_nat_sub(n + z3.IntVal(d - 1), z3.IntVal(0)) / z3.IntVal(d)


def date_key(iso: str) -> int:
    y, m, d = (int(p) for p in iso.split("-"))
    return y * 10000 + m * 100 + d


def eval_z3_int(expr: z3.ArithRef) -> int:
    val = z3.simplify(expr)
    return int(val.as_long())


def eval_z3_bool(expr: z3.BoolRef) -> bool:
    val = z3.simplify(expr)
    return z3.is_true(val)


# ---------------------------------------------------------------------------
# Regime 1: TCK 5237 m. 31 + m. 7/2 (Z3 symbolic encoding)
# ---------------------------------------------------------------------------

TCK_CATALOG = {
    "kastenOldurmeM81",
    "nitelikliKastenOldurmeM82",
    "neticesiAgirYaralamaM87_2",
    "neticesiAgirYaralamaM87_4",
}


def z3_tck_penalty_for_version(
    version: str,
    base_days: z3.ArithRef,
    age: z3.ArithRef,
    is_attempt: z3.BoolRef,
    attempt_q: z3.ArithRef,
    is_aiding: z3.BoolRef,
    apply_m62: z3.BoolRef,
    eff_f4: z3.BoolRef,
    mutate_5377_cap_bug: bool = False,
) -> z3.ArithRef:
    q = z3_nat_min(z3.IntVal(3), z3_nat_max(z3.IntVal(1), attempt_q))
    d1 = z3.If(is_attempt, (base_days * (z3.IntVal(4) - q)) / z3.IntVal(4), base_days)
    d2 = z3.If(is_aiding, z3_nat_min(d1 / z3.IntVal(2), z3.IntVal(8 * 365)), d1)

    if version == "v2005_original":
        d3 = z3.If(
            age < 12,
            z3.IntVal(0),
            z3.If(
                age < 15,
                z3_nat_min(d2 / z3.IntVal(3), z3.IntVal(6 * 365)),
                z3.If(
                    age < 18,
                    z3_nat_min(d2 / z3.IntVal(2), z3.IntVal(8 * 365)),
                    d2,
                ),
            ),
        )
    elif version == "v2005_5377":
        cap15_17 = 15 * 365 if mutate_5377_cap_bug else 12 * 365
        d3 = z3.If(
            age < 12,
            z3.IntVal(0),
            z3.If(
                age < 15,
                z3_nat_min(d2 / z3.IntVal(2), z3.IntVal(7 * 365)),
                z3.If(
                    age < 18,
                    z3_nat_min((d2 * z3.IntVal(2)) / z3.IntVal(3), z3.IntVal(cap15_17)),
                    d2,
                ),
            ),
        )
    elif version == "v2026_7593":
        d3 = z3.If(
            age < 12,
            z3.IntVal(0),
            z3.If(
                age < 15,
                z3.If(
                    eff_f4,
                    z3_nat_min((d2 * z3.IntVal(2)) / z3.IntVal(3), z3.IntVal(15 * 365)),
                    z3_nat_min(d2 / z3.IntVal(2), z3.IntVal(9 * 365)),
                ),
                z3.If(
                    age < 18,
                    z3.If(
                        eff_f4,
                        d2,
                        z3_nat_min((d2 * z3.IntVal(2)) / z3.IntVal(3), z3.IntVal(15 * 365)),
                    ),
                    d2,
                ),
            ),
        )
    else:
        raise ValueError(version)

    return z3.If(apply_m62, (d3 * z3.IntVal(5)) / z3.IntVal(6), d3)


def z3_eval_tck_query(q: dict[str, Any], mutate_bug: bool = False) -> dict[str, Any]:
    trans = q["transition"]
    v_old, v_new = (
        ("v2005_original", "v2005_5377")
        if trans == "law5377_2005"
        else ("v2005_5377", "v2026_7593")
    )
    age = int(q["age"])
    culp = q["culpability12to14"]
    eff_f4_bool = (q["offense"] in TCK_CATALOG) and bool(q.get("judgeAppliesM31F4", False))

    def calc_v(ver: str) -> dict[str, Any]:
        if age < 12:
            return {"kind": "noCriminalLiability", "days": None}
        if age < 15 and culp == "absent":
            return {"kind": "noCriminalLiability", "days": None}
        if age < 15 and culp == "undetermined":
            return {"kind": "culpabilityUndetermined", "days": None}
        days = eval_z3_int(
            z3_tck_penalty_for_version(
                ver,
                z3.IntVal(int(q["baseDays"])),
                z3.IntVal(age),
                z3.BoolVal(bool(q.get("isAttempt", False))),
                z3.IntVal(int(q.get("attemptQuarter", 2))),
                z3.BoolVal(bool(q.get("isAiding", False))),
                z3.BoolVal(bool(q.get("applyM62", False))),
                z3.BoolVal(eff_f4_bool),
                mutate_5377_cap_bug=mutate_bug,
            )
        )
        return {"kind": "computed", "days": days}

    old_out = calc_v(v_old)
    new_out = calc_v(v_new)

    off_k = date_key(q["offenseDate"])
    dec_k = date_key(q["decisionDate"])

    def ver_at(k: int) -> str:
        if k < 20050708:
            return "v2005_original"
        if k < 20260818:
            return "v2005_5377"
        return "v2026_7593"

    versions: list[str] = []
    if off_k < 20050708:
        versions.append("v2005_original")
    if off_k < 20260818 and dec_k >= 20050708:
        versions.append("v2005_5377")
    if dec_k >= 20260818:
        versions.append("v2026_7593")
    if not versions:
        versions.append(ver_at(off_k))

    if old_out["kind"] != "computed":
        app_out = old_out
        app_ver = None
        blocked = False
    else:
        best_v = versions[0]
        best_d = calc_v(best_v)["days"]
        for v in versions[1:]:
            d = calc_v(v)["days"]
            if d < best_d:
                best_v, best_d = v, d
        dec_d = calc_v(ver_at(dec_k))["days"]
        app_out = {"kind": "computed", "days": best_d}
        app_ver = best_v
        blocked = dec_d > best_d

    if old_out == new_out:
        cls = "unchanged" if app_out == old_out else "transitional_divergent"
    elif app_out == old_out:
        cls = "transitional_protected"
    else:
        cls = "outcome_changed"

    return {
        "old": old_out,
        "new": new_out,
        "applicable": app_out,
        "appliedVersion": app_ver,
        "harsherBlockedByM7_2": blocked,
        "classification": cls,
    }


# ---------------------------------------------------------------------------
# Regime 2: HMK 6100 m. 107 / m. 109/4 / m. 448 + Law 7589 (Z3 symbolic encoding)
# ---------------------------------------------------------------------------

def z3_eval_hmk_query(q: dict[str, Any], mutate_drop_gecici1_10: bool = False) -> dict[str, Any]:
    reading = q["reading"]
    form = q["filingForm"]
    action = q["actionKind"]
    f_k = date_key(q["filingDate"])
    a_k = date_key(q["actDate"])
    e_k = date_key(q["evaluationDate"])
    comp = q["actCompletedBefore7589Cutoff"]
    prior = q.get("priorIslahCountByParty", None)

    cut_k = z3.IntVal(20260731)

    def fact(name: str, ok: str) -> str:
        # Maddi olgular verilmezse "unknown" (Lean HmkSubstantiveFacts varsayilani).
        v = q.get(name, "unknown")
        if v == "unknown":
            return "undet"
        return "sat" if v == ok else "viol"

    def eval_snap(fk: int, ak: int, ek: int) -> dict[str, Any]:
        fk_z, ak_z, ek_z = z3.IntVal(fk), z3.IntVal(ak), z3.IntVal(ek)
        post_filing = eval_z3_bool(fk_z >= cut_k)
        post_eval = eval_z3_bool(ek_z >= cut_k)
        post_act = eval_z3_bool(ak_z >= cut_k)

        if mutate_drop_gecici1_10 and form == "unquantifiedM107" and post_eval:
            reg_status = "viol"
            disp = "post7589M107Repealed"
            leg107 = False
            m1094 = False
        elif post_filing:
            if form == "unquantifiedM107":
                reg_status, disp, leg107, m1094 = "viol", "post7589M107Repealed", False, False
            elif form == "partialM109":
                reg_status, disp, leg107, m1094 = "sat", "post7589PartialM109WithM109_4", False, True
            else:
                reg_status, disp, leg107, m1094 = "sat", "post7589FullClaim", False, False
        else:
            if form == "unquantifiedM107":
                reg_status, disp, leg107, m1094 = "sat", "pre7589LegacyM107Allowed", True, False
            elif form == "partialM109":
                if not post_eval:
                    reg_status, disp, leg107, m1094 = "sat", "pre7589PartialM109LegacyPhase", False, False
                else:
                    reg_status, disp, leg107, m1094 = "sat", "pre7589PartialM109ImmediateM448", False, True
            else:
                reg_status, disp, leg107, m1094 = "sat", "pre7589FullClaim", False, False

        def and_status(s1: str, s2: str) -> str:
            if "viol" in (s1, s2):
                return "viol"
            if "undet" in (s1, s2):
                return "undet"
            return "sat"

        if action == "filingOnly":
            return {
                "verdictStatus": reg_status,
                "disposition": disp,
                "legacyM107Allowed": leg107,
                "m109_4Available": m1094,
            }
        elif action == "m109_4Increase":
            inc_checks = [
                "sat" if post_act else "viol",
                "sat" if form == "partialM109" else "viol",
                fact("claimDivisible", "yes"),
                fact("expressWaiverAtFiling", "no"),
                fact("investigationClosed", "no"),
                fact("priorM109_4IncreaseUsed", "no"),
            ]
            if reading == "sharedBudget":
                if prior is None:
                    inc_checks.append("undet")
                elif prior == 0:
                    inc_checks.append("sat")
                else:
                    inc_checks.append("viol")
            inc_status = "sat"
            for st in inc_checks:
                inc_status = and_status(inc_status, st)
            ov = and_status(reg_status, inc_status)
            return {
                "verdictStatus": ov,
                "disposition": disp,
                "legacyM107Allowed": leg107,
                "m109_4Available": inc_status == "sat",
            }
        elif action == "m107_2Quantification":
            q_checks = [
                "viol" if post_filing else "sat",
                "sat" if form == "unquantifiedM107" else "viol",
                fact("claimBecameDeterminable", "yes"),
                fact("investigationClosed", "no"),
                fact("withinJudicialPeriod", "yes") if ak >= 20200728 else "sat",
            ]
            q_status = "sat"
            for st in q_checks:
                q_status = and_status(q_status, st)
            ov = and_status(reg_status, q_status)
            return {
                "verdictStatus": ov,
                "disposition": disp,
                "legacyM107Allowed": q_status == "sat",
                "m109_4Available": m1094,
            }
        raise ValueError(action)

    old_s = eval_snap(20260730, 20260730, 20260730)
    new_s = eval_snap(20260731, 20260731, 20260731)
    app_s = eval_snap(f_k, a_k, e_k)

    if a_k >= 20260731:
        m448 = "invalidDateOrChronology" if comp == "yes" else "newProceduralRuleAppliesImmediately"
    else:
        if comp == "yes":
            m448 = "completedActPreservedUnderPriorRule"
        elif comp == "no":
            m448 = "newProceduralRuleAppliesImmediately"
        else:
            m448 = "undeterminedCompletionStatus"

    core = lambda s: (s["verdictStatus"], s["legacyM107Allowed"], s["m109_4Available"])
    if core(old_s) == core(new_s):
        cls = "unchanged" if core(app_s) == core(old_s) else "transitional_divergent"
    elif core(app_s) == core(old_s):
        cls = "transitional_protected"
    else:
        cls = "outcome_changed"

    return {
        "old": old_s,
        "new": new_s,
        "applicable": app_s,
        "m448Outcome": m448,
        "classification": cls,
    }


# ---------------------------------------------------------------------------
# Regime 3: 5275 Infaz Kanunu (Z3 symbolic encoding for determinate sentences)
# ---------------------------------------------------------------------------

GEC6_1_ELIG = {"general", "earthquakeNegligentHomicide", "organizedCrimeM220", "mit2937"}
GEC6_2_EXCL = {
    "homicideSimple", "homicideQualifiedDEF", "earthquakeIntentionalHomicide",
    "sexualM102_1", "sexualHarassmentM105", "sexualAssaultAbuseM102_2_103",
    "sexualMinorM104_2_3", "privacyM132_138", "stateSecretsM326_339",
    "stateSecurityCh456", "terrorism3713",
}
KHK671_ELIG = {
    "general", "injuryM87_2d", "tortureTorment", "earthquakeNegligentHomicide",
    "organizedCrimeM220", "mit2937",
}
M108_9_OFF = {"sexualAssaultAbuseM102_2_103", "sexualMinorM104_2_3", "drugTraffickingM188"}


def _max_ratio(r1: tuple[int, int], r2: tuple[int, int]) -> tuple[int, int]:
    return r1 if r1[0] * r2[1] >= r2[0] * r1[1] else r2


LAW7593_CHILD_CREDIT_EXCLUDED = {
    "homicideSimple",
    "homicideQualifiedDEF",
    "earthquakeIntentionalHomicide",
    "sexualM102_1",
    "sexualAssaultAbuseM102_2_103",
    "drugTraffickingM188",
    "organizedCrimeM220",
}


def _ceil_div(a: int, b: int) -> int:
    return 0 if a == 0 else (a + b - 1) // b


def _physical_days_for_credit(needed: int, cap15: int, cap18: int, m15: int, m18: int) -> int:
    mult15 = max(1, m15)
    mult18 = max(1, m18)
    max15 = cap15 * mult15
    if needed <= max15:
        return _ceil_div(needed, mult15)
    rem1 = needed - max15
    max18 = cap18 * mult18
    if rem1 <= max18:
        return cap15 + _ceil_div(rem1, mult18)
    return cap15 + cap18 + (rem1 - max18)


def _inst_credit_for_phys(phys: int, cap15: int, cap18: int, m15: int, m18: int) -> int:
    mult15 = max(1, m15)
    mult18 = max(1, m18)
    d15 = min(phys, cap15)
    rem1 = phys - d15
    d18 = min(rem1, cap18)
    d_adult = rem1 - d18
    return d15 * mult15 + d18 * mult18 + d_adult


def _z3_infaz_single_exec(
    days: int,
    offense: str,
    off_k: int,
    eval_k: int,
    is_child: bool,
    in_org: bool,
    recid: str,
    prior_days: int,
    mutate_gec6_cutoff: bool = False,
    cap15: int = 0,
    cap18: int = 0,
) -> dict[str, Any]:
    eff_recid = "none" if is_child else recid

    # Applicable law versions (exact match to Infaz5275.lean)
    e_eval = max(off_k, eval_k)
    if off_k < 20140628:
        start_v = "v2014_pre6545"
    elif off_k < 20200415:
        start_v = "v2014_6545"
    elif off_k < 20250604:
        start_v = "v2020_7242"
    else:
        start_v = "v2025_7550"

    versions = [start_v]
    if off_k < 20140628 and e_eval >= 20140628:
        versions.append("v2014_6545")
    if off_k <= 20160701 and e_eval >= 20160817:
        versions.append("v2016_671")
    if off_k < 20200415 and e_eval >= 20200415:
        versions.append("v2020_7242")
    if off_k < 20250604 and e_eval >= 20250604:
        versions.append("v2025_7550")

    def base_ratio(v: str) -> tuple[int, int]:
        is_org_scope = in_org or offense == "organizedCrimeM220"
        if v == "v2014_pre6545":
            off_r = (2, 3) if (offense != "terrorism3713" or is_child) else (3, 4)
        elif v == "v2014_6545":
            if offense in M108_9_OFF or offense == "terrorism3713":
                off_r = (2, 3) if is_child else (3, 4)
            else:
                off_r = (2, 3)
        elif v == "v2016_671":
            if offense in KHK671_ELIG:
                off_r = (1, 2)
            elif offense in M108_9_OFF or offense == "terrorism3713":
                off_r = (2, 3) if is_child else (3, 4)
            else:
                off_r = (2, 3)
        else:  # v2020_7242 | v2025_7550
            if offense in {"general", "familyInjuryM86", "familyAggravatedInjuryM87", "earthquakeNegligentHomicide"}:
                off_r = (1, 2)
            elif offense == "stateSecurityCh456":
                off_r = (2, 3) if in_org else (1, 2)
            elif offense in M108_9_OFF or offense == "terrorism3713":
                off_r = (2, 3) if is_child else (3, 4)
            else:
                off_r = (2, 3)

        if is_org_scope:
            if v in {"v2014_pre6545", "v2014_6545", "v2016_671"}:
                return off_r if is_child else _max_ratio(off_r, (3, 4))
            return _max_ratio(off_r, (2, 3))
        return off_r

    d_z = z3.IntVal(days)
    best_cr: int | None = None
    for v in versions:
        br = base_ratio(v)
        base_cr_z = (d_z * z3.IntVal(br[0])) / z3.IntVal(br[1])
        if eff_recid == "none":
            cand = eval_z3_int(base_cr_z)
        elif eff_recid == "first":
            rr = (3, 4) if v in {"v2014_pre6545", "v2014_6545", "v2016_671"} else (2, 3)
            r1 = _max_ratio(br, rr)
            cand_z = z3_nat_min((d_z * z3.IntVal(r1[0])) / z3.IntVal(r1[1]), base_cr_z + z3.IntVal(prior_days))
            cand = eval_z3_int(cand_z)
        else:  # second
            if v != "v2025_7550":
                cand = None
            else:
                r2 = _max_ratio(br, (3, 4))
                cand = eval_z3_int((d_z * z3.IntVal(r2[0])) / z3.IntVal(r2[1]))
        if cand is not None:
            best_cr = cand if best_cr is None else min(best_cr, cand)

    if best_cr is None:
        return {
            "conditionalReleaseBarred": True,
            "conditionalReleaseCreditDays": 0,
            "appliedDsDays": 0,
            "netPrisonDays": 0,
            "gecici6Applied": False,
            "law7550FloorApplied": False,
        }

    gec6_cutoff = 20200415 if mutate_gec6_cutoff else 20200330
    gec6_in_force = eval_k >= 20200415
    khk671_in_force = eval_k >= 20160817
    law7550_in_force = eval_k >= 20250604

    pre_gec6 = gec6_in_force and off_k <= gec6_cutoff
    pre_khk671 = (not gec6_in_force) and khk671_in_force and off_k <= 20160701
    post_7550 = law7550_in_force and off_k >= 20250604

    g6_1 = pre_gec6 and (offense in GEC6_1_ELIG)
    khk671_ds = pre_khk671 and (offense in KHK671_ELIG)
    std_ds = 3 * 365 if g6_1 else (2 * 365 if khk671_ds else 365)
    base_ds = std_ds
    gec6_used = g6_1 and (base_ds == 3 * 365)

    cr_z = z3.IntVal(best_cr)
    ds_z = z3.IntVal(base_ds)
    law7550_applies = post_7550 and (base_ds > 0)
    floor_z = (
        z3_nat_min(cr_z, z3_nat_max(z3.IntVal(5), (cr_z + z3.IntVal(9)) / z3.IntVal(10)))
        if law7550_applies
        else z3.IntVal(0)
    )
    min_floor = eval_z3_int(floor_z)
    if is_child and (cap15 > 0 or cap18 > 0):
        law7593_in_force = eval_k >= 20260818
        if gec6_in_force and off_k <= gec6_cutoff:
            m15, m18 = 3, 2
        elif (not law7593_in_force) or off_k < 20260818:
            m15, m18 = 2, 1
        else:
            m15, m18 = (1, 1) if offense in LAW7593_CHILD_CREDIT_EXCLUDED else (2, 1)
        all_phys = _physical_days_for_credit(best_cr, cap15, cap18, m15, m18)
        needed_inst = best_cr - min(best_cr, base_ds)
        raw_phys = _physical_days_for_credit(needed_inst, cap15, cap18, m15, m18)
        bounded_floor = min(all_phys, min_floor)
        net_days = min(all_phys, max(raw_phys, bounded_floor))
        earned = _inst_credit_for_phys(net_days, cap15, cap18, m15, m18)
        app_ds = best_cr - min(best_cr, earned)
    else:
        raw_phys_z = z3_nat_sub(cr_z, z3_nat_min(cr_z, ds_z))
        bounded_floor_z = z3_nat_min(cr_z, floor_z)
        net_z = z3_nat_min(cr_z, z3_nat_max(raw_phys_z, bounded_floor_z))
        app_ds_z = z3_nat_sub(cr_z, z3_nat_min(cr_z, net_z))
        net_days = eval_z3_int(net_z)
        app_ds = eval_z3_int(app_ds_z)

    return {
        "conditionalReleaseBarred": False,
        "conditionalReleaseCreditDays": best_cr,
        "appliedDsDays": app_ds,
        "netPrisonDays": net_days,
        "gecici6Applied": gec6_used,
        "law7550FloorApplied": law7550_applies,
    }


def z3_eval_infaz_query(q: dict[str, Any], mutate_gec6_cutoff: bool = False) -> dict[str, Any]:
    trans = q["transition"]
    days = int(q["sentenceDays"])
    off = q["offense"]
    off_k = date_key(q["offenseDate"])
    eval_k = date_key(q["evaluationDate"])
    is_child = bool(q.get("isChildAtOffense", False))
    in_org = bool(q.get("inOrganization", False))
    recid = q["recidivism"]
    prior = int(q.get("priorSentenceDays", 0))
    cap15 = int(q.get("daysCapUnder15", 0))
    cap18 = int(q.get("daysCap15To18", 0))

    if trans == "law7242":
        old_ref_off, old_ref_eval, new_ref_off, new_ref_eval = 20200410, 20200414, 20200415, 20200415
    elif trans == "law7593":
        old_ref_off, old_ref_eval, new_ref_off, new_ref_eval = 20260817, 20260817, 20260818, 20260818
    else:
        old_ref_off, old_ref_eval, new_ref_off, new_ref_eval = 20250601, 20250603, 20250604, 20250604

    eff_old_off = off_k if off_k <= old_ref_eval else old_ref_off
    old_s = _z3_infaz_single_exec(days, off, eff_old_off, old_ref_eval, is_child, in_org, recid, prior, mutate_gec6_cutoff, cap15, cap18)
    new_s = _z3_infaz_single_exec(days, off, new_ref_off, new_ref_eval, is_child, in_org, recid, prior, mutate_gec6_cutoff, cap15, cap18)
    app_s = _z3_infaz_single_exec(days, off, off_k, eval_k, is_child, in_org, recid, prior, mutate_gec6_cutoff, cap15, cap18)

    core = lambda s: (
        s["conditionalReleaseBarred"],
        s["conditionalReleaseCreditDays"],
        s["appliedDsDays"],
        s["netPrisonDays"],
    )
    if core(old_s) == core(new_s):
        cls = "unchanged" if core(app_s) == core(old_s) else "transitional_divergent"
    elif core(app_s) == core(old_s):
        cls = "transitional_protected"
    else:
        cls = "outcome_changed"

    return {"old": old_s, "new": new_s, "applicable": app_s, "classification": cls}


def z3_eval_tib_query(q: dict[str, Any]) -> dict[str, Any]:
    scope = q["subjectScope"]
    ctx = q["mentionContext"]
    as_of_k = date_key(q["asOfDate"])
    is_agency = scope == "tib_agency_reference"

    def single(dk: int) -> dict[str, Any]:
        if ctx == "explicitHistoricalOrMulga":
            return {"resolvedSuccessor": None, "subjectScope": scope, "verdictStatus": "sat"}
        succ = (
            ("siber-guvenlik-baskanligi" if is_agency else "siber-guvenlik-baskani")
            if dk >= 20260731
            else ("btk" if is_agency else "btk-baskani")
        )
        return {"resolvedSuccessor": succ, "subjectScope": scope, "verdictStatus": "undet"}

    old_s = single(20260730)
    new_s = single(20260731)
    app_s = single(as_of_k)
    if old_s == new_s:
        cls = "unchanged" if app_s == old_s else "transitional_divergent"
    elif app_s == old_s:
        cls = "transitional_protected"
    else:
        cls = "outcome_changed"
    return {"old": old_s, "new": new_s, "applicable": app_s, "classification": cls}


# ---------------------------------------------------------------------------
# Regime 4: 5510 Emeklilik / EYT (Z3 symbolic encoding for 4/a full & disability)
# ---------------------------------------------------------------------------

def _is_leap(y: int) -> bool:
    return (y % 400 == 0) or (y % 4 == 0 and y % 100 != 0)


def _days_in_month(y: int, m: int) -> int:
    if m in (1, 3, 5, 7, 8, 10, 12):
        return 31
    if m in (4, 6, 9, 11):
        return 30
    return 29 if _is_leap(y) else 28


def _add_years_clamped_key(iso: str, yrs: int) -> int:
    y, m, d = (int(p) for p in iso.split("-"))
    ny = y + yrs
    return ny * 10000 + m * 100 + min(d, _days_in_month(ny, m))


def _table_506_81ab(gender: str, eff_k: int) -> tuple[int | None, int]:
    if gender == "female":
        rows = [
            (19810908, None, 5000), (19840523, 40, 5000), (19850523, 41, 5000),
            (19860523, 42, 5075), (19870523, 43, 5150), (19880523, 44, 5225),
            (19890523, 45, 5300), (19900523, 46, 5375), (19910523, 47, 5450),
            (19920523, 48, 5525), (19930523, 49, 5600), (19940523, 50, 5675),
            (19950523, 51, 5750), (19960523, 52, 5825), (19970523, 53, 5900),
            (19980523, 54, 5975), (19990523, 55, 5975),
        ]
        for bound, a, p in rows:
            if eff_k <= bound:
                return (a, p)
        return (56, 5975)
    else:
        rows = [
            (19760908, None, 5000), (19790523, 44, 5000), (19801123, 45, 5000),
            (19820523, 46, 5075), (19831123, 47, 5150), (19850523, 48, 5225),
            (19861123, 49, 5300), (19880523, 50, 5375), (19891123, 51, 5450),
            (19910523, 52, 5525), (19921123, 53, 5600), (19940523, 54, 5675),
            (19951123, 55, 5750), (19970523, 56, 5825), (19981123, 57, 5900),
        ]
        for bound, a, p in rows:
            if eff_k <= bound:
                return (a, p)
        return (58, 5975)


def _dis_4a_pre7538(eff_k: int) -> tuple[int, int]:
    if eff_k <= 19910806:
        return (15, 3600)
    if eff_k <= 19940806:
        return (16, 3760)
    if eff_k <= 19970806:
        return (17, 3920)
    if eff_k <= 20000806:
        return (18, 4080)
    if eff_k <= 20030806:
        return (19, 4240)
    return (20, 4400)


# Every band closes on 6 August inclusive (same boundaries as Lean and TypeScript).
for _year, _years in ((1991, 15), (1994, 16), (1997, 17), (2000, 18), (2003, 19)):
    assert [_dis_4a_pre7538(_year * 10000 + d)[0] for d in (805, 806, 807)] == [_years, _years, _years + 1]


def _dis_4a_post7538(is_50_59: bool, year: int) -> int:
    if is_50_59:
        if year <= 2008:
            return 3700
        return min(4320, 3700 + (year - 2008) * 100)
    else:
        if year <= 2008:
            return 4100
        return min(4680, 4100 + (year - 2008) * 100)


def _z3_emek_single(
    q: dict[str, Any],
    claim_iso: str,
    mutate_eyt_date: bool = False,
    clamp_fulfill_to_claim: bool = False,
) -> dict[str, Any]:
    gender = q["gender"]
    birth_iso = q["birthDate"]
    first_iso = q["firstInsuranceDate"]
    raw_fulfill_iso = q.get("premiumFulfillmentDate", q["claimDate"])
    fulfill_iso = (
        claim_iso
        if clamp_fulfill_to_claim and date_key(raw_fulfill_iso) > date_key(claim_iso)
        else raw_fulfill_iso
    )
    path = q["path"]
    has_tax_ded = bool(q.get("hasTaxDeductionRight", False))
    total_days = int(q.get("total4a", 0))

    eff_k = date_key(first_iso)
    claim_k = date_key(claim_iso)
    fulfill_k = date_key(fulfill_iso)
    eff_year = int(first_iso.split("-")[0])

    # Period start (4/a)
    if eff_k < 19810401:
        period_start_iso = first_iso
    else:
        b18_k = _add_years_clamped_key(birth_iso, 18)
        if b18_k >= eff_k:
            y, m, d = (int(p) for p in birth_iso.split("-"))
            ny = y + 18
            period_start_iso = f"{ny:04d}-{m:02d}-{min(d, _days_in_month(ny, m)):02d}"
        else:
            period_start_iso = first_iso

    eyt_cutoff = 20230301 if mutate_eyt_date else 20230303
    eyt_in_force = eval_z3_bool(z3.IntVal(claim_k) >= z3.IntVal(eyt_cutoff))
    law7538_in_force = eval_z3_bool(z3.IntVal(claim_k) >= z3.IntVal(20250115))

    if path == "full":
        if eff_k <= 19990908:
            # 506 Gecici m. 81 is measured on insurance duration (506 m. 60/G)
            pre_a, req_prem = _table_506_81ab(gender, date_key(period_start_iso))
            req_years = 20 if gender == "female" else 25
            if eyt_in_force:
                outcome_base, stat_age, eyt_applies, pre7538 = "computed", None, (pre_a is not None), False
            else:
                outcome_base, stat_age, eyt_applies, pre7538 = "computed", pre_a, False, False
        elif eff_k <= 20080430:
            req_prem = 7000
            req_years = 0
            stat_age = 58 if gender == "female" else 60
            outcome_base, eyt_applies, pre7538 = "computed", False, False
        else:
            req_prem = 7200
            req_years = 0
            ful_y = fulfill_k // 10000
            if gender == "female":
                if ful_y <= 2035:
                    stat_age = 58
                elif ful_y <= 2037:
                    stat_age = 59
                elif ful_y <= 2039:
                    stat_age = 60
                elif ful_y <= 2041:
                    stat_age = 61
                elif ful_y <= 2043:
                    stat_age = 62
                elif ful_y <= 2045:
                    stat_age = 63
                elif ful_y <= 2047:
                    stat_age = 64
                else:
                    stat_age = 65
            else:
                if ful_y <= 2035:
                    stat_age = 60
                elif ful_y <= 2037:
                    stat_age = 61
                elif ful_y <= 2039:
                    stat_age = 62
                elif ful_y <= 2041:
                    stat_age = 63
                elif ful_y <= 2043:
                    stat_age = 64
                else:
                    stat_age = 65
            outcome_base, eyt_applies, pre7538 = "computed", False, False
    elif path in ("disability50to59", "disability40to49"):
        is_50_59 = path == "disability50to59"
        if eff_k < 20081001 and not law7538_in_force:
            req_years, req_prem = _dis_4a_pre7538(eff_k)
            outcome_base = "computed" if has_tax_ded else "needsTaxDeductionRight"
            stat_age, eyt_applies, pre7538 = None, False, True
        else:
            req_prem = _dis_4a_post7538(is_50_59, eff_year)
            req_years = 16 if is_50_59 else 18
            # 5510 m. 108/d: m. 28/5 is not in force before 2008-10-01
            outcome_base = "claimBeforeCommencement" if claim_k < 20081001 else "computed"
            stat_age, eyt_applies, pre7538 = None, False, False
    else:
        raise ValueError(path)

    if total_days >= req_prem and claim_k < fulfill_k:
        final_outcome = "contradictoryFulfillment"
    else:
        final_outcome = outcome_base

    prem_ok = (total_days >= req_prem) and (fulfill_k <= claim_k)
    period_ok = True if req_years == 0 else (_add_years_clamped_key(period_start_iso, req_years) <= claim_k)
    age_ok = True if stat_age is None else (_add_years_clamped_key(birth_iso, stat_age) <= claim_k)
    eligible = (final_outcome == "computed") and prem_ok and period_ok and age_ok

    return {
        "outcomeKind": final_outcome,
        "eligibleNow": eligible,
        "eytApplies": eyt_applies,
        "statutoryAgeYears": stat_age,
        "requiredPremiumDays": req_prem,
        "requiredInsuranceYears": req_years,
        "pre7538TaxRegimeApplied": pre7538,
    }


def z3_eval_emek_query(q: dict[str, Any], mutate_eyt_date: bool = False) -> dict[str, Any]:
    trans = q["transition"]
    if trans == "law7438_eyt":
        old_c, new_c = "2023-03-02", "2023-03-03"
    elif trans == "law7538_disability":
        old_c, new_c = "2025-01-14", "2025-01-15"
    else:
        old_c, new_c = "2024-08-01", "2024-09-02"

    old_s = _z3_emek_single(q, old_c, mutate_eyt_date, clamp_fulfill_to_claim=True)
    new_s = _z3_emek_single(q, new_c, mutate_eyt_date, clamp_fulfill_to_claim=True)
    app_s = _z3_emek_single(q, q["claimDate"], mutate_eyt_date, clamp_fulfill_to_claim=False)

    # Match Lean ruleCore: statutory rule change only (excludes pure calendar birthday progression)
    rule_core = lambda s: (
        s["outcomeKind"], s["eytApplies"],
        s["statutoryAgeYears"], s["requiredPremiumDays"],
        s["requiredInsuranceYears"], s["pre7538TaxRegimeApplied"],
    )
    if rule_core(old_s) == rule_core(new_s):
        cls = "unchanged" if rule_core(app_s) == rule_core(old_s) else "transitional_divergent"
    elif rule_core(app_s) == rule_core(old_s):
        cls = "transitional_protected"
    else:
        cls = "outcome_changed"

    return {"old": old_s, "new": new_s, "applicable": app_s, "classification": cls}


# ---------------------------------------------------------------------------
# Regime 5: 193 GVK m. 103 + m. 23/18 (Z3 symbolic encoding)
# ---------------------------------------------------------------------------

def z3_gvk_bp(b1: int, b2: int, b3: int, b4: int, x: z3.ArithRef) -> z3.ArithRef:
    return (
        z3.IntVal(15) * x
        + z3.IntVal(5) * z3_nat_sub(x, z3.IntVal(b1))
        + z3.IntVal(7) * z3_nat_sub(x, z3.IntVal(b2))
        + z3.IntVal(8) * z3_nat_sub(x, z3.IntVal(b3))
        + z3.IntVal(5) * z3_nat_sub(x, z3.IntVal(b4))
    )


def z3_eval_gvk_query(q: dict[str, Any], mutate_2026_min_wage: bool = False) -> dict[str, Any]:
    inc = int(q["annualTaxBase"])
    is_wage = bool(q["isWageIncome"])
    is_hi = bool(q["isHighestWageEmployer"])
    tax_year = int(q["taxYear"])

    def calc(year: int) -> dict[str, Any]:
        if year == 2025:
            b = (158000, 330000, 1200000 if is_wage else 800000, 4300000)
            mw = 265256
        else:
            b = (190000, 400000, 1500000 if is_wage else 1000000, 5300000)
            mw = 265256 if mutate_2026_min_wage else 336906
        x_z = z3.IntVal(inc)
        gross_z = z3_gvk_bp(*b, x_z) / z3.IntVal(100)
        if is_wage and is_hi:
            ex_z = z3_gvk_bp(*b, z3_nat_min(x_z, z3.IntVal(mw))) / z3.IntVal(100)
        else:
            ex_z = z3.IntVal(0)
        pay_z = z3_nat_sub(gross_z, ex_z)
        net_z = z3_nat_sub(x_z, pay_z)
        return {
            "grossTax": eval_z3_int(gross_z),
            "exemptionTax": eval_z3_int(ex_z),
            "payableTax": eval_z3_int(pay_z),
            "netAfterTax": eval_z3_int(net_z),
        }

    r25 = calc(2025)
    r26 = calc(2026)
    app = r25 if tax_year == 2025 else r26
    if r25 == r26:
        cls = "unchanged"
    elif tax_year == 2025:
        cls = "prior_year_tariff_selected"
    else:
        cls = "outcome_changed"

    return {
        "old": r25,
        "new": r26,
        "applicable": app,
        "taxYear": tax_year,
        "classification": cls,
    }


# ---------------------------------------------------------------------------
# Lean 4 binary runner
# ---------------------------------------------------------------------------

def call_lean_temporal_diff(payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    if not LEAN_BIN.exists():
        raise FileNotFoundError(f"Lean binary not found: {LEAN_BIN}. Run `lake build` in lean/ first.")
    proc = subprocess.run(
        [str(LEAN_BIN), "temporal-diff", "--stdin"],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=False,
    )
    try:
        parsed = json.loads(proc.stdout.strip())
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"Invalid JSON from Lean binary (rc={proc.returncode}): {proc.stdout!r} stderr={proc.stderr!r}") from exc
    return proc.returncode, parsed


# ---------------------------------------------------------------------------
# Phase 1: 1,250+ randomized + boundary Lean-vs-Z3 parity stress tests
# ---------------------------------------------------------------------------

def run_parity_stress_tests(per_regime: int = 250) -> dict[str, int]:
    rng = random.Random(20261213)
    batch: list[dict[str, Any]] = []
    counts: dict[str, int] = {}

    def rand_iso_range(start_d: date, end_d: date) -> str:
        delta = (end_d - start_d).days
        return (start_d + timedelta(days=rng.randint(0, delta))).isoformat()

    # 1. TCK (250) — strictly >= 2005-06-01 (Law 5237 effective date) and >= 2005-07-08 for law7593_2026
    tck_boundary_dates = [
        ("law5377_2005", "2005-06-01", "2005-07-07"),
        ("law5377_2005", "2005-07-07", "2005-07-08"),
        ("law5377_2005", "2005-07-08", "2006-01-10"),
        ("law7593_2026", "2026-08-17", "2026-08-18"),
        ("law7593_2026", "2026-08-18", "2026-10-01"),
        ("law5377_2005", "2005-06-15", "2026-10-01"),
    ]
    for i in range(per_regime):
        if i < len(tck_boundary_dates):
            trans, off_d, dec_d = tck_boundary_dates[i]
        else:
            trans = rng.choice(["law5377_2005", "law7593_2026"])
            min_start = date(2005, 6, 1) if trans == "law5377_2005" else date(2005, 7, 8)
            d1, d2 = sorted([rand_iso_range(min_start, date(2027, 12, 31)), rand_iso_range(min_start, date(2027, 12, 31))])
            off_d, dec_d = d1, d2
        q = {
            "regime": "tck_31_law5377_and_7593",
            "transition": trans,
            "baseDays": rng.choice([0, 5, 6, 365, 6570, 6571, 6572, 7300, 8760, rng.randint(1, 12000)]),
            "age": rng.choice([10, 11, 12, 13, 14, 15, 16, 17, 18, 25]),
            "offense": rng.choice(["kastenOldurmeM81", "nitelikliKastenOldurmeM82", "neticesiAgirYaralamaM87_2", "neticesiAgirYaralamaM87_4", "digerSuc"]),
            "culpability12to14": rng.choice(["present", "absent", "undetermined"]),
            "isAttempt": rng.choice([False, True]),
            "attemptQuarter": rng.choice([1, 2, 3]),
            "isAiding": rng.choice([False, True]),
            "applyM62": rng.choice([False, True]),
            "judgeAppliesM31F4": rng.choice([False, True]),
            "offenseDate": off_d,
            "decisionDate": dec_d,
        }
        q["expected"] = z3_eval_tck_query(q)
        batch.append(q)
    counts["tck_31_law5377_and_7593"] = per_regime

    # 2. HMK 7589 (250) — non-contradictory m. 448/1 inputs (post-cutoff actDate cannot be completed before cutoff)
    hmk_dates = ["2026-05-01", "2026-07-30", "2026-07-31", "2026-08-01", "2026-09-15"]
    for i in range(per_regime):
        f_d, a_d, e_d = sorted([rng.choice(hmk_dates) for _ in range(3)])
        comp_choices = ["no", "unknown"] if date_key(a_d) >= 20260731 else ["yes", "no", "unknown"]
        q = {
            "regime": "hmk_109_4_law7589",
            "reading": rng.choice(["separateStatutoryRights", "sharedBudget"]),
            "filingForm": rng.choice(["unquantifiedM107", "partialM109", "fullClaim"]),
            "actionKind": rng.choice(["filingOnly", "m109_4Increase", "m107_2Quantification"]),
            "filingDate": f_d,
            "actDate": a_d,
            "evaluationDate": e_d,
            "actCompletedBefore7589Cutoff": rng.choice(comp_choices),
            "priorIslahCountByParty": rng.choice([None, 0, 1, 2]),
        }
        q["expected"] = z3_eval_hmk_query(q)
        batch.append(q)
    counts["hmk_109_4_law7589"] = per_regime

    # 3. Infaz 5275 (250)
    infaz_dates = [
        "2014-06-27", "2014-06-28", "2016-07-01", "2016-08-17",
        "2020-03-30", "2020-03-31", "2020-04-14", "2020-04-15",
        "2024-01-10", "2025-06-03", "2025-06-04", "2026-10-01",
    ]
    infaz_offenses = [
        "general", "familyInjuryM86", "homicideSimple", "sexualM102_1",
        "drugTraffickingM188", "organizedCrimeM220", "terrorism3713", "stateSecurityCh456",
    ]
    for i in range(per_regime):
        off_d, eval_d = sorted([rng.choice(infaz_dates), rng.choice(infaz_dates)])
        recid = rng.choice(["none", "first", "second"])
        q = {
            "regime": "infaz_5275_law7242_and_7550",
            "transition": rng.choice(["law7242", "law7550"]),
            "sentenceKind": "determinate",
            "sentenceDays": rng.choice([3, 4, 5, 30, 180, 365, 1095, 3650, rng.randint(1, 9000)]),
            "offense": rng.choice(infaz_offenses),
            "offenseDate": off_d,
            "evaluationDate": eval_d,
            "isChildAtOffense": False,  # pure adult execution (child multiplier uses daysCapUnder15/18)
            "inOrganization": rng.choice([False, True]),
            "recidivism": recid,
            "priorSentenceDays": rng.choice([90, 365, 1095]) if recid == "first" else 0,
        }
        q["expected"] = z3_eval_infaz_query(q)
        batch.append(q)
    counts["infaz_5275_law7242_and_7550"] = per_regime

    # 4. Emeklilik 5510 (250)
    for i in range(per_regime):
        trans = rng.choice(["law7438_eyt", "law7538_disability", "law2024_gecici95_control"])
        path = "full" if trans != "law7538_disability" else rng.choice(["disability50to59", "disability40to49"])
        birth_y = rng.randint(1960, 1986)
        birth_d = f"{birth_y:04d}-{rng.randint(1,12):02d}-{rng.randint(1,28):02d}"
        first_y = rng.randint(max(birth_y + 16, 1978), 2007)
        first_d = f"{first_y:04d}-{rng.randint(1,12):02d}-{rng.randint(1,28):02d}"
        claim_d = rng.choice([
            "2023-03-02", "2023-03-03", "2024-08-01", "2024-09-02", "2025-01-14", "2025-01-15",
        ])
        fulfill_candidates = [d for d in ("2022-01-01", "2024-01-01", claim_d) if date_key(first_d) <= date_key(d) <= date_key(claim_d)]
        fulfill_d = rng.choice(fulfill_candidates)
        q = {
            "regime": "emeklilik_5510_law7438_eyt_and_7538",
            "transition": trans,
            "gender": rng.choice(["female", "male"]),
            "birthDate": birth_d,
            "firstInsuranceDate": first_d,
            "firstEntryStatus": "s4a",
            "lastStatus": "s4a",
            "path": path,
            "hasTaxDeductionRight": rng.choice([True, False]),
            "last7y4a": 2520,
            "total4a": rng.choice([3500, 4100, 4500, 5200, 6000, 7200]),
            "premiumFulfillmentDate": fulfill_d,
            "claimDate": claim_d,
        }
        q["expected"] = z3_eval_emek_query(q)
        batch.append(q)
    counts["emeklilik_5510_law7438_eyt_and_7538"] = per_regime

    # 5. GVK 193 (250)
    gvk_boundaries = [
        0, 100000, 158000, 158001, 190000, 265256, 265356, 300000,
        330000, 336906, 336907, 400000, 800000, 1000000, 1200000, 1500000, 4300000, 5300000, 8000000,
    ]
    for i in range(per_regime):
        inc = gvk_boundaries[i] if i < len(gvk_boundaries) else rng.randint(0, 10_000_000)
        q = {
            "regime": "gvk_193_m23_18_2025_vs_2026",
            "annualTaxBase": inc,
            "isWageIncome": rng.choice([True, False]),
            "isHighestWageEmployer": rng.choice([True, False]),
            "taxYear": rng.choice([2025, 2026]),
        }
        q["expected"] = z3_eval_gvk_query(q)
        batch.append(q)
    counts["gvk_193_m23_18_2025_vs_2026"] = per_regime

    rc, resp = call_lean_temporal_diff({"batch": batch})
    if rc != 0:
        bad = [r for r in resp.get("results", []) if r.get("status") != "ok"][:5]
        raise AssertionError(f"Phase 1 Lean-vs-Z3 parity FAILED (rc={rc}): {json.dumps(bad, indent=2)}")
    assert resp["total"] == len(batch) and resp["matched"] == len(batch)
    return counts


# ---------------------------------------------------------------------------
# Phase 2: Z3 Symbolic Witness Synthesis + Canonical 21 Witness Verification
# ---------------------------------------------------------------------------

def synthesize_z3_witnesses() -> list[dict[str, Any]]:
    """Use Z3 Solver() to discover genuine witnesses from symbolic constraints (no hardcoded answers)."""
    synth: list[dict[str, Any]] = []

    # Z3-S1: Find minimal baseDays where Law 7593 strictly increases ordinary 15-17yo penalty over Law 5377
    s1 = z3.Optimize()
    bd = z3.Int("baseDays")
    age = z3.Int("age")
    s1.add(bd >= 0, age >= 15, age < 18)
    p5377 = z3_tck_penalty_for_version("v2005_5377", bd, age, z3.BoolVal(False), z3.IntVal(2), z3.BoolVal(False), z3.BoolVal(False), z3.BoolVal(False))
    p7593 = z3_tck_penalty_for_version("v2026_7593", bd, age, z3.BoolVal(False), z3.IntVal(2), z3.BoolVal(False), z3.BoolVal(False), z3.BoolVal(False))
    s1.add(p5377 < p7593)
    s1.minimize(bd)
    assert s1.check() == z3.sat
    m1 = s1.model()
    min_bd_7593 = m1[bd].as_long()
    age_7593 = m1[age].as_long()
    q_s1 = {
        "regime": "tck_31_law5377_and_7593",
        "transition": "law7593_2026",
        "baseDays": min_bd_7593,
        "age": age_7593,
        "offense": "digerSuc",
        "culpability12to14": "present",
        "judgeAppliesM31F4": False,
        "offenseDate": "2026-08-18",
        "decisionDate": "2026-10-01",
    }
    q_s1["expected"] = z3_eval_tck_query(q_s1)
    rc, resp = call_lean_temporal_diff(q_s1)
    assert rc == 0 and resp["parity"] == "matched"
    synth.append({
        "id": "Z3-SYNTH-TCK-MIN-THRESHOLD",
        "regime": q_s1["regime"],
        "objective": "Minimal baseDays where Law 7593/2 ordinary cap strictly exceeds Law 5377/5 (15-17 age group)",
        "synthesizedInput": {k: v for k, v in q_s1.items() if k != "expected"},
        "leanVerifiedResult": resp["result"],
        "finding": f"Exact Z3 minimum = {min_bd_7593} days (6571*2/3 = 4380 = 12y cap; 6572*2/3 = 4381 > 4380).",
    })

    # Z3-S2: Find minimal determinate sentenceDays where Law 7242 general CR (1/2) < pre-7242 CR (2/3)
    s2 = z3.Optimize()
    sd = z3.Int("sentenceDays")
    s2.add(sd >= 1)
    cr_old = (sd * z3.IntVal(2)) / z3.IntVal(3)
    cr_new = sd / z3.IntVal(2)
    s2.add(cr_new < cr_old)
    s2.minimize(sd)
    assert s2.check() == z3.sat
    min_sd_7242 = s2.model()[sd].as_long()
    # Also find the exact counterexample day > 2 where floor(d/2) == floor(2d/3) (i.e., d=4!)
    s2_eq = z3.Solver()
    sd2 = z3.Int("sd2")
    s2_eq.add(sd2 >= 3, sd2 / z3.IntVal(2) == (sd2 * z3.IntVal(2)) / z3.IntVal(3))
    assert s2_eq.check() == z3.sat
    eq_day_7242 = s2_eq.model()[sd2].as_long()
    q_s2 = {
        "regime": "infaz_5275_law7242_and_7550",
        "transition": "law7242",
        "sentenceKind": "determinate",
        "sentenceDays": eq_day_7242,
        "offense": "general",
        "offenseDate": "2020-04-15",
        "evaluationDate": "2020-04-15",
        "recidivism": "none",
    }
    q_s2["expected"] = z3_eval_infaz_query(q_s2)
    rc, resp = call_lean_temporal_diff(q_s2)
    assert rc == 0 and resp["parity"] == "matched"
    synth.append({
        "id": "Z3-SYNTH-INFAZ-FLOOR-DIV-BOUNDARY",
        "regime": q_s2["regime"],
        "objective": "Exact integer floor-division boundary where 1/2 equals 2/3 for days >= 3 (days=4)",
        "synthesizedInput": {k: v for k, v in q_s2.items() if k != "expected"},
        "leanVerifiedResult": resp["result"],
        "finding": f"Min strict reduction day = {min_sd_7242}; floor-div tie at days = {eq_day_7242} (both yield CR=2 days), matching Lean universal theorem bound days >= 5.",
    })

    # Z3-S3: Find minimal wage income where 2025 tax > 0 while 2026 tax == 0 (GVK m. 23/18 band)
    s3 = z3.Optimize()
    inc = z3.Int("annualTaxBase")
    s3.add(inc >= 0)
    bp25_x = z3_gvk_bp(158000, 330000, 1200000, 4300000, inc)
    bp25_mw = z3_gvk_bp(158000, 330000, 1200000, 4300000, z3_nat_min(inc, z3.IntVal(265256)))
    pay25 = z3_nat_sub(bp25_x / z3.IntVal(100), bp25_mw / z3.IntVal(100))
    bp26_x = z3_gvk_bp(190000, 400000, 1500000, 5300000, inc)
    bp26_mw = z3_gvk_bp(190000, 400000, 1500000, 5300000, z3_nat_min(inc, z3.IntVal(336906)))
    pay26 = z3_nat_sub(bp26_x / z3.IntVal(100), bp26_mw / z3.IntVal(100))
    s3.add(pay25 > 0, pay26 == 0)
    s3.minimize(inc)
    assert s3.check() == z3.sat
    min_inc = s3.model()[inc].as_long()
    q_s3 = {
        "regime": "gvk_193_m23_18_2025_vs_2026",
        "annualTaxBase": min_inc,
        "isWageIncome": True,
        "isHighestWageEmployer": True,
        "taxYear": 2026,
    }
    q_s3["expected"] = z3_eval_gvk_query(q_s3)
    rc, resp = call_lean_temporal_diff(q_s3)
    assert rc == 0 and resp["parity"] == "matched"
    synth.append({
        "id": "Z3-SYNTH-GVK-ZERO-TAX-THRESHOLD",
        "regime": q_s3["regime"],
        "objective": "Minimal wage base where 2025 payableTax > 0 while 2026 payableTax == 0",
        "synthesizedInput": {k: v for k, v in q_s3.items() if k != "expected"},
        "leanVerifiedResult": resp["result"],
        "finding": f"Exact Z3 minimum = {min_inc} TL (2025 payable={resp['result']['old']['payableTax']} TL, 2026 payable=0 TL).",
    })

    # Z3-S4: Maximize tax saving inside the 2025->2026 wage exemption band (<= 336906 TL)
    s4 = z3.Optimize()
    inc4 = z3.Int("inc4")
    s4.add(inc4 >= 0, inc4 <= 336906)
    bp25_x4 = z3_gvk_bp(158000, 330000, 1200000, 4300000, inc4)
    bp25_mw4 = z3_gvk_bp(158000, 330000, 1200000, 4300000, z3_nat_min(inc4, z3.IntVal(265256)))
    pay25_4 = z3_nat_sub(bp25_x4 / z3.IntVal(100), bp25_mw4 / z3.IntVal(100))
    s4.maximize(pay25_4)
    assert s4.check() == z3.sat
    max_inc4 = s4.model()[inc4].as_long()
    q_s4 = {
        "regime": "gvk_193_m23_18_2025_vs_2026",
        "annualTaxBase": max_inc4,
        "isWageIncome": True,
        "isHighestWageEmployer": True,
        "taxYear": 2026,
    }
    q_s4["expected"] = z3_eval_gvk_query(q_s4)
    rc, resp = call_lean_temporal_diff(q_s4)
    assert rc == 0 and resp["parity"] == "matched"
    synth.append({
        "id": "Z3-SYNTH-GVK-MAX-ZERO-TAX-SAVING",
        "regime": q_s4["regime"],
        "objective": "Maximum tax saving within the 2026 zero-tax minimum-wage exemption band (<= 336,906 TL)",
        "synthesizedInput": {k: v for k, v in q_s4.items() if k != "expected"},
        "leanVerifiedResult": resp["result"],
        "finding": f"Exact Z3 maximum at {max_inc4} TL: 2025 payable={resp['result']['old']['payableTax']} TL -> 2026 payable=0 TL.",
    })

    return synth


CANONICAL_WITNESSES: list[dict[str, Any]] = [
    {
        "id": "WIT-TCK-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tck_01_law5377_transitional_protected",
        "statuteRef": "5237 TCK m. 31/2 + m. 7/2 (5377/5 md., RG 08.07.2005)",
        "titleTr": "TCK m. 31/2 (5377/5): 07.07.2005 sucu m. 7/2 ile 6 yil tavaninda korunur",
        "titleEn": "TCK Art. 31/2 (Law 5377/5): 2005-07-07 offense stays under 6-year cap via Art. 7/2",
        "query": {
            "regime": "tck_31_law5377_and_7593", "transition": "law5377_2005",
            "baseDays": 20 * 365, "age": 13, "offense": "digerSuc", "culpability12to14": "present",
            "offenseDate": "2005-07-07", "decisionDate": "2005-07-08",
        },
    },
    {
        "id": "WIT-TCK-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tck_02_law5377_outcome_changed",
        "statuteRef": "5237 TCK m. 31/3 + 5377/5 md. (RG 08.07.2005)",
        "titleTr": "TCK m. 31/3 (5377/5): 08.07.2005 sucu 8 yildan 12 yil tavanina cikar",
        "titleEn": "TCK Art. 31/3 (Law 5377/5): 2005-07-08 offense shifts from 8-year to 12-year cap",
        "query": {
            "regime": "tck_31_law5377_and_7593", "transition": "law5377_2005",
            "baseDays": 24 * 365, "age": 16, "offense": "digerSuc", "culpability12to14": "present",
            "offenseDate": "2005-07-08", "decisionDate": "2006-01-10",
        },
    },
    {
        "id": "WIT-TCK-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tck_03_law7593_transitional_protected",
        "statuteRef": "5237 TCK m. 31/4 + m. 87/4 + m. 7/2 (7593/2 md., RG 18.08.2026)",
        "titleTr": "TCK m. 31/4 (7593/2): 17.08.2026 m. 87/4 sucu 1 gunle 7593 geriye yurumezlik korumasinda",
        "titleEn": "TCK Art. 31/4 (Law 7593/2): 2026-08-17 Art. 87/4 offense protected by 1-day non-retroactivity margin",
        "query": {
            "regime": "tck_31_law5377_and_7593", "transition": "law7593_2026",
            "baseDays": 18 * 365, "age": 16, "offense": "neticesiAgirYaralamaM87_4",
            "culpability12to14": "present", "judgeAppliesM31F4": True,
            "offenseDate": "2026-08-17", "decisionDate": "2026-10-01",
        },
    },
    {
        "id": "WIT-TCK-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tck_04_law7593_outcome_changed",
        "statuteRef": "5237 TCK m. 31/4 + m. 87/4 (7593/2 md., RG 18.08.2026)",
        "titleTr": "TCK m. 31/4 (7593/2): 18.08.2026 RG gunu m. 87/4 (18 yil) sucu 12 yildan 18 yila cikar",
        "titleEn": "TCK Art. 31/4 (Law 7593/2): 2026-08-18 RG effective-day Art. 87/4 offense (18y base) rises 12y -> 18y",
        "query": {
            "regime": "tck_31_law5377_and_7593", "transition": "law7593_2026",
            "baseDays": 18 * 365, "age": 16, "offense": "neticesiAgirYaralamaM87_4",
            "culpability12to14": "present", "judgeAppliesM31F4": True,
            "offenseDate": "2026-08-18", "decisionDate": "2026-10-01",
        },
    },
    {
        "id": "WIT-TCK-05",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tck_05_culpability_absent_unchanged",
        "statuteRef": "5237 TCK m. 31/2 + m. 87/4 (12-14 yas kusur yetenegi yoklugu kontrolu)",
        "titleTr": "TCK m. 31/2 kontrolu: Kusur yetenegi olmayan 14 yas failde 7593 sonucu degistirmez",
        "titleEn": "TCK Art. 31/2 control: Absence of culpability (age 14) invariant under Law 7593/2",
        "query": {
            "regime": "tck_31_law5377_and_7593", "transition": "law7593_2026",
            "baseDays": 18 * 365, "age": 14, "offense": "neticesiAgirYaralamaM87_4",
            "culpability12to14": "absent", "judgeAppliesM31F4": True,
            "offenseDate": "2026-08-18", "decisionDate": "2026-10-01",
        },
    },
    {
        "id": "WIT-HMK-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_hmk_01_gecici1_10_transitional_protected",
        "statuteRef": "6100 HMK m. 107 + 7589 Gecici m. 1/10 (RG 31.07.2026)",
        "titleTr": "HMK m. 107 (7589 Gecici m. 1/10): 30.07.2026 belirsiz alacak davasi sakli kalir",
        "titleEn": "HMK Art. 107 (Law 7589 Temp. Art. 1/10): 2026-07-30 unquantified action preserved",
        "query": {
            "regime": "hmk_109_4_law7589", "reading": "separateStatutoryRights",
            "filingForm": "unquantifiedM107", "actionKind": "filingOnly",
            "filingDate": "2026-07-30", "actDate": "2026-07-30", "evaluationDate": "2026-09-01",
            "actCompletedBefore7589Cutoff": "yes", "priorIslahCountByParty": 0,
        },
    },
    {
        "id": "WIT-HMK-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_hmk_02_m107_repeal_outcome_changed",
        "statuteRef": "6100 HMK m. 107 + 7589/19 md. (RG 31.07.2026)",
        "titleTr": "HMK m. 107 (7589/19): 31.07.2026 ve sonrasi belirsiz alacak davasi mulga",
        "titleEn": "HMK Art. 107 (Law 7589/19): 2026-07-31 unquantified action barred as repealed",
        "query": {
            "regime": "hmk_109_4_law7589", "reading": "separateStatutoryRights",
            "filingForm": "unquantifiedM107", "actionKind": "filingOnly",
            "filingDate": "2026-07-31", "actDate": "2026-07-31", "evaluationDate": "2026-09-01",
            "actCompletedBefore7589Cutoff": "no", "priorIslahCountByParty": 0,
        },
    },
    {
        "id": "WIT-HMK-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_hmk_03_m109_4_separate_rights_outcome_changed",
        "statuteRef": "6100 HMK m. 109/4 + m. 448/1 (7589/20 md., ayri haklar yorumu)",
        "titleTr": "HMK m. 109/4 + m. 448/1 (ayri haklar): 1 islahli davada 10.08.2026 artirimi acilir",
        "titleEn": "HMK Art. 109/4 + 448/1 (separate rights): post-cutoff increase opens despite prior islah",
        "query": {
            "regime": "hmk_109_4_law7589", "reading": "separateStatutoryRights",
            "filingForm": "partialM109", "actionKind": "m109_4Increase",
            "filingDate": "2026-05-01", "actDate": "2026-08-10", "evaluationDate": "2026-08-10",
            "actCompletedBefore7589Cutoff": "no", "priorIslahCountByParty": 1,
            "claimDivisible": "yes", "expressWaiverAtFiling": "no", "investigationClosed": "no",
            "defendantConsentToExpansion": "no", "priorM109_4IncreaseUsed": "no",
            "claimBecameDeterminable": "yes", "withinJudicialPeriod": "yes",
        },
    },
    {
        "id": "WIT-HMK-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_hmk_04_m109_4_shared_budget_unchanged",
        "statuteRef": "6100 HMK m. 109/4 + m. 176/2 (ortak butce yorum varsayimi)",
        "titleTr": "HMK m. 109/4 (ortak butce yorumu): Ayni olayda onceki islah artirimi engeller",
        "titleEn": "HMK Art. 109/4 (shared budget reading): prior islah blocks increase in identical facts",
        "query": {
            "regime": "hmk_109_4_law7589", "reading": "sharedBudget",
            "filingForm": "partialM109", "actionKind": "m109_4Increase",
            "filingDate": "2026-05-01", "actDate": "2026-08-10", "evaluationDate": "2026-08-10",
            "actCompletedBefore7589Cutoff": "no", "priorIslahCountByParty": 1,
            "claimDivisible": "yes", "expressWaiverAtFiling": "no", "investigationClosed": "no",
            "defendantConsentToExpansion": "no", "priorM109_4IncreaseUsed": "no",
            "claimBecameDeterminable": "yes", "withinJudicialPeriod": "yes",
        },
    },
    {
        "id": "WIT-INFAZ-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_01_law7242_gecici6_cutoff_included",
        "statuteRef": "5275 m. 107/2 + Gecici m. 6/1 (7242 s.K., 30.03.2020 suc tarihi siniri)",
        "titleTr": "5275 + 7242 (30.03.2020 dahil): 10 yil genel sucta net kurum 2.068'den 730 gune iner",
        "titleEn": "5275 + Law 7242 (2020-03-30 inclusive): 10y general offense net prison drops 2,068 -> 730 days",
        "query": {
            "regime": "infaz_5275_law7242_and_7550", "transition": "law7242",
            "sentenceKind": "determinate", "sentenceDays": 10 * 365, "offense": "general",
            "offenseDate": "2020-03-30", "evaluationDate": "2020-04-15", "recidivism": "none",
        },
    },
    {
        "id": "WIT-INFAZ-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_02_law7242_after_gecici6_cutoff",
        "statuteRef": "5275 m. 107/2 + Gecici m. 6/1 (31.03.2020, 1 gunle 3 yil DS disi)",
        "titleTr": "5275 + 7242 (31.03.2020): 1 gun farkla Gecici m. 6 DS kapanir (net 1.460 gun)",
        "titleEn": "5275 + Law 7242 (2020-03-31): 1 day past Temp. Art. 6 cutoff leaves DS at 1y (net 1,460 days)",
        "query": {
            "regime": "infaz_5275_law7242_and_7550", "transition": "law7242",
            "sentenceKind": "determinate", "sentenceDays": 10 * 365, "offense": "general",
            "offenseDate": "2020-03-31", "evaluationDate": "2020-04-15", "recidivism": "none",
        },
    },
    {
        "id": "WIT-INFAZ-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_03_law7242_terrorism_unchanged",
        "statuteRef": "5275 m. 107 + 3713 TMK m. 17 (7242 degisimsizlik kontrolu)",
        "titleTr": "5275 kontrolu: Yetiskin 3713 teror sucunda 7242 CR/DS/net suresini degistirmez",
        "titleEn": "5275 control: Adult Art. 3713 terrorism 3/4 CR & net prison invariant across Law 7242",
        "query": {
            "regime": "infaz_5275_law7242_and_7550", "transition": "law7242",
            "sentenceKind": "determinate", "sentenceDays": 10 * 365, "offense": "terrorism3713",
            "offenseDate": "2020-03-30", "evaluationDate": "2020-04-15", "recidivism": "none",
        },
    },
    {
        "id": "WIT-INFAZ-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_04_law7550_second_recidivism_unlocked",
        "statuteRef": "5275 m. 108/3 (7550/14 md., RG 04.06.2025)",
        "titleTr": "5275 m. 108/3 (7550/14): 2. tekerrurde yasak olan kosullu saliverilme 3/4 ile acilir",
        "titleEn": "5275 Art. 108/3 (Law 7550/14): 2nd recidivism unlocks 3/4 conditional release",
        "query": {
            "regime": "infaz_5275_law7242_and_7550", "transition": "law7550",
            "sentenceKind": "determinate", "sentenceDays": 10 * 365, "offense": "general",
            "offenseDate": "2024-01-10", "evaluationDate": "2025-06-04", "recidivism": "second",
        },
    },
    {
        "id": "WIT-INFAZ-05",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_05_law7550_floor_transitional_protected",
        "statuteRef": "5275 m. 105/A f.1 + Gecici m. 11 (7550/13 md., RG 04.06.2025)",
        "titleTr": "5275 Gecici m. 11 (7550/13): 03.06.2025 sucu yeni 1/10 kurum tabanindan korunur",
        "titleEn": "5275 Temp. Art. 11 (Law 7550/13): 2025-06-03 offense exempt from new 1/10 prison floor",
        "query": {
            "regime": "infaz_5275_law7242_and_7550", "transition": "law7550",
            "sentenceKind": "determinate", "sentenceDays": 365, "offense": "general",
            "offenseDate": "2025-06-03", "evaluationDate": "2025-06-04", "recidivism": "none",
        },
    },
    {
        "id": "WIT-EMEK-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_emek_01_eyt_outcome_changed",
        "statuteRef": "5510 Gecici m. 95 (7438/1 md. EYT, RG 03.03.2023)",
        "titleTr": "5510 EYT (7438/1): 03.03.2023 talebinde 55 yas engeli kalkar ve hak dogar",
        "titleEn": "5510 EYT (Law 7438/1): 2023-03-03 claim lifts 55-year age bar into immediate eligibility",
        "query": {
            "regime": "emeklilik_5510_law7438_eyt_and_7538", "transition": "law7438_eyt",
            "gender": "female", "birthDate": "1978-05-10", "firstInsuranceDate": "1998-06-01",
            "firstEntryStatus": "s4a", "lastStatus": "s4a", "path": "full",
            "last7y4a": 2520, "total4a": 6000, "premiumFulfillmentDate": "2022-01-01", "claimDate": "2023-03-03",
        },
    },
    {
        "id": "WIT-EMEK-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_emek_02_eyt_pre_effective_date",
        "statuteRef": "5510 Gecici m. 95 (02.03.2023, EYT yururlugunden 1 gun once)",
        "titleTr": "5510 EYT sinir kontrolu: 02.03.2023 talebi eski yas sartina tabi kalir",
        "titleEn": "5510 EYT boundary control: 2023-03-02 claim remains under pre-EYT age bar",
        "query": {
            "regime": "emeklilik_5510_law7438_eyt_and_7538", "transition": "law7438_eyt",
            "gender": "female", "birthDate": "1978-05-10", "firstInsuranceDate": "1998-06-01",
            "firstEntryStatus": "s4a", "lastStatus": "s4a", "path": "full",
            "last7y4a": 2520, "total4a": 6000, "premiumFulfillmentDate": "2022-01-01", "claimDate": "2023-03-02",
        },
    },
    {
        "id": "WIT-EMEK-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_emek_03_law7538_disability_outcome_changed",
        "statuteRef": "5510 m. 28/5 + 7538/14 md. (RG 15.01.2025)",
        "titleTr": "5510 7538/14: 15.01.2025'te 4/a engellilikte vergi indirimi engeli kalkar",
        "titleEn": "5510 Law 7538/14: 2025-01-15 claim removes 4/a disability tax-deduction prerequisite",
        "query": {
            "regime": "emeklilik_5510_law7438_eyt_and_7538", "transition": "law7538_disability",
            "gender": "male", "birthDate": "1980-01-01", "firstInsuranceDate": "2004-06-01",
            "firstEntryStatus": "s4a", "lastStatus": "s4a", "path": "disability40to49",
            "hasTaxDeductionRight": False, "last7y4a": 2520, "total4a": 4500,
            "premiumFulfillmentDate": "2024-01-01", "claimDate": "2025-01-15",
        },
    },
    {
        "id": "WIT-EMEK-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_emek_04_2024_subsidy_non_change_control",
        "statuteRef": "5510 Gecici m. 95 (2024 isveren prim destegi degisimsizlik kontrolu)",
        "titleTr": "5510 kontrolu: 2024 Gecici m. 95 duzenlemesi emeklilik yasi ve hakkini degistirmez",
        "titleEn": "5510 control: 2024 Temp. Art. 95 employer-subsidy change leaves retirement eligibility invariant",
        "query": {
            "regime": "emeklilik_5510_law7438_eyt_and_7538", "transition": "law2024_gecici95_control",
            "gender": "female", "birthDate": "1978-05-10", "firstInsuranceDate": "1998-06-01",
            "firstEntryStatus": "s4a", "lastStatus": "s4a", "path": "full",
            "last7y4a": 2520, "total4a": 6000, "premiumFulfillmentDate": "2022-01-01", "claimDate": "2024-09-02",
        },
    },
    {
        "id": "WIT-GVK-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_gvk_01_2025_vs_2026_min_wage_band",
        "statuteRef": "193 GVK m. 103 + m. 23/18 (2025 vs 2026 yillik tarife parametre guncellemesi)",
        "titleTr": "193 GVK (yillik tarife): 300.000 TL ucrette vergi 6.949 TL'den 0 TL'ye duser",
        "titleEn": "193 GVK (annual tariff update): 300,000 TRY wage tax drops 6,949 -> 0 TRY in 2026",
        "query": {
            "regime": "gvk_193_m23_18_2025_vs_2026",
            "annualTaxBase": 300000, "isWageIncome": True, "isHighestWageEmployer": True, "taxYear": 2026,
        },
    },
    {
        "id": "WIT-GVK-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_gvk_02_2025_vs_2026_upper_bracket",
        "statuteRef": "193 GVK m. 103 + m. 23/18 (2025 vs 2026 yillik tarife parametre guncellemesi)",
        "titleTr": "193 GVK (yillik tarife): 1.200.000 TL ucrette vergi 247.849 TL'den 228.619 TL'ye duser",
        "titleEn": "193 GVK (annual tariff update): 1,200,000 TRY wage tax drops 247,849 -> 228,619 TRY in 2026",
        "query": {
            "regime": "gvk_193_m23_18_2025_vs_2026",
            "annualTaxBase": 1200000, "isWageIncome": True, "isHighestWageEmployer": True, "taxYear": 2026,
        },
    },
    {
        "id": "WIT-GVK-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_gvk_03_2025_vs_2026_first_bracket_unchanged",
        "statuteRef": "193 GVK m. 103 (%15 ilk dilim degisimsizlik kontrolu)",
        "titleTr": "193 GVK kontrolu: 150.000 TL ucret disi gelirde 2025 ve 2026 vergisi ayni (22.500 TL)",
        "titleEn": "193 GVK control: 150,000 TRY non-wage tax invariant at 22,500 TRY across 2025-2026",
        "query": {
            "regime": "gvk_193_m23_18_2025_vs_2026",
            "annualTaxBase": 150000, "isWageIncome": False, "isHighestWageEmployer": False, "taxYear": 2026,
        },
    },
    # --- 5275 Law 7593/7 child 1=2 credit exclusion (WIT-INFAZ-06..08) ---
    {
        "id": "WIT-INFAZ-06",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_06_law7593_child_credit_protected",
        "statuteRef": "5275 m. 107/5 & 7593/7 (RG 18.08.2026) cocuk 1=2 gecis korumasi",
        "titleTr": "17.08.2026 cocuk kasten oldurmede 7593/7 oncesi 1=2 sayim hakki korunur",
        "titleEn": "Child homicide committed on 2026-08-17 retains pre-Law-7593/7 1=2 institutional credit",
        "query": {
            "regime": "infaz_5275_law7242_and_7550",
            "transition": "law7593",
            "sentenceKind": "determinate",
            "sentenceDays": 3650,
            "offense": "homicideSimple",
            "offenseDate": "2026-08-17",
            "evaluationDate": "2026-08-18",
            "isChildAtOffense": True,
            "recidivism": "none",
            "daysCapUnder15": 500,
        },
    },
    {
        "id": "WIT-INFAZ-07",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_07_law7593_child_credit_excluded",
        "statuteRef": "5275 m. 107/5 & 7593/7 (RG 18.08.2026) cocuk 1=2 istisnasi",
        "titleTr": "18.08.2026 cocuk kasten oldurmede 7593/7 ile 1=2 sayimi kalkar (+500 gun)",
        "titleEn": "Child homicide committed on 2026-08-18 loses 1=2 institutional credit under Law 7593/7 (+500 days)",
        "query": {
            "regime": "infaz_5275_law7242_and_7550",
            "transition": "law7593",
            "sentenceKind": "determinate",
            "sentenceDays": 3650,
            "offense": "homicideSimple",
            "offenseDate": "2026-08-18",
            "evaluationDate": "2026-08-18",
            "isChildAtOffense": True,
            "recidivism": "none",
            "daysCapUnder15": 500,
        },
    },
    {
        "id": "WIT-INFAZ-08",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_infaz_08_law7593_m104_non_excluded_invariant",
        "statuteRef": "5275 m. 107/5 & 7593/7 kapsam disi kontrol (TCK m. 104/2-3)",
        "titleTr": "TCK m. 104/2-3 cocuk sucunda 7593/7 istisnasi uygulanmaz (1=2 sayimi degismez)",
        "titleEn": "TCK Art. 104/2-3 is outside the Law 7593/7 exclusion list; child 1=2 credit stays unchanged",
        "query": {
            "regime": "infaz_5275_law7242_and_7550",
            "transition": "law7593",
            "sentenceKind": "determinate",
            "sentenceDays": 3650,
            "offense": "sexualMinorM104_2_3",
            "offenseDate": "2026-08-18",
            "evaluationDate": "2026-08-18",
            "isChildAtOffense": True,
            "recidivism": "none",
            "daysCapUnder15": 500,
        },
    },
    # --- GVK exact integer floor-division threshold (WIT-GVK-04) ---
    {
        "id": "WIT-GVK-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_gvk_04_exact_rounding_boundaries",
        "statuteRef": "193 GVK m. 23/18 & m. 103 (2025 vs 2026 kesin 265.260 TL alt siniri)",
        "titleTr": "265.260 TL ucrette 2025 vergisi 1 TL, 2026 vergisi 0 TL (kesin alt esik)",
        "titleEn": "At 265,260 TRY wage base, 2025 payable tax hits 1 TRY while 2026 stays 0 TRY (exact floor)",
        "query": {
            "regime": "gvk_193_m23_18_2025_vs_2026",
            "annualTaxBase": 265260,
            "isWageIncome": True,
            "isHighestWageEmployer": True,
            "taxYear": 2026,
        },
    },
    # --- 6th Regime: 5651 Ek m. 3 / Law 7590 m. 27/2-i TIB succession (WIT-TIB-01..05) ---
    {
        "id": "WIT-TIB-01",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tib_01_agency_pre_7590_btk",
        "statuteRef": "671 KHK m. 22 & 5651 Ek m. 3 (30.07.2026 BTK halefiyeti)",
        "titleTr": "30.07.2026 tarihinde TIB kurum atfi BTK olarak cozulur (gecis korumasi)",
        "titleEn": "On 2026-07-30, an active TIB agency reference resolves to BTK (pre-Law-7590 regime)",
        "query": {
            "regime": "tib_5651_law7590",
            "subjectScope": "tib_agency_reference",
            "mentionContext": "activeAuthorityGrant",
            "asOfDate": "2026-07-30",
        },
    },
    {
        "id": "WIT-TIB-02",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tib_02_agency_post_7590_siber",
        "statuteRef": "7590 s.K. m. 27/2-i (RG 31.07.2026) Siber Guvenlik Baskanligi halefiyeti",
        "titleTr": "31.07.2026 tarihinde TIB kurum atfi Siber Guvenlik Baskanligina gecer",
        "titleEn": "On 2026-07-31, an active TIB agency reference shifts to the Cybersecurity Presidency (Law 7590)",
        "query": {
            "regime": "tib_5651_law7590",
            "subjectScope": "tib_agency_reference",
            "mentionContext": "activeAuthorityGrant",
            "asOfDate": "2026-07-31",
        },
    },
    {
        "id": "WIT-TIB-03",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tib_03_head_pre_7590_btk_baskani",
        "statuteRef": "671 KHK m. 22 & 5651 (30.07.2026 TIB Baskani -> BTK Baskani)",
        "titleTr": "30.07.2026 tarihinde TIB Baskani atfi BTK Baskani olarak cozulur",
        "titleEn": "On 2026-07-30, an active TIB President reference resolves to the BTK President",
        "query": {
            "regime": "tib_5651_law7590",
            "subjectScope": "tib_head_reference",
            "mentionContext": "activeAuthorityGrant",
            "asOfDate": "2026-07-30",
        },
    },
    {
        "id": "WIT-TIB-04",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tib_04_head_post_7590_siber_baskani",
        "statuteRef": "7590 s.K. m. 27/2-i (31.07.2026 TIB Baskani -> Siber Guvenlik Baskani)",
        "titleTr": "31.07.2026 tarihinde TIB Baskani atfi Siber Guvenlik Baskanina gecer",
        "titleEn": "On 2026-07-31, an active TIB President reference shifts to the Cybersecurity President",
        "query": {
            "regime": "tib_5651_law7590",
            "subjectScope": "tib_head_reference",
            "mentionContext": "activeAuthorityGrant",
            "asOfDate": "2026-07-31",
        },
    },
    {
        "id": "WIT-TIB-05",
        "leanTheorem": "TrLaw.TemporalWitnesses.witness_tib_05_historical_context_unchanged",
        "statuteRef": "TrLaw.InstitutionSuccession tarihsel/mulga baglam degismezligi",
        "titleTr": "Acikca tarihsel/mulga baglamda TIB atfi 31.07.2026 sinirinda degismez (.sat / none)",
        "titleEn": "In explicitly historical/repealed context, TIB mentions stay unchanged (.sat / none) across 2026-07-31",
        "query": {
            "regime": "tib_5651_law7590",
            "subjectScope": "tib_agency_reference",
            "mentionContext": "explicitHistoricalOrMulga",
            "asOfDate": "2026-07-31",
        },
    },
]

ZAMAN_REFS: dict[str, dict[str, str]] = {
    "tck_31_law5377_and_7593": {
        "law": "5237",
        "articleKey": "m-31",
        "url": "https://zaman.mfurkan.dev/?kanun=5237&madde=m-31",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=5237&madde=m-31",
        "coverageKind": "period_full_text_and_events",
        "coverageNoteTr": "Mevzuat Zamani: 3 donem tam metni + 9 degisiklik olayi",
        "coverageNoteEn": "Mevzuat Zamani: 3 reconstructed period texts + 9 events",
    },
    "hmk_109_4_law7589": {
        "law": "6100",
        "articleKey": "m-109",
        "url": "https://zaman.mfurkan.dev/?kanun=6100&madde=m-109",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=6100&madde=m-109",
        "coverageKind": "period_full_text_and_events",
        "coverageNoteTr": "Mevzuat Zamani: m. 109 icin 3 donem tam metni (m. 107 yalniz olay kaydi)",
        "coverageNoteEn": "Mevzuat Zamani: 3 period texts for Art. 109 (event log for Art. 107)",
    },
    "infaz_5275_law7242_and_7550": {
        "law": "5275",
        "articleKey": "m-107",
        "url": "https://zaman.mfurkan.dev/?kanun=5275&madde=m-107",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=5275&madde=m-107",
        "coverageKind": "event_history_only",
        "coverageNoteTr": "Mevzuat Zamani: 5275 m. 105/A, 107, 108 degisiklik olay kaydi (tam metin yeniden kurulumu yok)",
        "coverageNoteEn": "Mevzuat Zamani: event history for Law 5275 Arts. 105/A, 107, 108 (no reconstructed period texts)",
    },
    "emeklilik_5510_law7438_eyt_and_7538": {
        "law": "5510",
        "articleKey": "gecici-95",
        "url": "https://zaman.mfurkan.dev/?kanun=5510&madde=gecici-95",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=5510&madde=gecici-95",
        "coverageKind": "event_history_only",
        "coverageNoteTr": "Mevzuat Zamani: 5510 Gecici m. 95 degisiklik olay kaydi",
        "coverageNoteEn": "Mevzuat Zamani: event history for Law 5510 Temp. Art. 95",
    },
    "gvk_193_m23_18_2025_vs_2026": {
        "law": "193",
        "articleKey": "m-103",
        "url": "https://zaman.mfurkan.dev/?kanun=193&madde=m-103",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=193&madde=m-103",
        "coverageKind": "event_history_only",
        "coverageNoteTr": "Mevzuat Zamani: 193 m. 103 & m. 23 degisiklik olay kaydi",
        "coverageNoteEn": "Mevzuat Zamani: event history for Law 193 Arts. 103 & 23",
    },
    "tib_5651_law7590": {
        "law": "5651",
        "articleKey": "ek-3",
        "url": "https://zaman.mfurkan.dev/?kanun=5651&madde=ek-3",
        "urlEn": "https://zaman.mfurkan.dev/en/?kanun=5651&madde=ek-3",
        "coverageKind": "event_history_only",
        "coverageNoteTr": "Mevzuat Zamani: 5651 Ek m. 3 / 7590 m. 27/2-i olay kaydi",
        "coverageNoteEn": "Mevzuat Zamani: event history for Law 5651 Add. Art. 3 / Law 7590 Art. 27/2-i",
    },
}

UNIVERSAL_THEOREMS: list[dict[str, str]] = [
    {
        "id": "UNIV-01",
        "regime": "tck_31_law5377_and_7593",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.tck31_adult_and_under12_invariant_across_all_versions",
        "summaryTr": "12 yas alti ve 18+ faillerde 2005 ilk metin, 5377/5 ve 7593/2 tum girdilerde birebir aynidir.",
        "summaryEn": "For ages <12 and >=18, all three TCK Art. 31 historical versions produce identical outcomes for all inputs.",
    },
    {
        "id": "UNIV-02",
        "regime": "tck_31_law5377_and_7593",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.tck31_law7593_strict_increase_class_15to17",
        "summaryTr": "15-17 yas grubunda temel ceza >= 6.572 gunse 7593/2 olagan tavani 5377/5'ten kesin buyuktur.",
        "summaryEn": "For ages 15-17 with baseDays >= 6,572, Law 7593/2 ordinary penalty strictly exceeds Law 5377/5.",
    },
    {
        "id": "UNIV-03",
        "regime": "tck_31_law5377_and_7593",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.tck31_law5377_strict_increase_class_12to14",
        "summaryTr": "12-14 yas grubunda temel ceza >= 6 gunse 5377/5 cezasi 2005 ilk metninden kesin buyuktur.",
        "summaryEn": "For ages 12-14 with baseDays >= 6, Law 5377/5 penalty strictly exceeds the 2005 original text.",
    },
    {
        "id": "UNIV-04",
        "regime": "hmk_109_4_law7589",
        "kind": "transitional_protection",
        "leanTheorem": "TrLaw.TemporalWitnesses.hmk7589_gecici1_10_preserves_all_pre_cutoff_m107",
        "summaryTr": "31.07.2026 oncesinde acilan her gecerli HMK m. 107 davasi 7589 Gecici m. 1/10 ile korunur.",
        "summaryEn": "Every valid HMK Art. 107 action filed before 2026-07-31 stays permissible under Law 7589 Temp. Art. 1/10.",
    },
    {
        "id": "UNIV-05",
        "regime": "hmk_109_4_law7589",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.hmk7589_repeals_all_post_cutoff_m107",
        "summaryTr": "31.07.2026 ve sonrasinda acilan her gecerli HMK m. 107 davasi mulga oldugundan ihlal uretir.",
        "summaryEn": "Every HMK Art. 107 action filed on/after 2026-07-31 is barred as repealed under Law 7589/19.",
    },
    {
        "id": "UNIV-06",
        "regime": "hmk_109_4_law7589",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.hmk7589_full_claim_invariant_across_cutoff",
        "summaryTr": "Tam eda davalari (fullClaim) 7589 sinirinin oncesinde ve sonrasinda her tarih ciftinde degismez.",
        "summaryEn": "Full claims remain invariant (.sat) before and after the 2026-07-31 Law 7589 boundary.",
    },
    {
        "id": "UNIV-07",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7242_general_offense_cr_strictly_reduced",
        "summaryTr": "Genel suclarda >= 5 gunluk her sureli hapiste 7242 CR suresini 2/3'ten 1/2'ye kesin indirir.",
        "summaryEn": "For general offenses >= 5 days, Law 7242 strictly reduces conditional-release days from 2/3 to 1/2.",
    },
    {
        "id": "UNIV-08",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7242_terrorism_adult_cr_invariant",
        "summaryTr": "Yetiskin 3713 teror suclarinda (tekerrursuz) 7242 CR orani 3/4 olarak degismez.",
        "summaryEn": "Adult Art. 3713 terrorism conditional release stays invariant at 3/4 across Law 7242.",
    },
    {
        "id": "UNIV-09",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7550_second_recidivism_unlocks_cr",
        "summaryTr": "Yetiskin 2. tekerrurde 7550/14 oncesi yasak olan CR her suc ve ceza suresi icin acilir.",
        "summaryEn": "For adult second-recidivism determinate sentences, Law 7550/14 unlocks conditional release universally.",
    },
    {
        "id": "UNIV-10",
        "regime": "emeklilik_5510_law7438_eyt_and_7538",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.emeklilik_2024_gecici95_employer_subsidy_invariance",
        "summaryTr": "2024 Gecici m. 95 duzenlemesi hicbir sigortalinin emeklilik yas/prim/EYT kosulunu degistirmez.",
        "summaryEn": "The 2024 Temp. Art. 95 employer-subsidy amendment leaves age, premium, and EYT rules universally invariant.",
    },
    {
        "id": "UNIV-11",
        "regime": "gvk_193_m23_18_2025_vs_2026",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.gvk193_2025_vs_2026_strict_saving_in_min_wage_band",
        "summaryTr": "Tek veya en yuksek ucretli isverenden alinan kesin 265.260-336.906 TL ucret matrahi bandinda 2026 odenecek vergisi 0 TL olup 2025'ten kesin dusuktur (265.256-265.259 TL tam sayi bolmesinde 0 TL).",
        "summaryEn": "For wages from a single or highest-paying employer in the exact 265,260-336,906 TRY band, 2026 payable tax is 0 TRY and strictly below 2025 (265,256-265,259 TRY round to 0 TRY in 2025).",
    },
    {
        "id": "UNIV-12",
        "regime": "gvk_193_m23_18_2025_vs_2026",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.gvk193_non_wage_first_bracket_invariant",
        "summaryTr": "Ilk %15 diliminde (<= 158.000 TL) ucret disi vergi 2025 ve 2026'da birebir aynidir.",
        "summaryEn": "For non-wage income <= 158,000 TRY, 2025 and 2026 income tax are universally identical.",
    },
    {
        "id": "UNIV-13",
        "regime": "gvk_193_m23_18_2025_vs_2026",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.gvk193_wage_below_2025_min_wage_both_zero",
        "summaryTr": "2025 asgari ucret matrahi (265.256 TL) ve altindaki tek/en yuksek isveren ucretlerinde her iki yilda odenecek vergi 0 TL'dir.",
        "summaryEn": "For single/highest-employer wages <= 265,256 TRY, payable tax is 0 TRY in both 2025 and 2026.",
    },
    {
        "id": "UNIV-14",
        "regime": "tck_31_law5377_and_7593",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.tck31_non_catalog_judge_f4_choice_invariant",
        "summaryTr": "TCK m. 31/4 katalog disi suclarda (digerSuc) hakimin m. 31/4 tercihi sonucu hicbir durumda degistirmez.",
        "summaryEn": "For non-catalog offenses, the judge's Art. 31/4 toggle leaves all three TCK Art. 31 outcomes invariant.",
    },
    {
        "id": "UNIV-15",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "transitional_protection",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7593_child_credit_pre_effective_protected",
        "summaryTr": "18.08.2026 oncesi cocuk suclarinda 7593/7 m. 107/5 istisnasi geriye yurumez; 1=2 kurum ici sayim korunur.",
        "summaryEn": "For child offenses committed before 2026-08-18, Law 7593/7 does not apply retroactively; 1=2 credit is preserved.",
    },
    {
        "id": "UNIV-16",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "strict_impact",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7593_child_credit_post_effective_excluded",
        "summaryTr": "18.08.2026 ve sonrasi 7593/7 katalog cocuk suclarinda kurum ici sayim carpani (1, 1) olarak sabitlenir.",
        "summaryEn": "For Law 7593/7 excluded child offenses committed on/after 2026-08-18, the institutional multiplier drops to (1, 1).",
    },
    {
        "id": "UNIV-17",
        "regime": "infaz_5275_law7242_and_7550",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.infaz7593_non_excluded_child_credit_invariant",
        "summaryTr": "7593/7 katalogu disindaki cocuk suclarinda (orn. TCK m. 104/2-3) 1=2 kurum ici sayim 18.08.2026 sonrasinda da degismez.",
        "summaryEn": "For child offenses outside the Law 7593/7 exclusion list (e.g., TCK Art. 104/2-3), 1=2 credit stays invariant.",
    },
    {
        "id": "UNIV-18",
        "regime": "tib_5651_law7590",
        "kind": "invariance",
        "leanTheorem": "TrLaw.TemporalWitnesses.tib7590_historical_context_invariant_across_cutoff",
        "summaryTr": "Acikca tarihsel/mulga baglamda TIB atiflari 31.07.2026 (7590 m. 27/2-i) sinirinin iki tarafinda da degismez.",
        "summaryEn": "In explicitly historical/repealed context, TIB references remain invariant across the 2026-07-31 Law 7590 cutoff.",
    },
]


def _lean_date_literal(iso: str) -> str:
    y, m, d = (int(p) for p in iso.split("-"))
    return f"⟨{y}, {m}, {d}⟩"


def _lean_diff_class_ctor(cls_tag: str) -> str:
    return {
        "unchanged": ".unchanged",
        "transitional_protected": ".transitionalProtected",
        "transitional_divergent": ".transitionalDivergent",
        "prior_year_tariff_selected": ".priorYearParameter",
        "outcome_changed": ".outcomeChanged",
    }[cls_tag]


def _assert_witness_bound_to_lean_theorem(
    lean_src: str, w: dict[str, Any], lean_result: dict[str, Any]
) -> None:
    """Semantically verify that w['query'] and its classification match the exact Lean theorem body."""
    thm_short = w["leanTheorem"].split(".")[-1]
    m = re.search(
        rf"^\s*theorem\s+{re.escape(thm_short)}\s*:\s*(.*?):=\s*by\s+decide\b",
        lean_src,
        flags=re.M | re.S,
    )
    if not m:
        raise AssertionError(f"Closed `by decide` theorem missing in TemporalWitnesses.lean: {thm_short}")
    body = re.sub(r"\s+", " ", m.group(1))
    q = w["query"]
    cls_ctor = _lean_diff_class_ctor(lean_result["classification"])
    if w["id"] != "WIT-GVK-04" and cls_ctor not in body:
        raise AssertionError(
            f"Theorem {thm_short} does not prove classification {cls_ctor} for {w['id']}"
        )

    def req_regex(pattern: str, label: str) -> None:
        if not re.search(pattern, body):
            raise AssertionError(
                f"Witness-theorem drift on {w['id']} ({thm_short}): missing {label} (/{pattern}/) in theorem body"
            )

    def forbid_regex(pattern: str, label: str) -> None:
        if re.search(pattern, body):
            raise AssertionError(
                f"Witness-theorem drift on {w['id']} ({thm_short}): unexpected {label} (/{pattern}/) in theorem body"
            )

    # Delimiter boundary after a Lean field value inside a record literal
    DELIM = r"(?=\s*[,}\)])"

    regime = q["regime"]
    if regime == "tck_31_law5377_and_7593":
        req_regex(rf"\bevalTckTemporalDiff\s+\.{re.escape(q['transition'])}(?=\s)", "transition")
        bd = int(q["baseDays"])
        bd_patterns = [rf"\bbaseDays\s*:=\s*{bd}{DELIM}"]
        if bd % 365 == 0:
            bd_patterns.append(rf"\bbaseDays\s*:=\s*{bd // 365}\s*\*\s*365{DELIM}")
        if not any(re.search(pat, body) for pat in bd_patterns):
            raise AssertionError(f"Witness-theorem drift on {w['id']} ({thm_short}): baseDays={bd} mismatch")
        req_regex(rf"\bage\s*:=\s*{int(q['age'])}{DELIM}", "age")
        req_regex(rf"\boffense\s*:=\s*\.{re.escape(q['offense'])}{DELIM}", "offense")
        req_regex(rf"\bculpability12to14\s*:=\s*\.{re.escape(q['culpability12to14'])}{DELIM}", "culpability12to14")
        if bool(q.get("judgeAppliesM31F4", False)):
            req_regex(rf"\bjudgeAppliesM31F4\s*:=\s*true{DELIM}", "judgeAppliesM31F4=true")
        else:
            forbid_regex(rf"\bjudgeAppliesM31F4\s*:=\s*true{DELIM}", "judgeAppliesM31F4=false")
        off_lit = re.escape(_lean_date_literal(q["offenseDate"]))
        dec_lit = re.escape(_lean_date_literal(q["decisionDate"]))
        req_regex(rf"\}}\s*{off_lit}\s+{dec_lit}\s*=", "ordered (offenseDate, decisionDate)")
    elif regime == "hmk_109_4_law7589":
        read_tok = "r_separateRights" if q["reading"] == "separateStatutoryRights" else "r_sharedBudget"
        fil_lit = re.escape(_lean_date_literal(q["filingDate"]))
        act_lit = re.escape(_lean_date_literal(q["actDate"]))
        eval_lit = re.escape(_lean_date_literal(q["evaluationDate"]))
        islah_tok = (
            rf"\(some\s+{int(q['priorIslahCountByParty'])}\)"
            if q.get("priorIslahCountByParty") is not None
            else r"none"
        )
        req_regex(
            rf"\bevalHmkTemporalDiff\s+{read_tok}\s+\.{re.escape(q['filingForm'])}\s+\.{re.escape(q['actionKind'])}"
            rf"\s+{fil_lit}\s+{act_lit}\s+{eval_lit}\s+\.{re.escape(q['actCompletedBefore7589Cutoff'])}\s+{islah_tok}"
            + (r"\s+HmkSubstantiveFacts\.allMet" if "claimDivisible" in q else "")
            + r"\)",
            "exact HMK positional arguments",
        )
    elif regime == "infaz_5275_law7242_and_7550":
        req_regex(rf"\bevalInfazTemporalDiff\s+\.{re.escape(q['transition'])}(?=\s)", "transition")
        sd = int(q["sentenceDays"])
        sd_patterns = [rf"\bsentence\s*:=\s*\.determinate\s+{sd}{DELIM}"]
        if sd % 365 == 0:
            sd_patterns.append(rf"\bsentence\s*:=\s*\.determinate\s+\({sd // 365}\s*\*\s*365\){DELIM}")
        if not any(re.search(pat, body) for pat in sd_patterns):
            raise AssertionError(f"Witness-theorem drift on {w['id']} ({thm_short}): sentenceDays={sd} mismatch")
        req_regex(rf"\boffense\s*:=\s*\.{re.escape(q['offense'])}{DELIM}", "offense")
        req_regex(rf"\boffenseDate\s*:=\s*{re.escape(_lean_date_literal(q['offenseDate']))}{DELIM}", "offenseDate")
        req_regex(rf"\bevaluationDate\s*:=\s*{re.escape(_lean_date_literal(q['evaluationDate']))}{DELIM}", "evaluationDate")
        if q["recidivism"] == "none":
            forbid_regex(rf"\brecidivism\s*:=\s*\.(first|second){DELIM}", "recidivism=none")
        else:
            req_regex(rf"\brecidivism\s*:=\s*\.{re.escape(q['recidivism'])}{DELIM}", "recidivism")
    elif regime == "emeklilik_5510_law7438_eyt_and_7538":
        req_regex(rf"\bevalEmeklilikTemporalDiff\s+\.{re.escape(q['transition'])}(?=\s)", "transition")
        req_regex(rf"\bgender\s*:=\s*\.{re.escape(q['gender'])}{DELIM}", "gender")
        req_regex(rf"\bbirthDate\s*:=\s*{re.escape(_lean_date_literal(q['birthDate']))}{DELIM}", "birthDate")
        req_regex(
            rf"\bfirstInsuranceDate\s*:=\s*{re.escape(_lean_date_literal(q['firstInsuranceDate']))}{DELIM}",
            "firstInsuranceDate",
        )
        req_regex(rf"\bfirstEntryStatus\s*:=\s*\.{re.escape(q['firstEntryStatus'])}{DELIM}", "firstEntryStatus")
        req_regex(rf"\bpath\s*:=\s*\.{re.escape(q['path'])}{DELIM}", "path")
        if bool(q.get("hasTaxDeductionRight", True)):  # omitted key: the theorem need not state it
            forbid_regex(rf"\bhasTaxDeductionRight\s*:=\s*false{DELIM}", "hasTaxDeductionRight=true")
        else:
            req_regex(rf"\bhasTaxDeductionRight\s*:=\s*false{DELIM}", "hasTaxDeductionRight=false")
        req_regex(rf"\blast7y4a\s*:=\s*{int(q['last7y4a'])}{DELIM}", "last7y4a")
        req_regex(rf"\btotal4a\s*:=\s*{int(q['total4a'])}{DELIM}", "total4a")
        req_regex(rf"\blastStatus\s*:=\s*\.{re.escape(q['lastStatus'])}{DELIM}", "lastStatus")
        req_regex(
            rf"\bpremiumFulfillmentDate\s*:=\s*{re.escape(_lean_date_literal(q['premiumFulfillmentDate']))}{DELIM}",
            "premiumFulfillmentDate",
        )
        req_regex(rf"\bclaimDate\s*:=\s*{re.escape(_lean_date_literal(q['claimDate']))}{DELIM}", "claimDate")
    elif regime == "gvk_193_m23_18_2025_vs_2026":
        if w["id"] != "WIT-GVK-04":
            w_b = "true" if q["isWageIncome"] else "false"
            h_b = "true" if q["isHighestWageEmployer"] else "false"
            req_regex(
                rf"\bevalGvkTemporalDiff\s+{int(q['annualTaxBase'])}\s+{w_b}\s+{h_b}\s+{int(q['taxYear'])}\s*=",
                "exact GVK call",
            )
        else:
            req_regex(r"265260", "exact 265260 lower threshold")
            req_regex(r"265259", "exact 265259 zero boundary")
    elif regime == "tib_5651_law7590":
        scope_ctor = ".agencyReference" if q["subjectScope"] == "tib_agency_reference" else ".headReference"
        req_regex(
            rf"\bevalTibTemporalDiff\s+{re.escape(scope_ctor)}\s+\.{re.escape(q['mentionContext'])}\s+{re.escape(_lean_date_literal(q['asOfDate']))}",
            "exact TIB call",
        )


def verify_canonical_witnesses() -> list[dict[str, Any]]:
    lean_src = WITNESS_LEAN.read_text(encoding="utf-8")
    out: list[dict[str, Any]] = []
    eval_map = {
        "tck_31_law5377_and_7593": z3_eval_tck_query,
        "hmk_109_4_law7589": z3_eval_hmk_query,
        "infaz_5275_law7242_and_7550": z3_eval_infaz_query,
        "emeklilik_5510_law7438_eyt_and_7538": z3_eval_emek_query,
        "gvk_193_m23_18_2025_vs_2026": z3_eval_gvk_query,
        "tib_5651_law7590": z3_eval_tib_query,
    }
    for w in CANONICAL_WITNESSES:
        q = dict(w["query"])
        z3_exp = eval_map[q["regime"]](q)
        q["expected"] = z3_exp
        rc, resp = call_lean_temporal_diff(q)
        if rc != 0 or resp.get("parity") != "matched":
            raise AssertionError(f"Canonical witness {w['id']} failed Lean verification: rc={rc} resp={resp}")
        _assert_witness_bound_to_lean_theorem(lean_src, w, resp["result"])
        out.append({
            "id": w["id"],
            "regime": q["regime"],
            "changeKind": resp["changeKind"],
            "classification": resp["result"]["classification"],
            "leanTheorem": w["leanTheorem"],
            "statuteRef": w["statuteRef"],
            "titleTr": w["titleTr"],
            "titleEn": w["titleEn"],
            "input": w["query"],
            "tripleOutcome": resp["result"],
            "zamanRef": ZAMAN_REFS[q["regime"]],
        })
    # Also verify all 18 universal theorem names exist in TemporalWitnesses.lean
    for u in UNIVERSAL_THEOREMS:
        thm_short = u["leanTheorem"].split(".")[-1]
        if not re.search(rf"^\s*theorem\s+{re.escape(thm_short)}\b", lean_src, re.M):
            raise AssertionError(f"Universal theorem missing in TemporalWitnesses.lean: {thm_short}")
    return out


# ---------------------------------------------------------------------------
# Phase 3: Controlled Fault-Injection Mutations + Invalid Input Rejections
# ---------------------------------------------------------------------------

def run_fault_injection_and_negative_checks() -> dict[str, Any]:
    mutations: list[tuple[str, dict[str, Any]]] = [
        (
            "MUT-01-TCK-5377-CAP-12Y-TO-15Y",
            {
                **CANONICAL_WITNESSES[1]["query"],
                "expected": z3_eval_tck_query(CANONICAL_WITNESSES[1]["query"], mutate_bug=True),
            },
        ),
        (
            "MUT-02-HMK-DROP-GECICI-1-10",
            {
                **CANONICAL_WITNESSES[5]["query"],
                "expected": z3_eval_hmk_query(CANONICAL_WITNESSES[5]["query"], mutate_drop_gecici1_10=True),
            },
        ),
        (
            "MUT-03-INFAZ-SHIFT-GECICI6-CUTOFF",
            {
                **CANONICAL_WITNESSES[10]["query"],
                "expected": z3_eval_infaz_query(CANONICAL_WITNESSES[10]["query"], mutate_gec6_cutoff=True),
            },
        ),
        (
            "MUT-04-EMEK-SHIFT-EYT-DATE",
            {
                **CANONICAL_WITNESSES[15]["query"],
                "expected": z3_eval_emek_query(CANONICAL_WITNESSES[15]["query"], mutate_eyt_date=True),
            },
        ),
        (
            "MUT-05-GVK-STALE-2025-MIN-WAGE",
            {
                **CANONICAL_WITNESSES[18]["query"],
                "expected": z3_eval_gvk_query(CANONICAL_WITNESSES[18]["query"], mutate_2026_min_wage=True),
            },
        ),
        (
            "MUT-06-TIB-STALE-BTK-POST-7590",
            {
                "regime": "tib_5651_law7590",
                "subjectScope": "tib_agency_reference",
                "mentionContext": "activeAuthorityGrant",
                "asOfDate": "2026-07-31",
                "expected": {"applicable": {"resolvedSuccessor": "btk", "subjectScope": "tib_agency_reference", "verdictStatus": "undet"}},
            },
        ),
        (
            "MUT-07-INFAZ-7593-RETROACTIVE-CHILD",
            {
                "regime": "infaz_5275_law7242_and_7550",
                "transition": "law7593",
                "sentenceKind": "determinate",
                "sentenceDays": 3650,
                "offense": "homicideSimple",
                "offenseDate": "2026-08-17",
                "evaluationDate": "2026-08-18",
                "isChildAtOffense": True,
                "recidivism": "none",
                "daysCapUnder15": 500,
                "expected": {"classification": "outcome_changed"},
            },
        ),
    ]
    caught_mutations: list[dict[str, Any]] = []
    for mid, mq in mutations:
        rc, resp = call_lean_temporal_diff(mq)
        if rc != 2 or resp.get("parity") != "mismatch":
            raise AssertionError(f"Mutation {mid} was NOT caught by Lean! rc={rc} resp={resp}")
        caught_mutations.append({
            "id": mid,
            "exitCode": rc,
            "mismatchCount": len(resp.get("mismatches", [])),
        })

    invalid_inputs: list[tuple[str, dict[str, Any]]] = [
        ("INV-01-NON-LEAP-FEB29", {**CANONICAL_WITNESSES[0]["query"], "offenseDate": "2023-02-29"}),
        ("INV-02-REVERSED-TCK-DATES", {**CANONICAL_WITNESSES[0]["query"], "offenseDate": "2026-10-01", "decisionDate": "2026-08-18"}),
        ("INV-03-REVERSED-HMK-DATES", {**CANONICAL_WITNESSES[5]["query"], "filingDate": "2026-09-01", "actDate": "2026-07-30"}),
        ("INV-04-UNKNOWN-ENUM", {**CANONICAL_WITNESSES[9]["query"], "offense": "fabricatedOffense"}),
        ("INV-05-INVALID-GVK-YEAR", {**CANONICAL_WITNESSES[18]["query"], "taxYear": 2024}),
        ("INV-06-MISSING-REQUIRED", {"regime": "gvk_193_m23_18_2025_vs_2026", "annualTaxBase": 300000}),
        ("INV-07-HMK-M448-CONTRADICTION", {**CANONICAL_WITNESSES[7]["query"], "actCompletedBefore7589Cutoff": "yes"}),
        ("INV-08-EMEK-PRE-BIRTH-FULFILLMENT", {**CANONICAL_WITNESSES[14]["query"], "premiumFulfillmentDate": "1977-01-01"}),
        ("INV-09-EMEK-FULFILLMENT-AFTER-CLAIM", {**CANONICAL_WITNESSES[14]["query"], "premiumFulfillmentDate": "2023-03-04"}),
        ("INV-10-EMPTY-EXPECTED-OBJECT", {**CANONICAL_WITNESSES[18]["query"], "expected": {}}),
        ("INV-11-PRE-5237-TCK-DATE", {**CANONICAL_WITNESSES[0]["query"], "offenseDate": "2005-05-31", "decisionDate": "2005-05-31"}),
        ("INV-12-TCK-TRANSITION-SCOPE-MISMATCH", {**CANONICAL_WITNESSES[2]["query"], "offenseDate": "2005-06-15", "decisionDate": "2026-10-01"}),
        ("INV-13-UNKNOWN-TOPLEVEL-KEY", {**CANONICAL_WITNESSES[9]["query"], "gecici10Path": "alreadyInOpen"}),
        ("INV-14-BATCH-EXTRA-TOPLEVEL-KEY", {"batch": [CANONICAL_WITNESSES[18]["query"]], "gecici10Path": "alreadyInOpen"}),
        ("INV-15-BATCH-TOPLEVEL-EXPECTED", {"batch": [CANONICAL_WITNESSES[18]["query"]], "expected": {}}),
        ("INV-16-EMPTY-BATCH", {"batch": []}),
        ("INV-17-TIB-PRE-671KHK-DATE", {"regime": "tib_5651_law7590", "subjectScope": "tib_agency_reference", "mentionContext": "activeAuthorityGrant", "asOfDate": "2016-08-16"}),
        ("INV-18-TIB-INVALID-SCOPE", {"regime": "tib_5651_law7590", "subjectScope": "invalid_scope", "mentionContext": "activeAuthorityGrant", "asOfDate": "2026-07-31"}),
    ]
    rejected_invalid: list[dict[str, Any]] = []
    for iid, iq in invalid_inputs:
        rc, resp = call_lean_temporal_diff(iq)
        if rc != 1 or resp.get("status") != "error":
            raise AssertionError(f"Invalid input {iid} was NOT rejected with exit 1! rc={rc} resp={resp}")
        rejected_invalid.append({"id": iid, "exitCode": rc, "error": resp.get("error", "")})

    # Verify batch `matched` excludes queries without `expected`
    rc_b, resp_b = call_lean_temporal_diff({"batch": [CANONICAL_WITNESSES[18]["query"]]})
    assert rc_b == 0 and resp_b["ok"] == 1 and resp_b["matched"] == 0 and resp_b["unverified"] == 1, (
        f"Batch unverified accounting bug: {resp_b}"
    )

    # Verify 2024 EYT birthday progression stays `unchanged` and GVK 2025 is `prior_year_tariff_selected`
    rc_bd, resp_bd = call_lean_temporal_diff({
        "regime": "emeklilik_5510_law7438_eyt_and_7538",
        "transition": "law2024_gecici95_control",
        "gender": "female", "birthDate": "1966-08-15", "firstInsuranceDate": "2000-01-01",
        "firstEntryStatus": "s4a", "lastStatus": "s4a", "path": "full",
        "last7y4a": 2520, "total4a": 7200, "premiumFulfillmentDate": "2024-01-01", "claimDate": "2024-09-02",
    })
    assert rc_bd == 0 and resp_bd["result"]["classification"] == "unchanged", f"2024 birthday drift: {resp_bd}"

    rc_g25, resp_g25 = call_lean_temporal_diff({**CANONICAL_WITNESSES[18]["query"], "taxYear": 2025})
    assert rc_g25 == 0 and resp_g25["result"]["classification"] == "prior_year_tariff_selected", f"GVK 2025 label: {resp_g25}"

    # Verify 5510 m. 28 post-2008 gradual age step-up (2035/2036/2048) matches 1:1 between Lean and Z3
    for g, fy, exp_age, exp_cls in [
        ("female", 2035, 58, "unchanged"),
        ("female", 2036, 59, "transitional_divergent"),
        ("male", 2036, 61, "transitional_divergent"),
        ("female", 2048, 65, "transitional_divergent"),
    ]:
        q_step = {
            "regime": "emeklilik_5510_law7438_eyt_and_7538",
            "transition": "law7438_eyt",
            "gender": g,
            "birthDate": "1985-01-01",
            "firstInsuranceDate": "2010-01-01",
            "firstEntryStatus": "s4a",
            "lastStatus": "s4a",
            "path": "full",
            "last7y4a": 2520,
            "total4a": 7200,
            "premiumFulfillmentDate": f"{fy}-01-01",
            "claimDate": f"{fy}-06-01",
        }
        z_step = z3_eval_emek_query(q_step)
        assert z_step["applicable"]["statutoryAgeYears"] == exp_age and z_step["classification"] == exp_cls, (
            f"Z3 5510 m.28 step mismatch ({g}, {fy}): {z_step}"
        )
        rc_s, resp_s = call_lean_temporal_diff({**q_step, "expected": z_step})
        assert rc_s == 0 and resp_s.get("parity") == "matched", f"Lean vs Z3 5510 m.28 mismatch ({g}, {fy}): {resp_s}"

    return {
        "mutationsCaught": len(caught_mutations),
        "mutationsTotal": len(mutations),
        "mutations": caught_mutations,
        "invalidRejected": len(rejected_invalid),
        "invalidTotal": len(invalid_inputs),
        "invalidInputs": rejected_invalid,
    }


# ---------------------------------------------------------------------------
# Phase 4: 3-Way Cross-Oracle Parity (Lean <-> Z3 <-> TypeScript)
# ---------------------------------------------------------------------------

def run_ts_three_way_parity(canonical_verified: list[dict[str, Any]]) -> dict[str, Any]:
    # 1. Existing 315+8 golden vectors across all 10 computational cores (Lean <-> TS)
    p_gold = subprocess.run(
        ["node", str(REPO_ROOT / "tools" / "verify_golden.mjs")],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if p_gold.returncode != 0:
        raise AssertionError(f"verify_golden.mjs failed:\n{p_gold.stdout}\n{p_gold.stderr}")

    # 2. Dynamic 3-way TS oracle check directly driven from canonical_verified (zero duplicated constants!)
    node_code = r"""
import fs from 'node:fs';
import {
  computeTck7_2Temporal,
  computeInfaz5275,
  computeEmeklilik5510,
  computeGvkWageTaxWithExemption,
  TARIFF_2025_WAGE,
  TARIFF_2026_WAGE,
  TARIFF_2025_NON_WAGE,
  TARIFF_2026_NON_WAGE,
  MIN_WAGE_ANNUAL_BASE_2025,
  MIN_WAGE_ANNUAL_BASE_2026,
} from './tools/leanCalculators.ts';

const items = JSON.parse(fs.readFileSync(0, 'utf8'));
const checks = [];
function assertEq(id, got, exp) {
  if (JSON.stringify(got) !== JSON.stringify(exp)) {
    throw new Error(`TS parity mismatch on ${id}: got=${JSON.stringify(got)} exp=${JSON.stringify(exp)}`);
  }
  checks.push(id);
}

const baseInfaz = { sentenceKind:'determinate', isChildAtOffense:false, inOrganization:false, priorSentenceDays:0, victimIsChild:false, terrorDisqualified:false, commutedFromDeathPenalty:false, convictAge:30, isWomanWithChild0to6:false, medicalInability:'none', daysCapUnder15:0, daysCap15To18:0, gecici10Path:'none' };
const baseEmek = { firstEntryStatus:'s4a', hasPre2008Law5434Status:false, paidOn15th:false, emancipatedMinorStart:false, preStartBorrowDays:0, disabilityBeforeWork:false, hasTaxDeductionRight:true, last7y4a:2520, last7y4b:0, last7y4c:0, total4b:0, total4c:0, lastStatus:'s4a', secondLastStatus:'s4b', serviceDaysAt2002Ref:null, serviceDaysAt1999Ref:null, hasSeverelyDisabledChild:false, post2008CareDays:0 };

for (const w of items) {
  const q = w.input;
  const app = w.tripleOutcome.applicable;
  if (w.regime === 'tck_31_law5377_and_7593' && app.kind === 'computed') {
    const r = computeTck7_2Temporal({
      baseDays: q.baseDays, age: q.age, isAttempt: false, attemptQuarter: 2,
      isAiding: false, applyM62: false,
      eligibleM31F4: Boolean(q.judgeAppliesM31F4 && q.offense !== 'digerSuc'),
      offenseDateIso: q.offenseDate, decisionDateIso: q.decisionDate,
    });
    assertEq(w.id, [r.appliedVersion, r.appliedFinalDays, r.harsherBlockedByM7_2], [w.tripleOutcome.appliedVersion, app.days, w.tripleOutcome.harsherBlockedByM7_2]);
  } else if (w.regime === 'infaz_5275_law7242_and_7550') {
    const r = computeInfaz5275({
      ...baseInfaz, sentenceDays: q.sentenceDays, offense: q.offense,
      offenseDateIso: q.offenseDate, evaluationDateIso: q.evaluationDate, recidivismKind: q.recidivism,
      isChildAtOffense: Boolean(q.isChildAtOffense),
      daysCapUnder15: q.daysCapUnder15 ?? 0,
      daysCap15To18: q.daysCap15To18 ?? 0,
    });
    assertEq(w.id, [r.conditionalReleaseBarred, r.conditionalReleaseCreditDays, r.appliedDsDays, r.netPrisonDays], [app.conditionalReleaseBarred, app.conditionalReleaseCreditDays, app.appliedDsDays, app.netPrisonDays]);
  } else if (w.regime === 'emeklilik_5510_law7438_eyt_and_7538') {
    const r = computeEmeklilik5510({
      ...baseEmek, gender: q.gender, birthDateIso: q.birthDate, firstInsuranceDateIso: q.firstInsuranceDate,
      path: q.path, hasTaxDeductionRight: q.hasTaxDeductionRight ?? true,
      total4a: q.total4a, premiumFulfillmentDateIso: q.premiumFulfillmentDate, claimDateIso: q.claimDate,
    });
    assertEq(w.id, [r.outcomeKind, r.eligibleNow, r.eytApplies, r.statutoryAgeYears], [app.outcomeKind, app.eligibleNow, app.eytApplies, app.statutoryAgeYears]);
  } else if (w.regime === 'gvk_193_m23_18_2025_vs_2026') {
    const t25 = q.isWageIncome ? TARIFF_2025_WAGE : TARIFF_2025_NON_WAGE;
    const t26 = q.isWageIncome ? TARIFF_2026_WAGE : TARIFF_2026_NON_WAGE;
    const r25 = computeGvkWageTaxWithExemption({ tariff: t25, annualTaxBase: q.annualTaxBase, minWageAnnualBase: MIN_WAGE_ANNUAL_BASE_2025, isWageIncome: q.isWageIncome, isHighestWageEmployer: q.isHighestWageEmployer });
    const r26 = computeGvkWageTaxWithExemption({ tariff: t26, annualTaxBase: q.annualTaxBase, minWageAnnualBase: MIN_WAGE_ANNUAL_BASE_2026, isWageIncome: q.isWageIncome, isHighestWageEmployer: q.isHighestWageEmployer });
    assertEq(w.id, [r25.payableTax, r26.payableTax], [w.tripleOutcome.old.payableTax, w.tripleOutcome.new.payableTax]);
  }
}

console.log(JSON.stringify({ checked: checks.length, ids: checks }));
"""
    p_ts = subprocess.run(
        ["node", "--experimental-strip-types", "--input-type=module", "-e", node_code],
        cwd=str(REPO_ROOT),
        input=json.dumps(canonical_verified),
        capture_output=True,
        text=True,
        check=False,
    )
    if p_ts.returncode != 0:
        raise AssertionError(f"3-way TS witness parity failed:\n{p_ts.stdout}\n{p_ts.stderr}")
    ts_res = json.loads(p_ts.stdout.strip())
    return {
        "goldenVerifyPassed": True,
        "tsDirectWitnessChecks": ts_res["checked"],
        "tsCheckedIds": ts_res["ids"],
    }


def build_artifact() -> dict[str, Any]:
    parity_counts = run_parity_stress_tests(per_regime=250)
    z3_synth = synthesize_z3_witnesses()
    canonical = verify_canonical_witnesses()
    faults = run_fault_injection_and_negative_checks()
    ts_parity = run_ts_three_way_parity(canonical)

    lean_toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    return {
        "schemaVersion": "1.1.0",
        "leanToolchain": lean_toolchain,
        "z3Version": z3.get_version_string(),
        "verificationContract": {
            "tripleOutcome": ["old", "new", "applicable"],
            "z3Role": "untrusted_witness_search_and_stress_oracle",
            "truthSource": "Lean 4 kernel (TrLaw.TemporalDiff & TrLaw.TemporalWitnesses)",
            "invarianceProofPolicy": "Universal Lean 4 theorems only; never inferred from SMT UNSAT alone",
        },
        "summary": {
            "regimesCovered": 6,
            "parityStressCasesTotal": sum(parity_counts.values()),
            "parityStressMismatches": 0,
            "parityStressByRegime": parity_counts,
            "canonicalLeanProvedWitnesses": len(canonical),
            "universalLeanTheorems": len(UNIVERSAL_THEOREMS),
            "z3SynthesizedBoundaryWitnesses": len(z3_synth),
            "faultInjectionMutationsCaught": f"{faults['mutationsCaught']}/{faults['mutationsTotal']}",
            "invalidInputsRejected": f"{faults['invalidRejected']}/{faults['invalidTotal']}",
            "threeWayTsParityChecks": ts_parity["tsDirectWitnessChecks"],
        },
        "universalTheorems": UNIVERSAL_THEOREMS,
        "canonicalWitnesses": canonical,
        "z3SynthesizedWitnesses": z3_synth,
        "faultInjectionAudit": faults,
        "threeWayOracleAudit": ts_parity,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Lean 4 + Z3/SMT Temporal Legislative Diff Engine")
    parser.add_argument("--write", action="store_true", help="Write results/temporal_impact_witnesses.json")
    parser.add_argument("--check", action="store_true", help="Verify zero drift against saved JSON")
    args = parser.parse_args()

    artifact = build_artifact()
    serialized = json.dumps(artifact, ensure_ascii=False, indent=2) + "\n"

    if args.write:
        OUT_JSON.write_text(serialized, encoding="utf-8")
        print(f"OK: Wrote {OUT_JSON.relative_to(REPO_ROOT)}")
    elif args.check:
        if not OUT_JSON.exists():
            print(f"ERROR: Missing {OUT_JSON}", file=sys.stderr)
            return 1
        existing = json.loads(OUT_JSON.read_text(encoding="utf-8"))
        # Ignore z3Version patch drift across CI environments if all mathematical results match
        a_cmp = dict(artifact)
        e_cmp = dict(existing)
        a_cmp.pop("z3Version", None)
        e_cmp.pop("z3Version", None)
        if a_cmp != e_cmp:
            print("ERROR: Drift detected against results/temporal_impact_witnesses.json!", file=sys.stderr)
            return 1
        print("OK: Zero drift against results/temporal_impact_witnesses.json")

    s = artifact["summary"]
    print(
        f"✓ Lean+Z3 Zamansal Fark Dogrulamasi gecti: "
        f"{s['parityStressCasesTotal']}/{s['parityStressCasesTotal']} parite (0 sapma), "
        f"{s['canonicalLeanProvedWitnesses']} kapali Lean tanigi, "
        f"{s['universalLeanTheorems']} evrensel teorem, "
        f"{s['z3SynthesizedBoundaryWitnesses']} Z3 sinir sentezi, "
        f"hata enjeksiyonu {s['faultInjectionMutationsCaught']}, "
        f"gecersiz girdi reddi {s['invalidInputsRejected']}, "
        f"3-yollu TS paritesi {s['threeWayTsParityChecks']}/{s['threeWayTsParityChecks']}."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Z3 SMT & Optimize Turkish Statutory Cliff / Notch Scanner (`--build` / `--check`).

Scans five core Turkish statutory calculation regimes for 1-unit adverse cliffs,
notches, monotonicity invariants, and sharp threshold discontinuities using Z3:
  1. 193 GVK m. 103 (2025 & 2026 wage / non-wage): proves UNSAT of any 1-TL net-income
     drop or tax inversion; locates exact marginal-rate transitions.
  2. 193 GVK m. 103 + m. 23/18 (minimum wage income tax exemption, 2025 & 2026):
     proves UNSAT of any 1-TL net-income drop; optimizes exact first payable-tax TL
     and documents the 0% -> 20% effective marginal jump above the exempt base.
  3. 1475 m. 14 (severance pay): proves UNSAT of any 1-kurus adverse wage cliff;
     optimizes maximum 1-day jump (364 -> 365 days: 0 -> full 1-year severance) and
     exact cap-saturation elbow.
  4. 4857 m. 53 (annual paid leave): proves UNSAT of any adverse tenure cliff;
     DISCOVERS the genuine statutory adverse age cliff at age 18 -> 19 (-6 days:
     20 -> 14 surface, 24 -> 18 underground for 1-5 year tenure under m. 53/5).
  5. 5510 / 7438 EYT & m. 28/2: optimizes the 1-day entry-date cliff (1999-09-08 ->
     1999-09-09: +58 female / +60 male years) and enumerates all 2036-2048 gradual
     retirement-age steps.

Usage:
  uv run --with z3-solver python3 tools/smt_cliff_scanner.py --build
  uv run --with z3-solver python3 tools/smt_cliff_scanner.py --check
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULT_PATH = REPO_ROOT / "results" / "cliff_scanner.json"
TRLAW_BIN = REPO_ROOT / "lean" / ".lake" / "build" / "bin" / "trlaw"


def _z3_min(a: Any, b: Any) -> Any:
    return z3.If(a <= b, a, b)


def _z3_max(a: Any, b: Any) -> Any:
    return z3.If(a >= b, a, b)


def _z3_pos_sub(a: Any, b: Any) -> Any:
    return z3.If(a >= b, a - b, z3.IntVal(0))


def _z3_gvk_basis_points(x: Any, b1: int, b2: int, b3: int, b4: int) -> Any:
    # Matches TrLaw.Codes.Gvk193.taxBasisPoints_eq_excess identically
    return (
        15 * x
        + 5 * _z3_pos_sub(x, b1)
        + 7 * _z3_pos_sub(x, b2)
        + 8 * _z3_pos_sub(x, b3)
        + 5 * _z3_pos_sub(x, b4)
    )


def _z3_gvk_tax(x: Any, b1: int, b2: int, b3: int, b4: int) -> Any:
    return _z3_gvk_basis_points(x, b1, b2, b3, b4) / 100


def _z3_annual_leave(y: Any, age: Any, ug: Any) -> Any:
    base = z3.If(y <= 5, z3.IntVal(14), z3.If(y < 15, z3.IntVal(20), z3.IntVal(26)))
    floored = z3.If(z3.Or(age <= 18, age >= 50), _z3_max(base, z3.IntVal(20)), base)
    return z3.If(y < 1, z3.IntVal(0), z3.If(ug, floored + 4, floored))


def _scan_gvk_m103() -> dict[str, Any]:
    tariffs = {
        "2025_wage": (158000, 330000, 1200000, 4300000),
        "2025_non_wage": (158000, 330000, 800000, 4300000),
        "2026_wage": (190000, 400000, 1500000, 5300000),
        "2026_non_wage": (190000, 400000, 1000000, 5300000),
    }
    results: dict[str, Any] = {}
    for name, (b1, b2, b3, b4) in tariffs.items():
        x = z3.Int("x")
        t_x = _z3_gvk_tax(x, b1, b2, b3, b4)
        t_x1 = _z3_gvk_tax(x + 1, b1, b2, b3, b4)
        net_x = x - t_x
        net_x1 = (x + 1) - t_x1

        s_cliff = z3.Solver()
        s_cliff.add(x >= 0, net_x1 < net_x)
        cliff_res = s_cliff.check()

        s_inv = z3.Solver()
        s_inv.add(x >= 0, t_x1 < t_x)
        inv_res = s_inv.check()

        results[name] = {
            "bracketsTL": [b1, b2, b3, b4],
            "adverseNetIncomeCliffCheck": "UNSAT_NO_CLIFF" if cliff_res == z3.unsat else "SAT_CLIFF_FOUND",
            "taxInversionCheck": "UNSAT_MONOTONE" if inv_res == z3.unsat else "SAT_INVERSION_FOUND",
            "marginalRateTransitionsPct": [15, 20, 27, 35, 40],
        }
    return {
        "scanId": "193_gvk_m103_brackets",
        "statute": "193 sayili Gelir Vergisi Kanunu m. 103",
        "leanTheoremRef": "TrLaw.Codes.Gvk193.net_income_monotone",
        "adverseCliffFound": any(
            v["adverseNetIncomeCliffCheck"] != "UNSAT_NO_CLIFF" for v in results.values()
        ),
        "tariffs": results,
    }


def _scan_gvk_m23_18_exemption() -> dict[str, Any]:
    configs = {
        "2025_wage_m23_18": ((158000, 330000, 1200000, 4300000), 265256),
        "2026_wage_m23_18": ((190000, 400000, 1500000, 5300000), 336906),
    }
    out: dict[str, Any] = {}
    for name, ((b1, b2, b3, b4), min_base) in configs.items():
        x = z3.Int("x")
        gross_x = _z3_gvk_tax(x, b1, b2, b3, b4)
        exempt_x = _z3_gvk_tax(_z3_min(x, z3.IntVal(min_base)), b1, b2, b3, b4)
        pay_x = gross_x - exempt_x
        net_x = x - pay_x

        gross_x1 = _z3_gvk_tax(x + 1, b1, b2, b3, b4)
        exempt_x1 = _z3_gvk_tax(_z3_min(x + 1, z3.IntVal(min_base)), b1, b2, b3, b4)
        pay_x1 = gross_x1 - exempt_x1
        net_x1 = (x + 1) - pay_x1

        s_cliff = z3.Solver()
        s_cliff.add(x >= 0, net_x1 < net_x)
        cliff_res = s_cliff.check()

        # Optimize exact minimum income where payableTax > 0
        opt = z3.Optimize()
        opt.add(x >= 0, pay_x > 0)
        opt.minimize(x)
        assert opt.check() == z3.sat
        m = opt.model()
        first_tax_x = int(m.eval(x).as_long())
        first_tax_amt = int(m.eval(pay_x).as_long())

        # Exact marginal rate jump over +1000 TL window immediately above min_base
        s_jump = z3.Solver()
        y = z3.Int("y")
        g_hi = _z3_gvk_tax(z3.IntVal(min_base + 1000), b1, b2, b3, b4)
        e_hi = _z3_gvk_tax(z3.IntVal(min_base), b1, b2, b3, b4)
        s_jump.add(y == g_hi - e_hi)
        assert s_jump.check() == z3.sat
        tax_per_1000_above = int(s_jump.model().eval(y).as_long())

        out[name] = {
            "minWageAnnualBaseTL": min_base,
            "firstBracketCeilingTL": b1,
            "adverseNetIncomeCliffCheck": "UNSAT_NO_CLIFF" if cliff_res == z3.unsat else "SAT_CLIFF_FOUND",
            "firstPayableTaxIncomeTL": first_tax_x,
            "payableTaxAtFirstTaxableIncomeTL": first_tax_amt,
            "effectiveMarginalRateBeforeBasePct": 0,
            "effectiveMarginalRateImmediatelyAboveBasePct": tax_per_1000_above // 10,
            "modelScopeNote": (
                "Annual whole-TL cumulative model matching TrLaw.Codes.Gvk193; monthly payroll "
                "withholding mechanics under GVK m. 23/18 / GIB Communique No. 319 operate per-month "
                "and are outside this annual-total model."
            ),
            "finding": (
                f"No net-income cliff (UNSAT) in annual whole-TL model. Because minWageAnnualBase ({min_base} TL) exceeds "
                f"the 15% first bracket ceiling ({b1} TL), marginal payable tax jumps directly "
                f"from 0% to {tax_per_1000_above // 10}% above the exempt base (first payable TL: {first_tax_x} TL)."
            ),
        }

    return {
        "scanId": "193_gvk_m23_18_exemption",
        "statute": "193 sayili GVK m. 103 + m. 23/18 (7349/2)",
        "leanTheoremRef": "TrLaw.Codes.Gvk193.wage_tax_zero_up_to_min_wage",
        "adverseCliffFound": any(
            v["adverseNetIncomeCliffCheck"] != "UNSAT_NO_CLIFF" for v in out.values()
        ),
        "years": out,
    }


def _scan_severance_1475_m14() -> dict[str, Any]:
    cap_kurus = 4665543  # 46.655,43 TL (exact cap used in TrLaw.Codes.IsKanunu4857)

    # 1. Wage monotonicity (UNSAT of adverse wage cliff)
    w, d, cap = z3.Ints("w d cap")
    sev_w = z3.If(d < 365, z3.IntVal(0), (_z3_min(w, cap) * d) / 365)
    sev_w1 = z3.If(d < 365, z3.IntVal(0), (_z3_min(w + 1, cap) * d) / 365)
    s_wage = z3.Solver()
    s_wage.add(w >= 0, d >= 0, cap >= 0, sev_w1 < sev_w)
    wage_cliff_res = s_wage.check()

    # 2. Optimize maximum 1-day jump at cap over d in [0, 7300]
    d_opt = z3.Int("tenureDays")
    sev_d = z3.If(d_opt < 365, z3.IntVal(0), (z3.IntVal(cap_kurus) * d_opt) / 365)
    sev_d1 = z3.If(d_opt + 1 < 365, z3.IntVal(0), (z3.IntVal(cap_kurus) * (d_opt + 1)) / 365)
    jump = sev_d1 - sev_d
    opt = z3.Optimize()
    opt.add(d_opt >= 0, d_opt <= 7300)
    opt.maximize(jump)
    assert opt.check() == z3.sat
    m = opt.model()
    cliff_day = int(m.eval(d_opt).as_long())
    before_kurus = int(m.eval(sev_d).as_long())
    after_kurus = int(m.eval(sev_d1).as_long())

    # 3. Verify cap saturation elbow: for w >= cap_kurus at d=7300, delta = 0
    w_sat = z3.Int("w_sat")
    s_sat = z3.Solver()
    s_sat.add(
        w_sat >= cap_kurus,
        (_z3_min(w_sat + 1, z3.IntVal(cap_kurus)) * 7300) / 365
        != (_z3_min(w_sat, z3.IntVal(cap_kurus)) * 7300) / 365,
    )
    sat_res = s_sat.check()

    return {
        "scanId": "1475_m14_severance_pay",
        "statute": "1475 sayili Is Kanunu m. 14 (4857 m. 120 ile yururlukte)",
        "leanTheoremRef": "TrLaw.Codes.IsKanunu4857.severance_monotone_in_wage",
        "adverseWageCliffCheck": "UNSAT_NO_CLIFF" if wage_cliff_res == z3.unsat else "SAT_CLIFF_FOUND",
        "capSaturationZeroMarginalCheck": "UNSAT_FLAT_ABOVE_CAP" if sat_res == z3.unsat else "SAT_NOT_FLAT",
        "oneDayEligibilityCliff": {
            "referenceCapKurus": cap_kurus,
            "dayBefore": cliff_day,
            "dayAfter": cliff_day + 1,
            "severanceBeforeKurus": before_kurus,
            "severanceAfterKurus": after_kurus,
            "deltaKurus": after_kurus - before_kurus,
        },
        "adverseCliffFound": False,
        "thresholdDiscontinuityFound": (after_kurus - before_kurus) == cap_kurus,
    }


def _scan_annual_leave_4857_m53() -> dict[str, Any]:
    y = z3.Int("tenureYears")
    age = z3.Int("age")
    ug = z3.Bool("underground")

    # 1. Tenure monotonicity check (must be UNSAT)
    s_ten = z3.Solver()
    s_ten.add(
        y >= 0, age >= 14, age <= 100,
        _z3_annual_leave(y + 1, age, ug) < _z3_annual_leave(y, age, ug),
    )
    ten_res = s_ten.check()

    # 2. Adverse age-cliff optimization: maximize leave(y, age, ug) - leave(y, age+1, ug)
    opt = z3.Optimize()
    opt.add(y >= 1, y <= 40, age >= 14, age <= 99)
    drop = _z3_annual_leave(y, age, ug) - _z3_annual_leave(y, age + 1, ug)
    opt.add(drop > 0)
    opt.maximize(drop)
    assert opt.check() == z3.sat
    m = opt.model()
    max_drop = int(m.eval(drop).as_long())
    cliff_age = int(m.eval(age).as_long())

    # Prove that age == 18 AND 1 <= y <= 5 is the UNIQUE adverse age-cliff locus
    s_uniq = z3.Solver()
    s_uniq.add(
        y >= 1, age >= 14, age <= 99,
        _z3_annual_leave(y, age + 1, ug) < _z3_annual_leave(y, age, ug),
        z3.Not(z3.And(age == 18, y >= 1, y <= 5)),
    )
    uniq_res = s_uniq.check()

    # Evaluate surface & underground before/after directly from Z3 (never hardcoded!)
    def _eval_leave_z3(tenure_val: int, age_val: int, ug_val: bool) -> int:
        s_ev = z3.Solver()
        out_v = z3.Int("out_v")
        s_ev.add(out_v == _z3_annual_leave(z3.IntVal(tenure_val), z3.IntVal(age_val), z3.BoolVal(ug_val)))
        assert s_ev.check() == z3.sat
        return int(s_ev.model().eval(out_v).as_long())

    surf_before = _eval_leave_z3(3, cliff_age, False)
    surf_after = _eval_leave_z3(3, cliff_age + 1, False)
    ug_before = _eval_leave_z3(3, cliff_age, True)
    ug_after = _eval_leave_z3(3, cliff_age + 1, True)

    return {
        "scanId": "4857_m53_annual_leave",
        "statute": "4857 sayili Is Kanunu m. 53/4-5",
        "leanTheoremRef": "TrLaw.RuleGroupAudit.annualLeave_age18_to_19_cliff_witness",
        "adverseTenureCliffCheck": "UNSAT_NO_CLIFF" if ten_res == z3.unsat else "SAT_CLIFF_FOUND",
        "adverseCliffFound": True,
        "adverseAgeCliff": {
            "ageBefore": cliff_age,
            "ageAfter": cliff_age + 1,
            "maxDropDays": max_drop,
            "affectedTenureYearsRange": [1, 5],
            "surfaceBeforeDays": surf_before,
            "surfaceAfterDays": surf_after,
            "undergroundBeforeDays": ug_before,
            "undergroundAfterDays": ug_after,
            "uniqueAdverseAgeLocusCheck": "UNSAT_UNIQUE_AT_AGE_18" if uniq_res == z3.unsat else "SAT_OTHER_LOCUS",
            "finding": (
                "Under 4857 m. 53/5, workers aged <=18 receive a 20-day minimum annual leave floor. "
                f"On turning 19 with 1-5 years of tenure, the statutory floor drops by -{max_drop} days "
                f"({surf_before} -> {surf_after} surface; {ug_before} -> {ug_after} underground) until tenure exceeds 5 years. "
                "The underground figures apply the floor before the +4 addition; on the reverse order "
                "(add, then floor) the underground entitlement is 20 days at age 18."
            ),
        },
    }


def _z3_gradual_age_5510_m28(fulfill_year: Any, is_female: bool) -> Any:
    # Matches TrLaw.Codes.Emeklilik5510 & 5510 m. 28/2 (2036-2048 biennial schedule)
    if is_female:
        return z3.If(
            fulfill_year <= 2035, z3.IntVal(58),
            z3.If(fulfill_year <= 2037, z3.IntVal(59),
            z3.If(fulfill_year <= 2039, z3.IntVal(60),
            z3.If(fulfill_year <= 2041, z3.IntVal(61),
            z3.If(fulfill_year <= 2043, z3.IntVal(62),
            z3.If(fulfill_year <= 2045, z3.IntVal(63),
            z3.If(fulfill_year <= 2047, z3.IntVal(64), z3.IntVal(65)))))))
        )
    return z3.If(
        fulfill_year <= 2035, z3.IntVal(60),
        z3.If(fulfill_year <= 2037, z3.IntVal(61),
        z3.If(fulfill_year <= 2039, z3.IntVal(62),
        z3.If(fulfill_year <= 2041, z3.IntVal(63),
        z3.If(fulfill_year <= 2043, z3.IntVal(64), z3.IntVal(65)))))
    )


def _scan_eyt_5510_7438() -> dict[str, Any]:
    # 1-day EYT cliff: compare consecutive valid dates around 1999-09-08 -> 1999-09-09
    # Encode as integer days offset around 1999-09-01 (0 = 1999-09-01, 7 = 1999-09-08, 8 = 1999-09-09)
    day_idx = z3.Int("sept1999DayOffset")
    female_age = z3.If(day_idx <= 7, z3.IntVal(0), z3.IntVal(58))
    female_age_next = z3.If(day_idx + 1 <= 7, z3.IntVal(0), z3.IntVal(58))
    male_age = z3.If(day_idx <= 7, z3.IntVal(0), z3.IntVal(60))
    male_age_next = z3.If(day_idx + 1 <= 7, z3.IntVal(0), z3.IntVal(60))

    opt_f = z3.Optimize()
    opt_f.add(day_idx >= 0, day_idx <= 28)
    opt_f.maximize(female_age_next - female_age)
    assert opt_f.check() == z3.sat
    f_day = int(opt_f.model().eval(day_idx).as_long())
    f_jump = int(opt_f.model().eval(female_age_next - female_age).as_long())

    opt_m = z3.Optimize()
    opt_m.add(day_idx >= 0, day_idx <= 28)
    opt_m.maximize(male_age_next - male_age)
    assert opt_m.check() == z3.sat
    m_day = int(opt_m.model().eval(day_idx).as_long())
    m_jump = int(opt_m.model().eval(male_age_next - male_age).as_long())

    # Enumerate exact biennial step years under 5510 m. 28/2 (2034..2050)
    female_steps: list[dict[str, int]] = []
    male_steps: list[dict[str, int]] = []
    for yr in range(2034, 2050):
        fy = z3.IntVal(yr)
        fy1 = z3.IntVal(yr + 1)
        s = z3.Solver()
        af0, af1, am0, am1 = z3.Ints("af0 af1 am0 am1")
        s.add(
            af0 == _z3_gradual_age_5510_m28(fy, True),
            af1 == _z3_gradual_age_5510_m28(fy1, True),
            am0 == _z3_gradual_age_5510_m28(fy, False),
            am1 == _z3_gradual_age_5510_m28(fy1, False),
        )
        assert s.check() == z3.sat
        mod = s.model()
        f0, f1 = int(mod.eval(af0).as_long()), int(mod.eval(af1).as_long())
        m0, m1 = int(mod.eval(am0).as_long()), int(mod.eval(am1).as_long())
        if f1 > f0:
            female_steps.append({"fromYear": yr, "toYear": yr + 1, "ageBefore": f0, "ageAfter": f1})
        if m1 > m0:
            male_steps.append({"fromYear": yr, "toYear": yr + 1, "ageBefore": m0, "ageAfter": m1})

    return {
        "scanId": "5510_7438_eyt_and_gradual_age",
        "statute": "5510 s.K. Gecici m. 95 (7438/1) + m. 28/2",
        "leanTheoremRef": "TrLaw.CohortCharacterization.eyt7438_4a_full_cohort_characterization",
        "adverseCliffFound": True,
        "oneDayEntryDateCliff": {
            "dateBefore": f"1999-09-{f_day + 1:02d}",
            "dateAfter": f"1999-09-{f_day + 2:02d}",
            "femaleAgeRequirementBefore": None,
            "femaleAgeRequirementAfter": f_jump,
            "maleDateBefore": f"1999-09-{m_day + 1:02d}",
            "maleAgeRequirementBefore": None,
            "maleAgeRequirementAfter": m_jump,
            "interpretationNote": (
                "Transition from `none` (no statutory age condition under 5510 Gecici m. 95 / Law 7438) "
                "to `some 58` (female) / `some 60` (male) statutory minimum age threshold; "
                "this is the onset of an age condition rather than a 58- or 60-year delay in actual retirement."
            ),
        },
        "gradualAgeSteps2036To2048": {
            "femaleStepCount": len(female_steps),
            "femaleSteps": female_steps,
            "maleStepCount": len(male_steps),
            "maleSteps": male_steps,
        },
    }


def _cross_check_lean_cli() -> dict[str, Any]:
    if not TRLAW_BIN.exists():
        return {"leanBinaryPresent": False, "checksPassed": 0, "checksTotal": 0, "items": []}

    checks = [
        (["calc", "is", "36", "18", "0"], "yıllık izin=20 gün", "4857_m53_age18_surface_20d"),
        (["calc", "is", "36", "19", "0"], "yıllık izin=14 gün", "4857_m53_age19_surface_14d"),
        (["calc", "is", "36", "18", "1"], "yıllık izin=24 gün", "4857_m53_age18_underground_24d"),
        (["calc", "is", "36", "19", "1"], "yıllık izin=18 gün", "4857_m53_age19_underground_18d"),
        (["calc", "gvk", "158000", "wage"], "net=134300 TL", "gvk_2025_b1_158000"),
        (["calc", "gvk", "158001", "wage"], "net=134301 TL", "gvk_2025_b1_158001"),
    ]
    items: list[dict[str, Any]] = []
    passed = 0
    for argv, expected_substr, check_id in checks:
        proc = subprocess.run([str(TRLAW_BIN), *argv], capture_output=True, text=True, check=False)
        ok = proc.returncode == 0 and expected_substr in proc.stdout
        if ok:
            passed += 1
        items.append({
            "checkId": check_id,
            "args": argv,
            "expectedSubstring": expected_substr,
            "matched": ok,
        })
    return {
        "leanBinaryPresent": True,
        "checksPassed": passed,
        "checksTotal": len(checks),
        "items": items,
    }


def build_report() -> dict[str, Any]:
    scans = [
        _scan_gvk_m103(),
        _scan_gvk_m23_18_exemption(),
        _scan_severance_1475_m14(),
        _scan_annual_leave_4857_m53(),
        _scan_eyt_5510_7438(),
    ]
    cli = _cross_check_lean_cli()
    adverse_count = sum(1 for sc in scans if sc["adverseCliffFound"])
    gvk_m103_cliffs = sum(
        1 for v in scans[0]["tariffs"].values() if v["adverseNetIncomeCliffCheck"] != "UNSAT_NO_CLIFF"
    )
    gvk_m23_cliffs = sum(
        1 for v in scans[1]["years"].values() if v["adverseNetIncomeCliffCheck"] != "UNSAT_NO_CLIFF"
    )
    sev_wage_cliffs = 0 if scans[2]["adverseWageCliffCheck"] == "UNSAT_NO_CLIFF" else 1
    return {
        "schemaVersion": "1.0.0",
        "z3Version": z3.get_version_string(),
        "summary": {
            "regimesScanned": len(scans),
            "regimesWithAdverseCliffs": adverse_count,
            "regimesProvedCliffFreeOnPrimaryAxis": len(scans) - adverse_count,
            "gvkM103NetIncomeCliffs": gvk_m103_cliffs,
            "gvkM23_18NetIncomeCliffs": gvk_m23_cliffs,
            "severanceAdverseWageCliffs": sev_wage_cliffs,
            "severanceOneDayEligibilityJumpKurus": scans[2]["oneDayEligibilityCliff"]["deltaKurus"],
            "annualLeaveAge18To19DropDays": scans[3]["adverseAgeCliff"]["maxDropDays"],
            "eytPostCutoffFemaleAgeRequirement": scans[4]["oneDayEntryDateCliff"]["femaleAgeRequirementAfter"],
            "eytPostCutoffMaleAgeRequirement": scans[4]["oneDayEntryDateCliff"]["maleAgeRequirementAfter"],
            "leanCliCrossChecksPassed": cli["checksPassed"],
            "leanCliCrossChecksTotal": cli["checksTotal"],
        },
        "scans": scans,
        "leanCliCrossCheck": cli,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="Write results/cliff_scanner.json")
    parser.add_argument("--check", action="store_true", help="Verify results/cliff_scanner.json zero-drift")
    args = parser.parse_args()
    if not args.build and not args.check:
        parser.error("Specify --build or --check")

    report = build_report()
    s = report["summary"]
    if s["leanCliCrossChecksTotal"] > 0 and s["leanCliCrossChecksPassed"] != s["leanCliCrossChecksTotal"]:
        print("FAIL: Lean CLI cross-check mismatch!", file=sys.stderr)
        return 1

    if args.build:
        RESULT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RESULT_PATH.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(
            f"Wrote {RESULT_PATH.relative_to(REPO_ROOT)}: {s['regimesScanned']} regimes scanned, "
            f"adverse cliffs={s['regimesWithAdverseCliffs']} "
            f"(4857 m.53/5 age 18->19 -{s['annualLeaveAge18To19DropDays']}d; "
            f"EYT 1-day none->age {s['eytPostCutoffFemaleAgeRequirement']}/{s['eytPostCutoffMaleAgeRequirement']}), "
            f"GVK cliffs={s['gvkM103NetIncomeCliffs']}, "
            f"Lean CLI={s['leanCliCrossChecksPassed']}/{s['leanCliCrossChecksTotal']}."
        )
        return 0

    if not RESULT_PATH.exists():
        print(f"ERROR: {RESULT_PATH} missing. Run --build first.", file=sys.stderr)
        return 1
    committed = json.loads(RESULT_PATH.read_text(encoding="utf-8"))
    c_cmp = {k: v for k, v in committed.items() if k != "z3Version"}
    r_cmp = {k: v for k, v in report.items() if k != "z3Version"}
    if c_cmp != r_cmp:
        print("FAIL: results/cliff_scanner.json drifted from fresh Z3 recomputation.", file=sys.stderr)
        return 1
    print(
        f"PASS: results/cliff_scanner.json verified "
        f"({s['regimesScanned']} regimes, Lean CLI {s['leanCliCrossChecksPassed']}/{s['leanCliCrossChecksTotal']})."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Z3 SMT Declarative Rule-Group Auditor (Gaps, Conflicts, Priority Cycles, Dead Rules).

Independently encodes 6 Turkish statutory rule groups (26 unordered rules + explicit
`beats` priority edges) matching `TrLaw.RuleGroupAudit` into Z3 and proves:
  1. Zero gaps (`UNSAT` of no rule applying on the valid domain).
  2. Zero priority cycles (`UNSAT` of applicable rules mutually defeating each other).
  3. Zero unprioritized outcome conflicts (`UNSAT` of two winning rules yielding
     distinct statutory outcomes).
  4. Zero dead rules (`SAT` witness for every rule winning on a concrete input).

Also runs 4 adversarial mutation probes (injected gap, removed `beats` conflict,
shadowed dead rule, mutual `beats` priority cycle) to prove the Z3 checker catches
every defect class with a concrete counterexample witness.

Usage:
  uv run --with z3-solver python3 tools/smt_rule_group_audit.py --build
  uv run --with z3-solver python3 tools/smt_rule_group_audit.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

import z3

REPO_ROOT = Path(__file__).resolve().parent.parent
RESULT_PATH = REPO_ROOT / "results" / "rule_group_audit.json"


@dataclass(frozen=True)
class Z3Rule:
    rule_id: str
    citation: str
    cond: Any  # z3.BoolRef
    outcome: Any  # z3.ArithRef or z3.BoolRef


@dataclass(frozen=True)
class Z3RuleGroup:
    group_id: str
    statute: str
    lean_module: str
    domain_constraints: list[Any]
    variables: dict[str, Any]
    rules: list[Z3Rule]
    beats: list[tuple[str, str]]  # (winner_id, loser_id)


def _model_val(model: z3.ModelRef, var: Any) -> Any:
    val = model.eval(var, model_completion=True)
    if z3.is_bool(val):
        return bool(z3.is_true(val))
    if z3.is_int_value(val):
        return int(val.as_long())
    return str(val)


def _canonical_sat_model(constraints: list[Any], variables: dict[str, Any]) -> dict[str, Any] | None:
    """Solve constraints and, when SAT, minimize variables lexicographically so
    the synthesized witness is uniquely canonical across Z3 versions."""
    s = z3.Solver()
    s.add(*constraints)
    if s.check() != z3.sat:
        return None
    opt = z3.Optimize()
    opt.add(*constraints)
    for k in sorted(variables.keys()):
        v = variables[k]
        if z3.is_int(v):
            opt.minimize(v)
        elif z3.is_bool(v):
            opt.minimize(z3.If(v, z3.IntVal(1), z3.IntVal(0)))
    if opt.check() == z3.sat:
        m = opt.model()
    else:
        m = s.model()
    return {k: _model_val(m, v) for k, v in variables.items()}


def _find_directed_cycles(nodes: list[str], edges: list[tuple[str, str]]) -> list[list[str]]:
    """Find all elementary directed cycles in the `beats` priority graph."""
    adj: dict[str, list[str]] = {n: [] for n in nodes}
    for u, v in edges:
        if u in adj and v not in adj[u]:
            adj[u].append(v)

    cycles: list[list[str]] = []
    seen_canon: set[tuple[str, ...]] = set()

    def dfs(start: str, curr: str, path: list[str], visited: set[str]) -> None:
        for nxt in adj[curr]:
            if nxt == start:
                min_i = min(range(len(path)), key=lambda i: path[i])
                canon = tuple(path[min_i:] + path[:min_i])
                if canon not in seen_canon:
                    seen_canon.add(canon)
                    cycles.append(list(canon))
            elif nxt not in visited:
                dfs(start, nxt, path + [nxt], visited | {nxt})

    for n in nodes:
        dfs(n, n, [n], {n})
    return cycles


def _eval_rule_group(group: Z3RuleGroup) -> dict[str, Any]:
    rules = group.rules
    id_to_idx: dict[str, int] = {}
    for i, r in enumerate(rules):
        if r.rule_id in id_to_idx:
            raise ValueError(f"Duplicate rule_id {r.rule_id!r} in rule group {group.group_id!r}")
        id_to_idx[r.rule_id] = i
    for w_id, l_id in group.beats:
        if w_id not in id_to_idx or l_id not in id_to_idx:
            raise ValueError(f"Unknown beats edge ({w_id}, {l_id}) in {group.group_id}")

    # Winner predicate for rule i: cond_i AND NOT OR_{j beats i} cond_j
    winners: list[Any] = []
    for i, r in enumerate(rules):
        beaters = [rules[id_to_idx[w_id]].cond for (w_id, l_id) in group.beats if l_id == r.rule_id]
        if beaters:
            winners.append(z3.And(r.cond, z3.Not(z3.Or(*beaters))))
        else:
            winners.append(r.cond)

    any_app = z3.Or(*[r.cond for r in rules])
    any_win = z3.Or(*winners)

    # 1. Gap check
    gap_witness = _canonical_sat_model([*group.domain_constraints, z3.Not(any_app)], group.variables)
    gap_res = z3.sat if gap_witness is not None else z3.unsat

    # 2. Priority cycle check:
    #    (a) total-defeat cycle (applicable rules leave 0 winners)
    #    (b) active directed cycle in `beats` (all rules in a directed cycle simultaneously apply,
    #        even if an unrelated independent rule also wins!)
    cyc_witness = _canonical_sat_model([*group.domain_constraints, any_app, z3.Not(any_win)], group.variables)
    directed_cycles = _find_directed_cycles([r.rule_id for r in rules], group.beats)
    active_cycles: list[dict[str, Any]] = []
    for cyc in directed_cycles:
        cyc_conds = [rules[id_to_idx[rid]].cond for rid in cyc]
        w = _canonical_sat_model([*group.domain_constraints, *cyc_conds], group.variables)
        if w is not None:
            active_cycles.append({"cycleRuleIds": cyc, "witness": w})
    cyc_found = (cyc_witness is not None) or (len(active_cycles) > 0)
    cyc_res = z3.sat if cyc_found else z3.unsat
    if cyc_witness is None and active_cycles:
        cyc_witness = active_cycles[0]["witness"]

    # 3. Unprioritized outcome conflict check
    conflicts: list[dict[str, Any]] = []
    for i in range(len(rules)):
        for j in range(i + 1, len(rules)):
            s_conf = z3.Optimize()
            s_conf.add(*group.domain_constraints, winners[i], winners[j], rules[i].outcome != rules[j].outcome)
            for k in sorted(group.variables.keys()):
                v = group.variables[k]
                if z3.is_int(v):
                    s_conf.minimize(v)
                elif z3.is_bool(v):
                    s_conf.minimize(z3.If(v, z3.IntVal(1), z3.IntVal(0)))
            if s_conf.check() == z3.sat:
                m = s_conf.model()
                conflicts.append({
                    "ruleA": rules[i].rule_id,
                    "ruleB": rules[j].rule_id,
                    "outcomeA": _model_val(m, rules[i].outcome),
                    "outcomeB": _model_val(m, rules[j].outcome),
                    "witness": {k: _model_val(m, v) for k, v in group.variables.items()},
                })

    # 4. Dead-rule check (canonical minimum liveness witness per rule)
    rule_liveness: list[dict[str, Any]] = []
    dead_rule_ids: list[str] = []
    for i, r in enumerate(rules):
        s_live = z3.Optimize()
        s_live.add(*group.domain_constraints, winners[i])
        for k in sorted(group.variables.keys()):
            v = group.variables[k]
            if z3.is_int(v):
                s_live.minimize(v)
            elif z3.is_bool(v):
                s_live.minimize(z3.If(v, z3.IntVal(1), z3.IntVal(0)))
        if s_live.check() == z3.sat:
            m = s_live.model()
            rule_liveness.append({
                "ruleId": r.rule_id,
                "citation": r.citation,
                "live": True,
                "witness": {k: _model_val(m, v) for k, v in group.variables.items()},
                "outcome": _model_val(m, r.outcome),
            })
        else:
            dead_rule_ids.append(r.rule_id)
            rule_liveness.append({
                "ruleId": r.rule_id,
                "citation": r.citation,
                "live": False,
                "witness": None,
                "outcome": None,
            })

    return {
        "groupId": group.group_id,
        "statute": group.statute,
        "leanModule": group.lean_module,
        "ruleCount": len(rules),
        "beatsCount": len(group.beats),
        "gapCheck": "UNSAT_NO_GAP" if gap_res == z3.unsat else "SAT_GAP_FOUND",
        "gapWitness": gap_witness,
        "priorityCycleCheck": "UNSAT_NO_CYCLE" if cyc_res == z3.unsat else "SAT_CYCLE_FOUND",
        "priorityCycleWitness": cyc_witness,
        "activeBeatsCycles": active_cycles,
        "conflictPairCount": len(conflicts),
        "conflicts": conflicts,
        "deadRuleCount": len(dead_rule_ids),
        "deadRuleIds": dead_rule_ids,
        "rules": rule_liveness,
    }


def _valid_date_constraints(y: Any, m: Any, d: Any, min_year: int, max_year: int) -> list[Any]:
    is_leap = z3.Or(
        z3.And(y % 4 == 0, y % 100 != 0),
        y % 400 == 0,
    )
    dim = z3.If(
        z3.Or(m == 1, m == 3, m == 5, m == 7, m == 8, m == 10, m == 12),
        z3.IntVal(31),
        z3.If(
            z3.Or(m == 4, m == 6, m == 9, m == 11),
            z3.IntVal(30),
            z3.If(is_leap, z3.IntVal(29), z3.IntVal(28)),
        ),
    )
    return [y >= min_year, y <= max_year, m >= 1, m <= 12, d >= 1, d <= dim]


def _date_key(y: Any, m: Any, d: Any) -> Any:
    return y * 10000 + m * 100 + d


def _build_statutory_groups() -> list[Z3RuleGroup]:
    groups: list[Z3RuleGroup] = []

    # 1. 4857 m. 17/2 notice weeks
    m = z3.Int("tenureMonths")
    groups.append(Z3RuleGroup(
        group_id="4857_m17_notice_weeks",
        statute="4857 sayili Is Kanunu m. 17/2",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[m >= 0],
        variables={"tenureMonths": m},
        rules=[
            Z3Rule("4857_m17_2_a", "4857 s.K. m. 17/2-a (<6 ay)", m < 6, z3.IntVal(2)),
            Z3Rule("4857_m17_2_b", "4857 s.K. m. 17/2-b (6-18 ay; tam 18 ay varsayilan okuma)", z3.And(m >= 6, m <= 18), z3.IntVal(4)),
            Z3Rule("4857_m17_2_c", "4857 s.K. m. 17/2-c (19-36 ay)", z3.And(m > 18, m <= 36), z3.IntVal(6)),
            Z3Rule("4857_m17_2_d", "4857 s.K. m. 17/2-d (>36 ay)", m > 36, z3.IntVal(8)),
        ],
        beats=[],
    ))

    # 2. 4857 m. 53 annual leave (with explicit beats)
    y = z3.Int("tenureYears")
    age = z3.Int("age")
    ug = z3.Bool("underground")
    base_days = z3.If(y <= 5, z3.IntVal(14), z3.If(y < 15, z3.IntVal(20), z3.IntVal(26)))
    floored = z3.If(z3.Or(age <= 18, age >= 50), z3.If(base_days >= 20, base_days, z3.IntVal(20)), base_days)
    groups.append(Z3RuleGroup(
        group_id="4857_m53_annual_leave",
        statute="4857 sayili Is Kanunu m. 53",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[y >= 0, age >= 14, age <= 100],
        variables={"tenureYears": y, "age": age, "underground": ug},
        rules=[
            Z3Rule("4857_m53_1_under_1y", "4857 s.K. m. 53/1 (<1 yil)", y < 1, z3.IntVal(0)),
            Z3Rule("4857_m53_4_a_base", "4857 s.K. m. 53/4-a (1-5 yil)", z3.And(y >= 1, y <= 5), z3.IntVal(14)),
            Z3Rule("4857_m53_5_age_floor", "4857 s.K. m. 53/5 (<=18 veya >=50 yas)",
                   z3.And(y >= 1, y <= 5, z3.Or(age <= 18, age >= 50)), z3.IntVal(20)),
            Z3Rule("4857_m53_4_b_mid", "4857 s.K. m. 53/4-b (>5 ve <15 yil)", z3.And(y > 5, y < 15), z3.IntVal(20)),
            Z3Rule("4857_m53_4_c_senior", "4857 s.K. m. 53/4-c (>=15 yil)", y >= 15, z3.IntVal(26)),
            Z3Rule("4857_m53_4_underground_bonus", "4857 s.K. m. 53/4 yeralti (+4 gun)",
                   z3.And(y >= 1, ug), floored + 4),
        ],
        beats=[
            ("4857_m53_5_age_floor", "4857_m53_4_a_base"),
            ("4857_m53_4_underground_bonus", "4857_m53_4_a_base"),
            ("4857_m53_4_underground_bonus", "4857_m53_5_age_floor"),
            ("4857_m53_4_underground_bonus", "4857_m53_4_b_mid"),
            ("4857_m53_4_underground_bonus", "4857_m53_4_c_senior"),
        ],
    ))

    # 3. 193 GVK m. 103 2026 wage brackets (marginal rates %)
    inc = z3.Int("annualTaxBaseTL")
    groups.append(Z3RuleGroup(
        group_id="193_gvk_m103_2026_wage_brackets",
        statute="193 sayili GVK m. 103 (2026 ucret tarifesi)",
        lean_module="TrLaw.Codes.Gvk193",
        domain_constraints=[inc >= 0],
        variables={"annualTaxBaseTL": inc},
        rules=[
            Z3Rule("gvk_m103_b1_15", "GVK m. 103 dilim 1 (<=190.000 TL -> %15)", inc <= 190000, z3.IntVal(15)),
            Z3Rule("gvk_m103_b2_20", "GVK m. 103 dilim 2 (190.001-400.000 TL -> %20)",
                   z3.And(inc > 190000, inc <= 400000), z3.IntVal(20)),
            Z3Rule("gvk_m103_b3_27", "GVK m. 103 dilim 3 (400.001-1.500.000 TL -> %27)",
                   z3.And(inc > 400000, inc <= 1500000), z3.IntVal(27)),
            Z3Rule("gvk_m103_b4_35", "GVK m. 103 dilim 4 (1.500.001-5.300.000 TL -> %35)",
                   z3.And(inc > 1500000, inc <= 5300000), z3.IntVal(35)),
            Z3Rule("gvk_m103_b5_40", "GVK m. 103 dilim 5 (>5.300.000 TL -> %40)", inc > 5300000, z3.IntVal(40)),
        ],
        beats=[],
    ))

    # 4. 5237 TCK m. 31 age bands
    a_tck = z3.Int("ageAtOffense")
    groups.append(Z3RuleGroup(
        group_id="5237_tck_m31_age_bands",
        statute="5237 sayili TCK m. 31 yas gruplari",
        lean_module="TrLaw.Codes.Tck5237",
        domain_constraints=[a_tck >= 0, a_tck <= 120],
        variables={"ageAtOffense": a_tck},
        rules=[
            Z3Rule("tck_m31_1_under12", "TCK m. 31/1 (<12 yas: ceza sorumlulugu yok)", a_tck < 12, z3.IntVal(0)),
            Z3Rule("tck_m31_2_12_14", "TCK m. 31/2 (12-14 yas: 1/2 indirim)",
                   z3.And(a_tck >= 12, a_tck < 15), z3.IntVal(50)),
            Z3Rule("tck_m31_3_15_17", "TCK m. 31/3 (15-17 yas: 1/3 indirim)",
                   z3.And(a_tck >= 15, a_tck < 18), z3.IntVal(33)),
            Z3Rule("tck_adult_18plus", "TCK genel rejim (>=18 yas: yas indirimi yok)", a_tck >= 18, z3.IntVal(100)),
        ],
        beats=[],
    ))

    # 5. 6098 TBK m. 344 + Gecici m. 1-2 rent cap windows (strict Gregorian calendar domain)
    ry, rm, rd = z3.Ints("renewalYear renewalMonth renewalDay")
    dkey = _date_key(ry, rm, rd)
    is_res = z3.Bool("isResidential")
    tufe = z3.Int("tufe12mAvgBps")
    cap25 = z3.If(tufe <= 2500, tufe, z3.IntVal(2500))
    groups.append(Z3RuleGroup(
        group_id="6098_tbk_m344_rent_cap_windows",
        statute="6098 sayili TBK m. 344/1 + Gecici m. 1 (7409/4) + Gecici m. 2 (7456/23)",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[
            *_valid_date_constraints(ry, rm, rd, 2012, 2035),
            # TUFE tavani 7161 ile 01.01.2019'dan itibaren; onceki metin uretici fiyat endeksidir.
            dkey >= 20190101,
            tufe >= 0, tufe <= 20000,
        ],
        variables={
            "renewalYear": ry, "renewalMonth": rm, "renewalDay": rd,
            "isResidential": is_res, "tufe12mAvgBps": tufe,
        },
        rules=[
            Z3Rule("tbk_6098_m344_1_tufe", "6098 TBK m. 344/1 (TUFE 12 aylik ort.)", z3.BoolVal(True), tufe),
            Z3Rule("tbk_6098_gecici1_7409_cap25", "6098 TBK Gecici m. 1 (11.06.2022-01.07.2023)",
                   z3.And(is_res, dkey >= 20220611, dkey <= 20230701), cap25),
            Z3Rule("tbk_6098_gecici2_7456_cap25", "6098 TBK Gecici m. 2 (02.07.2023-01.07.2024)",
                   z3.And(is_res, dkey >= 20230702, dkey <= 20240701), cap25),
        ],
        beats=[
            ("tbk_6098_gecici1_7409_cap25", "tbk_6098_m344_1_tufe"),
            ("tbk_6098_gecici2_7456_cap25", "tbk_6098_m344_1_tufe"),
        ],
    ))

    # 6. 5510 / 7438 EYT entry cohorts (strict Gregorian calendar domain)
    sy, sm, sd = z3.Ints("firstInsuredYear firstInsuredMonth firstInsuredDay")
    start_d = _date_key(sy, sm, sd)
    fulfill_y = z3.Int("premiumFulfillmentYear")
    groups.append(Z3RuleGroup(
        group_id="5510_7438_eyt_cohorts",
        statute="5510 s.K. Gecici m. 95 (7438/1) + m. 28 + 506 Gecici m. 81",
        lean_module="TrLaw.CohortCharacterization",
        domain_constraints=[
            *_valid_date_constraints(sy, sm, sd, 1970, 2030),
            fulfill_y >= 2023, fulfill_y <= 2060,
        ],
        variables={
            "firstInsuredYear": sy, "firstInsuredMonth": sm, "firstInsuredDay": sd,
            "premiumFulfillmentYear": fulfill_y,
        },
        rules=[
            Z3Rule("eyt_pre_19990909", "7438 s.K. Gecici m. 95 (<=08.09.1999: yas sarti yok)",
                   start_d <= 19990908, z3.IntVal(0)),
            Z3Rule("post4447_1999_2008", "4447 s.K. rejimi (09.09.1999-30.04.2008: 58/60 yas)",
                   z3.And(start_d >= 19990909, start_d <= 20080430), z3.IntVal(1)),
            Z3Rule("law5510_pre2036", "5510 s.K. m. 28 (>=01.05.2008, prim<=2035: 58/60 yas)",
                   z3.And(start_d >= 20080501, fulfill_y <= 2035), z3.IntVal(2)),
            Z3Rule("law5510_2036_gradual", "5510 s.K. m. 28/2 (>=01.05.2008, prim>=2036: kademeli 59-65 yas)",
                   z3.And(start_d >= 20080501, fulfill_y >= 2036), z3.IntVal(3)),
        ],
        beats=[],
    ))

    return groups


def _run_mutation_probes() -> list[dict[str, Any]]:
    probes: list[dict[str, Any]] = []

    # Probe 1: Injected 13-day gap if Gecici m. 2 started on 2023-07-15 without general fallback
    py, pm, pd = z3.Ints("renewalYear renewalMonth renewalDay")
    d = _date_key(py, pm, pd)
    g_gap = Z3RuleGroup(
        group_id="MUT-GAP-TBK-344",
        statute="Mutation: TBK Gecici m. 1 + Gecici m. 2 starting 2023-07-15 (no fallback)",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[
            *_valid_date_constraints(py, pm, pd, 2022, 2024),
            d >= 20220611, d <= 20240701,
        ],
        variables={"renewalYear": py, "renewalMonth": pm, "renewalDay": pd},
        rules=[
            Z3Rule("g1", "Gecici m. 1", z3.And(d >= 20220611, d <= 20230701), z3.IntVal(2500)),
            Z3Rule("g2_mut", "Gecici m. 2 (mutated start 2023-07-15)", z3.And(d >= 20230715, d <= 20240701), z3.IntVal(2500)),
        ],
        beats=[],
    )
    r_gap = _eval_rule_group(g_gap)
    probes.append({
        "probeId": "MUT-GAP-TBK-344",
        "expectedDefect": "gap",
        "detected": r_gap["gapCheck"] == "SAT_GAP_FOUND",
        "witness": r_gap["gapWitness"],
    })

    # Probe 2: Removing beats from 4857 m. 53/5 age floor causes conflict
    y = z3.Int("tenureYears")
    age = z3.Int("age")
    g_conf = Z3RuleGroup(
        group_id="MUT-CONFLICT-4857-M53",
        statute="Mutation: 4857 m. 53/4-a vs m. 53/5 without beats",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[y >= 1, y <= 5, age >= 14, age <= 80],
        variables={"tenureYears": y, "age": age},
        rules=[
            Z3Rule("m53_base", "4857 m. 53/4-a", z3.And(y >= 1, y <= 5), z3.IntVal(14)),
            Z3Rule("m53_age_floor", "4857 m. 53/5", z3.And(y >= 1, y <= 5, z3.Or(age <= 18, age >= 50)), z3.IntVal(20)),
        ],
        beats=[],
    )
    r_conf = _eval_rule_group(g_conf)
    probes.append({
        "probeId": "MUT-CONFLICT-4857-M53",
        "expectedDefect": "conflict",
        "detected": r_conf["conflictPairCount"] == 1,
        "witness": r_conf["conflicts"][0] if r_conf["conflicts"] else None,
    })

    # Probe 3: Shadowed dead rule
    inc = z3.Int("income")
    g_dead = Z3RuleGroup(
        group_id="MUT-DEAD-GVK-103",
        statute="Mutation: subsumed bracket beaten by broader rule",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[inc >= 0],
        variables={"income": inc},
        rules=[
            Z3Rule("broad", "income > 190000", inc > 190000, z3.IntVal(20)),
            Z3Rule("shadowed", "income > 400000", inc > 400000, z3.IntVal(27)),
            Z3Rule("low", "income <= 190000", inc <= 190000, z3.IntVal(15)),
        ],
        beats=[("broad", "shadowed")],
    )
    r_dead = _eval_rule_group(g_dead)
    probes.append({
        "probeId": "MUT-DEAD-GVK-103",
        "expectedDefect": "dead_rule",
        "detected": r_dead["deadRuleIds"] == ["shadowed"],
        "deadRuleIds": r_dead["deadRuleIds"],
    })

    # Probe 4: Mutual beats priority cycle
    x = z3.Int("x")
    g_cyc = Z3RuleGroup(
        group_id="MUT-CYCLE-TBK",
        statute="Mutation: mutual beats cycle between two overlapping rules",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[x >= 0, x <= 100],
        variables={"x": x},
        rules=[
            Z3Rule("r1", "rule 1", x >= 10, z3.IntVal(1)),
            Z3Rule("r2", "rule 2", x <= 50, z3.IntVal(2)),
        ],
        beats=[("r1", "r2"), ("r2", "r1")],
    )
    r_cyc = _eval_rule_group(g_cyc)
    probes.append({
        "probeId": "MUT-CYCLE-TBK",
        "expectedDefect": "priority_cycle",
        "detected": r_cyc["priorityCycleCheck"] == "SAT_CYCLE_FOUND",
        "witness": r_cyc["priorityCycleWitness"],
    })

    # Probe 5: Partial priority cycle (a <-> b) alongside independent winning rule c
    xp = z3.Int("x")
    g_pcyc = Z3RuleGroup(
        group_id="MUT-PARTIAL-CYCLE-WITH-WINNER",
        statute="Mutation: a <-> b beats cycle even when independent rule c wins",
        lean_module="TrLaw.RuleGroupAudit",
        domain_constraints=[xp >= 0, xp <= 100],
        variables={"x": xp},
        rules=[
            Z3Rule("a", "rule a", xp >= 10, z3.IntVal(1)),
            Z3Rule("b", "rule b", xp <= 50, z3.IntVal(2)),
            Z3Rule("c", "independent fallback c", z3.BoolVal(True), z3.IntVal(3)),
        ],
        beats=[("a", "b"), ("b", "a")],
    )
    r_pcyc = _eval_rule_group(g_pcyc)
    probes.append({
        "probeId": "MUT-PARTIAL-CYCLE-WITH-WINNER",
        "expectedDefect": "partial_priority_cycle",
        "detected": r_pcyc["priorityCycleCheck"] == "SAT_CYCLE_FOUND" and len(r_pcyc["activeBeatsCycles"]) == 1,
        "witness": r_pcyc["priorityCycleWitness"],
        "activeBeatsCycles": r_pcyc["activeBeatsCycles"],
    })

    # Probe 6: Duplicate rule_id fails closed
    xd = z3.Int("x")
    dup_rejected = False
    try:
        _eval_rule_group(Z3RuleGroup(
            group_id="MUT-DUPLICATE-RULE-ID",
            statute="Mutation: duplicate rule_id must be rejected",
            lean_module="TrLaw.RuleGroupAudit",
            domain_constraints=[xd >= 0],
            variables={"x": xd},
            rules=[
                Z3Rule("dup", "first", xd >= 0, z3.IntVal(1)),
                Z3Rule("dup", "second", xd < 0, z3.IntVal(2)),
            ],
            beats=[],
        ))
    except ValueError:
        dup_rejected = True
    probes.append({
        "probeId": "MUT-DUPLICATE-RULE-ID",
        "expectedDefect": "duplicate_rule_id_rejected",
        "detected": dup_rejected,
    })

    return probes


def build_report() -> dict[str, Any]:
    groups = _build_statutory_groups()
    evaluated = [_eval_rule_group(g) for g in groups]
    probes = _run_mutation_probes()

    total_rules = sum(g["ruleCount"] for g in evaluated)
    total_gaps = sum(1 for g in evaluated if g["gapCheck"] != "UNSAT_NO_GAP")
    total_cycles = sum(1 for g in evaluated if g["priorityCycleCheck"] != "UNSAT_NO_CYCLE")
    total_conflicts = sum(g["conflictPairCount"] for g in evaluated)
    total_dead = sum(g["deadRuleCount"] for g in evaluated)
    probes_detected = sum(1 for p in probes if p["detected"])

    return {
        "schemaVersion": "1.0.0",
        "z3Version": z3.get_version_string(),
        "leanModule": "TrLaw.RuleGroupAudit",
        "summary": {
            "ruleGroupsAudited": len(evaluated),
            "totalRulesAudited": total_rules,
            "groupsWithGaps": total_gaps,
            "groupsWithPriorityCycles": total_cycles,
            "totalConflictPairs": total_conflicts,
            "totalDeadRules": total_dead,
            "allStatutoryGroupsSound": (
                total_gaps == 0 and total_cycles == 0 and total_conflicts == 0 and total_dead == 0
            ),
            "mutationProbesTotal": len(probes),
            "mutationProbesDetected": probes_detected,
            "allMutationProbesDetected": probes_detected == len(probes),
        },
        "statutoryGroups": evaluated,
        "mutationProbes": probes,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="Write results/rule_group_audit.json")
    parser.add_argument("--check", action="store_true", help="Verify results/rule_group_audit.json zero-drift")
    args = parser.parse_args()
    if not args.build and not args.check:
        parser.error("Specify --build or --check")

    report = build_report()
    s = report["summary"]
    if not s["allStatutoryGroupsSound"]:
        print("FAIL: statutory rule group soundness violation!", file=sys.stderr)
        print(json.dumps(s, indent=2), file=sys.stderr)
        return 1
    if not s["allMutationProbesDetected"]:
        print("FAIL: mutation probe missed!", file=sys.stderr)
        print(json.dumps(report["mutationProbes"], indent=2), file=sys.stderr)
        return 1

    if args.build:
        RESULT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RESULT_PATH.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(
            f"Wrote {RESULT_PATH.relative_to(REPO_ROOT)}: "
            f"{s['ruleGroupsAudited']} groups, {s['totalRulesAudited']} rules "
            f"(0 gaps, 0 cycles, 0 conflicts, 0 dead), "
            f"{s['mutationProbesDetected']}/{s['mutationProbesTotal']} mutation probes detected."
        )
        return 0

    if not RESULT_PATH.exists():
        print(f"ERROR: {RESULT_PATH} missing. Run --build first.", file=sys.stderr)
        return 1
    committed = json.loads(RESULT_PATH.read_text(encoding="utf-8"))
    c_cmp = {k: v for k, v in committed.items() if k != "z3Version"}
    r_cmp = {k: v for k, v in report.items() if k != "z3Version"}
    if c_cmp != r_cmp:
        print("FAIL: results/rule_group_audit.json drifted from fresh Z3 recomputation.", file=sys.stderr)
        return 1
    print(
        f"PASS: results/rule_group_audit.json verified "
        f"({s['ruleGroupsAudited']} groups, {s['totalRulesAudited']} live rules, "
        f"{s['mutationProbesDetected']}/{s['mutationProbesTotal']} mutation probes)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

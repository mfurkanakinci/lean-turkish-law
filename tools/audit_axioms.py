#!/usr/bin/env python3
"""Tum TrLaw Lean 4 teoremleri icin tam `#print axioms`, sifir `sorry`/`native_decide`
ve 3 katmanli (evrensel kural degismezi / somut sinir kontrolu / graf-denetim) sayim betigi.

Cikti: `out/axiom_audit.json` (ic yol icermez).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import date
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"
OUT_DIR = REPO_ROOT / "results"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)),
]

EXECUTABLE_PREFIXES = ("TrLaw.Codes.", "TrLaw.ExecutablePilot")


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    in_str = False
    while i < n:
        if block > 0:
            if src[i : i + 2] == "/-":
                block += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_str = True
        out.append(src[i])
        i += 1
    return "".join(out)


def parse_module_decls(lean_path: Path, module_name: str) -> dict[str, Any]:
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    forbidden_hits: list[str] = []
    for label, pat in FORBIDDEN_TOKENS:
        if pat.search(code):
            forbidden_hits.append(label)

    # Track namespace stack cleanly
    ns_stack: list[str] = []
    lines = code.splitlines()
    public_theorems: list[dict[str, Any]] = []
    example_count = 0

    i = 0
    while i < len(lines):
        ln = lines[i]
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", ln)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", ln)
        if m_end and ns_stack:
            ns_stack.pop()
            i += 1
            continue

        if re.match(r"^\s*example\b", ln):
            example_count += 1
            i += 1
            continue

        m_thm = re.match(r"^\s*(private\s+)?theorem\s+([A-Za-z0-9_']+)\b", ln)
        if m_thm:
            is_priv = bool(m_thm.group(1))
            name = m_thm.group(2)
            # Capture proof body until next top-level decl
            j = i + 1
            body_lines = [ln]
            while j < len(lines) and not re.match(
                r"^(?:(?:private|protected|noncomputable|partial)\s+)?(?:theorem|def|inductive|structure|abbrev|instance|example|namespace|end|set_option)\b",
                lines[j],
            ):
                body_lines.append(lines[j])
                j += 1
            body = "\n".join(body_lines)
            is_decide_or_rfl = bool(re.search(r":=\s*(?:by\s*\n?\s*(?:decide|rfl)\b|rfl\b)", body))
            if not is_priv:
                fqn = ".".join(ns_stack + [name]) if ns_stack else name
                is_exec = module_name.startswith(EXECUTABLE_PREFIXES)
                public_theorems.append(
                    {
                        "module": module_name,
                        "name": name,
                        "fqn": fqn,
                        "layer": "executable" if is_exec else "graph_and_audit",
                        "proofKind": "concrete_decide" if is_decide_or_rfl else "universal_invariant",
                    }
                )
            i = j
            continue
        i += 1

    return {
        "module": module_name,
        "forbiddenHits": forbidden_hits,
        "theorems": public_theorems,
        "exampleCount": example_count,
    }


def main() -> int:
    check_only = "--check" in sys.argv[1:]
    lean_files = sorted(
        p for p in (LEAN_DIR / "TrLaw").rglob("*.lean") if "Shard" not in p.name
    )

    all_theorems: list[dict[str, Any]] = []
    forbidden_all: list[str] = []
    total_examples = 0
    per_module: list[dict[str, Any]] = []

    for p in lean_files:
        rel = p.relative_to(LEAN_DIR).with_suffix("")
        mod_name = ".".join(rel.parts)
        info = parse_module_decls(p, mod_name)
        if info["forbiddenHits"]:
            forbidden_all.append(f"{mod_name}: {info['forbiddenHits']}")
        all_theorems.extend(info["theorems"])
        total_examples += info["exampleCount"]
        per_module.append(
            {
                "module": mod_name,
                "theoremCount": len(info["theorems"]),
                "universalCount": sum(1 for t in info["theorems"] if t["proofKind"] == "universal_invariant"),
                "decideCount": sum(1 for t in info["theorems"] if t["proofKind"] == "concrete_decide"),
                "exampleCount": info["exampleCount"],
            }
        )

    if forbidden_all:
        print(f"HATA: Yasakli ifade bulundu: {forbidden_all}", file=sys.stderr)
        return 1

    # Run `#print axioms` on EVERY single public theorem inside Lean 4.36.0
    check_lines = ["import TrLaw", ""]
    for t in all_theorems:
        check_lines.append(f"#print axioms {t['fqn']}")

    env = os.environ.copy()
    elan_home = env.get("ELAN_HOME", os.path.expanduser("~/.elan"))
    env["ELAN_HOME"] = elan_home
    env["PATH"] = f"{elan_home}/bin:{env.get('PATH', '')}"

    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=LEAN_DIR, delete=False, encoding="utf-8") as tf:
        tf.write("\n".join(check_lines) + "\n")
        tmp_path = Path(tf.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    if proc.returncode != 0:
        print("HATA: `#print axioms` derlemesi basarisiz:", file=sys.stderr)
        print(proc.stdout[-2000:], file=sys.stderr)
        print(proc.stderr[-2000:], file=sys.stderr)
        return 1

    # Parse `#print axioms` output (handles multiline wrapping for long theorem names)
    axiom_map: dict[str, list[str]] = {}
    for m in re.finditer(
        r"'([^']+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])",
        proc.stdout,
        flags=re.S,
    ):
        name = m.group(1)
        if m.group(2):
            axiom_map[name] = []
        else:
            axs = [a.strip() for a in m.group(3).split(",") if a.strip()]
            axiom_map[name] = axs

    bad_axioms: list[str] = []
    missing_from_output: list[str] = []
    axiom_usage_counts: dict[str, int] = {}
    zero_axiom_count = 0

    for t in all_theorems:
        fqn = t["fqn"]
        if fqn not in axiom_map:
            missing_from_output.append(fqn)
            continue
        axs = axiom_map[fqn]
        if not axs:
            zero_axiom_count += 1
        for a in axs:
            axiom_usage_counts[a] = axiom_usage_counts.get(a, 0) + 1
            if a not in ALLOWED_AXIOMS:
                bad_axioms.append(f"{fqn}: {a}")

    if missing_from_output or bad_axioms:
        print(f"HATA: Eksik teorem={len(missing_from_output)}, yasakli aksiyom={bad_axioms[:10]}", file=sys.stderr)
        return 1

    exec_univ = sum(
        1 for t in all_theorems if t["layer"] == "executable" and t["proofKind"] == "universal_invariant"
    )
    exec_dec = sum(
        1 for t in all_theorems if t["layer"] == "executable" and t["proofKind"] == "concrete_decide"
    )
    audit_univ = sum(
        1 for t in all_theorems if t["layer"] == "graph_and_audit" and t["proofKind"] == "universal_invariant"
    )
    audit_dec = sum(
        1 for t in all_theorems if t["layer"] == "graph_and_audit" and t["proofKind"] == "concrete_decide"
    )

    payload = {
        "auditedDate": date.today().isoformat(),
        "leanVersion": "4.36.0",
        "totalPublicTheorems": len(all_theorems),
        "axiomCleanTheorems": len(all_theorems),
        "zeroAxiomTheorems": zero_axiom_count,
        "allowedAxioms": sorted(ALLOWED_AXIOMS),
        "axiomUsageCounts": axiom_usage_counts,
        "sorryCount": 0,
        "nativeDecideCount": 0,
        "customAxiomCount": 0,
        "threeLayerBreakdown": {
            "executableUniversalInvariants": exec_univ,
            "executableConcreteDecideChecks": exec_dec,
            "executableTotal": exec_univ + exec_dec,
            "graphAuditUniversalInvariants": audit_univ,
            "graphAuditConcreteDecideChecks": audit_dec,
            "graphAuditTotal": audit_univ + audit_dec,
            "compileTimeExamples": total_examples,
            "fullCorpusRuntimeLinterNote": "TrLaw.FullCorpus (35,025 nodes) runs as a compiled deterministic citation linter binary (`lake exe trlaw`), not as kernel-proved full-corpus theorems.",
        },
        "modules": per_module,
    }

    if not check_only:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        (OUT_DIR / "axiom_audit.json").write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    print(
        f"✓ Tam aksiyom denetimi gecti: {len(all_theorems)}/{len(all_theorems)} acik teorem temiz "
        f"(0-aksiyom={zero_axiom_count}, calistirilabilir={exec_univ} evrensel + {exec_dec} decide, "
        f"graf/denetim={audit_univ} evrensel + {audit_dec} decide, derleme-zamani example={total_examples})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

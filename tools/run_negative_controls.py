#!/usr/bin/env python3
"""Run Lean 4 negative-control proofs and verify the kernel rejects every false legal claim.

Each file under `lean/NegativeControls/*.lean` asserts a deliberately FALSE statutory claim
against the compiled `TrLaw` library. Every negative control MUST:
  1. Exit with a non-zero status code when checked by `lake env lean`.
  2. Fail strictly due to Lean 4 kernel/proof rejection (e.g. `tactic 'decide' proved that`,
     `unsolved goals`, `omega could not prove`, `type mismatch`), NEVER due to a missing
     import, syntax error, or unknown identifier.

Usage:
  python3 tools/run_negative_controls.py          # run and write results/negative_controls.json
  python3 tools/run_negative_controls.py --check  # run and verify without rewriting (CI mode)
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from datetime import date
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"

LEAN_DIR = REPO_ROOT / "lean"
NC_DIR = LEAN_DIR / "NegativeControls"

FORBIDDEN_ERROR_PATTERNS = [
    re.compile(r"unknown identifier", re.I),
    re.compile(r"unknown module", re.I),
    re.compile(r"unknown constant", re.I),
    re.compile(r"unknown namespace", re.I),
    re.compile(r"invalid field", re.I),
    re.compile(r"expected token", re.I),
    re.compile(r"unexpected token", re.I),
    re.compile(r"bad import", re.I),
    re.compile(r"file not found", re.I),
    re.compile(r"no such file", re.I),
]

KERNEL_REJECTION_PATTERNS = [
    re.compile(r"tactic ['`]decide['`] proved that", re.I),
    re.compile(r"evaluated to `false`", re.I),
    re.compile(r"unsolved goals", re.I),
    re.compile(r"omega could not prove", re.I),
    re.compile(r"type mismatch", re.I),
    re.compile(r"failed to synthesize", re.I),
]


def extract_metadata(src: str) -> tuple[str, str]:
    m_head = re.search(r"NEGATIVE CONTROL\s+\d+\s*\(([^)]+)\):\s*(.*?)\n\s*The Lean 4 kernel", src, flags=re.S)
    statute = m_head.group(1).strip() if m_head else "Unknown"
    claim = re.sub(r"\s+", " ", m_head.group(2)).strip() if m_head else ""
    return statute, claim


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Run verification without rewriting JSON artifact.")
    args = parser.parse_args()

    files = sorted(NC_DIR.glob("NC*.lean"))
    if not files:
        print(f"ERROR: No negative-control files found in {NC_DIR}", file=sys.stderr)
        return 1

    env = os.environ.copy()
    elan_home = env.get("ELAN_HOME", os.path.expanduser("~/.elan"))
    env["ELAN_HOME"] = elan_home
    env["PATH"] = f"{elan_home}/bin:{env.get('PATH', '')}"

    results: list[dict[str, Any]] = []
    failures: list[str] = []

    for fpath in files:
        src = fpath.read_text(encoding="utf-8")
        statute, claim = extract_metadata(src)
        rel_path = f"lean/NegativeControls/{fpath.name}"
        proc = subprocess.run(
            ["lake", "env", "lean", f"NegativeControls/{fpath.name}"],
            cwd=str(LEAN_DIR),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        first_err_line = next(
            (ln.strip() for ln in combined.splitlines() if "error:" in ln.lower()),
            combined.splitlines()[0].strip() if combined else "",
        )
        # Strip any absolute path prefix before `NegativeControls/`
        first_err_line = re.sub(r"^.*?(NegativeControls/)", r"\1", first_err_line)

        bad_err = next((p.pattern for p in FORBIDDEN_ERROR_PATTERNS if p.search(combined)), None)
        kernel_rejected = proc.returncode != 0 and any(p.search(combined) for p in KERNEL_REJECTION_PATTERNS)

        passed = proc.returncode != 0 and bad_err is None and kernel_rejected
        if not passed:
            failures.append(
                f"{fpath.name}: rc={proc.returncode}, bad_err={bad_err}, kernel_rejected={kernel_rejected}, msg={first_err_line}"
            )

        results.append(
            {
                "id": fpath.stem.split("_")[0],
                "file": rel_path,
                "statute": statute,
                "falseClaim": claim,
                "expected": "kernel_reject",
                "exitCode": proc.returncode,
                "kernelRejected": passed,
                "errorExcerpt": first_err_line[:240],
            }
        )

    payload = {
        "verifiedDate": date.today().isoformat(),
        "leanVersion": "4.36.0",
        "totalNegativeControls": len(results),
        "rejectedByKernel": sum(1 for r in results if r["kernelRejected"]),
        "allRejectedAsExpected": len(failures) == 0,
        "cases": results,
    }

    if failures:
        print("FAILED negative controls:", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    if not args.check:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        (OUT_DIR / "negative_controls.json").write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    print(
        f"✓ Negative controls passed: {payload['rejectedByKernel']}/{payload['totalNegativeControls']} "
        f"false legal claims rejected by the Lean 4 kernel."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

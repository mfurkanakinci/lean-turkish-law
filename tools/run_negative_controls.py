#!/usr/bin/env python3
"""Run Lean 4 negative-control proofs and verify the kernel rejects every false legal claim.

Each file under `lean/NegativeControls/*.lean` asserts a deliberately FALSE statutory claim
against the compiled `TrLaw` library. Every negative control MUST:
  1. Exit with a non-zero status code when checked by `lake env lean`.
  2. Fail strictly due to Lean 4 kernel/proof rejection (e.g. `tactic 'decide' proved that`,
     `unsolved goals`, `omega could not prove`, `type mismatch`), NEVER due to a missing
     import, syntax error, unknown identifier, or `failed to synthesize`.

In `--check` mode, also verifies that the discovered file ID set matches the committed
`negative_controls.json` ID set 1:1 (catching accidental file deletions or drift).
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
    re.compile(r"failed to synthesize", re.I),
    re.compile(r"marked as private", re.I),
]

KERNEL_REJECTION_PATTERNS = [
    re.compile(r"tactic ['`]decide['`] proved that", re.I),
    re.compile(r"evaluated to `false`", re.I),
    re.compile(r"unsolved goals", re.I),
    re.compile(r"omega could not prove", re.I),
    re.compile(r"type mismatch", re.I),
]

DIAG_HEADER_RE = re.compile(r"^([^:\n]+):(\d+):(\d+):\s*(error|warning|info):\s*(.*)$")


def strip_lean_comments_and_strings_preserve_lines(src: str) -> str:
    """Replace comments, string literals (including escaped newlines), and Lean raw strings `r#*"..."#*`
    with spaces while preserving every newline character 1:1."""
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
    while i < n:
        if block > 0:
            if src[i : i + 2] == "/-":
                block += 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "-/":
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block = 1
            out.append("  ")
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        # Lean 4 raw string literal: r#*"..."#* (not preceded by identifier char)
        if src[i] == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j > i + 1 and j < n and src[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ("#" * hashes)
                out.append(" " * (j - i + 1))
                i = j + 1
                while i < n:
                    if src.startswith(closing, i):
                        out.append(" " * len(closing))
                        i += len(closing)
                        break
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
                continue
        if src[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if src[i + 1] == "\n" else " ")
                    i += 2
                elif src[i] == '"':
                    out.append('"')
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


TOP_LEVEL_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|example|def|abbrev|lemma|instance|structure|inductive|class|axiom|opaque|macro|syntax|notation|elab|set_option|attribute|namespace|section|end|variable|universe|#\w+)\b"
)


def find_target_claim_spans(src: str) -> list[tuple[int, int]]:
    """Fallback pure-Python scanner returning 1-based inclusive `(start_line, end_line)` spans for `theorem`/`example`."""
    cleaned = strip_lean_comments_and_strings_preserve_lines(src)
    lines = cleaned.splitlines()
    decls: list[tuple[int, str]] = []
    for idx, ln in enumerate(lines, start=1):
        m = TOP_LEVEL_DECL_RE.match(ln)
        if m:
            decls.append((idx, m.group(1)))
    spans: list[tuple[int, int]] = []
    for i, (start_ln, kind) in enumerate(decls):
        if kind in ("theorem", "example"):
            end_ln = (decls[i + 1][0] - 1) if (i + 1 < len(decls)) else len(lines)
            spans.append((start_ln, end_ln))
    return spans


def extract_target_spans_via_lean(
    files: list[Path], env: dict[str, str], lean_dir: Path | None = None
) -> dict[str, list[tuple[int, int, int, int]]]:
    """Query Lean 4's official `Lean.Parser.parseCommand` in one batch for exact
    `(startLine, startCol, endLine, endCol)` source spans of every `theorem`/`example` command."""
    cwd = lean_dir or LEAN_DIR
    lines = [
        "import Lean",
        "open Lean",
        "partial def ncIsTargetDecl (s : Syntax) : Bool :=",
        "  let k := s.getKind",
        "  if k == ``Parser.Command.theorem || k == ``Parser.Command.example then true",
        "  else if k == ``Parser.Command.declaration || k == ``Parser.Command.in then",
        "    s.getArgs.any ncIsTargetDecl",
        "  else false",
        "def ncExtractSpans (env : Environment) (path : System.FilePath) : IO (List (Nat × Nat × Nat × Nat)) := do",
        "  let src ← IO.FS.readFile path",
        "  let inputCtx := Parser.mkInputContext src path.toString",
        "  let (_hdr, parserState, _msgs) ← Parser.parseHeader inputCtx",
        "  let fmap := inputCtx.fileMap",
        "  let mut st := parserState",
        "  let mut spans : List (Nat × Nat × Nat × Nat) := []",
        "  let pmctx : Parser.ParserModuleContext := { env := env, options := Options.empty }",
        "  while true do",
        "    let (cmd, st', _cmsgs) := Parser.parseCommand inputCtx pmctx st MessageLog.empty",
        "    if Parser.isTerminalCommand cmd then break",
        "    if st'.pos == st.pos then break",
        "    st := st'",
        "    if ncIsTargetDecl cmd then",
        "      match cmd.getPos?, cmd.getTailPos? with",
        "      | some p1, some p2 =>",
        "        let pos1 := fmap.toPosition p1",
        "        let pos2 := fmap.toPosition p2",
        "        spans := spans ++ [(pos1.line, pos1.column, pos2.line, pos2.column)]",
        "      | _, _ => pure ()",
        "  return spans",
        "#eval show MetaM Unit from do",
        "  let env ← getEnv",
        "  let files : List (String × String) := [",
    ]
    for fp in files:
        escaped = fp.resolve().as_posix().replace("\\", "\\\\").replace('"', '\\"')
        lines.append(f'    ("{fp.name}", "{escaped}"),')
    lines.extend([
        "  ]",
        "  for (name, p) in files do",
        "    let sp ← ncExtractSpans env (System.FilePath.mk p)",
        '    let encoded := String.intercalate "," (sp.map fun (l1, c1, l2, c2) => s!"{l1}:{c1}:{l2}:{c2}")',
        '    IO.println s!"NC_SPANS|{name}|{encoded}"',
    ])
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(cwd),
        env=env,
        input="\n".join(lines) + "\n",
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean Parser span extraction failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    out: dict[str, list[tuple[int, int, int, int]]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("NC_SPANS|"):
            _, fname, enc = ln.split("|", 2)
            sp_list: list[tuple[int, int, int, int]] = []
            if enc.strip():
                for tok in enc.strip().split(","):
                    l1_s, c1_s, l2_s, c2_s = tok.split(":", 3)
                    sp_list.append((int(l1_s), int(c1_s), int(l2_s), int(c2_s)))
            out[fname] = sp_list
    return out


def find_target_claim_start_line(src: str) -> int | None:
    spans = find_target_claim_spans(src)
    return spans[0][0] if spans else None


def normalize_diag_path(diag_file: str, lean_dir: Path | None = None) -> str:
    norm = diag_file.replace("\\", "/").strip()
    if norm.startswith("./"):
        norm = norm[2:]
    if lean_dir is not None:
        prefix = lean_dir.resolve().as_posix().rstrip("/") + "/"
        if norm.startswith(prefix):
            norm = norm[len(prefix) :]
    return norm


def classify_nc_output(
    src: str,
    filename: str,
    returncode: int,
    combined: str,
    lean_dir: Path | None = None,
    target_spans: list[tuple[int, int, int, int]] | list[tuple[int, int]] | None = None,
) -> tuple[bool, str | None, bool, str]:
    """Verify failure is a Lean kernel proof rejection strictly inside a target `theorem`/`example` claim in `filename`."""
    raw_spans = find_target_claim_spans(src) if target_spans is None else target_spans
    spans: list[tuple[int, int, int, int]] = [
        (sp[0], 0, sp[1], 10**9) if len(sp) == 2 else sp  # type: ignore[misc]
        for sp in raw_spans
    ]
    lines = combined.splitlines()
    first_err_line = next(
        (ln.strip() for ln in lines if "error" in ln.lower()),
        lines[0].strip() if lines else "",
    )
    first_err_line = re.sub(r"^.*?(NegativeControls/)", r"\1", first_err_line)

    if not spans:
        return False, "missing_target_theorem_or_example", False, first_err_line

    bad_err = next((p.pattern for p in FORBIDDEN_ERROR_PATTERNS if p.search(combined)), None)
    if bad_err is not None:
        return False, bad_err, False, first_err_line

    # Parse every diagnostic block anchored at `file:line:col: error|warning|info: ...`
    diagnostics: list[tuple[str, int, int, str]] = []
    cur_file: str | None = None
    cur_line = 0
    cur_col = 0
    cur_kind = ""
    cur_buf: list[str] = []
    for ln in lines:
        m = DIAG_HEADER_RE.match(ln)
        if m:
            if cur_file is not None and cur_kind == "error":
                diagnostics.append((cur_file, cur_line, cur_col, "\n".join(cur_buf)))
            cur_file = m.group(1).strip()
            cur_line = int(m.group(2))
            cur_col = int(m.group(3))
            cur_kind = m.group(4)
            cur_buf = [m.group(5)]
        elif cur_file is not None:
            cur_buf.append(ln)
    if cur_file is not None and cur_kind == "error":
        diagnostics.append((cur_file, cur_line, cur_col, "\n".join(cur_buf)))

    if not diagnostics:
        return False, "no_structured_lean_error_diagnostic", False, first_err_line

    expected_rel = f"NegativeControls/{filename}"
    target_kernel_hit = False
    for diag_file, diag_line, diag_col, diag_body in diagnostics:
        norm_file = normalize_diag_path(diag_file, lean_dir or LEAN_DIR)
        if norm_file != expected_rel:
            return False, f"error_in_foreign_file:{norm_file}", False, first_err_line
        pos = (diag_line, diag_col)
        in_target_span = any((l1, c1) <= pos <= (l2, c2) for l1, c1, l2, c2 in spans)
        if not in_target_span:
            first_start = (spans[0][0], spans[0][1])
            if pos < first_start:
                return False, f"error_before_target_claim:line_{diag_line}_col_{diag_col}_lt_{first_start[0]}_{first_start[1]}", False, first_err_line
            return False, f"error_outside_target_claim:line_{diag_line}_col_{diag_col}", False, first_err_line
        if any(p.search(diag_body) for p in KERNEL_REJECTION_PATTERNS):
            target_kernel_hit = True

    passed = returncode != 0 and target_kernel_hit
    return passed, None, target_kernel_hit, first_err_line


def extract_metadata(src: str) -> tuple[str, str]:
    m_head = re.search(r"NEGATIVE CONTROL\s+\d+\s*\(([^)]+)\):\s*(.*?)\n\s*The Lean 4 kernel", src, flags=re.S)
    statute = m_head.group(1).strip() if m_head else "Unknown"
    claim = re.sub(r"\s+", " ", m_head.group(2)).strip() if m_head else ""
    return statute, claim


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify against committed JSON without rewriting.")
    args = parser.parse_args()

    files = sorted(NC_DIR.glob("NC*.lean"))
    if not files:
        print(f"ERROR: No negative-control files found in {NC_DIR}", file=sys.stderr)
        return 1

    env = os.environ.copy()
    elan_home = env.get("ELAN_HOME", os.path.expanduser("~/.elan"))
    env["ELAN_HOME"] = elan_home
    env["PATH"] = f"{elan_home}/bin:{env.get('PATH', '')}"

    lean_spans = extract_target_spans_via_lean(files, env, LEAN_DIR)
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
        passed, bad_err, kernel_rejected, first_err_line = classify_nc_output(
            src, fpath.name, proc.returncode, combined, LEAN_DIR, lean_spans.get(fpath.name, [])
        )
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

    current_ids = [c["id"] for c in results]
    if len(set(current_ids)) != len(current_ids):
        print(f"ERROR: Duplicate negative control IDs detected: {current_ids}", file=sys.stderr)
        return 1

    if failures:
        print("FAILED negative controls:", file=sys.stderr)
        for f in failures:
            print(f"  - {f}", file=sys.stderr)
        return 1

    out_path = OUT_DIR / "negative_controls.json"
    if args.check:
        if not out_path.exists():
            print(f"ERROR: Missing committed artifact {out_path}", file=sys.stderr)
            return 1
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        committed_ids = [c["id"] for c in committed.get("cases", [])]
        if committed_ids != current_ids or committed.get("totalNegativeControls") != len(results):
            print(
                f"DRIFT: Negative control ID set mismatch: committed={committed_ids} vs current={current_ids}",
                file=sys.stderr,
            )
            return 1
    else:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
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

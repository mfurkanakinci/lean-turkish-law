# Security and Scientific Integrity Policy

## Scope

`lean-turkish-law` is a static, open-source academic formal-verification repository written in Lean 4 and Python. It contains no authentication endpoints, runtime web services, or user data storage.

Security and integrity reports relevant to this repository include:

- **Proof soundness defects**: Any theorem relying on non-standard axioms, hidden `sorry` / `admit`, `native_decide` trust-base leaks, or vacuous hypotheses.
- **Statutory accuracy defects**: Any mismatch between a formalized Lean 4 rule and the current authoritative text of Turkish legislation published on [mevzuat.gov.tr](https://www.mevzuat.gov.tr/) or the Official Gazette (Resmi Gazete), including missed statutory amendments, holiday-rollover edge cases, or inverted date guards.
- **Tooling / CI vulnerabilities**: Command injection, unsafe file handling, or workflow-permission issues in `tools/*.py` or `.github/workflows/ci.yml`.
- **Differential-verification mismatches**: Any divergence between Lean 4 ground-truth outputs and the TypeScript web calculators or golden vectors.

## Reporting

Please open a GitHub issue on [mfurkanakinci/lean-turkish-law](https://github.com/mfurkanakinci/lean-turkish-law/issues) with:

1. The affected Lean module, theorem name, or script path.
2. The exact statutory citation (Law No., Article, paragraph, and amendment date if applicable) or counterexample input.
3. A minimal reproduction command (e.g., `lake env lean ...` or `python3 tools/audit_axioms.py`).

For sensitive tooling or workflow security concerns, use GitHub's Private Vulnerability Reporting feature on the repository.

## Legal Disclaimer

This repository is an independent academic research project. It is neither an official legal source nor legal advice. All formalizations explicitly record their statutory anchor dates, open-texture boundaries, and doctrinal reading coordinates.

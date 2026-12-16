#!/usr/bin/env python3
"""Full `#print axioms`, zero `sorry`/`native_decide`/custom-axiom audit, and 3-layer
classification (executable / reasoning / graph_and_audit) for all public TrLaw Lean 4 theorems.

Supports `--check` mode for CI drift verification against committed `axiom_audit.json`
(comparing all fields except `auditedDate`).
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

SCRIPT_DIR = Path(__file__).resolve().parent
if (SCRIPT_DIR / "lean").exists():
    REPO_ROOT = SCRIPT_DIR
    OUT_DIR = REPO_ROOT / "out"
else:
    REPO_ROOT = SCRIPT_DIR.parent
    OUT_DIR = REPO_ROOT / "results"

LEAN_DIR = REPO_ROOT / "lean"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*(?:private\s+)?axiom\b", re.M)),
]

EXECUTABLE_PREFIXES = ("TrLaw.Codes.", "TrLaw.ExecutablePilot")
REASONING_PREFIXES = ("TrLaw.Reasoning.",)

INFINITE_PARAM_TYPES = (
    "Nat", "Int", "String", "SimpleDate", "List", "Option", "Verdict",
    "FieldSpec", "SystemFacts", "AymAnnulmentEvent", "TypedAymEvent",
    "SeveranceDisputeInput", "TckSentencingInput", "KvkkGeneralGroundInput",
    "KvkkSpecialGroundInput", "CriminalChangeInput", "NormEvalInput",
    "SimpleNorm", "CbkAssessmentInput", "Ay90_5Input", "M152Posture",
    "StatutoryGraph", "ArticleId", "ExecutionInput", "RetirementInput",
    "TaxTariff", "WageTaxInput", "EstateInput",
    "DefeasibleRule", "UndercuttingDefeater", "NormContext", "RelationalPosition",
    "JobSecurityFacts", "TerminationFacts", "ReinstatementProcedureFacts",
    "M21PostJudgmentFacts", "ContractClauseCase", "StandardTermInput",
    "NonLiabilityInputM115", "MandatoryNullityInputM27", "PartialInvalidityInput",
    "HardshipInputM138", "ExcessiveExploitationInputM28", "PreliminaryExamInput",
    "FiveElementsInput", "SuitMeritsInput", "StayOfExecutionInput",
    "Ay125_6StatutoryLimitation", "StayReasonedOrderRequirement",
    # Modules E-P infinite/record parameter types
    "CoreRightMeasureFacts", "AyM90_5ConflictFacts", "EcthrApplicationFacts",
    "AymIndividualAppFacts", "AymStandingFacts", "AymSubjectMatterFacts",
    "DefectCureFacts", "AymInterimMeasureFacts", "AymRemedyRequest", "AymM50Context",
    "CivilRetrialFacts", "CriminalRetrialFacts", "AdminRetrialFacts", "ExcuseFacts",
    "GapMethodologyInput", "PrecedentComplianceInput", "PrecedentConflictInput",
    "MerchantNoticeInput", "BookRetentionInput", "ZayiCertificateInput",
    "GeneralAssemblyQuorumInput", "ArticlesQuorumClause", "NullityClaimInputM447",
    "AnnulmentClaimInputM445", "MaritimeLiabilityInput", "MaritimeDeadlineInputM1188",
    "TaxAssessmentPrescriptionInputM114", "TaxLossPenaltyInput", "VatDeductionInputM29_3",
    "DefectiveGoodInputM8", "DistanceDeliveryInput", "DistanceWithdrawalInput",
    "DefectPresumptionInputM10", "ConsumerDefectPrescriptionInput", "LeaseRenewalInputM344",
    "PrescriptionCaseInput", "JointLiabilityCreationInputM162", "CopyrightUseRequest",
    "QuotationInputM35", "PersonalUseInputM38", "SoftwareExceptionInputM38",
    "EnforcementComplaintInput", "PaymentOrderObjectionInput", "BelatedObjectionInputM65",
    "AnnulmentOfObjectionInputM67", "ObjectionRemovalInput", "ReleaseFromDebtSuitInputM69",
    "NegativeDeclaratoryInjunctionInputM72", "NegativeDeclaratoryDebtorJudgmentInputM72_5",
    "RestitutionSuitInputM72", "ModestHomeExemptionInputM82", "ExemptionWaiverInputM83a",
    "TripleIdentityInput", "ActionConditionsInput", "IstinafAdmissibilityInput",
    "TemyizAdmissibilityInput", "ReformatioInPeiusInput", "InterimInjunctionGrantInput",
    "PreSuitMeasureComplementaryInput", "InterimMeasureObjectionM394Input",
    "ArbitrationAnnulmentInput", "BamNewMeritsM362_3Input",
    "CreditorObjectionInputM288", "GeneralEnforcementInputM294", "LimitationPeriodInputM294_1",
    "InterestAccrualInputM294_3", "FutureReceivableAssignmentInputM294_6",
    "PledgedClaimInputM295", "DebtorTransactionInputM297", "SuretyRecourseInputM585",
    "TemporalRegimeInput", "HmkM448ActInput", "PartialActionFilingInput",
    "M109_4IncreaseInput", "M107_2QuantificationInput", "IslahInput",
    "StandingInputM277", "ForfeitureInputM284", "GratuitousInputM278",
    "InsolvencyInputM279", "IntentToHarmInputM280", "RestitutionInputM283",
    "FraudulentConveyanceCase",
    "SuretyFormInputM583", "SpousalConsentInputM584", "AvalInputTtkM700",
    "PersonalSecurityCase", "SimpleSuretyPursuitInputM585",
    "EligibilityInput", "EligibilityOutcome", "ComplementaryLifecycleInput",
    "LapseTriggersM264_4", "ObjectionInputM265",
    "ThresholdEligibilityInput", "ForeignJudgmentRequestInput",
    "RevisionAuFondInput", "ResJudicataTemporalInput",
    # LegislativePatch, CohortCharacterization, ClaimBundle types
    "StatuteDoc", "ArticleNode", "ParagraphNode", "InboundCitation",
    "PatchOp", "PatchOpKind", "OrdinalMapEntry", "PatchTraceEntry",
    "BrokenCitationFinding", "TckTripleResult", "HmkTripleResult",
    "EmeklilikTripleResult", "SourceAnchor", "BundleProvenance",
    "ReformKinGroup", "ImprisonmentClause", "JudicialFineClause",
    "LegalRule", "RuleGroup", "AnnualLeaveQuery", "RentCapQuery",
    "LeaseContractInput", "EmploymentContractInput", "InterestClauseInput",
    "KvkkConsentClauseInput", "ClauseFinding",
    "Char", "Array",
)

FINITE_ONLY_TYPES = (
    "StatusTag", "Bool", "TriBool", "ProfileId", "ScenarioId",
    "Tmk506Version", "ReformParentSide",
    "KvkkRetentionReading", "RecordFieldKind", "ObligorRole", "DeletionMethod",
    "NormTier", "LegalBranch", "ProceduralStage", "DeonticModality",
    "InfazLawVersion", "Tck31OffenseCategory", "SuitKind", "HmkDeadlineKind",
    "HohfeldianPosition", "RuleStrength", "GroundedLabel",
    "LaborReading", "ReadingCoordinate", "TerminationGroundKind",
    "ProhibitedM18_3Reason", "LaborClaimKind",
    "ContractReading", "CounterpartyRole", "FaultScopeM115",
    "M25SurvivalDoctrine", "ExploitationCause", "ClauseInvaliditySource",
    "AdminReviewReading", "SuitType", "ReviewAttempt",
    "StandingStatus", "EffectExhaustionStatus", "Ay125_6ConstitutionalGround",
    # Modules E-P finite reading spaces and enums
    "HrReading", "MethodologyReading", "CommercialTaxReading", "PrivateLawReading",
    "ExecutionReading", "CivilProcedureReading", "ConcordatReading",
    "PartialAmendmentReading", "ConveyanceReading", "SuretyAvalReading",
    "ProvisionalAttachmentReading", "MohukReading",
    "EmergencyRegime", "PrecedentSource", "TargetOrgan", "LegalField",
    "ProposedJudicialAction", "ConcordatRegime", "SuretyType",
    "PersonalSecurityInstrument", "AccelerationTarget", "ArbitrationRegime",
    "TemyizCategory", "WithdrawalExemptionM15", "CloseRelationCategoryM278",
    "ClauseStatus",
)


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


def classify_proof_kind(sig_part: str, proof_part: str, layer: str) -> str:
    has_binder = bool(re.search(r"[\(\{\[]\s*[A-Za-z_][A-Za-z0-9_'\s]*\s*:", sig_part)) or ("∀" in sig_part)
    is_closed_decide = bool(re.match(r"^\s*(?:by\s+)?(?:decide|rfl)\s*$", proof_part))
    if not has_binder and is_closed_decide:
        return "concrete_decide"
    if not has_binder:
        return "concrete_decide"
    if layer == "reasoning":
        has_infinite = any(re.search(rf"\b{t}\b", sig_part) for t in INFINITE_PARAM_TYPES)
        has_finite = any(re.search(rf"\b{t}\b", sig_part) for t in FINITE_ONLY_TYPES)
        if has_finite and not has_infinite:
            return "finite_exhaustive"
    return "universal_invariant"


def parse_module_decls(lean_path: Path, module_name: str) -> dict[str, Any]:
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    forbidden_hits: list[str] = []
    for label, pat in FORBIDDEN_TOKENS:
        if pat.search(code):
            forbidden_hits.append(label)

    ns_stack: list[str] = []
    lines = code.splitlines()
    public_theorems: list[dict[str, Any]] = []
    example_count = 0

    decl_head_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?theorem\s+([\w.']+)\b"
    )
    next_top_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*"
        r"(?:theorem|def|structure|inductive|example|namespace|end|section|abbrev|instance|open)\b"
    )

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

        if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*example\b", ln):
            example_count += 1
            i += 1
            continue

        m_thm = decl_head_re.match(ln)
        if m_thm:
            vis = m_thm.group(1) or ""
            is_priv = vis == "private"
            name = m_thm.group(2)
            j = i + 1
            body_lines = [ln]
            while j < len(lines):
                if next_top_re.match(lines[j]):
                    break
                body_lines.append(lines[j])
                j += 1
            body = "\n".join(body_lines)
            if ":=" in body:
                sig_part, proof_part = body.split(":=", 1)
            else:
                sig_part, proof_part = body, ""

            if not is_priv:
                fqn = ".".join(ns_stack + [name]) if ns_stack else name
                if module_name.startswith(EXECUTABLE_PREFIXES):
                    layer = "executable"
                elif module_name.startswith(REASONING_PREFIXES):
                    layer = "reasoning"
                else:
                    layer = "graph_and_audit"
                proof_kind = classify_proof_kind(sig_part, proof_part, layer)
                public_theorems.append(
                    {
                        "fqn": fqn,
                        "shortName": name,
                        "module": module_name,
                        "layer": layer,
                        "proofKind": proof_kind,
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
        if info["theorems"] or info["exampleCount"]:
            per_module.append(
                {
                    "module": mod_name,
                    "theoremCount": len(info["theorems"]),
                    "universalCount": sum(1 for t in info["theorems"] if t["proofKind"] == "universal_invariant"),
                    "finiteExhaustiveCount": sum(1 for t in info["theorems"] if t["proofKind"] == "finite_exhaustive"),
                    "concreteDecideCount": sum(1 for t in info["theorems"] if t["proofKind"] == "concrete_decide"),
                    "exampleCount": info["exampleCount"],
                }
            )

    if forbidden_all:
        print(f"HATA: Yasakli ifade bulundu: {forbidden_all}", file=sys.stderr)
        return 1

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

    exec_univ = sum(1 for t in all_theorems if t["layer"] == "executable" and t["proofKind"] == "universal_invariant")
    exec_dec = sum(1 for t in all_theorems if t["layer"] == "executable" and t["proofKind"] == "concrete_decide")
    rsn_univ = sum(1 for t in all_theorems if t["layer"] == "reasoning" and t["proofKind"] == "universal_invariant")
    rsn_fin = sum(1 for t in all_theorems if t["layer"] == "reasoning" and t["proofKind"] == "finite_exhaustive")
    rsn_dec = sum(1 for t in all_theorems if t["layer"] == "reasoning" and t["proofKind"] == "concrete_decide")
    audit_univ = sum(1 for t in all_theorems if t["layer"] == "graph_and_audit" and t["proofKind"] == "universal_invariant")
    audit_dec = sum(1 for t in all_theorems if t["layer"] == "graph_and_audit" and t["proofKind"] == "concrete_decide")

    exec_tot = exec_univ + exec_dec
    rsn_tot = rsn_univ + rsn_fin + rsn_dec
    audit_tot = audit_univ + audit_dec
    assert exec_tot + rsn_tot + audit_tot == len(all_theorems), "Layer totals mismatch!"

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
            "executableTotal": exec_tot,
            "reasoningUniversalInvariants": rsn_univ,
            "reasoningFiniteExhaustive": rsn_fin,
            "reasoningConcreteDecideChecks": rsn_dec,
            "reasoningTotal": rsn_tot,
            "graphAuditUniversalInvariants": audit_univ,
            "graphAuditConcreteDecideChecks": audit_dec,
            "graphAuditTotal": audit_tot,
            "compileTimeExamples": total_examples,
            "fullCorpusRuntimeLinterNote": "TrLaw.FullCorpus (35,025 nodes) runs as a compiled deterministic citation linter binary (`lake exe trlaw`), not as kernel-proved full-corpus theorems.",
        },
        "modules": per_module,
    }

    out_path = OUT_DIR / "axiom_audit.json"
    if check_only:
        if not out_path.exists():
            print(f"HATA: Kayitli {out_path} bulunamadi.", file=sys.stderr)
            return 1
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        c_cmp = {k: v for k, v in committed.items() if k != "auditedDate"}
        p_cmp = {k: v for k, v in payload.items() if k != "auditedDate"}
        if c_cmp != p_cmp:
            print("DRIFT: axiom_audit.json guncel Lean teoremleriyle uyusmuyor (audit_axioms.py yeniden calistirin).", file=sys.stderr)
            return 1
    else:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    print(
        f"✓ Tam aksiyom denetimi gecti: {len(all_theorems)}/{len(all_theorems)} acik teorem temiz "
        f"(0-aksiyom={zero_axiom_count}, calistirilabilir={exec_tot}, muhakeme={rsn_tot} "
        f"[{rsn_univ} evrensel + {rsn_fin} sonlu + {rsn_dec} decide], graf/denetim={audit_tot}, "
        f"derleme-zamani example={total_examples})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

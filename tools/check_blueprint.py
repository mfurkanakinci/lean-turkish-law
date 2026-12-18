#!/usr/bin/env python3
"""Türk Mevzuatı Biçimsel Blueprint & Madde-Teorem Kapsama Matrisi doğrulayıcı.

Her biçimselleştirilmiş hukuk alanını (Düzey 1 graf/zamansal linter, Düzey 2
çalıştırılabilir 10 hesap çekirdeği ve Düzey 3 19 aşılabilir hukuki muhakeme modülü)
kanun maddeleri, Lean 4 teorem adları, çekirdek-reddedilen negatif kontroller
(`NC01`-`NC51`), kanun metni kontrolleri ve modüller arası bağımlılıklarla eşler.

Otomatik sıfır-sapma (zero-drift) denetimleri:
  1. Blueprint'te adı geçen her Lean modülünün `axiom_audit.json` içinde yer aldığını,
     sıfır `sorry`, sıfır `native_decide` ve sıfır özel aksiyoma sahip olduğunu doğrular.
  2. `axiom_audit.json` içindeki TÜM teorem taşıyan `TrLaw.*` modüllerinin Blueprint'te
     eksiksiz eşlendiğini doğrular (%100 modül kapsaması).
  3. Blueprint'te referans verilen her `keyTheorem` adının ilgili `.lean` dosyasında
     (yorumlar ayıklandıktan sonra) gerçekten açık `theorem` olarak bulunduğunu doğrular.
  4. Blueprint'te listelenen her negatif kontrolün (`NC01`-`NC51`) `negative_controls.json`
     içinde Lean 4 çekirdeği tarafından reddedildiğini ve tüm NC'lerin %100 eşlendiğini doğrular.
  5. `--check` modunda üretilen Blueprint yapısını (`generatedDate` hariç) kayıtlı
     `blueprint.json` ile birebir karşılaştırır; sapma varsa çıkış kodu 1 ile durur.
"""

from __future__ import annotations

import argparse
import hashlib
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


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block = 0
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
        if src[i : i + 2] == "/-":
            block = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j > i + 1 and j < n and src[j] == '"':
                closing = '"' + ("#" * (j - (i + 1)))
                i = j + 1
                while i < n:
                    if src.startswith(closing, i):
                        i += len(closing)
                        break
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
                continue
        if src[i] == '"':
            out.append('"')
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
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


def extract_public_theorems(module_name: str) -> set[str]:
    rel_path = Path(*module_name.split(".")).with_suffix(".lean")
    lean_path = LEAN_DIR / rel_path
    if not lean_path.exists():
        return set()
    code = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    found: set[str] = set()
    pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(private|protected)\s+)?theorem\s+([\w.']+)\b",
        re.M,
    )
    for m in pat.finditer(code):
        if m.group(1) == "private":
            continue
        found.add(m.group(2))
    return found


def query_compiled_key_theorem_types(pairs: list[tuple[str, str]]) -> dict[tuple[str, str], tuple[str, str]]:
    """Query the compiled Lean 4 kernel in one batch for exact full constant names and canonical type SHA-256 digests."""
    env = os.environ.copy()
    for c in (env.get("ELAN_HOME"), os.path.expanduser("~/.elan")):
        if c and Path(c, "bin", "lake").exists():
            env["ELAN_HOME"] = c
            env["PATH"] = f"{c}/bin:{env.get('PATH', '')}"
            break

    unique_mods = sorted({m for m, _ in pairs})
    unique_pairs = sorted(set(pairs))
    lines = [f"import {m}" for m in unique_mods]
    lines.append("import Lean")
    lines.append("open Lean in")
    lines.append("partial def bpExprAst : Expr → String")
    lines.append('  | .bvar i => s!"(bvar {i})"')
    lines.append('  | .fvar id => s!"(fvar {id.name})"')
    lines.append('  | .mvar id => s!"(mvar {id.name})"')
    lines.append('  | .sort u => s!"(sort {u})"')
    lines.append('  | .const n us => s!"(const {n} [{String.intercalate "," (us.map toString)}])"')
    lines.append('  | .app f a => s!"(app {bpExprAst f} {bpExprAst a})"')
    lines.append('  | .lam _ d b bi => s!"(lam {reprStr bi} {bpExprAst d} {bpExprAst b})"')
    lines.append('  | .forallE _ d b bi => s!"(forall {reprStr bi} {bpExprAst d} {bpExprAst b})"')
    lines.append('  | .letE _ t v b nd => s!"(let {nd} {bpExprAst t} {bpExprAst v} {bpExprAst b})"')
    lines.append('  | .lit (.natVal v) => s!"(nat {v})"')
    lines.append('  | .lit (.strVal s) => s!"(str {s.toUTF8.toList})"')
    lines.append('  | .mdata _ e => bpExprAst e')
    lines.append('  | .proj t i e => s!"(proj {t} {i} {bpExprAst e})"')
    lines.append("open Lean in")
    lines.append("#eval show MetaM Unit from do")
    lines.append("  let env ← getEnv")
    lines.append("  let targets : List (String × Name × String) := [")
    for mod, thm in unique_pairs:
        lines.append(f'    ("{mod}::{thm}", `{mod}, "{thm}"),')
    lines.append("  ]")
    lines.append("  for (label, modNm, thmStr) in targets do")
    lines.append("    match env.getModuleIdx? modNm with")
    lines.append('    | none => IO.println s!"BP_MOD_MISSING|{label}"')
    lines.append("    | some modIdx =>")
    lines.append("      let consts := env.header.moduleData[modIdx.toNat]!.constNames")
    lines.append('      let suffix := "." ++ thmStr')
    lines.append("      let mut hits : Array (Name × List Name × Expr) := #[]")
    lines.append("      for c in consts do")
    lines.append("        if isPrivateName c then continue")
    lines.append("        let s := c.toString")
    lines.append("        if s == thmStr || s.endsWith suffix then")
    lines.append("          match env.find? c with")
    lines.append("          | some (ConstantInfo.thmInfo info) => hits := hits.push (c, info.levelParams, info.type)")
    lines.append("          | _ => pure ()")
    lines.append("      if h : hits.size = 1 then")
    lines.append("        let (fullNm, lps, ty) := hits[0]")
    lines.append('        let lpStr := String.intercalate "," (lps.map toString)')
    lines.append('        let tyStr := s!"[{lpStr}]|{bpExprAst ty}"')
    lines.append('        IO.println s!"BP_THM_OK|{label}|{fullNm}|{tyStr.replace \"\\n\" \" \"}"')
    lines.append("      else if hits.size = 0 then")
    lines.append('        IO.println s!"BP_THM_MISSING|{label}"')
    lines.append("      else")
    lines.append('        IO.println s!"BP_THM_AMBIGUOUS|{label}|{hits.size}"')
    probe_src = "\n".join(lines) + "\n"

    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(LEAN_DIR),
        env=env,
        input=probe_src,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean kernel Blueprint signature query failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")

    digests: dict[tuple[str, str], tuple[str, str]] = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("BP_THM_OK|"):
            _, label, full_nm, ty = ln.split("|", 3)
            mod, thm = label.split("::", 1)
            sig_payload = f"{full_nm} : {ty}"
            digests[(mod, thm)] = (full_nm, hashlib.sha256(sig_payload.encode("utf-8")).hexdigest())
    return digests


BLUEPRINT_NODES: list[dict[str, Any]] = [
    # --- LEVEL 1: Statutory Graph, Temporal Validity, Secondary Audit & Citation Linter ---
    {
        "id": "bp-l1-graph-temporal",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Birincil Mevzuat Grafı, Zamansal Yürürlük ve AYM İptal Sınırları",
        "titleEn": "Primary Statutory Graph, Temporal Validity, and AYM Annulment Boundaries",
        "statutes": ["1921-2026 Temel Mevzuat Korpusu", "AYM İptal Rejimi", "KHK/CBK"],
        "leanModules": ["TrLaw.Schema", "TrLaw.Temporal", "TrLaw.CoreCodes", "TrLaw.Linter", "TrLaw.ParagraphImpact"],
        "keyTheorems": [
            ("TrLaw.Schema", "noCycle_implies_noTwoCycle"),
            ("TrLaw.Temporal", "effective_annulment_monotone"),
            ("TrLaw.Linter", "repeal_orphans_sound"),
            ("TrLaw.ParagraphImpact", "direct_fikra_always_flagged"),
        ],
        "negativeControls": [],
        "dependsOn": [],
    },
    {
        "id": "bp-l1-secondary-faults",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "İkincil Mevzuat Dayanak Denetimi, Metin Okuyucu ve Kesin Kusur Listeleri",
        "titleEn": "Secondary Legislation Enabling Audit, Text Reader, and Exact Fault Lists",
        "statutes": ["Yönetmelik / Tebliğ / Tüzük", "7201 m. 7/a", "2935 OHAL", "5846 Ek m. 8"],
        "leanModules": ["TrLaw.Secondary", "TrLaw.LogicalErrors", "TrLaw.EnhancementsAudit", "TrLaw.TextReader", "TrLaw.ExactFaultLists"],
        "keyTheorems": [
            ("TrLaw.Secondary", "secondary_dayanak_subset_affected"),
            ("TrLaw.LogicalErrors", "bentMissingFromTarget_iff"),
            ("TrLaw.TextReader", "tebligat7201_text_matches_calculator"),
            ("TrLaw.ExactFaultLists", "exact_repealed_list_spotlight_all"),
        ],
        "negativeControls": ["NC11"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l1-subclause",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Bent ve Alt-Bent Çözünürlüklü ProvisionNode Ağacı ve Etki Analizi",
        "titleEn": "Subclause-Resolution ProvisionNode Tree and Impact Analysis",
        "statutes": ["35.025 Kanonik Madde", "136.859 ProvisionNode", "Yönetmelik m. 13 Bent/Alt-Bent"],
        "leanModules": ["TrLaw.SubclauseImpact"],
        "keyTheorems": [
            ("TrLaw.SubclauseImpact", "subclause_partition_complete"),
            ("TrLaw.SubclauseImpact", "different_subbent_never_exact"),
            ("TrLaw.SubclauseImpact", "non_high_confidence_never_missing"),
            ("TrLaw.SubclauseImpact", "repealed_subclause_active_ref_detected"),
        ],
        "negativeControls": ["NC52", "NC53"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l1-bill-preaudit",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Beş Katmanlı TBMM Kanun Teklifi Ön-Denetimi, Teselsül ve Yürürlük Çekirdeği",
        "titleEn": "Five-Layer TBMM Bill Pre-Audit, Renumbering Shift, and Effective-Date Kernel",
        "statutes": ["10 CBK m. 7", "2709 AY m. 153/3-4", "2024-2026 14 Kanun Geriye Dönük Testi"],
        "leanModules": ["TrLaw.BillPreAudit"],
        "keyTheorems": [
            ("TrLaw.BillPreAudit", "teselsul_map_injective"),
            ("TrLaw.BillPreAudit", "cbk10_m7_default_effective_is_publication"),
            ("TrLaw.BillPreAudit", "transitional_coverage_never_viol"),
            ("TrLaw.BillPreAudit", "dayanak_unknown_basis_is_undet"),
            ("TrLaw.BillPreAudit", "enabling_regulations_excludes_ordinary_mentions"),
            ("TrLaw.BillPreAudit", "enabling_regulations_complete"),
            ("TrLaw.BillPreAudit", "enabling_and_ordinary_partition_target_links"),
            ("TrLaw.BillPreAudit", "enabling_impact_preserves_multi_regulation_count"),
        ],
        "negativeControls": ["NC54", "NC55", "NC58", "NC59"],
        "dependsOn": ["bp-l1-subclause", "bp-l1-secondary-faults"],
    },
    {
        "id": "bp-l1-institutions",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Tarihli ve Konu Kapsamlı Mülga Kurum Halefiyeti Sicili ve Denetimi",
        "titleEn": "Dated and Subject-Scoped Obsolete Institution Succession Registry and Audit",
        "statutes": ["2709 AY Geçici m. 21/G", "703 KHK m. 216-218", "7590 m. 27/2-ı (TİB)", "7545 Geçici m. 2"],
        "leanModules": ["TrLaw.InstitutionSuccession"],
        "keyTheorems": [
            ("TrLaw.InstitutionSuccession", "asset_transfer_never_resolves_authority_successor"),
            ("TrLaw.InstitutionSuccession", "multiple_active_transitions_yield_undet"),
            ("TrLaw.InstitutionSuccession", "tib_2026_07_30_resolves_btk"),
            ("TrLaw.InstitutionSuccession", "tib_2026_07_31_resolves_siber_guvenlik"),
        ],
        "negativeControls": ["NC56", "NC57"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l1-temporal-diff",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Lean 4 + Z3/SMT 6 Rejimli Zamansal Kanun Değişikliği Etki Analizi ve Üç-Sonuçlu Tanıklar",
        "titleEn": "Lean 4 + Z3/SMT 6-Regime Temporal Legislative Change Impact Analysis and Triple-Outcome Witnesses",
        "statutes": [
            "5237 TCK m. 7/2 & m. 31",
            "6100 HMK 7589/19-20",
            "5275 7242, 7550 & 7593/7",
            "5510 7438 & 7538",
            "193 GVK m. 23/18",
            "5651 Ek m. 3 & 7590 m. 27/2-ı (TİB)",
        ],
        "leanModules": ["TrLaw.TemporalDiff", "TrLaw.TemporalWitnesses"],
        "keyTheorems": [
            ("TrLaw.TemporalDiff", "classifyTriple_protected_requires_diff"),
            ("TrLaw.TemporalDiff", "classifyTriple_divergent_requires_app_diff"),
            ("TrLaw.TemporalDiff", "shared_boundary_inForce_vs_waitingElapsed_separation"),
            ("TrLaw.TemporalDiff", "waitingElapsed_implies_inForce_same_boundary"),
            ("TrLaw.TemporalDiff", "hmk7589_separated_recordingDate_invariant"),
            ("TrLaw.TemporalDiff", "hmk7589_filingDate_crossing_flips_applicability"),
            ("TrLaw.TemporalDiff", "hmk7589_applicability_and_substantive_strictly_orthogonal"),
            ("TrLaw.TemporalDiff", "hmk7589_separated_combined_matches_temporalDiff"),
            ("TrLaw.TemporalDiff", "hmk7589_separated_composition_sound"),
            ("TrLaw.TemporalDiff", "hmk7589_pre7251_m107_2_separated_consistent"),
            ("TrLaw.TemporalDiff", "hmk7589_filingOnly_priorIslah_irrelevant"),
            ("TrLaw.TemporalDiff", "hmk7589_filingOnly_substantiveFacts_irrelevant"),
            ("TrLaw.TemporalDiff", "hmk7589_m107_2_m109OnlyFields_irrelevant"),
            ("TrLaw.TemporalDiff", "hmk7589_m109_4_m107OnlyFields_irrelevant"),
            ("TrLaw.TemporalDiff", "hmk7589_defendantConsent_irrelevant"),
            ("TrLaw.TemporalDiff", "hmk7589_m109_4_separateRights_priorIslah_irrelevant"),
            ("TrLaw.TemporalWitnesses", "tck31_adult_and_under12_invariant_across_all_versions"),
            ("TrLaw.TemporalWitnesses", "hmk7589_gecici1_10_preserves_all_pre_cutoff_m107"),
            ("TrLaw.TemporalWitnesses", "infaz7593_child_credit_pre_effective_protected"),
            ("TrLaw.TemporalWitnesses", "infaz7593_child_credit_post_effective_excluded"),
            ("TrLaw.TemporalWitnesses", "emeklilik_2024_gecici95_employer_subsidy_invariance"),
            ("TrLaw.TemporalWitnesses", "gvk193_2025_vs_2026_strict_saving_in_min_wage_band"),
            ("TrLaw.TemporalWitnesses", "tib7590_historical_context_invariant_across_cutoff"),
        ],
        "negativeControls": ["NC60", "NC61", "NC66", "NC67"],
        "dependsOn": ["bp-l1-graph-temporal", "bp-l1-institutions"],
    },
    {
        "id": "bp-l1-legislative-patch",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Doğrulanmış Mevzuat Değişiklik Derleyicisi (Çerçeve, Tekil Eşleşme, Teselsül)",
        "titleEn": "Verified Legislative Patch Compiler (Frame Preservation, Unique Match, Ordinal Shift)",
        "statutes": ["Resmi Gazete 50 Değişiklik Kanunu (1.104 Madde)", "10 CBK m. 7", "Teselsül / Kırık Atıf"],
        "leanModules": ["TrLaw.LegislativePatch"],
        "keyTheorems": [
            ("TrLaw.LegislativePatch", "replaceUniqueList_requires_unique_match"),
            ("TrLaw.LegislativePatch", "applyOp_frame_other_articles"),
            ("TrLaw.LegislativePatch", "applyBill_composition_sound"),
            ("TrLaw.LegislativePatch", "detectBrokenCitations_complete_shifted_paragraph"),
        ],
        "negativeControls": ["NC62", "NC63"],
        "dependsOn": ["bp-l1-bill-preaudit"],
    },
    {
        "id": "bp-l1-cohort-characterization",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Gerek-ve-Yeter (↔) Kanun Reformu Kohort Karakterizasyonu (TCK 7593, HMK 7589, EYT 7438)",
        "titleEn": "Complete Necessary-and-Sufficient (iff) Statutory Reform Cohort Characterization (Lean + Z3)",
        "statutes": ["5237 TCK m. 31 / 7593", "6100 HMK m. 107 & 109/4 / 7589", "5510 EYT / 7438 & 506 Geçici m. 81/A"],
        "leanModules": ["TrLaw.CohortCharacterization"],
        "keyTheorems": [
            ("TrLaw.CohortCharacterization", "tck7593_cohort_characterization"),
            ("TrLaw.CohortCharacterization", "hmk7589_filing_cohort_characterization"),
            ("TrLaw.CohortCharacterization", "eyt7438_4a_full_cohort_characterization"),
            ("TrLaw.CohortCharacterization", "eyt7438_gecici81A_unaffected"),
        ],
        "negativeControls": ["NC64"],
        "dependsOn": ["bp-l1-temporal-diff"],
    },
    {
        "id": "bp-l1-claim-bundles",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Çevrimdışı Kanıt-Taşıyan Hukuki İddia Paketleri (Proof-Carrying Claim Bundles)",
        "titleEn": "Offline Proof-Carrying Legal Claim Bundles (Zero-Default Provenance & Kernel Replay)",
        "statutes": ["6 İddia Türü (TCK, HMK, İnfaz, Emeklilik, RG Patch, Kurum Halefiyeti)", "SHA-256 Metin Kökeni"],
        "leanModules": ["TrLaw.ClaimBundle"],
        "keyTheorems": [
            ("TrLaw.ClaimBundle", "verifyProvenance_rejects_empty_anchors"),
            ("TrLaw.ClaimBundle", "verifyProvenance_rejects_bad_sha256"),
            ("TrLaw.ClaimBundle", "verifyClaimCore_accepted_iff"),
            ("TrLaw.ClaimBundle", "verifyClaimCore_missing_premise_never_accepted"),
            ("TrLaw.ClaimBundle", "verifySeparatedClaim_norm_mismatch_rejected"),
            ("TrLaw.ClaimBundle", "verifySeparatedClaim_substantive_mismatch_rejected"),
        ],
        "negativeControls": ["NC65"],
        "dependsOn": ["bp-l1-temporal-diff", "bp-l1-legislative-patch", "bp-l1-institutions"],
    },
    {
        "id": "bp-l1-rule-group-audit",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Bildirimsel Sırasız Kural Grubu Semantiği ve Boşluk / Çatışma / Ölü Kural Denetimi (Lean 4 + Z3)",
        "titleEn": "Declarative Unordered Rule-Group Semantics and Gap / Conflict / Dead-Rule Audit (Lean 4 + Z3)",
        "statutes": ["4857 m. 17 & m. 53", "6098 TBK m. 344 & Geçici m. 1-2", "193 GVK m. 103", "5237 TCK m. 31", "5510/7438 EYT"],
        "leanModules": ["TrLaw.RuleGroupAudit"],
        "keyTheorems": [
            ("TrLaw.RuleGroupAudit", "evalRuleGroup_gap_iff"),
            ("TrLaw.RuleGroupAudit", "beats_resolves_pairwise_conflict"),
            ("TrLaw.RuleGroupAudit", "mutual_beats_causes_priorityCycle"),
            ("TrLaw.RuleGroupAudit", "shadowed_rule_is_dead"),
            ("TrLaw.RuleGroupAudit", "noticeWeeksRuleGroup_exact_eq"),
            ("TrLaw.RuleGroupAudit", "annualLeaveRuleGroup_exact_eq"),
            ("TrLaw.RuleGroupAudit", "tbk344RentCapRuleGroup_exact_eq"),
            ("TrLaw.RuleGroupAudit", "tbk344RentCapRuleGroup_complete_and_conflictFree"),
        ],
        "negativeControls": ["NC71"],
        "dependsOn": ["bp-l1-temporal-diff", "bp-l2-is-4857"],
    },
    {
        "id": "bp-l1-contract-audit",
        "level": "L1",
        "category": "graph_and_audit",
        "titleTr": "Emredici Kanun Hükmü – Sözleşme Ön-Denetim Motoru (Kira, İş, Faiz, KVKK)",
        "titleEn": "Mandatory-Statute vs. Contract Pre-Audit Engine (TBK Lease, 4857 Labor, Interest, KVKK)",
        "statutes": ["6098 TBK m. 88, 120, 342, 344, Geçici m. 1-2, 346, 444-445, 648", "4857 m. 15, 17, 41-43, 53, 71", "6102 TTK m. 8/1", "6698 KVKK m. 3/1-a, 5, 6"],
        "leanModules": ["TrLaw.ContractAudit"],
        "keyTheorems": [
            ("TrLaw.ContractAudit", "lease_invalid_date_or_zero_rent_rejected"),
            ("TrLaw.ContractAudit", "lease_five_year_determination_effective_none"),
            ("TrLaw.ContractAudit", "lease_effective_rent_never_exceeds_statutory_cap"),
            ("TrLaw.ContractAudit", "lease_residential_25pct_cap_enforced_in_window"),
            ("TrLaw.ContractAudit", "lease_tbk346_prohibitions_always_void"),
            ("TrLaw.ContractAudit", "employment_probation_capped_universally"),
            ("TrLaw.ContractAudit", "employment_minor_overtime_always_void"),
            ("TrLaw.ContractAudit", "employment_leave_waiver_always_void"),
            ("TrLaw.ContractAudit", "employment_noncompete_scope_never_shadowed"),
            ("TrLaw.ContractAudit", "interest_noncommercial_tbk88_and_120_enforced"),
            ("TrLaw.ContractAudit", "interest_commercial_ttk8_exempt_from_tbk_caps"),
            ("TrLaw.ContractAudit", "kvkk_defective_consent_clause_flagged_even_with_statutory_basis"),
        ],
        "negativeControls": ["NC70"],
        "dependsOn": ["bp-l1-rule-group-audit", "bp-l2-is-4857"],
    },
    # --- LEVEL 2: 10 Unified Executable Statutory Calculation Engines ---
    {
        "id": "bp-l2-tatiller-2429",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "2429 Ulusal Bayram, Genel Tatil ve Arefe Takvim Çekirdeği",
        "titleEn": "Law No. 2429 Public Holidays, Religious Calendar, and Half-Day Eve Core",
        "statutes": ["2429 m. 1-2", "2020-2035 Dini Bayram Takvimi"],
        "leanModules": ["TrLaw.Codes.Tatiller2429"],
        "keyTheorems": [
            ("TrLaw.Codes.Tatiller2429", "fixed_holiday_is_resmi_tatil"),
            ("TrLaw.Codes.Tatiller2429", "religious_holiday_is_resmi_tatil"),
        ],
        "negativeControls": ["NC01"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l2-iyuk-2577",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "2577 İYUK Dava Süresi, Çalışmaya Ara Verme ve m. 10/11 Akışı",
        "titleEn": "Law No. 2577 IYUK Deadlines, Judicial Recess, and Arts. 10-11 Petition Flow",
        "statutes": ["2577 İYUK m. 7, 8, 10, 11, 61"],
        "leanModules": ["TrLaw.ExecutablePilot"],
        "keyTheorems": [
            ("TrLaw.ExecutablePilot", "iyukM11_preserves_remaining_days"),
            ("TrLaw.ExecutablePilot", "iyukRecess_extends_at_least_7_days"),
        ],
        "negativeControls": [],
        "dependsOn": ["bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l2-hmk-6100",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "6100 HMK Süreleri, Adli Tatil ve 7201 m. 7/a e-Tebligat",
        "titleEn": "Law No. 6100 HMK Deadlines, Judicial Recess, and Law 7201 Art. 7/a e-Service",
        "statutes": ["6100 HMK m. 90-94, 102-104", "7201 m. 7/a"],
        "leanModules": ["TrLaw.Codes.Hmk6100"],
        "keyTheorems": [
            ("TrLaw.Codes.Hmk6100", "rollForward_fixed_on_workday"),
            ("TrLaw.Codes.Hmk6100", "rollForward_is_working_day"),
        ],
        "negativeControls": ["NC02"],
        "dependsOn": ["bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l2-is-4857",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "4857 İş Kanunu İhbar, Yıllık İzin ve 1475 m. 14 Kıdem Tavanı",
        "titleEn": "Law No. 4857 Notice/Leave Floors and Law No. 1475 Art. 14 Severance Cap",
        "statutes": ["4857 m. 17, 41, 53", "1475 m. 14"],
        "leanModules": ["TrLaw.Codes.IsKanunu4857"],
        "keyTheorems": [
            ("TrLaw.Codes.IsKanunu4857", "noticeWeeks_monotone"),
            ("TrLaw.Codes.IsKanunu4857", "noticeWeeks_bounds"),
        ],
        "negativeControls": ["NC07"],
        "dependsOn": [],
    },
    {
        "id": "bp-l2-is-m31",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "4857 İş Kanunu m. 31 Çoklu Hüküm Kalıbı ve İstisna Çekirdeği",
        "titleEn": "Law No. 4857 Art. 31 Multi-Pattern Statutory Carve-Out Core",
        "statutes": ["4857 m. 31/1-4"],
        "leanModules": ["TrLaw.Codes.IsKanunuM31Istisna"],
        "keyTheorems": [
            ("TrLaw.Codes.IsKanunuM31Istisna", "m31_waiting_days_bounds_and_cap"),
            ("TrLaw.Codes.IsKanunuM31Istisna", "m31_calendar_two_month_feb_vs_jul"),
        ],
        "negativeControls": [],
        "dependsOn": ["bp-l2-hmk-6100"],
    },
    {
        "id": "bp-l2-tck-5237",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "5237 TCK Yaş Küçüklüğü (m. 31, 7593/2), Zaman (m. 7/2) ve Zamanaşımı",
        "titleEn": "Law No. 5237 Penal Code Juvenile Caps (Art. 31, Law 7593/2), Art. 7/2, and Limitation",
        "statutes": ["5237 TCK m. 7/2, 31, 35, 39, 49/1, 52/1, 62, 66, 76-345", "7593/2"],
        "leanModules": ["TrLaw.Codes.Tck5237", "TrLaw.Codes.TckPenalties5237"],
        "keyTheorems": [
            ("TrLaw.Codes.Tck5237", "tck62_never_increases"),
            ("TrLaw.Codes.Tck5237", "tck31_under12_immune"),
            ("TrLaw.Codes.TckPenalties5237", "imprisonment_wellFormed_implies_bounds"),
            ("TrLaw.Codes.TckPenalties5237", "imprisonment_inverted_range_rejected"),
            ("TrLaw.Codes.TckPenalties5237", "tck5237_all_imprisonment_wellFormed"),
            ("TrLaw.Codes.TckPenalties5237", "tck5237_imprisonment_exceeding_m49_exact"),
        ],
        "negativeControls": ["NC03", "NC04", "NC12", "NC69"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l2-gvk-193",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "193 GVK m. 103 Artan Oranlı Tarife ve m. 23/18 Asgari Ücret İstisnası",
        "titleEn": "Law No. 193 Income Tax Art. 103 Progressive Tariff and Art. 23/18 Exemption",
        "statutes": ["193 GVK m. 23/18, 103 (2025-2026)"],
        "leanModules": ["TrLaw.Codes.Gvk193"],
        "keyTheorems": [
            ("TrLaw.Codes.Gvk193", "taxBasisPoints_eq_excess"),
            ("TrLaw.Codes.Gvk193", "tax_le_forty_percent"),
        ],
        "negativeControls": ["NC05", "NC06"],
        "dependsOn": [],
    },
    {
        "id": "bp-l2-tmk-4721-miras",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "4721 TMK Zümre Miras Payları, Saklı Pay, Red ve Dört Kademeli Tenkis",
        "titleEn": "Law No. 4721 Civil Code Root-Level Succession, Reserved Shares, and Four-Tier Abatement",
        "statutes": ["4721 TMK m. 495-508, 519, 560-570, 611-613"],
        "leanModules": ["TrLaw.Codes.Tmk4721", "TrLaw.Codes.MirasTenkis4721"],
        "keyTheorems": [
            ("TrLaw.Codes.Tmk4721", "legal_shares_sum_to_one"),
            ("TrLaw.Codes.Tmk4721", "law5650_disposable_monotone"),
            ("TrLaw.Codes.Tmk4721", "law5650_swapped_family_passes_monotonicity_but_fails_exact_check"),
            ("TrLaw.Codes.MirasTenkis4721", "succession_tree_shares_sum_to_one"),
            ("TrLaw.Codes.MirasTenkis4721", "succession_reserved_plus_disposable_eq_one"),
        ],
        "negativeControls": ["NC08", "NC68"],
        "dependsOn": [],
    },
    {
        "id": "bp-l2-infaz-5275",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "5275 İnfaz Kanunu Koşullu Salıverme, Denetimli Serbestlik, İçtima ve Tekerrür",
        "titleEn": "Law No. 5275 Sentence Execution, Conditional Release, Aggregation, and Recidivism",
        "statutes": ["5275 m. 99, 105/A, 106, 107, 108, Geçici m. 6/9/10/11"],
        "leanModules": ["TrLaw.Codes.Infaz5275"],
        "keyTheorems": [
            ("TrLaw.Codes.Infaz5275", "cr_le_imposed_determinate"),
            ("TrLaw.Codes.Infaz5275", "converted_fine_full_sentence_no_cr_no_ds"),
        ],
        "negativeControls": ["NC09"],
        "dependsOn": ["bp-l2-tck-5237"],
    },
    {
        "id": "bp-l2-emeklilik-5510",
        "level": "L2",
        "category": "executable_rules",
        "titleTr": "5510 Sosyal Sigortalar, EYT (7438/1) ve 2829 Son 7 Yıl Emeklilik Matrisi",
        "titleEn": "Law No. 5510 Social Security, EYT Cutoff (Law 7438/1), and Law 2829 Status Matrix",
        "statutes": ["5510 Geçici m. 95", "7438/1", "2829 m. 8", "7538/14"],
        "leanModules": ["TrLaw.Codes.Emeklilik5510"],
        "keyTheorems": [
            ("TrLaw.Codes.Emeklilik5510", "status_strict_majority_wins"),
            ("TrLaw.Codes.Emeklilik5510", "law2829_1261_and_three_way_tie"),
        ],
        "negativeControls": ["NC10"],
        "dependsOn": ["bp-l1-graph-temporal"],
    },
    # --- LEVEL 3: 19 Defeasible Legal Reasoning & Parametric Interpretation Modules ---
    {
        "id": "bp-l3-verdict",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Dört Değerli Karar Tipi (sat/viol/undet/conf), Açık Doku ve Hukuki Köprü",
        "titleEn": "Four-Valued Verdict Kernel (sat/viol/undet/conf), Open Texture, and Legal Bridges",
        "statutes": ["6698 m. 5-6 (7499/33)", "1475 m. 14", "4857 m. 24-25", "5237 m. 31/2"],
        "leanModules": ["TrLaw.Reasoning.Verdict"],
        "keyTheorems": [
            ("TrLaw.Reasoning.Verdict", "and_preserves_wellFormed"),
            ("TrLaw.Reasoning.Verdict", "or_preserves_wellFormed"),
        ],
        "negativeControls": ["NC13"],
        "dependsOn": ["bp-l2-is-4857", "bp-l2-tck-5237"],
    },
    {
        "id": "bp-l3-kvkk-5651",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "KVKK m. 7 × 5651/VUK 256 Hücreli Parametrik Yorum Uzayı",
        "titleEn": "KVKK Art. 7 x Law 5651/VUK 256-Cell Parametric Interpretation Space",
        "statutes": ["6698 KVKK m. 3-13", "Silme Yön.", "5651 m. 5/3, 6/1-b", "213 VUK m. 253"],
        "leanModules": ["TrLaw.Reasoning.Kvkk5651Readings"],
        "keyTheorems": [
            ("TrLaw.Reasoning.Kvkk5651Readings", "vuk_m253_dec31_active_jan1_expired"),
            ("TrLaw.Reasoning.Kvkk5651Readings", "vuk_m253_excludes_app_log"),
            ("TrLaw.Reasoning.Kvkk5651Readings", "kvkkAxisDecisiveCount_zero_iff_invariant"),
            ("TrLaw.Reasoning.Kvkk5651Readings", "kvkkAxisDecisiveCount_eq_two_mul_pairCount"),
            ("TrLaw.Reasoning.Kvkk5651Readings", "kvkk_reference_matrix_axis_decisiveness"),
            ("TrLaw.Reasoning.Kvkk5651Readings", "kvkk_sensitivity_witness_axis_profiles"),
        ],
        "negativeControls": ["NC14", "NC15", "NC16"],
        "dependsOn": ["bp-l3-verdict"],
    },
    {
        "id": "bp-l3-norm-hierarchy",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Anayasal Öncelik, AYM m. 152/153 ve Ceza Zaman Kuralları",
        "titleEn": "Constitutional Hierarchy, AYM Arts. 152-153, and Criminal Temporal Rules",
        "statutes": ["2709 AY m. 11, 90/5, 104/17, 152-153", "5237 TCK m. 7/1-4", "5275 m. 98-101"],
        "leanModules": ["TrLaw.Reasoning.NormHierarchyTemporal"],
        "keyTheorems": [
            ("TrLaw.Reasoning.NormHierarchyTemporal", "aym_m153_5_finalized_civil_non_retroactive"),
            ("TrLaw.Reasoning.NormHierarchyTemporal", "tck_m7_4_temporary_law_retained"),
        ],
        "negativeControls": ["NC17", "NC18", "NC19"],
        "dependsOn": ["bp-l3-verdict", "bp-l1-graph-temporal"],
    },
    {
        "id": "bp-l3-defeasible-deontic",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Aşılabilir Deontik Mantık, Yönlü Hohfeld ve Sonlu Dung Temel Uzantısı",
        "titleEn": "Defeasible Deontic Logic, Directional Hohfeldian Positions, and Dung Grounded Fixpoint",
        "statutes": ["Genel Deontik / Hohfeld / Dung Çekirdeği"],
        "leanModules": ["TrLaw.Reasoning.DefeasibleDeontic"],
        "keyTheorems": [
            ("TrLaw.Reasoning.DefeasibleDeontic", "hohfeld_correlative_involution"),
            ("TrLaw.Reasoning.DefeasibleDeontic", "undercutting_exception_blocks_violation"),
            ("TrLaw.Reasoning.DefeasibleDeontic", "accepted_defeats_uncertain_intermediary_restores_downstream"),
        ],
        "negativeControls": ["NC20", "NC21"],
        "dependsOn": ["bp-l3-verdict"],
    },
    {
        "id": "bp-l3-labor-termination",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "İş Güvencesi, Fesih Usulü, m. 26 Hak Düşümü ve Zorunlu Arabuluculuk",
        "titleEn": "Job Security, Termination Procedure, Art. 26 Forfeiture, and Mandatory Mediation",
        "statutes": ["4857 İşK m. 18-26", "7036 İMK m. 3"],
        "leanModules": ["TrLaw.Reasoning.LaborTerminationDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.LaborTerminationDefeasible", "imk7036_m3_2_wage_claim_requires_non_agreement_minutes_and_attachment"),
            ("TrLaw.Reasoning.LaborTerminationDefeasible", "sensitivity_R4_ultimaRatioRequired"),
        ],
        "negativeControls": ["NC22", "NC23"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100", "bp-l2-is-4857"],
    },
    {
        "id": "bp-l3-contracts-obligations",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Sözleşme Hükümsüzlüğü, GİK, Tüketici Haksız Şartı, Gabin ve Uyarlama",
        "titleEn": "Contract Nullity, Standard Terms (GIK), Consumer Unfair Terms, Exploitation, and Hardship",
        "statutes": ["6098 TBK m. 20-28, 92-93, 115, 138", "6502 TKHK m. 5", "6102 TTK m. 18/2"],
        "leanModules": ["TrLaw.Reasoning.ContractsObligationsDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ContractsObligationsDefeasible", "evalContractClause_never_conf"),
            ("TrLaw.Reasoning.ContractsObligationsDefeasible", "tkhk_m5_3_consumer_unknown_negotiation_unfair_term_viol"),
        ],
        "negativeControls": ["NC24", "NC25"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-admin-judicial-review",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "İdari Yargı İlk İnceleme Sırası, Yerindelik Yasağı ve Yürütmenin Durdurulması",
        "titleEn": "Administrative Review Preliminary Order, Expediency Bar, and Stay of Execution",
        "statutes": ["2577 İYUK m. 2, 11-15, 27", "2709 AY m. 125/4-6"],
        "leanModules": ["TrLaw.Reasoning.AdminJudicialReviewDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.AdminJudicialReviewDefeasible", "m14_3_a_civil_jurisdiction_precedes_all_later_gates"),
            ("TrLaw.Reasoning.AdminJudicialReviewDefeasible", "iyuk_m2_1_a_hard_defect_dominates_unknown_maksat"),
        ],
        "negativeControls": ["NC26", "NC27"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-iyuk-2577"],
    },
    {
        "id": "bp-l3-human-rights",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Temel Haklar, AY m. 15 Çekirdek Alan ve AYM Bireysel Başvuru",
        "titleEn": "Fundamental Rights, Art. 15 Core Zone, Art. 90/5 Primacy, and AYM Individual Application",
        "statutes": ["2709 AY m. 15, 90/5, 148", "6216 m. 45-51", "CMK m. 311", "HMK m. 377 (AYM K.2022/79)"],
        "leanModules": ["TrLaw.Reasoning.HumanRightsIndividualAppDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.HumanRightsIndividualAppDefeasible", "aym_public_legal_entity_always_barred"),
            ("TrLaw.Reasoning.HumanRightsIndividualAppDefeasible", "holiday_guarded_deadline_never_false_viol_out_of_range"),
        ],
        "negativeControls": ["NC28", "NC29"],
        "dependsOn": ["bp-l3-verdict", "bp-l3-norm-hierarchy", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-statutory-gaps",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Kanun Boşluğu, Ceza/Vergi/Kabahat Kanuniliği ve İçtihat Bağlayıcılığı",
        "titleEn": "Statutory Gaps, Criminal/Tax/Misdemeanor Legality, and Precedent Bindingness",
        "statutes": ["4721 TMK m. 1-4", "6102 TTK m. 1/2", "5237 TCK m. 2", "5326 m. 4", "2797 m. 45/5", "2575 m. 40/4"],
        "leanModules": ["TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible", "tmk_m1_qualified_silence_reject_claim_is_sat"),
            ("TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible", "combined_pipeline_simultaneous_compliance_conf_independent_of_comp_same_issue"),
        ],
        "negativeControls": ["NC30", "NC31"],
        "dependsOn": ["bp-l3-verdict"],
    },
    {
        "id": "bp-l3-commercial-tax",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Ticari Bildirim, Defter Saklama, Genel Kurul Nisapları, Deniz Ticareti ve VUK/KDV",
        "titleEn": "Commercial Notice, Book Retention, Joint-Stock Quorums, Maritime Liability, and VUK/KDV",
        "statutes": ["6102 TTK m. 18/3, 82, 418-447, 1186-1188", "6362 SPKn m. 29/6", "213 VUK m. 114, 253, 344", "3065 KDV m. 28-29"],
        "leanModules": ["TrLaw.Reasoning.CommercialCorporateTaxDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.CommercialCorporateTaxDefeasible", "ga_spkn_m29_6_significant_tx_no_meeting_quorum_two_thirds_sat"),
            ("TrLaw.Reasoning.CommercialCorporateTaxDefeasible", "m12_kdv_m29_3_vat_deduction_regressions"),
        ],
        "negativeControls": ["NC32", "NC33"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-consumer-lease-ip",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Tüketici Cayma/Ayıp, Kira Artış Tavanı, Zamanaşımı ve FSEK Telif İstisnaları",
        "titleEn": "Consumer Withdrawal/Defect, Lease CPI Cap, Prescription/Joint Debtors, and Copyright Carve-Outs",
        "statutes": ["6502 TKHK m. 8-12, 48", "6098 TBK m. 72, 151-166, 344", "5846 FSEK m. 27, 31, 35, 38"],
        "leanModules": ["TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible", "tbk_m344_2_unagreed_unknown_equity_stays_undet"),
            ("TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible", "sensitivity_fsekM38ThirdPartyPersonalCopyAllowed"),
        ],
        "negativeControls": ["NC34", "NC35"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-execution-enforcement",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "İcra Şikayeti, Ödeme Emrine İtiraz, İptal/Kaldırma, Menfi Tespit ve Haczedilmezlik",
        "titleEn": "Enforcement Complaints, Payment-Order Objections, Cancellation/Removal, and Homestead Exemptions",
        "statutes": ["2004 İİK m. 16, 19 (7499/1), 62, 65-72, 82-83/a"],
        "leanModules": ["TrLaw.Reasoning.ExecutionEnforcementDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ExecutionEnforcementDefeasible", "m65_2_all_mandatory_elements_yes_timely_sat"),
            ("TrLaw.Reasoning.ExecutionEnforcementDefeasible", "m68_1_statutorily_qualified_official_doc_sat_without_separate_debt_ack"),
        ],
        "negativeControls": ["NC36", "NC37"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-civil-procedure",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "HMK Dava Şartları, Kesin Hüküm, İstinaf/Temyiz (7589/25), Tedbir ve Tahkim İptali",
        "titleEn": "HMK Action Conditions, Res Judicata, Appeals (Law 7589/25), Injunctions, and Arbitral Annulment",
        "statutes": ["6100 HMK m. 114-115, 303, 341-366, 394-397, 439", "4686 MTK m. 15/A", "6325 m. 18/A"],
        "leanModules": ["TrLaw.Reasoning.CivilProcedureRemediesDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.CivilProcedureRemediesDefeasible", "jurisdiction_evaluated_before_res_judicata_and_lis_pendens"),
            ("TrLaw.Reasoning.CivilProcedureRemediesDefeasible", "temyiz_m362_3_law7589_blocked_when_delta_le_or_costs_only"),
        ],
        "negativeControls": ["NC38", "NC39"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100"],
    },
    {
        "id": "bp-l3-concordat-stay",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Konkordato Mühleti, Takip Yasağı, Rehin Sınırı, Tasarruf İzni ve Kefil Başvurusu",
        "titleEn": "Concordat Moratorium, Enforcement Stay, Pledge Boundaries, and Surety Recourse",
        "statutes": ["2004 İİK m. 206, 288-297 (AYM K.2024/97), 308/c", "6098 TBK m. 585-586"],
        "leanModules": ["TrLaw.Reasoning.ConcordatStayDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ConcordatStayDefeasible", "m295_temporary_definitive_equivalence"),
            ("TrLaw.Reasoning.ConcordatStayDefeasible", "tbk_m585_no_moratorium_unknown_facts_undet"),
        ],
        "negativeControls": ["NC40", "NC41"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-partial-claim",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Kısmi Dava (7589/19-20), Belirsiz Alacak ve Bozma Sonrası Islah",
        "titleEn": "Partial Actions (Law 7589/19-20), Unquantified Claims, and Post-Remand Islah",
        "statutes": ["6100 HMK m. 107, 109 (7589/19-20), 176-177, 448", "7589 Geçici m. 1/10"],
        "leanModules": ["TrLaw.Reasoning.PartialClaimAmendmentDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.PartialClaimAmendmentDefeasible", "budgetMode_iff_independent"),
            ("TrLaw.Reasoning.PartialClaimAmendmentDefeasible", "islah_unknown_increases_claim_amount_never_sat"),
        ],
        "negativeControls": ["NC42", "NC43"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100"],
    },
    {
        "id": "bp-l3-fraudulent-conveyance",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Tasarrufun İptali Davası, 7571/2 m. 278 Sınırları, m. 283 ve 5 Yıl Hak Düşümü",
        "titleEn": "Fraudulent Conveyance Actions, Law 7571/2 Art. 278 Bounds, Art. 283, and 5-Year Forfeiture",
        "statutes": ["2004 İİK m. 277, 278 (7571/2), 279, 280, 283, 284"],
        "leanModules": ["TrLaw.Reasoning.FraudulentConveyanceDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.FraudulentConveyanceDefeasible", "m279_1_1_prior_security_undertaking_exempt_viol"),
            ("TrLaw.Reasoning.FraudulentConveyanceDefeasible", "overall_missing_standing_always_viol"),
        ],
        "negativeControls": ["NC44", "NC45"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-surety-aval",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Kefalet Nitelikli Şekli, Eş Rızası İstisnaları, Kişisel Güvence ve Aval Ayrımı",
        "titleEn": "Surety Formalities, Spousal-Consent Carve-Outs, Personal Guarantees, and Aval Separation",
        "statutes": ["6098 TBK m. 582-585, 590/1, 603", "6102 TTK m. 700-702", "Yargıtay İBBGK 2018/5"],
        "leanModules": ["TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible", "m584_3_definite_exemption_sat_even_when_marital_status_unknown"),
            ("TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible", "ttk_m701_3_b6_bill_drawee_bare_face_signature_never_sat"),
        ],
        "negativeControls": ["NC46", "NC47"],
        "dependsOn": ["bp-l3-verdict", "bp-l3-statutory-gaps"],
    },
    {
        "id": "bp-l3-provisional-attachment",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "İhtiyati Haciz Koşulları, Vadesi Gelmemiş Alacak ve 10/7 Gün Tamamlayıcı Düşüm",
        "titleEn": "Provisional Attachment Eligibility, Unmatured Acceleration, and 10/7-Day Lapse Gates",
        "statutes": ["2004 İİK m. 19, 257, 258/1, 261, 264, 265"],
        "leanModules": ["TrLaw.Reasoning.ProvisionalAttachmentDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ProvisionalAttachmentDefeasible", "m264_2_objection_response_lapse_voids_lifecycle"),
            ("TrLaw.Reasoning.ProvisionalAttachmentDefeasible", "m265_5_istinaf_admissibility_vs_stay_regression"),
        ],
        "negativeControls": ["NC48", "NC49"],
        "dependsOn": ["bp-l3-verdict", "bp-l2-hmk-6100", "bp-l2-tatiller-2429"],
    },
    {
        "id": "bp-l3-foreign-judgment",
        "level": "L3",
        "category": "reasoning",
        "titleTr": "Yabancı Mahkeme Kararlarının Tanınması/Tenfizi, m. 58 İstisnası ve m. 59 Etki Anı",
        "titleEn": "Foreign Judgment Recognition/Enforcement, Art. 58 Reciprocity Carve-Out, and Art. 59 Retroactivity",
        "statutes": ["5718 MÖHUK m. 50, 54-56, 58-59", "5490 m. 27/A-3", "Yargıtay İBBGK 2012/1"],
        "leanModules": ["TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible"],
        "keyTheorems": [
            ("TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible", "mohuk_m50_civil_judgment_final_eligible"),
            ("TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible", "mohuk_m54_1_c_unknown_public_order_never_sat"),
        ],
        "negativeControls": ["NC50", "NC51"],
        "dependsOn": ["bp-l3-verdict", "bp-l3-statutory-gaps"],
    },
]


def build_and_verify() -> tuple[dict[str, Any], list[str]]:
    errors: list[str] = []

    axiom_path = OUT_DIR / "axiom_audit.json"
    nc_path = OUT_DIR / "negative_controls.json"
    anchors_path = OUT_DIR / "statute_anchors.json"
    reasoning_path = OUT_DIR / "reasoning.json"

    for p in (axiom_path, nc_path, anchors_path, reasoning_path):
        if not p.exists():
            errors.append(f"Missing required artifact: {p}")
    if errors:
        return {}, errors

    axiom = json.loads(axiom_path.read_text(encoding="utf-8"))
    nc_data = json.loads(nc_path.read_text(encoding="utf-8"))
    anchors = json.loads(anchors_path.read_text(encoding="utf-8"))
    reasoning = json.loads(reasoning_path.read_text(encoding="utf-8"))

    if axiom.get("sorryCount", 1) != 0 or axiom.get("nativeDecideCount", 1) != 0 or axiom.get("customAxiomCount", 1) != 0:
        errors.append("axiom_audit.json reports non-zero sorry, native_decide, or custom axiom count.")
    if axiom.get("axiomCleanTheorems") != axiom.get("totalPublicTheorems"):
        errors.append("axiom_audit.json reports non-clean theorems.")

    mod_map = {m["module"]: m for m in axiom.get("modules", [])}
    nc_map = {c["id"]: c for c in nc_data.get("cases", [])}
    anchors_by_mod: dict[str, list[str]] = {}
    for a in anchors.get("anchors", []):
        anchors_by_mod.setdefault(a["leanModule"], []).append(a["id"])
    reading_sizes = {
        m["moduleId"]: m.get("readingSpaceSize", 1)
        for m in reasoning.get("expandedReasoningModules", [])
    }
    reading_sizes["TrLaw.Reasoning.Kvkk5651Readings"] = reasoning.get("dimensions", {}).get("readings", 16)

    seen_modules: set[str] = set()
    seen_ncs: set[str] = set()
    node_ids = {n["id"] for n in BLUEPRINT_NODES}
    theorem_cache: dict[str, set[str]] = {}

    all_key_pairs = [(mod, thm) for node in BLUEPRINT_NODES for mod, thm in node["keyTheorems"]]
    compiled_sigs = query_compiled_key_theorem_types(all_key_pairs)

    enriched_nodes: list[dict[str, Any]] = []
    verified_key_theorems = 0

    for node in BLUEPRINT_NODES:
        for dep in node["dependsOn"]:
            if dep not in node_ids:
                errors.append(f"Blueprint node {node['id']} depends on unknown node {dep}")

        t_total = 0
        t_univ = 0
        t_fin = 0
        t_dec = 0
        t_ex = 0
        node_anchors: list[str] = []

        for mod in node["leanModules"]:
            if mod not in mod_map:
                errors.append(f"Blueprint module {mod} not found in axiom_audit.json")
                continue
            seen_modules.add(mod)
            m = mod_map[mod]
            t_total += m["theoremCount"]
            t_univ += m["universalCount"]
            t_fin += m["finiteExhaustiveCount"]
            t_dec += m["concreteDecideCount"]
            t_ex += m["exampleCount"]
            node_anchors.extend(anchors_by_mod.get(mod, []))

        key_thm_entries: list[dict[str, str]] = []
        for mod, thm in node["keyTheorems"]:
            if mod not in theorem_cache:
                theorem_cache[mod] = extract_public_theorems(mod)
            in_source = thm in theorem_cache[mod]
            compiled = compiled_sigs.get((mod, thm))
            if not in_source:
                errors.append(f"Blueprint keyTheorem not found in source {mod}: {thm}")
            if compiled is None:
                errors.append(f"Blueprint keyTheorem not found as unique public compiled theorem in {mod}: {thm}")
            if in_source and compiled is not None:
                verified_key_theorems += 1
            entry: dict[str, str] = {"module": mod, "theorem": thm}
            if compiled is not None:
                entry["fullName"] = compiled[0]
                entry["typeSha256"] = compiled[1]
            key_thm_entries.append(entry)

        for nc_id in node["negativeControls"]:
            if nc_id not in nc_map:
                errors.append(f"Blueprint NC {nc_id} not found in negative_controls.json")
            elif not nc_map[nc_id].get("kernelRejected"):
                errors.append(f"Blueprint NC {nc_id} was NOT kernel-rejected")
            seen_ncs.add(nc_id)

        r_size = None
        for mod in node["leanModules"]:
            if mod in reading_sizes:
                r_size = reading_sizes[mod]

        enriched_nodes.append(
            {
                "id": node["id"],
                "level": node["level"],
                "category": node["category"],
                "titleTr": node["titleTr"],
                "titleEn": node["titleEn"],
                "statutes": node["statutes"],
                "leanModules": node["leanModules"],
                "theoremCount": t_total,
                "universalCount": t_univ,
                "finiteExhaustiveCount": t_fin,
                "concreteDecideCount": t_dec,
                "exampleCount": t_ex,
                "readingSpaceSize": r_size,
                "keyTheorems": key_thm_entries,
                "negativeControls": node["negativeControls"],
                "statuteAnchorCount": len(node_anchors),
                "dependsOn": node["dependsOn"],
                "status": "proved",
                "axiomClean": True,
            }
        )

    # Check 100% coverage of all theorem-bearing modules in axiom_audit.json
    unmapped_mods = sorted(set(mod_map.keys()) - seen_modules)
    if unmapped_mods:
        errors.append(f"Unmapped theorem-bearing modules in axiom_audit.json: {unmapped_mods}")

    # Check 100% coverage of all negative controls
    unmapped_ncs = sorted(set(nc_map.keys()) - seen_ncs)
    if unmapped_ncs:
        errors.append(f"Unmapped negative controls in negative_controls.json: {unmapped_ncs}")

    level_counts = {
        lvl: {
            "nodes": sum(1 for n in enriched_nodes if n["level"] == lvl),
            "modules": sum(len(n["leanModules"]) for n in enriched_nodes if n["level"] == lvl),
            "theorems": sum(n["theoremCount"] for n in enriched_nodes if n["level"] == lvl),
            "negativeControls": sum(len(n["negativeControls"]) for n in enriched_nodes if n["level"] == lvl),
        }
        for lvl in ("L1", "L2", "L3")
    }

    payload: dict[str, Any] = {
        "generatedDate": date.today().isoformat(),
        "leanVersion": axiom.get("leanVersion", "4.36.0"),
        "mathlibFree": True,
        "summary": {
            "totalNodes": len(enriched_nodes),
            "provedNodes": sum(1 for n in enriched_nodes if n["status"] == "proved"),
            "totalLeanModulesMapped": len(seen_modules),
            "moduleCoveragePercent": 100.0 if not unmapped_mods else 0.0,
            "totalPublicTheorems": axiom["totalPublicTheorems"],
            "axiomCleanTheorems": axiom["axiomCleanTheorems"],
            "verifiedKeyTheorems": verified_key_theorems,
            "totalNegativeControlsMapped": len(seen_ncs),
            "negativeControlCoveragePercent": 100.0 if not unmapped_ncs else 0.0,
            "totalStatuteAnchors": anchors["totalAnchors"],
            "historicalFirstPrintVerified": anchors.get("historicalFirstPrint", {}).get("verifiedCount", 0),
            "byLevel": level_counts,
        },
        "nodes": enriched_nodes,
    }
    return payload, errors


def strip_volatile(obj: dict[str, Any]) -> dict[str, Any]:
    out = dict(obj)
    out.pop("generatedDate", None)
    return out


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="Verify blueprint against committed JSON without rewriting.")
    args = parser.parse_args()

    payload, errors = build_and_verify()
    if errors:
        print("FAILED blueprint verification:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    out_path = OUT_DIR / "blueprint.json"
    if args.check:
        if not out_path.exists():
            print(f"ERROR: Missing committed blueprint {out_path}", file=sys.stderr)
            return 1
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        if strip_volatile(committed) != strip_volatile(payload):
            print(
                f"DRIFT: {out_path} is out of sync with Lean sources/audits. Re-run build_blueprint.py.",
                file=sys.stderr,
            )
            return 1
    else:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    s = payload["summary"]
    print(
        f"✓ Blueprint doğrulaması geçti: {s['provedNodes']}/{s['totalNodes']} düğüm, "
        f"{s['totalLeanModulesMapped']} Lean modülü (%100 kapsam), "
        f"{s['axiomCleanTheorems']}/{s['totalPublicTheorems']} temiz teorem, "
        f"{s['verifiedKeyTheorems']} kilit teorem bağlantısı, "
        f"{s['totalNegativeControlsMapped']}/{s['totalNegativeControlsMapped']} negatif kontrol."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

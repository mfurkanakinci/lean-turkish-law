/-
  TrLaw/ClaimBundle.lean
  Cevrimdisi Kanit-Tasiyan Hukuki Iddia Paketi (Offline Proof-Carrying Claim Bundle)
  Cekirdegi ve `lake exe trlaw verify-bundle --stdin` Dogrulayicisi.

  Her iddia paketi su zorunlu kanit zincirini tasir:
    - `bundleId` ve `claimKind` (6 desteklenen TrLaw iddia turu)
    - `ruleModule`, `ruleTheorem`, `transitionOrCounterRule`
    - `anchors`: en az bir dogrulanmis kaynak metin kaydi (kaynak kimligi, surumu,
      64 haneli kucuk harf SHA-256 ozeti, madde/fikra konumu, bos olmayan
      birebir metin alintisi ve 64 haneli alinti SHA-256 ozeti)
    - `premises`: cekirdek degerlendiricisine gonderilen acik olgular
    - `assertedVerdict`: iddia edilen sonuc (yalniz cekirdegin turettigi
      sonucla birebir uyusuyorsa kabul edilir)

  Onemli sinir notu (`WHAT_LEAN_PROVES.md`):
    Birebir metin alintisinin (`verbatimSpan` + `spanSha256`) varligi, metinsel
    kokenin (textual provenance) kanitidir; o metnin ilgili hukuki iddiayi
    anlamsal olarak desteklediginin ispati degildir.

  Evrensel teoremler (sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom):
    1. `isHex64_implies_length_64`
    2. `verifyProvenance_rejects_empty_anchors`
    3. `verifyProvenance_rejects_bad_sha256`
    4. `verifyProvenance_rejects_empty_span`
    5. `verifyClaimCore_accepted_iff`
    6. `verifyClaimCore_missing_premise_never_accepted`
    7. `verifyClaimCore_contradicted_rejected`
-/

import Lean.Data.Json
import TrLaw.TemporalDiff
import TrLaw.LegislativePatch
import TrLaw.InstitutionSuccession

namespace TrLaw.ClaimBundle

open Lean
open TrLaw.Iyuk
open TrLaw.Reasoning.Verdict
open TrLaw.TemporalDiff
open TrLaw.LegislativePatch
open TrLaw.InstitutionSuccession

/-! ### 1. Koken ve Kanit Paketi Yapilari -/

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

structure SourceAnchor where
  sourceId      : String
  sourceVersion : String
  sourceSha256  : String
  provisionRef  : String
  verbatimSpan  : String
  spanSha256    : String
  deriving DecidableEq, Repr

structure BundleProvenance where
  bundleId                : String
  claimKind               : String
  ruleModule              : String
  ruleTheorem             : String
  transitionOrCounterRule : String
  anchors                 : List SourceAnchor
  deriving DecidableEq, Repr

inductive BundleError where
  | emptyBundleId
  | emptyRuleReference
  | unregisteredRuleReference (claimKind ruleModule ruleTheorem : String)
  | emptyTransitionOrCounterRule
  | missingSourceAnchors
  | invalidSourceAnchor (index : Nat) (reason : String)
  | missingOrInvalidPremises (detail : String)
  | verdictContradicted (derived asserted : String)
  | separatedAssessmentContradicted (field derived asserted : String)
  deriving DecidableEq, Repr

def BundleError.code : BundleError → String
  | .emptyBundleId                     => "empty_bundle_id"
  | .emptyRuleReference                => "empty_rule_reference"
  | .unregisteredRuleReference ..      => "unregistered_rule_reference"
  | .emptyTransitionOrCounterRule      => "empty_transition_or_counter_rule"
  | .missingSourceAnchors              => "missing_source_anchors"
  | .invalidSourceAnchor ..            => "invalid_source_anchor"
  | .missingOrInvalidPremises ..       => "missing_or_invalid_premises"
  | .verdictContradicted ..            => "verdict_contradicted"
  | .separatedAssessmentContradicted .. => "separated_assessment_contradicted"

def BundleError.message : BundleError → String
  | .emptyBundleId                => "bundleId must be non-empty"
  | .emptyRuleReference           => "ruleModule and ruleTheorem must be non-empty"
  | .unregisteredRuleReference k m t => s!"rule reference ({m}, {t}) is not registered for claimKind '{k}'"
  | .emptyTransitionOrCounterRule => "transitionOrCounterRule must be non-empty"
  | .missingSourceAnchors         => "anchors list must contain at least one verified source anchor"
  | .invalidSourceAnchor i r      => s!"anchors[{i}]: {r}"
  | .missingOrInvalidPremises d   => s!"premises rejected fail-closed: {d}"
  | .verdictContradicted d a      => s!"asserted verdict '{a}' contradicted by kernel derivation '{d}'"
  | .separatedAssessmentContradicted f d a =>
      s!"asserted {f} '{a}' contradicted by kernel derivation '{d}'"

/-- Kernel-reducible whitespace predicate covering ASCII and Unicode whitespace/invisible separators
    (including NBSP U+00A0, U+1680, U+2000..U+200B, U+2028..U+202F, U+205F, U+3000, U+FEFF). -/
def isWhitespaceChar (c : Char) : Bool :=
  let v := c.val
  v == 0x09 || v == 0x0A || v == 0x0B || v == 0x0C || v == 0x0D || v == 0x20 ||
  v == 0x85 || v == 0xA0 || v == 0x1680 ||
  (0x2000 ≤ v && v ≤ 0x200B) || v == 0x2028 || v == 0x2029 || v == 0x202F ||
  v == 0x205F || v == 0x3000 || v == 0xFEFF

def isBlank (s : String) : Bool :=
  s.toList.all isWhitespaceChar

/-- Authoritative allowlist of `(claimKind, ruleModule, ruleTheorem)` triples verified in this
    repository. Prevents fabricated module/theorem citations from passing `verify-bundle`. -/
def registeredRuleRefs : List (String × String × String) := [
  ("tck_temporal_diff", "TrLaw.CohortCharacterization", "tck7593_cohort_characterization"),
  ("tck_temporal_diff", "TrLaw.TemporalWitnesses", "tck31_adult_and_under12_invariant_across_all_versions"),
  ("tck_temporal_diff", "TrLaw.TemporalDiff", "classifyTriple_protected_requires_diff"),
  ("hmk_temporal_diff", "TrLaw.CohortCharacterization", "hmk7589_filing_cohort_characterization"),
  ("hmk_temporal_diff", "TrLaw.TemporalWitnesses", "hmk7589_gecici1_10_preserves_all_pre_cutoff_m107"),
  ("hmk_temporal_diff", "TrLaw.TemporalDiff", "classifyTriple_protected_requires_diff"),
  ("hmk_temporal_diff", "TrLaw.TemporalDiff", "hmk7589_separated_recordingDate_invariant"),
  ("hmk_temporal_diff", "TrLaw.TemporalDiff", "hmk7589_applicability_and_substantive_strictly_orthogonal"),
  ("hmk_temporal_diff", "TrLaw.TemporalDiff", "hmk7589_separated_composition_sound"),
  ("infaz_temporal_diff", "TrLaw.TemporalDiff", "classifyTriple_protected_requires_diff"),
  ("infaz_temporal_diff", "TrLaw.TemporalWitnesses", "witness_infaz_05_law7550_floor_transitional_protected"),
  ("emeklilik_temporal_diff", "TrLaw.CohortCharacterization", "eyt7438_4a_full_cohort_characterization"),
  ("emeklilik_temporal_diff", "TrLaw.CohortCharacterization", "eyt7438_gecici81A_unaffected"),
  ("emeklilik_temporal_diff", "TrLaw.TemporalWitnesses", "emeklilik_2024_gecici95_employer_subsidy_invariance"),
  ("legislative_patch", "TrLaw.LegislativePatch", "applyBill_frame_untouched_articles"),
  ("legislative_patch", "TrLaw.LegislativePatch", "applyBill_composition_sound"),
  ("legislative_patch", "TrLaw.LegislativePatch", "applyBill_provenance_exact"),
  ("institution_succession", "TrLaw.InstitutionSuccession", "tib_2026_07_30_resolves_btk"),
  ("institution_succession", "TrLaw.InstitutionSuccession", "tib_2026_07_31_resolves_siber_guvenlik"),
  ("institution_succession", "TrLaw.InstitutionSuccession", "asset_transfer_never_resolves_authority_successor")
]

def isRegisteredRuleRef (claimKind ruleModule ruleTheorem : String) : Bool :=
  registeredRuleRefs.any fun (k, m, t) => k == claimKind && m == ruleModule && t == ruleTheorem

/-- Authoritative pinned source metadata ledger `(sourceId, sourceVersion, sourceSha256)`
    mirroring `formalisation.json`. Rejects unknown source IDs, tampered versions, and
    mismatched source SHA-256 digests directly inside the Lean 4 kernel even when
    `lake exe trlaw verify-bundle --stdin` is invoked standalone. -/
def pinnedSourceLedger : List (String × String × String) := [
  ("statutory_excerpts_fsek31",
   "FSEK-31 Official Gazette Excerpts (2026-12-13)",
   "d69da6c8f926cf8721e3207dc7094a904c77c9f480ed9adf3042fd2c627b5b68"),
  ("legislative_patch_50_rg_laws",
   "50-Law Official Gazette Benchmark (schema 1.0.0)",
   "7db5311d8ed9dcb8f5f2e7f6410d056c91f64c8f0b202043ff72549f90a69d7a")
]

def isPinnedSourceAnchor (sourceId sourceVersion sourceSha256 : String) : Bool :=
  pinnedSourceLedger.any fun (sid, sver, ssha) =>
    sid == sourceId && sver == sourceVersion && ssha == sourceSha256

def validateSourceAnchor (a : SourceAnchor) : Option String :=
  if isBlank a.sourceId then some "empty_source_id"
  else if isBlank a.sourceVersion then some "empty_source_version"
  else if !isHex64 a.sourceSha256 then some "invalid_source_sha256_expected_64_lower_hex"
  else if !isPinnedSourceAnchor a.sourceId a.sourceVersion a.sourceSha256 then
    some "unpinned_or_mismatched_source_metadata"
  else if isBlank a.provisionRef then some "empty_provision_ref"
  else if isBlank a.verbatimSpan then some "empty_verbatim_span"
  else if !isHex64 a.spanSha256 then some "invalid_span_sha256_expected_64_lower_hex"
  else none

private def validateAnchorsAux (idx : Nat) : List SourceAnchor → Except BundleError Unit
  | [] => .ok ()
  | a :: rest =>
    match validateSourceAnchor a with
    | some reason => .error (.invalidSourceAnchor idx reason)
    | none => validateAnchorsAux (idx + 1) rest

def verifyProvenance (p : BundleProvenance) : Except BundleError Unit :=
  if isBlank p.bundleId then .error .emptyBundleId
  else if isBlank p.ruleModule || isBlank p.ruleTheorem then
    .error .emptyRuleReference
  else if !isRegisteredRuleRef p.claimKind p.ruleModule p.ruleTheorem then
    .error (.unregisteredRuleReference p.claimKind p.ruleModule p.ruleTheorem)
  else if isBlank p.transitionOrCounterRule then
    .error .emptyTransitionOrCounterRule
  else if p.anchors.isEmpty then
    .error .missingSourceAnchors
  else
    validateAnchorsAux 0 p.anchors

def verifyClaimCore
    (prov : BundleProvenance)
    (derivedVerdict : Option String)
    (assertedVerdict : String) : Except BundleError String :=
  match verifyProvenance prov with
  | .error e => .error e
  | .ok () =>
    match derivedVerdict with
    | none => .error (.missingOrInvalidPremises "kernel_did_not_produce_definite_verdict")
    | some d =>
      if d == assertedVerdict then .ok d
      else .error (.verdictContradicted d assertedVerdict)

/-- Norm uygulanabilirligi (`normApplicability`) ve maddi kosul saglanmasi
    (`substantiveSatisfaction`) bilesenlerinin ayrik teyit cifti. -/
structure SeparatedVerdictPair where
  normApplicability       : String
  substantiveSatisfaction : String
  deriving DecidableEq, Repr

/-- Opsiyonel olarak iddia edilen norm uygulanabilirligi ve/veya maddi kosul bilesenlerini
    cekirdegin ayrik ciktisina karsi fail-closed dogrular. -/
def verifySeparatedClaim
    (derived : Option SeparatedVerdictPair)
    (assertedNorm : Option String)
    (assertedSubst : Option String) : Except BundleError Unit :=
  match assertedNorm, assertedSubst with
  | none, none => .ok ()
  | _, _ =>
    match derived with
    | none => .error (.missingOrInvalidPremises "separated_assessment_unavailable_for_claim_kind")
    | some d =>
      match assertedNorm with
      | some an =>
        if an != d.normApplicability then
          .error (.separatedAssessmentContradicted "normApplicability" d.normApplicability an)
        else
          match assertedSubst with
          | some asub =>
            if asub != d.substantiveSatisfaction then
              .error (.separatedAssessmentContradicted "substantiveSatisfaction" d.substantiveSatisfaction asub)
            else .ok ()
          | none => .ok ()
      | none =>
        match assertedSubst with
        | some asub =>
          if asub != d.substantiveSatisfaction then
            .error (.separatedAssessmentContradicted "substantiveSatisfaction" d.substantiveSatisfaction asub)
          else .ok ()
        | none => .ok ()

/-! ### 2. Evrensel Lean 4 Teoremleri (Sifir `sorry`, Sifir `native_decide`, Sifir Ozel Aksiyom) -/

theorem isHex64_implies_length_64 (s : String) (h : isHex64 s = true) :
    s.length = 64 := by
  unfold isHex64 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem verifyProvenance_rejects_unregistered_rule (p : BundleProvenance)
    (hUnreg : isRegisteredRuleRef p.claimKind p.ruleModule p.ruleTheorem = false) :
    ∃ e, verifyProvenance p = .error e := by
  unfold verifyProvenance
  by_cases h1 : isBlank p.bundleId = true
  · exact ⟨.emptyBundleId, by simp [h1]⟩
  · by_cases h2 : (isBlank p.ruleModule || isBlank p.ruleTheorem) = true
    · exact ⟨.emptyRuleReference, by simp [h1, h2]⟩
    · exact ⟨.unregisteredRuleReference p.claimKind p.ruleModule p.ruleTheorem, by simp [h1, h2, hUnreg]⟩

theorem verifyProvenance_rejects_unpinned_source (p : BundleProvenance)
    (a : SourceAnchor) (rest : List SourceAnchor)
    (hA : p.anchors = a :: rest)
    (hUnpinned : isPinnedSourceAnchor a.sourceId a.sourceVersion a.sourceSha256 = false) :
    ∃ e, verifyProvenance p = .error e := by
  unfold verifyProvenance
  rw [hA]
  by_cases h1 : isBlank p.bundleId = true
  · exact ⟨.emptyBundleId, by simp [h1]⟩
  · by_cases h2 : (isBlank p.ruleModule || isBlank p.ruleTheorem) = true
    · exact ⟨.emptyRuleReference, by simp [h1, h2]⟩
    · by_cases hReg : (!isRegisteredRuleRef p.claimKind p.ruleModule p.ruleTheorem) = true
      · exact ⟨.unregisteredRuleReference p.claimKind p.ruleModule p.ruleTheorem, by simp [h1, h2, hReg]⟩
      · by_cases h3 : isBlank p.transitionOrCounterRule = true
        · exact ⟨.emptyTransitionOrCounterRule, by simp [h1, h2, hReg, h3]⟩
        · simp only [h1, h2, hReg, h3, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons]
          unfold validateAnchorsAux validateSourceAnchor
          by_cases ha1 : isBlank a.sourceId = true
          · exact ⟨.invalidSourceAnchor 0 "empty_source_id", by simp [ha1]⟩
          · by_cases ha2 : isBlank a.sourceVersion = true
            · exact ⟨.invalidSourceAnchor 0 "empty_source_version", by simp [ha1, ha2]⟩
            · by_cases ha3 : (!isHex64 a.sourceSha256) = true
              · exact ⟨.invalidSourceAnchor 0 "invalid_source_sha256_expected_64_lower_hex", by simp [ha1, ha2, ha3]⟩
              · exact ⟨.invalidSourceAnchor 0 "unpinned_or_mismatched_source_metadata", by simp [ha1, ha2, ha3, hUnpinned]⟩

theorem verifyProvenance_rejects_empty_anchors (p : BundleProvenance)
    (hEmpty : p.anchors = []) :
    ∃ e, verifyProvenance p = .error e := by
  unfold verifyProvenance
  by_cases h1 : isBlank p.bundleId = true
  · exact ⟨.emptyBundleId, by simp [h1]⟩
  · by_cases h2 : (isBlank p.ruleModule || isBlank p.ruleTheorem) = true
    · exact ⟨.emptyRuleReference, by simp [h1, h2]⟩
    · by_cases hReg : (!isRegisteredRuleRef p.claimKind p.ruleModule p.ruleTheorem) = true
      · exact ⟨.unregisteredRuleReference p.claimKind p.ruleModule p.ruleTheorem, by simp [h1, h2, hReg]⟩
      · by_cases h3 : isBlank p.transitionOrCounterRule = true
        · exact ⟨.emptyTransitionOrCounterRule, by simp [h1, h2, hReg, h3]⟩
        · exact ⟨.missingSourceAnchors, by simp [h1, h2, hReg, h3, hEmpty]⟩

private theorem validateAnchorsAux_rejects_bad (idx : Nat) (anchors : List SourceAnchor)
    (a : SourceAnchor) (hMem : a ∈ anchors) (reason : String)
    (hBad : validateSourceAnchor a = some reason) :
    ∃ e, validateAnchorsAux idx anchors = .error e := by
  induction anchors generalizing idx with
  | nil => cases hMem
  | cons hd tl ih =>
    unfold validateAnchorsAux
    cases hHd : validateSourceAnchor hd with
    | some r => exact ⟨.invalidSourceAnchor idx r, rfl⟩
    | none =>
      cases hMem with
      | head => rw [hBad] at hHd; cases hHd
      | tail _ hIn => exact ih (idx + 1) hIn

private theorem verifyProvenance_rejects_bad_anchor (p : BundleProvenance) (a : SourceAnchor)
    (hMem : a ∈ p.anchors) (r : String) (hr : validateSourceAnchor a = some r) :
    ∃ e, verifyProvenance p = .error e := by
  unfold verifyProvenance
  by_cases h1 : isBlank p.bundleId = true
  · exact ⟨.emptyBundleId, by simp [h1]⟩
  · by_cases h2 : (isBlank p.ruleModule || isBlank p.ruleTheorem) = true
    · exact ⟨.emptyRuleReference, by simp [h1, h2]⟩
    · by_cases hReg : (!isRegisteredRuleRef p.claimKind p.ruleModule p.ruleTheorem) = true
      · exact ⟨.unregisteredRuleReference p.claimKind p.ruleModule p.ruleTheorem, by simp [h1, h2, hReg]⟩
      · by_cases h3 : isBlank p.transitionOrCounterRule = true
        · exact ⟨.emptyTransitionOrCounterRule, by simp [h1, h2, hReg, h3]⟩
        · by_cases h4 : p.anchors.isEmpty = true
          · exact ⟨.missingSourceAnchors, by simp [h1, h2, hReg, h3, h4]⟩
          · simp only [h1, h2, hReg, h3, h4, Bool.false_eq_true, ↓reduceIte]
            exact validateAnchorsAux_rejects_bad 0 p.anchors a hMem r hr

theorem verifyProvenance_rejects_bad_sha256 (p : BundleProvenance) (a : SourceAnchor)
    (hMem : a ∈ p.anchors) (hBadSha : isHex64 a.sourceSha256 = false) :
    ∃ e, verifyProvenance p = .error e := by
  have hAnchorBad : ∃ r, validateSourceAnchor a = some r := by
    unfold validateSourceAnchor
    by_cases h1 : isBlank a.sourceId = true
    · exact ⟨"empty_source_id", by simp [h1]⟩
    · by_cases h2 : isBlank a.sourceVersion = true
      · exact ⟨"empty_source_version", by simp [h1, h2]⟩
      · exact ⟨"invalid_source_sha256_expected_64_lower_hex", by simp [h1, h2, hBadSha]⟩
  rcases hAnchorBad with ⟨r, hr⟩
  exact verifyProvenance_rejects_bad_anchor p a hMem r hr

theorem verifyProvenance_rejects_empty_span (p : BundleProvenance) (a : SourceAnchor)
    (hMem : a ∈ p.anchors) (hEmpty : isBlank a.verbatimSpan = true) :
    ∃ e, verifyProvenance p = .error e := by
  have hAnchorBad : ∃ r, validateSourceAnchor a = some r := by
    unfold validateSourceAnchor
    by_cases h1 : isBlank a.sourceId = true
    · exact ⟨"empty_source_id", by simp [h1]⟩
    · by_cases h2 : isBlank a.sourceVersion = true
      · exact ⟨"empty_source_version", by simp [h1, h2]⟩
      · by_cases h3 : (!isHex64 a.sourceSha256) = true
        · exact ⟨"invalid_source_sha256_expected_64_lower_hex", by simp [h1, h2, h3]⟩
        · by_cases hPin : (!isPinnedSourceAnchor a.sourceId a.sourceVersion a.sourceSha256) = true
          · exact ⟨"unpinned_or_mismatched_source_metadata", by simp [h1, h2, h3, hPin]⟩
          · by_cases h4 : isBlank a.provisionRef = true
            · exact ⟨"empty_provision_ref", by simp [h1, h2, h3, hPin, h4]⟩
            · exact ⟨"empty_verbatim_span", by simp [h1, h2, h3, hPin, h4, hEmpty]⟩
  rcases hAnchorBad with ⟨r, hr⟩
  exact verifyProvenance_rejects_bad_anchor p a hMem r hr

theorem verifyClaimCore_accepted_iff
    (prov : BundleProvenance) (derived : Option String) (asserted out : String) :
    verifyClaimCore prov derived asserted = .ok out ↔
      verifyProvenance prov = .ok () ∧ derived = some asserted ∧ out = asserted := by
  unfold verifyClaimCore
  cases hP : verifyProvenance prov with
  | error e => simp
  | ok u =>
    cases derived with
    | none => simp
    | some d =>
      by_cases hEq : (d == asserted) = true
      · have hDEq : d = asserted := eq_of_beq hEq
        subst hDEq
        simp
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · have hDNe : d ≠ asserted := by
          intro h; subst h; simp at hEq
        simp [hEq, hDNe]

theorem verifyClaimCore_missing_premise_never_accepted
    (prov : BundleProvenance) (asserted out : String) :
    verifyClaimCore prov none asserted ≠ .ok out := by
  intro h
  have := (verifyClaimCore_accepted_iff prov none asserted out).mp h
  cases this.2.1

theorem verifyClaimCore_contradicted_rejected
    (prov : BundleProvenance) (d asserted : String) (hNe : d ≠ asserted) :
    verifyProvenance prov = .ok () →
    verifyClaimCore prov (some d) asserted = .error (.verdictContradicted d asserted) := by
  intro hOk
  unfold verifyClaimCore
  have hF : (d == asserted) = false := beq_false_of_ne hNe
  simp [hOk, hF]

theorem verifySeparatedClaim_norm_mismatch_rejected
    (d : SeparatedVerdictPair) (an : String) (assertedSubst : Option String)
    (hNe : an ≠ d.normApplicability) :
    verifySeparatedClaim (some d) (some an) assertedSubst =
      .error (.separatedAssessmentContradicted "normApplicability" d.normApplicability an) := by
  unfold verifySeparatedClaim
  have hBne : (an != d.normApplicability) = true := bne_iff_ne.mpr hNe
  simp [hBne]

theorem verifySeparatedClaim_substantive_mismatch_rejected
    (d : SeparatedVerdictPair) (asub : String)
    (hNe : asub ≠ d.substantiveSatisfaction) :
    verifySeparatedClaim (some d) (some d.normApplicability) (some asub) =
      .error (.separatedAssessmentContradicted "substantiveSatisfaction" d.substantiveSatisfaction asub) := by
  unfold verifySeparatedClaim
  have hBne : (asub != d.substantiveSatisfaction) = true := bne_iff_ne.mpr hNe
  simp [hBne]

/-! ### 3. JSON Serilestirme ve `lake exe trlaw verify-bundle --stdin` -/

private def rejectUnknown (j : Json) (allowed : List String) : Except String Unit :=
  match j with
  | Json.obj kvs =>
    kvs.toList.foldlM (fun () (k, _) =>
      if allowed.contains k then .ok ()
      else .error s!"unknown_or_unsupported_field:{k}") ()
  | _ => .error "expected_json_object"

private def reqStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (Json.str s) => .ok s
  | .ok _ => .error s!"field_not_string:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def optNonBlankStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok (Json.str s) =>
    if isBlank s then .error s!"empty_optional_field:{k}"
    else .ok (some s)
  | .ok _ => .error s!"field_not_string:{k}"

private def statusTagStr : StatusTag → String
  | .sat   => "sat"
  | .viol  => "viol"
  | .undet => "undet"
  | .conf  => "conf"

private def tckStatutoryVersionOnDate (offenseDate : SimpleDate) : String :=
  if !diffDateLe ⟨2005, 7, 8⟩ offenseDate then "v2005_original"
  else if !diffDateLe ⟨2026, 8, 18⟩ offenseDate then "v2005_5377"
  else "v2026_7593"

private def infazCutoffDateForTransition : String → SimpleDate
  | "law7242" => ⟨2020, 4, 15⟩
  | "law7550" => ⟨2025, 6, 4⟩
  | _         => ⟨2026, 8, 18⟩

private def emeklilikCutoffDateForTransition : String → SimpleDate
  | "law7438_eyt"              => ⟨2023, 3, 3⟩
  | "law7538_disability"       => ⟨2025, 1, 15⟩
  | _                          => ⟨2024, 9, 1⟩

private def parseAnchorJson (j : Json) : Except String SourceAnchor := do
  rejectUnknown j ["sourceId", "sourceVersion", "sourceSha256", "provisionRef", "verbatimSpan", "spanSha256"]
  let sid ← reqStr j "sourceId"
  let sver ← reqStr j "sourceVersion"
  let ssha ← reqStr j "sourceSha256"
  let pref ← reqStr j "provisionRef"
  let span ← reqStr j "verbatimSpan"
  let spSha ← reqStr j "spanSha256"
  pure {
    sourceId := sid
    sourceVersion := sver
    sourceSha256 := ssha
    provisionRef := pref
    verbatimSpan := span
    spanSha256 := spSha
  }

private def parseIsoDateStrict (s : String) : Except String SimpleDate :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 then
      .error s!"invalid_iso_date:{s}"
    else
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
        let dt : SimpleDate := ⟨y, m, d⟩
        if isValidDiffDate dt then .ok dt else .error s!"invalid_calendar_date:{s}"
      | _, _, _ => .error s!"invalid_iso_date:{s}"
  | _ => .error s!"invalid_iso_date:{s}"

private def evalInstitutionPremises (j : Json) : Except String String := do
  rejectUnknown j ["entityId", "asOfDate", "mentionContext", "queryScope"]
  let eid ← reqStr j "entityId"
  let dStr ← reqStr j "asOfDate"
  let dt ← parseIsoDateStrict dStr
  let ctxStr ← reqStr j "mentionContext"
  let ctx : MentionContext ← match ctxStr with
    | "explicitHistoricalOrMulga" => .ok .explicitHistoricalOrMulga
    | "activeProvisionalTransfer" => .ok .activeProvisionalTransfer
    | "activeAuthorityGrant"      => .ok .activeAuthorityGrant
    | "descriptiveMention"        => .ok .descriptiveMention
    | other => .error s!"invalid_mention_context:{other}"
  let scopeOpt : Option String ← match j.getObjVal? "queryScope" with
    | .ok (Json.str s) => .ok (some s)
    | .ok Json.null => .ok none
    | .ok _ => .error "field_not_string:queryScope"
    | .error _ => .ok none
  let transitions : List DatedTransition ← match eid with
    | "tib_agency_reference" => .ok tibTransitions
    | other => .error s!"unknown_entity_id:{other}"
  let r := evalInstitutionMention transitions dt ctx scopeOpt
  let stStr := match r.verdict.status with
    | .sat => "sat"
    | .viol => "viol"
    | .undet => "undet"
    | .conf => "conf"
  let sucStr := r.resolvedSuccessor.getD "none"
  pure s!"{stStr}:{sucStr}"

private def deriveKernelVerdict (claimKind : String) (premises : Json) :
    Except String (String × Option SeparatedVerdictPair) :=
  match claimKind with
  | "tck_temporal_diff" | "hmk_temporal_diff" | "infaz_temporal_diff" | "emeklilik_temporal_diff" =>
    let expectedRegime := match claimKind with
      | "tck_temporal_diff"       => "tck_31_law5377_and_7593"
      | "hmk_temporal_diff"       => "hmk_109_4_law7589"
      | "infaz_temporal_diff"     => "infaz_5275_law7242_and_7550"
      | _                         => "emeklilik_5510_law7438_eyt_and_7538"
    match premises.getObjValAs? String "regime" with
    | .ok reg =>
      if reg != expectedRegime then
        .error s!"regime_mismatch:expected_{expectedRegime}_got_{reg}"
      else
        let (code, obj) := evaluateTemporalDiffQuery premises
        if code != 0 then
          match obj.getObjValAs? String "error" with
          | .ok e => .error e
          | .error _ => .error "temporal_diff_kernel_rejected"
        else
          match obj.getObjVal? "result" with
          | .ok r =>
            match r.getObjValAs? String "classification" with
            | .ok cls =>
              if claimKind == "hmk_temporal_diff" then
                match evaluateHmkSeparatedFromJson premises with
                | .error e => .error e
                | .ok sep =>
                  let pair : SeparatedVerdictPair := {
                    normApplicability := s!"{sep.normApplicability.toTag}:{statusTagStr sep.normApplicabilityStatus}"
                    substantiveSatisfaction := statusTagStr sep.substantiveSatisfaction
                  }
                  .ok (cls, some pair)
              else if claimKind == "tck_temporal_diff" then
                let subst := match r.getObjVal? "applicable" with
                  | .ok app =>
                    match app.getObjValAs? String "kind" with
                    | .ok k => k
                    | .error _ => "unknown"
                  | .error _ => "unknown"
                let blockedStr := match r.getObjValAs? Bool "harsherBlockedByM7_2" with
                  | .ok true => "true"
                  | .ok false => "false"
                  | .error _ => "false"
                let appliedVer := match r.getObjVal? "appliedVersion" with
                  | .ok (Json.str v) => v
                  | _ =>
                    match premises.getObjValAs? String "offenseDate" with
                    | .ok ds =>
                      match parseIsoDateStrict ds with
                      | .ok dt => tckStatutoryVersionOnDate dt
                      | .error _ => "unknown"
                    | .error _ => "unknown"
                .ok (cls, some {
                  normApplicability := s!"{appliedVer}:m7_2_blocked={blockedStr}"
                  substantiveSatisfaction := subst
                })
              else if claimKind == "infaz_temporal_diff" then
                let transStr := match premises.getObjValAs? String "transition" with
                  | .ok s => s
                  | .error _ => "unknown"
                let phaseStr := match premises.getObjValAs? String "offenseDate" with
                  | .ok ds =>
                    match parseIsoDateStrict ds with
                    | .ok dt =>
                      if diffDateLe (infazCutoffDateForTransition transStr) dt then
                        "post_reform"
                      else
                        "pre_reform"
                    | .error _ => "unknown"
                  | .error _ => "unknown"
                let (subst, g6Str, flStr) := match r.getObjVal? "applicable" with
                  | .ok app =>
                    let sb := match app.getObjValAs? Bool "conditionalReleaseBarred" with
                      | .ok true => "conditional_release_barred"
                      | .ok false => "conditional_release_eligible"
                      | .error _ => "unknown"
                    let g6 := match app.getObjValAs? Bool "gecici6Applied" with
                      | .ok true => "true"
                      | .ok false => "false"
                      | .error _ => "false"
                    let fl := match app.getObjValAs? Bool "law7550FloorApplied" with
                      | .ok true => "true"
                      | .ok false => "false"
                      | .error _ => "false"
                    (sb, g6, fl)
                  | .error _ => ("unknown", "false", "false")
                .ok (cls, some {
                  normApplicability := s!"{transStr}:{phaseStr}:gecici6={g6Str}:floor7550={flStr}"
                  substantiveSatisfaction := subst
                })
              else
                let transStr := match premises.getObjValAs? String "transition" with
                  | .ok s => s
                  | .error _ => "unknown"
                let phaseStr := match premises.getObjValAs? String "claimDate" with
                  | .ok ds =>
                    match parseIsoDateStrict ds with
                    | .ok dt =>
                      if diffDateLe (emeklilikCutoffDateForTransition transStr) dt then
                        "post_reform_claim"
                      else
                        "pre_reform_claim"
                    | .error _ => "unknown"
                  | .error _ => "unknown"
                let (subst, eytStr, taxStr) := match r.getObjVal? "applicable" with
                  | .ok app =>
                    let okind := match app.getObjValAs? String "outcomeKind" with | .ok s => s | .error _ => "unknown"
                    let elig := match app.getObjValAs? Bool "eligibleNow" with
                      | .ok true => "eligible"
                      | .ok false => "not_eligible"
                      | .error _ => "unknown"
                    let eyt := match app.getObjValAs? Bool "eytApplies" with
                      | .ok true => "true"
                      | .ok false => "false"
                      | .error _ => "false"
                    let tax := match app.getObjValAs? Bool "pre7538TaxRegimeApplied" with
                      | .ok true => "true"
                      | .ok false => "false"
                      | .error _ => "false"
                    (s!"{okind}:{elig}", eyt, tax)
                  | .error _ => ("unknown:unknown", "false", "false")
                .ok (cls, some {
                  normApplicability := s!"{transStr}:{phaseStr}:eyt7438={eytStr}:pre7538_tax={taxStr}"
                  substantiveSatisfaction := subst
                })
            | .error _ => .error "missing_classification_in_result"
          | .error _ => .error "missing_result_in_temporal_diff"
    | .error _ => .error "missing_regime_in_premises"
  | "legislative_patch" =>
    let (code, obj) := evaluateApplyBillJson premises
    if code == 0 then
      match obj.getObjVal? "brokenCitations" with
      | .ok (Json.arr bc) => .ok (s!"applied:broken={bc.size}", none)
      | _ => .ok ("applied:broken=0", none)
    else if code == 2 then
      match obj.getObjValAs? String "errorCode" with
      | .ok ec => .ok (s!"rejected:{ec}", none)
      | .error _ => .error "patch_rejected_no_code"
    else
      match obj.getObjValAs? String "error" with
      | .ok e => .error e
      | .error _ => .error "patch_schema_error"
  | "institution_succession" =>
    match evalInstitutionPremises premises with
    | .ok v => .ok (v, none)
    | .error e => .error e
  | other => .error s!"unsupported_claim_kind:{other}"

def evaluateBundleJson (j : Json) : (UInt32 × Json) :=
  let parsed : Except String (BundleProvenance × Json × String × Option String × Option String) := do
    rejectUnknown j [
      "schemaVersion", "bundleId", "claimKind", "ruleModule", "ruleTheorem",
      "transitionOrCounterRule", "anchors", "premises", "assertedVerdict",
      "assertedNormApplicability", "assertedSubstantiveSatisfaction"
    ]
    let sv ← reqStr j "schemaVersion"
    if sv != "1.0.0" then throw s!"unsupported_schema_version:{sv}"
    let bid ← reqStr j "bundleId"
    let ck ← reqStr j "claimKind"
    let rmod ← reqStr j "ruleModule"
    let rthm ← reqStr j "ruleTheorem"
    let tcr ← reqStr j "transitionOrCounterRule"
    let anchors ← match j.getObjVal? "anchors" with
      | .ok (Json.arr arr) => arr.toList.mapM parseAnchorJson
      | .ok _ => .error "field_not_array:anchors"
      | .error _ => .error "missing_required_field:anchors"
    let premises ← match j.getObjVal? "premises" with
      | .ok v => .ok v
      | .error _ => .error "missing_required_field:premises"
    let asserted ← reqStr j "assertedVerdict"
    let assertedNorm ← optNonBlankStr j "assertedNormApplicability"
    let assertedSubst ← optNonBlankStr j "assertedSubstantiveSatisfaction"
    pure ({
      bundleId := bid
      claimKind := ck
      ruleModule := rmod
      ruleTheorem := rthm
      transitionOrCounterRule := tcr
      anchors := anchors
    }, premises, asserted, assertedNorm, assertedSubst)
  match parsed with
  | .error msg =>
    (1, Json.mkObj [
      ("status", Json.str "error"),
      ("errorCode", Json.str "schema_error"),
      ("errorMessage", Json.str msg)
    ])
  | .ok (prov, premises, asserted, assertedNorm, assertedSubst) =>
    match verifyProvenance prov with
    | .error err =>
      (2, Json.mkObj [
        ("status", Json.str "rejected"),
        ("bundleId", Json.str prov.bundleId),
        ("claimKind", Json.str prov.claimKind),
        ("errorCode", Json.str err.code),
        ("errorMessage", Json.str err.message)
      ])
    | .ok () =>
      match deriveKernelVerdict prov.claimKind premises with
      | .error detail =>
        let err := BundleError.missingOrInvalidPremises detail
        (2, Json.mkObj [
          ("status", Json.str "rejected"),
          ("bundleId", Json.str prov.bundleId),
          ("claimKind", Json.str prov.claimKind),
          ("errorCode", Json.str err.code),
          ("errorMessage", Json.str err.message)
        ])
      | .ok (derived, sepOpt) =>
        match verifyClaimCore prov (some derived) asserted with
        | .ok v =>
          match verifySeparatedClaim sepOpt assertedNorm assertedSubst with
          | .ok () =>
            let baseFields : List (String × Json) := [
              ("status", Json.str "verified"),
              ("verificationScope", Json.str "stage2_kernel_derivation_and_pinned_source_metadata"),
              ("requiresStage1OfflineTextMembershipCheck", Json.bool true),
              ("bundleId", Json.str prov.bundleId),
              ("claimKind", Json.str prov.claimKind),
              ("derivedVerdict", Json.str v),
              ("assertedVerdict", Json.str asserted),
              ("anchorCount", Json.num prov.anchors.length)
            ]
            let fields := match sepOpt with
              | none => baseFields
              | some sep =>
                baseFields ++ [
                  ("separatedAssessment", Json.mkObj [
                    ("normApplicability", Json.str sep.normApplicability),
                    ("substantiveSatisfaction", Json.str sep.substantiveSatisfaction)
                  ])
                ]
            (0, Json.mkObj fields)
          | .error err =>
            (2, Json.mkObj [
              ("status", Json.str "rejected"),
              ("bundleId", Json.str prov.bundleId),
              ("claimKind", Json.str prov.claimKind),
              ("derivedVerdict", Json.str derived),
              ("assertedVerdict", Json.str asserted),
              ("errorCode", Json.str err.code),
              ("errorMessage", Json.str err.message)
            ])
        | .error err =>
          (2, Json.mkObj [
            ("status", Json.str "rejected"),
            ("bundleId", Json.str prov.bundleId),
            ("claimKind", Json.str prov.claimKind),
            ("derivedVerdict", Json.str derived),
            ("assertedVerdict", Json.str asserted),
            ("errorCode", Json.str err.code),
            ("errorMessage", Json.str err.message)
          ])

/-- `lake exe trlaw verify-bundle --stdin` giris noktasi (tekil veya `{ "batch": [...] }`). -/
def runVerifyBundleStdin : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  match Json.parse raw with
  | .error err =>
    IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str s!"json_parse_error:{err}")]).compress
    return 1
  | .ok j =>
    match j.getObjVal? "batch" with
    | .ok (Json.arr items) =>
      match rejectUnknown j ["batch"] with
      | .error msg =>
        IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str msg)]).compress
        return 1
      | .ok () =>
        let mut results : Array Json := #[]
        let mut verifiedN : Nat := 0
        let mut rejectedN : Nat := 0
        let mut errorN : Nat := 0
        for item in items do
          let (code, obj) := evaluateBundleJson item
          results := results.push obj
          if code == 0 then verifiedN := verifiedN + 1
          else if code == 2 then rejectedN := rejectedN + 1
          else errorN := errorN + 1
        let out := Json.mkObj [
          ("status", Json.str "ok"),
          ("total", Json.num items.size),
          ("verified", Json.num verifiedN),
          ("rejected", Json.num rejectedN),
          ("errors", Json.num errorN),
          ("results", Json.arr results)
        ]
        IO.println out.compress
        return 0
    | .ok _ =>
      IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str "batch_must_be_array")]).compress
      return 1
    | .error _ =>
      let (code, obj) := evaluateBundleJson j
      IO.println obj.compress
      return code

end TrLaw.ClaimBundle

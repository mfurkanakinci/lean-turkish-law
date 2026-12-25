/-
  TrLaw/CohortCharacterization.lean
  Uc Kanun Degisikligi Icin Tam Gerek-ve-Yeter (Necessary-and-Sufficient) Kohort Karakterizasyonu.

  Tekil taniklarin otesine gecerek, her gecerli vatandas/dava girdisini uclu kohorta
  (`unaffected`, `transitionalProtected`, `affected`) ayiran KAPALI SEMBOLIK KOSULLARI
  (`↔` gerek ve yeter sart + karsilikli dislayicilik ve tam kapsama) Lean 4 cekirdeginde
  evrensel olarak ispatlar (sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom):

    1. 5237 TCK m. 31 / 7593 sayili Kanun m. 2 (18.08.2026) + TCK m. 7/2 lehe kanun
    2. 6100 HMK m. 107 & m. 109/4 / 7589 sayili Kanun m. 19-20 & Gecici m. 1/10 (31.07.2026)
    3. 5510 Emeklilik / 7438 sayili Kanun m. 1 EYT (03.03.2023) — 4/a tam emeklilik
       (506 Gecici m. 81/(A) istisnasi dahil!)

  Not: Bu teoremler modelin bicimsellestirdigi degisken uzayi icinde tam ve eksiksizdir;
  model disindaki ozel kanun istisnalari `WHAT_LEAN_PROVES.md` icinde ayrica belgelenir.
-/

import TrLaw.TemporalDiff

namespace TrLaw.CohortCharacterization

open TrLaw.Iyuk
open TrLaw.Codes.Tck5237
open TrLaw.Codes.Emeklilik5510
open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.PartialClaimAmendmentDefeasible
open TrLaw.TemporalDiff

/-! ### 0. Ortak Uclu Kohort Sinifi -/

inductive CohortClass where
  | unaffected
  | transitionalProtected
  | affected
  deriving DecidableEq, Repr

def CohortClass.toDiffClass : CohortClass → TemporalDiffClass
  | .unaffected            => .unchanged
  | .transitionalProtected => .transitionalProtected
  | .affected              => .outcomeChanged

theorem cohortClass_partition_exclusive (c : CohortClass) :
    (c = .unaffected ∨ c = .transitionalProtected ∨ c = .affected) ∧
    ¬ (c = .unaffected ∧ c = .transitionalProtected) ∧
    ¬ (c = .unaffected ∧ c = .affected) ∧
    ¬ (c = .transitionalProtected ∧ c = .affected) := by
  cases c <;> decide

/-! ### 1. Rejim 1: 5237 TCK m. 31 / 7593 sayili Kanun m. 2 (18.08.2026) + TCK m. 7/2 -/

/-- 7593/2 degisikliginin 5377 rejimine gore ceza sonucunu somut olarak degistirdigi
    (ve 7593 rejiminde daha agir ceza dogurdugu) sembolik kosul. -/
def tck7593StatuteDiverges (inp : TckSentencingInput) : Prop :=
  12 ≤ inp.age ∧
  inp.age < 18 ∧
  (inp.age < 15 → inp.culpability12to14 = .present) ∧
  computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
    inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) <
  computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
    inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)

private theorem tck5377_le_7593_ageReduction (d age : Nat) (f4 : Bool) :
    applyAgeReductionForVersion .v2005_5377 d age f4 ≤
      applyAgeReductionForVersion .v2026_7593 d age f4 := by
  unfold applyAgeReductionForVersion applyAgeReduction
  by_cases h12 : age < 12
  · simp [h12]
  · by_cases h15 : age < 15
    · cases f4
      · simp only [h12, h15, ↓reduceIte, Bool.false_eq_true, Nat.min_def, daysPerYear]
        split <;> split <;> omega
      · simp only [h12, h15, ↓reduceIte, Nat.min_def, daysPerYear]
        split <;> split <;> omega
    · by_cases h18 : age < 18
      · cases f4
        · simp only [h12, h15, h18, ↓reduceIte, Bool.false_eq_true, Nat.min_def, daysPerYear]
          split <;> split <;> omega
        · simp only [h12, h15, h18, ↓reduceIte, Nat.min_def, daysPerYear]
          split <;> omega
      · simp [h12, h15, h18]

private theorem applyDiscretionaryM62_monotone (a b : Nat) (m62 : Bool) (h : a ≤ b) :
    applyDiscretionaryM62 a m62 ≤ applyDiscretionaryM62 b m62 := by
  unfold applyDiscretionaryM62
  cases m62
  · simpa using h
  · simp only [↓reduceIte]
    omega

theorem tck5377_le_7593_days (inp : TckSentencingInput) :
    computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
      inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
      (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) ≤
    computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
      inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
      (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) := by
  unfold computePenaltyDaysForVersion
  exact applyDiscretionaryM62_monotone _ _ inp.applyM62
    (tck5377_le_7593_ageReduction _ inp.age (effectiveM31F4 inp.offense inp.judgeAppliesM31F4))

/-- Yetiskinlerde (`age >= 18`) veya 12 yas altinda (`age < 12`) 7593/2 ceza sonucunu
    ASLA degistirmez. -/
theorem tck7593_adult_or_under12_never_diverges (inp : TckSentencingInput)
    (h : inp.age < 12 ∨ 18 ≤ inp.age) :
    ¬ tck7593StatuteDiverges inp := by
  intro ⟨h12, h18, _, _⟩
  omega

/-- 12-14 yas grubunda kusur yetenegi `.present` degilse 7593/2 sonucu ASLA degistirmez. -/
theorem tck7593_12to14_nonpresent_never_diverges (inp : TckSentencingInput)
    (hHi : inp.age < 15) (hCulp : inp.culpability12to14 ≠ .present) :
    ¬ tck7593StatuteDiverges inp := by
  intro ⟨_, _, hP, _⟩
  exact hCulp (hP hHi)

private theorem tck7593_old_eq_new_iff_not_diverges (inp : TckSentencingInput) :
    (evalTckOutcomeForVersion .v2005_5377 inp == evalTckOutcomeForVersion .v2026_7593 inp) = true ↔
      ¬ tck7593StatuteDiverges inp := by
  have hLe := tck5377_le_7593_days inp
  unfold evalTckOutcomeForVersion tck7593StatuteDiverges
  by_cases h12 : inp.age < 12
  · simp [h12]; omega
  · by_cases h15 : inp.age < 15
    · cases hC : inp.culpability12to14 with
      | absent => simp [h12, h15]
      | undetermined => simp [h12, h15]
      | present =>
        simp only [h12, h15, ↓reduceIte, beq_iff_eq, PenaltyOutcome.computed.injEq]
        constructor
        · intro hEq ⟨_, _, _, hLt⟩; omega
        · intro hNot
          have hNotLt : ¬ (computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) <
            computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)) :=
            fun hLt => hNot ⟨by omega, by omega, fun _ => trivial, hLt⟩
          omega
    · by_cases h18 : inp.age < 18
      · simp only [h12, h15, ↓reduceIte, beq_iff_eq, PenaltyOutcome.computed.injEq]
        constructor
        · intro hEq ⟨_, _, _, hLt⟩; omega
        · intro hNot
          have hNotLt : ¬ (computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) <
            computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)) :=
            fun hLt => hNot ⟨by omega, h18, fun h => False.elim h, hLt⟩
          omega
      · have hEqDays :
            computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) =
            computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) := by
          unfold computePenaltyDaysForVersion applyAgeReductionForVersion applyAgeReduction
          simp [h12, h15, h18]
        simp only [h12, h15, ↓reduceIte, beq_iff_eq, hEqDays, true_iff]
        intro ⟨_, h18', _, _⟩
        exact h18 h18'

private theorem pickMildest_7593_post5377_pre7593
    (f : Tck31Version → Nat) (hLe : f .v2005_5377 ≤ f .v2026_7593)
    (offDate decDate : SimpleDate)
    (hGe5377 : toEpochDay law5377EffectiveDate ≤ toEpochDay offDate)
    (hLt7593 : toEpochDay offDate < toEpochDay law7593EffectiveDate)
    (hOrd : toEpochDay offDate ≤ toEpochDay decDate) :
    (pickMildestVersion f (tck31VersionAt offDate) (f (tck31VersionAt offDate))
      (tck31VersionsInRange offDate decDate)).2 = f .v2005_5377 := by
  have hNotLt5377 : ¬ (toEpochDay offDate < toEpochDay law5377EffectiveDate) := by omega
  have hOffVer : tck31VersionAt offDate = .v2005_5377 := by
    unfold tck31VersionAt
    simp [hNotLt5377, hLt7593]
  have h5377LeDec : toEpochDay law5377EffectiveDate ≤ toEpochDay decDate := by omega
  rw [hOffVer]
  unfold tck31VersionsInRange
  by_cases hDec7593 : toEpochDay law7593EffectiveDate ≤ toEpochDay decDate
  · have hList :
        (if toEpochDay offDate < toEpochDay law5377EffectiveDate then [Tck31Version.v2005_original] else []) ++
        (if (decide (toEpochDay offDate < toEpochDay law7593EffectiveDate) &&
             decide (toEpochDay law5377EffectiveDate ≤ toEpochDay decDate)) = true
         then [Tck31Version.v2005_5377] else []) ++
        (if toEpochDay law7593EffectiveDate ≤ toEpochDay decDate then [Tck31Version.v2026_7593] else []) =
        [Tck31Version.v2005_5377, Tck31Version.v2026_7593] := by
      simp [hNotLt5377, hLt7593, h5377LeDec, hDec7593]
    simp only [hNotLt5377, hLt7593, h5377LeDec, hDec7593, decide_true, Bool.and_self, ↓reduceIte,
      List.nil_append, List.cons_append, pickMildestVersion]
    have hNotLtSelf : ¬ (f .v2005_5377 < f .v2005_5377) := Nat.lt_irrefl _
    have hNotLtNew : ¬ (f .v2026_7593 < f .v2005_5377) := by omega
    simp [hNotLtSelf, hNotLtNew]
  · simp only [hNotLt5377, hLt7593, h5377LeDec, hDec7593, decide_true, Bool.and_self, ↓reduceIte,
      List.nil_append, List.append_nil, pickMildestVersion]
    have hNotLtSelf : ¬ (f .v2005_5377 < f .v2005_5377) := Nat.lt_irrefl _
    simp [hNotLtSelf]

private theorem pickMildest_7593_post7593
    (f : Tck31Version → Nat)
    (offDate decDate : SimpleDate)
    (hGe7593 : toEpochDay law7593EffectiveDate ≤ toEpochDay offDate)
    (hOrd : toEpochDay offDate ≤ toEpochDay decDate) :
    (pickMildestVersion f (tck31VersionAt offDate) (f (tck31VersionAt offDate))
      (tck31VersionsInRange offDate decDate)).2 = f .v2026_7593 := by
  have h5377Lt7593 : toEpochDay law5377EffectiveDate < toEpochDay law7593EffectiveDate := by decide
  have hNotLt5377 : ¬ (toEpochDay offDate < toEpochDay law5377EffectiveDate) := by omega
  have hNotLt7593 : ¬ (toEpochDay offDate < toEpochDay law7593EffectiveDate) := by omega
  have hDecGe7593 : toEpochDay law7593EffectiveDate ≤ toEpochDay decDate := by omega
  have hOffVer : tck31VersionAt offDate = .v2026_7593 := by
    unfold tck31VersionAt
    simp [hNotLt5377, hNotLt7593]
  rw [hOffVer]
  unfold tck31VersionsInRange
  simp only [hNotLt5377, hNotLt7593, hDecGe7593, decide_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.nil_append, pickMildestVersion]
  have hNotLtSelf : ¬ (f .v2026_7593 < f .v2026_7593) := Nat.lt_irrefl _
  simp [hNotLtSelf]

/-- Gerek-ve-yeter TCK 7593/2 kohort siniflandirmasi:
    Her gecerli `(inp, offenseDate, decisionDate)` icin (`evalTckTemporalDiff .law7593_2026`
    basarili oldugunda) uclu kohort sinifi TAM OLARAK gerek-ve-yeter (`↔`) kosullarla belirlenir. -/
theorem tck7593_cohort_characterization
    (inp : TckSentencingInput) (offenseDate decisionDate : SimpleDate) (res : TckTripleResult)
    (hEval : evalTckTemporalDiff .law7593_2026 inp offenseDate decisionDate = some res)
    (hEpochGe5377 : toEpochDay law5377EffectiveDate ≤ toEpochDay offenseDate)
    (hEpochOrd : toEpochDay offenseDate ≤ toEpochDay decisionDate) :
    (res.diffClass = .unchanged ↔ ¬ tck7593StatuteDiverges inp) ∧
    (res.diffClass = .transitionalProtected ↔
      tck7593StatuteDiverges inp ∧ toEpochDay offenseDate < toEpochDay law7593EffectiveDate) ∧
    (res.diffClass = .outcomeChanged ↔
      tck7593StatuteDiverges inp ∧ toEpochDay law7593EffectiveDate ≤ toEpochDay offenseDate) := by
  have hOldNewIff := tck7593_old_eq_new_iff_not_diverges inp
  have hLe := tck5377_le_7593_days inp
  unfold evalTckTemporalDiff at hEval
  split at hEval
  · simp at hEval
  · split at hEval
    · simp at hEval
    · split at hEval
      · simp at hEval
      · split at hEval
        · simp at hEval
        · simp only [] at hEval
          cases hComp : computeTck7_2TypedTemporal inp offenseDate decisionDate with
          | invalidDateRange => simp [hComp] at hEval
          | noCriminalLiability =>
            simp only [hComp, Option.some.injEq] at hEval
            subst hEval
            have hNotDivAndOld : ¬ tck7593StatuteDiverges inp ∧ evalTckOutcomeForVersion .v2005_5377 inp = .noCriminalLiability := by
              unfold computeTck7_2TypedTemporal at hComp
              split at hComp
              · simp at hComp
              · split at hComp
                · simp at hComp
                · split at hComp
                  · simp at hComp
                  · split at hComp
                    · rename_i h12
                      exact ⟨tck7593_adult_or_under12_never_diverges inp (.inl h12), by unfold evalTckOutcomeForVersion; simp [h12]⟩
                    · split at hComp
                      · rename_i hNot12 h15
                        cases hC : inp.culpability12to14 with
                        | absent =>
                          exact ⟨tck7593_12to14_nonpresent_never_diverges inp h15 (by simp [hC]), by unfold evalTckOutcomeForVersion; simp [hNot12, h15, hC]⟩
                        | undetermined => simp [hC] at hComp
                        | present => simp [hC] at hComp
                      · simp at hComp
            have hNotDiv := hNotDivAndOld.1
            have hOldEq := hNotDivAndOld.2
            have hEqTrue := hOldNewIff.mpr hNotDiv
            have hClass := classifyTriple_eq_unchanged
              (evalTckOutcomeForVersion .v2005_5377 inp)
              (evalTckOutcomeForVersion .v2026_7593 inp)
              .noCriminalLiability hEqTrue (by simp [hOldEq])
            simp [hClass, hNotDiv]
          | culpabilityUndetermined =>
            simp only [hComp, Option.some.injEq] at hEval
            subst hEval
            have hNotDivAndOld : ¬ tck7593StatuteDiverges inp ∧ evalTckOutcomeForVersion .v2005_5377 inp = .culpabilityUndetermined := by
              unfold computeTck7_2TypedTemporal at hComp
              split at hComp
              · simp at hComp
              · split at hComp
                · simp at hComp
                · split at hComp
                  · simp at hComp
                  · split at hComp
                    · simp at hComp
                    · split at hComp
                      · rename_i hNot12 h15
                        cases hC : inp.culpability12to14 with
                        | absent => simp [hC] at hComp
                        | undetermined =>
                          exact ⟨tck7593_12to14_nonpresent_never_diverges inp h15 (by simp [hC]), by unfold evalTckOutcomeForVersion; simp [hNot12, h15, hC]⟩
                        | present => simp [hC] at hComp
                      · simp at hComp
            have hNotDiv := hNotDivAndOld.1
            have hOldEq := hNotDivAndOld.2
            have hEqTrue := hOldNewIff.mpr hNotDiv
            have hClass := classifyTriple_eq_unchanged
              (evalTckOutcomeForVersion .v2005_5377 inp)
              (evalTckOutcomeForVersion .v2026_7593 inp)
              .culpabilityUndetermined hEqTrue (by simp [hOldEq])
            simp [hClass, hNotDiv]
          | computed tr =>
            simp only [hComp, Option.some.injEq] at hEval
            subst hEval
            have hTrEq :
                tr = computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                  inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                  offenseDate decisionDate ∧
                evalTckOutcomeForVersion .v2005_5377 inp =
                  .computed (computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age
                    inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
                    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)) ∧
                evalTckOutcomeForVersion .v2026_7593 inp =
                  .computed (computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age
                    inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
                    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)) := by
              unfold computeTck7_2TypedTemporal at hComp
              unfold evalTckOutcomeForVersion
              split at hComp
              · simp at hComp
              · split at hComp
                · simp at hComp
                · split at hComp
                  · simp at hComp
                  · split at hComp
                    · simp at hComp
                    · split at hComp
                      · rename_i hNot12 h15
                        cases hC : inp.culpability12to14 with
                        | absent => simp [hC] at hComp
                        | undetermined => simp [hC] at hComp
                        | present =>
                          simp only [hC, TckTypedTemporalOutcome.computed.injEq] at hComp
                          exact ⟨hComp.symm, by simp [hNot12, h15], by simp [hNot12, h15]⟩
                      · rename_i hNot12 hNot15
                        simp only [TckTypedTemporalOutcome.computed.injEq] at hComp
                        exact ⟨hComp.symm, by simp [hNot12, hNot15], by simp [hNot12, hNot15]⟩
            rcases hTrEq with ⟨rfl, hOldC, hNewC⟩
            let f := fun v => computePenaltyDaysForVersion v inp.baseDays inp.age
              inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
              (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
            have hNotDecLtOff : ¬ (toEpochDay decisionDate < toEpochDay offenseDate) := by omega
            by_cases hDiv : tck7593StatuteDiverges inp
            · have hOldNeNew : (evalTckOutcomeForVersion .v2005_5377 inp == evalTckOutcomeForVersion .v2026_7593 inp) = false := by
                cases hB : (evalTckOutcomeForVersion .v2005_5377 inp == evalTckOutcomeForVersion .v2026_7593 inp)
                · rfl
                · exact absurd hDiv (hOldNewIff.mp hB)
              have hLtDays : f .v2005_5377 < f .v2026_7593 := hDiv.2.2.2
              by_cases hPre : toEpochDay offenseDate < toEpochDay law7593EffectiveDate
              · have hAppDays : (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                    inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                    offenseDate decisionDate).appliedFinalDays = f .v2005_5377 := by
                  unfold computeTck7_2Temporal
                  simp only [hNotDecLtOff, ↓reduceIte]
                  exact pickMildest_7593_post5377_pre7593 f hLe offenseDate decisionDate hEpochGe5377 hPre hEpochOrd
                have hAppEqOld : (PenaltyOutcome.computed
                    (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays ==
                    evalTckOutcomeForVersion .v2005_5377 inp) = true := by
                  rw [hAppDays, hOldC]; simp [f]
                have hCls : classifyTriple (evalTckOutcomeForVersion .v2005_5377 inp)
                    (evalTckOutcomeForVersion .v2026_7593 inp)
                    (PenaltyOutcome.computed (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays) = .transitionalProtected := by
                  unfold classifyTriple; simp [hOldNeNew, hAppEqOld]
                have hNotGe : ¬ (toEpochDay law7593EffectiveDate ≤ toEpochDay offenseDate) := by omega
                simp [hCls, hDiv, hPre, hNotGe]
              · have hGe : toEpochDay law7593EffectiveDate ≤ toEpochDay offenseDate := by omega
                have hAppDays : (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                    inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                    offenseDate decisionDate).appliedFinalDays = f .v2026_7593 := by
                  unfold computeTck7_2Temporal
                  simp only [hNotDecLtOff, ↓reduceIte]
                  exact pickMildest_7593_post7593 f offenseDate decisionDate hGe hEpochOrd
                have hAppNeOld : (PenaltyOutcome.computed
                    (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays ==
                    evalTckOutcomeForVersion .v2005_5377 inp) = false := by
                  rw [hAppDays, hOldC]
                  simp only [beq_eq_false_iff_ne, ne_eq, PenaltyOutcome.computed.injEq]
                  dsimp [f] at hLtDays ⊢
                  omega
                have hCls : classifyTriple (evalTckOutcomeForVersion .v2005_5377 inp)
                    (evalTckOutcomeForVersion .v2026_7593 inp)
                    (PenaltyOutcome.computed (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays) = .outcomeChanged := by
                  unfold classifyTriple; simp [hOldNeNew, hAppNeOld]
                simp [hCls, hDiv, hPre, hGe]
            · have hEqTrue := hOldNewIff.mpr hDiv
              have hDaysEq : f .v2005_5377 = f .v2026_7593 := by
                rw [hOldC, hNewC] at hEqTrue
                simp only [beq_iff_eq, PenaltyOutcome.computed.injEq] at hEqTrue
                exact hEqTrue
              have hAppEqOld :
                  (PenaltyOutcome.computed (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                    inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                    offenseDate decisionDate).appliedFinalDays ==
                  evalTckOutcomeForVersion .v2005_5377 inp) = true := by
                by_cases hPre : toEpochDay offenseDate < toEpochDay law7593EffectiveDate
                · have hAppDays : (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays = f .v2005_5377 := by
                    unfold computeTck7_2Temporal
                    simp only [hNotDecLtOff, ↓reduceIte]
                    exact pickMildest_7593_post5377_pre7593 f hLe offenseDate decisionDate hEpochGe5377 hPre hEpochOrd
                  rw [hAppDays, hOldC]; simp [f]
                · have hGe : toEpochDay law7593EffectiveDate ≤ toEpochDay offenseDate := Nat.le_of_not_lt hPre
                  have hAppDays : (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                      offenseDate decisionDate).appliedFinalDays = f .v2026_7593 := by
                    unfold computeTck7_2Temporal
                    simp only [hNotDecLtOff, ↓reduceIte]
                    exact pickMildest_7593_post7593 f offenseDate decisionDate hGe hEpochOrd
                  rw [hAppDays, hOldC]; simp [f, hDaysEq]
              have hCls := classifyTriple_eq_unchanged _ _
                (PenaltyOutcome.computed (computeTck7_2Temporal inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
                  inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
                  offenseDate decisionDate).appliedFinalDays) hEqTrue hAppEqOld
              simp [hCls, hDiv]

/-! ### 2. Rejim 2: 6100 HMK m. 107 & m. 109/4 / 7589 sayili Kanun (31.07.2026) -/

private theorem evalTemporalRegime_preCut (form : ActionFilingForm) (ac : TriBool) :
    evalTemporalRegime {
      filingDate := ⟨2026, 7, 30⟩, evaluationDate := ⟨2026, 7, 30⟩,
      filingForm := form, pendingAtCutoff := .yes, actCompletedBefore7589Cutoff := ac
    } = match form with
      | .unquantifiedM107 => { disposition := .pre7589LegacyM107Allowed, legacyM107Allowed := true, m109_4Available := false, verdict := Verdict.mkSat }
      | .partialM109      => { disposition := .pre7589PartialM109LegacyPhase, legacyM107Allowed := false, m109_4Available := false, verdict := Verdict.mkSat }
      | .fullClaim        => { disposition := .pre7589FullClaim, legacyM107Allowed := false, m109_4Available := false, verdict := Verdict.mkSat } := by
  cases form <;> cases ac <;> decide

private theorem evalTemporalRegime_postCut (form : ActionFilingForm) (ac : TriBool) :
    evalTemporalRegime {
      filingDate := ⟨2026, 7, 31⟩, evaluationDate := ⟨2026, 7, 31⟩,
      filingForm := form, pendingAtCutoff := .yes, actCompletedBefore7589Cutoff := ac
    } = match form with
      | .unquantifiedM107 => { disposition := .post7589M107Repealed, legacyM107Allowed := false, m109_4Available := false, verdict := Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19" }
      | .partialM109      => { disposition := .post7589PartialM109WithM109_4, legacyM107Allowed := false, m109_4Available := true, verdict := Verdict.mkSat }
      | .fullClaim        => { disposition := .post7589FullClaim, legacyM107Allowed := false, m109_4Available := false, verdict := Verdict.mkSat } := by
  cases form <;> cases ac <;> decide

private theorem isValidDiffDate_implies_isValidSimpleDate (d : SimpleDate)
    (h : isValidDiffDate d = true) :
    TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate d = true := by
  unfold isValidDiffDate at h
  unfold TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate
    TrLaw.TextReader.isValidCalendarDate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  omega

private theorem diffDateLe_implies_lexDateLe (a b : SimpleDate)
    (ha : isValidDiffDate a = true) (hb : isValidDiffDate b = true)
    (h : diffDateLe a b = true) :
    lexDateLe a b = true := by
  unfold isValidDiffDate at ha hb
  unfold diffDateLe diffDateKey at h
  unfold lexDateLe
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb h
  have hda : a.day ≤ 31 := by
    have : daysInMonth a.year a.month ≤ 31 := by
      unfold daysInMonth
      split <;> try omega
      split <;> omega
    omega
  have hdb : b.day ≤ 31 := by
    have : daysInMonth b.year b.month ≤ 31 := by
      unfold daysInMonth
      split <;> try omega
      split <;> omega
    omega
  by_cases hy : a.year = b.year
  · by_cases hm : a.month = b.month
    · simp [hy, hm]; omega
    · simp only [hy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne, ne_eq, hm, not_false_eq_true, decide_eq_true_eq]
      omega
  · simp only [bne_iff_ne, ne_eq, hy, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega

/-- HMK 7589 `fullClaim` degismezlik teoremi:
    Tam eda davalarinda (`filingForm = .fullClaim`), `filingOnly` kapsaminda hangi
    okuma, tarih ve onceki islah sayisi secilirse secilsin 7589 degisikligi sonucu degistirmez. -/
theorem hmk7589_fullClaim_always_unaffected
    (reading : PartialAmendmentReading)
    (filingDate actDate evaluationDate : SimpleDate)
    (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat)
    (res : HmkTripleResult)
    (hEval : evalHmkTemporalDiff reading .fullClaim .filingOnly
      filingDate actDate evaluationDate actCompletedBeforeCut priorIslahCount = some res) :
    res.diffClass = .unchanged := by
  unfold evalHmkTemporalDiff at hEval
  by_cases hV : (!isValidDiffDate filingDate || !isValidDiffDate actDate || !isValidDiffDate evaluationDate) = true
  · simp [hV] at hEval
  · by_cases hC : (!diffDateLe filingDate actDate || !diffDateLe actDate evaluationDate) = true
    · simp [hV, hC] at hEval
    · by_cases hM : ((evalHmkM448ProceduralAct {
            filingDate := filingDate, proceduralActDate := actDate,
            amendmentEffectiveDate := law7589CutoffDate, actCompletedBeforeCut := actCompletedBeforeCut
          }).outcome == .invalidDateOrChronology) = true
      · simp [hV, hC, hM] at hEval
      · by_cases hH : (!lexDateLe TrLaw.Reasoning.PartialClaimAmendmentDefeasible.hmk6100EffectiveDate
            filingDate) = true
        · simp [hV, hC, hH] at hEval
        simp only [hV, hC, hH, hM, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEval
        subst hEval
        have hPre := evalTemporalRegime_preCut .fullClaim actCompletedBeforeCut
        have hPost := evalTemporalRegime_postCut .fullClaim actCompletedBeforeCut
        have hVF : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate filingDate = true := by
          apply isValidDiffDate_implies_isValidSimpleDate
          cases hv : isValidDiffDate filingDate <;> simp_all
        have hVE : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate evaluationDate = true := by
          apply isValidDiffDate_implies_isValidSimpleDate
          cases hv : isValidDiffDate evaluationDate <;> simp_all
        have hFE : lexDateLe filingDate evaluationDate = true := by
          have hfa : diffDateLe filingDate actDate = true := by cases h1 : diffDateLe filingDate actDate <;> simp_all
          have hae : diffDateLe actDate evaluationDate = true := by cases h2 : diffDateLe actDate evaluationDate <;> simp_all
          have hfe : diffDateLe filingDate evaluationDate = true := by
            unfold diffDateLe at hfa hae ⊢
            simp only [decide_eq_true_eq] at hfa hae ⊢
            exact Nat.le_trans hfa hae
          exact diffDateLe_implies_lexDateLe filingDate evaluationDate
            (by cases hv : isValidDiffDate filingDate <;> simp_all)
            (by cases hv : isValidDiffDate evaluationDate <;> simp_all) hfe
        have hAppFull :
            ((evalTemporalRegime {
              filingDate := filingDate, evaluationDate := evaluationDate,
              filingForm := .fullClaim, pendingAtCutoff := .yes,
              actCompletedBefore7589Cutoff := actCompletedBeforeCut
            }).verdict.status,
             (evalTemporalRegime {
              filingDate := filingDate, evaluationDate := evaluationDate,
              filingForm := .fullClaim, pendingAtCutoff := .yes,
              actCompletedBefore7589Cutoff := actCompletedBeforeCut
            }).legacyM107Allowed,
             (evalTemporalRegime {
              filingDate := filingDate, evaluationDate := evaluationDate,
              filingForm := .fullClaim, pendingAtCutoff := .yes,
              actCompletedBefore7589Cutoff := actCompletedBeforeCut
            }).m109_4Available) = (Verdict.mkSat.status, false, false) := by
          unfold evalTemporalRegime
          cases lexDateLe law7589CutoffDate filingDate <;> simp [hVF, hVE, hFE]
        simp only [hPre, hPost]
        exact classifyTriple_eq_unchanged _ _ _ rfl (by simp [hAppFull])

private theorem lexDateLt_iff_not_lexDateLe (a b : SimpleDate) :
    lexDateLt a b = !(lexDateLe b a) := by
  unfold lexDateLt lexDateLe
  by_cases hy : a.year = b.year
  · by_cases hm : a.month = b.month
    · simp [hy, hm]
      by_cases hd : a.day < b.day <;> simp [hd] <;> omega
    · have hne1 : (a.month != b.month) = true := bne_iff_ne.mpr hm
      have hne2 : (b.month != a.month) = true := bne_iff_ne.mpr (Ne.symm hm)
      simp only [hy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne1, hne2]
      by_cases hlt : a.month < b.month <;> simp [hlt] <;> omega
  · have hne1 : (a.year != b.year) = true := bne_iff_ne.mpr hy
    have hne2 : (b.year != a.year) = true := bne_iff_ne.mpr (Ne.symm hy)
    simp only [hne1, hne2, ↓reduceIte]
    by_cases hlt : a.year < b.year <;> simp [hlt] <;> omega

private theorem lexDateLe_trans (a b c : SimpleDate)
    (hab : lexDateLe a b = true) (hbc : lexDateLe b c = true) :
    lexDateLe a c = true := by
  unfold lexDateLe at hab hbc ⊢
  by_cases hy1 : a.year = b.year <;> by_cases hy2 : b.year = c.year
  · simp only [hy1, hy2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
    by_cases hm1 : a.month = b.month <;> by_cases hm2 : b.month = c.month
    · simp only [hm1, hm2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
      omega
    · simp only [hm1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne, ne_eq, hm2, not_false_eq_true, decide_eq_true_eq] at hab hbc ⊢
      omega
    · have hm3 : a.month ≠ c.month := by rw [← hm2]; exact hm1
      simp only [hm2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        bne_iff_ne, ne_eq, hm3, not_false_eq_true, decide_eq_true_eq] at hab hbc ⊢
      omega
    · simp only [bne_iff_ne, ne_eq, hm1, hm2, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc
      have hm3 : a.month ≠ c.month := by omega
      simp only [bne_iff_ne, ne_eq, hm3, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
      omega
  · simp only [hy1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, ne_eq, hy2, not_false_eq_true, decide_eq_true_eq] at hab hbc ⊢
    omega
  · have hy3 : a.year ≠ c.year := by rw [← hy2]; exact hy1
    simp only [hy2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      bne_iff_ne, ne_eq, hy3, not_false_eq_true, decide_eq_true_eq] at hab hbc ⊢
    omega
  · simp only [bne_iff_ne, ne_eq, hy1, hy2, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc
    have hy3 : a.year ≠ c.year := by omega
    simp only [bne_iff_ne, ne_eq, hy3, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega

/-- HMK 7589 `filingOnly` tam gerek-ve-yeter (`↔`) kohort karakterizasyonu:
    - `unaffected`            ↔ `filingForm = .fullClaim`
    - `transitionalProtected` ↔ (`filingForm = .unquantifiedM107 ∧ filingDate < 2026-07-31`)
                              ∨ (`filingForm = .partialM109 ∧ filingDate < 2026-07-31 ∧ evaluationDate < 2026-07-31`)
    - `affected`              ↔ (`filingForm = .unquantifiedM107 ∧ 2026-07-31 ≤ filingDate`)
                              ∨ (`filingForm = .partialM109 ∧ 2026-07-31 ≤ evaluationDate`) -/
theorem hmk7589_filing_cohort_characterization
    (reading : PartialAmendmentReading)
    (filingForm : ActionFilingForm)
    (filingDate actDate evaluationDate : SimpleDate)
    (actCompletedBeforeCut : TriBool)
    (priorIslahCount : Option Nat)
    (res : HmkTripleResult)
    (hEval : evalHmkTemporalDiff reading filingForm .filingOnly
      filingDate actDate evaluationDate actCompletedBeforeCut priorIslahCount = some res) :
    (res.diffClass = .unchanged ↔ filingForm = .fullClaim) ∧
    (res.diffClass = .transitionalProtected ↔
      (filingForm = .unquantifiedM107 ∧ lexDateLt filingDate law7589CutoffDate = true) ∨
      (filingForm = .partialM109 ∧ lexDateLt filingDate law7589CutoffDate = true ∧
        lexDateLt evaluationDate law7589CutoffDate = true)) ∧
    (res.diffClass = .outcomeChanged ↔
      (filingForm = .unquantifiedM107 ∧ lexDateLe law7589CutoffDate filingDate = true) ∨
      (filingForm = .partialM109 ∧ lexDateLe law7589CutoffDate evaluationDate = true)) := by
  unfold evalHmkTemporalDiff at hEval
  by_cases hV : (!isValidDiffDate filingDate || !isValidDiffDate actDate || !isValidDiffDate evaluationDate) = true
  · simp [hV] at hEval
  · by_cases hC : (!diffDateLe filingDate actDate || !diffDateLe actDate evaluationDate) = true
    · simp [hV, hC] at hEval
    · have hVDF : isValidDiffDate filingDate = true := by cases hf : isValidDiffDate filingDate <;> simp_all
      have hVDA : isValidDiffDate actDate = true := by cases ha : isValidDiffDate actDate <;> simp_all
      have hVDE : isValidDiffDate evaluationDate = true := by cases he : isValidDiffDate evaluationDate <;> simp_all
      have hVF := isValidDiffDate_implies_isValidSimpleDate filingDate hVDF
      have hVE := isValidDiffDate_implies_isValidSimpleDate evaluationDate hVDE
      have hFA : diffDateLe filingDate actDate = true := by cases hfa : diffDateLe filingDate actDate <;> simp_all
      have hAE : diffDateLe actDate evaluationDate = true := by cases hae : diffDateLe actDate evaluationDate <;> simp_all
      have hFE : lexDateLe filingDate evaluationDate = true :=
        lexDateLe_trans filingDate actDate evaluationDate
          (diffDateLe_implies_lexDateLe filingDate actDate hVDF hVDA hFA)
          (diffDateLe_implies_lexDateLe actDate evaluationDate hVDA hVDE hAE)
      by_cases hM : ((evalHmkM448ProceduralAct {
            filingDate := filingDate, proceduralActDate := actDate,
            amendmentEffectiveDate := law7589CutoffDate, actCompletedBeforeCut := actCompletedBeforeCut
          }).outcome == .invalidDateOrChronology) = true
      · simp [hV, hC, hM] at hEval
      · by_cases hH : (!lexDateLe TrLaw.Reasoning.PartialClaimAmendmentDefeasible.hmk6100EffectiveDate
            filingDate) = true
        · simp [hV, hC, hH] at hEval
        simp only [hV, hC, hH, hM, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEval
        subst hEval
        have hPre := evalTemporalRegime_preCut filingForm actCompletedBeforeCut
        have hPost := evalTemporalRegime_postCut filingForm actCompletedBeforeCut
        let appInp : TemporalRegimeInput := {
          filingDate := filingDate
          evaluationDate := evaluationDate
          filingForm := filingForm
          pendingAtCutoff := .yes
          actCompletedBefore7589Cutoff := actCompletedBeforeCut
        }
        cases filingForm with
        | fullClaim =>
          simp only [hPre, hPost]
          have hAppFull :
              ((evalTemporalRegime appInp).verdict.status,
               (evalTemporalRegime appInp).legacyM107Allowed,
               (evalTemporalRegime appInp).m109_4Available) = (Verdict.mkSat.status, false, false) := by
            unfold evalTemporalRegime
            cases lexDateLe law7589CutoffDate filingDate <;> simp [appInp, hVF, hVE, hFE]
          have hCls : classifyTriple (Verdict.mkSat.status, false, false) (Verdict.mkSat.status, false, false)
              ((evalTemporalRegime appInp).verdict.status,
               (evalTemporalRegime appInp).legacyM107Allowed,
               (evalTemporalRegime appInp).m109_4Available)
              = .unchanged := classifyTriple_eq_unchanged _ _ _ rfl (by simp [hAppFull])
          simp [appInp] at hCls
          simp [hCls]
        | unquantifiedM107 =>
          simp only [hPre, hPost]
          by_cases hCutF : lexDateLe law7589CutoffDate filingDate = true
          · have hNotLtF : lexDateLt filingDate law7589CutoffDate = false := by
              rw [lexDateLt_iff_not_lexDateLe, hCutF]; rfl
            have hReg : evalTemporalRegime {
                filingDate := filingDate, evaluationDate := evaluationDate,
                filingForm := .unquantifiedM107, pendingAtCutoff := .yes,
                actCompletedBefore7589Cutoff := actCompletedBeforeCut } =
                { disposition := .post7589M107Repealed, legacyM107Allowed := false, m109_4Available := false,
                  verdict := Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19" } := by
              unfold evalTemporalRegime; simp [hVF, hVE, hFE, hCutF]
            simp [hReg, hCutF, hNotLtF, classifyTriple, Verdict.mkSat, Verdict.mkViol]
          · have hCutFFalse : lexDateLe law7589CutoffDate filingDate = false := Bool.eq_false_iff.mpr hCutF
            have hLtF : lexDateLt filingDate law7589CutoffDate = true := by
              rw [lexDateLt_iff_not_lexDateLe, hCutFFalse]; rfl
            have hReg : evalTemporalRegime {
                filingDate := filingDate, evaluationDate := evaluationDate,
                filingForm := .unquantifiedM107, pendingAtCutoff := .yes,
                actCompletedBefore7589Cutoff := actCompletedBeforeCut } =
                { disposition := .pre7589LegacyM107Allowed, legacyM107Allowed := true, m109_4Available := false,
                  verdict := Verdict.mkSat } := by
              unfold evalTemporalRegime; simp [hVF, hVE, hFE, hCutFFalse]
            simp [hReg, hCutFFalse, hLtF, classifyTriple, Verdict.mkSat, Verdict.mkViol]
        | partialM109 =>
          simp only [hPre, hPost]
          by_cases hCutF : lexDateLe law7589CutoffDate filingDate = true
          · have hCutE : lexDateLe law7589CutoffDate evaluationDate = true :=
              lexDateLe_trans law7589CutoffDate filingDate evaluationDate hCutF hFE
            have hNotLtF : lexDateLt filingDate law7589CutoffDate = false := by
              rw [lexDateLt_iff_not_lexDateLe, hCutF]; rfl
            have hReg : evalTemporalRegime {
                filingDate := filingDate, evaluationDate := evaluationDate,
                filingForm := .partialM109, pendingAtCutoff := .yes,
                actCompletedBefore7589Cutoff := actCompletedBeforeCut } =
                { disposition := .post7589PartialM109WithM109_4, legacyM107Allowed := false, m109_4Available := true,
                  verdict := Verdict.mkSat } := by
              unfold evalTemporalRegime; simp [hVF, hVE, hFE, hCutF]
            simp [hReg, hCutE, hNotLtF, classifyTriple, Verdict.mkSat]
          · have hCutFFalse : lexDateLe law7589CutoffDate filingDate = false := Bool.eq_false_iff.mpr hCutF
            have hLtF : lexDateLt filingDate law7589CutoffDate = true := by
              rw [lexDateLt_iff_not_lexDateLe, hCutFFalse]; rfl
            by_cases hLtE : lexDateLt evaluationDate law7589CutoffDate = true
            · have hNotCutE : lexDateLe law7589CutoffDate evaluationDate = false := by
                rw [lexDateLt_iff_not_lexDateLe] at hLtE
                cases h : lexDateLe law7589CutoffDate evaluationDate <;> simp_all
              have hReg : evalTemporalRegime {
                  filingDate := filingDate, evaluationDate := evaluationDate,
                  filingForm := .partialM109, pendingAtCutoff := .yes,
                  actCompletedBefore7589Cutoff := actCompletedBeforeCut } =
                  { disposition := .pre7589PartialM109LegacyPhase, legacyM107Allowed := false, m109_4Available := false,
                    verdict := Verdict.mkSat } := by
                unfold evalTemporalRegime; simp [hVF, hVE, hFE, hCutFFalse, hLtE]
              simp [hReg, hLtF, hLtE, hNotCutE, classifyTriple, Verdict.mkSat]
            · have hLtEFalse : lexDateLt evaluationDate law7589CutoffDate = false := Bool.eq_false_iff.mpr hLtE
              have hCutE : lexDateLe law7589CutoffDate evaluationDate = true := by
                rw [lexDateLt_iff_not_lexDateLe] at hLtEFalse
                cases h : lexDateLe law7589CutoffDate evaluationDate <;> simp_all
              have hReg : evalTemporalRegime {
                  filingDate := filingDate, evaluationDate := evaluationDate,
                  filingForm := .partialM109, pendingAtCutoff := .yes,
                  actCompletedBefore7589Cutoff := actCompletedBeforeCut } =
                  { disposition := .pre7589PartialM109ImmediateM448, legacyM107Allowed := false, m109_4Available := true,
                    verdict := Verdict.mkSat } := by
                unfold evalTemporalRegime; simp [hVF, hVE, hFE, hCutFFalse, hLtEFalse]
              simp [hReg, hLtF, hLtEFalse, hCutE, classifyTriple, Verdict.mkSat]

/-! ### 3. Rejim 3: 5510 Emeklilik / 7438 sayili Kanun m. 1 EYT (03.03.2023) — 4/a Tam Emeklilik -/

def effectiveStartDateOf (inp : RetirementInput) : SimpleDate :=
  if inp.firstEntryStatus == .s4c && inp.preStartBorrowDays > 0 then inp.firstInsuranceDate
  else subSgkYmd inp.firstInsuranceDate inp.preStartBorrowDays

/-- Sigortalilik suresi baslangici (506 m. 60/G, 5510 m. 38/2). -/
def insurancePeriodStartOf (inp : RetirementInput) : SimpleDate :=
  computeInsurancePeriodStart inp.birthDate (effectiveStartDateOf inp) inp.firstEntryStatus
    inp.emancipatedMinorStart

def determinedStatusOf (inp : RetirementInput) : InsuranceStatus :=
  let octCutoff := if inp.firstEntryStatus == .s4c && inp.paidOn15th then date2008Oct15 else date2008Oct1
  let effStart := effectiveStartDateOf inp
  let rule : StatusRuleKind :=
    if dateLt effStart octCutoff then .law2829Last7Years else .law5510TotalMajority
  resolveStatusForRule inp rule

/-- 7438/1 (5510 Gecici m. 95) EYT reformunun 4/a tam emeklilikte yas sartini
    gercekten kaldirdigi gerek-ve-yeter kohort kosulu:
    - `effStart <= 1999-09-08` (`.pre1999Sep8` kohortu; tescil tarihine gore) VE
    - 506 Gecici m. 81/(A) kapsaminda OLMAMAK: sigortalilik suresi baslangici (506 m. 60/G)
      kadin icin 08.09.1981'den, erkek icin 08.09.1976'dan sonra
      (cunku 81/(A) kapsamindakilerin zaten yas sarti yoktu). -/
def eyt7438Changes4aFullRule (inp : RetirementInput) : Prop :=
  let eff := effectiveStartDateOf inp
  classifyCohort eff = .pre1999Sep8 ∧ is506Gecici81A inp.gender (insurancePeriodStartOf inp) = false

private theorem table506Gecici81AB_fst_isSome_iff_not_81A (g : Gender) (eff : SimpleDate) :
    (table506Gecici81AB g eff).1.isSome = true ↔ is506Gecici81A g eff = false := by
  unfold table506Gecici81AB is506Gecici81A dateLe dateKey
  cases g with
  | female =>
    dsimp only
    by_cases h : eff.year * 10000 + eff.month * 100 + eff.day ≤ 19810908
    · simp [h]
    · simp only [h, ↓reduceIte, decide_false,
        apply_ite Prod.fst, apply_ite Option.isSome, Option.isSome_some, ite_self]
  | male =>
    dsimp only
    by_cases h : eff.year * 10000 + eff.month * 100 + eff.day ≤ 19760908
    · simp [h]
    · simp only [h, ↓reduceIte, decide_false,
        apply_ite Prod.fst, apply_ite Option.isSome, Option.isSome_some, ite_self]

private theorem age5510M28Step_pre2036_eq (g : Gender) (d : SimpleDate)
    (hLe : d.year ≤ 2035) :
    age5510M28Step g d = (if g == .female then 58 else 60) := by
  unfold age5510M28Step
  cases g <;> simp [hLe]

private theorem clampFulfill_le_snap (d snap : SimpleDate) :
    dateLt snap (if diffDateLe d snap then d else snap) = false := by
  by_cases h : diffDateLe d snap = true
  · simp only [h, ↓reduceIte]
    unfold diffDateLe diffDateKey at h
    unfold dateLt dateKey
    simp only [decide_eq_true_eq] at h
    simp only [decide_eq_false_iff_not]
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    unfold dateLt dateKey
    simp only [decide_eq_false_iff_not]
    omega

/-- 506 Gecici m. 81/(A) kapsamindaki sigortalilar (sigortalilik suresi baslangici kadin
    <= 08.09.1981, erkek <= 08.09.1976) zaten yas sartindan muaf oldugu icin 7438 EYT reformundan etkilenmezler. -/
theorem eyt7438_gecici81A_unaffected (inp : RetirementInput)
    (h81A : is506Gecici81A inp.gender (insurancePeriodStartOf inp) = true) :
    ¬ eyt7438Changes4aFullRule inp := by
  intro ⟨_, hFalse⟩
  simp [h81A] at hFalse

private def emekRuleCore (r : EmeklilikOutcomeSummary) :=
  (r.outcomeKind, r.eytApplies, r.statutoryAgeYears, r.requiredPremiumDays,
   r.requiredInsuranceYears, r.pre7538TaxRegimeApplied)

private theorem emekRuleCore_4a_full (inp : RetirementInput)
    (hPath : inp.path = .full)
    (hStatus : determinedStatusOf inp = .s4a)
    (hData : lacksLast7YearsData inp .law2829Last7Years = false)
    (hNoContra : dateLt inp.claimDate inp.premiumFulfillmentDate = false) :
    emekRuleCore (summarizeEmeklilik (computeRetirement inp)) =
      match classifyCohort (effectiveStartDateOf inp) with
      | .pre1999Sep8 =>
        let (preA, pr) := table506Gecici81AB inp.gender (insurancePeriodStartOf inp)
        let yrs := if inp.gender == .female then 20 else 25
        if dateLe dateEytEffective inp.claimDate then
          (.computed, preA.isSome, none, pr, yrs, false)
        else
          (.computed, false, preA, pr, yrs, false)
      | .mid1999To2008Apr30 =>
        let baseAge := if inp.gender == .female then 58 else 60
        (.computed, false, some baseAge, 7000, 0, false)
      | .post2008May1 =>
        let stepAge := age5510M28Step inp.gender inp.premiumFulfillmentDate
        (.computed, false, some stepAge, 7200, 0, false) := by
  unfold emekRuleCore summarizeEmeklilik computeRetirement
  unfold determinedStatusOf at hStatus
  have hData' : ∀ r, lacksLast7YearsData inp r = false := by
    intro r
    cases r
    · exact hData
    · rfl
  dsimp only [insurancePeriodStartOf, effectiveStartDateOf] at hStatus ⊢
  rw [hPath, hStatus]
  cases hCoh : classifyCohort
      (if inp.firstEntryStatus == .s4c && inp.preStartBorrowDays > 0 then inp.firstInsuranceDate
       else subSgkYmd inp.firstInsuranceDate inp.preStartBorrowDays) with
  | pre1999Sep8 =>
    dsimp only
    cases hEyt : dateLe dateEytEffective inp.claimDate <;> simp [hNoContra, hData']
  | mid1999To2008Apr30 =>
    simp [hNoContra, hData']
  | post2008May1 =>
    simp [hNoContra, hData']

/-- 5510 / 7438 EYT (03.03.2023) 4/a tam emeklilik tam gerek-ve-yeter (`↔`) kohort karakterizasyonu:
    - `unaffected` (`unchanged ∨ transitionalDivergent`, sonuncusu yalniz 2008+ / 2036+ kademeli yas)
                              ↔ `¬ eyt7438Changes4aFullRule inp`
    - `transitionalProtected` ↔ `eyt7438Changes4aFullRule inp ∧ claimDate < 2023-03-03`
    - `affected`              ↔ `eyt7438Changes4aFullRule inp ∧ 2023-03-03 ≤ claimDate` -/
theorem eyt7438_4a_full_cohort_characterization
    (inp : RetirementInput) (res : EmeklilikTripleResult)
    (hPath : inp.path = .full)
    (hStatus : determinedStatusOf inp = .s4a)
    (hData : lacksLast7YearsData inp .law2829Last7Years = false)
    (hEval : evalEmeklilikTemporalDiff .law7438_eyt inp = some res) :
    ((res.diffClass = .unchanged ∨ res.diffClass = .transitionalDivergent) ↔ ¬ eyt7438Changes4aFullRule inp) ∧
    (res.diffClass = .transitionalProtected ↔
      eyt7438Changes4aFullRule inp ∧ dateLt inp.claimDate dateEytEffective = true) ∧
    (res.diffClass = .outcomeChanged ↔
      eyt7438Changes4aFullRule inp ∧ dateLe dateEytEffective inp.claimDate = true) := by
  unfold evalEmeklilikTemporalDiff at hEval
  by_cases hV : (!isValidDiffDate inp.birthDate || !isValidDiffDate inp.firstInsuranceDate ||
      !isValidDiffDate inp.premiumFulfillmentDate || !isValidDiffDate inp.claimDate) = true
  · simp [hV] at hEval
  · by_cases hO : (!diffDateLe inp.birthDate inp.firstInsuranceDate ||
        !diffDateLe inp.firstInsuranceDate inp.premiumFulfillmentDate ||
        !diffDateLe inp.premiumFulfillmentDate inp.claimDate) = true
    · simp [hV, hO] at hEval
    · simp only [hV, hO, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEval
      subst hEval
      have hClaimNoContra : dateLt inp.claimDate inp.premiumFulfillmentDate = false := by
        have hFC : diffDateLe inp.premiumFulfillmentDate inp.claimDate = true := by
          cases hfc : diffDateLe inp.premiumFulfillmentDate inp.claimDate <;> simp_all
        unfold diffDateLe diffDateKey at hFC
        unfold dateLt dateKey
        simp only [decide_eq_true_eq] at hFC
        simp only [decide_eq_false_iff_not]
        omega
      let oldFul : SimpleDate :=
        if diffDateLe inp.premiumFulfillmentDate ⟨2023, 3, 2⟩ then inp.premiumFulfillmentDate else ⟨2023, 3, 2⟩
      let newFul : SimpleDate :=
        if diffDateLe inp.premiumFulfillmentDate ⟨2023, 3, 3⟩ then inp.premiumFulfillmentDate else ⟨2023, 3, 3⟩
      let oldInp : RetirementInput := { inp with claimDate := ⟨2023, 3, 2⟩, premiumFulfillmentDate := oldFul }
      let newInp : RetirementInput := { inp with claimDate := ⟨2023, 3, 3⟩, premiumFulfillmentDate := newFul }
      have hOldCore := emekRuleCore_4a_full oldInp hPath hStatus hData (clampFulfill_le_snap inp.premiumFulfillmentDate ⟨2023, 3, 2⟩)
      have hNewCore := emekRuleCore_4a_full newInp hPath hStatus hData (clampFulfill_le_snap inp.premiumFulfillmentDate ⟨2023, 3, 3⟩)
      have hAppCore := emekRuleCore_4a_full inp hPath hStatus hData hClaimNoContra
      have hOldEyt : dateLe dateEytEffective ⟨2023, 3, 2⟩ = false := by decide
      have hNewEyt : dateLe dateEytEffective ⟨2023, 3, 3⟩ = true := by decide
      have hOldStep := age5510M28Step_pre2036_eq inp.gender oldFul
        (by
          unfold oldFul
          by_cases h : diffDateLe inp.premiumFulfillmentDate ⟨2023, 3, 2⟩ = true
          · simp only [h, ↓reduceIte]
            unfold diffDateLe diffDateKey at h; simp only [decide_eq_true_eq] at h; omega
          · simp [h])
      have hNewStep := age5510M28Step_pre2036_eq inp.gender newFul
        (by
          unfold newFul
          by_cases h : diffDateLe inp.premiumFulfillmentDate ⟨2023, 3, 3⟩ = true
          · simp only [h, ↓reduceIte]
            unfold diffDateLe diffDateKey at h; simp only [decide_eq_true_eq] at h; omega
          · simp [h])
      change
        ((classifyTriple (emekRuleCore (summarizeEmeklilik (computeRetirement oldInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement newInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement inp))) = .unchanged ∨
          classifyTriple (emekRuleCore (summarizeEmeklilik (computeRetirement oldInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement newInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement inp))) = .transitionalDivergent) ↔ _) ∧
        (classifyTriple (emekRuleCore (summarizeEmeklilik (computeRetirement oldInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement newInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement inp))) = .transitionalProtected ↔ _) ∧
        (classifyTriple (emekRuleCore (summarizeEmeklilik (computeRetirement oldInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement newInp)))
          (emekRuleCore (summarizeEmeklilik (computeRetirement inp))) = .outcomeChanged ↔ _)
      rw [hOldCore, hNewCore, hAppCore]
      have hEffOld : effectiveStartDateOf oldInp = effectiveStartDateOf inp := rfl
      have hEffNew : effectiveStartDateOf newInp = effectiveStartDateOf inp := rfl
      have hPerOld : insurancePeriodStartOf oldInp = insurancePeriodStartOf inp := rfl
      have hPerNew : insurancePeriodStartOf newInp = insurancePeriodStartOf inp := rfl
      rw [hEffOld, hEffNew, hPerOld, hPerNew]
      cases hCoh : classifyCohort (effectiveStartDateOf inp) with
      | mid1999To2008Apr30 =>
        have hNotEyt : ¬ eyt7438Changes4aFullRule inp := by unfold eyt7438Changes4aFullRule; simp [hCoh]
        simp [oldInp, newInp, classifyTriple, hNotEyt]
      | post2008May1 =>
        have hNotEyt : ¬ eyt7438Changes4aFullRule inp := by unfold eyt7438Changes4aFullRule; simp [hCoh]
        dsimp only [oldInp, newInp]
        rw [hOldStep, hNewStep]
        by_cases hStep : age5510M28Step inp.gender inp.premiumFulfillmentDate =
            (if inp.gender = Gender.female then 58 else 60)
        · simp [classifyTriple, hNotEyt, hStep]
        · simp [classifyTriple, hNotEyt, hStep]
      | pre1999Sep8 =>
        dsimp only [oldInp, newInp]
        rw [hOldEyt, hNewEyt]
        have hPreIff := table506Gecici81AB_fst_isSome_iff_not_81A inp.gender (insurancePeriodStartOf inp)
        cases h81A : is506Gecici81A inp.gender (insurancePeriodStartOf inp) with
        | true =>
          have hNotEyt : ¬ eyt7438Changes4aFullRule inp := eyt7438_gecici81A_unaffected inp h81A
          have hPreNone : (table506Gecici81AB inp.gender (insurancePeriodStartOf inp)).1 = none := by
            cases hT : (table506Gecici81AB inp.gender (insurancePeriodStartOf inp)).1 with
            | none => rfl
            | some a =>
              have hS : (some a).isSome = true := rfl
              rw [← hT] at hS
              have := hPreIff.mp hS
              simp [h81A] at this
          simp [hPreNone, classifyTriple, hNotEyt]
        | false =>
          have hEyt : eyt7438Changes4aFullRule inp := ⟨hCoh, h81A⟩
          have hPreSome : (table506Gecici81AB inp.gender (insurancePeriodStartOf inp)).1.isSome = true :=
            hPreIff.mpr h81A
          cases hT : (table506Gecici81AB inp.gender (insurancePeriodStartOf inp)).1 with
          | none => simp [hT] at hPreSome
          | some preAge =>
            by_cases hClaimEyt : dateLe dateEytEffective inp.claimDate = true
            · have hNotLt : dateLt inp.claimDate dateEytEffective = false := by
                unfold dateLe at hClaimEyt; unfold dateLt
                simp only [decide_eq_true_eq] at hClaimEyt; simp only [decide_eq_false_iff_not]; omega
              simp [hClaimEyt, hNotLt, classifyTriple, hEyt]
            · have hClaimFalse : dateLe dateEytEffective inp.claimDate = false := Bool.eq_false_iff.mpr hClaimEyt
              have hLt : dateLt inp.claimDate dateEytEffective = true := by
                unfold dateLe at hClaimFalse; unfold dateLt
                simp only [decide_eq_false_iff_not] at hClaimFalse; simp only [decide_eq_true_eq]; omega
              simp [hClaimFalse, hLt, classifyTriple, hEyt]

end TrLaw.CohortCharacterization

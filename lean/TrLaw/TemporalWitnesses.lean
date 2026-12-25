/-
  TrLaw/TemporalWitnesses.lean
  Zamansal Kanun Degisikligi Etki Analizi: Evrensel Sinif Teoremleri (`∀ x, ...`)
  ve Z3/SMT Tarafindan Bulunan Tum Somut Taniklarin Kapali Lean 4 Kanitlari (`by decide`).

  Not:
    - Hicbir esdegerlik/degisimsizlik iddiasi yalniz SMT `UNSAT` ciktisina dayanmaz;
      evrensel siniflar asagida dogrudan Lean 4 cekirdeginde kanitlanir.
    - Yayinlanan her somut tanik (`WIT-*`), otantik Lean fonksiyonlari ve `TrLaw.TemporalDiff`
      uzerinden `by decide` ile bagimsiz olarak dogrulanir (sifir `sorry`, sifir ozel aksiyom).
-/

import TrLaw.TemporalDiff

namespace TrLaw.TemporalWitnesses

open TrLaw.Iyuk
open TrLaw.Codes.Tck5237
open TrLaw.Codes.Infaz5275
open TrLaw.Codes.Emeklilik5510
open TrLaw.Codes.Gvk193
open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.PartialClaimAmendmentDefeasible
open TrLaw.InstitutionSuccession
open TrLaw.TemporalDiff

/-! ### 1. Evrensel Etki ve Degisimsizlik Sinifi Teoremleri (`∀ x, ...`) -/

/-- Evrensel degisimsizlik 1 (TCK m. 31): 12 yas alti ve 18 yas ve uzerindeki faillerde
    5237 ilk metni (2005), 5377/5 (2005) ve 7593/2 (2026) surumlerinin ucu de her temel ceza
    ve indirim kombinasyonu icin birebir ayni cezayi uretir. -/
theorem tck31_adult_and_under12_invariant_across_all_versions
    (baseDays age q : Nat) (att aid m62 f4 : Bool)
    (hOutside : age < 12 ∨ 18 ≤ age) :
    computePenaltyDaysForVersion .v2005_original baseDays age att q aid m62 f4 =
      computePenaltyDaysForVersion .v2005_5377 baseDays age att q aid m62 f4 ∧
    computePenaltyDaysForVersion .v2005_5377 baseDays age att q aid m62 f4 =
      computePenaltyDaysForVersion .v2026_7593 baseDays age att q aid m62 f4 := by
  unfold computePenaltyDaysForVersion applyAgeReductionForVersion applyAgeReduction
  rcases hOutside with h12 | h18
  · simp [h12]
  · have hNot12 : ¬ (age < 12) := by omega
    have hNot15 : ¬ (age < 15) := by omega
    have hNot18 : ¬ (age < 18) := by omega
    simp [hNot12, hNot15, hNot18]

/-- Evrensel etki sinifi 2 (TCK m. 31 + 7593/2): 15-17 yas grubunda, olagan rejimde (`f4 = false`),
    temel ceza en az `18 * 365 + 2` (`6.572`) gunse (`(6571 * 2) / 3 = 4380 = 12 * 365` tavanina
    esittir), 7593/2 degisikligi (12 yil -> 15 yil tavan artisi) cezayi KESIN olarak artirir. -/
theorem tck31_law7593_strict_increase_class_15to17
    (baseDays age : Nat)
    (hLo : 15 ≤ age) (hHi : age < 18) (hBase : 18 * 365 + 2 ≤ baseDays) :
    computePenaltyDaysForVersion .v2005_5377 baseDays age false 2 false false false <
      computePenaltyDaysForVersion .v2026_7593 baseDays age false 2 false false false := by
  unfold computePenaltyDaysForVersion applyAttempt applyAiding applyDiscretionaryM62
    applyAgeReductionForVersion applyAgeReduction TrLaw.Codes.Tck5237.daysPerYear
  have hNot12 : ¬ (age < 12) := by omega
  have hNot15 : ¬ (age < 15) := by omega
  simp only [Bool.not_false, ↓reduceIte, hNot12, hNot15, hHi, Bool.false_eq_true, Nat.min_def]
  split <;> split <;> omega

/-- Evrensel etki sinifi 3 (TCK m. 31 + 5377/5): 12-14 yas grubunda temel ceza en az 6 gunse,
    8/7/2005 tarihli 5377/5 degisikligi (2/3 indirim + 6 yil tavan -> 1/2 indirim + 7 yil tavan)
    cezayi KESIN olarak artirir. -/
theorem tck31_law5377_strict_increase_class_12to14
    (baseDays age : Nat)
    (hLo : 12 ≤ age) (hHi : age < 15) (hBase : 6 ≤ baseDays) :
    computePenaltyDaysForVersion .v2005_original baseDays age false 2 false false false <
      computePenaltyDaysForVersion .v2005_5377 baseDays age false 2 false false false := by
  unfold computePenaltyDaysForVersion applyAttempt applyAiding applyDiscretionaryM62
    applyAgeReductionForVersion TrLaw.Codes.Tck5237.daysPerYear
  have hNot12 : ¬ (age < 12) := by omega
  simp only [Bool.not_false, ↓reduceIte, hNot12, hHi, Bool.false_eq_true, Nat.min_def]
  split <;> split <;> omega

/-- Evrensel gecis korumasi 4 (HMK 7589 Gecici m. 1/10): 31.07.2026'dan once acilan her gecerli
    HMK m. 107 belirsiz alacak davasi, degerlendirme tarihi 7589 sonrasinda olsa dahi eski m. 107
    rejiminde izinli (`.sat`) kalir. -/
theorem hmk7589_gecici1_10_preserves_all_pre_cutoff_m107
    (filingDate evalDate : SimpleDate) (pending actComp : TriBool)
    (hFVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate filingDate = true)
    (hEVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate evalDate = true)
    (hOrd  : lexDateLe filingDate evalDate = true)
    (hPre  : lexDateLt filingDate law7589CutoffDate = true) :
    let res := evalTemporalRegime {
      filingDate := filingDate
      evaluationDate := evalDate
      filingForm := .unquantifiedM107
      pendingAtCutoff := pending
      actCompletedBefore7589Cutoff := actComp
    }
    res.disposition = .pre7589LegacyM107Allowed ∧
    res.legacyM107Allowed = true ∧
    res.verdict.status = .sat := by
  have hNotGe : lexDateLe law7589CutoffDate filingDate = false := by
    unfold lexDateLt law7589CutoffDate at hPre
    unfold lexDateLe law7589CutoffDate
    cases filingDate with | mk fy fm fd =>
    dsimp only at hPre ⊢
    by_cases hy : fy = 2026
    · subst hy
      by_cases hm : fm = 7
      · subst hm
        simp_all
      · have hne1 : (fm != 7) = true := by simp [hm]
        have hne2 : (7 != fm) = true := by simp [Ne.symm hm]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hne1, hne2] at hPre ⊢
        simp only [decide_eq_true_eq] at hPre
        simp only [decide_eq_false_iff_not]
        omega
    · have hne1 : (fy != 2026) = true := by simp [hy]
      have hne2 : (2026 != fy) = true := by simp [Ne.symm hy]
      simp only [hne1, hne2, ↓reduceIte] at hPre ⊢
      simp only [decide_eq_true_eq] at hPre
      simp only [decide_eq_false_iff_not]
      omega
  unfold evalTemporalRegime
  simp [hFVal, hEVal, hOrd, hNotGe, Verdict.mkSat]

/-- Evrensel etki sinifi 5 (HMK 7589/19): 31.07.2026 ve sonrasinda acilan her gecerli
    HMK m. 107 belirsiz alacak davasi mulga oldugundan ihlal (`.viol`) uretir. -/
theorem hmk7589_repeals_all_post_cutoff_m107
    (filingDate evalDate : SimpleDate) (pending actComp : TriBool)
    (hFVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate filingDate = true)
    (hEVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate evalDate = true)
    (hOrd  : lexDateLe filingDate evalDate = true)
    (hPost : lexDateLe law7589CutoffDate filingDate = true) :
    let res := evalTemporalRegime {
      filingDate := filingDate
      evaluationDate := evalDate
      filingForm := .unquantifiedM107
      pendingAtCutoff := pending
      actCompletedBefore7589Cutoff := actComp
    }
    res.disposition = .post7589M107Repealed ∧
    res.legacyM107Allowed = false ∧
    res.verdict.status = .viol := by
  unfold evalTemporalRegime
  simp [hFVal, hEVal, hOrd, hPost, Verdict.mkViol]

/-- Evrensel degisimsizlik 6 (HMK 7589): Tam eda davasi (`fullClaim`) 7589 sinirinin
    oncesinde de sonrasinda da her gecerli tarih ikilisinde `.sat` kalir. -/
theorem hmk7589_full_claim_invariant_across_cutoff
    (filingDate evalDate : SimpleDate) (pending actComp : TriBool)
    (hFVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate filingDate = true)
    (hEVal : TrLaw.Reasoning.PartialClaimAmendmentDefeasible.isValidSimpleDate evalDate = true)
    (hOrd  : lexDateLe filingDate evalDate = true) :
    (evalTemporalRegime {
      filingDate := filingDate
      evaluationDate := evalDate
      filingForm := .fullClaim
      pendingAtCutoff := pending
      actCompletedBefore7589Cutoff := actComp
    }).verdict.status = .sat := by
  unfold evalTemporalRegime
  by_cases hCut : lexDateLe law7589CutoffDate filingDate = true
  · simp [hFVal, hEVal, hOrd, hCut, Verdict.mkSat]
  · simp [hFVal, hEVal, hOrd, hCut, Verdict.mkSat]

/-- Evrensel etki sinifi 7 (5275 + 7242/48): Genel suclarda, tekerrursuz ve orgutsuz
    en az 5 gunluk her sureli hapiste 7242 sayili Kanun kosullu saliverilme suresini
    2/3'ten 1/2'ye kesin olarak dusurur (`days = 4` icin tamsayi bolmesi her iki oranda da 2'dir). -/
theorem infaz7242_general_offense_cr_strictly_reduced
    (days : Nat) (hGe5 : 5 ≤ days) :
    determinateCrUnderVersion .v2014_6545 days .general false false .none = some ((days * 2) / 3) ∧
    determinateCrUnderVersion .v2020_7242 days .general false false .none = some (days / 2) ∧
    days / 2 < (days * 2) / 3 := by
  refine ⟨?_, ?_, by omega⟩
  · simp [determinateCrUnderVersion, effectiveRecidivism, baseRatioUnderVersion, applyRatio, ratioTwoThirds]
  · simp [determinateCrUnderVersion, effectiveRecidivism, baseRatioUnderVersion, applyRatio, ratioHalf]

/-- Evrensel degisimsizlik 8 (5275 + 7242): Yetiskin 3713 teror suclarinda (tekerrursuz)
    kosullu saliverilme orani 7242 oncesinde de sonrasinda da 3/4 olarak degismez. -/
theorem infaz7242_terrorism_adult_cr_invariant (days : Nat) :
    determinateCrUnderVersion .v2014_6545 days .terrorism3713 false false .none =
      determinateCrUnderVersion .v2020_7242 days .terrorism3713 false false .none := by
  simp [determinateCrUnderVersion, effectiveRecidivism, baseRatioUnderVersion, applyRatio, ratioThreeQuarters]

/-- Evrensel etki sinifi 9 (5275 + 7550/14): Yetiskin 2. tekerrur hukumlulerinde 7550 oncesinde
    kosullu saliverilme tamamen yasak (`none`) iken 7550 sonrasinda her suc sinifi ve her sureli
    hapis icin 3/4 kosullu saliverilme acilir (`isSome = true`). -/
theorem infaz7550_second_recidivism_unlocks_cr
    (days : Nat) (c : OffenseClass) (inOrg : Bool) :
    determinateCrUnderVersion .v2020_7242 days c false inOrg .second = none ∧
    (determinateCrUnderVersion .v2025_7550 days c false inOrg .second).isSome = true := by
  simp [determinateCrUnderVersion, effectiveRecidivism]

/-- Evrensel degisimsizlik 10 (5510 2024 Gecici m. 95 isveren prim destegi kontrolu):
    2024'te yalniz isveren 5 puanlik SGDP prim destegine iliskin duzenleme yapildigi icin
    `2024-08-01` ile `2024-09-02` talep tarihleri arasinda hicbir sigortalinin kanuni yas sarti,
    gereken prim gunu, sigortalilik suresi, EYT uygulamasi veya 7538 oncesi vergi indirimi
    rejimi degismez! -/
theorem emeklilik_2024_gecici95_employer_subsidy_invariance (inp : RetirementInput) :
    let rAug := computeRetirement { inp with claimDate := ⟨2024, 8, 1⟩ }
    let rSep := computeRetirement { inp with claimDate := ⟨2024, 9, 2⟩ }
    rAug.statutoryAgeYears = rSep.statutoryAgeYears ∧
    rAug.requiredPremiumDays = rSep.requiredPremiumDays ∧
    rAug.requiredInsuranceYears = rSep.requiredInsuranceYears ∧
    rAug.eytApplies = rSep.eytApplies ∧
    rAug.pre7538TaxRegimeApplied = rSep.pre7538TaxRegimeApplied := by
  unfold computeRetirement
  dsimp only
  have hEytAug : dateLe dateEytEffective ⟨2024, 8, 1⟩ = true := by decide
  have hEytSep : dateLe dateEytEffective ⟨2024, 9, 2⟩ = true := by decide
  have h7538Aug : dateLe dateLaw7538Eff ⟨2024, 8, 1⟩ = false := by decide
  have h7538Sep : dateLe dateLaw7538Eff ⟨2024, 9, 2⟩ = false := by decide
  have hOctAug : ∀ (c : Prop) [Decidable c],
      dateLt ⟨2024, 8, 1⟩ (if c then date2008Oct15 else date2008Oct1) = false := by
    intro c _; split <;> decide
  have hOctSep : ∀ (c : Prop) [Decidable c],
      dateLt ⟨2024, 9, 2⟩ (if c then date2008Oct15 else date2008Oct1) = false := by
    intro c _; split <;> decide
  simp only [hEytAug, hEytSep, h7538Aug, h7538Sep, hOctAug, hOctSep]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Evrensel etki sinifi 11 (193 GVK m. 23/18 2025 vs 2026 — kesin tam sayi alt siniri):
    En yuksek ucretli isverenden alinan yillik matrah 2025 tam sayi bolme esigi olan `265.260 TL`
    ve uzerinde, 2026 asgari ucret matrahina kadar (`<= 336.906 TL`) ise 2026 tarifesinde
    odenecek vergi 0 TL olup 2025'ten KESIN olarak dusuktur (`265.256-265.259 TL` araliginda
    2025 vergisi tam sayi bolmesiyle 0 TL kalir). -/
theorem gvk193_2025_vs_2026_strict_saving_in_min_wage_band
    (income : Nat)
    (hLo : 265260 ≤ income)
    (hHi : income ≤ minWageAnnualBase2026) :
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 income true true = 0 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 income true true <
      computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 income true true := by
  have hZero2026 : computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 income true true = 0 :=
    wage_tax_zero_up_to_min_wage tariff2026Wage minWageAnnualBase2026 income hHi
  refine ⟨hZero2026, ?_⟩
  rw [hZero2026]
  unfold computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints computeTax
  simp only [Bool.and_self, ↓reduceIte]
  have hMin : income.min minWageAnnualBase2025 = minWageAnnualBase2025 := by
    unfold minWageAnnualBase2025 at *
    simp only [Nat.min_def]
    split <;> omega
  rw [hMin, taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
  unfold tariff2025Wage minWageAnnualBase2025 at *
  dsimp only at *
  omega

/-- Evrensel degisimsizlik 13 (193 GVK m. 23/18): 2025 asgari ucret matrahina kadar
    (`<= 265.256 TL`) tek/en yuksek isverenden alinan ucretlerde hem 2025 hem 2026
    odenecek vergisi 0 TL'dir (brut vergi/istisna 158.000 TL ustunde farklilassa da). -/
theorem gvk193_wage_below_2025_min_wage_both_zero
    (income : Nat) (hLe : income ≤ minWageAnnualBase2025) :
    computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 income true true = 0 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 income true true = 0 := by
  have h2026 : income ≤ minWageAnnualBase2026 := by
    unfold minWageAnnualBase2025 minWageAnnualBase2026 at *
    omega
  exact ⟨wage_tax_zero_up_to_min_wage tariff2025Wage minWageAnnualBase2025 income hLe,
         wage_tax_zero_up_to_min_wage tariff2026Wage minWageAnnualBase2026 income h2026⟩

/-- Evrensel degisimsizlik 14 (TCK m. 31/4 katalog siniri): Katalog disi suclarda (`.digerSuc`)
    hakimin m. 31/4 takdir tercihi (`false` vs `true`) hicbir surumde ve hicbir yas/ceza
    girdisinde sonucu degistirmez. -/
theorem tck31_non_catalog_judge_f4_choice_invariant
    (v : Tck31Version) (inp : TckSentencingInput)
    (hNonCat : inp.offense = .digerSuc) :
    evalTckOutcomeForVersion v { inp with judgeAppliesM31F4 := false } =
      evalTckOutcomeForVersion v { inp with judgeAppliesM31F4 := true } := by
  unfold evalTckOutcomeForVersion effectiveM31F4 isM31F4CatalogOffense
  simp [hNonCat]

/-- Evrensel gecis korumasi 15 (5275 m. 107/5 + 7593/7): 30.03.2020'den sonra ve
    18.08.2026'dan once islenen her sucta cocuk kurum carpani (2, 1) korunur. -/
theorem infaz7593_child_credit_pre_effective_protected
    (c : OffenseClass) (offDate evalDate : SimpleDate)
    (hAfterGec6 : toEpochDay dateGecici6Cutoff < toEpochDay offDate)
    (hPre7593 : toEpochDay offDate < toEpochDay dateLaw7593Effective) :
    childCreditMultipliers c offDate evalDate = (2, 1) := by
  unfold childCreditMultipliers
  have hNotGec6 : ¬ (toEpochDay offDate ≤ toEpochDay dateGecici6Cutoff) := by omega
  simp [hNotGec6, hPre7593]

/-- Evrensel etki sinifi 16 (5275 m. 107/5 + 7593/7): 7593/7 istisna katalogundaki
    (TCK m. 81-83, 102-103, 188, 220) her suc 18.08.2026 ve sonrasinda islenip
    degerlendirildiginde cocuk kurum carpani (2, 1)'den (1, 1)'e duser. -/
theorem infaz7593_child_credit_post_effective_excluded
    (c : OffenseClass) (offDate evalDate : SimpleDate)
    (hExcl : isExcludedFromLaw7593ChildCredit c = true)
    (hPostOff : toEpochDay dateLaw7593Effective ≤ toEpochDay offDate)
    (hPostEval : toEpochDay dateLaw7593Effective ≤ toEpochDay evalDate) :
    childCreditMultipliers c offDate evalDate = (1, 1) := by
  unfold childCreditMultipliers
  have hCut : toEpochDay dateGecici6Cutoff < toEpochDay dateLaw7593Effective := by decide
  have hNotGec6 : ¬ (toEpochDay offDate ≤ toEpochDay dateGecici6Cutoff) := by omega
  have hNotPre : ¬ (toEpochDay offDate < toEpochDay dateLaw7593Effective) := by omega
  simp [hNotGec6, hNotPre, hPostEval, hExcl]

/-- Evrensel degisimsizlik 17 (5275 m. 107/5 + 7593/7): 7593/7 istisna katalogu disindaki
    suclarda (ornegin genel suclar ve TCK m. 104/2-3) 30.03.2020 sonrasi her tarihte
    cocuk kurum carpani (2, 1) olarak degisimsiz kalir. -/
theorem infaz7593_non_excluded_child_credit_invariant
    (c : OffenseClass) (offDate evalDate : SimpleDate)
    (hNotExcl : isExcludedFromLaw7593ChildCredit c = false)
    (hAfterGec6 : toEpochDay dateGecici6Cutoff < toEpochDay offDate) :
    childCreditMultipliers c offDate evalDate = (2, 1) := by
  unfold childCreditMultipliers
  have hNotGec6 : ¬ (toEpochDay offDate ≤ toEpochDay dateGecici6Cutoff) := by omega
  by_cases hPre : toEpochDay offDate < toEpochDay dateLaw7593Effective
  · simp [hNotGec6, hPre]
  · by_cases hEv : toEpochDay evalDate ≥ toEpochDay dateLaw7593Effective
    · simp [hNotGec6, hPre, hEv, hNotExcl]
    · simp [hNotGec6, hPre, hEv]

/-- Evrensel degisimsizlik 18 (5651 Ek m. 3/2 TIB + 7590 m. 27/2-ı): Acikca tarihsel/mulga
    baglamda (`explicitHistoricalOrMulga`) 17.08.2016 sonrasi her gecerli sorgu tarihinde
    eski, yeni ve uygulanabilir sonuclarin ucu de `.sat` / `none` olup degisimsizdir. -/
theorem tib7590_historical_context_invariant_across_cutoff
    (scope : TibScopeKind) (asOfDate : SimpleDate)
    (hVal : isValidDiffDate asOfDate = true)
    (hGe  : diffDateLe tibAbolitionDate asOfDate = true) :
    evalTibTemporalDiff scope .explicitHistoricalOrMulga asOfDate =
    some {
      oldOutcome := { resolvedSuccessor := none, subjectScope := scope.toScopeString, verdictStatus := .sat }
      newOutcome := { resolvedSuccessor := none, subjectScope := scope.toScopeString, verdictStatus := .sat }
      applicableOutcome := { resolvedSuccessor := none, subjectScope := scope.toScopeString, verdictStatus := .sat }
      diffClass := .unchanged
    } := by
  have hCalAsOf : TrLaw.BillPreAudit.isValidCalendarDate asOfDate = true := by
    cases asOfDate with | mk y m d =>
    unfold isValidDiffDate at hVal
    unfold TrLaw.BillPreAudit.isValidCalendarDate
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hVal ⊢
    obtain ⟨⟨⟨⟨⟨hy1, hy2⟩, hm1⟩, hm2⟩, hd1⟩, hd2⟩ := hVal
    have hDim : ∀ k, 1 ≤ k → k ≤ 12 →
        TrLaw.BillPreAudit.daysInMonth y k = TrLaw.Iyuk.daysInMonth y k := by
      intro k hk1 hk2
      unfold TrLaw.BillPreAudit.daysInMonth TrLaw.Iyuk.daysInMonth
        TrLaw.BillPreAudit.isLeapYear TrLaw.Iyuk.isLeapYear
      match k with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | 0 => omega
      | _ + 13 => omega
    refine ⟨⟨⟨⟨by omega, hm1⟩, hm2⟩, hd1⟩, by rw [hDim m hm1 hm2]; exact hd2⟩
  have hCalOld : TrLaw.BillPreAudit.isValidCalendarDate ⟨2026, 7, 30⟩ = true := by decide
  have hCalNew : TrLaw.BillPreAudit.isValidCalendarDate ⟨2026, 7, 31⟩ = true := by decide
  have hTrsValid : tibTransitions.any (fun tr => !isValidTransitionRecord tr) = false := by decide
  unfold evalTibTemporalDiff
  simp [hVal, hGe, evalInstitutionMention, hCalAsOf, hCalOld, hCalNew, hTrsValid, Verdict.mkSat, classifyTriple]

/-- Evrensel degisimsizlik 12 (193 GVK m. 103): Ilk %15 dilim siniri (`<= 158000` TL) icindeki
    ucret disi gelirlerde 2025 ve 2026 tarifeleri birebir ayni gelir vergisini uretir. -/
theorem gvk193_non_wage_first_bracket_invariant
    (income : Nat) (hLe : income ≤ 158000) :
    computeTax tariff2025NonWage income = computeTax tariff2026NonWage income := by
  unfold computeTax
  rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
  unfold tariff2025NonWage tariff2026NonWage
  dsimp only
  rw [Nat.sub_eq_zero_of_le hLe,
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide)),
      Nat.sub_eq_zero_of_le (Nat.le_trans hLe (by decide))]

/-! ### 2. Yayinlanan 21 Somut Tanigin Tek-Kaynak Girdileri ve Kapali Lean 4 Kanitlari (`by decide`) -/

/-- WIT-TCK-01 (Gecis korumali): 7/7/2005 sucu (13 yas, 20 yil temel), 8/7/2005 karari.
    5377/5 tavani 6 yildan 7 yila cikarsa da TCK m. 7/2 2005 ilk metnini (2.190 gun) korur. -/
theorem witness_tck_01_law5377_transitional_protected :
    evalTckTemporalDiff .law5377_2005
      { baseDays := 20 * 365, age := 13, offense := .digerSuc, culpability12to14 := .present }
      ⟨2005, 7, 7⟩ ⟨2005, 7, 8⟩ =
    some {
      oldOutcome := .computed (6 * 365)
      newOutcome := .computed (7 * 365)
      applicableOutcome := .computed (6 * 365)
      appliedVersion := some .v2005_original
      harsherBlockedByM7_2 := true
      diffClass := .transitionalProtected
    } := by decide

/-- WIT-TCK-02 (Sonuc degisti): 8/7/2005 sucu (16 yas, 24 yil temel), 10/1/2006 karari.
    5377/5 yururluk gununde islendigi icin yeni 12 yil tavani (4.380 gun) uygulanir. -/
theorem witness_tck_02_law5377_outcome_changed :
    evalTckTemporalDiff .law5377_2005
      { baseDays := 24 * 365, age := 16, offense := .digerSuc, culpability12to14 := .present }
      ⟨2005, 7, 8⟩ ⟨2006, 1, 10⟩ =
    some {
      oldOutcome := .computed (8 * 365)
      newOutcome := .computed (12 * 365)
      applicableOutcome := .computed (12 * 365)
      appliedVersion := some .v2005_5377
      harsherBlockedByM7_2 := false
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-TCK-03 (Gecis korumali): 17/8/2026 sucu (7593/2 RG yayimindan 1 gun once, 16 yas,
    TCK m. 87/4 neticesi sebebiyle agirlasmis yaralama sonucu olum: 12-18 yil sureli hapis),
    1/10/2026 karari. 7593/2 18 yil (6.570 gun) uretse de TCK m. 7/2 5377/5 tavanini (4.380 gun) korur. -/
theorem witness_tck_03_law7593_transitional_protected :
    evalTckTemporalDiff .law7593_2026
      { baseDays := 18 * 365, age := 16, offense := .neticesiAgirYaralamaM87_4,
        culpability12to14 := .present, judgeAppliesM31F4 := true }
      ⟨2026, 8, 17⟩ ⟨2026, 10, 1⟩ =
    some {
      oldOutcome := .computed (12 * 365)
      newOutcome := .computed (18 * 365)
      applicableOutcome := .computed (12 * 365)
      appliedVersion := some .v2005_5377
      harsherBlockedByM7_2 := true
      diffClass := .transitionalProtected
    } := by decide

/-- WIT-TCK-04 (Sonuc degisti): 18/8/2026 sucu (7593/2 RG yururluk gunu, 16 yas,
    TCK m. 87/4 18 yil temel sureli hapis), 1/10/2026 karari. Yeni rejim uygulanir:
    4.380 gunden (12 yil) 6.570 gune (18 yil) cikar. -/
theorem witness_tck_04_law7593_outcome_changed :
    evalTckTemporalDiff .law7593_2026
      { baseDays := 18 * 365, age := 16, offense := .neticesiAgirYaralamaM87_4,
        culpability12to14 := .present, judgeAppliesM31F4 := true }
      ⟨2026, 8, 18⟩ ⟨2026, 10, 1⟩ =
    some {
      oldOutcome := .computed (12 * 365)
      newOutcome := .computed (18 * 365)
      applicableOutcome := .computed (18 * 365)
      appliedVersion := some .v2026_7593
      harsherBlockedByM7_2 := false
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-TCK-05 (Degisimsiz kontrol): 12-14 yas grubunda kusur yetenegi yoksa (`.absent`),
    TCK m. 87/4 katalog sucunda dahi 7593/2 ceza sorumsuzlugu sonucunu degistirmez. -/
theorem witness_tck_05_culpability_absent_unchanged :
    evalTckTemporalDiff .law7593_2026
      { baseDays := 18 * 365, age := 14, offense := .neticesiAgirYaralamaM87_4,
        culpability12to14 := .absent, judgeAppliesM31F4 := true }
      ⟨2026, 8, 18⟩ ⟨2026, 10, 1⟩ =
    some {
      oldOutcome := .noCriminalLiability
      newOutcome := .noCriminalLiability
      applicableOutcome := .noCriminalLiability
      appliedVersion := none
      harsherBlockedByM7_2 := false
      diffClass := .unchanged
    } := by decide

/-- WIT-HMK-01 (Gecis korumali): 30.07.2026'da (7589 sinirindan 1 gun once) acilan HMK m. 107
    belirsiz alacak davasi, 7589 Gecici m. 1/10 uyarinca eski rejimde `.sat` kalir. -/
theorem witness_hmk_01_gecici1_10_transitional_protected :
    (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .filingOnly
      ⟨2026, 7, 30⟩ ⟨2026, 7, 30⟩ ⟨2026, 9, 1⟩ .yes (some 0)).map
      (fun r => (r.oldOutcome.verdictStatus, r.newOutcome.verdictStatus,
                 r.applicableOutcome.verdictStatus, r.diffClass)) =
    some (.sat, .viol, .sat, .transitionalProtected) := by decide

/-- WIT-HMK-02 (Sonuc degisti): 31.07.2026'da (7589/19 yururluk gunu) acilan HMK m. 107
    belirsiz alacak davasi mulga oldugundan `.viol` uretir. -/
theorem witness_hmk_02_m107_repeal_outcome_changed :
    (evalHmkTemporalDiff r_separateRights .unquantifiedM107 .filingOnly
      ⟨2026, 7, 31⟩ ⟨2026, 7, 31⟩ ⟨2026, 9, 1⟩ .no (some 0)).map
      (fun r => (r.oldOutcome.verdictStatus, r.newOutcome.verdictStatus,
                 r.applicableOutcome.verdictStatus, r.diffClass)) =
    some (.sat, .viol, .viol, .outcomeChanged) := by decide

/-- WIT-HMK-03 (Sonuc degisti — ayri haklar yorumu): 01.05.2026'da acilan kismi davada
    daha once 1 islah yapmis davaci, 10.08.2026'da HMK m. 109/4 artirimi istediginde
    `r_separateRights` altinda HMK m. 448/1 derhal uygulamasiyla `.sat` kazanir. -/
theorem witness_hmk_03_m109_4_separate_rights_outcome_changed :
    (evalHmkTemporalDiff r_separateRights .partialM109 .m109_4Increase
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .no (some 1) HmkSubstantiveFacts.allMet).map
      (fun r => (r.oldOutcome.verdictStatus, r.newOutcome.verdictStatus,
                 r.applicableOutcome.verdictStatus, r.diffClass)) =
    some (.viol, .sat, .sat, .outcomeChanged) := by decide

/-- WIT-HMK-04 (Degisimsiz — ortak butce yorumu): Ayni olayda `r_sharedBudget` yorumunda
    onceki islah tek defalik butceyi tukettigi icin sonuc `.viol` olarak degismez. -/
theorem witness_hmk_04_m109_4_shared_budget_unchanged :
    (evalHmkTemporalDiff r_sharedBudget .partialM109 .m109_4Increase
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .no (some 1) HmkSubstantiveFacts.allMet).map
      (fun r => (r.oldOutcome.verdictStatus, r.newOutcome.verdictStatus,
                 r.applicableOutcome.verdictStatus, r.diffClass)) =
    some (.viol, .viol, .viol, .unchanged) := by decide

/-- WIT-INFAZ-01 (Sonuc degisti — 7242 + Gecici m. 6 [30.03.2020]): 10 yil (3.650 gun) genel suc,
    suc tarihi 30.03.2020, degerlendirme 15.04.2020: CR 2.433->1.825 gun, DS 365->1.095 gun,
    net kurum 2.068->730 gun (1.338 gun dusus). -/
theorem witness_infaz_01_law7242_gecici6_cutoff_included :
    evalInfazTemporalDiff .law7242
      { sentence := .determinate (10 * 365), offense := .general,
        offenseDate := ⟨2020, 3, 30⟩, evaluationDate := ⟨2020, 4, 15⟩ } =
    some {
      oldOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2433,
        appliedDsDays := 365, netPrisonDays := 2068, gecici6Applied := false, law7550FloorApplied := false }
      newOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 1825,
        appliedDsDays := 365, netPrisonDays := 1460, gecici6Applied := false, law7550FloorApplied := false }
      applicableOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 1825,
        appliedDsDays := 1095, netPrisonDays := 730, gecici6Applied := true, law7550FloorApplied := false }
      oldSnapshotOffense := ⟨2020, 3, 30⟩
      oldSnapshotEval := ⟨2020, 4, 14⟩
      newSnapshotOffense := ⟨2020, 4, 15⟩
      newSnapshotEval := ⟨2020, 4, 15⟩
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-INFAZ-02 (Sinir farki — 31.03.2020 Gecici m. 6 disi): Ayni suc 1 gun sonra (31.03.2020)
    islendiginde 7242 1/2 CR (1.825 gun) uygulanir ama Gecici m. 6 3 yil DS acilmaz (net=1.460 gun). -/
theorem witness_infaz_02_law7242_after_gecici6_cutoff :
    evalInfazTemporalDiff .law7242
      { sentence := .determinate (10 * 365), offense := .general,
        offenseDate := ⟨2020, 3, 31⟩, evaluationDate := ⟨2020, 4, 15⟩ } =
    some {
      oldOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2433,
        appliedDsDays := 365, netPrisonDays := 2068, gecici6Applied := false, law7550FloorApplied := false }
      newOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 1825,
        appliedDsDays := 365, netPrisonDays := 1460, gecici6Applied := false, law7550FloorApplied := false }
      applicableOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 1825,
        appliedDsDays := 365, netPrisonDays := 1460, gecici6Applied := false, law7550FloorApplied := false }
      oldSnapshotOffense := ⟨2020, 3, 31⟩
      oldSnapshotEval := ⟨2020, 4, 14⟩
      newSnapshotOffense := ⟨2020, 4, 15⟩
      newSnapshotEval := ⟨2020, 4, 15⟩
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-INFAZ-03 (Degisimsiz kontrol — 3713 teror): Yetiskin 3713 teror sucunda 7242 degisikligi
    CR (2.737 gun), DS (365 gun) ve net kurum gununu (2.372 gun) degistirmez. -/
theorem witness_infaz_03_law7242_terrorism_unchanged :
    evalInfazTemporalDiff .law7242
      { sentence := .determinate (10 * 365), offense := .terrorism3713,
        offenseDate := ⟨2020, 3, 30⟩, evaluationDate := ⟨2020, 4, 15⟩ } =
    some {
      oldOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2737,
        appliedDsDays := 365, netPrisonDays := 2372, gecici6Applied := false, law7550FloorApplied := false }
      newOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2737,
        appliedDsDays := 365, netPrisonDays := 2372, gecici6Applied := false, law7550FloorApplied := false }
      applicableOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2737,
        appliedDsDays := 365, netPrisonDays := 2372, gecici6Applied := false, law7550FloorApplied := false }
      oldSnapshotOffense := ⟨2020, 3, 30⟩
      oldSnapshotEval := ⟨2020, 4, 14⟩
      newSnapshotOffense := ⟨2020, 4, 15⟩
      newSnapshotEval := ⟨2020, 4, 15⟩
      diffClass := .unchanged
    } := by decide

/-- WIT-INFAZ-04 (Sonuc degisti — 7550/14 2. tekerrur): 2. tekerrurde 03.06.2025'te yasak olan
    kosullu saliverilme 04.06.2025'te 3/4 oranla (2.737 gun CR, 2.372 gun net) acilir. -/
theorem witness_infaz_04_law7550_second_recidivism_unlocked :
    evalInfazTemporalDiff .law7550
      { sentence := .determinate (10 * 365), offense := .general,
        offenseDate := ⟨2024, 1, 10⟩, evaluationDate := ⟨2025, 6, 4⟩,
        recidivism := .second } =
    some {
      oldOutcome := {
        conditionalReleaseBarred := true, conditionalReleaseCreditDays := 0,
        appliedDsDays := 0, netPrisonDays := 0, gecici6Applied := false, law7550FloorApplied := false }
      newOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2737,
        appliedDsDays := 365, netPrisonDays := 2372, gecici6Applied := false, law7550FloorApplied := true }
      applicableOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 2737,
        appliedDsDays := 365, netPrisonDays := 2372, gecici6Applied := false, law7550FloorApplied := false }
      oldSnapshotOffense := ⟨2024, 1, 10⟩
      oldSnapshotEval := ⟨2025, 6, 3⟩
      newSnapshotOffense := ⟨2025, 6, 4⟩
      newSnapshotEval := ⟨2025, 6, 4⟩
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-INFAZ-05 (Gecis korumali — 7550/13 1/10 taban & Gecici m. 11): 1 yillik (365 gun) genel
    suc 03.06.2025'te (7550'den 1 gun once) islendiginde yeni 1/10 taban (19 gun) uygulanmaz;
    Gecici m. 11 uyarinca net kurum 0 gun kalir. -/
theorem witness_infaz_05_law7550_floor_transitional_protected :
    evalInfazTemporalDiff .law7550
      { sentence := .determinate 365, offense := .general,
        offenseDate := ⟨2025, 6, 3⟩, evaluationDate := ⟨2025, 6, 4⟩ } =
    some {
      oldOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 182,
        appliedDsDays := 182, netPrisonDays := 0, gecici6Applied := false, law7550FloorApplied := false }
      newOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 182,
        appliedDsDays := 163, netPrisonDays := 19, gecici6Applied := false, law7550FloorApplied := true }
      applicableOutcome := {
        conditionalReleaseBarred := false, conditionalReleaseCreditDays := 182,
        appliedDsDays := 182, netPrisonDays := 0, gecici6Applied := false, law7550FloorApplied := false }
      oldSnapshotOffense := ⟨2025, 6, 3⟩
      oldSnapshotEval := ⟨2025, 6, 3⟩
      newSnapshotOffense := ⟨2025, 6, 4⟩
      newSnapshotEval := ⟨2025, 6, 4⟩
      diffClass := .transitionalProtected
    } := by decide

/-- WIT-INFAZ-06 (Gecis korumali — 7593/7 m. 107/5 cocuk 1=2): 17.08.2026'da (7593'ten 1 gun once)
    islenen kasten oldurme sucunda 15 yas alti 500 gunluk kurum suresi 2:1 carpanla korunur
    (eski net=1.568 gun, 7593 yeni net=2.068 gun, uygulanabilir=1.568 gun). -/
theorem witness_infaz_06_law7593_child_credit_protected :
    (evalInfazTemporalDiff .law7593
      { sentence := .determinate (10 * 365), offense := .homicideSimple,
        offenseDate := ⟨2026, 8, 17⟩, evaluationDate := ⟨2026, 8, 18⟩,
        isChildAtOffense := true, daysCapUnder15 := 500 }).map
      (fun r => (r.oldOutcome.netPrisonDays, r.newOutcome.netPrisonDays,
                 r.applicableOutcome.netPrisonDays, r.diffClass)) =
    some (1568, 2068, 1568, .transitionalProtected) := by decide

/-- WIT-INFAZ-07 (Sonuc degisti — 7593/7 m. 107/5 cocuk 1=2 istisnasi): Ayni suc 18.08.2026'da
    (7593 yururluk gunu) islendiginde 2:1 carpan kaldirilir ve net kurum suresi 2.068 gune cikar. -/
theorem witness_infaz_07_law7593_child_credit_excluded :
    (evalInfazTemporalDiff .law7593
      { sentence := .determinate (10 * 365), offense := .homicideSimple,
        offenseDate := ⟨2026, 8, 18⟩, evaluationDate := ⟨2026, 8, 18⟩,
        isChildAtOffense := true, daysCapUnder15 := 500 }).map
      (fun r => (r.oldOutcome.netPrisonDays, r.newOutcome.netPrisonDays,
                 r.applicableOutcome.netPrisonDays, r.diffClass)) =
    some (1568, 2068, 2068, .outcomeChanged) := by decide

/-- WIT-INFAZ-08 (Degisimsiz kontrol — 7593/7 katalog disi TCK m. 104/2-3): Resit olmayanla
    cinsel iliski (m. 104/2-3) 7593/7 istisna listesinde olmadigi icin 18.08.2026'da da 2:1
    carpan korunur ve sonuc degismez. -/
theorem witness_infaz_08_law7593_m104_non_excluded_invariant :
    (evalInfazTemporalDiff .law7593
      { sentence := .determinate (10 * 365), offense := .sexualMinorM104_2_3,
        offenseDate := ⟨2026, 8, 18⟩, evaluationDate := ⟨2026, 8, 18⟩,
        isChildAtOffense := true, daysCapUnder15 := 500 }).map
      (fun r => (r.oldOutcome.netPrisonDays == r.newOutcome.netPrisonDays, r.diffClass)) =
    some (true, .unchanged) := by decide

/-- WIT-EMEK-01 (Sonuc degisti — 7438/1 EYT 03.03.2023): 08.09.1999 oncesi 4/a kadin sigortali
    02.03.2023'te 55 yas engeline takilirken 03.03.2023'te EYT ile yas sartsiz emekli olur. -/
theorem witness_emek_01_eyt_outcome_changed :
    (evalEmeklilikTemporalDiff .law7438_eyt
      { gender := .female, birthDate := ⟨1978, 5, 10⟩, firstInsuranceDate := ⟨1998, 6, 1⟩,
        firstEntryStatus := .s4a, path := .full,
        last7y4a := 2520, total4a := 6000, lastStatus := .s4a,
        premiumFulfillmentDate := ⟨2022, 1, 1⟩, claimDate := ⟨2023, 3, 3⟩ }).map
      (fun r => (r.oldOutcome.eligibleNow, r.oldOutcome.statutoryAgeYears,
                 r.newOutcome.eligibleNow, r.newOutcome.eytApplies,
                 r.applicableOutcome.eligibleNow, r.diffClass)) =
    some (false, some 55, true, true, true, .outcomeChanged) := by decide

/-- WIT-EMEK-02 (Gecis korumali — EYT'den 1 gun once talep): Ayni sigortali 02.03.2023'te
    talep verdiginde EYT henuz yururlukte olmadigindan eski rejim (`eligibleNow = false`) uygulanir. -/
theorem witness_emek_02_eyt_pre_effective_date :
    (evalEmeklilikTemporalDiff .law7438_eyt
      { gender := .female, birthDate := ⟨1978, 5, 10⟩, firstInsuranceDate := ⟨1998, 6, 1⟩,
        firstEntryStatus := .s4a, path := .full,
        last7y4a := 2520, total4a := 6000, lastStatus := .s4a,
        premiumFulfillmentDate := ⟨2022, 1, 1⟩, claimDate := ⟨2023, 3, 2⟩ }).map
      (fun r => (r.oldOutcome.eligibleNow, r.newOutcome.eligibleNow,
                 r.applicableOutcome.eligibleNow, r.diffClass)) =
    some (false, true, false, .transitionalProtected) := by decide

/-- WIT-EMEK-03 (Sonuc degisti — 7538/14 15.01.2025 4/a engellilik): Vergi indirimi belgesi olmayan
    2008 oncesi 4/a %40-49 engelli sigortali 14.01.2025'te `needsTaxDeductionRight` alirken
    15.01.2025'te 7538/14 ile `computed` / `eligibleNow = true` olur. -/
theorem witness_emek_03_law7538_disability_outcome_changed :
    (evalEmeklilikTemporalDiff .law7538_disability
      { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 6, 1⟩,
        firstEntryStatus := .s4a, path := .disability40to49, hasTaxDeductionRight := false,
        last7y4a := 2520, total4a := 4500, lastStatus := .s4a,
        premiumFulfillmentDate := ⟨2024, 1, 1⟩, claimDate := ⟨2025, 1, 15⟩ }).map
      (fun r => (r.oldOutcome.outcomeKind, r.oldOutcome.eligibleNow,
                 r.newOutcome.outcomeKind, r.newOutcome.eligibleNow,
                 r.applicableOutcome.eligibleNow, r.diffClass)) =
    some (.needsTaxDeductionRight, false, .computed, true, true, .outcomeChanged) := by decide

/-- WIT-EMEK-04 (Degisimsiz kontrol — 2024 Gecici m. 95 isveren prim destegi):
    `2024-08-01` ile `2024-09-02` arasinda emeklilik yas/prim/hak sonucu tamamen degisimsizdir. -/
theorem witness_emek_04_2024_subsidy_non_change_control :
    (evalEmeklilikTemporalDiff .law2024_gecici95_control
      { gender := .female, birthDate := ⟨1978, 5, 10⟩, firstInsuranceDate := ⟨1998, 6, 1⟩,
        firstEntryStatus := .s4a, path := .full,
        last7y4a := 2520, total4a := 6000, lastStatus := .s4a,
        premiumFulfillmentDate := ⟨2022, 1, 1⟩, claimDate := ⟨2024, 9, 2⟩ }).map
      (fun r => (r.oldOutcome == r.newOutcome, r.applicableOutcome == r.oldOutcome, r.diffClass)) =
    some (true, true, .unchanged) := by decide

/-- WIT-GVK-01 (Yillik tarife guncellemesi — 300.000 TL ucret): 2025'te 6.949 TL vergi cikarken
    2026 asgari ucret matrahi (336.906 TL) nedeniyle 2026'da odenecek vergi 0 TL'ye duser. -/
theorem witness_gvk_01_2025_vs_2026_min_wage_band :
    evalGvkTemporalDiff 300000 true true 2026 =
    some {
      oldOutcome2025 := { grossTax := 52100, exemptionTax := 45151, payableTax := 6949, netAfterTax := 293051 }
      newOutcome2026 := { grossTax := 50500, exemptionTax := 50500, payableTax := 0, netAfterTax := 300000 }
      applicableOutcome := { grossTax := 50500, exemptionTax := 50500, payableTax := 0, netAfterTax := 300000 }
      taxYear := 2026
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-GVK-02 (Yillik tarife guncellemesi — 1.200.000 TL ucret): 2025'te 247.849 TL iken
    2026'da 228.619 TL'ye duser (19.230 TL azalis). -/
theorem witness_gvk_02_2025_vs_2026_upper_bracket :
    evalGvkTemporalDiff 1200000 true true 2026 =
    some {
      oldOutcome2025 := { grossTax := 293000, exemptionTax := 45151, payableTax := 247849, netAfterTax := 952151 }
      newOutcome2026 := { grossTax := 286500, exemptionTax := 57881, payableTax := 228619, netAfterTax := 971381 }
      applicableOutcome := { grossTax := 286500, exemptionTax := 57881, payableTax := 228619, netAfterTax := 971381 }
      taxYear := 2026
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-GVK-03 (Degisimsiz kontrol — 150.000 TL ucret disi): Ilk %15 diliminde 2025 ve 2026
    tarifeleri birebir ayni 22.500 TL vergi uretir. -/
theorem witness_gvk_03_2025_vs_2026_first_bracket_unchanged :
    evalGvkTemporalDiff 150000 false false 2026 =
    some {
      oldOutcome2025 := { grossTax := 22500, exemptionTax := 0, payableTax := 22500, netAfterTax := 127500 }
      newOutcome2026 := { grossTax := 22500, exemptionTax := 0, payableTax := 22500, netAfterTax := 127500 }
      applicableOutcome := { grossTax := 22500, exemptionTax := 0, payableTax := 22500, netAfterTax := 127500 }
      taxYear := 2026
      diffClass := .unchanged
    } := by decide

/-- Regresyon teoremi: 2024 Gecici m. 95 kontrolunde kisinin 58. dogum gununun `2024-08-01`
    ile `2024-09-02` arasina dusmesi (`birthDate = 1966-08-15`) kanuni kural degisimi
    degildir; siniflandirma daima `.unchanged` kalir. -/
theorem witness_emek_2024_birthday_between_dates_unchanged :
    (evalEmeklilikTemporalDiff .law2024_gecici95_control
      { gender := .female, birthDate := ⟨1966, 8, 15⟩, firstInsuranceDate := ⟨2000, 1, 1⟩,
        firstEntryStatus := .s4a, path := .full,
        last7y4a := 2520, total4a := 7200, lastStatus := .s4a,
        premiumFulfillmentDate := ⟨2024, 1, 1⟩, claimDate := ⟨2024, 9, 2⟩ }).map
      (fun r => (r.oldOutcome.statutoryAgeYears, r.newOutcome.statutoryAgeYears, r.diffClass)) =
    some (some 58, some 58, .unchanged) := by decide

/-- Regresyon teoremi: GVK 193 yillik tarife guncellemesinde `taxYear = 2025` secildiginde
    sonuc gecis korumasi (`transitionalProtected`) degil `priorYearParameter` olarak siniflanir. -/
theorem witness_gvk_2025_prior_year_tariff_not_transitional :
    (evalGvkTemporalDiff 300000 true true 2025).map (fun r => r.diffClass) =
    some .priorYearParameter := by decide

/-- Regresyon teoremi: HMK m. 448/1 kronoloji celiskisi (`actDate >= 2026-07-31` iken
    `actCompletedBefore7589Cutoff = .yes`) `none` donerek reddedilir. -/
theorem witness_hmk_m448_contradiction_rejected :
    evalHmkTemporalDiff r_separateRights .partialM109 .m109_4Increase
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .yes (some 1) = none := by decide

/-- Regresyon teoremi: 5510 emeklilikte `premiumFulfillmentDate < firstInsuranceDate` veya
    `claimDate < premiumFulfillmentDate` girdileri `none` donerek reddedilir. -/
theorem witness_emek_impossible_fulfillment_dates_rejected :
    evalEmeklilikTemporalDiff .law7438_eyt
      { gender := .female, birthDate := ⟨1978, 5, 10⟩, firstInsuranceDate := ⟨1998, 6, 1⟩,
        firstEntryStatus := .s4a, path := .full, last7y4a := 2520, total4a := 6000,
        lastStatus := .s4a, premiumFulfillmentDate := ⟨1977, 1, 1⟩, claimDate := ⟨2023, 3, 3⟩ } = none ∧
    evalEmeklilikTemporalDiff .law7438_eyt
      { gender := .female, birthDate := ⟨1978, 5, 10⟩, firstInsuranceDate := ⟨1998, 6, 1⟩,
        firstEntryStatus := .s4a, path := .full, last7y4a := 2520, total4a := 6000,
        lastStatus := .s4a, premiumFulfillmentDate := ⟨2023, 3, 4⟩, claimDate := ⟨2023, 3, 3⟩ } = none := by decide

/-- WIT-GVK-04 (Kesin tam sayi bolme sinirlari — n-1/n/n+1 tanigi): 2025'te `265.259 TL`
    icin odenecek vergi 0 TL, `265.260 TL` icin ilk kez 1 TL; 2026'da `336.909 TL` icin
    0 TL, `336.910 TL` icin ilk kez 1 TL olur. -/
theorem witness_gvk_04_exact_rounding_boundaries :
    computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 265259 true true = 0 ∧
    computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 265260 true true = 1 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 336909 true true = 0 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 336910 true true = 1 := by decide

/-- WIT-TIB-01 (Gecis korumali — 30.07.2026 kurum atfi): 7590 yururlugunden 1 gun once
    `tib_agency_reference` BTK olarak cozulur. -/
theorem witness_tib_01_agency_pre_7590_btk :
    evalTibTemporalDiff .agencyReference .activeAuthorityGrant ⟨2026, 7, 30⟩ =
    some {
      oldOutcome := { resolvedSuccessor := some "btk", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      newOutcome := { resolvedSuccessor := some "siber-guvenlik-baskanligi", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      applicableOutcome := { resolvedSuccessor := some "btk", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      diffClass := .transitionalProtected
    } := by decide

/-- WIT-TIB-02 (Sonuc degisti — 31.07.2026 7590 m. 27/2-ı kurum atfi): Yayim gunu
    `tib_agency_reference` Siber Guvenlik Baskanligina gecer. -/
theorem witness_tib_02_agency_post_7590_siber :
    evalTibTemporalDiff .agencyReference .activeAuthorityGrant ⟨2026, 7, 31⟩ =
    some {
      oldOutcome := { resolvedSuccessor := some "btk", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      newOutcome := { resolvedSuccessor := some "siber-guvenlik-baskanligi", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      applicableOutcome := { resolvedSuccessor := some "siber-guvenlik-baskanligi", subjectScope := "tib_agency_reference", verdictStatus := .undet }
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-TIB-03 (Gecis korumali — 30.07.2026 baskan atfi): 30.07.2026'da `tib_head_reference`
    BTK Baskani olarak cozulur. -/
theorem witness_tib_03_head_pre_7590_btk_baskani :
    evalTibTemporalDiff .headReference .activeAuthorityGrant ⟨2026, 7, 30⟩ =
    some {
      oldOutcome := { resolvedSuccessor := some "btk-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      newOutcome := { resolvedSuccessor := some "siber-guvenlik-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      applicableOutcome := { resolvedSuccessor := some "btk-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      diffClass := .transitionalProtected
    } := by decide

/-- WIT-TIB-04 (Sonuc degisti — 31.07.2026 7590 m. 27/2-ı baskan atfi): 31.07.2026'da
    `tib_head_reference` Siber Guvenlik Baskanina gecer. -/
theorem witness_tib_04_head_post_7590_siber_baskani :
    evalTibTemporalDiff .headReference .activeAuthorityGrant ⟨2026, 7, 31⟩ =
    some {
      oldOutcome := { resolvedSuccessor := some "btk-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      newOutcome := { resolvedSuccessor := some "siber-guvenlik-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      applicableOutcome := { resolvedSuccessor := some "siber-guvenlik-baskani", subjectScope := "tib_head_reference", verdictStatus := .undet }
      diffClass := .outcomeChanged
    } := by decide

/-- WIT-TIB-05 (Degisimsiz kontrol — tarihsel/mulga baglam): Tarihsel kullanimda TIB atfi
    31.07.2026 sinirinda degismez (`.sat`, `resolvedSuccessor = none`). -/
theorem witness_tib_05_historical_context_unchanged :
    evalTibTemporalDiff .agencyReference .explicitHistoricalOrMulga ⟨2026, 7, 31⟩ =
    some {
      oldOutcome := { resolvedSuccessor := none, subjectScope := "tib_agency_reference", verdictStatus := .sat }
      newOutcome := { resolvedSuccessor := none, subjectScope := "tib_agency_reference", verdictStatus := .sat }
      applicableOutcome := { resolvedSuccessor := none, subjectScope := "tib_agency_reference", verdictStatus := .sat }
      diffClass := .unchanged
    } := by decide

/-- Regresyon teoremi (M5): HMK m. 109/4 maddi kosullarindan `claimDivisible` belirsiz
    (`.unknown`) verildiginde sonuc `.sat` varsayilmaz, `.undet` uretir. -/
theorem witness_hmk_substantive_unknown_yields_undet :
    (evalHmkTemporalDiff r_separateRights .partialM109 .m109_4Increase
      ⟨2026, 5, 1⟩ ⟨2026, 8, 10⟩ ⟨2026, 8, 10⟩ .no (some 0)
      { HmkSubstantiveFacts.allMet with claimDivisible := .unknown }).map (fun r => r.applicableOutcome.verdictStatus) =
    some .undet := by decide

/-- Regresyon teoremi (M4): `old == new` iken `applicable != old` olursa `classifyTriple`
    sonucu `.unchanged` olarak gizlemez, `.transitionalDivergent` olarak ayirir. -/
theorem witness_classify_triple_divergent :
    classifyTriple (10 : Nat) 10 20 = .transitionalDivergent := by decide

end TrLaw.TemporalWitnesses

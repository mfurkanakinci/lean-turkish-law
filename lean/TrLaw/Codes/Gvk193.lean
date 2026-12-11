/-
  TrLaw/Codes/Gvk193.lean
  193 sayılı Gelir Vergisi Kanunu m. 103 artan oranlı gelir vergisi tarifesi
  çalıştırılabilir hesaplama çekirdeği (%15, %20, %27, %35, %40).

  Makine-kanıtlı ekonomik/hukuki değişmezler (sıfır `sorry`):
    1. `tax_zero`: 0 gelirde vergi 0'dır.
    2. `tax_monotone`: Artan gelirde vergi azalmaz.
    3. `tax_le_forty_percent`: Efektif vergi oranı asla %40'ı aşmaz.
    4. `net_income_monotone`: "Üst vergi dilimine girince net gelir ASLA düşmez!"
       (Hukuk ve uygulamada sık duyulan "dilim tuzağı" yanılgısının Lean 4 ispatı.)
-/

namespace TrLaw.Codes.Gvk193

/-- GVK m. 103 5 dilimli (%15, %20, %27, %35, %40) parametrik tarife (TL cinsinden). -/
structure TaxTariff where
  b1 : Nat -- %15 üst sınırı
  b2 : Nat -- %20 üst sınırı
  b3 : Nat -- %27 üst sınırı (ücret/ücret-dışı burada ayrılır)
  b4 : Nat -- %35 üst sınırı (üstü %40)
  h12 : b1 ≤ b2
  h23 : b2 ≤ b3
  h34 : b3 ≤ b4
  deriving Repr

/-- 2025 yılı GVK m. 103 ücret gelirleri tarifesi (TL). -/
def tariff2025Wage : TaxTariff :=
  ⟨158000, 330000, 1200000, 4300000, by decide, by decide, by decide⟩

/-- 2025 yılı GVK m. 103 ücret dışı gelirler tarifesi (TL). -/
def tariff2025NonWage : TaxTariff :=
  ⟨158000, 330000, 800000, 4300000, by decide, by decide, by decide⟩

/-- 2026 yılı GVK m. 103 ücret gelirleri tarifesi (TL; yerel arşivdeki m. 103 metni). -/
def tariff2026Wage : TaxTariff :=
  ⟨190000, 400000, 1500000, 5300000, by decide, by decide, by decide⟩

/-- 2026 yılı GVK m. 103 ücret dışı gelirler tarifesi (TL; yerel arşivdeki m. 103 metni). -/
def tariff2026NonWage : TaxTariff :=
  ⟨190000, 400000, 1000000, 5300000, by decide, by decide, by decide⟩

/-- Tek bir dilimin genişliği (dilim içi pay × oran) — payda 100 ile tam sayı hesabı.
    Yuvarlama ayrışmalarını önlemek için önce 100x vergi puanı toplanır, en sonda `/ 100`
    yapılır; bu hem kesin hem monotonluk ispatı için temizdir. -/
def taxBasisPoints (t : TaxTariff) (income : Nat) : Nat :=
  let s1 := Nat.min income t.b1
  let s2 := Nat.min income t.b2 - Nat.min income t.b1
  let s3 := Nat.min income t.b3 - Nat.min income t.b2
  let s4 := Nat.min income t.b4 - Nat.min income t.b3
  let s5 := income - Nat.min income t.b4
  15 * s1 + 20 * s2 + 27 * s3 + 35 * s4 + 40 * s5

/-- Hesaplanan yıllık gelir vergisi (TL, tam sayı). -/
def computeTax (t : TaxTariff) (income : Nat) : Nat :=
  taxBasisPoints t income / 100

/-- Vergi sonrası net gelir (TL). -/
def netIncome (t : TaxTariff) (income : Nat) : Nat :=
  income - computeTax t income

/-! ### Makine-Kanıtlı Gelir Vergisi Teoremleri (Sıfır `sorry`) -/

/-- Dilim puanlarının teleskopik özdeşliği:
    `taxBasisPoints t x = 15*x + 5*(x - b1) + 7*(x - b2) + 8*(x - b3) + 5*(x - b4)`.
    (Nat çıkarma `a - b = 0` when `a ≤ b` olduğundan tüm 5 dilimi tek formülde yakalar!) -/
theorem taxBasisPoints_eq_excess (t : TaxTariff) (x : Nat) :
    taxBasisPoints t x =
      15 * x + 5 * (x - t.b1) + 7 * (x - t.b2) + 8 * (x - t.b3) + 5 * (x - t.b4) := by
  unfold taxBasisPoints
  dsimp only [Nat.min_def]
  have h12 := t.h12
  have h23 := t.h23
  have h34 := t.h34
  repeat (first | split | omega)

/-- 1. Sıfır gelirde vergi sıfırdır. -/
theorem tax_zero (t : TaxTariff) :
    computeTax t 0 = 0 := by
  unfold computeTax
  rw [taxBasisPoints_eq_excess]
  simp

/-- 2. Vergi gelire göre monoton artar (`x ≤ y → tax x ≤ tax y`). -/
theorem tax_monotone (t : TaxTariff) (x y : Nat) (h : x ≤ y) :
    computeTax t x ≤ computeTax t y := by
  unfold computeTax
  apply Nat.div_le_div_right
  rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
  omega

/-- 3. Efektif vergi oranı hiçbir gelir düzeyinde %40'ı geçemez (`computeTax t x ≤ (40 * x) / 100`). -/
theorem tax_le_forty_percent (t : TaxTariff) (x : Nat) :
    computeTax t x ≤ (40 * x) / 100 := by
  unfold computeTax
  apply Nat.div_le_div_right
  rw [taxBasisPoints_eq_excess]
  omega

/-- 4. Üst dilime geçince net gelir ASLA düşmez (`x ≤ y → netIncome t x ≤ netIncome t y`).
    Kanıt fikri: Vergi artışı en fazla marjinal oran %40 × `(y - x)` kadardır,
    dolayısıyla `computeTax y - computeTax x ≤ y - x`, yani `x - tax x ≤ y - tax y`. -/
theorem net_income_monotone (t : TaxTariff) (x y : Nat) (h : x ≤ y) :
    netIncome t x ≤ netIncome t y := by
  unfold netIncome computeTax
  have hbp : taxBasisPoints t y - taxBasisPoints t x ≤ 40 * (y - x) := by
    rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
    omega
  have hbp_le : taxBasisPoints t x ≤ taxBasisPoints t y := by
    rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
    omega
  have htax_le_x : taxBasisPoints t x / 100 ≤ x := by
    rw [taxBasisPoints_eq_excess]
    omega
  have htax_le_y : taxBasisPoints t y / 100 ≤ y := by
    rw [taxBasisPoints_eq_excess]
    omega
  -- `(a / 100) + (y - x) ≥ b / 100` çünkü `b ≤ a + 40*(y - x) ≤ a + 100*(y - x)`
  have hstep : taxBasisPoints t y ≤ taxBasisPoints t x + 100 * (y - x) := by omega
  omega

/-- Somut 2025 GVK m. 103 dilim örnekleri (`by decide`, sıfır `sorry`). -/
theorem gvk_verified_examples :
    computeTax tariff2025Wage 158000 = 23700 ∧
    computeTax tariff2025Wage 330000 = 58100 ∧
    computeTax tariff2025Wage 1200000 = 293000 ∧
    computeTax tariff2025NonWage 1200000 = 325000 ∧
    netIncome tariff2025Wage 158000 = 134300 ∧
    netIncome tariff2025Wage 158001 = 134301 := by
  decide

/-- 2026 tarifesinde dilim sonu vergileri, m. 103 metnindeki birikimli tutarlarla aynıdır. -/
theorem gvk_2026_matches_statute :
    computeTax tariff2026Wage 190000 = 28500 ∧
    computeTax tariff2026Wage 400000 = 70500 ∧
    computeTax tariff2026Wage 1500000 = 367500 ∧
    computeTax tariff2026Wage 5300000 = 1697500 ∧
    computeTax tariff2026NonWage 1000000 = 232500 ∧
    computeTax tariff2026NonWage 5300000 = 1737500 := by
  decide

/-! ### GVK m. 23/18 Asgari Ücret Gelir Vergisi İstisnası (Ek: 22/12/2021-7349/2 md.) -/

/-- 2025 yılı 12 aylık kümülatif asgari ücret gelir vergisi matrahı (TL).
    Resmi Gazete 27/12/2024-32765 (2. Mük.), 2024/1 sayılı Karar: aylık brüt 26.005,50 TL,
    %14 SGK + %1 işsizlik primi sonrası aylık matrah 22.104,67 TL → yıllık tam 265.256 TL. -/
def minWageAnnualBase2025 : Nat := 265256

/-- 2026 yılı 12 aylık kümülatif asgari ücret gelir vergisi matrahı (TL).
    Resmi Gazete 26/12/2025-33119, 2025/1 sayılı Karar: aylık brüt 33.030,00 TL,
    %14 SGK + %1 işsizlik primi sonrası aylık matrah 28.075,50 TL → yıllık tam 336.906 TL. -/
def minWageAnnualBase2026 : Nat := 336906

/-- GVK m. 103 + m. 23/18 ücret gelir vergisi hesabı için tiplenmiş hukuki olgular. -/
structure WageTaxInput where
  tariff                : TaxTariff
  /-- SGK işçi (%14) ve işsizlik (%1) primi düşüldükten sonraki yıllık kümülatif vergi matrahı (TL). -/
  annualTaxBase         : Nat
  /-- İlgili yılın 12 aylık kümülatif asgari ücret vergi matrahı (TL). -/
  minWageAnnualBase     : Nat
  /-- Gelirin ücret geliri olup olmadığı (ücret dışı gelirlerde m. 23/18 uygulanmaz). -/
  isWageIncome          : Bool := true
  /-- Birden fazla işverenden ücret alınması halinde en yüksek ücretin ödendiği işveren mi?
      (m. 23/18 son cümle: istisna yalnız en yüksek ücrete uygulanır.) -/
  isHighestWageEmployer : Bool := true
  deriving Repr

/-- GVK m. 103 + m. 23/18 ücret gelir vergisi sonucu. -/
structure WageTaxResult where
  grossTax     : Nat -- İstisna öncesi m. 103 dilim vergisi (TL)
  exemptionTax : Nat -- m. 23/18 kapsamında terkin edilen istisna vergisi (TL)
  payableTax   : Nat -- Ödenecek net gelir vergisi (TL)
  netAfterTax  : Nat -- Gelir vergisi sonrası kalan tutar (TL)
  deriving DecidableEq, Repr

/-- GVK m. 23/18 istisna vergi puanı (100x TL):
    İstisna tutarı vergi dilimlerinin belirlenmesine dahil edilir; ancak alınmayacak vergi
    asgari ücret üzerinden hesaplanması gereken vergiyi aşamaz. -/
def wageExemptionBasisPoints (t : TaxTariff) (minWageBase income : Nat)
    (isWage isHighestEmployer : Bool := true) : Nat :=
  if isWage && isHighestEmployer then
    taxBasisPoints t (Nat.min income minWageBase)
  else 0

/-- GVK m. 23/18 kapsamında düşülecek istisna vergisi (TL). -/
def wageTaxExemption (t : TaxTariff) (minWageBase income : Nat)
    (isWage isHighestEmployer : Bool := true) : Nat :=
  wageExemptionBasisPoints t minWageBase income isWage isHighestEmployer / 100

/-- GVK m. 103 + m. 23/18 sonrası ödenecek yıllık gelir vergisi (TL). -/
def computeWageTaxPayable (t : TaxTariff) (minWageBase income : Nat)
    (isWage isHighestEmployer : Bool := true) : Nat :=
  computeTax t income - wageTaxExemption t minWageBase income isWage isHighestEmployer

/-- GVK m. 23/18 istisnası sonrası gelir vergisi düşülmüş net matrah (TL). -/
def netWageIncomeWithExemption (t : TaxTariff) (minWageBase income : Nat)
    (isWage isHighestEmployer : Bool := true) : Nat :=
  income - computeWageTaxPayable t minWageBase income isWage isHighestEmployer

/-- Tiplenmiş `WageTaxInput → WageTaxResult` değerlendiricisi. -/
def evaluateWageTax (inp : WageTaxInput) : WageTaxResult :=
  let gross := computeTax inp.tariff inp.annualTaxBase
  let exempt := wageTaxExemption inp.tariff inp.minWageAnnualBase inp.annualTaxBase
                  inp.isWageIncome inp.isHighestWageEmployer
  let payable := gross - exempt
  { grossTax := gross
    exemptionTax := exempt
    payableTax := payable
    netAfterTax := inp.annualTaxBase - payable }

/-! ### GVK m. 23/18 Makine-Kanıtlı Teoremleri (Sıfır `sorry`) -/

/-- m. 23/18 temel koruma: Tek veya en yüksek işverenden alınan ücrette, asgari ücret
    matrahına kadar olan ücret gelirinden ödenecek gelir vergisi daima 0 TL'dir. -/
theorem wage_tax_zero_up_to_min_wage (t : TaxTariff) (minBase income : Nat)
    (hLe : income ≤ minBase) :
    computeWageTaxPayable t minBase income true true = 0 := by
  unfold computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints computeTax
  have hmin : income.min minBase = income := by
    simp only [Nat.min_def]
    split <;> omega
  simp [hmin]

/-- m. 23/18 tavan kuralı: İstisna nedeniyle alınmayacak vergi hiçbir gelir düzeyinde
    asgari ücret üzerinden hesaplanması gereken vergiyi aşamaz. -/
theorem wage_exemption_capped_at_min_wage_tax (t : TaxTariff) (minBase income : Nat)
    (isWage isHighest : Bool) :
    wageTaxExemption t minBase income isWage isHighest ≤ computeTax t minBase := by
  unfold wageTaxExemption wageExemptionBasisPoints computeTax
  cases isWage <;> cases isHighest <;> simp only [Bool.and_self, Bool.and_false, Bool.false_and,
    ↓reduceIte, Bool.false_eq_true, Nat.zero_div]
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · apply Nat.div_le_div_right
    rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
    have hle : income.min minBase ≤ minBase := Nat.min_le_right income minBase
    omega

/-- m. 23/18 son cümle: Ücret dışı gelirde veya birden fazla işverende en yüksek olmayan
    ücrette istisna 0 TL'dir ve ödenecek vergi tam m. 103 dilim vergisine eşittir. -/
theorem wage_exemption_zero_for_secondary_or_non_wage (t : TaxTariff) (minBase income : Nat)
    (isWage isHighest : Bool) (hNotBoth : !(isWage && isHighest) = true) :
    wageTaxExemption t minBase income isWage isHighest = 0 ∧
    computeWageTaxPayable t minBase income isWage isHighest = computeTax t income := by
  unfold computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints
  have hFalse : (isWage && isHighest) = false := by
    cases h : (isWage && isHighest) <;> simp_all
  simp [hFalse]

/-- m. 23/18 istisnası vergiyi hiçbir gelir düzeyinde artırmaz. -/
theorem wage_tax_payable_le_gross_tax (t : TaxTariff) (minBase income : Nat)
    (isWage isHighest : Bool) :
    computeWageTaxPayable t minBase income isWage isHighest ≤ computeTax t income := by
  unfold computeWageTaxPayable
  exact Nat.sub_le _ _

private theorem nat_min_of_le (a b : Nat) (h : a ≤ b) : a.min b = a := by
  simp only [Nat.min_def]
  split <;> omega

private theorem nat_min_of_ge (a b : Nat) (h : b ≤ a) : a.min b = b := by
  simp only [Nat.min_def]
  split <;> omega

/-- m. 23/18 sonrası ödenecek vergi de gelire göre monoton artar (`x ≤ y → payable x ≤ payable y`). -/
theorem wage_tax_payable_monotone (t : TaxTariff) (minBase x y : Nat)
    (isWage isHighest : Bool) (h : x ≤ y) :
    computeWageTaxPayable t minBase x isWage isHighest ≤
    computeWageTaxPayable t minBase y isWage isHighest := by
  cases hBoth : (isWage && isHighest)
  · unfold computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints
    simp only [hBoth, Bool.false_eq_true, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
    exact tax_monotone t x y h
  · unfold computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints computeTax
    simp only [hBoth, ↓reduceIte]
    by_cases hx : x ≤ minBase
    · rw [nat_min_of_le x minBase hx, Nat.sub_self]
      exact Nat.zero_le _
    · have hmy : minBase ≤ y := by omega
      have hmx : minBase ≤ x := by omega
      rw [nat_min_of_ge x minBase hmx, nat_min_of_ge y minBase hmy]
      have htax : taxBasisPoints t x / 100 ≤ taxBasisPoints t y / 100 :=
        tax_monotone t x y h
      omega

/-- m. 23/18 istisnası uygulandığında dahi üst dilime geçince net gelir ASLA düşmez. -/
theorem wage_net_after_exemption_monotone (t : TaxTariff) (minBase x y : Nat)
    (isWage isHighest : Bool) (h : x ≤ y) :
    netWageIncomeWithExemption t minBase x isWage isHighest ≤
    netWageIncomeWithExemption t minBase y isWage isHighest := by
  cases hBoth : (isWage && isHighest)
  · unfold netWageIncomeWithExemption computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints
    simp only [hBoth, Bool.false_eq_true, ↓reduceIte, Nat.zero_div, Nat.sub_zero]
    exact net_income_monotone t x y h
  · unfold netWageIncomeWithExemption computeWageTaxPayable wageTaxExemption wageExemptionBasisPoints computeTax
    simp only [hBoth, ↓reduceIte]
    by_cases hx : x ≤ minBase
    · rw [nat_min_of_le x minBase hx, Nat.sub_self, Nat.sub_zero]
      by_cases hy : y ≤ minBase
      · rw [nat_min_of_le y minBase hy, Nat.sub_self, Nat.sub_zero]
        exact h
      · have hmy : minBase ≤ y := by omega
        rw [nat_min_of_ge y minBase hmy]
        have hbp : taxBasisPoints t y - taxBasisPoints t minBase ≤ 40 * (y - minBase) := by
          rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
          omega
        have hbpLe : taxBasisPoints t minBase ≤ taxBasisPoints t y := by
          rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
          omega
        have hstep : taxBasisPoints t y ≤ taxBasisPoints t minBase + 100 * (y - minBase) := by omega
        omega
    · have hmx : minBase ≤ x := by omega
      have hmy : minBase ≤ y := by omega
      rw [nat_min_of_ge x minBase hmx, nat_min_of_ge y minBase hmy]
      have hbp : taxBasisPoints t y - taxBasisPoints t x ≤ 40 * (y - x) := by
        rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
        omega
      have hbpLe : taxBasisPoints t x ≤ taxBasisPoints t y := by
        rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
        omega
      have hbmLeX : taxBasisPoints t minBase ≤ taxBasisPoints t x := by
        rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
        omega
      have htaxXLeX : taxBasisPoints t x / 100 ≤ x := by
        rw [taxBasisPoints_eq_excess]
        omega
      have hstep : taxBasisPoints t y ≤ taxBasisPoints t x + 100 * (y - x) := by omega
      omega

/-- `Nat` çıkarma için süper-toplamsallık yardımcı önermesi (`m ≤ x → (x - m) - b ≤ (x - b) - (m - b)`). -/
private theorem nat_sub_superadd (x m b : Nat) (h : m ≤ x) :
    (x - m) - b ≤ (x - b) - (m - b) := by
  omega

private theorem linear_sub_superadd
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 : Nat)
    (h0 : c0 = a0 - b0) (h1 : c1 ≤ a1 - b1) (h2 : c2 ≤ a2 - b2)
    (h3 : c3 ≤ a3 - b3) (h4 : c4 ≤ a4 - b4)
    (l0 : b0 ≤ a0) (l1 : b1 ≤ a1) (l2 : b2 ≤ a2) (l3 : b3 ≤ a3) (l4 : b4 ≤ a4) :
    15 * c0 + 5 * c1 + 7 * c2 + 8 * c3 + 5 * c4 ≤
    (15 * a0 + 5 * a1 + 7 * a2 + 8 * a3 + 5 * a4) -
    (15 * b0 + 5 * b1 + 7 * b2 + 8 * b3 + 5 * b4) := by
  omega

/-- GVK m. 23/18 "Şu kadar ki" kuralının matematiksel sonucu:
    İstisna tutarı dilim belirlemesine dahil edildiğinden, m. 23/18 yöntemi (vergi puanında)
    saf matrah indiriminden (`income - minBase`) hiçbir zaman daha düşük vergi doğurmaz. -/
theorem m23_18_bracket_inclusion_ge_naive_deduction_bp (t : TaxTariff) (minBase income : Nat)
    (hGe : minBase ≤ income) :
    taxBasisPoints t (income - minBase) ≤
    taxBasisPoints t income - taxBasisPoints t minBase := by
  rw [taxBasisPoints_eq_excess, taxBasisPoints_eq_excess, taxBasisPoints_eq_excess]
  exact linear_sub_superadd
    income (income - t.b1) (income - t.b2) (income - t.b3) (income - t.b4)
    minBase (minBase - t.b1) (minBase - t.b2) (minBase - t.b3) (minBase - t.b4)
    (income - minBase) ((income - minBase) - t.b1) ((income - minBase) - t.b2)
    ((income - minBase) - t.b3) ((income - minBase) - t.b4)
    rfl
    (nat_sub_superadd income minBase t.b1 hGe)
    (nat_sub_superadd income minBase t.b2 hGe)
    (nat_sub_superadd income minBase t.b3 hGe)
    (nat_sub_superadd income minBase t.b4 hGe)
    hGe (by omega) (by omega) (by omega) (by omega)

/-- Somut 2025 ve 2026 GVK m. 23/18 asgari ücret istisnası örnekleri (`by decide`, sıfır `sorry`). -/
example :
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 336906 true true = 0 ∧
    wageTaxExemption tariff2026Wage minWageAnnualBase2026 336906 true true = 57881 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 400000 true true = 12619 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 1500000 true true = 309619 ∧
    computeWageTaxPayable tariff2026Wage minWageAnnualBase2026 1500000 true false = 367500 ∧
    computeWageTaxPayable tariff2025Wage minWageAnnualBase2025 265256 true true = 0 ∧
    wageTaxExemption tariff2025Wage minWageAnnualBase2025 265256 true true = 45151 := by
  decide

end TrLaw.Codes.Gvk193

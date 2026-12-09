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

end TrLaw.Codes.Gvk193

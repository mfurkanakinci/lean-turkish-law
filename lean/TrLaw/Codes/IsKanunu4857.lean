/-
  TrLaw/Codes/IsKanunu4857.lean
  4857 sayılı İş Kanunu (m. 17 İhbar, m. 41 Fazla Çalışma, m. 53 Yıllık İzin)
  ve 1475 sayılı Kanun m. 14 (Kıdem Tazminatı) çalıştırılabilir hesaplama çekirdeği.

  Tümü tam sayı (gün, hafta, ay, kuruş) aritmetiğiyle yazılmıştır; kayan nokta
  yuvarlama hatası yoktur. Tüm hukuki değişmezler Lean 4 çekirdeğinde sıfır `sorry`
  ile kanıtlanmıştır.
-/

namespace TrLaw.Codes.IsKanunu4857

/-- 4857 m. 17: Çalışma süresine (ay cinsinden) göre bildirim (ihbar) süresi (hafta).
    - < 6 ay          → 2 hafta
    - 6 ay .. < 18 ay → 4 hafta
    - 18 ay .. ≤ 36 ay → 6 hafta
    - > 36 ay         → 8 hafta -/
def noticeWeeks (tenureMonths : Nat) : Nat :=
  if tenureMonths < 6 then 2
  else if tenureMonths < 18 then 4
  else if tenureMonths ≤ 36 then 6
  else 8

/-- 4857 m. 17/6: Kötüniyet tazminatı bildirim süresine ait ücretin 3 katıdır (hafta). -/
def badFaithCompensationWeeks (tenureMonths : Nat) : Nat :=
  3 * noticeWeeks tenureMonths

/-- 4857 m. 53: Yıllık ücretli izin süresi (gün).
    - 1 yıldan az kıdemde hak doğmaz (0 gün).
    - 1–5 yıl (5 dahil): 14 gün; >5–<15 yıl: 20 gün; ≥15 yıl: 26 gün.
    - m. 53/5: 18 ve daha küçük yaştaki işçiler ile 50 ve daha yukarı yaştaki işçilere
      verilecek yıllık ücretli izin süresi 20 günden az olamaz.
    - m. 53/4: Yer altı işlerinde çalışan işçilerin yıllık ücretli izin süreleri
      dörder gün arttırılarak uygulanır. -/
def annualLeaveDays (tenureYears : Nat) (age : Nat) (underground : Bool) : Nat :=
  if tenureYears < 1 then 0
  else
    let base :=
      if tenureYears ≤ 5 then 14
      else if tenureYears < 15 then 20
      else 26
    let withAgeFloor :=
      if age ≤ 18 || age ≥ 50 then Nat.max base 20 else base
    if underground then withAgeFloor + 4 else withAgeFloor

/-- 1475 m. 14: Fesih / sona erme nedeni (kıdem tazminatı hakkı bakımından). -/
inductive TerminationReason where
  | employerWithoutJustCause   -- İşveren haksız/geçerli fesih → HAK VAR
  | employeeJustCauseM24       -- İşçi haklı fesih (4857 m. 24) → HAK VAR
  | militaryService            -- Muvazzaf askerlik → HAK VAR
  | retirement                 -- Emeklilik / yaş hariç prim → HAK VAR
  | marriageWithinOneYear      -- Kadın işçi evlilik (1 yıl içinde) → HAK VAR
  | death                      -- İşçinin ölümü → HAK VAR
  | employerJustCauseM25_2     -- Ahlak ve iyiniyet kurallarına aykırılık (m. 25/II) → HAK YOK
  | employeeResignation        -- Haklı neden olmadan istifa → HAK YOK
  deriving DecidableEq, Repr

def qualifiesForSeverance : TerminationReason → Bool
  | .employerJustCauseM25_2 => false
  | .employeeResignation    => false
  | _                       => true

/-- 1475 m. 14: Kıdem tazminatı brüt tutarı (kuruş cinsinden).
    - En az 1 tam yıl (365 gün) kıdem ve hak kazandıran sona erme nedeni gerekir.
    - Günlük giydirilmiş brüt ücret `capKurus` (kıdem tavanı) ile sınırlandırılır.
    - Tutar: `(min(grossMonthlyKurus, capKurus) * tenureDays) / 365`. -/
def computeSeveranceKurus
    (grossMonthlyKurus : Nat)
    (capKurus : Nat)
    (tenureDays : Nat)
    (reason : TerminationReason) : Nat :=
  if tenureDays < 365 || !qualifiesForSeverance reason then 0
  else
    let effectiveWage := Nat.min grossMonthlyKurus capKurus
    (effectiveWage * tenureDays) / 365

/-- 4857 m. 41: Fazla çalışma ücreti (%50 zamlı) — kuruş cinsinden. -/
def overtimePayKurus (hourlyWageKurus : Nat) (hours : Nat) : Nat :=
  (hourlyWageKurus * 3 * hours) / 2

/-- 4857 m. 41/3: Fazla sürelerle çalışma ücreti (%25 zamlı, 45 saat altı sözleşme) — kuruş. -/
def extraTimePayKurus (hourlyWageKurus : Nat) (hours : Nat) : Nat :=
  (hourlyWageKurus * 5 * hours) / 4

/-- 4857 m. 41/8: Yıllık 270 saat fazla çalışma yasal sınırı kontrolü. -/
def withinAnnualOvertimeCap (annualOvertimeHours : Nat) : Bool :=
  annualOvertimeHours ≤ 270

/-! ### Makine-Kanıtlı İş Hukuku Teoremleri (Sıfır `sorry`) -/

/-- 4857 m. 17: İhbar süresi kıdeme göre monoton artar. -/
theorem noticeWeeks_monotone (m₁ m₂ : Nat) (h : m₁ ≤ m₂) :
    noticeWeeks m₁ ≤ noticeWeeks m₂ := by
  unfold noticeWeeks
  repeat (first | split | omega)

/-- 4857 m. 17: İhbar süresi daima 2 ile 8 hafta arasındadır. -/
theorem noticeWeeks_bounds (m : Nat) :
    2 ≤ noticeWeeks m ∧ noticeWeeks m ≤ 8 := by
  unfold noticeWeeks
  repeat (first | split | omega)

/-- 4857 m. 53/5: 1 yıl kıdemi doldurmuş 18 yaş ve altı veya 50 yaş ve üstü işçinin
    yıllık izni yeraltı/yerüstü fark etmeksizin ASLA 20 günden az olamaz. -/
theorem annualLeave_age_floor (tenureYears age : Nat) (ug : Bool)
    (hTenure : tenureYears ≥ 1)
    (hAge : age ≤ 18 ∨ age ≥ 50) :
    annualLeaveDays tenureYears age ug ≥ 20 := by
  unfold annualLeaveDays
  have hnot : ¬ (tenureYears < 1) := by omega
  simp only [hnot, ↓reduceIte]
  have hcond : (age ≤ 18 || age ≥ 50) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact hAge
  simp only [hcond, ↓reduceIte]
  have hmax : ∀ b : Nat, Nat.max b 20 ≥ 20 := fun b => Nat.le_max_right b 20
  cases ug
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hmax _
  · simp only [↓reduceIte]
    have := hmax (if tenureYears ≤ 5 then 14 else if tenureYears < 15 then 20 else 26)
    omega

/-- 4857 m. 53/4: 1 yıl kıdemi olan yeraltı işçisi daima yerüstü emsalinden tam +4 gün fazla izin alır. -/
theorem annualLeave_underground_bonus (tenureYears age : Nat)
    (hTenure : tenureYears ≥ 1) :
    annualLeaveDays tenureYears age true = annualLeaveDays tenureYears age false + 4 := by
  unfold annualLeaveDays
  have hnot : ¬ (tenureYears < 1) := by omega
  simp [hnot]

/-- 4857 m. 53: Yıllık izin kıdem yılına göre monoton artar. -/
theorem annualLeave_monotone (y₁ y₂ age : Nat) (ug : Bool) (h : y₁ ≤ y₂) :
    annualLeaveDays y₁ age ug ≤ annualLeaveDays y₂ age ug := by
  unfold annualLeaveDays
  by_cases h1 : y₁ < 1
  · simp [h1]
  · have h2 : ¬ (y₂ < 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    dsimp only [Nat.max_def]
    cases ug <;> by_cases ha : (age ≤ 18 || age ≥ 50) = true <;>
      simp only [ha, ↓reduceIte, Bool.false_eq_true] <;>
      repeat (first | split | omega)

/-- 1475 m. 14: 1 yıldan az (365 günden az) çalışmada kıdem tazminatı daima 0'dır. -/
theorem severance_below_one_year_zero (w cap d : Nat) (r : TerminationReason) (h : d < 365) :
    computeSeveranceKurus w cap d r = 0 := by
  simp [computeSeveranceKurus, h]

/-- 1475 m. 14: Kıdem tazminatı hiçbir koşulda tavan üzerinden hesaplanan tutarı aşamaz. -/
theorem severance_respects_cap (w cap d : Nat) (r : TerminationReason) :
    computeSeveranceKurus w cap d r ≤ (cap * d) / 365 := by
  unfold computeSeveranceKurus
  split
  · exact Nat.zero_le _
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right d (Nat.min_le_right w cap)

/-- 1475 m. 14: Brüt ücret arttıkça kıdem tazminatı asla azalmaz (ücrete göre monotonluk). -/
theorem severance_monotone_in_wage (w₁ w₂ cap d : Nat) (r : TerminationReason) (h : w₁ ≤ w₂) :
    computeSeveranceKurus w₁ cap d r ≤ computeSeveranceKurus w₂ cap d r := by
  unfold computeSeveranceKurus
  split
  · exact Nat.le_refl 0
  · apply Nat.div_le_div_right
    apply Nat.mul_le_mul_right d
    simp only [Nat.min_def]
    split <;> split <;> omega

/-- 1475 m. 14: 20 yıllık (7300 gün) kıdemde tavan sınırında (`cap - 1`, `cap`, `cap + 1`)
    süreklilik ve tavan sabitlemesi (`by decide`, sıfır `sorry`). -/
theorem severance_twenty_year_cap_boundary :
    let cap := 4665543
    computeSeveranceKurus (cap - 1) cap 7300 .employerWithoutJustCause <
      computeSeveranceKurus cap cap 7300 .employerWithoutJustCause ∧
    computeSeveranceKurus cap cap 7300 .employerWithoutJustCause =
      computeSeveranceKurus (cap + 1) cap 7300 .employerWithoutJustCause ∧
    computeSeveranceKurus cap cap 7300 .employerWithoutJustCause = 93310860 := by
  decide

/-- 4857 m. 41: Fazla çalışma ücreti (en az 2 kuruş/saat ve ≥1 saat için) normal ücretten fazladır. -/
theorem overtime_strictly_exceeds_regular (w h : Nat) (hw : w ≥ 2) (hh : h ≥ 1) :
    overtimePayKurus w h > w * h := by
  unfold overtimePayKurus
  have hwh : w * h ≥ 2 := by
    calc w * h ≥ 2 * 1 := Nat.mul_le_mul hw hh
    _ = 2 := by decide
  have hmul : w * 3 * h = 3 * (w * h) := by
    calc w * 3 * h = (3 * w) * h := by rw [Nat.mul_comm w 3]
    _ = 3 * (w * h) := Nat.mul_assoc 3 w h
  rw [hmul]
  omega

/-- Somut 4857 / 1475 örnekleri (`by decide`, sıfır `sorry`). -/
theorem isKanunu_verified_examples :
    noticeWeeks 3 = 2 ∧
    noticeWeeks 12 = 4 ∧
    noticeWeeks 24 = 6 ∧
    noticeWeeks 48 = 8 ∧
    annualLeaveDays 3 30 false = 14 ∧
    annualLeaveDays 3 52 false = 20 ∧
    annualLeaveDays 3 52 true = 24 ∧
    annualLeaveDays 16 40 true = 30 ∧
    computeSeveranceKurus 8000000 4665543 730 .employerWithoutJustCause = 9331086 ∧
    computeSeveranceKurus 8000000 4665543 730 .employeeResignation = 0 := by
  decide

end TrLaw.Codes.IsKanunu4857

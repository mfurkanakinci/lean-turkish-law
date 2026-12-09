/-
  TrLaw/Codes/Tck5237.lean
  5237 sayılı Türk Ceza Kanunu çalıştırılabilir ceza bireyselleştirme ve dava
  zamanaşımı çekirdeği (m. 31 Yaş Küçüklüğü ve 7593/2 md. ile eklenen m. 31/4,
  m. 35 Teşebbüs, m. 39 Yardım Etme, m. 61 Sıralı Hesap, m. 62 Takdiri İndirim,
  m. 66 Dava Zamanaşımı).

  Tüm üst sınır, ceza ehliyeti, m. 31/4 monotonluk ve zamanaşımı teoremleri
  Lean 4 çekirdeğinde sıfır `sorry` ile kanıtlanmıştır.
-/

namespace TrLaw.Codes.Tck5237

/-- 1 yıl = 365 gün (süreli hapis üst sınırları için standart gün ölçeği). -/
def daysPerYear : Nat := 365

/-- TCK m. 35/2: Teşebbüs indirimi (1/4 ile 3/4 arası; `reductionNum / 4`, `1 ≤ reductionNum ≤ 3`). -/
def applyAttempt (days : Nat) (isAttempt : Bool) (reductionQuarter : Nat := 2) : Nat :=
  if !isAttempt then days
  else
    let q := Nat.min 3 (Nat.max 1 reductionQuarter)
    (days * (4 - q)) / 4

/-- TCK m. 39/1: Yardım etme indirimi (yarısı indirilir; süreli hapiste sonuç 8 yılı geçemez). -/
def applyAiding (days : Nat) (isAiding : Bool) : Nat :=
  if !isAiding then days
  else Nat.min (days / 2) (8 * daysPerYear)

/-- TCK m. 31: Yaş küçüklüğü indirimi ve üst sınırlar (süreli hapis).
    - m. 31/1: Fiil tarihinde 12 yaşını doldurmamış çocukların ceza sorumluluğu YOKTUR (0).
    - m. 31/2: 12 ≤ yaş < 15 (algılama/yönlendirme yeteneği varsa): 1/2 indirim, üst sınır 9 yıl.
    - m. 31/3: 15 ≤ yaş < 18: 1/3 indirim, üst sınır 15 yıl.
    - m. 31/4 (Ek: 8/8/2026-7593/2 md.): Kasten öldürme (m. 81, 82) ve neticesi sebebiyle
      ağırlaşmış yaralama (m. 87/2 ve 4) suçlarında hakimin takdiriyle:
        * 15 ≤ yaş < 18 için 3. fıkra uygulanmayabilir (indirim yok),
        * 12 ≤ yaş < 15 için 2. fıkra yerine 3. fıkra uygulanabilir (1/3 indirim, üst sınır 15 yıl).
    - 18 ve üzeri: indirim yok. -/
def applyAgeReduction (days : Nat) (age : Nat) (applyM31F4 : Bool := false) : Nat :=
  if age < 12 then 0
  else if age < 15 then
    if applyM31F4 then Nat.min ((days * 2) / 3) (15 * daysPerYear)
    else Nat.min (days / 2) (9 * daysPerYear)
  else if age < 18 then
    if applyM31F4 then days
    else Nat.min ((days * 2) / 3) (15 * daysPerYear)
  else days

/-- TCK m. 62/1: Takdiri indirim (en fazla 1/6 oranında indirim → kalan 5/6). -/
def applyDiscretionaryM62 (days : Nat) (applyM62 : Bool) : Nat :=
  if applyM62 then (days * 5) / 6 else days

/-- TCK m. 61 sıralı süreli hapis hesaplama zinciri (gün cinsinden):
    Temel ceza → Teşebbüs (m. 35) → Yardım etme (m. 39) → Yaş küçüklüğü (m. 31) → Takdiri indirim (m. 62). -/
def computeFinalPenaltyDays
    (baseDays : Nat)
    (age : Nat)
    (isAttempt : Bool := false)
    (attemptQuarter : Nat := 2)
    (isAiding : Bool := false)
    (applyM62 : Bool := false)
    (applyM31F4 : Bool := false) : Nat :=
  let d1 := applyAttempt baseDays isAttempt attemptQuarter
  let d2 := applyAiding d1 isAiding
  let d3 := applyAgeReduction d2 age applyM31F4
  applyDiscretionaryM62 d3 applyM62

/-- TCK m. 66/1: Suçun kanundaki üst sınır cezasına göre dava zamanaşımı kategorisi. -/
inductive PenaltyCeiling where
  | aggravatedLife   -- Ağırlaştırılmış müebbet → 30 yıl
  | life             -- Müebbet → 25 yıl
  | yearsGe20        -- 20 yıldan az olmamak üzere hapis → 20 yıl
  | yearsGt5Lt20     -- 5 yıldan fazla, 20 yıldan az hapis → 15 yıl
  | yearsLe5OrFine   -- 5 yıldan fazla olmamak üzere hapis veya adli para → 8 yıl
  deriving DecidableEq, Repr

/-- TCK m. 66/1 yetişkin dava zamanaşımı süresi (ay cinsinden; 2/3 kesri tam bölünsün diye ay). -/
def baseLimitationMonths : PenaltyCeiling → Nat
  | .aggravatedLife => 30 * 12
  | .life           => 25 * 12
  | .yearsGe20      => 20 * 12
  | .yearsGt5Lt20   => 15 * 12
  | .yearsLe5OrFine => 8 * 12

/-- TCK m. 66/2: Yaş küçüklüğüne göre dava zamanaşımı (ay cinsinden).
    - 12 ≤ yaş < 15 → yetişkin süresinin yarısı (1/2)
    - 15 ≤ yaş < 18 → yetişkin süresinin 2/3'ü
    - ≥ 18          → tam süre
    - < 12          → ceza sorumluluğu yok (0) -/
def statuteOfLimitationsMonths (ceiling : PenaltyCeiling) (age : Nat) : Nat :=
  let base := baseLimitationMonths ceiling
  if age < 12 then 0
  else if age < 15 then base / 2
  else if age < 18 then (base * 2) / 3
  else base

/-! ### Makine-Kanıtlı TCK Ceza & Zamanaşımı Teoremleri (Sıfır `sorry`) -/

/-- TCK m. 62: Takdiri indirim cezayı ASLA artırmaz. -/
theorem tck62_never_increases (d : Nat) (b : Bool) :
    applyDiscretionaryM62 d b ≤ d := by
  unfold applyDiscretionaryM62
  cases b <;> simp <;> omega

/-- TCK m. 31/1: 12 yaşından küçük çocuğa verilen ceza daima 0 gündür (m. 31/4 seçilse bile). -/
theorem tck31_under12_immune (baseDays age q : Nat) (att aid m62 f4 : Bool)
    (hAge : age < 12) :
    computeFinalPenaltyDays baseDays age att q aid m62 f4 = 0 := by
  unfold computeFinalPenaltyDays applyAgeReduction
  simp only [hAge, ↓reduceIte]
  unfold applyDiscretionaryM62
  cases m62 <;> simp

/-- TCK m. 31/2: 12-15 yaş grubunda olağan rejimde süreli hapis cezası ASLA 9 yılı (3.285 günü) aşamaz. -/
theorem tck31_age12to15_cap (baseDays age q : Nat) (att aid m62 : Bool)
    (hLo : 12 ≤ age) (hHi : age < 15) :
    computeFinalPenaltyDays baseDays age att q aid m62 false ≤ 9 * daysPerYear := by
  unfold computeFinalPenaltyDays
  have hle1 : applyDiscretionaryM62
      (applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false) m62
      ≤ applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false :=
    tck62_never_increases _ _
  have hle2 : applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false ≤ 9 * daysPerYear := by
    unfold applyAgeReduction
    have hnot12 : ¬ (age < 12) := by omega
    simp only [hnot12, hHi, ↓reduceIte, Bool.false_eq_true]
    exact Nat.min_le_right _ _
  exact Nat.le_trans hle1 hle2

/-- TCK m. 31/3: 15-18 yaş grubunda olağan rejimde süreli hapis cezası ASLA 15 yılı (5.475 günü) aşamaz. -/
theorem tck31_age15to18_cap (baseDays age q : Nat) (att aid m62 : Bool)
    (hLo : 15 ≤ age) (hHi : age < 18) :
    computeFinalPenaltyDays baseDays age att q aid m62 false ≤ 15 * daysPerYear := by
  unfold computeFinalPenaltyDays
  have hle1 : applyDiscretionaryM62
      (applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false) m62
      ≤ applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false :=
    tck62_never_increases _ _
  have hle2 : applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age false ≤ 15 * daysPerYear := by
    unfold applyAgeReduction
    have hnot12 : ¬ (age < 12) := by omega
    have hnot15 : ¬ (age < 15) := by omega
    simp only [hnot12, hnot15, hHi, ↓reduceIte, Bool.false_eq_true]
    exact Nat.min_le_right _ _
  exact Nat.le_trans hle1 hle2

/-- TCK m. 31/4 (7593/2 md.): 12-15 yaş grubunda 3. fıkra uygulandığında dahi süreli hapis 15 yılı aşamaz. -/
theorem tck31_f4_12to15_cap (baseDays age q : Nat) (att aid m62 : Bool)
    (hLo : 12 ≤ age) (hHi : age < 15) :
    computeFinalPenaltyDays baseDays age att q aid m62 true ≤ 15 * daysPerYear := by
  unfold computeFinalPenaltyDays
  have hle1 : applyDiscretionaryM62
      (applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age true) m62
      ≤ applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age true :=
    tck62_never_increases _ _
  have hle2 : applyAgeReduction (applyAiding (applyAttempt baseDays att q) aid) age true ≤ 15 * daysPerYear := by
    unfold applyAgeReduction
    have hnot12 : ¬ (age < 12) := by omega
    simp only [hnot12, hHi, ↓reduceIte]
    exact Nat.min_le_right _ _
  exact Nat.le_trans hle1 hle2

/-- TCK m. 31/4 monotonluk teoremi: 7593 sayılı Kanunla eklenen 4. fıkra istisnası
    hiçbir yaş ve temel ceza için cezayı olağan rejimden daha aşağı çekmez. -/
theorem tck31_f4_never_reduces (days age : Nat) :
    applyAgeReduction days age false ≤ applyAgeReduction days age true := by
  unfold applyAgeReduction
  by_cases h12 : age < 12
  · simp [h12]
  · by_cases h15 : age < 15
    · simp only [h12, h15, ↓reduceIte, Bool.false_eq_true]
      apply Nat.le_min.mpr
      constructor
      · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
      · exact Nat.le_trans (Nat.min_le_right _ _) (by unfold daysPerYear; omega)
    · by_cases h18 : age < 18
      · simp only [h12, h15, h18, ↓reduceIte, Bool.false_eq_true]
        exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
      · simp [h12, h15, h18]

/-- TCK m. 39/1: Yardım edenin cezası süreli hapiste ASLA 8 yılı aşamaz. -/
theorem tck39_aiding_cap (d : Nat) :
    applyAiding d true ≤ 8 * daysPerYear := by
  unfold applyAiding
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact Nat.min_le_right _ _

/-- TCK m. 66/2: Çocuklarda dava zamanaşımı her zaman yetişkin süresinden kısa veya eşittir. -/
theorem tck66_minor_le_adult (c : PenaltyCeiling) (age : Nat) :
    statuteOfLimitationsMonths c age ≤ baseLimitationMonths c := by
  unfold statuteOfLimitationsMonths
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.div_le_self _ _
    · split
      · omega
      · exact Nat.le_refl _

/-- TCK m. 31/2 (12-14 yaş grubu) algılama ve davranışlarını yönlendirme yeteneği tespiti (ADV-049 takip). -/
inductive Culpability12to14 where
  | present       -- Yetenek tespit edilmiş (m. 31/2 indirimi uygulanır)
  | absent        -- Yetenek yeterince gelişmemiş (ceza sorumluluğu yok, yalnız güvenlik tedbiri)
  | undetermined  -- Dosyada tespit yok/belirsiz (kesin sayısal ceza hesaplanamaz)
  deriving DecidableEq, Repr

/-- TCK m. 31/2 kusur yeteneği durumunu koruyan ceza sonucu. -/
inductive PenaltyOutcome where
  | computed (days : Nat)
  | noCriminalLiability
  | culpabilityUndetermined
  deriving DecidableEq, Repr

/-- TCK m. 61 + m. 31/2 kusur yeteneği durumunu gözeten sonuç hesabı.
    - yaş < 12: mutlak ceza sorumsuzluğu (`.noCriminalLiability`)
    - 12 ≤ yaş < 15 ve `.absent`: ceza sorumluluğu yok (`.noCriminalLiability`)
    - 12 ≤ yaş < 15 ve `.undetermined`: kesin sayısal sonuç üretilmez (`.culpabilityUndetermined`)
    - aksi halde `computeFinalPenaltyDays` ile hesaplanan gün sayısı (`.computed`). -/
def computeFinalPenaltyOutcome
    (baseDays : Nat)
    (age : Nat)
    (culpability : Culpability12to14 := .present)
    (isAttempt : Bool := false)
    (attemptQuarter : Nat := 2)
    (isAiding : Bool := false)
    (applyM62 : Bool := false)
    (applyM31F4 : Bool := false) : PenaltyOutcome :=
  if age < 12 then .noCriminalLiability
  else if age < 15 then
    match culpability with
    | .absent       => .noCriminalLiability
    | .undetermined => .culpabilityUndetermined
    | .present      => .computed (computeFinalPenaltyDays baseDays age isAttempt attemptQuarter isAiding applyM62 applyM31F4)
  else
    .computed (computeFinalPenaltyDays baseDays age isAttempt attemptQuarter isAiding applyM62 applyM31F4)

/-- ADV-049 takip teoremi: 12-14 yaş grubunda algılama/yönlendirme yeteneği yoksa
    (m. 31/4 seçilse dahi) ceza sorumluluğu yoktur. -/
theorem tck31_12to14_absent_no_liability
    (baseDays age q : Nat) (att aid m62 f4 : Bool)
    (hLo : 12 ≤ age) (hHi : age < 15) :
    computeFinalPenaltyOutcome baseDays age .absent att q aid m62 f4 = .noCriminalLiability := by
  unfold computeFinalPenaltyOutcome
  have hnot12 : ¬ (age < 12) := by omega
  simp [hnot12, hHi]

/-- ADV-049 takip teoremi: 12-14 yaş grubunda kusur yeteneği belirsizse kesin sayısal ceza üretilmez. -/
theorem tck31_12to14_undetermined_blocks_numeric
    (baseDays age q : Nat) (att aid m62 f4 : Bool)
    (hLo : 12 ≤ age) (hHi : age < 15) :
    computeFinalPenaltyOutcome baseDays age .undetermined att q aid m62 f4 = .culpabilityUndetermined := by
  unfold computeFinalPenaltyOutcome
  have hnot12 : ¬ (age < 12) := by omega
  simp [hnot12, hHi]

/-- Somut TCK m. 31 (7593/2 dahil) / m. 61 / m. 62 / m. 66 örnekleri (`by decide`, sıfır `sorry`). -/
theorem tck_verified_examples :
    computeFinalPenaltyDays (10 * 365) 11 false 2 false false false = 0 ∧
    computeFinalPenaltyDays (10 * 365) 11 false 2 false false true = 0 ∧
    computeFinalPenaltyDays (20 * 365) 13 false 2 false false false = 9 * 365 ∧
    computeFinalPenaltyDays (20 * 365) 14 false 2 false false false = 9 * 365 ∧
    computeFinalPenaltyDays (20 * 365) 14 false 2 false false true = 4866 ∧
    computeFinalPenaltyDays (24 * 365) 16 false 2 false false false = 15 * 365 ∧
    computeFinalPenaltyDays (24 * 365) 16 false 2 false false true = 24 * 365 ∧
    computeFinalPenaltyDays (12 * 365) 16 false 2 false true false = 2433 ∧
    computeFinalPenaltyOutcome (20 * 365) 13 .present false 2 false false false = .computed (9 * 365) ∧
    computeFinalPenaltyOutcome (20 * 365) 13 .absent false 2 false false false = .noCriminalLiability ∧
    computeFinalPenaltyOutcome (20 * 365) 13 .undetermined false 2 false false false = .culpabilityUndetermined ∧
    computeFinalPenaltyOutcome (24 * 365) 16 .undetermined false 2 false false false = .computed (15 * 365) ∧
    statuteOfLimitationsMonths .aggravatedLife 25 = 360 ∧
    statuteOfLimitationsMonths .aggravatedLife 16 = 240 ∧
    statuteOfLimitationsMonths .aggravatedLife 13 = 180 ∧
    statuteOfLimitationsMonths .yearsLe5OrFine 25 = 96 ∧
    statuteOfLimitationsMonths .yearsLe5OrFine 13 = 48 := by
  decide

end TrLaw.Codes.Tck5237

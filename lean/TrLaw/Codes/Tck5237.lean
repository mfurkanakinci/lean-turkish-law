/-
  TrLaw/Codes/Tck5237.lean
  5237 sayılı Türk Ceza Kanunu çalıştırılabilir ceza bireyselleştirme, zaman
  bakımından uygulama (m. 7/2 lehe kanun ve geriye yürümezlik) ve dava
  zamanaşımı çekirdeği (m. 31 Yaş Küçüklüğü ve 7593/2 md. ile eklenen m. 31/4,
  m. 35 Teşebbüs, m. 39 Yardım Etme, m. 61 Sıralı Hesap, m. 62 Takdiri İndirim,
  m. 66 Dava Zamanaşımı).

  Tüm üst sınır, ceza ehliyeti, m. 31/4 monotonluk, m. 7/2 zaman bakımından
  uygulanabilirlik ve zamanaşımı teoremleri Lean 4 çekirdeğinde sıfır `sorry`
  ile kanıtlanmıştır.
-/

import TrLaw.Codes.Tatiller2429

namespace TrLaw.Codes.Tck5237

open TrLaw.Iyuk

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

/-! ### TCK m. 7/2 Zaman Bakımından Uygulama (L1.5 — Geriye Yürümezlik ve Lehe Kanun) -/

/-- 5237 sayılı TCK yürürlük tarihi (1 Haziran 2005). -/
def tck5237EffectiveDate : SimpleDate := ⟨2005, 6, 1⟩

/-- 5377 sayılı Kanun yürürlük tarihi (kabul: 29/6/2005, RG: 8/7/2005-25869). -/
def law5377EffectiveDate : SimpleDate := ⟨2005, 7, 8⟩

/-- 7593 sayılı Kanun m. 2 (TCK m. 31/4) yürürlük tarihi (kabul: 8/8/2026, RG: 18/8/2026-33344). -/
def law7593EffectiveDate : SimpleDate := ⟨2026, 8, 18⟩

/-- TCK m. 31'in 5237 sayılı Kanun dönemindeki üç tarihsel sürümü. -/
inductive Tck31Version where
  /-- 1/6/2005 – 7/7/2005: ilk metin (12-15 yaş tavan 7 yıl, 15-18 yaş tavan 12 yıl). -/
  | v2005_original
  /-- 8/7/2005 – 17/8/2026: 5377/5 md. değişikliği (9 yıl ve 15 yıl tavan, m. 31/4 yok). -/
  | v2005_5377
  /-- 18/8/2026 ve sonrası: 7593/2 md. ekli güncel metin (9/15 olağan tavan + m. 31/4 istisnası). -/
  | v2026_7593
  deriving DecidableEq, Repr

/-- Belirli bir tarihte yürürlükte olan TCK m. 31 sürümünü belirler. -/
def tck31VersionAt (d : SimpleDate) : Tck31Version :=
  if toEpochDay d < toEpochDay law5377EffectiveDate then .v2005_original
  else if toEpochDay d < toEpochDay law7593EffectiveDate then .v2005_5377
  else .v2026_7593

/-- Seçilen TCK m. 31 sürümüne göre yaş küçüklüğü indirimi ve üst sınır hesabı. -/
def applyAgeReductionForVersion (ver : Tck31Version) (days age : Nat)
    (eligibleM31F4 : Bool := false) : Nat :=
  match ver with
  | .v2005_original =>
      if age < 12 then 0
      else if age < 15 then Nat.min (days / 2) (7 * daysPerYear)
      else if age < 18 then Nat.min ((days * 2) / 3) (12 * daysPerYear)
      else days
  | .v2005_5377 => applyAgeReduction days age false
  | .v2026_7593 => applyAgeReduction days age eligibleM31F4

/-- Belirli bir TCK m. 31 sürümünde TCK m. 61 sıralı ceza hesabı (gün cinsinden). -/
def computePenaltyDaysForVersion
    (ver : Tck31Version)
    (baseDays age : Nat)
    (isAttempt : Bool := false)
    (attemptQuarter : Nat := 2)
    (isAiding : Bool := false)
    (applyM62 : Bool := false)
    (eligibleM31F4 : Bool := false) : Nat :=
  let d1 := applyAttempt baseDays isAttempt attemptQuarter
  let d2 := applyAiding d1 isAiding
  let d3 := applyAgeReductionForVersion ver d2 age eligibleM31F4
  applyDiscretionaryM62 d3 applyM62

/-- TCK m. 7/2 zaman bakımından uygulama sonucu (suç tarihi ve karar tarihi karşılaştırması). -/
structure TckTemporalResult where
  offenseVersion           : Tck31Version
  decisionVersion          : Tck31Version
  appliedVersion           : Tck31Version
  offenseFinalDays         : Nat
  decisionFinalDays        : Nat
  appliedFinalDays         : Nat
  harsherBlockedByM7_2     : Bool
  retroactiveMilderApplied : Bool
  deriving DecidableEq, Repr

/-- TCK m. 7/2: Suç tarihi ile karar tarihindeki yürürlük sürümlerini karşılaştırır;
    aleyhe değişikliği geriye yürütmez, failin lehine olan sürümü uygular. -/
def computeTck7_2Temporal
    (baseDays age : Nat)
    (isAttempt : Bool := false)
    (attemptQuarter : Nat := 2)
    (isAiding : Bool := false)
    (applyM62 : Bool := false)
    (eligibleM31F4 : Bool := false)
    (offenseDate decisionDate : SimpleDate) : TckTemporalResult :=
  let effDecisionDate :=
    if toEpochDay decisionDate < toEpochDay offenseDate then offenseDate else decisionDate
  let offVer := tck31VersionAt offenseDate
  let decVer := tck31VersionAt effDecisionDate
  let offDays := computePenaltyDaysForVersion offVer baseDays age isAttempt attemptQuarter isAiding applyM62 eligibleM31F4
  let decDays := computePenaltyDaysForVersion decVer baseDays age isAttempt attemptQuarter isAiding applyM62 eligibleM31F4
  if decDays < offDays then
    { offenseVersion := offVer
      decisionVersion := decVer
      appliedVersion := decVer
      offenseFinalDays := offDays
      decisionFinalDays := decDays
      appliedFinalDays := decDays
      harsherBlockedByM7_2 := false
      retroactiveMilderApplied := true }
  else
    { offenseVersion := offVer
      decisionVersion := decVer
      appliedVersion := offVer
      offenseFinalDays := offDays
      decisionFinalDays := decDays
      appliedFinalDays := offDays
      harsherBlockedByM7_2 := decide (offDays < decDays)
      retroactiveMilderApplied := false }

/-- TCK m. 7/2 geriye yürümezlik teoremi: Sonradan yürürlüğe giren kanun hiçbir girdi için
    suç tarihindeki kanundan daha ağır sonuç üretemez. -/
theorem tck7_2_never_harsher_than_offense_law
    (baseDays age q : Nat) (att aid m62 f4 : Bool) (offDate decDate : SimpleDate) :
    let res := computeTck7_2Temporal baseDays age att q aid m62 f4 offDate decDate
    res.appliedFinalDays ≤ res.offenseFinalDays := by
  unfold computeTck7_2Temporal
  dsimp only
  split <;> split <;> dsimp only <;> omega

/-- TCK m. 7/2 lehe kanun teoremi: Uygulanan sonuç daima suç tarihi sürümü ile karar tarihi
    sürümünden daha hafif (küçük) olanına eşittir. -/
theorem tck7_2_selects_milder_of_versions
    (baseDays age q : Nat) (att aid m62 f4 : Bool) (offDate decDate : SimpleDate) :
    let res := computeTck7_2Temporal baseDays age att q aid m62 f4 offDate decDate
    res.appliedFinalDays = Nat.min res.offenseFinalDays res.decisionFinalDays := by
  unfold computeTck7_2Temporal
  dsimp only
  split <;> split <;> dsimp only <;> simp only [Nat.min_def] <;> split <;> omega

/-- 7593/2 değişikliği (v2026_7593), hiçbir girdi için 5377 sürümünden daha hafif ceza üretmez. -/
theorem tck31_version_monotone_5377_le_7593 (days age : Nat) (f4 : Bool) :
    applyAgeReductionForVersion .v2005_5377 days age f4 ≤
      applyAgeReductionForVersion .v2026_7593 days age f4 := by
  unfold applyAgeReductionForVersion
  cases f4
  · exact Nat.le_refl _
  · exact tck31_f4_never_reduces days age

/-- TCK m. 7/2 koruma teoremi: 5377 döneminde (8/7/2005 - 17/8/2026) işlenen hiçbir suçta
    7593/2 md. geriye yürüyerek `v2026_7593` sürümünü uygulatamaz. -/
theorem tck7_2_blocks_7593_before_rg_date
    (baseDays age q : Nat) (att aid m62 f4 : Bool) (offDate decDate : SimpleDate)
    (hAfter5377 : toEpochDay law5377EffectiveDate ≤ toEpochDay offDate)
    (hBefore7593 : toEpochDay offDate < toEpochDay law7593EffectiveDate)
    (hDecAfter : toEpochDay law7593EffectiveDate ≤ toEpochDay decDate) :
    let res := computeTck7_2Temporal baseDays age att q aid m62 f4 offDate decDate
    res.appliedVersion = .v2005_5377 ∧
    res.appliedFinalDays = computePenaltyDaysForVersion .v2005_5377 baseDays age att q aid m62 f4 := by
  have hDecGeOff : ¬ (toEpochDay decDate < toEpochDay offDate) := by omega
  have hOffVer : tck31VersionAt offDate = .v2005_5377 := by
    unfold tck31VersionAt
    have h1 : ¬ (toEpochDay offDate < toEpochDay law5377EffectiveDate) := by omega
    simp [h1, hBefore7593]
  have hDecVer : tck31VersionAt decDate = .v2026_7593 := by
    unfold tck31VersionAt
    have hEpochOrd : toEpochDay law5377EffectiveDate < toEpochDay law7593EffectiveDate := by decide
    have h1 : ¬ (toEpochDay decDate < toEpochDay law5377EffectiveDate) := by omega
    have h2 : ¬ (toEpochDay decDate < toEpochDay law7593EffectiveDate) := by omega
    simp [h1, h2]
  have hMonoAge :
      applyAgeReductionForVersion .v2005_5377 (applyAiding (applyAttempt baseDays att q) aid) age f4 ≤
        applyAgeReductionForVersion .v2026_7593 (applyAiding (applyAttempt baseDays att q) aid) age f4 :=
    tck31_version_monotone_5377_le_7593 _ age f4
  have hMonoDays :
      computePenaltyDaysForVersion .v2005_5377 baseDays age att q aid m62 f4 ≤
        computePenaltyDaysForVersion .v2026_7593 baseDays age att q aid m62 f4 := by
    unfold computePenaltyDaysForVersion applyDiscretionaryM62
    cases m62
    · exact hMonoAge
    · dsimp only
      exact Nat.div_le_div_right (Nat.mul_le_mul_right 5 hMonoAge)
  have hNotLt :
      ¬ (computePenaltyDaysForVersion .v2026_7593 baseDays age att q aid m62 f4 <
          computePenaltyDaysForVersion .v2005_5377 baseDays age att q aid m62 f4) := by omega
  unfold computeTck7_2Temporal
  simp [hDecGeOff, hOffVer, hDecVer, hNotLt]

/-- Somut TCK m. 7/2 sınır örnekleri (`by decide`, sıfır `sorry`):
    1. 15/6/2005 suçu (5377 öncesi), 10/1/2006 kararı -> 2005 ilk metni (12 yıl tavan) ultra-aktif uygulanır.
    2. 10/8/2026 suçu (7593 kabulünden sonra, 18/8/2026 RG yayımından önce!) -> 7593/2 geriye yürümez (15 yıl).
    3. 18/8/2026 suçu (7593 RG yürürlük günü) -> 7593/2 uygulanabilir (24 yıl). -/
theorem tck7_2_verified_temporal_examples :
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false false ⟨2005, 6, 15⟩ ⟨2006, 1, 10⟩).appliedVersion = .v2005_original ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false false ⟨2005, 6, 15⟩ ⟨2006, 1, 10⟩).appliedFinalDays = 12 * 365 ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false false ⟨2005, 6, 15⟩ ⟨2006, 1, 10⟩).harsherBlockedByM7_2 = true ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 10⟩ ⟨2026, 10, 1⟩).appliedVersion = .v2005_5377 ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 10⟩ ⟨2026, 10, 1⟩).appliedFinalDays = 15 * 365 ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 10⟩ ⟨2026, 10, 1⟩).harsherBlockedByM7_2 = true ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 18⟩ ⟨2026, 10, 1⟩).appliedVersion = .v2026_7593 ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 18⟩ ⟨2026, 10, 1⟩).appliedFinalDays = 24 * 365 ∧
    (computeTck7_2Temporal (24 * 365) 16 false 2 false false true ⟨2026, 8, 18⟩ ⟨2026, 10, 1⟩).harsherBlockedByM7_2 = false := by
  decide

/-! ### TCK m. 31/4 Suç Türü Tip Güvenliği (7593/2 md. Katalog Sınırı) -/

/-- TCK m. 31/4 (8/8/2026-7593/2 md.) katalog suç türleri:
    Yalnızca kasten öldürme (m. 81, 82) ile neticesi sebebiyle ağırlaşmış yaralama
    (m. 87 fıkra 2 ve 4) suçlarında m. 31/4 takdiri uygulanabilir. -/
inductive Tck31OffenseCategory where
  | kastenOldurmeM81          -- TCK m. 81
  | nitelikliKastenOldurmeM82 -- TCK m. 82
  | neticesiAgirYaralamaM87_2 -- TCK m. 87/2
  | neticesiAgirYaralamaM87_4 -- TCK m. 87/4
  | digerSuc                  -- Katalog dışı herhangi bir suç (m. 31/4 ASLA uygulanamaz)
  deriving DecidableEq, Repr

/-- Bir suç türünün TCK m. 31/4 kataloğuna girip girmediğini döndürür. -/
def isM31F4CatalogOffense : Tck31OffenseCategory → Bool
  | .digerSuc => false
  | _         => true

/-- TCK m. 31 + m. 61 + m. 7/2 için tiplenmiş hukuki olgular. -/
structure TckSentencingInput where
  baseDays           : Nat
  age                : Nat
  offense            : Tck31OffenseCategory := .digerSuc
  culpability12to14  : Culpability12to14    := .present
  isAttempt          : Bool                 := false
  attemptQuarter     : Nat                  := 2
  isAiding           : Bool                 := false
  applyM62           : Bool                 := false
  judgeAppliesM31F4  : Bool                 := false
  deriving DecidableEq, Repr

/-- Katalog dışı suçlarda hakimin m. 31/4 takdiri bayrağı `true` olsa dahi m. 31/4 devre dışı kalır. -/
def effectiveM31F4 (offense : Tck31OffenseCategory) (judgeAppliesM31F4 : Bool) : Bool :=
  isM31F4CatalogOffense offense && judgeAppliesM31F4

/-- Suç türü tipini zorunlu kılan TCK m. 31 / m. 61 sonuç hesabı. -/
def computeTypedPenaltyOutcome (inp : TckSentencingInput) : PenaltyOutcome :=
  computeFinalPenaltyOutcome
    inp.baseDays inp.age inp.culpability12to14
    inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)

/-- Suç türü tipini zorunlu kılan TCK m. 7/2 zaman bakımından uygulama hesabı. -/
def computeTck7_2TypedTemporal
    (inp : TckSentencingInput) (offenseDate decisionDate : SimpleDate) : TckTemporalResult :=
  computeTck7_2Temporal
    inp.baseDays inp.age inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62
    (effectiveM31F4 inp.offense inp.judgeAppliesM31F4)
    offenseDate decisionDate

/-- Katalog dışı bir suçta (`digerSuc`), 12-15 yaş grubunda `judgeAppliesM31F4 = true` verilse dahi
    süreli hapis cezası ASLA 9 yılı (3.285 günü) aşamaz. -/
theorem tck31_non_catalog_offense_blocks_f4_12to15
    (inp : TckSentencingInput)
    (hOff : inp.offense = .digerSuc)
    (hLo : 12 ≤ inp.age) (hHi : inp.age < 15) (hCulp : inp.culpability12to14 = .present) :
    ∃ d, computeTypedPenaltyOutcome inp = .computed d ∧ d ≤ 9 * daysPerYear := by
  unfold computeTypedPenaltyOutcome computeFinalPenaltyOutcome effectiveM31F4
  rw [hOff, hCulp]
  have hnot12 : ¬ (inp.age < 12) := by omega
  simp only [isM31F4CatalogOffense, Bool.false_and, hnot12, hHi, ↓reduceIte]
  refine ⟨computeFinalPenaltyDays inp.baseDays inp.age inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62 false, rfl, ?_⟩
  exact tck31_age12to15_cap inp.baseDays inp.age inp.attemptQuarter inp.isAttempt inp.isAiding inp.applyM62 hLo hHi

/-- Katalog dışı bir suçta (`digerSuc`), 15-18 yaş grubunda `judgeAppliesM31F4 = true` verilse dahi
    süreli hapis cezası ASLA 15 yılı (5.475 günü) aşamaz. -/
theorem tck31_non_catalog_offense_blocks_f4_15to18
    (inp : TckSentencingInput)
    (hOff : inp.offense = .digerSuc)
    (hLo : 15 ≤ inp.age) (hHi : inp.age < 18) :
    ∃ d, computeTypedPenaltyOutcome inp = .computed d ∧ d ≤ 15 * daysPerYear := by
  unfold computeTypedPenaltyOutcome computeFinalPenaltyOutcome effectiveM31F4
  rw [hOff]
  have hnot12 : ¬ (inp.age < 12) := by omega
  have hnot15 : ¬ (inp.age < 15) := by omega
  simp only [isM31F4CatalogOffense, Bool.false_and, hnot12, hnot15, ↓reduceIte]
  refine ⟨computeFinalPenaltyDays inp.baseDays inp.age inp.isAttempt inp.attemptQuarter inp.isAiding inp.applyM62 false, rfl, ?_⟩
  exact tck31_age15to18_cap inp.baseDays inp.age inp.attemptQuarter inp.isAttempt inp.isAiding inp.applyM62 hLo hHi

/-- Katalog dışı bir suçta (`digerSuc`), 7593/2 yürürlük tarihinden SONRA (18/8/2026+) işlense dahi
    `v2026_7593` sürümü 5377 sürümüyle birebir aynı cezayı verir (m. 31/4 genişletilemez). -/
theorem tck7_2_non_catalog_7593_equals_5377
    (inp : TckSentencingInput) (hOff : inp.offense = .digerSuc) :
    computePenaltyDaysForVersion .v2026_7593 inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
      inp.isAiding inp.applyM62 (effectiveM31F4 inp.offense inp.judgeAppliesM31F4) =
    computePenaltyDaysForVersion .v2005_5377 inp.baseDays inp.age inp.isAttempt inp.attemptQuarter
      inp.isAiding inp.applyM62 false := by
  unfold computePenaltyDaysForVersion applyAgeReductionForVersion effectiveM31F4
  rw [hOff]
  simp [isM31F4CatalogOffense]

/-- Somut suç türü tip güvenliği örnekleri (`by decide`, sıfır `sorry`). -/
example :
    computeTypedPenaltyOutcome { baseDays := 24 * 365, age := 16, offense := .digerSuc, judgeAppliesM31F4 := true }
      = .computed (15 * 365) ∧
    computeTypedPenaltyOutcome { baseDays := 24 * 365, age := 16, offense := .kastenOldurmeM81, judgeAppliesM31F4 := true }
      = .computed (24 * 365) ∧
    computeTypedPenaltyOutcome { baseDays := 20 * 365, age := 14, offense := .digerSuc, judgeAppliesM31F4 := true }
      = .computed (9 * 365) ∧
    computeTypedPenaltyOutcome { baseDays := 20 * 365, age := 14, offense := .neticesiAgirYaralamaM87_4, judgeAppliesM31F4 := true }
      = .computed 4866 := by
  decide

end TrLaw.Codes.Tck5237

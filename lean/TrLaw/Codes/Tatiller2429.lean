/-
  TrLaw/Codes/Tatiller2429.lean
  2429 sayılı Ulusal Bayram ve Genel Tatiller Hakkında Kanun (m. 1 ve m. 2/A-B-C)
  paylaşılan resmî tatil, dini bayram (2020–2035 Diyanet takvimi) ve yarım gün arefe
  (28 Ekim + Ramazan/Kurban Arefeleri) takvimi ile ortak iş günü uzama motoru.

  Hem 6100 sayılı HMK (m. 93) hem 2577 sayılı İYUK (m. 8/2) süre motorları bu ortak
  modülü kullanır. Tüm teoremler sıfır `sorry` ve yalnız standart çekirdek aksiyomları
  ile kanıtlanmıştır.
-/

namespace TrLaw.Iyuk

/-- Miladi takvim tarihi (yıl ≥ 1970, ay 1..12, gün 1..31). -/
structure SimpleDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

instance : ToString SimpleDate where
  toString d :=
    let pad (n : Nat) := if n < 10 then s!"0{n}" else s!"{n}"
    s!"{d.year}-{pad d.month}-{pad d.day}"

/-- Artık yıl kuralı (Miladi takvim). -/
def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

/-- Bir ayın gün sayısı. -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11              => 30
  | 2                           => if isLeapYear y then 29 else 28
  | _                           => 30

/-- Bir tarihe 1 gün ekler. -/
def nextDay (d : SimpleDate) : SimpleDate :=
  let dim := daysInMonth d.year d.month
  if d.day < dim then
    { d with day := d.day + 1 }
  else if d.month < 12 then
    { year := d.year, month := d.month + 1, day := 1 }
  else
    { year := d.year + 1, month := 1, day := 1 }

/-- Bir tarihe `n` takvim günü ekler. -/
def addDays (d : SimpleDate) : Nat → SimpleDate
  | 0     => d
  | n + 1 => addDays (nextDay d) n

/-- Miladi takvimde `y` yılından önce geçmiş toplam artık yıl sayısı (O(1) kapalı formül). -/
def leapYearsBefore (y : Nat) : Nat :=
  let p := y - 1
  p / 4 - p / 100 + p / 400

/-- 1970-01-01 referanslı geçmiş yıl günleri (O(1) kapalı formül, özyinelemesiz). -/
def daysBeforeYear (y : Nat) : Nat :=
  if y ≤ 1970 then 0
  else (y - 1970) * 365 + (leapYearsBefore y - leapYearsBefore 1970)

/-- Yıl içinde `m` ayından önce geçmiş toplam gün sayısı (O(1) kapalı tablo). -/
def daysBeforeMonth (y m : Nat) : Nat :=
  let leap := if isLeapYear y then 1 else 0
  match m with
  | 1  => 0
  | 2  => 31
  | 3  => 59 + leap
  | 4  => 90 + leap
  | 5  => 120 + leap
  | 6  => 151 + leap
  | 7  => 181 + leap
  | 8  => 212 + leap
  | 9  => 243 + leap
  | 10 => 273 + leap
  | 11 => 304 + leap
  | 12 => 334 + leap
  | _  => 365 + leap

/-- 1970-01-01 = 0 olacak şekilde gün numarası. -/
def toEpochDay (d : SimpleDate) : Nat :=
  daysBeforeYear d.year + daysBeforeMonth d.year d.month + (d.day - 1)

/-- Haftanın günü: 0=Pazar, 1=Pazartesi, ..., 5=Cuma, 6=Cumartesi.
    (1970-01-01 Perşembe = 4 olduğundan `(epochDay + 4) % 7`.) -/
def dayOfWeek (d : SimpleDate) : Nat :=
  (toEpochDay d + 4) % 7

/-- Haftanın günü Türkçe adı. -/
def dayOfWeekName (d : SimpleDate) : String :=
  match dayOfWeek d with
  | 0 => "Pazar"
  | 1 => "Pazartesi"
  | 2 => "Salı"
  | 3 => "Çarşamba"
  | 4 => "Perşembe"
  | 5 => "Cuma"
  | _ => "Cumartesi"

/-- Hafta sonu kontrolü (Cumartesi=6, Pazar=0). -/
def isWeekend (d : SimpleDate) : Bool :=
  let dow := dayOfWeek d
  dow == 0 || dow == 6

end TrLaw.Iyuk

namespace TrLaw.Codes.Tatiller2429

open TrLaw.Iyuk

/-- 2429 sayılı Kanun takvimi için tarih kısaltması (`TrLaw.Iyuk.SimpleDate`). -/
abbrev Date := TrLaw.Iyuk.SimpleDate

/-- Diyanet dini bayram ve arefe tablosunun kapsadığı en erken yıl (dahil). -/
def religiousCalendarMinYear : Nat := 2020

/-- Diyanet dini bayram ve arefe tablosunun kapsadığı en geç yıl (dahil). -/
def religiousCalendarMaxYear : Nat := 2035

/-- Verilen tarih 2020–2035 Diyanet dini tatil tablosu kapsamı içinde mi? -/
def inReligiousCalendarRange (d : Date) : Bool :=
  d.year ≥ religiousCalendarMinYear && d.year ≤ religiousCalendarMaxYear

/-- Süre hesabında kullanılan tüm günlerin 2020–2035 Diyanet dini tatil tablosu
    kapsamında doğrulanıp doğrulanmadığını bildiren durum (ADV-047). -/
inductive CalendarCoverageStatus where
  | verified2020_2035
  | outOfReligiousCalendarRange
  deriving DecidableEq, Repr

instance : ToString CalendarCoverageStatus where
  toString
    | .verified2020_2035           => "Doğrulandı (2020-2035 Diyanet takvimi)"
    | .outOfReligiousCalendarRange => "Dini tatil takvimi doğrulanmadı (2020-2035 tablo dışı)"

/-- 2429 sayılı Kanun tatil türü:
    - `fixed`: Sabit yıllık ulusal bayram ve genel tatiller (m. 1, m. 2/A, m. 2/C)
    - `religious`: Dini bayramlar — Ramazan (3 gün) ve Kurban (4 gün) (m. 2/B)
    - `halfDayEve`: Saat 13.00'ten itibaren yarım gün resmî tatil (28 Ekim + dini bayram arefeleri) -/
inductive HolidayKind where
  | fixed
  | religious
  | halfDayEve
  deriving DecidableEq, Repr

instance : ToString HolidayKind where
  toString
    | .fixed      => "Sabit Resmî Tatil (2429 s. K.)"
    | .religious  => "Dini Bayram (2429 s. K. m. 2/B)"
    | .halfDayEve => "Yarım Gün Arefe (2429 s. K. — 13.00'ten itibaren)"

/-- 2429 sayılı Kanun sabit yıllık resmî tatilleri (tam gün). -/
def fixedHolidayName? (d : Date) : Option String :=
  match d.month, d.day with
  | 1,  1  => some "Yılbaşı (1 Ocak — 2429 s. K. m. 2/C)"
  | 4,  23 => some "Ulusal Egemenlik ve Çocuk Bayramı (23 Nisan — 2429 s. K. m. 2/A)"
  | 5,  1  => some "Emek ve Dayanışma Günü (1 Mayıs — 2429 s. K. m. 2/C)"
  | 5,  19 => some "Atatürk'ü Anma, Gençlik ve Spor Bayramı (19 Mayıs — 2429 s. K. m. 2/A)"
  | 7,  15 => some "Demokrasi ve Millî Birlik Günü (15 Temmuz — 2429 s. K. m. 2/C)"
  | 8,  30 => some "Zafer Bayramı (30 Ağustos — 2429 s. K. m. 2/A)"
  | 10, 29 => some "Cumhuriyet Bayramı (29 Ekim — 2429 s. K. m. 1)"
  | _,  _  => none

/-- 2020–2035 Türkiye Diyanet takvimi Ramazan Bayramı (3 gün, Hicri 1–3 Şevval) ve
    Kurban Bayramı (4 gün, Hicri 10–13 Zilhicce) tam gün resmî tatilleri (2429 m. 2/B).
    Not: 2033 Miladi yılında iki Ramazan Bayramı bulunur (2–4 Ocak ve 23–25 Aralık). -/
def religiousHolidayName? (d : Date) : Option String :=
  match d.year, d.month, d.day with
  -- 2020 (H. 1441): Ramazan 24-26 Mayıs, Kurban 31 Temmuz - 3 Ağustos
  | 2020, 5, 24 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2020, 5, 25 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2020, 5, 26 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2020, 7, 31 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2020, 8,  1 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2020, 8,  2 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2020, 8,  3 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2021 (H. 1442): Ramazan 13-15 Mayıs, Kurban 20-23 Temmuz
  | 2021, 5, 13 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2021, 5, 14 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2021, 5, 15 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2021, 7, 20 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2021, 7, 21 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2021, 7, 22 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2021, 7, 23 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2022 (H. 1443): Ramazan 2-4 Mayıs, Kurban 9-12 Temmuz
  | 2022, 5,  2 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2022, 5,  3 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2022, 5,  4 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2022, 7,  9 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2022, 7, 10 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2022, 7, 11 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2022, 7, 12 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2023 (H. 1444): Ramazan 21-23 Nisan, Kurban 28 Haziran - 1 Temmuz
  | 2023, 4, 21 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2023, 4, 22 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2023, 4, 23 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2023, 6, 28 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2023, 6, 29 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2023, 6, 30 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2023, 7,  1 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2024 (H. 1445): Ramazan 10-12 Nisan, Kurban 16-19 Haziran
  | 2024, 4, 10 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2024, 4, 11 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2024, 4, 12 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2024, 6, 16 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2024, 6, 17 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2024, 6, 18 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2024, 6, 19 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2025 (H. 1446): Ramazan 30 Mart - 1 Nisan, Kurban 6-9 Haziran
  | 2025, 3, 30 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2025, 3, 31 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2025, 4,  1 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2025, 6,  6 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2025, 6,  7 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2025, 6,  8 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2025, 6,  9 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2026 (H. 1447): Ramazan 20-22 Mart, Kurban 27-30 Mayıs
  | 2026, 3, 20 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2026, 3, 21 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2026, 3, 22 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2026, 5, 27 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2026, 5, 28 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2026, 5, 29 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2026, 5, 30 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2027 (H. 1448): Ramazan 9-11 Mart, Kurban 16-19 Mayıs
  | 2027, 3,  9 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2027, 3, 10 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2027, 3, 11 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2027, 5, 16 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2027, 5, 17 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2027, 5, 18 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2027, 5, 19 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2028 (H. 1449): Ramazan 26-28 Şubat, Kurban 5-8 Mayıs
  | 2028, 2, 26 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2028, 2, 27 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2028, 2, 28 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2028, 5,  5 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2028, 5,  6 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2028, 5,  7 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2028, 5,  8 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2029 (H. 1450): Ramazan 14-16 Şubat, Kurban 24-27 Nisan
  | 2029, 2, 14 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2029, 2, 15 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2029, 2, 16 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2029, 4, 24 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2029, 4, 25 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2029, 4, 26 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2029, 4, 27 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2030 (H. 1451): Ramazan 4-6 Şubat, Kurban 13-16 Nisan
  | 2030, 2,  4 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2030, 2,  5 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2030, 2,  6 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2030, 4, 13 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2030, 4, 14 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2030, 4, 15 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2030, 4, 16 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2031 (H. 1452): Ramazan 24-26 Ocak, Kurban 2-5 Nisan
  | 2031, 1, 24 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2031, 1, 25 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2031, 1, 26 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2031, 4,  2 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2031, 4,  3 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2031, 4,  4 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2031, 4,  5 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2032 (H. 1453): Ramazan 14-16 Ocak, Kurban 22-25 Mart
  | 2032, 1, 14 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2032, 1, 15 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2032, 1, 16 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | 2032, 3, 22 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2032, 3, 23 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2032, 3, 24 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2032, 3, 25 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  -- 2033 (H. 1454 & 1455): 1. Ramazan 2-4 Ocak, Kurban 11-14 Mart, 2. Ramazan 23-25 Aralık
  | 2033, 1,  2 => some "Ramazan Bayramı 1. Günü (H. 1454 — 2429 m. 2/B)"
  | 2033, 1,  3 => some "Ramazan Bayramı 2. Günü (H. 1454 — 2429 m. 2/B)"
  | 2033, 1,  4 => some "Ramazan Bayramı 3. Günü (H. 1454 — 2429 m. 2/B)"
  | 2033, 3, 11 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2033, 3, 12 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2033, 3, 13 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2033, 3, 14 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  | 2033, 12, 23 => some "Ramazan Bayramı 1. Günü (H. 1455 — 2429 m. 2/B)"
  | 2033, 12, 24 => some "Ramazan Bayramı 2. Günü (H. 1455 — 2429 m. 2/B)"
  | 2033, 12, 25 => some "Ramazan Bayramı 3. Günü (H. 1455 — 2429 m. 2/B)"
  -- 2034 (H. 1455 Kurban & 1456 Ramazan): Kurban 1-4 Mart, Ramazan 12-14 Aralık
  | 2034, 3,  1 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2034, 3,  2 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2034, 3,  3 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2034, 3,  4 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  | 2034, 12, 12 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2034, 12, 13 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2034, 12, 14 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  -- 2035 (H. 1456 Kurban & 1457 Ramazan): Kurban 18-21 Şubat, Ramazan 1-3 Aralık
  | 2035, 2, 18 => some "Kurban Bayramı 1. Günü (2429 m. 2/B)"
  | 2035, 2, 19 => some "Kurban Bayramı 2. Günü (2429 m. 2/B)"
  | 2035, 2, 20 => some "Kurban Bayramı 3. Günü (2429 m. 2/B)"
  | 2035, 2, 21 => some "Kurban Bayramı 4. Günü (2429 m. 2/B)"
  | 2035, 12,  1 => some "Ramazan Bayramı 1. Günü (2429 m. 2/B)"
  | 2035, 12,  2 => some "Ramazan Bayramı 2. Günü (2429 m. 2/B)"
  | 2035, 12,  3 => some "Ramazan Bayramı 3. Günü (2429 m. 2/B)"
  | _, _, _ => none

/-- 2429 sayılı Kanun uyarınca saat 13.00'ten itibaren yarım gün resmî tatil olan arefe günleri:
    28 Ekim Cumhuriyet Bayramı Arefesi (m. 1) + 2020–2035 Ramazan ve Kurban Bayramı Arefeleri (m. 2/B).
    HMK m. 93 ve İYUK m. 8/2 uyarınca sürenin son günü yarım gün resmî tatile rastlarsa
    süre takip eden ilk iş gününün çalışma saati bitimine kadar uzar. -/
def halfDayEveName? (d : Date) : Option String :=
  if d.month == 10 && d.day == 28 then
    some "Cumhuriyet Bayramı Arefesi (28 Ekim — 2429 s. K. m. 1, yarım gün)"
  else
    match d.year, d.month, d.day with
    -- 2020–2035 Ramazan Bayramı Arefeleri (Hicri 29/30 Ramazan)
    | 2020, 5, 23 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2021, 5, 12 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2022, 5,  1 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2023, 4, 20 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2024, 4,  9 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2025, 3, 29 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2026, 3, 19 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2027, 3,  8 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2028, 2, 25 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2029, 2, 13 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2030, 2,  3 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2031, 1, 23 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2032, 1, 13 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2033, 1,  1 => some "Ramazan Bayramı Arefesi (H. 1454 — 2429 m. 2/B, yarım gün)"
    | 2033, 12, 22 => some "Ramazan Bayramı Arefesi (H. 1455 — 2429 m. 2/B, yarım gün)"
    | 2034, 12, 11 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2035, 11, 30 => some "Ramazan Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    -- 2020–2035 Kurban Bayramı Arefeleri (Hicri 9 Zilhicce)
    | 2020, 7, 30 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2021, 7, 19 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2022, 7,  8 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2023, 6, 27 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2024, 6, 15 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2025, 6,  5 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2026, 5, 26 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2027, 5, 15 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2028, 5,  4 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2029, 4, 23 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2030, 4, 12 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2031, 4,  1 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2032, 3, 21 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2033, 3, 10 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2034, 2, 28 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | 2035, 2, 17 => some "Kurban Bayramı Arefesi (2429 m. 2/B, yarım gün)"
    | _, _, _ => none

/-- Sabit yıllık resmî tatil mi? -/
def isFixedHoliday (d : Date) : Bool :=
  (fixedHolidayName? d).isSome

/-- 2429 m. 2/B dini bayram (Ramazan 1–3. gün veya Kurban 1–4. gün) mı? -/
def isReligiousHoliday (d : Date) : Bool :=
  (religiousHolidayName? d).isSome

/-- 2429 s. Kanun yarım gün arefe (28 Ekim veya dini bayram arefesi) mi? -/
def isHalfDayEve (d : Date) : Bool :=
  (halfDayEveName? d).isSome

/-- 2429 sayılı Kanun kapsamındaki herhangi bir resmî tatil (sabit + dini + yarım gün arefe) mi? -/
def isResmiTatil (d : Date) : Bool :=
  isFixedHoliday d || isReligiousHoliday d || isHalfDayEve d

/-- Tarihin 2429 sayılı Kanun tatil türü (`fixed` > `religious` > `halfDayEve` öncelikli). -/
def holidayKind? (d : Date) : Option HolidayKind :=
  if isFixedHoliday d then some .fixed
  else if isReligiousHoliday d then some .religious
  else if isHalfDayEve d then some .halfDayEve
  else none

/-- Sürenin son günü olamayacak tatil günü (hafta sonu VEYA 2429 resmî tatili/arefesi). -/
def isNonWorkingDeadlineDay (d : Date) : Bool :=
  isWeekend d || isResmiTatil d

/-- Bir tarihin neden süre son günü olamadığının açıklayıcı metni (CLI raporlaması için). -/
def nonWorkingReason? (d : Date) (extraHolidays : List Date := []) : Option String :=
  let parts : List String :=
    (match fixedHolidayName? d with | some s => [s] | none => []) ++
    (match religiousHolidayName? d with | some s => [s] | none => []) ++
    (match halfDayEveName? d with | some s => [s] | none => []) ++
    (if isWeekend d then [s!"Hafta sonu ({dayOfWeekName d})"] else []) ++
    (if extraHolidays.contains d then ["Ek idari/özel tatil"] else [])
  if parts.isEmpty then none
  else some (String.intercalate " + " parts)

/-- Sınırlı yakıtlı ileri iş günü taraması (bayram + hafta sonu + sabit tatil blokları için). -/
def nextBusinessDayLoop (fuel : Nat) (extraHolidays : List Date) (cur : Date) : Date :=
  match fuel with
  | 0 => cur
  | f + 1 =>
    if isNonWorkingDeadlineDay cur || extraHolidays.contains cur then
      nextBusinessDayLoop f extraHolidays (nextDay cur)
    else
      cur

/-- HMK m. 93 / İYUK m. 8/2 ortak iş günü uzaması:
    Son gün hafta sonuna, sabit resmî tatile, dini bayrama veya yarım gün arefeye
    rastlarsa takip eden ilk çalışma gününe uzatır (14 günlük yakıt en uzun bayram +
    hafta sonu + sabit tatil bloklarını aşar). -/
def nextBusinessDay (d : Date) (extraHolidays : List Date := []) : Date :=
  nextBusinessDayLoop 14 extraHolidays d

/-- İleri iş günü taraması sırasında incelenen TÜM günlerin (başlangıç, atlanan tatiller
    ve bulunan son çalışma günü dahil) 2020–2035 Diyanet dini tatil tablosu aralığında
    kalıp kalmadığını denetler (ADV-047). -/
def nextBusinessDayLoopCovered (fuel : Nat) (extraHolidays : List Date) (cur : Date) : Bool :=
  match fuel with
  | 0 => inReligiousCalendarRange cur
  | f + 1 =>
    if !inReligiousCalendarRange cur then
      false
    else if isNonWorkingDeadlineDay cur || extraHolidays.contains cur then
      nextBusinessDayLoopCovered f extraHolidays (nextDay cur)
    else
      true

/-- `nextBusinessDay` taramasının 2020–2035 Diyanet dini tatil tablosu kapsamı durumu. -/
def nextBusinessDayCalendarStatus (d : Date) (extraHolidays : List Date := []) : CalendarCoverageStatus :=
  if nextBusinessDayLoopCovered 14 extraHolidays d then
    .verified2020_2035
  else
    .outOfReligiousCalendarRange

/-- Uzama sırasında atlanan tüm tatil günlerini ve nedenlerini listeler (CLI çıktısı için). -/
def explainExtension (start : Date) (extraHolidays : List Date := []) : List (Date × String) :=
  let rec go (fuel : Nat) (cur : Date) (acc : List (Date × String)) : List (Date × String) :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      if isNonWorkingDeadlineDay cur || extraHolidays.contains cur then
        let reason := (nonWorkingReason? cur extraHolidays).getD "Resmî tatil"
        go f (nextDay cur) ((cur, reason) :: acc)
      else
        acc.reverse
  go 14 start []

/-! ### Makine-Kanıtlı 2429 Sayılı Kanun Teoremleri (Sıfır `sorry`) -/

/-- Her sabit resmî tatil `isResmiTatil = true` döner. -/
theorem fixed_holiday_is_resmi_tatil (d : Date) (h : isFixedHoliday d = true) :
    isResmiTatil d = true := by
  simp [isResmiTatil, h]

/-- Her dini bayram günü (Ramazan 1–3. gün, Kurban 1–4. gün) `isResmiTatil = true` döner. -/
theorem religious_holiday_is_resmi_tatil (d : Date) (h : isReligiousHoliday d = true) :
    isResmiTatil d = true := by
  simp [isResmiTatil, h]

/-- Her yarım gün arefe (28 Ekim + Ramazan/Kurban arefeleri) `isResmiTatil = true` döner. -/
theorem half_day_eve_is_resmi_tatil (d : Date) (h : isHalfDayEve d = true) :
    isResmiTatil d = true := by
  simp [isResmiTatil, h]

/-- Her 2429 resmî tatil günü, süre son günü olamayan tatil günüdür (`isNonWorkingDeadlineDay`). -/
theorem resmi_tatil_is_non_working (d : Date) (h : isResmiTatil d = true) :
    isNonWorkingDeadlineDay d = true := by
  simp [isNonWorkingDeadlineDay, h]

/-- `holidayKind? d` değerinin `some` olması `isResmiTatil d = true` ile birebir denktir. -/
theorem holidayKind_isSome_iff_resmi_tatil (d : Date) :
    (holidayKind? d).isSome = isResmiTatil d := by
  unfold holidayKind? isResmiTatil
  cases isFixedHoliday d <;> cases isReligiousHoliday d <;> cases isHalfDayEve d <;> rfl

/-- Çalışma gününde `nextBusinessDay` tarihi değiştirmez. -/
theorem nextBusinessDay_fixed_on_working_day (d : Date)
    (h : isNonWorkingDeadlineDay d = false) :
    nextBusinessDay d = d := by
  simp [nextBusinessDay, nextBusinessDayLoop, h]

/-- Genel sonlanma ve güvenlik teoremi (`nextBusinessDayLoop_is_working_day`):
    `d` tarihinden başlayarak `fuel` gün içinde en az bir çalışma günü (`k ≤ fuel`) varsa,
    `nextBusinessDayLoop` çıktısı ne hafta sonudur, ne 2429 resmî tatilidir, ne de ek tatildir. -/
theorem nextBusinessDayLoop_is_working_day (fuel : Nat) (extra : List Date) (d : Date)
    (hExists : ∃ k, k ≤ fuel ∧
      isNonWorkingDeadlineDay (addDays d k) = false ∧
      extra.contains (addDays d k) = false) :
    isNonWorkingDeadlineDay (nextBusinessDayLoop fuel extra d) = false ∧
    extra.contains (nextBusinessDayLoop fuel extra d) = false := by
  induction fuel generalizing d with
  | zero =>
    rcases hExists with ⟨k, hk, hnw, hex⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa [nextBusinessDayLoop, addDays] using And.intro hnw hex
  | succ f ih =>
    unfold nextBusinessDayLoop
    by_cases hblock : (isNonWorkingDeadlineDay d || extra.contains d) = true
    · simp only [hblock, ↓reduceIte]
      apply ih (nextDay d)
      rcases hExists with ⟨k, hk, hnw, hex⟩
      cases k with
      | zero =>
        simp only [addDays] at hnw hex
        rw [hnw, hex] at hblock
        exact absurd hblock (by decide)
      | succ k' =>
        refine ⟨k', Nat.le_of_succ_le_succ hk, ?_, ?_⟩
        · simpa [addDays] using hnw
        · simpa [addDays] using hex
    · have hfalse : (isNonWorkingDeadlineDay d || extra.contains d) = false := by
        cases h : (isNonWorkingDeadlineDay d || extra.contains d)
        · rfl
        · exact absurd h hblock
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_false_iff] at hfalse
      exact hfalse

/-- `nextBusinessDay` çıktısı (14 gün içinde bir iş günü bulunduğunda) ne hafta sonudur
    ne de 2429 sayılı Kanun resmî tatilidir. -/
theorem nextBusinessDay_is_working_day (d : Date)
    (hExists : ∃ k, k ≤ 14 ∧ isNonWorkingDeadlineDay (addDays d k) = false) :
    isNonWorkingDeadlineDay (nextBusinessDay d) = false := by
  have h := nextBusinessDayLoop_is_working_day 14 [] d (by
    rcases hExists with ⟨k, hk, hnw⟩
    exact ⟨k, hk, hnw, rfl⟩)
  exact h.1

/-- `nextBusinessDay` çıktısının `isResmiTatil = false` ve `isWeekend = false` oluşu. -/
theorem nextBusinessDay_not_resmi_tatil (d : Date)
    (hExists : ∃ k, k ≤ 14 ∧ isNonWorkingDeadlineDay (addDays d k) = false) :
    isResmiTatil (nextBusinessDay d) = false ∧ isWeekend (nextBusinessDay d) = false := by
  have h := nextBusinessDay_is_working_day d hExists
  unfold isNonWorkingDeadlineDay at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.2, h.1⟩

/-! ### Somut 2026 Ramazan, 2026 Kurban, 28 Ekim Arefe ve 2033 Çift Ramazan Kanıtları (`by decide`) -/

/-- 2026 Ramazan Bayramı (19 Mart Arefe, 20–22 Mart Bayram) → 23 Mart 2026 Pazartesi. -/
theorem ramazan_2026_extension :
    holidayKind? ⟨2026, 3, 19⟩ = some .halfDayEve ∧
    holidayKind? ⟨2026, 3, 20⟩ = some .religious ∧
    holidayKind? ⟨2026, 3, 21⟩ = some .religious ∧
    holidayKind? ⟨2026, 3, 22⟩ = some .religious ∧
    nextBusinessDay ⟨2026, 3, 19⟩ = ⟨2026, 3, 23⟩ ∧
    nextBusinessDay ⟨2026, 3, 20⟩ = ⟨2026, 3, 23⟩ ∧
    nextBusinessDay ⟨2026, 3, 21⟩ = ⟨2026, 3, 23⟩ ∧
    nextBusinessDay ⟨2026, 3, 22⟩ = ⟨2026, 3, 23⟩ ∧
    dayOfWeek ⟨2026, 3, 23⟩ = 1 := by
  decide

/-- 2026 Kurban Bayramı (26 Mayıs Arefe, 27–30 Mayıs Bayram + 31 Mayıs Pazar) → 1 Haziran 2026 Pazartesi. -/
theorem kurban_2026_extension :
    holidayKind? ⟨2026, 5, 26⟩ = some .halfDayEve ∧
    holidayKind? ⟨2026, 5, 27⟩ = some .religious ∧
    holidayKind? ⟨2026, 5, 28⟩ = some .religious ∧
    holidayKind? ⟨2026, 5, 29⟩ = some .religious ∧
    holidayKind? ⟨2026, 5, 30⟩ = some .religious ∧
    isWeekend ⟨2026, 5, 31⟩ = true ∧
    nextBusinessDay ⟨2026, 5, 26⟩ = ⟨2026, 6, 1⟩ ∧
    nextBusinessDay ⟨2026, 5, 27⟩ = ⟨2026, 6, 1⟩ ∧
    nextBusinessDay ⟨2026, 5, 30⟩ = ⟨2026, 6, 1⟩ ∧
    dayOfWeek ⟨2026, 6, 1⟩ = 1 := by
  decide

/-- 28 Ekim Cumhuriyet Bayramı Arefesi (yarım gün) + 29 Ekim Cumhuriyet Bayramı → 30 Ekim 2026 Cuma. -/
theorem cumhuriyet_28_ekim_eve_extension :
    holidayKind? ⟨2026, 10, 28⟩ = some .halfDayEve ∧
    holidayKind? ⟨2026, 10, 29⟩ = some .fixed ∧
    nextBusinessDay ⟨2026, 10, 28⟩ = ⟨2026, 10, 30⟩ ∧
    nextBusinessDay ⟨2026, 10, 29⟩ = ⟨2026, 10, 30⟩ := by
  decide

/-- 2033 yılında iki Ramazan Bayramı (2–4 Ocak ve 23–25 Aralık) + 1 Ocak çakışması doğrulaması. -/
theorem year_2033_double_ramazan_verified :
    isFixedHoliday ⟨2033, 1, 1⟩ = true ∧
    isHalfDayEve ⟨2033, 1, 1⟩ = true ∧
    isReligiousHoliday ⟨2033, 1, 2⟩ = true ∧
    isHalfDayEve ⟨2033, 12, 22⟩ = true ∧
    isReligiousHoliday ⟨2033, 12, 23⟩ = true ∧
    nextBusinessDay ⟨2033, 1, 1⟩ = ⟨2033, 1, 5⟩ := by
  decide

/-! ### ADV-047 Takvim Kapsamı Sınırı Teoremleri (2020–2035, Sıfır `sorry`) -/

/-- Tarama doğrulanmışsa (`nextBusinessDayLoopCovered = true`), hem başlangıç günü hem
    de bulunan sonuç iş günü kesinlikle 2020–2035 Diyanet tablosu içindedir. -/
theorem nextBusinessDayLoopCovered_bounds (fuel : Nat) (extra : List Date) (d : Date)
    (hCov : nextBusinessDayLoopCovered fuel extra d = true) :
    inReligiousCalendarRange d = true ∧
    inReligiousCalendarRange (nextBusinessDayLoop fuel extra d) = true := by
  induction fuel generalizing d with
  | zero =>
    simp [nextBusinessDayLoopCovered, nextBusinessDayLoop] at hCov ⊢
    exact hCov
  | succ f ih =>
    unfold nextBusinessDayLoopCovered at hCov
    unfold nextBusinessDayLoop
    cases hRange : inReligiousCalendarRange d with
    | false =>
      simp [hRange] at hCov
    | true =>
      simp only [hRange, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hCov
      cases hBlk : (isNonWorkingDeadlineDay d || extra.contains d) with
      | false =>
        simp [hRange]
      | true =>
        simp only [hBlk, ↓reduceIte] at hCov ⊢
        exact ⟨trivial, (ih (nextDay d) hCov).2⟩

/-- Başlangıç tarihi 2020–2035 aralığı dışındaysa `nextBusinessDayCalendarStatus`
    kesinlikle `.outOfReligiousCalendarRange` döner. -/
theorem nextBusinessDayCalendarStatus_out_of_range_of_start (d : Date) (extra : List Date)
    (hOut : inReligiousCalendarRange d = false) :
    nextBusinessDayCalendarStatus d extra = .outOfReligiousCalendarRange := by
  unfold nextBusinessDayCalendarStatus nextBusinessDayLoopCovered
  simp [hOut]

/-- ADV-047 Sınır Testi (İş günü kayması 2035→2036 sınırını geçtiğinde):
    Başlangıç ve ham gün 2035 aralığı içinde kalıp (`2035-12-29` Cumartesi veya `2035-12-31`
    idari tatil eklentisiyle) sonraki iş gününe uzama `2036-01-01`/`2036-01-02` sınırını
    geçtiğinde dini tatil takvimi doğrulanmaz (`.outOfReligiousCalendarRange`). -/
theorem adv047_rollforward_crosses_2036_boundary :
    inReligiousCalendarRange ⟨2035, 12, 29⟩ = true ∧
    inReligiousCalendarRange ⟨2035, 12, 31⟩ = true ∧
    inReligiousCalendarRange ⟨2036, 1, 1⟩ = false ∧
    nextBusinessDay ⟨2035, 12, 29⟩ [⟨2035, 12, 31⟩] = ⟨2036, 1, 2⟩ ∧
    nextBusinessDayCalendarStatus ⟨2035, 12, 29⟩ [⟨2035, 12, 31⟩] = .outOfReligiousCalendarRange ∧
    nextBusinessDay ⟨2035, 12, 31⟩ [⟨2035, 12, 31⟩] = ⟨2036, 1, 2⟩ ∧
    nextBusinessDayCalendarStatus ⟨2035, 12, 31⟩ [⟨2035, 12, 31⟩] = .outOfReligiousCalendarRange := by
  decide

end TrLaw.Codes.Tatiller2429

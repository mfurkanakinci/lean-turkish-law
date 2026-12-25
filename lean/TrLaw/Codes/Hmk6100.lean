/-
  TrLaw/Codes/Hmk6100.lean
  6100 sayılı Hukuk Muhakemeleri Kanunu (m. 90-94, m. 102-104, m. 127, m. 345, m. 361)
  ve 2429 sayılı Ulusal Bayram ve Genel Tatiller Kanunu (sabit tatiller + 2020-2035
  dini bayramlar + yarım gün arefeler) çalıştırılabilir süre hesaplama çekirdeği.

  Tüm sınır ve güvenlik teoremleri Lean 4 çekirdeğinde sıfır `sorry` ile kanıtlanmıştır.
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.ExecutablePilot

namespace TrLaw.Codes.Hmk6100

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429

/-- 2429 sayılı Kanun uyarınca sabit yıllık Türkiye resmî tatilleri (geriye uyumlu kısaltma). -/
def isFixedNationalHoliday (d : SimpleDate) : Bool :=
  isFixedHoliday d

/-- Hafta sonu veya tam gün 2429 tatili mi? (Yarım gün arefe varsayılan okumada süre son
    günü olabilir; bkz. `Tatiller2429.EveRule`.) -/
def isNonWorkingDay (d : SimpleDate) : Bool :=
  isNonWorkingDeadlineDay d

/-- HMK m. 93: Son gün hafta sonuna veya tam gün resmi tatile rastlarsa takip eden ilk
    çalışma gününe uzatır (paylaşılan 2429 motoru). -/
def rollForwardBusinessDay (d : SimpleDate) : SimpleDate :=
  nextBusinessDay d

/-- HMK m. 102: Adli tatil 20 Temmuz - 31 Ağustos (dahil). -/
def inHmkRecess (d : SimpleDate) : Bool :=
  inJudicialRecess d

/-- HMK süre türleri. -/
inductive HmkDeadlineKind where
  | cevapSuresi         -- HMK m. 127: 2 hafta (14 gün)
  | istinafBasvurusu    -- HMK m. 345: 2 hafta (14 gün)
  | temyizBasvurusu     -- HMK m. 361: 2 hafta (14 gün)
  | ihtiyatiTedbirItiraz -- HMK m. 394: 1 hafta (7 gün, adli tatilde de işler — m. 103/1-a)
  | ozelGun (days : Nat) -- hakimin veya başka bir kanunun belirlediği süre (m. 104 uzatmaz)
  | hmkKanuniGun (days : Nat) -- HMK'nın kendisinin gün olarak tayin ettiği süre (m. 104 uygulanır)
  deriving DecidableEq, Repr

/-- HMK m. 104 "adli tatilin bittiği günden itibaren bir hafta" ibaresinin iki sayımı.

    - `sept7` (varsayılan, erken tarih): hafta 31 Ağustos'tan sayılır, son gün 7 Eylül.
    - `hgkSept8`: hafta m. 92/2 uyarınca 1 Eylül'den sayılır, son gün 8 Eylül. Hukuk Genel
      Kurulu 29.11.2017, E.2017/20-2873, K.2017/1449 (oy çokluğu) bu sayımı benimsemiştir;
      7 Eylül diyen daire kararları da vardır. -/
inductive RecessWeekRule where
  | sept7
  | hgkSept8
  deriving DecidableEq, Repr

/-- Seçili okumada adli tatil uzamasının son günü (tatil ve hafta sonu kaydırmasından önce). -/
def recessWeekEnd (rule : RecessWeekRule) (year : Nat) : SimpleDate :=
  match rule with
  | .sept7    => ⟨year, 9, 7⟩
  | .hgkSept8 => ⟨year, 9, 8⟩

/-- HMK m. 103/1 sınıflandırması: m. 103'te sayılan iş ve davalar adli tatilde görülür ve
    m. 104 uzamasından yararlanmaz. `unknown` sınıfı belirlenmemiştir; sonuç okumaya duyarlı
    olarak raporlanır. -/
inductive CaseRecessClass where
  | notListedInM103               -- m. 103'te sayılmayan iş ve dava (m. 104 uygulanır)
  | provisionalProtection         -- 103/1-a
  | alimonyParentageCustody       -- 103/1-b
  | civilRegistryCorrection       -- 103/1-c
  | employeeClaim                 -- 103/1-ç
  | commercialBooksOrSecurities   -- 103/1-d
  | bankruptcyConcordatRestructuring -- 103/1-e
  | recessSiteInspection          -- 103/1-f
  | arbitrationCourtWork          -- 103/1-g
  | nonContentious                -- 103/1-ğ
  | urgentByLawOrCourtOrder       -- 103/1-h
  | unknown
  deriving DecidableEq, Repr

/-- Sınıfa göre m. 104 uzamasının uygulanıp uygulanmadığı (`unknown` için `none`). -/
def CaseRecessClass.subjectToM104? : CaseRecessClass → Option Bool
  | .notListedInM103 => some true
  | .unknown         => none
  | _                => some false

/-- 7201 sayılı Tebligat Kanunu m. 7/a f. 4: Elektronik yolla tebligat, muhatabın elektronik
    adresine ulaştığı tarihi izleyen beşinci günün sonunda yapılmış sayılır.
    Not: 5 inci günün hafta sonu veya tatile gelmesi halinde bu gün uzamaz; uzama kuralı
    (HMK m. 93 / İYUK m. 8/2) bundan sonra işlemeye başlayan usul süresinin son gününe uygulanır. -/
def eTebligatServedDate (arrived : SimpleDate) : SimpleDate :=
  addDays arrived 5

/-- HMK m. 92/2: Ay olarak belirlenen sürelerde, son ayda başladığı güne karşılık gelen
    bir gün yoksa süre o ayın son günü biter (örn. 31 Ocak + 1 ay = 28/29 Şubat). -/
def addMonthsClamped (d : SimpleDate) (months : Nat) : SimpleDate :=
  let zeroBasedMonth := (d.month - 1) + months
  let targetYear := d.year + zeroBasedMonth / 12
  let targetMonth := (zeroBasedMonth % 12) + 1
  let maxDay := daysInMonth targetYear targetMonth
  let targetDay := if d.day > maxDay then maxDay else if d.day == 0 then 1 else d.day
  ⟨targetYear, targetMonth, targetDay⟩

/-- HMK m. 104 uzaması: `subject` doğruysa ve ham son gün adli tatile rastlıyorsa seçili
    okumanın son gününe taşır. -/
def applyHmkRecess (raw : SimpleDate) (subject : Bool) (rule : RecessWeekRule := .sept7) :
    SimpleDate :=
  if subject && inHmkRecess raw then recessWeekEnd rule raw.year else raw

/-- Adli tatil bakımından en geç son günü veren okuma: (i) HGK sayımı (8 Eylül) ve (ii) m. 93
    kaydırmasının adli tatil içine düşürdüğü son günde m. 104'ün yeniden uygulanması (ham son
    gün 20 Temmuz'dan önceki hafta sonuna rastlarsa metin buna elverişlidir; bu sıraya ilişkin
    karar bulunamamıştır). Yarım gün arefeyi tatil sayan okuma (`EveRule.roll`) da bu en geç
    tarihe dahildir. Varsayılan hesap erken tarihi verir; aradaki başvurular okumaya
    duyarlıdır. -/
def hmkLatestReadingDeadline (raw : SimpleDate) (subject : Bool)
    (extraStatutoryHolidays : List SimpleDate := []) : SimpleDate :=
  let rolled := latestReadingBusinessDay raw extraStatutoryHolidays
  if subject && (inHmkRecess raw || inHmkRecess rolled) then
    latestReadingBusinessDay (recessWeekEnd .hgkSept8 raw.year) extraStatutoryHolidays
  else
    rolled

/-- HMK m. 92/2 ay bazlı süre hesabı + m. 102-104 adli tatil (7 Eylül, erken okuma) +
    m. 93 iş gününe uzama. Ay olarak belirlenen sürenin HMK'nın tayin ettiği bir süre
    olduğu varsayılır (ör. m. 439/4; adli tatile tabi olmayanlarda `urgent := true`). -/
def computeHmkMonthlyDeadline (served : SimpleDate) (months : Nat) (urgent : Bool := false) : SimpleDate :=
  let raw := addMonthsClamped served months
  rollForwardBusinessDay (applyHmkRecess raw (!urgent))

/-- HMK süre gün sayısı. -/
def hmkBaseDays : HmkDeadlineKind → Nat
  | .cevapSuresi          => 14
  | .istinafBasvurusu     => 14
  | .temyizBasvurusu      => 14
  | .ihtiyatiTedbirItiraz => 7
  | .ozelGun n            => n
  | .hmkKanuniGun n       => n

/-- HMK m. 104 yalnız "bu Kanunun tayin ettiği süreler"i uzatır: hakimin veya başka bir
    kanunun (ör. İİK) belirlediği süre (`ozelGun`) uzamaz. m. 103'teki iş ve davalar ayrıca
    `urgent := true` ile dışlanır. -/
def subjectToHmkRecess : HmkDeadlineKind → Bool
  | .ihtiyatiTedbirItiraz => false
  | .ozelGun _            => false
  | _                     => true

/-- HMK m. 92, m. 93, m. 102-104 tam süre hesabı (erken/güvenli okuma):
    1. Tebliğden itibaren `hmkBaseDays` gün eklenir.
    2. Süre HMK'nın tayin ettiği bir süreyse, iş m. 103'te sayılmıyorsa (`urgent = false`) ve
       son gün 20 Temmuz - 31 Ağustos aralığına düşerse m. 104 uyarınca 7 Eylül'e uzar
       (HGK sayımı 8 Eylül için `computeHmkDeadlineDetail` ve `hmkLatestReadingDeadline`).
    3. Son gün hafta sonu veya tam gün resmi tatile denk gelirse ilk iş gününe kayar. -/
def computeHmkDeadline (served : SimpleDate) (kind : HmkDeadlineKind) (urgent : Bool := false) : SimpleDate :=
  let raw := addDays served (hmkBaseDays kind)
  rollForwardBusinessDay (applyHmkRecess raw (!urgent && subjectToHmkRecess kind))

/-- 7201 m. 7/a ulaşma tarihinden doğrudan HMK süre son gününe hesap (ulaşma + 5 gün = tebliğ). -/
def computeHmkFromETebligat (arrived : SimpleDate) (kind : HmkDeadlineKind) (urgent : Bool := false) : SimpleDate :=
  computeHmkDeadline (eTebligatServedDate arrived) kind urgent

/-- HMK süre hesabı ayrıntılı açıklaması (CLI raporlaması için). -/
structure HmkDeadlineDetail where
  rawEnd                    : SimpleDate
  hitRecess                 : Bool
  afterRecess               : SimpleDate
  finalDate                 : SimpleDate
  skippedReasons            : List (SimpleDate × String)
  calendarCoverage          : CalendarCoverageStatus
  religiousCalendarVerified : Bool
  /-- Adli tatil okumalarının (HGK 8 Eylül; kaydırma sonrası tatil) verdiği daha geç son gün,
      varsayılandan farklıysa. -/
  recessAlternative         : Option SimpleDate
  /-- Varsayılan son gün yarım gün arefeyse, arefeyi tatil sayan okumadaki son gün. -/
  eveAlternative            : Option SimpleDate
  /-- `urgent` varsayımıyla m. 104 dışlanmamışsa, iş m. 103 kapsamındaysa geçerli olacak
      (uzamasız) son gün. -/
  m103ExemptDate            : Option SimpleDate
  /-- Süre 7226 geçici m. 1 durma penceresiyle örtüşüyor: durma hesaplanmadı. -/
  suspensionPeriodNotComputed : Bool
  deriving Repr

/-- HMK süre hesabında ham son gün, adli tatil uzaması ve iş gününe kaydırma sırasında
    taranan tüm günlerin 2020–2035 Diyanet dini tatil tablosu içinde olup olmadığını denetler. -/
def hmkDeadlineCalendarStatus (served : SimpleDate) (kind : HmkDeadlineKind)
    (urgent : Bool := false) (extraStatutoryHolidays : List SimpleDate := []) : CalendarCoverageStatus :=
  let raw := addDays served (hmkBaseDays kind)
  let afterRecess := applyHmkRecess raw (!urgent && subjectToHmkRecess kind)
  if inReligiousCalendarRange raw &&
     inReligiousCalendarRange afterRecess &&
     nextBusinessDayLoopCovered (extraStatutoryHolidays.length + 14) extraStatutoryHolidays afterRecess then
    .verified2020_2035
  else
    .outOfReligiousCalendarRange

def computeHmkDeadlineDetail (served : SimpleDate) (kind : HmkDeadlineKind)
    (urgent : Bool := false) (extraStatutoryHolidays : List SimpleDate := []) : HmkDeadlineDetail :=
  let raw := addDays served (hmkBaseDays kind)
  let subject := !urgent && subjectToHmkRecess kind
  let hitRec := subject && inHmkRecess raw
  let afterRecess := applyHmkRecess raw subject
  let finalDate := nextBusinessDay afterRecess extraStatutoryHolidays
  let skipped := explainExtension afterRecess extraStatutoryHolidays
  let cov := hmkDeadlineCalendarStatus served kind urgent extraStatutoryHolidays
  let verified := cov == .verified2020_2035
  let latest := hmkLatestReadingDeadline raw subject extraStatutoryHolidays
  let unextended := nextBusinessDay raw extraStatutoryHolidays
  let eveAlt := halfDayEveRollAlternative? afterRecess extraStatutoryHolidays
  { rawEnd := raw, hitRecess := hitRec, afterRecess, finalDate, skippedReasons := skipped,
    calendarCoverage := cov, religiousCalendarVerified := verified
    recessAlternative := if latest == eveAlt.getD finalDate then none else some latest
    eveAlternative := eveAlt
    m103ExemptDate := if subject && unextended != finalDate then some unextended else none
    suspensionPeriodNotComputed := overlapsSuspension7226 served finalDate }

/-! ### Makine-Kanıtlı HMK Süre Teoremleri (Sıfır `sorry`) -/

/-- Eğer `d` zaten iş günüyse `rollForwardBusinessDay` tarihi değiştirmez. -/
theorem rollForward_fixed_on_workday (d : SimpleDate)
    (h : isNonWorkingDay d = false) :
    rollForwardBusinessDay d = d := by
  exact nextBusinessDay_fixed_on_working_day d h

/-- HMK m. 93 güvenlik teoremi: 14 gün içinde bir iş günü bulunduğunda `rollForwardBusinessDay`
    sonucu hafta sonu veya tam gün resmi tatil değildir. -/
theorem rollForward_is_working_day (d : SimpleDate)
    (hExists : ∃ k, k ≤ 14 ∧ isNonWorkingDay (addDays d k) = false) :
    isNonWorkingDay (rollForwardBusinessDay d) = false := by
  exact nextBusinessDay_is_working_day d hExists

/-- HMK m. 103/1-a: İhtiyati tedbir itirazı adli tatile tabi değildir (daima 7 gün). -/
theorem ihtiyati_tedbir_not_subject_to_recess :
    subjectToHmkRecess .ihtiyatiTedbirItiraz = false ∧ hmkBaseDays .ihtiyatiTedbirItiraz = 7 := by
  decide

/-- HMK m. 127 / 345 / 361 süreleri 2 haftadır (14 gün). -/
theorem hmk_two_week_statutes :
    hmkBaseDays .cevapSuresi = 14 ∧
    hmkBaseDays .istinafBasvurusu = 14 ∧
    hmkBaseDays .temyizBasvurusu = 14 := by
  decide

/-- Somut HMK örnekleri (`by decide`, sıfır `sorry`):
    1. 2026-07-10 tebliğ (2 hafta istinaf → 24 Temmuz adli tatil) → 2026-09-07 (Pazartesi).
    2. 2025-07-10 tebliğ (2 hafta istinaf → 24 Temmuz → 7 Eylül Pazar!) → 2025-09-08 (Pazartesi).
    3. 2026-07-10 tebliğ (ihtiyati tedbir itirazı, adli tatile tabi değil, 7 gün) → 2026-07-17 (Cuma).
    4. 2026-04-09 tebliğ (2 hafta istinaf → 23 Nisan resmî tatil!) → 2026-04-24 (Cuma).
    5. 2026-10-15 tebliğ (2 hafta temyiz → 29 Ekim Cumhuriyet Bayramı!) → 2026-10-30 (Cuma).
    6. 2026-10-14 tebliğ (2 hafta istinaf → 28 Ekim arefesi) → 2026-10-28 (Çarşamba); arefeyi
       tatil sayan okuma 30 Ekim.
    7. 2026-03-05 tebliğ (14 gün → 19 Mart Ramazan arefesi) → 2026-03-19.
    8. 2026-05-12 tebliğ (14 gün → 26 Mayıs Kurban arefesi) → 2026-05-26. -/
theorem hmk_verified_examples :
    computeHmkDeadline ⟨2026, 7, 10⟩ .istinafBasvurusu = ⟨2026, 9, 7⟩ ∧
    computeHmkDeadline ⟨2025, 7, 10⟩ .istinafBasvurusu = ⟨2025, 9, 8⟩ ∧
    computeHmkDeadline ⟨2026, 7, 10⟩ .ihtiyatiTedbirItiraz = ⟨2026, 7, 17⟩ ∧
    computeHmkDeadline ⟨2026, 4, 9⟩ .istinafBasvurusu = ⟨2026, 4, 24⟩ ∧
    computeHmkDeadline ⟨2026, 10, 15⟩ .temyizBasvurusu = ⟨2026, 10, 30⟩ ∧
    computeHmkDeadline ⟨2026, 10, 14⟩ .istinafBasvurusu = ⟨2026, 10, 28⟩ ∧
    computeHmkDeadline ⟨2026, 3, 5⟩ (.ozelGun 14) = ⟨2026, 3, 19⟩ ∧
    computeHmkDeadline ⟨2026, 5, 12⟩ (.ozelGun 14) = ⟨2026, 5, 26⟩ := by
  decide

/-- Yarım gün arefe: varsayılan tarih arefedir, sonraki okuma ayrıca raporlanır. -/
theorem hmk_half_day_eve_alternative_reported :
    (computeHmkDeadlineDetail ⟨2026, 10, 14⟩ .istinafBasvurusu).finalDate = ⟨2026, 10, 28⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 10, 14⟩ .istinafBasvurusu).eveAlternative = some ⟨2026, 10, 30⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 3, 5⟩ (.ozelGun 14)).eveAlternative = some ⟨2026, 3, 23⟩ := by
  decide

/-- Adli tatil uzamasında HGK sayımı (8 Eylül) ayrıca raporlanır. 1. HD E.2022/3613 K.2024/891
    türü olayda 10 Eylül 2018 tarihli başvuru bu okumada süresindedir. -/
theorem hmk_recess_hgk_reading_reported :
    computeHmkDeadline ⟨2026, 7, 10⟩ .istinafBasvurusu = ⟨2026, 9, 7⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 7, 10⟩ .istinafBasvurusu).recessAlternative = some ⟨2026, 9, 8⟩ ∧
    computeHmkDeadline ⟨2018, 8, 6⟩ .istinafBasvurusu = ⟨2018, 9, 7⟩ ∧
    hmkLatestReadingDeadline ⟨2018, 8, 20⟩ true = ⟨2018, 9, 10⟩ ∧
    hmkLatestReadingDeadline ⟨2017, 8, 15⟩ true = ⟨2017, 9, 8⟩ := by
  decide

-- En geç okuma yarım gün arefeyi de tatil sayar (değerlendiriciler bu pencerede `.viol` vermez).
example :
    hmkLatestReadingDeadline ⟨2026, 10, 28⟩ false = ⟨2026, 10, 30⟩ ∧
    hmkLatestReadingDeadline ⟨2026, 3, 19⟩ false = ⟨2026, 3, 23⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 10, 14⟩ .istinafBasvurusu).recessAlternative = none := by
  decide

/-- Ham son gün adli tatilden önceki hafta sonuna rastlayıp ilk iş günü tatile düşerse erken
    tarih korunur, m. 104'ün yeniden uygulandığı okuma ayrıca raporlanır. -/
theorem hmk_roll_into_recess_reading_reported :
    computeHmkDeadline ⟨2026, 7, 4⟩ .istinafBasvurusu = ⟨2026, 7, 20⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 7, 4⟩ .istinafBasvurusu).recessAlternative = some ⟨2026, 9, 8⟩ ∧
    computeHmkDeadline ⟨2025, 7, 5⟩ .istinafBasvurusu = ⟨2025, 7, 21⟩ ∧
    (computeHmkDeadlineDetail ⟨2025, 7, 5⟩ .istinafBasvurusu).recessAlternative = some ⟨2025, 9, 8⟩ := by
  decide

/-- m. 104 yalnız HMK'nın tayin ettiği sürelere uygulanır: başka kanunun veya hakimin
    belirlediği süre adli tatilde uzamaz. -/
theorem hmk_m104_does_not_extend_non_hmk_periods :
    computeHmkDeadline ⟨2026, 7, 13⟩ (.ozelGun 7) = ⟨2026, 7, 20⟩ ∧
    computeHmkDeadline ⟨2026, 7, 13⟩ (.hmkKanuniGun 7) = ⟨2026, 9, 7⟩ := by
  decide

/-- m. 103'teki iş için (ör. işçi alacağı) `urgent` uzamasız tarihi verir; varsayılan hesapta
    bu tarih ayrıca raporlanır. -/
theorem hmk_m103_exempt_date_reported :
    computeHmkDeadline ⟨2026, 7, 10⟩ .istinafBasvurusu true = ⟨2026, 7, 24⟩ ∧
    (computeHmkDeadlineDetail ⟨2026, 7, 10⟩ .istinafBasvurusu).m103ExemptDate = some ⟨2026, 7, 24⟩ := by
  decide

/-- 2020 durma penceresiyle örtüşen süre hesaplanmış gibi sunulmaz. -/
theorem hmk_2020_suspension_flagged :
    (computeHmkDeadlineDetail ⟨2020, 3, 5⟩ .istinafBasvurusu).suspensionPeriodNotComputed = true ∧
    (computeHmkDeadlineDetail ⟨2026, 3, 5⟩ .istinafBasvurusu).suspensionPeriodNotComputed = false := by
  decide

/-- ADV-047 HMK sınır testi: `2035-12-15` tebliğ (2 hafta istinaf → ham son `2035-12-29` Cumartesi,
    aralık içi) yıl sonu kaymasıyla `2036-01-02` tarihine taştığında dini tatil takvimi doğrulanmaz. -/
theorem adv047_hmk_rollforward_crosses_2036 :
    inReligiousCalendarRange ⟨2035, 12, 15⟩ = true ∧
    (computeHmkDeadlineDetail ⟨2035, 12, 15⟩ .istinafBasvurusu false [⟨2035, 12, 31⟩]).rawEnd = ⟨2035, 12, 29⟩ ∧
    inReligiousCalendarRange ⟨2035, 12, 29⟩ = true ∧
    (computeHmkDeadlineDetail ⟨2035, 12, 15⟩ .istinafBasvurusu false [⟨2035, 12, 31⟩]).finalDate = ⟨2036, 1, 2⟩ ∧
    hmkDeadlineCalendarStatus ⟨2035, 12, 15⟩ .istinafBasvurusu false [⟨2035, 12, 31⟩] = .outOfReligiousCalendarRange ∧
    (computeHmkDeadlineDetail ⟨2035, 12, 15⟩ .istinafBasvurusu false [⟨2035, 12, 31⟩]).religiousCalendarVerified = false ∧
    hmkDeadlineCalendarStatus ⟨2026, 3, 5⟩ .istinafBasvurusu = .verified2020_2035 := by
  decide

/-- 7201 m. 7/a: Elektronik tebligat ulaşma tarihinden daima 5 takvim günü ekler. -/
theorem eTebligat_adds_five_days (d : SimpleDate) :
    eTebligatServedDate d = addDays d 5 := by
  rfl

/-- 7201 m. 7/a + HMK m. 93 güvenlik teoremi: e-Tebligat ulaşma tarihinden hesaplanan
    HMK son günü (14 gün içinde iş günü varsa) hafta sonu veya tam gün tatile denk gelmez. -/
theorem eTebligat_deadline_is_working_day (arrived : SimpleDate) (kind : HmkDeadlineKind) (urgent : Bool)
    (hExists :
      let raw := addDays (eTebligatServedDate arrived) (hmkBaseDays kind)
      let afterRecess := applyHmkRecess raw (!urgent && subjectToHmkRecess kind)
      ∃ k, k ≤ 14 ∧ isNonWorkingDay (addDays afterRecess k) = false) :
    isNonWorkingDay (computeHmkFromETebligat arrived kind urgent) = false := by
  unfold computeHmkFromETebligat computeHmkDeadline
  exact rollForward_is_working_day _ hExists

private theorem daysInMonth_pos (y m : Nat) : 1 ≤ daysInMonth y m := by
  unfold daysInMonth
  split <;> first | omega | (split <;> omega)

/-- HMK m. 92/2: `addMonthsClamped` sonucu daima geçerli ay (1..12) ve o ayın sınırları
    içinde geçerli gün üretir (`1 ≤ month ≤ 12` ve `1 ≤ day ≤ daysInMonth year month`). -/
theorem addMonthsClamped_valid_date (d : SimpleDate) (months : Nat) :
    let res := addMonthsClamped d months
    1 ≤ res.month ∧ res.month ≤ 12 ∧ 1 ≤ res.day ∧ res.day ≤ daysInMonth res.year res.month := by
  unfold addMonthsClamped
  dsimp
  have hm1 : 1 ≤ ((d.month - 1) + months) % 12 + 1 := by omega
  have hm2 : ((d.month - 1) + months) % 12 + 1 ≤ 12 := by omega
  have hDimPos : 1 ≤ daysInMonth (d.year + ((d.month - 1) + months) / 12) (((d.month - 1) + months) % 12 + 1) :=
    daysInMonth_pos _ _
  refine ⟨hm1, hm2, ?_, ?_⟩
  · split
    · exact hDimPos
    · split
      · omega
      · rename_i hne
        simp only [beq_iff_eq] at hne
        omega
  · split
    · omega
    · split
      · exact hDimPos
      · omega

/-- HMK m. 92/2 ay sonu kenetlenmesi: 31 Ocak + 1 ay artık olmayan yılda 28 Şubat,
    artık yılda 29 Şubat; 31 Mart + 1 ay 30 Nisan. -/
theorem hmk_m92_month_end_examples :
    addMonthsClamped ⟨2026, 1, 31⟩ 1 = ⟨2026, 2, 28⟩ ∧
    addMonthsClamped ⟨2024, 1, 31⟩ 1 = ⟨2024, 2, 29⟩ ∧
    addMonthsClamped ⟨2026, 3, 31⟩ 1 = ⟨2026, 4, 30⟩ ∧
    computeHmkMonthlyDeadline ⟨2026, 1, 31⟩ 1 = ⟨2026, 3, 2⟩ ∧
    computeHmkFromETebligat ⟨2026, 3, 1⟩ .istinafBasvurusu = ⟨2026, 3, 23⟩ := by
  decide

end TrLaw.Codes.Hmk6100

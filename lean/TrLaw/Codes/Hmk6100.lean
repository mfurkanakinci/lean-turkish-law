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

/-- Hafta sonu veya 2429 resmî tatili (sabit + dini bayram + yarım gün arefe) mi? -/
def isNonWorkingDay (d : SimpleDate) : Bool :=
  isNonWorkingDeadlineDay d

/-- HMK m. 93: Son gün hafta sonuna veya 2429 sayılı Kanun kapsamındaki resmî tatile
    (sabit tatil, dini bayram veya saat 13.00'ten itibaren yarım gün arefe) rastlarsa
    takip eden ilk çalışma gününe uzatır (paylaşılan 2429 motoru, 14 gün yakıt). -/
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
  | ozelGun (days : Nat)
  deriving DecidableEq, Repr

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

/-- HMK m. 92/2 ay bazlı süre hesabı + m. 102-104 adli tatil + m. 93 iş gününe uzama. -/
def computeHmkMonthlyDeadline (served : SimpleDate) (months : Nat) (urgent : Bool := false) : SimpleDate :=
  let raw := addMonthsClamped served months
  let afterRecess :=
    if !urgent && inHmkRecess raw then
      ⟨raw.year, 9, 7⟩
    else
      raw
  rollForwardBusinessDay afterRecess

/-- HMK süre gün sayısı. -/
def hmkBaseDays : HmkDeadlineKind → Nat
  | .cevapSuresi          => 14
  | .istinafBasvurusu     => 14
  | .temyizBasvurusu      => 14
  | .ihtiyatiTedbirItiraz => 7
  | .ozelGun n            => n

/-- HMK m. 103: İhtiyati tedbir, nafaka, iş davaları vb. adli tatile tabi değildir. -/
def subjectToHmkRecess : HmkDeadlineKind → Bool
  | .ihtiyatiTedbirItiraz => false
  | _                     => true

/-- HMK m. 92, m. 93, m. 102-104 tam süre hesabı:
    1. Tebliğden itibaren `hmkBaseDays` gün eklenir.
    2. Adli tatile tabi bir davada son gün 20 Temmuz - 31 Ağustos aralığına düşerse
       HMK m. 104 uyarınca adli tatilin bittiği günden itibaren 1 hafta (7 Eylül) uzar.
    3. Son gün hafta sonu veya 2429 resmî tatiline (sabit, dini bayram, yarım gün arefe)
       denk gelirse ilk iş gününe kayar. -/
def computeHmkDeadline (served : SimpleDate) (kind : HmkDeadlineKind) (urgent : Bool := false) : SimpleDate :=
  let raw := addDays served (hmkBaseDays kind)
  let afterRecess :=
    if !urgent && subjectToHmkRecess kind && inHmkRecess raw then
      ⟨raw.year, 9, 7⟩
    else
      raw
  rollForwardBusinessDay afterRecess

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
  deriving Repr

/-- HMK süre hesabında ham son gün, adli tatil uzaması ve iş gününe kaydırma sırasında
    taranan tüm günlerin 2020–2035 Diyanet dini tatil tablosu içinde olup olmadığını denetler. -/
def hmkDeadlineCalendarStatus (served : SimpleDate) (kind : HmkDeadlineKind)
    (urgent : Bool := false) (extraHolidays : List SimpleDate := []) : CalendarCoverageStatus :=
  let raw := addDays served (hmkBaseDays kind)
  let hitRec := !urgent && subjectToHmkRecess kind && inHmkRecess raw
  let afterRecess := if hitRec then ⟨raw.year, 9, 7⟩ else raw
  if inReligiousCalendarRange raw &&
     inReligiousCalendarRange afterRecess &&
     nextBusinessDayLoopCovered 14 extraHolidays afterRecess then
    .verified2020_2035
  else
    .outOfReligiousCalendarRange

def computeHmkDeadlineDetail (served : SimpleDate) (kind : HmkDeadlineKind)
    (urgent : Bool := false) (extraHolidays : List SimpleDate := []) : HmkDeadlineDetail :=
  let raw := addDays served (hmkBaseDays kind)
  let hitRec := !urgent && subjectToHmkRecess kind && inHmkRecess raw
  let afterRecess := if hitRec then ⟨raw.year, 9, 7⟩ else raw
  let finalDate := nextBusinessDay afterRecess extraHolidays
  let skipped := explainExtension afterRecess extraHolidays
  let cov := hmkDeadlineCalendarStatus served kind urgent extraHolidays
  let verified := cov == .verified2020_2035
  { rawEnd := raw, hitRecess := hitRec, afterRecess, finalDate, skippedReasons := skipped,
    calendarCoverage := cov, religiousCalendarVerified := verified }

/-! ### Makine-Kanıtlı HMK Süre Teoremleri (Sıfır `sorry`) -/

/-- Eğer `d` zaten iş günüyse `rollForwardBusinessDay` tarihi değiştirmez. -/
theorem rollForward_fixed_on_workday (d : SimpleDate)
    (h : isNonWorkingDay d = false) :
    rollForwardBusinessDay d = d := by
  exact nextBusinessDay_fixed_on_working_day d h

/-- HMK m. 93 güvenlik teoremi: 14 gün içinde bir iş günü bulunduğunda `rollForwardBusinessDay`
    sonucu hafta sonu veya 2429 resmî tatili değildir. -/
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
    6. 2026-10-14 tebliğ (2 hafta istinaf → 28 Ekim yarım gün arefe + 29 Ekim!) → 2026-10-30 (Cuma).
    7. 2026-03-05 tebliğ (14 gün → 19 Mart Ramazan Arefesi + 20-22 Mart Ramazan!) → 2026-03-23 (Pazartesi).
    8. 2026-05-12 tebliğ (14 gün → 26 Mayıs Kurban Arefesi + 27-30 Mayıs + 31 Mayıs Pazar!) → 2026-06-01 (Pazartesi). -/
theorem hmk_verified_examples :
    computeHmkDeadline ⟨2026, 7, 10⟩ .istinafBasvurusu = ⟨2026, 9, 7⟩ ∧
    computeHmkDeadline ⟨2025, 7, 10⟩ .istinafBasvurusu = ⟨2025, 9, 8⟩ ∧
    computeHmkDeadline ⟨2026, 7, 10⟩ .ihtiyatiTedbirItiraz = ⟨2026, 7, 17⟩ ∧
    computeHmkDeadline ⟨2026, 4, 9⟩ .istinafBasvurusu = ⟨2026, 4, 24⟩ ∧
    computeHmkDeadline ⟨2026, 10, 15⟩ .temyizBasvurusu = ⟨2026, 10, 30⟩ ∧
    computeHmkDeadline ⟨2026, 10, 14⟩ .istinafBasvurusu = ⟨2026, 10, 30⟩ ∧
    computeHmkDeadline ⟨2026, 3, 5⟩ (.ozelGun 14) = ⟨2026, 3, 23⟩ ∧
    computeHmkDeadline ⟨2026, 5, 12⟩ (.ozelGun 14) = ⟨2026, 6, 1⟩ := by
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
    HMK son günü (14 gün içinde iş günü varsa) hafta sonu veya 2429 tatiline denk gelmez. -/
theorem eTebligat_deadline_is_working_day (arrived : SimpleDate) (kind : HmkDeadlineKind) (urgent : Bool)
    (hExists :
      let raw := addDays (eTebligatServedDate arrived) (hmkBaseDays kind)
      let afterRecess := if !urgent && subjectToHmkRecess kind && inHmkRecess raw then ⟨raw.year, 9, 7⟩ else raw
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

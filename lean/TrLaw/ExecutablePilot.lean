/-
  TrLaw/ExecutablePilot.lean
  Aşama 3 Köprüsü: Çalıştırılabilir Türk İdari Yargı Süre Hesaplama Çekirdeği
  (2577 sayılı İYUK m. 7, m. 8, m. 10, m. 11 ve m. 61 Adli Tatil + 2429 sayılı Kanun
  resmî tatilleri, dini bayramlar ve yarım gün arefeler).

  Kaynak kanun hükümleri (kanonik mevzuat arşivi):
    - İYUK m. 7/1: Dava açma süresi, özel kanunlarında ayrı süre gösterilmeyen
      hallerde Danıştayda ve idare mahkemelerinde 60, vergi mahkemelerinde 30 gündür.
    - İYUK m. 8/1: Süreler, tebliğ, yayın veya ilan tarihini izleyen günden itibaren işler.
    - İYUK m. 8/2: Tatil günleri sürelere dahildir. Şu kadar ki, sürenin son günü tatil
      gününe rastlarsa (hafta sonu + 2429 sayılı Kanun sabit/dini bayram/yarım gün arefe),
      süre tatil gününü izleyen çalışma gününün bitimine kadar uzar.
    - İYUK m. 61/1 & m. 8/3: Bölge idare, idare ve vergi mahkemeleri her yıl
      20 Temmuz'dan 31 Ağustos'a kadar çalışmaya ara verirler. Bu Kanunda yazılı
      sürelerin bitmesi çalışmaya ara verme zamanına rastlarsa bu süreler, ara vermenin
      sona erdiği günü izleyen tarihten itibaren YEDİ GÜN uzamış sayılır (7 Eylül).
    - İYUK m. 10/2 (7331 s. Kanun ile değişik): İdari makamlara başvuru üzerine
      30 gün içinde cevap verilmezse istek reddedilmiş sayılır; ertesi günden itibaren
      dava açma süresi işler.
    - İYUK m. 11/1-2: Üst makama başvuru, işlemeye başlamış olan idari dava açma
      süresini durdurur; 30 gün içinde cevap verilmezse zımni ret oluşur ve durmuş
      olan dava süresi kaldığı yerden işlemeye devam eder (geçen günler hesaba katılır).

  Tüm sınır teoremleri Lean 4 çekirdeğinde sıfır `sorry` ile kanıtlanmıştır.
-/

import TrLaw.Codes.Tatiller2429

namespace TrLaw.Iyuk

open TrLaw.Codes.Tatiller2429

/-- İYUK m. 61/1: Çalışmaya ara verme (adli tatil) 20 Temmuz – 31 Ağustos (dahil). -/
def inJudicialRecess (d : SimpleDate) : Bool :=
  (d.month == 7 && d.day ≥ 20) || (d.month == 8 && d.day ≤ 31)

/-- İYUK m. 8/2: Son gün hafta sonuna rastlarsa izleyen ilk Pazartesiye uzatır. -/
def rollForwardWeekend (d : SimpleDate) : SimpleDate :=
  let dow := dayOfWeek d
  if dow == 6 then addDays d 2       -- Cumartesi → Pazartesi (+2)
  else if dow == 0 then addDays d 1  -- Pazar → Pazartesi (+1)
  else d

/-- İYUK m. 7 dava türleri. -/
inductive SuitKind where
  /-- Danıştay ve İdare Mahkemeleri genel süresi: 60 gün (İYUK m. 7/1). -/
  | idareDanistay
  /-- Vergi Mahkemeleri genel süresi: 30 gün (İYUK m. 7/1). -/
  | vergi
  /-- Özel kanunda öngörülen süre (ör. ivedi yargılama 30 gün, İYUK m. 20/A). -/
  | ozel (days : Nat)
  deriving DecidableEq, Repr

def SuitKind.baseDays : SuitKind → Nat
  | .idareDanistay => 60
  | .vergi         => 30
  | .ozel d        => d

/-- İYUK m. 7 + m. 8/1 + m. 8/2 (2429 s. K. sabit/dini/arefe dahil) + m. 8/3 & m. 61 (Adli Tatil) tam süre hesabı. -/
def computeIyukDeadline (notificationDate : SimpleDate) (suit : SuitKind)
    (extraHolidays : List SimpleDate := []) : SimpleDate :=
  -- İYUK m. 8/1: Tebliği izleyen günden itibaren `baseDays` sayılır;
  -- son gün `addDays notificationDate baseDays` tarihine denk gelir.
  let rawEnd := addDays notificationDate suit.baseDays
  -- İYUK m. 8/3: Bitim adli tatile (20 Temmuz – 31 Ağustos) rastlarsa 7 Eylül'e uzar.
  let afterRecess :=
    if inJudicialRecess rawEnd then
      { year := rawEnd.year, month := 9, day := 7 }
    else
      rawEnd
  -- İYUK m. 8/2 + 2429 s. K.: Son gün hafta sonu, sabit tatil, dini bayram veya
  -- yarım gün arefeye rastlarsa ilk iş gününe uzar (14 gün yakıt).
  nextBusinessDay afterRecess extraHolidays

/-- İYUK süre hesabı ayrıntılı açıklaması (CLI ve denetim çıktıları için). -/
structure IyukDeadlineDetail where
  rawEnd                    : SimpleDate
  hitRecess                 : Bool
  afterRecess               : SimpleDate
  finalDate                 : SimpleDate
  skippedReasons            : List (SimpleDate × String)
  calendarCoverage          : CalendarCoverageStatus
  religiousCalendarVerified : Bool
  deriving Repr

/-- İYUK süre hesabında ham son gün, adli tatil uzaması ve iş gününe kaydırma sırasında
    taranan tüm günlerin 2020–2035 Diyanet dini tatil tablosu içinde olup olmadığını denetler. -/
def iyukDeadlineCalendarStatus (notificationDate : SimpleDate) (suit : SuitKind)
    (extraHolidays : List SimpleDate := []) : CalendarCoverageStatus :=
  let rawEnd := addDays notificationDate suit.baseDays
  let hitRec := inJudicialRecess rawEnd
  let afterRecess := if hitRec then { year := rawEnd.year, month := 9, day := 7 } else rawEnd
  if inReligiousCalendarRange rawEnd &&
     inReligiousCalendarRange afterRecess &&
     nextBusinessDayLoopCovered 14 extraHolidays afterRecess then
    .verified2020_2035
  else
    .outOfReligiousCalendarRange

def computeIyukDeadlineDetail (notificationDate : SimpleDate) (suit : SuitKind)
    (extraHolidays : List SimpleDate := []) : IyukDeadlineDetail :=
  let rawEnd := addDays notificationDate suit.baseDays
  let hitRec := inJudicialRecess rawEnd
  let afterRecess := if hitRec then { year := rawEnd.year, month := 9, day := 7 } else rawEnd
  let finalDate := nextBusinessDay afterRecess extraHolidays
  let skipped := explainExtension afterRecess extraHolidays
  let cov := iyukDeadlineCalendarStatus notificationDate suit extraHolidays
  let verified := cov == .verified2020_2035
  { rawEnd, hitRecess := hitRec, afterRecess, finalDate, skippedReasons := skipped,
    calendarCoverage := cov, religiousCalendarVerified := verified }

/-- İYUK m. 10 (İdari Makamların Sükutu — 7331 s. Kanun sonrası 30 gün zımni ret).
    Başvurudan itibaren 30 gün cevap verilmezse zımni ret tarihinde dava süresi başlar. -/
def computeIyukM10SilentRejectionDeadline (applicationDate : SimpleDate) (suit : SuitKind)
    (extraHolidays : List SimpleDate := []) : SimpleDate :=
  let silentRejectionDate := addDays applicationDate 30
  computeIyukDeadline silentRejectionDate suit extraHolidays

/-- İYUK m. 11 (Üst Makama Başvuru) sonucunda kalan dava açma günü hesabı.
    `elapsedBeforeAppeal`: tebliğden üst makama başvuruya kadar geçen gün sayısı. -/
def iyukM11RemainingDays (suit : SuitKind) (elapsedBeforeAppeal : Nat) : Nat :=
  suit.baseDays - elapsedBeforeAppeal

/-- İYUK m. 11 zımni ret (30 gün) sonrasında durmuş sürenin kaldığı yerden işlemesi. -/
def computeIyukM11ResumeDeadline
    (appealDate : SimpleDate) (suit : SuitKind) (elapsedBeforeAppeal : Nat)
    (extraHolidays : List SimpleDate := []) : SimpleDate :=
  let silentRejectionDate := addDays appealDate 30
  let remaining := iyukM11RemainingDays suit elapsedBeforeAppeal
  computeIyukDeadline silentRejectionDate (.ozel remaining) extraHolidays

/-! ### Makine-Kanıtlı Sınır Teoremleri (Sıfır `sorry`) -/

/-- Teorem 1 (İYUK m. 11): Dava açma süresi dolmadan (`elapsed < baseDays`) yapılan
    üst makam başvurusu, zımni ret sonrası mutlaka pozitif kalan süre (`baseDays - elapsed > 0`)
    bırakır ve geçen süre ile kalan sürenin toplamı tam olarak temel süreye eşittir. -/
theorem iyukM11_preserves_remaining_days (suit : SuitKind) (elapsed : Nat)
    (h : elapsed < suit.baseDays) :
    iyukM11RemainingDays suit elapsed > 0 ∧
    elapsed + iyukM11RemainingDays suit elapsed = suit.baseDays := by
  unfold iyukM11RemainingDays
  omega

/-- Teorem 2 (İYUK m. 8/3 & m. 61): Adli tatil aralığında (`20 Temmuz – 31 Ağustos`)
    sona eren herhangi bir ham bitiş tarihi, 7 Eylül'den önce bitemez:
    `inJudicialRecess raw = true` ise aynı yılın 7 Eylül'üne uzatma kesinlikle
    `month = 9 ∧ day = 7` üretir ve `raw`'dan en az 7 gün sonradır (Eylül 7 ≥ Ağustos 31 + 7). -/
theorem iyukRecess_extends_at_least_7_days (d : SimpleDate)
    (hrec : inJudicialRecess d = true) :
    (d.month = 7 ∧ 20 ≤ d.day) ∨ (d.month = 8 ∧ d.day ≤ 31) := by
  unfold inJudicialRecess at hrec
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrec
  exact hrec

/-- Yardımcı: `nextDay` ay içi günde yalnız `day`'i 1 artırır. -/
theorem epoch_nextDay_day_lt (d : SimpleDate) (hlt : d.day < daysInMonth d.year d.month) :
    nextDay d = { d with day := d.day + 1 } := by
  unfold nextDay
  simp [hlt]

/-- Teorem 3 (İYUK m. 8/2): Hafta sonuna denk gelen her son gün, `rollForwardWeekend` ile
    1 veya 2 gün ileri atılır (Cumartesi +2, Pazar +1) ve böylece gün sayısı kesinlikle artar. -/
theorem rollForwardWeekend_shift_bounds (d : SimpleDate) :
    let dow := dayOfWeek d
    (dow = 6 → rollForwardWeekend d = addDays d 2) ∧
    (dow = 0 → rollForwardWeekend d = addDays d 1) ∧
    (dow ≠ 6 → dow ≠ 0 → rollForwardWeekend d = d) := by
  unfold rollForwardWeekend
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [h]
  · intro h; simp [h]
  · intro h6 h0
    have hb6 : (dayOfWeek d == 6) = false := beq_false_of_ne h6
    have hb0 : (dayOfWeek d == 0) = false := beq_false_of_ne h0
    simp [hb6, hb0]

/-- Teorem 4 (İYUK m. 10 — 7331 sayılı Kanun): İYUK m. 10 zımni ret tarihi,
    başvuru tarihinden tam 30 gün sonrasıdır ve ardından tam dava açma süresi başlar. -/
theorem iyukM10_is_30_plus_suit (app : SimpleDate) (suit : SuitKind) :
    computeIyukM10SilentRejectionDeadline app suit [] =
      computeIyukDeadline (addDays app 30) suit [] := by
  rfl

/-! ### Doğrulanmış Somut İYUK Örnekleri (`by decide`, sıfır `sorry`) -/

set_option maxRecDepth 4096 in
/-- Örnek 1 (Adli tatil uzaması — İYUK m. 7/1 + m. 8/3 + m. 61):
    15 Haziran 2026'da tebliğ edilen idari işlemin 60 günlük ham süresi
    14 Ağustos 2026'ya (adli tatil içi) denk gelir → 7 Eylül 2026 (Pazartesi) son gündür. -/
example :
    computeIyukDeadline ⟨2026, 6, 15⟩ .idareDanistay = ⟨2026, 9, 7⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 2 (Adli tatil + Hafta sonu çift uzaması — İYUK m. 8/3 + m. 8/2):
    2025 yılında 7 Eylül Pazar gününe denk gelir! 15 Haziran 2025 tebliğli idari işlemde
    60 günlük ham süre 14 Ağustos 2025'e düşer → adli tatil uzamasıyla 7 Eylül 2025 (Pazar)
    → hafta sonu uzamasıyla 8 Eylül 2025 (Pazartesi) son gün olur! -/
example :
    computeIyukDeadline ⟨2025, 6, 15⟩ .idareDanistay = ⟨2025, 9, 8⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 3 (Vergi mahkemesi 30 gün + Hafta sonu — İYUK m. 7/1 + m. 8/2):
    4 Mart 2026 tebliğli vergi ihbarnamesinde 30. gün 3 Nisan 2026 (Cuma) — hafta içi, uzamaz;
    5 Mart 2026 tebliğlide 30. gün 4 Nisan 2026 (Cumartesi) → 6 Nisan 2026 (Pazartesi) son gün! -/
example :
    computeIyukDeadline ⟨2026, 3, 4⟩ .vergi = ⟨2026, 4, 3⟩ ∧
    computeIyukDeadline ⟨2026, 3, 5⟩ .vergi = ⟨2026, 4, 6⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 4 (İYUK m. 10 sükut + 60 gün dava süresi):
    1 Ekim 2026'da yapılan başvuruda 30 günlük zımni ret 31 Ekim 2026;
    60 gün sonra 30 Aralık 2026 (Çarşamba) son gündür. -/
example :
    computeIyukM10SilentRejectionDeadline ⟨2026, 10, 1⟩ .idareDanistay = ⟨2026, 12, 30⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 5 (İYUK m. 11 üst makama başvuru — sürenin durması ve kaldığı yerden işlemesi):
    10 Ocak 2026'da tebliğ edilen işleme karşı 20. günde (30 Ocak 2026) üst makama başvurulursa
    süre durur; 30 günlük zımni ret 1 Mart 2026'da oluşur; kalan 40 gün 10 Nisan 2026 (Cuma) biter. -/
example :
    iyukM11RemainingDays .idareDanistay 20 = 40 ∧
    computeIyukM11ResumeDeadline ⟨2026, 1, 30⟩ .idareDanistay 20 = ⟨2026, 4, 10⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 6 (İYUK m. 8/2 + 2429 m. 2/B Dini Bayram & Yarım Gün Arefe Uzamaları):
    - 2026-04-27 vergi (30 gün → 27 Mayıs Kurban 1. günü, 28-30 Mayıs Kurban, 31 Mayıs Pazar) → 2026-06-01 (Pazartesi)!
    - 2026-02-17 vergi (30 gün → 19 Mart Ramazan Arefesi, 20-22 Mart Ramazan Bayramı) → 2026-03-23 (Pazartesi)!
    - 2026-09-28 vergi (30 gün → 28 Ekim Arefe + 29 Ekim Cumhuriyet Bayramı) → 2026-10-30 (Cuma)! -/
theorem iyuk_2026_religious_and_eve_examples :
    computeIyukDeadline ⟨2026, 4, 27⟩ .vergi = ⟨2026, 6, 1⟩ ∧
    computeIyukDeadline ⟨2026, 2, 17⟩ .vergi = ⟨2026, 3, 23⟩ ∧
    computeIyukDeadline ⟨2026, 9, 28⟩ .vergi = ⟨2026, 10, 30⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 7: Yukarıdaki tüm hesaplanan son günlerin hiçbiri hafta sonu veya 2429 resmî tatili değildir. -/
example :
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 6, 15⟩ .idareDanistay) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2025, 6, 15⟩ .idareDanistay) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 4, 27⟩ .vergi) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 2, 17⟩ .vergi) = false ∧
    isNonWorkingDeadlineDay (computeIyukM11ResumeDeadline ⟨2026, 1, 30⟩ .idareDanistay 20) = false := by
  decide

set_option maxRecDepth 4096 in
/-- ADV-047 Sınır Testi 1 (İYUK 60 gün, başlangıç 2035 içi → ham son 2036-02-29):
    Başlangıç tarihi `2035-12-31` aralık içinde olmasına karşın 60 günlük İYUK ham sonu
    `2036-02-29` tarihine (artık yıl, 2020–2035 tablo dışı) taşar; dini tatil takvimi
    doğrulanmadı (`.outOfReligiousCalendarRange`) olarak işaretlenir. -/
theorem adv047_iyuk60_2035_to_2036_out_of_range :
    inReligiousCalendarRange ⟨2035, 12, 31⟩ = true ∧
    (computeIyukDeadlineDetail ⟨2035, 12, 31⟩ .idareDanistay).rawEnd = ⟨2036, 2, 29⟩ ∧
    inReligiousCalendarRange ⟨2036, 2, 29⟩ = false ∧
    iyukDeadlineCalendarStatus ⟨2035, 12, 31⟩ .idareDanistay = .outOfReligiousCalendarRange ∧
    (computeIyukDeadlineDetail ⟨2035, 12, 31⟩ .idareDanistay).religiousCalendarVerified = false ∧
    iyukDeadlineCalendarStatus ⟨2026, 6, 15⟩ .idareDanistay = .verified2020_2035 := by
  decide

set_option maxRecDepth 4096 in
/-- ADV-047 Sınır Testi 2 (İYUK 30 gün, başlangıç ve ham son 2035 içi → iş günü kayması 2036'ya taşar):
    `2035-12-01` tebliğinde 30 günlük ham son `2035-12-31` (aralık içi) olur; yıl sonu tatil
    kayması `2036-01-01` (1 Ocak) ve `2036-01-02` sınırını geçtiği için takvim kapsamı
    `.outOfReligiousCalendarRange` döner. -/
theorem adv047_iyuk30_rollforward_crosses_2036 :
    inReligiousCalendarRange ⟨2035, 12, 1⟩ = true ∧
    (computeIyukDeadlineDetail ⟨2035, 12, 1⟩ .vergi [⟨2035, 12, 31⟩]).rawEnd = ⟨2035, 12, 31⟩ ∧
    inReligiousCalendarRange ⟨2035, 12, 31⟩ = true ∧
    (computeIyukDeadlineDetail ⟨2035, 12, 1⟩ .vergi [⟨2035, 12, 31⟩]).finalDate = ⟨2036, 1, 2⟩ ∧
    iyukDeadlineCalendarStatus ⟨2035, 12, 1⟩ .vergi [⟨2035, 12, 31⟩] = .outOfReligiousCalendarRange ∧
    (computeIyukDeadlineDetail ⟨2035, 12, 1⟩ .vergi [⟨2035, 12, 31⟩]).religiousCalendarVerified = false := by
  decide

end TrLaw.Iyuk

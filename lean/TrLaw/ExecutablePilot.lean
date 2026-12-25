/-
  TrLaw/ExecutablePilot.lean
  Aşama 3 Köprüsü: Çalıştırılabilir Türk İdari Yargı Süre Hesaplama Çekirdeği
  (2577 sayılı İYUK m. 7, m. 8, m. 10, m. 11, m. 20/A ve m. 61 Adli Tatil + 2429 sayılı
  Kanun resmî tatilleri, dini bayramlar ve yarım gün arefeler).

  Kaynak kanun hükümleri (kanonik mevzuat arşivi):
    - İYUK m. 7/1: Dava açma süresi, özel kanunlarında ayrı süre gösterilmeyen
      hallerde Danıştayda ve idare mahkemelerinde 60, vergi mahkemelerinde 30 gündür.
    - İYUK m. 8/1: Süreler, tebliğ, yayın veya ilan tarihini izleyen günden itibaren işler.
    - İYUK m. 8/2: Tatil günleri sürelere dahildir. Şu kadar ki, sürenin son günü tatil
      gününe rastlarsa (hafta sonu + 2429 sayılı Kanun sabit/dini bayram tam günleri),
      süre tatil gününü izleyen çalışma gününün bitimine kadar uzar. Yarım gün arefe
      varsayılan okumada süreyi uzatmaz (`Tatiller2429.EveRule`).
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
  /-- İYUK'ta yazılı diğer süre (m. 8/3 uzaması uygulanır). -/
  | ozel (days : Nat)
  /-- İvedi yargılama usulü (İYUK m. 20/A): 30 gün; m. 11 uygulanmaz. -/
  | ivedi
  /-- Merkezî ve ortak sınavlar (İYUK m. 20/B): 10 gün; m. 11 uygulanmaz. -/
  | merkeziSinav
  /-- İYUK dışındaki bir kanunda yazılı dava süresi. m. 8/3 "bu Kanunda yazılı süreler"
      dediğinden uzamanın uygulanıp uygulanmadığı tartışmalıdır (Danıştay VDDK E.1999/447
      K.2000/159 ödeme emri süresinde uygulamamıştır; aksi yönde kararlar da vardır).
      Varsayılan erken tarihtir; uzamalı tarih ayrıca raporlanır. -/
  | ozelOtherStatute (days : Nat)
  deriving DecidableEq, Repr

def SuitKind.baseDays : SuitKind → Nat
  | .idareDanistay      => 60
  | .vergi              => 30
  | .ozel d             => d
  | .ivedi              => 30
  | .merkeziSinav       => 10
  | .ozelOtherStatute d => d

/-- Süre İYUK'ta yazılı olduğu için m. 8/3 uzaması uygulanır mı? -/
def SuitKind.subjectToM8_3 : SuitKind → Bool
  | .ozelOtherStatute _ => false
  | _                   => true

/-- İYUK m. 8/3 uzaması: ham son gün çalışmaya ara verme zamanına rastlarsa 7 Eylül. -/
def applyIyukRecess (rawEnd : SimpleDate) (subject : Bool) : SimpleDate :=
  if subject && inJudicialRecess rawEnd then { year := rawEnd.year, month := 9, day := 7 }
  else rawEnd

/-- Daha geç son günü veren okuma: m. 8/3 özel kanun sürelerine de uygulanır ve m. 8/2
    kaydırması tatil içine düşürürse uzama yeniden uygulanır. Yarım gün arefeyi tatil sayan
    okuma da dahildir. Varsayılan hesap erken tarihi verir. -/
def iyukLatestReadingDeadline (rawEnd : SimpleDate)
    (extraStatutoryHolidays : List SimpleDate := []) : SimpleDate :=
  let rolled := latestReadingBusinessDay rawEnd extraStatutoryHolidays
  if inJudicialRecess rawEnd || inJudicialRecess rolled then
    latestReadingBusinessDay { year := rawEnd.year, month := 9, day := 7 } extraStatutoryHolidays
  else
    rolled

/-- İYUK m. 7 + m. 8/1 + m. 8/2 (2429 s. K.) + m. 8/3 & m. 61 (Adli Tatil) tam süre hesabı.
    `extraStatutoryHolidays` yalnız kanunla ek tatil içindir; idari izin süreyi uzatmaz. -/
def computeIyukDeadline (notificationDate : SimpleDate) (suit : SuitKind)
    (extraStatutoryHolidays : List SimpleDate := []) : SimpleDate :=
  -- İYUK m. 8/1: Tebliği izleyen günden itibaren `baseDays` sayılır;
  -- son gün `addDays notificationDate baseDays` tarihine denk gelir.
  let rawEnd := addDays notificationDate suit.baseDays
  -- İYUK m. 8/3: Bitim adli tatile (20 Temmuz – 31 Ağustos) rastlarsa 7 Eylül'e uzar.
  -- İYUK m. 8/2 + 2429 s. K.: Son gün hafta sonu veya tam gün tatile rastlarsa ilk iş gününe uzar.
  nextBusinessDay (applyIyukRecess rawEnd suit.subjectToM8_3) extraStatutoryHolidays

/-- İYUK süre hesabı ayrıntılı açıklaması (CLI ve denetim çıktıları için). -/
structure IyukDeadlineDetail where
  rawEnd                    : SimpleDate
  hitRecess                 : Bool
  afterRecess               : SimpleDate
  finalDate                 : SimpleDate
  skippedReasons            : List (SimpleDate × String)
  calendarCoverage          : CalendarCoverageStatus
  religiousCalendarVerified : Bool
  /-- Adli tatil okumalarının verdiği daha geç son gün, varsayılandan farklıysa. -/
  recessAlternative         : Option SimpleDate
  /-- Varsayılan son gün yarım gün arefeyse, arefeyi tatil sayan okumadaki son gün. -/
  eveAlternative            : Option SimpleDate
  /-- Süre 7226 geçici m. 1 durma penceresiyle örtüşüyor: durma hesaplanmadı. -/
  suspensionPeriodNotComputed : Bool
  deriving Repr

/-- İYUK süre hesabında ham son gün, adli tatil uzaması ve iş gününe kaydırma sırasında
    taranan tüm günlerin 2020–2035 Diyanet dini tatil tablosu içinde olup olmadığını denetler. -/
def iyukDeadlineCalendarStatus (notificationDate : SimpleDate) (suit : SuitKind)
    (extraStatutoryHolidays : List SimpleDate := []) : CalendarCoverageStatus :=
  let rawEnd := addDays notificationDate suit.baseDays
  let afterRecess := applyIyukRecess rawEnd suit.subjectToM8_3
  if inReligiousCalendarRange rawEnd &&
     inReligiousCalendarRange afterRecess &&
     nextBusinessDayLoopCovered (extraStatutoryHolidays.length + 14) extraStatutoryHolidays afterRecess then
    .verified2020_2035
  else
    .outOfReligiousCalendarRange

def computeIyukDeadlineDetail (notificationDate : SimpleDate) (suit : SuitKind)
    (extraStatutoryHolidays : List SimpleDate := []) : IyukDeadlineDetail :=
  let rawEnd := addDays notificationDate suit.baseDays
  let subject := suit.subjectToM8_3
  let hitRec := subject && inJudicialRecess rawEnd
  let afterRecess := applyIyukRecess rawEnd subject
  let finalDate := nextBusinessDay afterRecess extraStatutoryHolidays
  let skipped := explainExtension afterRecess extraStatutoryHolidays
  let cov := iyukDeadlineCalendarStatus notificationDate suit extraStatutoryHolidays
  let verified := cov == .verified2020_2035
  let latest := iyukLatestReadingDeadline rawEnd extraStatutoryHolidays
  let eveAlt := halfDayEveRollAlternative? afterRecess extraStatutoryHolidays
  { rawEnd, hitRecess := hitRec, afterRecess, finalDate, skippedReasons := skipped,
    calendarCoverage := cov, religiousCalendarVerified := verified
    recessAlternative := if latest == eveAlt.getD finalDate then none else some latest
    eveAlternative := eveAlt
    suspensionPeriodNotComputed := overlapsSuspension7226 notificationDate finalDate }

/-- İYUK m. 10/2 ve m. 11/2'deki 30 günlük cevap süresinin son günü.

    Varsayılan: 30. takvim günü (erken tarih). `rollWindow := true` okumasında cevap süresinin
    son günü tatile rastlarsa m. 8/2 uyarınca ilk iş gününe uzar (Adana BİM 3. İDD
    E.2025/1481 K.2025/1394 bu yöndedir). -/
def iyukAnswerWindowEnd (applicationDate : SimpleDate) (rollWindow : Bool := false)
    (extraStatutoryHolidays : List SimpleDate := []) : SimpleDate :=
  if rollWindow then nextBusinessDay (addDays applicationDate 30) extraStatutoryHolidays
  else addDays applicationDate 30

/-- İYUK m. 10 (İdari Makamların Sükutu — 7331 s. Kanun sonrası 30 gün zımni ret).
    Başvurudan itibaren 30 gün cevap verilmezse zımni ret tarihinde dava süresi başlar.
    `rollWindow` için bkz. `iyukAnswerWindowEnd`. -/
def computeIyukM10SilentRejectionDeadline (applicationDate : SimpleDate) (suit : SuitKind)
    (extraStatutoryHolidays : List SimpleDate := []) (rollWindow : Bool := false) : SimpleDate :=
  let silentRejectionDate := iyukAnswerWindowEnd applicationDate rollWindow extraStatutoryHolidays
  computeIyukDeadline silentRejectionDate suit extraStatutoryHolidays

/-- İYUK m. 11 (Üst Makama Başvuru) sonucunda kalan dava açma günü hesabı.
    `elapsedBeforeAppeal`: tebliğden üst makama başvuruya kadar geçen gün sayısı
    (başvuru günü dahil). Süre dolmuşsa `0` döner; bu durumda yeni bir son gün üretilmez. -/
def iyukM11RemainingDays (suit : SuitKind) (elapsedBeforeAppeal : Nat) : Nat :=
  suit.baseDays - elapsedBeforeAppeal

/-- İYUK m. 11 sonrasında durmuş sürenin kaldığı yerden işlemesi.

    - İvedi yargılamada (m. 20/A/2-b) ve merkezî sınavlarda (m. 20/B/1-b) m. 11 uygulanmaz: `none`.
    - Başvurudan önce süre dolmuşsa (`elapsed ≥ baseDays`): `none`. (Son gün tatil veya ara
      verme nedeniyle uzamışsa bunu tebliğ tarihinden hesaplayan
      `computeIyukM11FromNotification` kullanılmalıdır.)
    - 30 gün içinde açık ret tebliğ edilirse süre o tebliğden itibaren işler
      (`refusalNotificationDate`); aksi halde zımni retten (30. gün). -/
def computeIyukM11ResumeDeadline
    (appealDate : SimpleDate) (suit : SuitKind) (elapsedBeforeAppeal : Nat)
    (extraStatutoryHolidays : List SimpleDate := []) (rollWindow : Bool := false)
    (refusalNotificationDate : Option SimpleDate := none) : Option SimpleDate :=
  if suit == .ivedi || suit == .merkeziSinav || suit.baseDays ≤ elapsedBeforeAppeal then
    none
  else
    let silentRejectionDate := iyukAnswerWindowEnd appealDate rollWindow extraStatutoryHolidays
    let resumeFrom :=
      match refusalNotificationDate with
      | some r => if toEpochDay r ≤ toEpochDay silentRejectionDate then r else silentRejectionDate
      | none   => silentRejectionDate
    let remaining := iyukM11RemainingDays suit elapsedBeforeAppeal
    let remainingSuit :=
      if suit.subjectToM8_3 then SuitKind.ozel remaining else SuitKind.ozelOtherStatute remaining
    some (computeIyukDeadline resumeFrom remainingSuit extraStatutoryHolidays)

/-- Tebliğ tarihinden m. 11 akışının sonucu. -/
inductive IyukM11Outcome where
  | invalidDates
  | notAvailableIvedi
  | appealAfterExpiry
  /-- Başvuru, tatil veya ara verme nedeniyle uzayan son günlerde yapılmış: takvim süresi
      dolduğu için kalan günün nasıl sayılacağı belirsizdir. -/
  | filedWithinExtendedLastDayRemainderUnsettled
  | resumed (finalDate : SimpleDate)
  deriving DecidableEq, Repr

/-- İYUK m. 11: geçen gün sayısını tebliğ ve başvuru tarihlerinden hesaplar (tebliğ günü
    sayılmaz, başvuru günü sayılır). -/
def computeIyukM11FromNotification (notificationDate appealDate : SimpleDate) (suit : SuitKind)
    (extraStatutoryHolidays : List SimpleDate := []) (rollWindow : Bool := false)
    (refusalNotificationDate : Option SimpleDate := none) : IyukM11Outcome :=
  if suit == .ivedi || suit == .merkeziSinav then
    .notAvailableIvedi
  else if toEpochDay appealDate < toEpochDay notificationDate then
    .invalidDates
  else if toEpochDay (computeIyukDeadline notificationDate suit extraStatutoryHolidays)
      < toEpochDay appealDate then
    .appealAfterExpiry
  else
    match computeIyukM11ResumeDeadline appealDate suit
        (toEpochDay appealDate - toEpochDay notificationDate)
        extraStatutoryHolidays rollWindow refusalNotificationDate with
    | some d => .resumed d
    | none   => .filedWithinExtendedLastDayRemainderUnsettled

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

/-- Teorem 2a (İYUK m. 61): `inJudicialRecess` yalnız 20 Temmuz – 31 Ağustos aralığında
    doğrudur. -/
theorem iyukRecess_window_cases (d : SimpleDate)
    (hrec : inJudicialRecess d = true) :
    (d.month = 7 ∧ 20 ≤ d.day) ∨ (d.month = 8 ∧ d.day ≤ 31) := by
  unfold inJudicialRecess at hrec
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrec
  exact hrec

/-- Teorem 2 (İYUK m. 8/3): Adli tatilde biten geçerli bir ham son günden (gün ≤ 31) aynı yılın
    7 Eylül'üne en az 7 gün vardır. -/
theorem iyukRecess_extends_at_least_7_days (d : SimpleDate)
    (hrec : inJudicialRecess d = true) (hday : d.day ≤ 31) :
    toEpochDay d + 7 ≤ toEpochDay ⟨d.year, 9, 7⟩ := by
  unfold toEpochDay
  rcases iyukRecess_window_cases d hrec with ⟨hm, hd⟩ | ⟨hm, hd⟩
  · simp only [daysBeforeMonth, hm]
    omega
  · simp only [daysBeforeMonth, hm]
    omega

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
    computeIyukM10SilentRejectionDeadline app suit [] false =
      computeIyukDeadline (addDays app 30) suit [] := by
  unfold computeIyukM10SilentRejectionDeadline iyukAnswerWindowEnd
  simp only [Bool.false_eq_true, ↓reduceIte]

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
    computeIyukM11ResumeDeadline ⟨2026, 1, 30⟩ .idareDanistay 20 = some ⟨2026, 4, 10⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- m. 11: süre dolmuşsa veya iş ivedi yargılamaya tabiyse yeni bir son gün üretilmez. -/
theorem iyukM11_expired_or_ivedi_has_no_resume_date :
    computeIyukM11ResumeDeadline ⟨2026, 3, 11⟩ .idareDanistay 70 = none ∧
    computeIyukM11ResumeDeadline ⟨2026, 3, 11⟩ .ivedi 10 = none ∧
    computeIyukM11FromNotification ⟨2026, 1, 10⟩ ⟨2026, 3, 20⟩ .idareDanistay = .appealAfterExpiry ∧
    computeIyukM11FromNotification ⟨2026, 1, 10⟩ ⟨2026, 1, 30⟩ .ivedi = .notAvailableIvedi ∧
    computeIyukM11FromNotification ⟨2026, 1, 10⟩ ⟨2026, 1, 30⟩ .idareDanistay =
      .resumed ⟨2026, 4, 10⟩ := by
  decide

-- m. 11/3: açık ret tebliğ edilirse kalan süre o tebliğden işler; m. 20/B'de m. 11 uygulanmaz.
set_option maxRecDepth 4096 in
example : computeIyukM11ResumeDeadline ⟨2026, 1, 26⟩ .idareDanistay 21
    (refusalNotificationDate := some ⟨2026, 2, 2⟩) = some ⟨2026, 3, 13⟩ := by rfl
set_option maxRecDepth 4096 in
example : computeIyukM11ResumeDeadline ⟨2026, 1, 8⟩ .merkeziSinav 3 = none := by rfl
set_option maxRecDepth 4096 in
example : computeIyukDeadline ⟨2026, 1, 5⟩ .merkeziSinav = ⟨2026, 1, 15⟩ := by rfl

set_option maxRecDepth 4096 in
/-- m. 11/2: 30 gün içinde tebliğ edilen açık rette süre tebliğden itibaren işler. -/
theorem iyukM11_express_refusal_resumes_from_notification :
    computeIyukM11ResumeDeadline ⟨2026, 1, 30⟩ .idareDanistay 20 [] false (some ⟨2026, 2, 9⟩) =
      some ⟨2026, 3, 23⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- İYUK dışı kanun süresi (m. 8/3 tartışmalı): varsayılan erken tarih, uzamalı tarih ayrıca. -/
theorem iyuk_other_statute_period_reports_recess_alternative :
    computeIyukDeadline ⟨2026, 7, 13⟩ (.ozelOtherStatute 15) = ⟨2026, 7, 28⟩ ∧
    (computeIyukDeadlineDetail ⟨2026, 7, 13⟩ (.ozelOtherStatute 15)).recessAlternative =
      some ⟨2026, 9, 7⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- m. 10 cevap süresinin son günü tatilde: varsayılan 30. gün, kaydırmalı okuma ayrıca. -/
theorem iyukM10_answer_window_both_readings :
    computeIyukM10SilentRejectionDeadline ⟨2024, 2, 16⟩ (.ozel 30) = ⟨2024, 4, 16⟩ ∧
    computeIyukM10SilentRejectionDeadline ⟨2024, 2, 16⟩ (.ozel 30) [] true = ⟨2024, 4, 17⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- İdari izin günü süreyi uzatmaz: ek liste yalnız kanuni tatil içindir ve idari izin
    verilmediğinde son gün değişmez; 7226 durma dönemi bayrakla bildirilir. -/
theorem iyuk_2020_suspension_flagged :
    (computeIyukDeadlineDetail ⟨2020, 3, 1⟩ .idareDanistay).suspensionPeriodNotComputed = true ∧
    computeIyukDeadline ⟨2022, 6, 14⟩ .vergi = ⟨2022, 7, 14⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 6 (İYUK m. 8/2 + 2429 m. 2/B Dini Bayram ve Yarım Gün Arefe):
    - 2026-04-27 vergi (30 gün → 27 Mayıs Kurban 1. günü) → 2026-06-01 (Pazartesi).
    - 2026-02-17 vergi (30 gün → 19 Mart Ramazan arefesi) → 2026-03-19 (arefe son gün).
    - 2026-09-28 vergi (30 gün → 28 Ekim arefesi) → 2026-10-28. -/
theorem iyuk_2026_religious_and_eve_examples :
    computeIyukDeadline ⟨2026, 4, 27⟩ .vergi = ⟨2026, 6, 1⟩ ∧
    computeIyukDeadline ⟨2026, 2, 17⟩ .vergi = ⟨2026, 3, 19⟩ ∧
    computeIyukDeadline ⟨2026, 9, 28⟩ .vergi = ⟨2026, 10, 28⟩ ∧
    computeIyukDeadline ⟨2023, 5, 28⟩ .vergi = ⟨2023, 6, 27⟩ ∧
    computeIyukDeadline ⟨2023, 3, 21⟩ .vergi = ⟨2023, 4, 20⟩ ∧
    (computeIyukDeadlineDetail ⟨2023, 5, 28⟩ .vergi).eveAlternative = some ⟨2023, 7, 3⟩ := by
  decide

set_option maxRecDepth 4096 in
/-- Örnek 7: Yukarıdaki hesaplanan son günlerin hiçbiri hafta sonu veya tam gün tatil değildir. -/
example :
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 6, 15⟩ .idareDanistay) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2025, 6, 15⟩ .idareDanistay) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 4, 27⟩ .vergi) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 2, 17⟩ .vergi) = false ∧
    isNonWorkingDeadlineDay (computeIyukDeadline ⟨2026, 1, 30⟩ .idareDanistay) = false := by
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

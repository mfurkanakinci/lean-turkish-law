/-
  TrLaw/Codes/IsKanunuM31Istisna.lean
  4857 sayılı İş Kanunu Madde 31 (Askerlik ve kanundan doğan çalışma) üzerinde
  çok katmanlı Türk mevzuatı istisna ve kural kalıplarının biçimsel modeli.

  Kaynak metin: Kanonik arşiv `4857-is-kanunu/articles/madde-031.md` (commit 956f161a).
  Bu tek maddede beş farklı kural kalıbı birlikte çalışır:
    1. Kapsam dışlaması ("Muvazzaf askerlik ödevi dışında", f. 1, f. 4'ü dışlamaz)
    2. Hukuki kurgu ("işinden ayrıldığı günden başlayarak iki ay sonra işverence feshedilmiş sayılır", f. 1)
    3. Önkoşul + tavan şerhi ("en az bir yıl çalışmış olması şarttır ... her fazla yıl için, ayrıca iki gün eklenir. Şu kadar ki bu sürenin tamamı doksan günü geçemez", f. 2)
    4. Norm saklı tutma ("ücreti işlemez. Ancak özel kanunların bu husustaki hükümleri saklıdır", f. 3)
    5. Tüm maddeyi kapatan hüküm dışlaması ("Ancak iş sözleşmesi belirli süreli olarak yapılmış ve sözleşme yukarıda yazılı süre içinde kendiliğinden sona eriyorsa bu madde hükümleri uygulanmaz", f. 3 son cümle)
    + f. 4: "Herhangi bir askeri ve kanuni ödev" sonrası 2 ay içinde başvuru, boş yer varsa derhal / yoksa ilk boşalacak işe tercih ve ihlalde 3 aylık ücret tazminatı (tam kuruş).
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100

namespace TrLaw.Codes.IsKanunuM31Istisna

open TrLaw.Iyuk
open TrLaw.Codes.Hmk6100

/-- İşten ayrılma nedeni (f. 1 "Muvazzaf askerlik ödevi dışında" vs f. 4 "Herhangi bir askeri ve kanuni ödev"). -/
inductive DutyKind where
  | maneuverOrStatutory  -- Manevra, silah altına alınma (muvazzaf dışı) veya kanundan doğan çalışma ödevi
  | compulsoryMilitary   -- Muvazzaf askerlik ödevi (f. 1-3 kapsamı dışında, f. 4 kapsamında)
  deriving DecidableEq, Repr

/-- Bekleme süresindeki ücret statüsü (f. 3 ana kural vs "Ancak özel kanunların ... hükümleri saklıdır"). -/
inductive WaitingWageStatus where
  | notApplicable        -- f. 1-3 uygulanmıyor
  | unpaid               -- f. 3 ana kural: bekleme süresinde ücret işlemez
  | governedBySpecialLaw -- f. 3 saklı tutma: özel kanun ücret hükmü saklıdır
  deriving DecidableEq, Repr

/-- f. 1-3 fesih ve bekleme süresi akıbeti. -/
inductive TerminationRegime where
  | excludedCompulsoryMilitary    -- f. 1 "muvazzaf askerlik ödevi dışında" dışlaması (yalnız f. 1-3)
  | excludedTenureUnderOneYear    -- f. 2 "en az bir yıl çalışmış olması şarttır" önkoşulu
  | excludedFixedTermExpired      -- f. 3 son cümle: "bu madde hükümleri uygulanmaz" (f. 1-4 tamamı)
  | deemedEmployerTermination     -- f. 1 hukuki kurgu: bekleme süresi sonunda işverence feshedilmiş sayılır
  deriving DecidableEq, Repr

/-- f. 4 işe geri giriş başvurusu durumu (ödev bitiminden itibaren 2 aylık başvuru süresi). -/
inductive RehireApplicationState where
  | notApplied             -- İşçi işe giriş başvurusunda bulunmadı
  | appliedLate            -- İşçi ödev bitiminden itibaren 2 aylık süreyi geçirerek başvurdu
  | appliedWithinTwoMonths -- İşçi ödev bitiminden itibaren 2 ay içinde başvurdu
  deriving DecidableEq, Repr

/-- f. 4 başvuru sonrası boş yer ve işveren davranışı ("boş yer varsa derhal, yoksa boşalacak ilk işe başka isteklilere tercih"). -/
inductive VacancyAndEmployerAction where
  | noVacancyYet              -- Eski veya benzeri işte henüz boş yer yok (ilk boşalacak işe öncelik bekleniyor)
  | immediateVacancyHired     -- Boş yer vardı, işveren derhal işe aldı
  | immediateVacancyRefused   -- Boş yer varken işveren derhal işe almadı (ihlal)
  | firstFutureVacancyHired   -- Başvuruda yer yoktu, ilk boşalan işe tercih edilerek alındı
  | firstFutureVacancyBypassed -- Başvuruda yer yoktu, ilk boşalan işe başka istekli alındı (ihlal)
  deriving DecidableEq, Repr

/-- f. 4 işe alma yükümlülüğü ve tazminat sonucu. -/
inductive RehireStatus where
  | excludedArticleInapplicable -- f. 3 son cümle belirli süreli dışlaması nedeniyle tüm madde uygulanmaz
  | noApplication               -- Başvuru yapılmadı
  | lateApplicationBarred       -- 2 aylık başvuru süresi geçtiği için hak doğmadı
  | immediateRehireCompleted    -- Boş yer vardı ve derhal işe alındı
  | waitingPriorityQueue        -- Henüz boş yer yok; ilk boşalacak işte diğer isteklilere tercih hakkı sürer (ihlal yok)
  | priorityRehireCompleted     -- İlk boşalan işe tercih edilerek alındı
  | breachCompensationDue       -- Boş yer varken reddedildi veya ilk boşalan işte başka istekli alındı (3 aylık ücret tazminatı)
  deriving DecidableEq, Repr

/-- 4857 m. 31 olgusal girdisi. -/
structure M31Input where
  dutyKind                           : DutyKind
  departureDate                      : SimpleDate -- İşten ayrılma tarihi (f. 1 gerçek takvim 2 ayı hesabı)
  tenureYears                        : Nat        -- İşyerindeki kıdem (tam yıl; >= 1 şartı f. 2)
  isFixedTermContract                : Bool       -- İş sözleşmesi belirli süreli mi?
  contractEndsWithinWaitWindow       : Bool       -- Belirli süreli sözleşme bekleme süresi içinde kendiliğinden sona eriyor mu?
  hasSpecialLawWageRule              : Bool       -- Özel kanunların bu husustaki ücret hükmü var mı? (f. 3 saklı tutma)
  statutoryGroundTerminationNotified : Bool       -- Bekleme içinde Kanundan doğan başka bir sebebe dayanılarak fesih bildirimi yapıldı mı? (f. 3)
  rehireApplication                  : RehireApplicationState   -- f. 4 başvuru durumu
  vacancyAction                      : VacancyAndEmployerAction -- f. 4 boş yer ve işveren davranışı
  monthlyWageKurus                   : Nat        -- Aylık ücret (tam kuruş; örn. 50.000,50 TL = 5000050)
  deriving DecidableEq, Repr

/-- 4857 m. 31 hukuki sonuç çıktısı. -/
structure M31Result where
  regime                        : TerminationRegime
  baseTwoMonthDays              : Nat               -- Ayrılma tarihinden itibaren gerçek takvim 2 ayının gün sayısı (59-62; uygulanmıyorsa 0)
  waitingDays                   : Nat               -- f. 1-2 toplam bekleme süresi (gün; min(90, base + 2*(yıl-1)); uygulanmıyorsa 0)
  deemedTerminationDate         : Option SimpleDate -- f. 1 işverence feshedilmiş sayılma tarihi (uygulanmıyorsa none)
  wageDuringWaiting             : WaitingWageStatus -- f. 3 ücret durumu
  otherStatutoryNoticeDeferred  : Bool              -- f. 3 Kanundan doğan başka sebeple fesih süresinin bekleme bitimine ertelenmesi
  rehireStatus                  : RehireStatus      -- f. 4 işe alma yükümlülüğü / öncelik / ihlal durumu
  rehireBreachCompensationKurus : Nat               -- f. 4 tazminat (tam kuruş; ihlal varsa 3 * aylık ücret, yoksa 0)
  deriving DecidableEq, Repr

/-- Gerçek takvim tarihine göre ayrılma gününden tam 2 takvim ayı sonrasına kadar geçen gün sayısı (59-62 gün). -/
def calendarTwoMonthDays (departureDate : SimpleDate) : Nat :=
  let twoMonthsLater := addMonthsClamped departureDate 2
  toEpochDay twoMonthsLater - toEpochDay departureDate

/-- f. 1-2 bekleme süresi hesabı: gerçek takvim 2 ayı + 1 yıldan fazla her tam yıl için 2 gün;
    "Şu kadar ki bu sürenin tamamı doksan günü geçemez." -/
def computeWaitingDaysFromBase (baseTwoMonthDays tenureYears : Nat) : Nat :=
  if tenureYears < 1 then 0
  else Nat.min 90 (baseTwoMonthDays + 2 * (tenureYears - 1))

/-- Takvim tarihli bekleme süresi hesabı. -/
def computeWaitingDays (departureDate : SimpleDate) (tenureYears : Nat) : Nat :=
  computeWaitingDaysFromBase (calendarTwoMonthDays departureDate) tenureYears

/-- f. 4 işe alma yükümlülüğü ve tazminat değerlendirmesi (madde uygulanıyorken). -/
def evalRehireF4 (app : RehireApplicationState) (vac : VacancyAndEmployerAction) (wageKurus : Nat) :
    RehireStatus × Nat :=
  match app with
  | .notApplied => (.noApplication, 0)
  | .appliedLate => (.lateApplicationBarred, 0)
  | .appliedWithinTwoMonths =>
    match vac with
    | .noVacancyYet => (.waitingPriorityQueue, 0)
    | .immediateVacancyHired => (.immediateRehireCompleted, 0)
    | .firstFutureVacancyHired => (.priorityRehireCompleted, 0)
    | .immediateVacancyRefused => (.breachCompensationDue, 3 * wageKurus)
    | .firstFutureVacancyBypassed => (.breachCompensationDue, 3 * wageKurus)

/-- 4857 sayılı İş Kanunu m. 31 tam karar fonksiyonu.
    f. 3 son cümle ("bu madde hükümleri uygulanmaz") belirli süreli sözleşme bekleme süresi içinde
    kendiliğinden sona eriyorsa f. 1-4 dahil tüm maddeyi kapatır; f. 1'deki muvazzaf askerlik
    dışlaması ise yalnızca f. 1-3'ü kapatır, f. 4 ("Herhangi bir askeri ve kanuni ödev") sürer.

    Kayda geçen seçimler:
    - Belirli süreli sözleşme cümlesi ("yukarıda yazılı süre içinde kendiliğinden sona eriyorsa")
      yalnız bekleme süresi bulunan grupta uygulanır. Muvazzaf askerlik ve bir yıldan az kıdem
      dallarında yazılı bir bekleme süresi olmadığından f. 4 sürdürülür; diğer okuma mümkündür.
    - f. 4 tazminatı "aranan şartlar bulunduğu halde" doğar; bu şartlar ayrı girdi değildir,
      `immediateVacancyRefused` veya `firstFutureVacancyBypassed` seçilirken var sayılır. -/
def evalM31 (inp : M31Input) : M31Result :=
  let baseDays := calendarTwoMonthDays inp.departureDate
  let rawWait := computeWaitingDaysFromBase baseDays inp.tenureYears
  match inp.dutyKind with
  | .compulsoryMilitary =>
    let (rSt, rComp) := evalRehireF4 inp.rehireApplication inp.vacancyAction inp.monthlyWageKurus
    { regime := .excludedCompulsoryMilitary
    , baseTwoMonthDays := 0
    , waitingDays := 0
    , deemedTerminationDate := none
    , wageDuringWaiting := .notApplicable
    , otherStatutoryNoticeDeferred := false
    , rehireStatus := rSt
    , rehireBreachCompensationKurus := rComp }
  | .maneuverOrStatutory =>
    if inp.tenureYears < 1 then
      let (rSt, rComp) := evalRehireF4 inp.rehireApplication inp.vacancyAction inp.monthlyWageKurus
      { regime := .excludedTenureUnderOneYear
      , baseTwoMonthDays := 0
      , waitingDays := 0
      , deemedTerminationDate := none
      , wageDuringWaiting := .notApplicable
      , otherStatutoryNoticeDeferred := false
      , rehireStatus := rSt
      , rehireBreachCompensationKurus := rComp }
    else if inp.isFixedTermContract && inp.contractEndsWithinWaitWindow then
      -- f. 3 son cümle: "bu madde hükümleri uygulanmaz" -> f. 1-3 ve f. 4 birlikte devre dışı
      { regime := .excludedFixedTermExpired
      , baseTwoMonthDays := 0
      , waitingDays := 0
      , deemedTerminationDate := none
      , wageDuringWaiting := .notApplicable
      , otherStatutoryNoticeDeferred := false
      , rehireStatus := .excludedArticleInapplicable
      , rehireBreachCompensationKurus := 0 }
    else
      let wSt := if inp.hasSpecialLawWageRule then .governedBySpecialLaw else .unpaid
      let termDate := some (addDays inp.departureDate rawWait)
      let (rSt, rComp) := evalRehireF4 inp.rehireApplication inp.vacancyAction inp.monthlyWageKurus
      { regime := .deemedEmployerTermination
      , baseTwoMonthDays := baseDays
      , waitingDays := rawWait
      , deemedTerminationDate := termDate
      , wageDuringWaiting := wSt
      , otherStatutoryNoticeDeferred := inp.statutoryGroundTerminationNotified
      , rehireStatus := rSt
      , rehireBreachCompensationKurus := rComp }

/-! ### Diferansiyel İstisna, Takvim ve Kapsam Teoremleri -/

/-- 1. "Şu kadar ki bu sürenin tamamı doksan günü geçemez" (f. 2):
    Gerçek takvim 2 ayı [59, 62] aralığında iken en az 1 yıl kıdemde bekleme süresi 59 ile 90 gün
    arasında kalır ve en geç 17. yıldan itibaren bütün takvim aylarında tam 90 günde sabitlenir. -/
theorem m31_waiting_days_bounds_and_cap (baseTwoMonthDays tenureYears : Nat)
    (hBaseLo : 59 ≤ baseTwoMonthDays) (hBaseHi : baseTwoMonthDays ≤ 62) (hGe1 : 1 ≤ tenureYears) :
    59 ≤ computeWaitingDaysFromBase baseTwoMonthDays tenureYears ∧
    computeWaitingDaysFromBase baseTwoMonthDays tenureYears ≤ 90 ∧
    (17 ≤ tenureYears → computeWaitingDaysFromBase baseTwoMonthDays tenureYears = 90) := by
  unfold computeWaitingDaysFromBase
  have hNotLt : ¬(tenureYears < 1) := by omega
  simp only [hNotLt, ↓reduceIte, Nat.min_def]
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · intro h17; split <;> omega

set_option maxRecDepth 4096 in
/-- 2. Gerçek takvim 2 ayı farkı (Şubat vs Temmuz):
    1 Şubat 2025 -> 1 Nisan 2025 (59 gün; 16 yıl kıdemde 89 gün, 17 yılda 90 gün),
    1 Temmuz 2025 -> 1 Eylül 2025 (62 gün; 15 ve 16 yıl kıdemde 90 gün). -/
theorem m31_calendar_two_month_feb_vs_jul :
    let feb := SimpleDate.mk 2025 2 1
    let jul := SimpleDate.mk 2025 7 1
    calendarTwoMonthDays feb = 59 ∧
    calendarTwoMonthDays jul = 62 ∧
    computeWaitingDays feb 1 = 59 ∧
    computeWaitingDays jul 1 = 62 ∧
    computeWaitingDays feb 16 = 89 ∧
    computeWaitingDays jul 15 = 90 ∧
    computeWaitingDays jul 16 = 90 ∧
    computeWaitingDays feb 17 = 90 ∧
    addDays feb (computeWaitingDays feb 1) = SimpleDate.mk 2025 4 1 ∧
    addDays jul (computeWaitingDays jul 1) = SimpleDate.mk 2025 9 1 := by
  decide

/-- 3. "Muvazzaf askerlik ödevi dışında" (f. 1) vs "Herhangi bir askeri ve kanuni ödev" (f. 4):
    Yalnız ödev türü değiştiğinde f. 1-3 fesih kurgusu kapanır; f. 4 işe alma ve ihlal tazminatı
    aynen korunur ve süresinde başvuru + boş yer reddi halinde kesinlikle sıfırdan büyük (3 aylık ücret) kalır. -/
theorem m31_compulsory_excluded_from_f1_kept_in_f4 (inp : M31Input)
    (hTen : 1 ≤ inp.tenureYears)
    (hNotFixedExp : ¬(inp.isFixedTermContract = true ∧ inp.contractEndsWithinWaitWindow = true))
    (hApp : inp.rehireApplication = .appliedWithinTwoMonths)
    (hRef : inp.vacancyAction = .immediateVacancyRefused)
    (hWage : 0 < inp.monthlyWageKurus) :
    let rMan  := evalM31 { inp with dutyKind := .maneuverOrStatutory }
    let rComp := evalM31 { inp with dutyKind := .compulsoryMilitary }
    rMan.regime = .deemedEmployerTermination ∧
    rComp.regime = .excludedCompulsoryMilitary ∧
    rComp.waitingDays = 0 ∧
    rComp.deemedTerminationDate = none ∧
    rMan.rehireStatus = rComp.rehireStatus ∧
    rMan.rehireBreachCompensationKurus = rComp.rehireBreachCompensationKurus ∧
    rComp.rehireStatus = .breachCompensationDue ∧
    rComp.rehireBreachCompensationKurus = 3 * inp.monthlyWageKurus ∧
    0 < rComp.rehireBreachCompensationKurus := by
  have hNotLt : ¬(inp.tenureYears < 1) := by omega
  have hFixFalse : (inp.isFixedTermContract && inp.contractEndsWithinWaitWindow) = false := by
    cases h1 : inp.isFixedTermContract <;> cases h2 : inp.contractEndsWithinWaitWindow <;> simp_all
  unfold evalM31 evalRehireF4
  simp [hNotLt, hFixFalse, hApp, hRef]
  omega

/-- 4. "Ancak özel kanunların bu husustaki hükümleri saklıdır" (f. 3):
    Yalnız özel kanun ücret hükmü değiştiğinde diğer bütün çıktı alanları (rejim, bekleme günü,
    fesih tarihi, kanuni bildirim ertelemesi, f. 4 işe alma durumu ve tazminatı) birebir sabit kalır,
    yalnızca ücret statüsü `unpaid` ile `governedBySpecialLaw` arasında değişir. -/
theorem m31_special_law_saving_flips_wage_only (inp : M31Input)
    (hDuty : inp.dutyKind = .maneuverOrStatutory)
    (hTen : 1 ≤ inp.tenureYears)
    (hNotFixedExp : ¬(inp.isFixedTermContract = true ∧ inp.contractEndsWithinWaitWindow = true)) :
    let rBase := evalM31 { inp with hasSpecialLawWageRule := false }
    let rSave := evalM31 { inp with hasSpecialLawWageRule := true }
    rBase.regime = .deemedEmployerTermination ∧
    rSave.regime = .deemedEmployerTermination ∧
    rBase.baseTwoMonthDays = rSave.baseTwoMonthDays ∧
    rBase.waitingDays = rSave.waitingDays ∧
    rBase.deemedTerminationDate = rSave.deemedTerminationDate ∧
    rBase.otherStatutoryNoticeDeferred = rSave.otherStatutoryNoticeDeferred ∧
    rBase.rehireStatus = rSave.rehireStatus ∧
    rBase.rehireBreachCompensationKurus = rSave.rehireBreachCompensationKurus ∧
    rBase.wageDuringWaiting = .unpaid ∧
    rSave.wageDuringWaiting = .governedBySpecialLaw := by
  have hNotLt : ¬(inp.tenureYears < 1) := by omega
  have hFixFalse : (inp.isFixedTermContract && inp.contractEndsWithinWaitWindow) = false := by
    cases h1 : inp.isFixedTermContract <;> cases h2 : inp.contractEndsWithinWaitWindow <;> simp_all
  unfold evalM31
  simp [hDuty, hNotLt, hFixFalse]

/-- 5. "Ancak iş sözleşmesi belirli süreli olarak yapılmış ve sözleşme yukarıda yazılı süre içinde
    kendiliğinden sona eriyorsa bu madde hükümleri uygulanmaz" (f. 3 son cümle):
    Bu çift koşul gerçekleştiğinde hem f. 1-3 (fesih kurgusu, bekleme süresi, ücret saklı tutması,
    bildirim ertelemesi) hem de f. 4 (işe alma yükümlülüğü ve tazminat) birlikte devre dışı kalır. -/
theorem m31_fixed_term_expiry_disables_entire_article (inp : M31Input)
    (hDuty : inp.dutyKind = .maneuverOrStatutory)
    (hTen : 1 ≤ inp.tenureYears)
    (hOtherNotif : inp.statutoryGroundTerminationNotified = true) :
    let rIndef := evalM31 { inp with isFixedTermContract := false, contractEndsWithinWaitWindow := false }
    let rExp   := evalM31 { inp with isFixedTermContract := true, contractEndsWithinWaitWindow := true }
    rIndef.regime = .deemedEmployerTermination ∧
    rIndef.otherStatutoryNoticeDeferred = true ∧
    rExp.regime = .excludedFixedTermExpired ∧
    rExp.waitingDays = 0 ∧
    rExp.deemedTerminationDate = none ∧
    rExp.wageDuringWaiting = .notApplicable ∧
    rExp.otherStatutoryNoticeDeferred = false ∧
    rExp.rehireStatus = .excludedArticleInapplicable ∧
    rExp.rehireBreachCompensationKurus = 0 := by
  have hNotLt : ¬(inp.tenureYears < 1) := by omega
  unfold evalM31
  simp [hDuty, hNotLt, hOtherNotif]

/-- 6. f. 4 başvuru sırası, boş yer önceliği ve kuruş kesinliği:
    Geç başvuru hak doğurmaz; boş yer yokken öncelik sırası sürer (tazminat 0); boş yer reddi veya
    ilk boşalan işte başka isteklinin tercih edilmesi 50.000,50 TL ücrette tam 150.001,50 TL (15000150 kuruş) doğurur. -/
theorem m31_rehire_priority_and_kurus_precision :
    let base : M31Input := {
      dutyKind := .compulsoryMilitary,
      departureDate := SimpleDate.mk 2025 2 1,
      tenureYears := 10,
      isFixedTermContract := false,
      contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false,
      statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedWithinTwoMonths,
      vacancyAction := .noVacancyYet,
      monthlyWageKurus := 5000050
    }
    let rLate   := evalM31 { base with rehireApplication := .appliedLate, vacancyAction := .immediateVacancyRefused }
    let rQueue  := evalM31 base
    let rRefuse := evalM31 { base with vacancyAction := .immediateVacancyRefused }
    let rBypass := evalM31 { base with vacancyAction := .firstFutureVacancyBypassed }
    rLate.rehireStatus = .lateApplicationBarred ∧ rLate.rehireBreachCompensationKurus = 0 ∧
    rQueue.rehireStatus = .waitingPriorityQueue ∧ rQueue.rehireBreachCompensationKurus = 0 ∧
    rRefuse.rehireStatus = .breachCompensationDue ∧ rRefuse.rehireBreachCompensationKurus = 15000150 ∧
    rBypass.rehireStatus = .breachCompensationDue ∧ rBypass.rehireBreachCompensationKurus = 15000150 := by
  decide

end TrLaw.Codes.IsKanunuM31Istisna

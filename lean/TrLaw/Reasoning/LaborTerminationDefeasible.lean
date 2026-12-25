/-
  TrLaw/Reasoning/LaborTerminationDefeasible.lean
  4857 sayili Is Kanunu (m. 18, m. 19, m. 20, m. 21, m. 24/II, m. 25, m. 26/1) ve
  7036 sayili Is Mahkemeleri Kanunu (m. 3/1-2-3) uzerinde bozulabilir (defeasible)
  is guvencesi, usul kapilari, takvim-kesin hak dusurucu sure, HMK m. 92-93 tatil
  uzamali zorunlu arabuluculuk ve dava sureleri, m. 21/6-1-3 icra sonuclari, acik
  doku siniri ve 16-okumali parametrik yorum modeli (Lean 4, sifir Mathlib).

  Tasarim ilkeleri:
    - Sifir Mathlib, tum teoremler Lean 4 cekirdeginde eksiksiz ve ozel aksiyomsuz
      kanitlanmistir.
    - Kesin usul ve hak dusurucu sure kapilari (m. 19/1, m. 19/2, m. 26/1, 7036 m. 3/2)
      ile esasa iliskin yargisal takdir alani (m. 18/1 gecerli neden / olcululuk ve
      m. 25/II hakli neden) `Verdict.mkUndet (.openTexture ...)` siniriyla ayrilir.
    - Hem `substantiveCause` hem `ultimaRatioSatisfied` varsayilan olarak `.unknown`
      degerindedir; eksik degerlendirme asla sessizce `.sat` uretmez.
    - 4857 m. 18 kapsam disinda kalan olagan fesihler duz `.sat` olarak degil,
      `TerminationEvalOutcome.outsideJobSecurityScope` olarak ayrilir; genel
      4857 m. 17/6 kotuniyet tazminati ve 4857 m. 5 esit davranma kurallari bu
      is guvencesi modulunun disinda kalir.
-/

import TrLaw.Reasoning.Verdict
import TrLaw.Reasoning.NormHierarchyTemporal
import TrLaw.Codes.Hmk6100

namespace TrLaw.Reasoning.LaborTerminationDefeasible

open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.Codes.Hmk6100
open TrLaw.Codes.Tatiller2429 (latestReadingBusinessDay)
open TrLaw.Reasoning.Verdict
open TrLaw.Reasoning.NormHierarchyTemporal

/-! ### 16-okumali parametrik yorum uzayi (`2^4 = 16`) ve oncul kokeni -/

/-- Parametrik yorum uzayindaki dort ortogonal koordinatin adlandirilmis kokeni. -/
inductive ReadingCoordinate where
  | r1_groupAggregation
  | r2_defenseRequiredIn25II
  | r3_writtenFormRequiredIn25II
  | r4_ultimaRatioRequired
  deriving DecidableEq, Repr

/-- Her yorum koordinatinin normatif kokeni (`PremiseKind`):
    - R1 (`organik bag`): Yargitay ictihadina dayanan kurumsal/yorumsal oncul;
      salt ortaklik benzerligi tek basina yeterli degildir, organik baga iliskin on
      hukuki tespit gerektirir.
    - R2 (`m. 19/2` sakli tutma cumlesi): dogrudan kanun lafzina dayanan metinsel oncul.
    - R3 (`m. 19/1` yazili sekil): yerlesik Yargitay ictihadina dayanan oncul. M. 25'e
      dayanan hakli derhal fesihte m. 19/1 yazili sekli aranmaz (HGK E. 2009/9-195,
      K. 2009/238; 9. HD E. 2016/23167, K. 2016/18189; 22. HD E. 2017/36034, K. 2017/15792).
      M. 25/son'un yalniz 18, 20 ve 21'e atfi ayni sonucu destekler. Bu oncul yalniz m. 19/1
      hakkindadir; 24.07.2025'ten itibaren m. 109'daki yazili bildirim cumlesi ayrica
      denetlenir (`evalM109WrittenNotice`).
    - R4 (`son care / olcululuk`): 4857 m. 18/1 lafzinda acikca yer almayan, yerlesik
      Yargitay ictihadi ile sekillenmis kurumsal/yorumsal oncul. -/
def coordinatePremiseKind : ReadingCoordinate → PremiseKind
  | .r1_groupAggregation       => .institutional
  | .r2_defenseRequiredIn25II  => .textual
  | .r3_writtenFormRequiredIn25II => .institutional
  | .r4_ultimaRatioRequired    => .institutional

/-- Turk is hukuku doktrin ve ictihat ayrimlarini kodlayan 4 ortogonal yorum koordinati. -/
structure LaborReading where
  /-- R1 (`4857 m. 18/4` vs. Yargitay organik bag ictihadi — `PremiseKind.institutional`):
      `false`: yalniz ayni isverenin ayni iskolundaki isyerleri toplanir (metinsel m. 18/4).
      `true`: salt paydas/ortak benzerliginin otesinde on hukuki tespit ile organik bag
      saptanan grup sirketlerindeki calisanlar da 30 esigine katilir. -/
  groupAggregation          : Bool
  /-- R2 (`4857 m. 19/2` sakli tutma cumlesi — `PremiseKind.textual`):
      `false`: m. 25/II derhal feshinde on savunma zorunlu degildir (kanonik metin).
      `true`: m. 25/II derhal feshinde de on savunma arayan karsi-okuma. -/
  defenseRequiredIn25II     : Bool
  /-- R3 (`4857 m. 19/1`, `m. 25/son` atif siniri — `PremiseKind.institutional`):
      `false`: m. 19/1 yazili sekil sarti m. 25/II derhal fesih icin gecerlilik sarti degildir
      (yerlesik Yargitay ictihadi, kanonik). 24.07.2025 ve sonrasinda yazisiz fesih yine de
      `.sat` uretmez; bkz. `evalM109WrittenNotice`.
      `true`: is guvencesi kapsaminda m. 25/II feshinde de m. 19/1 yazili sekli arayan karsi-okuma. -/
  writtenFormRequiredIn25II : Bool
  /-- R4 (feshin son care / olcululuk ilkesi — `PremiseKind.institutional` / `interpretive`):
      Bu kosul 4857 m. 18/1 metninde lafzen gecmez; yerlesik Yargitay ictihadi ile
      gelistirilmis yorumsal ve kurumsal bir denetim olcutudur.
      `true`: gecerli neden denetiminde son care (ultima ratio) ve olcululuk aranir (kanonik).
      `false`: yalniz soyut sebep varligini yeterli goren dar metinsel karsi-okuma. -/
  ultimaRatioRequired       : Bool
  deriving DecidableEq, Repr

/-- Iki kabul edilen (admissible) ana okuma: metinsel `m. 18/4` ve organik bag okumasi. -/
def r_statutory : LaborReading := ⟨false, false, false, true⟩
def r_organicTie : LaborReading := ⟨true, false, false, true⟩

/-- Tum 16 okumanin deterministik listesi. -/
def allReadings : List LaborReading :=
  [false, true].flatMap fun r1 =>
    [false, true].flatMap fun r2 =>
      [false, true].flatMap fun r3 =>
        [false, true].map fun r4 =>
          ⟨r1, r2, r3, r4⟩

/-- Kanonik metin ve yerlesik ictihat cercevesinde kabul edilen okumalar (`r_statutory`, `r_organicTie`). -/
def isAdmissibleReading (r : LaborReading) : Bool :=
  (!r.defenseRequiredIn25II) && (!r.writtenFormRequiredIn25II) && r.ultimaRatioRequired

/-- Okuma rolu etiketi (deterministik oncelik sirasi). -/
def readingRoleLabel (r : LaborReading) : String :=
  if isAdmissibleReading r then
    if r.groupAggregation then "admissible_organic_tie" else "admissible_statutory_m18_4"
  else if r.defenseRequiredIn25II then "counter_reading_m19_2_defense_25II"
  else if r.writtenFormRequiredIn25II then "counter_reading_m19_1_written_25II"
  else "counter_reading_no_ultima_ratio"

/-! ### 4857 m. 18: Is guvencesi kapsami ve bozulabilir istisna (`m. 18/5`) -/

/-- 4857 m. 18 kapsam belirleme olgulari. -/
structure JobSecurityFacts where
  /-- m. 18/1: belirsiz sureli is sozlesmesi. -/
  indefiniteTerm                     : Bool := true
  /-- Feshin yapildigi isyerindeki isci sayisi. -/
  workplaceHeadcount                 : Nat
  /-- m. 18/4 c. 2: ayni isverenin ayni iskolundaki diger isyerlerindeki isci sayisi. -/
  sameEmployerSameLineOtherHeadcount : Nat := 0
  /-- m. 18/4 c. 2 mefhumu muhalifi: ayni isverenin farkli iskolundaki isyerleri (sayilmaz). -/
  sameEmployerDifferentLineHeadcount : Nat := 0
  /-- Yargitay organik bag doktrini (R1): salt ortaklik benzerliginin otesinde on hukuki
      tespit ile organik bag saptanan ayri tuzel kisilikli grup sirketindeki isci sayisi. -/
  organicTieGroupHeadcount           : Nat := 0
  /-- m. 18/2: mevcut isyerindeki kidem (ay); 4857 m. 66 uyarinca calisma suresinden
      sayilan haller bu kidem hesabina dahildir. -/
  tenureMonthsCurrentWorkplace       : Nat
  /-- m. 18/4 c. 1 + m. 18/2: ayni isverenin baska isyerlerindeki birlestirilen kidem (ay);
      4857 m. 66 uyarinca calisma suresinden sayilan haller dahildir. -/
  tenureMonthsSameEmployerOther      : Nat := 0
  /-- m. 18/1 son cumle (6552/2): yer alti islerinde calisan iscilerde 6 ay kidem sarti aranmaz. -/
  isUndergroundWorker                : Bool := false
  /-- m. 18/5 ilk dal: isletmenin butununu sevk ve idare eden isveren vekili veya yardimcisi. -/
  managesWholeEnterpriseOrDeputy     : Bool := false
  /-- m. 18/5 ikinci dal (1. kosul): isyerinin butununu sevk ve idare eden isveren vekili. -/
  managesWholeWorkplace              : Bool := false
  /-- m. 18/5 ikinci dal (2. kosul): isciyi ise alma ve isten cikarma yetkisi. -/
  hasHireAndFireAuthority            : Bool := false
  deriving DecidableEq, Repr

/-- 4857 m. 18/4 (ve R1 organik bag okumasi) uyarinca 30 isci esigine esas toplam sayi. -/
def effectiveHeadcount (r : LaborReading) (s : JobSecurityFacts) : Nat :=
  s.workplaceHeadcount + s.sameEmployerSameLineOtherHeadcount +
    if r.groupAggregation then s.organicTieGroupHeadcount else 0

/-- 4857 m. 18/4 c. 1 ve m. 18/2 (m. 66 calisma suresinden sayilan haller dahil) uyarinca
    ayni isverenin isyerlerinde birlestirilmis kidem (ay). -/
def combinedTenureMonths (s : JobSecurityFacts) : Nat :=
  s.tenureMonthsCurrentWorkplace + s.tenureMonthsSameEmployerOther

/-- 4857 m. 18/1 son cumle (6552/2) yer alti istisnasi dahil 6 aylik kidem kosulu. -/
def meetsTenureRequirement (s : JobSecurityFacts) : Bool :=
  s.isUndergroundWorker || (combinedTenureMonths s ≥ 6)

/-- 4857 m. 18/5 kapsam disi isveren vekili istisnasi. -/
def isExcludedEmployerRep (s : JobSecurityFacts) : Bool :=
  s.managesWholeEnterpriseOrDeputy || (s.managesWholeWorkplace && s.hasHireAndFireAuthority)

/-- 4857 m. 18 bozulabilir uygulanabilirlik degerlendirmesi (`applyDefeasible` ile). -/
def jobSecurityApplicability (r : LaborReading) (s : JobSecurityFacts) : RuleApplicability :=
  let prereq : RuleApplicability :=
    if !s.indefiniteTerm then
      .inapplicablePrereq "is4857_m18_1_not_indefinite_term"
    else if effectiveHeadcount r s < 30 then
      .inapplicablePrereq "is4857_m18_1_headcount_lt_30"
    else if !meetsTenureRequirement s then
      .inapplicablePrereq "is4857_m18_1_tenure_lt_6_months"
    else
      .applicable
  let exc : RuleApplicability :=
    if isExcludedEmployerRep s then .applicable
    else .inapplicablePrereq "not_excluded_employer_rep"
  applyDefeasible prereq exc "is4857_m18_5_excluded_employer_representative"

/-- Isci secili okuma altinda 4857 m. 18 is guvencesi kapsaminda mi? -/
def inJobSecurityScope (r : LaborReading) (s : JobSecurityFacts) : Bool :=
  jobSecurityApplicability r s == .applicable

/-! ### 4857 m. 18/3, m. 19, m. 24/II, m. 25, m. 26/1: Fesih turleri ve kapilari -/

/-- Fesih dayanak turu. -/
inductive TerminationGroundKind where
  /-- 4857 m. 18/1: iscinin yeterliligi veya davranislari (gecerli neden). -/
  | validCauseConductOrPerformance
  /-- 4857 m. 18/1: isletmenin, isyerinin veya isin gerekleri (gecerli neden). -/
  | validCauseBusinessOperational
  /-- 4857 m. 25/II: ahlak ve iyiniyet kurallarina uymayan haller (isveren derhal fesih). -/
  | immediateEmployerM25_II
  /-- 4857 m. 25/I, III, IV: saglik, zorlayici sebep veya gozalti/tutukluluk (isveren derhal fesih). -/
  | immediateEmployerM25_Other
  /-- 4857 m. 24/II: ahlak ve iyiniyet kurallarina uymayan haller (isci derhal fesih). -/
  | immediateEmployeeM24_II
  deriving DecidableEq, Repr

/-- 4857 m. 18/3 (a..f): kanunen gecerli sebep olusturmayan yasak fesih nedenleri.
    Her kurucu, ilgili bendin kanuni on kosullarinin olgusal veya yargisal olarak
    dogrulandigi durumu temsil eder; 4857 m. 25/son atfi nedeniyle is guvencesi
    kapsamindaki tum `m. 25` bentlerinde (`I, II, III, IV`) de gecerlidir. -/
inductive ProhibitedM18_3Reason where
  /-- m. 18/3-a: sendika uyeligi veya calisma saatleri disinda yahut isverenin rizasi ile
      calisma saatleri icinde sendikal faaliyetlere katilmak. -/
  | unionMembershipOrActivity
  /-- m. 18/3-b: isyeri sendika temsilciligi yapmak. -/
  | workplaceUnionRepresentative
  /-- m. 18/3-c: mevzuattan veya sozlesmeden dogan haklarini takip veya yukumluluklerini
      yerine getirmek icin isveren aleyhine idari veya adli makamlara basvurmak veya bu
      hususta baslatilmis surece katilmak. -/
  | legalOrAdminClaimAgainstEmployer
  /-- m. 18/3-d: irk, renk, cinsiyet, medeni hal, aile yukumlulukleri, hamilelik, dogum,
      din, siyasi gorus ve benzeri nedenler. -/
  | discriminationProtectedTrait
  /-- m. 18/3-e: 74 uncu maddede ongorulen ve kadin iscilerin calistirilmasinin yasak
      oldugu surelerde ise gelmemek. -/
  | maternityProhibitedWorkPeriodM74
  /-- m. 18/3-f: hastalik veya kaza nedeniyle 25 inci maddenin (I) numarali bendinin (b)
      alt bendinde ongorulen bekleme suresinde ise gecici devamsizlik. -/
  | temporarySickAbsenceWaitingM25_I_b
  deriving DecidableEq, Repr

/-- Tekil fesih olayinin usul, takvim-kesin sure ve esas olgulari. -/
structure TerminationFacts where
  scope                       : JobSecurityFacts
  groundKind                  : TerminationGroundKind
  /-- m. 19/1: fesih bildirimi yazili mi? -/
  writtenNotice               : Bool := true
  /-- m. 19/1: fesih sebebi acik ve kesin bicimde belirtildi mi? -/
  reasonClearAndPrecise       : Bool := true
  /-- m. 19/2: fesihten once iscinin savunmasi alindi mi? -/
  defenseTaken                : Bool := true
  /-- m. 26/1: fiilin ogrenilmesinden itibaren gecen is gunu sayisi (esik: ≤ 6). Metin
      "ogrendigi gunden baslayarak" der; ogrenme gununun sayima katilip katilmayacagi girdiyi
      hazirlayana birakilmistir. -/
  workingDaysSinceLearned     : Nat := 0
  /-- m. 26/1: fiilin gerceklestigi tarih (kesin 1 takvim yili hesabi icin). -/
  actDate                     : SimpleDate := ⟨2025, 1, 1⟩
  /-- m. 26/1: fesih hakkinin kullanildigi tarih (kesin 1 takvim yili hesabi icin). -/
  terminationDate             : SimpleDate := ⟨2025, 1, 1⟩
  /-- m. 26/1 son cumle: iscinin olayda maddi cikar saglamasi (m. 25/II'de 1 yillik siniri kaldirir). -/
  workerGainedMaterialBenefit : Bool := false
  /-- m. 18/3 (a..f) kapsaminda dogrulanmis yasak fesih sebebi var mi? -/
  prohibitedM18_3             : Option ProhibitedM18_3Reason := none
  /-- Esasa iliskin yargisal degerlendirme (`hakli neden` veya `gecerli neden`):
      varsayilan `.unknown`, acik doku (open texture) alanini korur. -/
  substantiveCause            : TriBool := .unknown
  /-- R4 son care (ultima ratio) ve olcululuk degerlendirmesi (yerlesik Yargitay ictihadi):
      varsayilan `.unknown`, eksik olcululuk incelemesinin sessizce `.sat` uretmesini onler. -/
  ultimaRatioSatisfied        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 4857 m. 26/1: fiilin gerceklestigi tarihten itibaren kesin 1 takvim yili (`addOneCalendarYear`)
    asildi mi? Artik yil araliklarinda (orn. 2023-03-01 -> 2024-03-01, 366 gun) ve 29 Subat
    tarihlerinde (2024-02-29 -> 2025-02-28) takvim yili siniri korunur. -/
def exceedsOneCalendarYear (actDate terminationDate : SimpleDate) : Bool :=
  dateLt (addOneCalendarYear actDate) terminationDate

/-- Takvim tarihi gecerliligi ve kronolojik sira (`d1 ≤ d2`) denetimi. -/
def isValidOrderedDatePair (d1 d2 : SimpleDate) : Bool :=
  isValidDate d1 && isValidDate d2 && dateLe d1 d2

/-- 4857 m. 109 (7555 s. K. m. 23; yururluk 24.07.2025): "Is sozlesmesinin feshi sonucunu
    doguracak bildirimler her halde yazili yapilir." -/
def m109WrittenNoticeInForce (terminationDate : SimpleDate) : Bool :=
  dateLe ⟨2025, 7, 24⟩ terminationDate

/-- Derhal fesihte (isveren m. 25 veya isci m. 24/II) m. 109 yazili bildirim kapisi. Metin
    bildirimi kimin yaptigini ayirmadan yazili sekli emreder, fakat
    uymamanin sonucu (ispat sarti, gecersizlik ya da feshin haksiz sayilmasi) yeni metin icin
    ictihatla belirlenmemistir; onceki kararlar m. 109'u ispat sarti saymisti (HGK E. 2014/2165,
    K. 2017/141). Bu yuzden yazisiz bildirim ne `.sat` ne `.viol` uretir. -/
def evalM109WrittenNotice (inp : TerminationFacts) : Verdict :=
  if m109WrittenNoticeInForce inp.terminationDate && !inp.writtenNotice then
    Verdict.mkUndet (.openTexture (.custom "is4857_m109_written_notice_sanction_unsettled"))
  else
    Verdict.mkSat

/-- 4857 m. 19/1 ve m. 19/2 usul kapisi degerlendiricisi. M. 19 yalniz is guvencesi kapsaminda
    etkindir; m. 109 yazili bildirim sarti ise is guvencesine bagli degildir, isveren veya isci
    derhal feshinde kapsam disinda da denetlenir.
    M. 19/2 savunmayi "davranisi veya verimi" ile ilgili nedenlerde arar; m. 18/1 ise
    "yeterliliginden veya davranislarindan" der. `validCauseConductOrPerformance` turu salt
    yeterlilik nedeni icin kullanilirsa savunma sarti metnin otesinde uygulanmis olur. -/
def evalM19Procedure (r : LaborReading) (inp : TerminationFacts) : Verdict :=
  if !inJobSecurityScope r inp.scope then
    match inp.groundKind with
    | .immediateEmployerM25_II | .immediateEmployerM25_Other | .immediateEmployeeM24_II =>
        evalM109WrittenNotice inp
    | _ => Verdict.mkSat
  else
    match inp.groundKind with
    | .immediateEmployeeM24_II =>
        evalM109WrittenNotice inp
    | .validCauseConductOrPerformance =>
        let v19_1 :=
          if inp.writtenNotice && inp.reasonClearAndPrecise then Verdict.mkSat
          else Verdict.mkViol "is4857_m19_1_missing_written_or_clear_reason"
        let v19_2 :=
          if inp.defenseTaken then Verdict.mkSat
          else Verdict.mkViol "is4857_m19_2_missing_worker_defense"
        Verdict.and v19_1 v19_2
    | .validCauseBusinessOperational =>
        if inp.writtenNotice && inp.reasonClearAndPrecise then Verdict.mkSat
        else Verdict.mkViol "is4857_m19_1_missing_written_or_clear_reason"
    | .immediateEmployerM25_II =>
        let v19_1 :=
          if !r.writtenFormRequiredIn25II then evalM109WrittenNotice inp
          else if inp.writtenNotice && inp.reasonClearAndPrecise then Verdict.mkSat
          else Verdict.mkViol "is4857_m19_1_missing_written_or_clear_reason"
        let v19_2 :=
          if !r.defenseRequiredIn25II then Verdict.mkSat
          else if inp.defenseTaken then Verdict.mkSat
          else Verdict.mkViol "is4857_m19_2_missing_worker_defense_in_25II"
        Verdict.and v19_1 v19_2
    | .immediateEmployerM25_Other =>
        evalM109WrittenNotice inp

/-- 4857 m. 26/1 hak dusurucu sure kapisi (yalniz m. 24/II ve m. 25/II). Maddi cikar istisnasi
    burada yalniz m. 25/II'ye uygulanir; metindeki "iscinin olayda maddi cikar saglamasi halinde"
    ibaresi bunu acikca soylemez.
    - Ogrenmeden itibaren > 6 is gunu: daima `.viol` (maddi cikar saglansa dahi).
    - Fiil tarihinden itibaren > 1 takvim yili (`addOneCalendarYear`):
      m. 25/II'de iscinin maddi cikar saglamasi haric `.viol`; m. 24/II'de daima `.viol`. -/
def evalM26Forfeiture (inp : TerminationFacts) : Verdict :=
  let datesValid := isValidOrderedDatePair inp.actDate inp.terminationDate
  let vDateOrder :=
    if datesValid then
      Verdict.mkSat
    else
      Verdict.mkUndet (.missingFact "invalid_or_inverted_m26_dates")
  match inp.groundKind with
  | .immediateEmployerM25_II =>
      let vSixDays :=
        if inp.workingDaysSinceLearned > 6 then
          Verdict.mkViol "is4857_m26_1_six_working_day_forfeiture"
        else
          Verdict.mkSat
      let vOneYear :=
        if datesValid && exceedsOneCalendarYear inp.actDate inp.terminationDate && !inp.workerGainedMaterialBenefit then
          Verdict.mkViol "is4857_m26_1_one_year_forfeiture"
        else
          Verdict.mkSat
      Verdict.and vDateOrder (Verdict.and vSixDays vOneYear)
  | .immediateEmployeeM24_II =>
      let vSixDays :=
        if inp.workingDaysSinceLearned > 6 then
          Verdict.mkViol "is4857_m26_1_six_working_day_forfeiture"
        else
          Verdict.mkSat
      let vOneYear :=
        if datesValid && exceedsOneCalendarYear inp.actDate inp.terminationDate then
          Verdict.mkViol "is4857_m26_1_one_year_forfeiture"
        else
          Verdict.mkSat
      Verdict.and vDateOrder (Verdict.and vSixDays vOneYear)
  | _ =>
      Verdict.mkSat

/-- Is guvencesi kapsamindaki 4857 m. 18/1 olagan fesihler icin esas ve son care denetimi.
    Yalniz `jobSecurityApplicability r inp.scope = .applicable` oldugunda cagirilir. -/
def evalValidCauseSubstantive (r : LaborReading) (inp : TerminationFacts) : Verdict :=
  let vProhibited :=
    match inp.prohibitedM18_3 with
    | some _ => Verdict.mkViol "is4857_m18_3_prohibited_ground"
    | none   => Verdict.mkSat
  let vCause :=
    match inp.substantiveCause with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "is4857_m18_1_no_valid_cause"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "gecerli_neden_ve_olcululuk_4857"))
  let vUltima :=
    if !r.ultimaRatioRequired then Verdict.mkSat
    else
      match inp.ultimaRatioSatisfied with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "is4857_m18_1_ultima_ratio_violated"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "gecerli_neden_ve_olcululuk_4857"))
  Verdict.and (Verdict.and vProhibited vCause) vUltima

/-- Derhal fesihler (`m. 25/II`, `m. 25/I-III-IV`, `m. 24/II`) icin esas denetimi:
    - 4857 m. 25/son uyarinca `m. 18/3` yasak fesih denetimi, isci `m. 18` is guvencesi
      kapsamindaysa TUM `m. 25` bentlerine (`m. 25/II` ile birlikte `m. 25/I, III, IV` dahil)
      tutarli bicimde uygulanir.
    - Isci `m. 18` kapsami disindaysa (ornegin `m. 18/5` isveren vekili istisnasi ile
      yenildiyse), `m. 18/3` engeli uygulanmaz; `m. 26/1` sure kapisi ve hakli neden
      degerlendirmesi bagimsiz olarak surer. -/
def evalImmediateSubstantive (r : LaborReading) (inp : TerminationFacts) : Verdict :=
  let vM18_3IfInScope : Verdict :=
    if inJobSecurityScope r inp.scope then
      match inp.prohibitedM18_3 with
      | some _ => Verdict.mkViol "is4857_m18_3_prohibited_ground"
      | none   => Verdict.mkSat
    else
      Verdict.mkSat
  match inp.groundKind with
  | .immediateEmployerM25_II =>
      let vCause :=
        match inp.substantiveCause with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "is4857_m25_II_no_just_cause"
        | .unknown => Verdict.mkUndet (.openTexture .hakliNeden4857)
      Verdict.and vM18_3IfInScope vCause
  | .immediateEmployerM25_Other =>
      let vCause :=
        match inp.substantiveCause with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "is4857_m25_no_just_cause"
        | .unknown => Verdict.mkUndet (.openTexture .hakliNeden4857)
      Verdict.and vM18_3IfInScope vCause
  | .immediateEmployeeM24_II =>
      match inp.substantiveCause with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "is4857_m24_II_no_just_cause"
      | .unknown => Verdict.mkUndet (.openTexture .hakliNeden4857)
  | .validCauseConductOrPerformance | .validCauseBusinessOperational =>
      evalValidCauseSubstantive r inp

/-- Kapsam-duyarli fesih degerlendirme sonucu:
    `outsideJobSecurityScope` dalinda feshin genel hukuka uygun (`.sat`) oldugu
    iddia edilmez; yalniz 4857 m. 18 is guvencesi rejiminin uygulanmadigi kayda gecirilir
    (4857 m. 17/6 kotuniyet tazminati ve 4857 m. 5 ayrimcilik denetimi bu modulun disindadir). -/
inductive TerminationEvalOutcome where
  | evaluated (verdict : Verdict)
  | outsideJobSecurityScope (scopeStatus : RuleApplicability)
  deriving DecidableEq

/-- 4857 m. 18 kapsam durumu ile fesih degerlendirme sonucunu ayri tasiyan yapilandirilmis cikti. -/
structure JobSecurityEvalResult where
  scopeStatus : RuleApplicability
  outcome     : TerminationEvalOutcome
  deriving DecidableEq

/-- Degerlendirilmis uyum hukmu varsa dondurur; kapsam disi olagan fesihte `none` doner. -/
def JobSecurityEvalResult.verdict? (res : JobSecurityEvalResult) : Option Verdict :=
  match res.outcome with
  | .evaluated v               => some v
  | .outsideJobSecurityScope _ => none

/-- Degerlendirilmis durum etiketi varsa dondurur; kapsam disi olagan fesihte `none` doner. -/
def JobSecurityEvalResult.status? (res : JobSecurityEvalResult) : Option StatusTag :=
  res.verdict?.map (·.status)

/-- Bilesik fesih gecerlilik degerlendiricisi:
    - Olagan fesihte (`validCause*`) isci `m. 18` kapsami disindaysa asla `.sat` uretmez,
      `outsideJobSecurityScope` doner.
    - Kapsam icindeki olagan fesihte `m. 19` ∧ `m. 26/1` ∧ `m. 18/3` ∧ `m. 18/1` ∧ `R4`
      birlikte degerlendirilir.
    - Derhal fesihlerde (`m. 25/II`, `m. 25/I-III-IV`, `m. 24/II`) `m. 19` (yalniz kapsam ici
      ve ilgili okuma aciksa), `m. 26/1`, kapsam ici `m. 18/3` (`m. 25/son`) ve hakli neden
      degerlendirilir. -/
def evaluateTermination (r : LaborReading) (inp : TerminationFacts) : JobSecurityEvalResult :=
  let scopeApp := jobSecurityApplicability r inp.scope
  match inp.groundKind with
  | .validCauseConductOrPerformance | .validCauseBusinessOperational =>
      match scopeApp with
      | .applicable =>
          let v := Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
            (evalValidCauseSubstantive r inp)
          { scopeStatus := .applicable, outcome := .evaluated v }
      | other =>
          { scopeStatus := other, outcome := .outsideJobSecurityScope other }
  | .immediateEmployerM25_II | .immediateEmployerM25_Other | .immediateEmployeeM24_II =>
      let v := Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
        (evalImmediateSubstantive r inp)
      { scopeStatus := scopeApp, outcome := .evaluated v }

/-! ### 4857 m. 20, m. 21 ve 7036 m. 3: Zorunlu arabuluculuk, tatil-uzamali dava suresi ve m. 21 sonuclari -/

/-- 7036 m. 3 kapsam ayrimi. -/
inductive LaborClaimKind where
  /-- 4857 m. 20/1 + 7036 m. 3/1: ise iade talebi (zorunlu arabuluculuk dava sarti). -/
  | reinstatementM20
  /-- 7036 m. 3/1: kanuna, bireysel veya toplu is sozlesmesine dayanan isci/isveren
      alacagi ve tazminati (zorunlu arabuluculuk dava sarti). -/
  | wageOrSeveranceClaim
  /-- 7036 m. 3/3 istisnasi: is kazasi veya meslek hastaligindan kaynaklanan maddi ve
      manevi tazminat ile bunlarla ilgili tespit, itiraz ve rucu davalari (zorunlu
      arabuluculuk dava sarti uygulanmaz). -/
  | workAccidentOrDiseaseM3_3
  deriving DecidableEq, Repr

/-- 4857 m. 20/1 + HMK m. 92-93: arabuluculuk son tutanaginin duzenlendigi tarihten itibaren
    2 haftalik (14 gun) dava acma suresinin hafta sonu ve 2429 resmi tatillerine (sabit tatiller,
    dini bayramlar ve yarim gun arefeler dahil) uzatilmis kesin son gunu.
    HMK m. 103 uyarinca is davalari adli tatile tabi olmadigindan yalniz `rollForwardBusinessDay`
    uygulanir. -/
def m20LawsuitDeadline (finalMinutesDate : SimpleDate) : SimpleDate :=
  rollForwardBusinessDay (addDays finalMinutesDate 14)

/-- 4857 m. 20/1 ve 7036 m. 3 usuli dava sarti ve sure olgulari. -/
structure ReinstatementProcedureFacts where
  claimKind                             : LaborClaimKind := .reinstatementM20
  mediationApplied                      : Bool
  /-- 4857 m. 20/1 c. 1: fesih bildiriminin tebliginden itibaren 1 ay icinde arabulucuya
      basvuruldu mu? -/
  appliedWithinOneMonthOfNotice         : Bool := true
  /-- 4857 m. 20/1 c. 5 (7036/11): dogrudan acilan davada verilen usulden ret kararinin
      kesinlesip taraflara resen teblig edilmesi gerceklesti mi? -/
  finalDismissalOfficiallyServed        : Bool := false
  /-- 4857 m. 20/1 c. 5: kesinlesen usulden ret kararinin resen tebliginden itibaren
      2 hafta icinde arabulucuya basvuruldu mu? -/
  withinTwoWeeksOfFinalDismissalService : Bool := false
  /-- 7036 m. 3/2: arabuluculuk faaliyeti sonunda anlasmaya varilamadigina iliskin
      son tutanak duzenlendi mi? -/
  finalMinutesNoAgreement               : Bool := true
  /-- 7036 m. 3/2: son tutanagin asli veya arabulucu onayli ornegi dava dilekcesine
      eklendi mi veya 1 haftalik kesin surede sunuldu mu? -/
  finalMinutesAttachedOrCured           : Bool := true
  /-- 7036 m. 3/2: mahkemenin ihtarli davetiyesi teblig edildi ve bir haftalik kesin sure
      tutanak sunulmadan doldu mu? Tutanak eksik ama bu sure dolmadiysa dava henuz
      reddedilemez. -/
  cureNoticeLapsed                      : Bool := false
  /-- 4857 m. 20/1: anlasmama son tutanaginin duzenlendigi tarih. -/
  finalMinutesDate                      : SimpleDate := ⟨2026, 3, 2⟩
  /-- 4857 m. 20/1: ise iade davasinin acildigi tarih. -/
  lawsuitFilingDate                     : SimpleDate := ⟨2026, 3, 10⟩
  deriving DecidableEq, Repr

/-- 4857 m. 20/1: arabulucuya basvuru, ya fesih bildiriminin tebliginden itibaren 1 ay
    icinde ya da kesinlesen usulden ret kararinin resen tebliginden itibaren 2 hafta
    icinde yapilmis olmalidir. -/
def timelyM20MediationApplication (p : ReinstatementProcedureFacts) : Bool :=
  p.appliedWithinOneMonthOfNotice ||
    (p.finalDismissalOfficiallyServed && p.withinTwoWeeksOfFinalDismissalService)

/-- 7036 m. 3, 01.01.2018'de yururluge girdi (m. 38/1-a) ve o tarihte derdest davalara
    uygulanmaz (gecici m. 1/2). Gecersiz dava tarihi de uygulanabilirligi kurmaz. -/
def isBefore7036M3 (filing : SimpleDate) : Bool :=
  !isValidDate filing || !dateLe ⟨2018, 1, 1⟩ filing

/-- `isBefore7036M3` dogru oldugunda eksik olgunun kodu: gecersiz tarihte m. 3'un
    uygulanabilirligi belirlenemez. -/
def m3NotApplicableCode (filing : SimpleDate) : String :=
  if isValidDate filing then "imk7036_m3_not_in_force_before_2018"
  else "invalid_lawsuit_filing_date"

/-- 7036 m. 3/2: son tutanak hic yoksa dava sarti gerceklesmemistir. Tutanak duzenlenmis fakat
    dilekceye eklenmemisse mahkeme once bir haftalik kesin sure verir; ret ancak bu sure
    belgesiz dolarsa mumkundur. -/
def evalM3_2Minutes (p : ReinstatementProcedureFacts) : Verdict :=
  if !p.finalMinutesNoAgreement then
    Verdict.mkViol "is7036_m3_2_no_final_non_agreement_minutes"
  else if p.finalMinutesAttachedOrCured then
    Verdict.mkSat
  else if p.cureNoticeLapsed then
    Verdict.mkViol "is7036_m3_2_no_final_non_agreement_minutes"
  else
    Verdict.mkUndet (.missingFact "is7036_m3_2_one_week_cure_pending")

/-- 4857 m. 20/1 ve 7036 m. 3/1-2-3 usuli kabul edilebilirlik degerlendiricisi. -/
def evalReinstatementProcedure (p : ReinstatementProcedureFacts) : Verdict :=
  match p.claimKind with
  | .workAccidentOrDiseaseM3_3 =>
      Verdict.mkSat
  | .wageOrSeveranceClaim =>
      if isBefore7036M3 p.lawsuitFilingDate then
        Verdict.mkUndet (.missingFact (m3NotApplicableCode p.lawsuitFilingDate))
      else if !p.mediationApplied then
        Verdict.mkViol "imk7036_m3_2_mandatory_mediation_missing"
      else
        evalM3_2Minutes p
  | .reinstatementM20 =>
      if isBefore7036M3 p.lawsuitFilingDate then
        Verdict.mkUndet (.missingFact (m3NotApplicableCode p.lawsuitFilingDate))
      else if !p.mediationApplied then
        Verdict.mkViol "imk7036_m3_2_mandatory_mediation_missing"
      else
        let vMedTimely :=
          if timelyM20MediationApplication p then Verdict.mkSat
          else Verdict.mkViol "is4857_m20_1_mediation_after_one_month_or_unserved_remedy"
        let vMinutes := evalM3_2Minutes p
        let vTwoWeeks :=
          if !(isValidDate p.finalMinutesDate && isValidDate p.lawsuitFilingDate) then
            Verdict.mkUndet (.missingFact "invalid_m20_calendar_date")
          else if !dateLe p.finalMinutesDate p.lawsuitFilingDate then
            Verdict.mkViol "is4857_m20_1_lawsuit_before_final_mediation_minutes"
          else if dateLe p.lawsuitFilingDate (m20LawsuitDeadline p.finalMinutesDate) then
            Verdict.mkSat
          else if dateLe p.lawsuitFilingDate
              (latestReadingBusinessDay (addDays p.finalMinutesDate 14)) then
            Verdict.mkHalfDayEveUndet
          else
            Verdict.mkViol "is4857_m20_1_lawsuit_after_two_weeks"
        Verdict.and (Verdict.and vMedTimely vMinutes) vTwoWeeks

/-- 4857 m. 21/6, m. 21/1 ve m. 21/3: kesinlesen ise iade kararinin icra asamasi olgulari. -/
structure M21PostJudgmentFacts where
  /-- m. 21/6: isci kesinlesen mahkeme veya ozel hakem kararinin tebliginden itibaren
      ise baslamak icin isverene basvurdu mu? -/
  workerAppliedForRehire              : Bool
  /-- m. 21/6: basvuru tebligden itibaren kac is gunu icinde yapildi (esik: ≤ 10 is gunu). -/
  workingDaysAfterFinalJudgmentNotice : Nat
  /-- m. 21/1: isveren suresinde basvuran isciyi 1 ay icinde ise baslatti mi? -/
  employerReinstatedWithinOneMonth    : Bool
  deriving DecidableEq, Repr

/-- 4857 m. 21/6 + m. 21/1 + m. 21/3: kesinlesen ise iade karari sonrasi uc hukuki sonuc. -/
inductive M21LegalConsequence where
  /-- m. 21/6: isci basvurmaz veya 10 is gununu asarsa fesih gecerli sayilir ve isveren
      yalnizca gecerli feshin hukuki sonuclarindan sorumlu olur (ise baslatmama tazminati dogmaz). -/
  | terminationDeemedValidM21_6
  /-- m. 21/1 + m. 21/3: isci 10 is gunu icinde basvurur ve isveren 1 ay icinde ise baslatir;
      kararin kesinlesmesine kadar calistirilmadigi sure icin en cok 4 aya kadar dogmus ucret
      ve diger haklar (m. 21/3) bu dalda da dogar. -/
  | reinstatedWithinOneMonthM21_1_3 (maxIdlePayMonths : Nat)
  /-- m. 21/1 + m. 21/3: isci 10 is gunu icinde basvurur fakat isveren 1 ay icinde ise
      baslatmaz; 4..8 ay ise baslatmama tazminati (m. 21/1) ve en cok 4 ay bosta gecen
      sure ucreti ile diger haklar (m. 21/3) dogar. -/
  | nonReinstatementCompensationM21_1_3 (minCompMonths maxCompMonths maxIdlePayMonths : Nat)
  deriving DecidableEq, Repr

/-- 4857 m. 21/6 + m. 21/1 + m. 21/3 kesinlesen karar sonrasi uc sonucu ayiran degerlendirici. -/
def evalM21PostJudgment (f : M21PostJudgmentFacts) : M21LegalConsequence :=
  if !f.workerAppliedForRehire || f.workingDaysAfterFinalJudgmentNotice > 10 then
    .terminationDeemedValidM21_6
  else if f.employerReinstatedWithinOneMonth then
    .reinstatedWithinOneMonthM21_1_3 4
  else
    .nonReinstatementCompensationM21_1_3 4 8 4

/-- 4857 m. 21/3: her iki suresinde basvuru dalinda da en cok 4 ay bosta gecen sure hakki dogar. -/
def M21LegalConsequence.idlePayCapMonths : M21LegalConsequence → Nat
  | .terminationDeemedValidM21_6 => 0
  | .reinstatedWithinOneMonthM21_1_3 m => m
  | .nonReinstatementCompensationM21_1_3 _ _ m => m

/-- 4857 m. 21/6: kesinlesen ise iade kararinin tebliginden itibaren 10 is gunu icinde
    iscinin isverene basvurma kosulunun uyum hukmu. -/
def evalM21WorkerReturnApplication (workerApplied : Bool)
    (workingDaysAfterFinalJudgmentNotice : Nat) : Verdict :=
  if workerApplied && workingDaysAfterFinalJudgmentNotice ≤ 10 then
    Verdict.mkSat
  else
    Verdict.mkViol "is4857_m21_6_missed_ten_working_day_return"

/-- 4857 m. 21/1 ve m. 21/3: ise baslatmama tazminati (4..8 ay) ve bosta gecen sure (≤ 4 ay) sinirlari. -/
def isValidM21CompensationBounds (nonReinstatementMonths idlePayMonths : Nat) : Bool :=
  4 ≤ nonReinstatementMonths && nonReinstatementMonths ≤ 8 && idlePayMonths ≤ 4

/-- Ise iade uyusmazliginin kapsam, usul ve fesih gecerliligi olarak ayri raporlanmasi. -/
structure ReinstatementAssessment where
  jobSecurityScope  : RuleApplicability
  procedureGate     : Verdict
  terminationResult : JobSecurityEvalResult
  deriving DecidableEq

def evaluateReinstatementCase (r : LaborReading) (inp : TerminationFacts)
    (proc : ReinstatementProcedureFacts) : ReinstatementAssessment :=
  let res := evaluateTermination r inp
  { jobSecurityScope  := res.scopeStatus
    procedureGate     := evalReinstatementProcedure proc
    terminationResult := res }

/-! ### 4 taban-adli duyarlilik tanigi (`w_R1_facts .. w_R4_facts`) -/

def baseProtectedScope : JobSecurityFacts :=
  { indefiniteTerm := true
    workplaceHeadcount := 35
    tenureMonthsCurrentWorkplace := 12 }

/-- R1 tanigi: ayni isverende 25 calisan (< 30), organik bag tespiti bulunan grup sirketinde
    +15 (= 40 ≥ 30); yazili bildirim yok.
    R1=false -> `outsideJobSecurityScope` (`is4857_m18_1_headcount_lt_30`),
    R1=true  -> kapsam ici ve yazili bildirim eksikliginden `.viol`. -/
def w_R1_facts : TerminationFacts :=
  { scope :=
      { indefiniteTerm := true
        workplaceHeadcount := 20
        sameEmployerSameLineOtherHeadcount := 5
        organicTieGroupHeadcount := 15
        tenureMonthsCurrentWorkplace := 12 }
    groundKind := .validCauseBusinessOperational
    writtenNotice := false
    reasonClearAndPrecise := false
    substantiveCause := .yes
    ultimaRatioSatisfied := .yes }

/-- R2 tanigi: suresinde m. 25/II derhal fesih, yazili bildirim ve hakli sebep mevcut, savunma yok.
    R2=false -> `some .sat`, R2=true -> `some .viol`. -/
def w_R2_facts : TerminationFacts :=
  { scope := baseProtectedScope
    groundKind := .immediateEmployerM25_II
    writtenNotice := true
    reasonClearAndPrecise := true
    defenseTaken := false
    workingDaysSinceLearned := 3
    actDate := ⟨2025, 6, 1⟩
    terminationDate := ⟨2025, 6, 20⟩
    substantiveCause := .yes }

/-- R3 tanigi: suresinde m. 25/II derhal fesih, savunma ve hakli sebep mevcut, yazili bildirim yok.
    R3=false -> `some .sat`, R3=true -> `some .viol`. -/
def w_R3_facts : TerminationFacts :=
  { scope := baseProtectedScope
    groundKind := .immediateEmployerM25_II
    writtenNotice := false
    reasonClearAndPrecise := false
    defenseTaken := true
    workingDaysSinceLearned := 2
    actDate := ⟨2025, 6, 1⟩
    terminationDate := ⟨2025, 6, 10⟩
    substantiveCause := .yes }

/-- R4 tanigi: is guvencesi kapsaminda isletme gerekleri feshi, usul tam, soyut sebep `.yes`,
    fakat son care / olcululuk `.no`. R4=false -> `some .sat`, R4=true -> `some .viol`. -/
def w_R4_facts : TerminationFacts :=
  { scope := baseProtectedScope
    groundKind := .validCauseBusinessOperational
    writtenNotice := true
    reasonClearAndPrecise := true
    defenseTaken := false
    substantiveCause := .yes
    ultimaRatioSatisfied := .no }

/-! ### Yardimci ic lemmalar (`statusAnd` uzerinden kesin yayilim) -/

private theorem statusAnd_ne_conf_of_ne {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    statusAnd a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [statusAnd]

private theorem statusAnd_eq_viol_left {a b : StatusTag} (ha : a = .viol) (hb : b ≠ .conf) :
    statusAnd a b = .viol := by
  subst ha
  cases b <;> simp_all [statusAnd]

private theorem statusAnd_eq_viol_right {a b : StatusTag} (ha : a ≠ .conf) (hb : b = .viol) :
    statusAnd a b = .viol := by
  subst hb
  cases a <;> simp_all [statusAnd]

private theorem evalM19Procedure_ne_conf (r : LaborReading) (inp : TerminationFacts) :
    (evalM19Procedure r inp).status ≠ .conf := by
  unfold evalM19Procedure evalM109WrittenNotice
  cases inp.groundKind <;> (repeat' split) <;>
    simp_all [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.and, statusAnd]

private theorem evalM26Forfeiture_ne_conf (inp : TerminationFacts) :
    (evalM26Forfeiture inp).status ≠ .conf := by
  unfold evalM26Forfeiture
  cases inp.groundKind <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.and]
  · split <;> split <;> split <;> simp [statusAnd]
  · split <;> split <;> split <;> simp [statusAnd]

private theorem evalValidCauseSubstantive_ne_conf (r : LaborReading) (inp : TerminationFacts) :
    (evalValidCauseSubstantive r inp).status ≠ .conf := by
  unfold evalValidCauseSubstantive
  cases inp.prohibitedM18_3 <;> cases inp.substantiveCause <;>
    cases r.ultimaRatioRequired <;> cases inp.ultimaRatioSatisfied <;>
    simp [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

private theorem evalImmediateSubstantive_ne_conf (r : LaborReading) (inp : TerminationFacts) :
    (evalImmediateSubstantive r inp).status ≠ .conf := by
  unfold evalImmediateSubstantive
  cases inp.groundKind
  · exact evalValidCauseSubstantive_ne_conf r inp
  · exact evalValidCauseSubstantive_ne_conf r inp
  · cases inJobSecurityScope r inp.scope <;> cases inp.prohibitedM18_3 <;>
      cases inp.substantiveCause <;>
      simp [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases inJobSecurityScope r inp.scope <;> cases inp.prohibitedM18_3 <;>
      cases inp.substantiveCause <;>
      simp [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases inp.substantiveCause <;>
      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem jobSecurityApplicability_eq_applicable_of_inScope
    (r : LaborReading) (s : JobSecurityFacts)
    (h : inJobSecurityScope r s = true) :
    jobSecurityApplicability r s = .applicable := by
  unfold inJobSecurityScope at h
  exact beq_iff_eq.mp h

/-! ### Makine-Kanitli Teoremler -/

/-! #### Grup A: 16-okumali yorum uzayi yapisal teoremleri ve oncul kokeni -/

/-- Parametrik yorum uzayi tam olarak 16 farkli okuma icerir. -/
theorem allReadings_length : allReadings.length = 16 := by
  decide

/-- Her `LaborReading` degeri `allReadings` listesinde yer alir. -/
theorem allReadings_complete (r : LaborReading) : r ∈ allReadings := by
  rcases r with ⟨r1, r2, r3, r4⟩
  cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> decide

/-- Kabul edilen (admissible) okumalar tam olarak `r_statutory` ve `r_organicTie` okumalaridir. -/
theorem admissible_readings_exact (r : LaborReading) :
    isAdmissibleReading r = true ↔ r = r_statutory ∨ r = r_organicTie := by
  rcases r with ⟨r1, r2, r3, r4⟩
  cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> decide

/-- R4 son care (ultima ratio) ilkesi kanun lafzindan degil yerlesik Yargitay ictihadindan
    (`PremiseKind.institutional`) kaynaklanir. -/
theorem r4_ultima_ratio_is_jurisprudential_not_textual :
    coordinatePremiseKind .r4_ultimaRatioRequired = .institutional ∧
    coordinatePremiseKind .r4_ultimaRatioRequired ≠ .textual := by
  decide

/-! #### Grup B: 4857 m. 18 is guvencesi kapsami ve `m. 18/5` istisnasi -/

/-- 4857 m. 18/1 son cumle (6552/2): yer alti islerinde calisan isci, kidemi 0 ay olsa dahi
    diger sartlar saglandiginda is guvencesi kapsamindadir. -/
theorem m18_1_underground_worker_exempt_from_six_month_tenure
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hug  : s.isUndergroundWorker = true)
    (hrep : isExcludedEmployerRep s = false) :
    jobSecurityApplicability r s = .applicable := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  simp [jobSecurityApplicability, meetsTenureRequirement, hind, hlt, hug, hrep, applyDefeasible]

/-- 4857 m. 18/4 c. 1: ayni isverenin farkli isyerlerindeki kidem toplamda en az 6 aysa
    (diger sartlarla birlikte) isci is guvencesi kapsamindadir. -/
theorem m18_4_same_employer_tenure_aggregates_across_workplaces
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hten : s.tenureMonthsCurrentWorkplace + s.tenureMonthsSameEmployerOther ≥ 6)
    (hrep : isExcludedEmployerRep s = false) :
    jobSecurityApplicability r s = .applicable := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  have hmeet : meetsTenureRequirement s = true := by
    simp [meetsTenureRequirement, combinedTenureMonths, hten]
  simp [jobSecurityApplicability, hind, hlt, hmeet, hrep, applyDefeasible]

/-- 4857 m. 18/1: yer alti iscisi olmayip toplam kidemi 6 aydan az olan isci kapsam disidir. -/
theorem m18_1_non_underground_under_six_months_inapplicable
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hug  : s.isUndergroundWorker = false)
    (hten : combinedTenureMonths s < 6) :
    jobSecurityApplicability r s = .inapplicablePrereq "is4857_m18_1_tenure_lt_6_months" := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  have hge : ¬ combinedTenureMonths s ≥ 6 := Nat.not_le.mpr hten
  have hmeet : meetsTenureRequirement s = false := by
    simp [meetsTenureRequirement, hug, hge]
  simp [jobSecurityApplicability, hind, hlt, hmeet, applyDefeasible]

/-- 4857 m. 18/1: belirli sureli is sozlesmesi is guvencesi kapsaminda degildir. -/
theorem m18_1_fixed_term_contract_excluded
    (r : LaborReading) (s : JobSecurityFacts)
    (hfix : s.indefiniteTerm = false) :
    jobSecurityApplicability r s = .inapplicablePrereq "is4857_m18_1_not_indefinite_term" := by
  simp [jobSecurityApplicability, hfix, applyDefeasible]

/-- 4857 m. 18/4 c. 2: ayni isverenin farkli iskolundaki isyerleri 30 isci esigine asla katilmaz. -/
theorem m18_4_different_line_of_business_never_counted
    (r : LaborReading) (s : JobSecurityFacts) (n : Nat) :
    effectiveHeadcount r { s with sameEmployerDifferentLineHeadcount := n } =
      effectiveHeadcount r s := by
  rfl

/-- 4857 m. 18/4 vs. R1 organik bag: grup toplami her zaman metinsel toplamdan buyuk veya esittir. -/
theorem m18_4_group_aggregation_monotone (r2 r3 r4 : Bool) (s : JobSecurityFacts) :
    effectiveHeadcount ⟨false, r2, r3, r4⟩ s ≤ effectiveHeadcount ⟨true, r2, r3, r4⟩ s := by
  simp [effectiveHeadcount]

/-- 4857 m. 18/5 (1. dal): isletmenin butununu sevk ve idare eden isveren vekili veya yardimcisi,
    on kosullari saglasa dahi istisna ile is guvencesi disinda kalir. -/
theorem m18_5_enterprise_manager_or_deputy_defeated
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hten : meetsTenureRequirement s = true)
    (hent : s.managesWholeEnterpriseOrDeputy = true) :
    jobSecurityApplicability r s = .defeatedByException "is4857_m18_5_excluded_employer_representative" := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  have hrep : isExcludedEmployerRep s = true := by
    simp [isExcludedEmployerRep, hent]
  simp [jobSecurityApplicability, hind, hlt, hten, hrep, applyDefeasible]

/-- 4857 m. 18/5 (2. dal): isyerinin butununu sevk ve idare edip ise alma ve isten cikarma
    yetkisi bulunan isveren vekili is guvencesi disinda kalir. -/
theorem m18_5_workplace_manager_with_hire_fire_defeated
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hten : meetsTenureRequirement s = true)
    (hwp  : s.managesWholeWorkplace = true)
    (hhf  : s.hasHireAndFireAuthority = true) :
    jobSecurityApplicability r s = .defeatedByException "is4857_m18_5_excluded_employer_representative" := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  have hrep : isExcludedEmployerRep s = true := by
    simp [isExcludedEmployerRep, hwp, hhf]
  simp [jobSecurityApplicability, hind, hlt, hten, hrep, applyDefeasible]

/-- 4857 m. 18/5 (2. dal ayrimi): isyerinin butununu yonetmekle birlikte ise alma ve isten cikarma
    yetkisi bulunmayan (ve isletmenin butununu yonetmeyen) vekil is guvencesinde kalir. -/
theorem m18_5_workplace_manager_without_hire_fire_remains_protected
    (r : LaborReading) (s : JobSecurityFacts)
    (hind : s.indefiniteTerm = true)
    (hhc  : effectiveHeadcount r s ≥ 30)
    (hten : meetsTenureRequirement s = true)
    (hent : s.managesWholeEnterpriseOrDeputy = false)
    (hwp  : s.managesWholeWorkplace = true)
    (hhf  : s.hasHireAndFireAuthority = false) :
    jobSecurityApplicability r s = .applicable := by
  have hlt : ¬ effectiveHeadcount r s < 30 := Nat.not_lt.mpr hhc
  have hrep : isExcludedEmployerRep s = false := by
    simp [isExcludedEmployerRep, hent, hwp, hhf]
  simp [jobSecurityApplicability, hind, hlt, hten, hrep, applyDefeasible]

/-! #### Grup C: 4857 m. 19 usul kapilari, `m. 18/3` + `m. 25/son` ve kapsam disi ayrimi -/

/-- 4857 m. 19/1: is guvencesi kapsamindaki gecerli sebep feshinde yazili bildirim veya acik-kesin
    sebep eksikse, esasa iliskin sebep `.unknown` olsa dahi sonuc daima `some .viol` doner. -/
theorem m19_1_missing_written_or_unclear_reason_always_viol
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational)
    (hdef   : inp.writtenNotice = false ∨ inp.reasonClearAndPrecise = false) :
    (evaluateTermination r inp).status? = some .viol := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  have hm19 : (evalM19Procedure r inp).status = .viol := by
    have hboth : (inp.writtenNotice && inp.reasonClearAndPrecise) = false := by
      rcases hdef with h | h <;> simp [h]
    rcases hkind with hk | hk
    · unfold evalM19Procedure
      simp only [hscope, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk, hboth,
                 Verdict.and, Verdict.mkViol]
      cases inp.defenseTaken <;> simp [Verdict.mkSat, statusAnd]
    · unfold evalM19Procedure
      simp [hscope, hk, hboth, Verdict.mkViol]
  have hv :
      (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
        (evalValidCauseSubstantive r inp)).status = .viol := by
    simp only [Verdict.and]
    apply statusAnd_eq_viol_left
    · exact statusAnd_eq_viol_left hm19 (evalM26Forfeiture_ne_conf inp)
    · exact evalValidCauseSubstantive_ne_conf r inp
  rcases hkind with hk | hk <;>
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, happ, hv]

/-- 4857 m. 19/2: is guvencesi kapsaminda davranis veya verim nedeniyle fesihte savunma
    alinmamissa, esasa iliskin sebep `.unknown` olsa dahi sonuc daima `some .viol` doner. -/
theorem m19_2_conduct_or_performance_without_defense_always_viol
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance)
    (hndef  : inp.defenseTaken = false) :
    (evaluateTermination r inp).status? = some .viol := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  have hm19 : (evalM19Procedure r inp).status = .viol := by
    unfold evalM19Procedure
    simp only [hscope, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkind, hndef,
               Verdict.and, Verdict.mkViol]
    cases (inp.writtenNotice && inp.reasonClearAndPrecise) <;>
      simp [Verdict.mkSat, statusAnd]
  have hv :
      (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
        (evalValidCauseSubstantive r inp)).status = .viol := by
    simp only [Verdict.and]
    apply statusAnd_eq_viol_left
    · exact statusAnd_eq_viol_left hm19 (evalM26Forfeiture_ne_conf inp)
    · exact evalValidCauseSubstantive_ne_conf r inp
  simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
        hkind, happ, hv]

/-- 4857 m. 19/2: isletmenin, isyerinin veya isin gerekleri nedeniyle fesihte on savunma aranmaz. -/
theorem m19_2_business_operational_exempt_from_defense
    (r : LaborReading) (inp : TerminationFacts)
    (hkind : inp.groundKind = .validCauseBusinessOperational) :
    evalM19Procedure r { inp with defenseTaken := false } =
      evalM19Procedure r { inp with defenseTaken := true } := by
  unfold evalM19Procedure
  simp [hkind]

/-- 4857 m. 19/2 sakli tutma cumlesi: kanonik okumada (`defenseRequiredIn25II = false`)
    m. 25/II derhal fesihte on savunma alinmamasi `m. 19` usul sonucunu degistirmez. -/
theorem m19_2_canonical_saving_clause_exempts_25II_from_defense
    (r : LaborReading) (inp : TerminationFacts)
    (hr    : r.defenseRequiredIn25II = false)
    (hkind : inp.groundKind = .immediateEmployerM25_II) :
    evalM19Procedure r { inp with defenseTaken := false } =
      evalM19Procedure r { inp with defenseTaken := true } := by
  unfold evalM19Procedure evalM109WrittenNotice
  simp [hkind, hr]

/-- 4857 m. 18/3 (a..f) + m. 25/son: is guvencesi kapsamindaki TUM isveren fesihlerinde
    (`m. 18/1` gecerli sebep, `m. 25/II` ve `m. 25/I-III-IV` derhal fesih dahil) yasak fesih
    nedeni mevcutsa sonuc daima `some .viol` doner. -/
theorem m18_3_prohibited_ground_always_viol_in_job_security_all_employer_grounds
    (r : LaborReading) (inp : TerminationFacts) (p : ProhibitedM18_3Reason)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational ∨
              inp.groundKind = .immediateEmployerM25_II ∨
              inp.groundKind = .immediateEmployerM25_Other)
    (hproh  : inp.prohibitedM18_3 = some p) :
    (evaluateTermination r inp).status? = some .viol := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  rcases hkind with hk | hk | hk | hk
  · have hsub : (evalValidCauseSubstantive r inp).status = .viol := by
      unfold evalValidCauseSubstantive
      simp only [hproh, Verdict.and, Verdict.mkViol]
      cases inp.substantiveCause <;> cases r.ultimaRatioRequired <;>
        cases inp.ultimaRatioSatisfied <;>
        simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
    have hv :
        (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
          (evalValidCauseSubstantive r inp)).status = .viol := by
      simp only [Verdict.and]
      exact statusAnd_eq_viol_right
        (statusAnd_ne_conf_of_ne (evalM19Procedure_ne_conf r inp) (evalM26Forfeiture_ne_conf inp))
        hsub
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, happ, hv]
  · have hsub : (evalValidCauseSubstantive r inp).status = .viol := by
      unfold evalValidCauseSubstantive
      simp only [hproh, Verdict.and, Verdict.mkViol]
      cases inp.substantiveCause <;> cases r.ultimaRatioRequired <;>
        cases inp.ultimaRatioSatisfied <;>
        simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
    have hv :
        (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
          (evalValidCauseSubstantive r inp)).status = .viol := by
      simp only [Verdict.and]
      exact statusAnd_eq_viol_right
        (statusAnd_ne_conf_of_ne (evalM19Procedure_ne_conf r inp) (evalM26Forfeiture_ne_conf inp))
        hsub
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, happ, hv]
  · have hsub : (evalImmediateSubstantive r inp).status = .viol := by
      unfold evalImmediateSubstantive
      simp only [hk, hscope, ↓reduceIte, hproh, Verdict.and, Verdict.mkViol]
      cases inp.substantiveCause <;> simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
    have hv :
        (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
          (evalImmediateSubstantive r inp)).status = .viol := by
      simp only [Verdict.and]
      exact statusAnd_eq_viol_right
        (statusAnd_ne_conf_of_ne (evalM19Procedure_ne_conf r inp) (evalM26Forfeiture_ne_conf inp))
        hsub
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, hv]
  · have hsub : (evalImmediateSubstantive r inp).status = .viol := by
      unfold evalImmediateSubstantive
      simp only [hk, hscope, ↓reduceIte, hproh, Verdict.and, Verdict.mkViol]
      cases inp.substantiveCause <;> simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
    have hv :
        (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
          (evalImmediateSubstantive r inp)).status = .viol := by
      simp only [Verdict.and]
      exact statusAnd_eq_viol_right
        (statusAnd_ne_conf_of_ne (evalM19Procedure_ne_conf r inp) (evalM26Forfeiture_ne_conf inp))
        hsub
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, hv]

/-- 4857 m. 25/son + m. 18/3-f: is guvencesi kapsamindaki bir isciye karsi `m. 25/I-b`
    bekleme suresindeki hastalik veya kaza devamsizligi nedeniyle yapilan `m. 25/I` feshi
    daima `some .viol` doner. -/
theorem m25_son_m18_3_f_sickness_waiting_period_viol_in_m25_other
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .immediateEmployerM25_Other)
    (hproh  : inp.prohibitedM18_3 = some .temporarySickAbsenceWaitingM25_I_b) :
    (evaluateTermination r inp).status? = some .viol := by
  exact m18_3_prohibited_ground_always_viol_in_job_security_all_employer_grounds
    r inp .temporarySickAbsenceWaitingM25_I_b hscope (Or.inr (Or.inr (Or.inr hkind))) hproh

/-- 4857 m. 18/5 + m. 25/II tutarliligi: is guvencesi kapsamindan cikarilan isveren vekilinin
    (`inJobSecurityScope = false`) `m. 25/II` feshinde `m. 18/3` is guvencesi engeli uygulanmaz;
    `m. 26/1` sure kapisi ve `m. 25/II` hakli nedeni temiz bicimde degerlendirilir. M. 109 yazili
    bildirim sarti kapsamdan bagimsiz oldugu icin ayrica saglanmis olmalidir (`hform`). -/
theorem m18_outside_scope_m25_II_ignores_m18_3_and_evaluates_m26_and_cause
    (r : LaborReading) (inp : TerminationFacts)
    (hout   : inJobSecurityScope r inp.scope = false)
    (hkind  : inp.groundKind = .immediateEmployerM25_II)
    (hdates : isValidOrderedDatePair inp.actDate inp.terminationDate = true)
    (h6     : inp.workingDaysSinceLearned ≤ 6)
    (hyear  : exceedsOneCalendarYear inp.actDate inp.terminationDate = false ∨
              inp.workerGainedMaterialBenefit = true)
    (hcause : inp.substantiveCause = .yes)
    (hform  : evalM109WrittenNotice inp = Verdict.mkSat) :
    (evaluateTermination r inp).status? = some .sat := by
  have hgt6 : ¬ inp.workingDaysSinceLearned > 6 := Nat.not_lt.mpr h6
  have hm26 : evalM26Forfeiture inp = Verdict.mkSat := by
    rcases hyear with hy | hmb
    · simp [evalM26Forfeiture, hkind, hdates, hgt6, hy, Verdict.and, Verdict.mkSat, statusAnd]
    · simp [evalM26Forfeiture, hkind, hdates, hgt6, hmb, Verdict.and, Verdict.mkSat, statusAnd]
  simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
        evalM19Procedure, evalImmediateSubstantive, hm26, hout, hkind, hcause, hform,
        Verdict.and, Verdict.mkSat, statusAnd]

/-- 4857 m. 18 kapsam disi ayrimi: is guvencesi disinda kalan isciye yonelik olagan fesihte
    (`validCause*`), sonuc asla duz `some .sat` uretmez; `outsideJobSecurityScope` donerek
    genel m. 17/6 ve m. 5 denetimini is guvencesi kapsamiyla karistirmaz. -/
theorem m18_outside_scope_ordinary_termination_never_returns_plain_sat
    (r : LaborReading) (inp : TerminationFacts)
    (hout  : inJobSecurityScope r inp.scope = false)
    (hkind : inp.groundKind = .validCauseConductOrPerformance ∨
             inp.groundKind = .validCauseBusinessOperational) :
    (evaluateTermination r inp).outcome =
      .outsideJobSecurityScope (jobSecurityApplicability r inp.scope) ∧
    (evaluateTermination r inp).status? ≠ some .sat := by
  have hne : jobSecurityApplicability r inp.scope ≠ .applicable := by
    intro heq
    unfold inJobSecurityScope at hout
    simp [heq] at hout
  cases hcase : jobSecurityApplicability r inp.scope with
  | applicable => exact absurd hcase hne
  | inapplicablePrereq c =>
      rcases hkind with hk | hk <;>
        simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
              hk, hcase]
  | defeatedByException c =>
      rcases hkind with hk | hk <;>
        simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
              hk, hcase]
  | undetermined h t =>
      rcases hkind with hk | hk <;>
        simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
              hk, hcase]

/-! #### Grup D: 4857 m. 26/1 takvim-kesin hak dusurucu sure kapisi -/

/-- 4857 m. 26/1: ogrenmeden itibaren 6 is gunu gectikten sonra yapilan m. 25/II veya m. 24/II
    derhal feshi, iscinin maddi cikar saglamasi veya esasin `.unknown` olmasi halinde bile
    daima `some .viol` doner. -/
theorem m26_1_six_working_day_bar_always_viol_even_with_material_benefit
    (r : LaborReading) (inp : TerminationFacts)
    (hkind : inp.groundKind = .immediateEmployerM25_II ∨
             inp.groundKind = .immediateEmployeeM24_II)
    (hdays : inp.workingDaysSinceLearned > 6) :
    (evaluateTermination r inp).status? = some .viol := by
  have hm26 : (evalM26Forfeiture inp).status = .viol := by
    unfold evalM26Forfeiture
    rcases hkind with hk | hk
    · simp only [hk, hdays, ↓reduceIte, Verdict.and, Verdict.mkViol]
      split <;> split <;> simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · simp only [hk, hdays, ↓reduceIte, Verdict.and, Verdict.mkViol]
      split <;> split <;> simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]
  have hv :
      (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
        (evalImmediateSubstantive r inp)).status = .viol := by
    simp only [Verdict.and]
    apply statusAnd_eq_viol_left
    · exact statusAnd_eq_viol_right (evalM19Procedure_ne_conf r inp) hm26
    · exact evalImmediateSubstantive_ne_conf r inp
  rcases hkind with hk | hk <;>
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hk, hv]

/-- 4857 m. 26/1: gecerli ve sirali tarihlerde iscinin maddi cikar saglamadigi m. 25/II
    olayinda fiil tarihinden itibaren kesin 1 takvim yili (`addOneCalendarYear`) asildiginda
    derhal fesih hakki daima dusmustur. -/
theorem m26_1_one_calendar_year_bar_without_material_benefit_always_viol
    (r : LaborReading) (inp : TerminationFacts)
    (hkind  : inp.groundKind = .immediateEmployerM25_II)
    (hdates : isValidOrderedDatePair inp.actDate inp.terminationDate = true)
    (hyear  : exceedsOneCalendarYear inp.actDate inp.terminationDate = true)
    (hnoMb  : inp.workerGainedMaterialBenefit = false) :
    (evaluateTermination r inp).status? = some .viol := by
  have hm26 : (evalM26Forfeiture inp).status = .viol := by
    unfold evalM26Forfeiture
    simp only [hkind, hdates, hyear, hnoMb, Bool.not_false, Bool.and_true, ↓reduceIte,
               Verdict.and, Verdict.mkSat, Verdict.mkViol]
    split <;> simp [statusAnd]
  have hv :
      (Verdict.and (Verdict.and (evalM19Procedure r inp) (evalM26Forfeiture inp))
        (evalImmediateSubstantive r inp)).status = .viol := by
    simp only [Verdict.and]
    apply statusAnd_eq_viol_left
    · exact statusAnd_eq_viol_right (evalM19Procedure_ne_conf r inp) hm26
    · exact evalImmediateSubstantive_ne_conf r inp
  simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
        hkind, hv]

/-- 4857 m. 26/1 gecersiz tarih guvencesi: tarih cifti gecersiz veya ters iken (`isValidOrderedDatePair = false`),
    6 is gunu siniri icinde kalindiginda `one_year_forfeiture` ihlali uretilmez; sonuc `.undet` kalir. -/
theorem m26_1_invalid_dates_within_six_days_stay_undet_no_false_one_year_forfeiture
    (inp : TerminationFacts)
    (hkind : inp.groundKind = .immediateEmployerM25_II ∨
             inp.groundKind = .immediateEmployeeM24_II)
    (hbad  : isValidOrderedDatePair inp.actDate inp.terminationDate = false)
    (h6    : inp.workingDaysSinceLearned ≤ 6) :
    (evalM26Forfeiture inp).status = .undet ∧
    (evalM26Forfeiture inp).violations = [] := by
  have hgt6 : ¬ inp.workingDaysSinceLearned > 6 := Nat.not_lt.mpr h6
  rcases hkind with hk | hk <;>
    simp [evalM26Forfeiture, hk, hbad, hgt6, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 4857 m. 26/1 takvim gecerliligi ve kronolojik sira kapisi:
    fiil tarihi veya fesih tarihi gecersizse ya da fesih tarihi fiil tarihinden onceyse
    (`isValidOrderedDatePair = false`), derhal fesih hicbir okumada `some .sat` uretmez. -/
theorem m26_1_inverted_or_invalid_dates_never_sat
    (r : LaborReading) (inp : TerminationFacts)
    (hkind : inp.groundKind = .immediateEmployerM25_II ∨
             inp.groundKind = .immediateEmployeeM24_II)
    (hbad  : isValidOrderedDatePair inp.actDate inp.terminationDate = false) :
    (evaluateTermination r inp).status? ≠ some .sat := by
  have hm26 : (evalM26Forfeiture inp).status ≠ .sat := by
    unfold evalM26Forfeiture
    rcases hkind with hk | hk <;>
      (simp only [hk, hbad, Bool.false_eq_true, ↓reduceIte, Verdict.and, Verdict.mkUndet]
       split <;> split <;> simp [Verdict.mkSat, Verdict.mkViol, statusAnd])
  rcases hkind with hk | hk <;>
    (simp only [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
                hk, Option.map_some, ne_eq, Option.some.injEq, Verdict.and]
     cases ha : (evalM19Procedure r inp).status <;>
       cases hb : (evalM26Forfeiture inp).status <;>
       cases hc : (evalImmediateSubstantive r inp).status <;>
       simp_all [statusAnd])

/-- 4857 m. 26/1 son cumle: m. 25/II'de iscinin maddi cikar saglamasi halinde, tarih cifti
    gecerli/sirali ve ogrenmeden itibaren 6 is gunu asilmamissa 1 takvim yillik tavan uygulanmaz. -/
theorem m26_1_material_benefit_lifts_one_year_cap_within_six_working_days
    (inp : TerminationFacts)
    (hkind  : inp.groundKind = .immediateEmployerM25_II)
    (hdates : isValidOrderedDatePair inp.actDate inp.terminationDate = true)
    (h6     : inp.workingDaysSinceLearned ≤ 6)
    (hmb    : inp.workerGainedMaterialBenefit = true) :
    evalM26Forfeiture inp = Verdict.mkSat := by
  have hgt : ¬ inp.workingDaysSinceLearned > 6 := Nat.not_lt.mpr h6
  simp [evalM26Forfeiture, hkind, hdates, hgt, hmb, Verdict.and, Verdict.mkSat, statusAnd]

/-- 4857 m. 26/1: gecerli/sirali tarihlerde hem 6 is gunu hem 1 takvim yili siniri icinde kalan
    m. 24/II veya m. 25/II feshi hak dusurucu sure kapisini gecer. -/
theorem m26_1_timely_within_six_days_and_one_calendar_year_passes
    (inp : TerminationFacts)
    (hkind  : inp.groundKind = .immediateEmployerM25_II ∨
              inp.groundKind = .immediateEmployeeM24_II)
    (hdates : isValidOrderedDatePair inp.actDate inp.terminationDate = true)
    (h6     : inp.workingDaysSinceLearned ≤ 6)
    (hyear  : exceedsOneCalendarYear inp.actDate inp.terminationDate = false) :
    evalM26Forfeiture inp = Verdict.mkSat := by
  have hgt6 : ¬ inp.workingDaysSinceLearned > 6 := Nat.not_lt.mpr h6
  rcases hkind with hk | hk <;>
    simp [evalM26Forfeiture, hk, hdates, hgt6, hyear, Verdict.and, Verdict.mkSat, statusAnd]

/-- 4857 m. 26/1 yalniz ahlak ve iyiniyet hallerine (m. 24/II ve m. 25/II) uygulanir;
    m. 18 gecerli sebep veya m. 25/I-III-IV fesihlerinde hak dusurucu engel uretmez. -/
theorem m26_1_does_not_apply_to_m25_I_III_IV_or_valid_cause
    (inp : TerminationFacts)
    (hkind : inp.groundKind = .validCauseConductOrPerformance ∨
             inp.groundKind = .validCauseBusinessOperational ∨
             inp.groundKind = .immediateEmployerM25_Other) :
    evalM26Forfeiture inp = Verdict.mkSat := by
  rcases hkind with hk | hk | hk <;> simp [evalM26Forfeiture, hk]

/-- 4857 m. 26/1 artik yil takvim siniri:
    - 2023-03-01 -> 2024-03-01 (366 gunluk artik yil araligi) henuz 1 takvim yilini asmaz;
      2024-03-02 asar.
    - 2024-02-29 -> 2025-02-28 (29 Subat yil donumu) henuz 1 takvim yilini asmaz;
      2025-03-01 asar. -/
theorem m26_1_leap_year_exact_calendar_boundaries :
    exceedsOneCalendarYear ⟨2023, 3, 1⟩ ⟨2024, 3, 1⟩ = false ∧
    exceedsOneCalendarYear ⟨2023, 3, 1⟩ ⟨2024, 3, 2⟩ = true ∧
    exceedsOneCalendarYear ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ = false ∧
    exceedsOneCalendarYear ⟨2024, 2, 29⟩ ⟨2025, 3, 1⟩ = true := by
  decide

/-! #### Grup E: 7036 m. 3 zorunlu arabuluculuk, 4857 m. 20 (HMK m. 92-93) ve 4857 m. 21/6-1-3 -/

/-- 7036 m. 3/1-2: ise iade veya isci alacagi davasinda arabulucuya basvurulmadan dogrudan
    dava acilmasi daima dava sarti yoklugu (`.viol`) dogurur. -/
theorem imk7036_m3_2_missing_mediation_always_procedural_bar
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .reinstatementM20 ∨ p.claimKind = .wageOrSeveranceClaim)
    (hmed  : p.mediationApplied = false) :
    (evalReinstatementProcedure p).status = .viol := by
  rcases hkind with hk | hk <;>
    simp [evalReinstatementProcedure, h2018, hk, hmed, Verdict.mkViol]

/-- 7036 m. 3/2: isci alacagi davasinda zorunlu arabuluculuk kapisinin gecmesi icin
    basvurunun yapilmis olmasi, anlasmama son tutanaginin duzenlenmesi VE dilekceye
    eklenmesi (veya 1 haftalik kesin surede sunulmasi) birlikte zorunludur. -/
theorem imk7036_m3_2_wage_claim_requires_non_agreement_minutes_and_attachment
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .wageOrSeveranceClaim) :
    (evalReinstatementProcedure p).status = .sat ↔
      p.mediationApplied = true ∧
      p.finalMinutesNoAgreement = true ∧
      p.finalMinutesAttachedOrCured = true := by
  unfold evalReinstatementProcedure evalM3_2Minutes
  simp only [hkind, h2018, Bool.false_eq_true, ↓reduceIte]
  cases p.mediationApplied <;>
    cases p.finalMinutesNoAgreement <;>
    cases p.finalMinutesAttachedOrCured <;>
    cases p.cureNoticeLapsed <;>
    simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- 7036 m. 3/2: isci alacaginda arabulucuya basvurulsa ve belge sunulsa dahi anlasmama
    son tutanagi yoksa (`finalMinutesNoAgreement = false`), sonuc asla `.sat` olmaz,
    `"is7036_m3_2_no_final_non_agreement_minutes"` koduyla `.viol` doner. -/
theorem imk7036_m3_2_wage_claim_without_non_agreement_minutes_viol
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .wageOrSeveranceClaim)
    (hmed  : p.mediationApplied = true)
    (hno   : p.finalMinutesNoAgreement = false) :
    evalReinstatementProcedure p = Verdict.mkViol "is7036_m3_2_no_final_non_agreement_minutes" := by
  simp [evalReinstatementProcedure, evalM3_2Minutes, h2018, hkind, hmed, hno]

/-- 7036 m. 3/2: tutanak duzenlenmis fakat eklenmemisse, bir haftalik kesin sure dolmadan
    dava sarti eksikligi nedeniyle ihlal sonucu verilmez. -/
theorem imk7036_m3_2_wage_claim_cure_pending_undetermined
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .wageOrSeveranceClaim)
    (hmed  : p.mediationApplied = true)
    (hmin  : p.finalMinutesNoAgreement = true)
    (hatt  : p.finalMinutesAttachedOrCured = false)
    (hlap  : p.cureNoticeLapsed = false) :
    (evalReinstatementProcedure p).status = .undet := by
  simp [evalReinstatementProcedure, evalM3_2Minutes, h2018, hkind, hmed, hmin, hatt, hlap,
    Verdict.mkUndet]

/-- 7036 m. 3/2: ihtarli kesin sure tutanak sunulmadan dolmussa sonuc ihlaldir. -/
theorem imk7036_m3_2_wage_claim_cure_lapsed_viol
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .wageOrSeveranceClaim)
    (hmed  : p.mediationApplied = true)
    (hmin  : p.finalMinutesNoAgreement = true)
    (hatt  : p.finalMinutesAttachedOrCured = false)
    (hlap  : p.cureNoticeLapsed = true) :
    (evalReinstatementProcedure p).status = .viol := by
  simp [evalReinstatementProcedure, evalM3_2Minutes, h2018, hkind, hmed, hmin, hatt, hlap,
    Verdict.mkViol]

/-- 7036 m. 3/3: is kazasi veya meslek hastaligindan kaynaklanan maddi ve manevi tazminat
    ile bunlarla ilgili tespit, itiraz ve rucu davalarinda zorunlu arabuluculuk uygulanmaz. -/
theorem imk7036_m3_3_work_accident_exempt_from_mandatory_mediation
    (p : ReinstatementProcedureFacts)
    (hkind : p.claimKind = .workAccidentOrDiseaseM3_3) :
    (evalReinstatementProcedure p).status = .sat := by
  simp [evalReinstatementProcedure, hkind, Verdict.mkSat]

/-- 4857 m. 20/1 + HMK m. 92-93: arabuluculuk son tutanagindan itibaren 2 haftalik
    (hafta sonu ve 2429 tatillerine uzatilmis) kesin son gun asildiginda ise iade davasi
    daima sure yonunden engellenir (`.viol`). -/
theorem is4857_m20_1_lawsuit_after_rolled_two_week_deadline_always_barred
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind  : p.claimKind = .reinstatementM20)
    (hvalid : isValidDate p.finalMinutesDate = true ∧ isValidDate p.lawsuitFilingDate = true)
    (hlate  : dateLt (m20LawsuitDeadline p.finalMinutesDate) p.lawsuitFilingDate = true)
    (hEve : dateLe p.lawsuitFilingDate
      (latestReadingBusinessDay (addDays p.finalMinutesDate 14)) = false) :
    (evalReinstatementProcedure p).status = .viol := by
  have hnotLe : dateLe p.lawsuitFilingDate (m20LawsuitDeadline p.finalMinutesDate) = false := by
    unfold dateLe dateLt at *
    simp only [decide_eq_true_eq] at hlate
    simp only [decide_eq_false_iff_not]
    omega
  unfold evalReinstatementProcedure evalM3_2Minutes
  simp only [h2018, hkind, hvalid.1, hvalid.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases p.mediationApplied
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotLe, hEve, Verdict.and, Verdict.mkViol]
    cases timelyM20MediationApplication p <;>
      cases p.finalMinutesNoAgreement <;> cases p.finalMinutesAttachedOrCured <;>
      cases p.cureNoticeLapsed <;>
      cases dateLe p.finalMinutesDate p.lawsuitFilingDate <;>
      simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 4857 m. 20/1 tarih siralamasi kapisi: gecerli takvim tarihlerinde son tutanak tarihinden
    once acilan ise iade davasi (`lawsuitFilingDate < finalMinutesDate`) daima `.viol` doner. -/
theorem is4857_m20_1_lawsuit_before_final_minutes_always_viol
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind  : p.claimKind = .reinstatementM20)
    (hvalid : isValidDate p.finalMinutesDate = true ∧ isValidDate p.lawsuitFilingDate = true)
    (hinv   : dateLt p.lawsuitFilingDate p.finalMinutesDate = true) :
    (evalReinstatementProcedure p).status = .viol := by
  have hnotLe : dateLe p.finalMinutesDate p.lawsuitFilingDate = false := by
    unfold dateLe dateLt at *
    simp only [decide_eq_true_eq] at hinv
    simp only [decide_eq_false_iff_not]
    omega
  unfold evalReinstatementProcedure evalM3_2Minutes
  simp only [h2018, hkind, hvalid.1, hvalid.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases p.mediationApplied
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnotLe, Bool.not_false,
               Verdict.and, Verdict.mkViol]
    cases timelyM20MediationApplication p <;>
      cases p.finalMinutesNoAgreement <;> cases p.finalMinutesAttachedOrCured <;>
      cases p.cureNoticeLapsed <;>
      simp [Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 4857 m. 20/1 takvim gecerliligi kapisi: son tutanak veya dava acilis tarihi gecersiz bir
    takvim tarihi ise ise iade usul kapisi asla `.sat` uretmez. -/
theorem is4857_m20_1_invalid_calendar_dates_never_sat
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind : p.claimKind = .reinstatementM20)
    (hbad  : (isValidDate p.finalMinutesDate && isValidDate p.lawsuitFilingDate) = false) :
    (evalReinstatementProcedure p).status ≠ .sat := by
  unfold evalReinstatementProcedure evalM3_2Minutes
  simp only [h2018, hkind, hbad, Bool.not_false, ↓reduceIte]
  cases p.mediationApplied
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.and, Verdict.mkUndet]
    cases timelyM20MediationApplication p <;>
      cases p.finalMinutesNoAgreement <;> cases p.finalMinutesAttachedOrCured <;>
      cases p.cureNoticeLapsed <;>
      simp [Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 4857 m. 20/1 c. 5: 1 aylik basvuru suresi kacirildiginda, kesinlesen usulden ret kararinin
    resen tebligi gerceklesmeden (`finalDismissalOfficiallyServed = false`) 2 haftalik ek
    arabuluculuk yolu acilmaz; sonuc daima `.viol` doner. -/
theorem is4857_m20_1_reapplication_requires_official_service_of_final_dismissal
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind   : p.claimKind = .reinstatementM20)
    (hno1m   : p.appliedWithinOneMonthOfNotice = false)
    (hunserv : p.finalDismissalOfficiallyServed = false) :
    (evalReinstatementProcedure p).status = .viol := by
  have htimely : timelyM20MediationApplication p = false := by
    simp [timelyM20MediationApplication, hno1m, hunserv]
  unfold evalReinstatementProcedure evalM3_2Minutes
  simp only [hkind, h2018, Bool.false_eq_true, ↓reduceIte]
  cases p.mediationApplied
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htimely, Verdict.and, Verdict.mkViol]
    cases p.finalMinutesNoAgreement <;> cases p.finalMinutesAttachedOrCured <;>
      cases p.cureNoticeLapsed <;>
      cases (isValidDate p.finalMinutesDate && isValidDate p.lawsuitFilingDate) <;>
      cases dateLe p.finalMinutesDate p.lawsuitFilingDate <;>
      cases dateLe p.lawsuitFilingDate (m20LawsuitDeadline p.finalMinutesDate) <;>
      cases dateLe p.lawsuitFilingDate
        (latestReadingBusinessDay (addDays p.finalMinutesDate 14)) <;>
      simp [Verdict.mkSat, Verdict.mkUndet, Verdict.mkHalfDayEveUndet, statusAnd]

/-- 4857 m. 20/1 c. 5: 1 aylik sure gecmis olsa dahi, kesinlesen usulden ret kararinin
    resen tebliginden itibaren 2 hafta icinde arabulucuya basvurulup anlasmama son tutanagi,
    gecerli/sirali tarihler ve tatil-uzamali 2 haftalik dava suresi saglanirsa usul kapisi gecer (`.sat`). -/
theorem is4857_m20_1_reapplication_within_two_weeks_of_official_service_passes
    (p : ReinstatementProcedureFacts)
    (h2018 : isBefore7036M3 p.lawsuitFilingDate = false)
    (hkind  : p.claimKind = .reinstatementM20)
    (hmed   : p.mediationApplied = true)
    (hserv  : p.finalDismissalOfficiallyServed = true)
    (h2w    : p.withinTwoWeeksOfFinalDismissalService = true)
    (hnoAgr : p.finalMinutesNoAgreement = true)
    (hatt   : p.finalMinutesAttachedOrCured = true)
    (hdates : isValidOrderedDatePair p.finalMinutesDate p.lawsuitFilingDate = true)
    (hfile  : dateLe p.lawsuitFilingDate (m20LawsuitDeadline p.finalMinutesDate) = true) :
    (evalReinstatementProcedure p).status = .sat := by
  have htimely : timelyM20MediationApplication p = true := by
    simp [timelyM20MediationApplication, hserv, h2w]
  unfold isValidOrderedDatePair at hdates
  simp only [Bool.and_eq_true] at hdates
  simp [evalReinstatementProcedure, evalM3_2Minutes, h2018, hkind, hmed, htimely, hnoAgr, hatt,
        hdates.1.1, hdates.1.2, hdates.2, hfile, Verdict.and, Verdict.mkSat, statusAnd]

/-- 4857 m. 20/1 + HMK m. 92-93 tatil uzamasi dogrulanmis sinirlar:
    1. 2026-04-09 son tutanak -> +14 gun = 23 Nisan resmi tatil -> son gun 2026-04-24 (15. gun, `.sat`);
       2026-04-25 `.viol`.
    2. 2026-03-06 son tutanak -> +14 gun = 20-22 Mart Ramazan Bayrami ->
       son gun 2026-03-23 (17. gun, `.sat`); 2026-03-24 `.viol`. -/
theorem is4857_m20_1_holiday_rollover_verified_boundaries :
    m20LawsuitDeadline ⟨2026, 4, 9⟩ = ⟨2026, 4, 24⟩ ∧
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 4, 9⟩
      lawsuitFilingDate := ⟨2026, 4, 24⟩
    }).status = .sat ∧
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 4, 9⟩
      lawsuitFilingDate := ⟨2026, 4, 25⟩
    }).status = .viol ∧
    m20LawsuitDeadline ⟨2026, 3, 6⟩ = ⟨2026, 3, 23⟩ ∧
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 3, 6⟩
      lawsuitFilingDate := ⟨2026, 3, 23⟩
    }).status = .sat ∧
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 3, 6⟩
      lawsuitFilingDate := ⟨2026, 3, 24⟩
    }).status = .viol := by
  decide

/-- 4857 m. 21/6: kesinlesen ise iade kararinin tebliginden itibaren 10 is gunu icinde
    basvuru kosulunun esigi tamdir. -/
theorem is4857_m21_6_return_application_ten_working_day_threshold (applied : Bool) (d : Nat) :
    (evalM21WorkerReturnApplication applied d).status = .sat ↔ applied = true ∧ d ≤ 10 := by
  unfold evalM21WorkerReturnApplication
  cases applied <;> by_cases h : d ≤ 10 <;> simp [h, Verdict.mkSat, Verdict.mkViol]

/-- 4857 m. 21/6 (1. sonuc): isci basvurmaz veya 10 is gununu asarsa fesih gecerli sayilir
    (`terminationDeemedValidM21_6`); isveren ise baslatmama tazminatiyla sorumlu tutulmaz. -/
theorem is4857_m21_6_missed_or_late_application_deems_termination_valid
    (f : M21PostJudgmentFacts)
    (h : f.workerAppliedForRehire = false ∨ f.workingDaysAfterFinalJudgmentNotice > 10) :
    evalM21PostJudgment f = .terminationDeemedValidM21_6 := by
  unfold evalM21PostJudgment
  rcases h with hno | hlate
  · simp [hno]
  · simp [hlate]

/-- 4857 m. 21/6 + m. 21/1 + m. 21/3 (2. sonuc): isci 10 is gunu icinde basvurur ve isveren
    1 ay icinde ise baslatirsa ise iade gerceklesir ve kararin kesinlesmesine kadar en cok
    4 aya kadar bosta gecen sure ucreti ile diger haklar (m. 21/3) bu dalda da dogar. -/
theorem is4857_m21_1_timely_application_and_rehire_reinstated
    (f : M21PostJudgmentFacts)
    (happ : f.workerAppliedForRehire = true)
    (h10  : f.workingDaysAfterFinalJudgmentNotice ≤ 10)
    (hreh : f.employerReinstatedWithinOneMonth = true) :
    evalM21PostJudgment f = .reinstatedWithinOneMonthM21_1_3 4 := by
  have hgt : ¬ f.workingDaysAfterFinalJudgmentNotice > 10 := Nat.not_lt.mpr h10
  simp [evalM21PostJudgment, happ, hgt, hreh]

/-- 4857 m. 21/3 ortak sonucu: suresinde basvuran isci ister ise baslatilsin ister baslatilmasin,
    her iki sonuc dalinda da en cok 4 aya kadar bosta gecen sure ucreti ve diger haklar dogar. -/
theorem is4857_m21_3_both_timely_outcomes_grant_four_month_idle_pay_cap
    (f : M21PostJudgmentFacts)
    (happ : f.workerAppliedForRehire = true)
    (h10  : f.workingDaysAfterFinalJudgmentNotice ≤ 10) :
    (evalM21PostJudgment f).idlePayCapMonths = 4 := by
  have hgt : ¬ f.workingDaysAfterFinalJudgmentNotice > 10 := Nat.not_lt.mpr h10
  cases hreh : f.employerReinstatedWithinOneMonth <;>
    simp [evalM21PostJudgment, M21LegalConsequence.idlePayCapMonths, happ, hgt, hreh]

/-- 4857 m. 21/6 + m. 21/1 + m. 21/3 (3. sonuc): isci 10 is gunu icinde basvurur fakat isveren
    1 ay icinde ise baslatmazsa 4..8 ay ise baslatmama tazminati ve en cok 4 ay bosta gecen
    sure hakki dogar. -/
theorem is4857_m21_1_3_timely_application_and_refusal_triggers_4_to_8_compensation
    (f : M21PostJudgmentFacts)
    (happ : f.workerAppliedForRehire = true)
    (h10  : f.workingDaysAfterFinalJudgmentNotice ≤ 10)
    (hnor : f.employerReinstatedWithinOneMonth = false) :
    evalM21PostJudgment f = .nonReinstatementCompensationM21_1_3 4 8 4 := by
  have hgt : ¬ f.workingDaysAfterFinalJudgmentNotice > 10 := Nat.not_lt.mpr h10
  simp [evalM21PostJudgment, happ, hgt, hnor]

/-! #### Grup F: Acik doku (open texture) ve son care (`ultimaRatio`) korunum teoremleri -/

/-- Tum kesin usul kapilari (m. 19/1, m. 19/2) ve yasak neden denetimi (m. 18/3) gectiginde,
    gecerli sebep yargisal takdiri `.unknown` ise sonuc asla `.sat` veya `.viol` olmaz,
    `some .undet` kalir. -/
theorem open_texture_preserved_valid_cause_when_hard_gates_pass
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational)
    (hwrit  : inp.writtenNotice = true)
    (hclear : inp.reasonClearAndPrecise = true)
    (hdef   : inp.groundKind = .validCauseConductOrPerformance → inp.defenseTaken = true)
    (hproh  : inp.prohibitedM18_3 = none)
    (hunk   : inp.substantiveCause = .unknown)
    (hult   : inp.ultimaRatioSatisfied ≠ .no) :
    (evaluateTermination r inp).status? = some .undet := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  rcases hkind with hk | hk
  · have hdt : inp.defenseTaken = true := hdef hk
    unfold evaluateTermination JobSecurityEvalResult.status? JobSecurityEvalResult.verdict?
      evalM19Procedure evalM26Forfeiture evalValidCauseSubstantive
    simp only [hk, happ, hscope, hwrit, hclear, hdt, hproh, hunk,
               Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte,
               Option.map_some, Option.some.injEq, Verdict.and, Verdict.mkSat, Verdict.mkUndet]
    cases r.ultimaRatioRequired <;> cases hu : inp.ultimaRatioSatisfied
    · simp [statusAnd]
    · exact absurd hu hult
    · simp [statusAnd]
    · simp [statusAnd]
    · exact absurd hu hult
    · simp [statusAnd]
  · unfold evaluateTermination JobSecurityEvalResult.status? JobSecurityEvalResult.verdict?
      evalM19Procedure evalM26Forfeiture evalValidCauseSubstantive
    simp only [hk, happ, hscope, hwrit, hclear, hproh, hunk,
               Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte,
               Option.map_some, Option.some.injEq, Verdict.and, Verdict.mkSat, Verdict.mkUndet]
    cases r.ultimaRatioRequired <;> cases hu : inp.ultimaRatioSatisfied
    · simp [statusAnd]
    · exact absurd hu hult
    · simp [statusAnd]
    · simp [statusAnd]
    · exact absurd hu hult
    · simp [statusAnd]

/-- Son care (ultima ratio) acik doku korunumu: `r.ultimaRatioRequired = true` ve
    `ultimaRatioSatisfied = .unknown` iken, `substantiveCause = .yes` ve tum kesin usul
    kapilari gecmis olsa dahi sonuc daima `some .undet` kalir (asla `.sat` veya `.viol` olmaz). -/
theorem open_texture_preserved_ultima_ratio_when_hard_gates_pass
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational)
    (hwrit  : inp.writtenNotice = true)
    (hclear : inp.reasonClearAndPrecise = true)
    (hdef   : inp.groundKind = .validCauseConductOrPerformance → inp.defenseTaken = true)
    (hproh  : inp.prohibitedM18_3 = none)
    (hcause : inp.substantiveCause = .yes)
    (hr4    : r.ultimaRatioRequired = true)
    (hult   : inp.ultimaRatioSatisfied = .unknown) :
    (evaluateTermination r inp).status? = some .undet := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  rcases hkind with hk | hk
  · have hdt : inp.defenseTaken = true := hdef hk
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          evalM19Procedure, evalM26Forfeiture, evalValidCauseSubstantive,
          hk, happ, hscope, hwrit, hclear, hdt, hproh, hcause, hr4, hult,
          Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          evalM19Procedure, evalM26Forfeiture, evalValidCauseSubstantive,
          hk, happ, hscope, hwrit, hclear, hproh, hcause, hr4, hult,
          Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- Son care degerlendirmesi `.unknown` iken `r.ultimaRatioRequired = true` altinda is guvencesi
    kapsamindaki olagan fesih hicbir kosulda sessizce `some .sat` uretmez. -/
theorem ultima_ratio_unknown_never_silently_coerces_to_sat
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational)
    (hr4    : r.ultimaRatioRequired = true)
    (hult   : inp.ultimaRatioSatisfied = .unknown) :
    (evaluateTermination r inp).status? ≠ some .sat := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  have hsub : (evalValidCauseSubstantive r inp).status ≠ .sat := by
    unfold evalValidCauseSubstantive
    simp only [hr4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hult, Verdict.and, Verdict.mkUndet]
    cases inp.prohibitedM18_3 <;> cases inp.substantiveCause <;>
      simp [Verdict.mkSat, Verdict.mkViol, statusAnd]
  rcases hkind with hk | hk <;>
    (simp only [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
                hk, happ, Option.map_some, ne_eq, Option.some.injEq, Verdict.and]
     cases ha : (evalM19Procedure r inp).status <;>
       cases hb : (evalM26Forfeiture inp).status <;>
       cases hc : (evalValidCauseSubstantive r inp).status <;>
       simp_all [statusAnd])

/-- Kanonik okumalarda m. 26/1 takvim-kesin sure kapisi gectiginde ve yasak neden olmadiginda,
    m. 25/II hakli neden yargisal takdiri `.unknown` ise sonuc `some .undet` kalir. -/
theorem open_texture_preserved_m25II_when_hard_gates_pass
    (r : LaborReading) (inp : TerminationFacts)
    (hadm  : isAdmissibleReading r = true)
    (hkind : inp.groundKind = .immediateEmployerM25_II)
    (h6    : inp.workingDaysSinceLearned ≤ 6)
    (hdates : isValidOrderedDatePair inp.actDate inp.terminationDate = true)
    (hyear  : exceedsOneCalendarYear inp.actDate inp.terminationDate = false ∨
              inp.workerGainedMaterialBenefit = true)
    (hproh  : inp.prohibitedM18_3 = none)
    (hunk   : inp.substantiveCause = .unknown) :
    (evaluateTermination r inp).status? = some .undet := by
  have hr2 : r.defenseRequiredIn25II = false := by
    rcases r with ⟨r1, r2, r3, r4⟩
    cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> simp [isAdmissibleReading] at hadm ⊢
  have hr3 : r.writtenFormRequiredIn25II = false := by
    rcases r with ⟨r1, r2, r3, r4⟩
    cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> simp [isAdmissibleReading] at hadm ⊢
  have hm19 : (evalM19Procedure r inp).status = .sat ∨
      (evalM19Procedure r inp).status = .undet := by
    unfold evalM19Procedure evalM109WrittenNotice
    cases hsc : inJobSecurityScope r inp.scope <;>
      cases hw : (m109WrittenNoticeInForce inp.terminationDate && !inp.writtenNotice) <;>
      simp [hkind, hr2, hr3, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  have hm26 : (evalM26Forfeiture inp).status = .sat := by
    have hgt6 : ¬ inp.workingDaysSinceLearned > 6 := Nat.not_lt.mpr h6
    rcases hyear with hy | hmb
    · simp [evalM26Forfeiture, hkind, hdates, hgt6, hy, Verdict.and, Verdict.mkSat, statusAnd]
    · simp [evalM26Forfeiture, hkind, hdates, hgt6, hmb, Verdict.and, Verdict.mkSat, statusAnd]
  have hsub : (evalImmediateSubstantive r inp).status = .undet := by
    unfold evalImmediateSubstantive
    cases inJobSecurityScope r inp.scope <;>
      simp [hkind, hproh, hunk, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  rcases hm19 with hm19 | hm19 <;>
    simp [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
          hkind, Verdict.and, hm19, hm26, hsub, statusAnd]

/-- Is guvencesi kapsamindaki gecerli sebep feshinde `substantiveCause = .unknown` iken
    sonuc hicbir okumada ve hicbir olgu kombinasyonunda sessizce `some .sat` uretmez. -/
theorem open_texture_never_silently_coerces_to_sat
    (r : LaborReading) (inp : TerminationFacts)
    (hscope : inJobSecurityScope r inp.scope = true)
    (hkind  : inp.groundKind = .validCauseConductOrPerformance ∨
              inp.groundKind = .validCauseBusinessOperational)
    (hunk   : inp.substantiveCause = .unknown) :
    (evaluateTermination r inp).status? ≠ some .sat := by
  have happ : jobSecurityApplicability r inp.scope = .applicable :=
    jobSecurityApplicability_eq_applicable_of_inScope r inp.scope hscope
  have hsub : (evalValidCauseSubstantive r inp).status ≠ .sat := by
    unfold evalValidCauseSubstantive
    simp only [hunk, Verdict.and, Verdict.mkUndet]
    cases inp.prohibitedM18_3 <;> cases r.ultimaRatioRequired <;> cases inp.ultimaRatioSatisfied <;>
      simp [Verdict.mkSat, Verdict.mkViol, statusAnd]
  rcases hkind with hk | hk <;>
    (simp only [evaluateTermination, JobSecurityEvalResult.status?, JobSecurityEvalResult.verdict?,
                hk, happ, Option.map_some, ne_eq, Option.some.injEq, Verdict.and]
     cases ha : (evalM19Procedure r inp).status <;>
       cases hb : (evalM26Forfeiture inp).status <;>
       cases hc : (evalValidCauseSubstantive r inp).status <;>
       simp_all [statusAnd])

/-- 7036 m. 3 yururlugunden (01.01.2018) once acilan davada arabuluculuk dava sarti
    aranmaz; sonuc bu kurala gore `.viol` olamaz. -/
theorem imk7036_m3_not_applied_before_2018 :
    (evalReinstatementProcedure
      { mediationApplied := false, finalMinutesDate := ⟨2017, 11, 1⟩,
        lawsuitFilingDate := ⟨2017, 11, 10⟩ }).status = .undet := by
  decide

/-! #### Grup G: 4 okuma koordinati icin taban-adli duyarlilik taniklari -/

theorem sensitivity_R1_groupAggregation :
    (evaluateTermination ⟨false, false, false, true⟩ w_R1_facts).outcome =
      .outsideJobSecurityScope (.inapplicablePrereq "is4857_m18_1_headcount_lt_30") ∧
    (evaluateTermination ⟨true,  false, false, true⟩ w_R1_facts).status? = some .viol := by
  decide

theorem sensitivity_R2_defenseRequiredIn25II :
    (evaluateTermination ⟨false, false, false, true⟩ w_R2_facts).status? = some .sat ∧
    (evaluateTermination ⟨false, true,  false, true⟩ w_R2_facts).status? = some .viol := by
  decide

theorem sensitivity_R3_writtenFormRequiredIn25II :
    (evaluateTermination ⟨false, false, false, true⟩ w_R3_facts).status? = some .sat ∧
    (evaluateTermination ⟨false, false, true,  true⟩ w_R3_facts).status? = some .viol := by
  decide

/-- m. 109 degisikliginden once (23.07.2025) yazisiz m. 25/II feshi usul kapisindan gecer;
    24.07.2025'ten itibaren sonuc belirsizdir. -/
theorem m109_written_notice_boundary_20250724 :
    (evalM19Procedure r_statutory
      { w_R3_facts with terminationDate := ⟨2025, 7, 23⟩ }).status = .sat ∧
    (evalM19Procedure r_statutory
      { w_R3_facts with terminationDate := ⟨2025, 7, 24⟩ }).status = .undet := by
  decide

/-- 24.07.2025 sonrasi yazisiz m. 25/II feshi kanonik okumada ne gecerli ne gecersiz sayilir;
    m. 19/1 yazili sekli arayan karsi-okumada gecersizdir. -/
theorem m109_oral_25II_after_amendment_is_open :
    (evaluateTermination r_statutory
      { w_R3_facts with actDate := ⟨2025, 8, 1⟩, terminationDate := ⟨2025, 8, 10⟩ }).status?
        = some .undet ∧
    (evaluateTermination ⟨false, false, true, true⟩
      { w_R3_facts with actDate := ⟨2025, 8, 1⟩, terminationDate := ⟨2025, 8, 10⟩ }).status?
        = some .viol := by
  decide

/-- 24.07.2025'ten itibaren yazisiz derhal fesih (isveren veya isci), isci sayisi, kidem,
    sozlesme turu ve okuma ne olursa olsun usul kapisindan `.sat` ile gecmez. -/
theorem m109_unwritten_immediate_never_sat (r : LaborReading) (inp : TerminationFacts)
    (hk : inp.groundKind = .immediateEmployerM25_II ∨ inp.groundKind = .immediateEmployerM25_Other ∨
          inp.groundKind = .immediateEmployeeM24_II)
    (hm : m109WrittenNoticeInForce inp.terminationDate = true)
    (hw : inp.writtenNotice = false) :
    (evalM19Procedure r inp).status ≠ .sat := by
  unfold evalM19Procedure evalM109WrittenNotice
  rcases hk with hk | hk | hk <;> simp only [hk, hm, hw] <;> (repeat' split) <;>
    simp_all [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- 29 ve 30 isci: is guvencesi esigi m. 109 sonucunu degistirmez. -/
theorem m109_headcount_29_30_same_procedure_status :
    let mk (n : Nat) : TerminationFacts :=
      { scope := { workplaceHeadcount := n, tenureMonthsCurrentWorkplace := 24 }
        groundKind := .immediateEmployerM25_II
        writtenNotice := false
        actDate := ⟨2025, 9, 1⟩
        terminationDate := ⟨2025, 9, 2⟩ }
    inJobSecurityScope r_statutory (mk 29).scope = false ∧
      inJobSecurityScope r_statutory (mk 30).scope = true ∧
      (evalM19Procedure r_statutory (mk 29)).status = .undet ∧
      (evalM19Procedure r_statutory (mk 30)).status = .undet := by
  decide

/-- m. 25/II feshinde yazili sekil arayan okuma sonucu degistirir, fakat kabul edilen
    okumalardan degildir. -/
theorem m19_1_written_form_in_25II_is_counter_reading :
    isAdmissibleReading ⟨false, false, true, true⟩ = false ∧
    isAdmissibleReading r_statutory = true ∧
    (evaluateTermination r_statutory w_R3_facts).status? ≠
      (evaluateTermination ⟨false, false, true, true⟩ w_R3_facts).status? := by
  decide

theorem sensitivity_R4_ultimaRatioRequired :
    (evaluateTermination ⟨false, false, false, false⟩ w_R4_facts).status? = some .sat ∧
    (evaluateTermination ⟨false, false, false, true⟩  w_R4_facts).status? = some .viol := by
  decide

/-! ### Derleme-zamani `example` pozitif ikizleri ve sinir denetimleri (teorem sayimina katilmaz) -/

/-- Varsayilan `ultimaRatioSatisfied := .unknown` korumasi: usul ve soyut gecerli neden
    `.yes` olsa dahi son care alani bos birakildiginda sonuc `some .undet` kalir. -/
example :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .validCauseBusinessOperational
      writtenNotice := true
      reasonClearAndPrecise := true
      substantiveCause := .yes
    }).status? = some .undet := by
  decide

/-- Pozitif ikiz (NC22): m. 25/II'de ogrenmeden 7 is gunu sonra yapilan fesih, isci maddi
    cikar saglamis olsa dahi `some .viol` doner (asla `some .sat` degildir). -/
example :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .immediateEmployerM25_II
      workingDaysSinceLearned := 7
      actDate := ⟨2024, 1, 10⟩
      terminationDate := ⟨2025, 3, 1⟩
      workerGainedMaterialBenefit := true
      substantiveCause := .yes
    }).status? = some .viol := by
  decide

/-- Pozitif ikiz (NC23): is guvencesi kapsamindaki usulune uygun fesihte esasa iliskin
    gecerli neden `.unknown` iken sonuc `some .undet` doner (asla `some .sat` degildir). -/
example :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .validCauseConductOrPerformance
      writtenNotice := true
      reasonClearAndPrecise := true
      defenseTaken := true
      substantiveCause := .unknown
      ultimaRatioSatisfied := .yes
    }).status? = some .undet := by
  decide

/-- m. 26/1 maddi cikar istisnasi: 6 is gunu icinde kalindiginda 1 takvim yilini asan fiil
    `some .sat` olur. -/
example :
    (evaluateTermination r_statutory {
      scope := baseProtectedScope
      groundKind := .immediateEmployerM25_II
      workingDaysSinceLearned := 6
      actDate := ⟨2023, 1, 10⟩
      terminationDate := ⟨2025, 3, 1⟩
      workerGainedMaterialBenefit := true
      substantiveCause := .yes
    }).status? = some .sat := by
  decide

/-- m. 21/1-3 tazminat sinir ornekleri: 4..8 ay tazminat ve en cok 4 ay bosta gecen sure. -/
example :
    isValidM21CompensationBounds 4 4 = true ∧
    isValidM21CompensationBounds 8 4 = true ∧
    isValidM21CompensationBounds 3 4 = false ∧
    isValidM21CompensationBounds 9 4 = false ∧
    isValidM21CompensationBounds 6 5 = false := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 10, 14⟩
      lawsuitFilingDate := ⟨2026, 10, 30⟩ }).status = .undet ∧
    (evalReinstatementProcedure {
      mediationApplied := true
      finalMinutesDate := ⟨2026, 10, 14⟩
      lawsuitFilingDate := ⟨2026, 11, 2⟩ }).status = .viol := by
  decide

end TrLaw.Reasoning.LaborTerminationDefeasible

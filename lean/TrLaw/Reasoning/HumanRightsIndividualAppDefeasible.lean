/-
  TrLaw/Reasoning/HumanRightsIndividualAppDefeasible.lean
  2709 sayili Turkiye Cumhuriyeti Anayasasi (AY m. 13, m. 15, m. 90/5, m. 148/3-4),
  6216 sayili Anayasa Mahkemesinin Kurulusu ve Yargilama Usulleri Hakkinda Kanun
  (m. 45-51, Gecici m. 1/8) ve AYM Ictuzugu (m. 66, m. 73/4), Avrupa Insan Haklari
  Sozlesmesi (AIHS m. 2/2, m. 10/2, m. 15/2, m. 35, m. 37, m. 39, m. 46 ve 15 No.lu
  Protokol), BM Medeni ve Siyasi Haklara Iliskin Uluslararasi Sozlesme (MSHS/ICCPR
  m. 4/2, m. 11, m. 16, m. 18, m. 19/1-3, m. 40, Ihtiyari Protokol m. 5, HRC GC No.
  29, 33, 34), 7226 sayili Kanun Gecici m. 1 (2020 salgin sure durmasi) ve Turk
  hukukundaki AIHM ihlali kaynakli yargilamanin yenilenmesi kopruleri
  (5271 CMK m. 311/1-f, m. 311/2, Gecici m. 2, m. 331/4; 2577 IYUK m. 53/1-i,
  m. 53/3, m. 8/3, m. 61; 6100 HMK m. 375/1-i, m. 377/1-e, AYM E.2022/7 K.2022/79,
  m. 104, m. 443/2) uzerinde bozulabilir (defeasible) insan haklari ve bireysel
  basvuru modeli (Lean 4, sifir acik kanit, sifir Mathlib, yalniz standart cekirdek
  aksiyomlari).

  Dort birlikte calisir alt sistem:
    1. Askidan muaf cekirdek haklarin belge-bazli haritasi (`AY m. 15/2`,
       `AIHS m. 15/2`, `ICCPR m. 4/2`, `UN HRC GC No. 29 & 34`: uc belge ortak
       kesisimi ile belge-ozgul askidan muaf haklarin ve `AY m. 15/2` / `AIHS m. 2/2`
       hukuka uygun istisnalarinin acik ayrimi).
    2. Sozlesme organlarinin baglayiciligi ve ic hukuk etkisi (`AY m. 90/5`, `AIHS m. 46`,
       `AIHS m. 39` dostane cozum, `AIHS m. 37/1-c` tek tarafli deklarasyon,
       `OP-ICCPR m. 5`, `ICCPR m. 40`).
    3. AIHM kabul edilebilirlik denetimi (`AIHS m. 35`, `15 No.lu Protokol` 2022-02-01
       kesinlesme kesimi, teblig/ogrenme saati, `m. 35/2-b` yeni bilgi istisnasi,
       `m. 35/3-a` bagdasmazlik, 2020 salgin durma penceresi).
    4. AYM bireysel basvuru denetimi (`AY m. 148/3-4`, `6216 m. 45-51`, `Gecici m. 1/8`
       2012-09-23 zaman bakimindan yetki, `m. 47/6` & Ictuzuk `m. 66` 15 gunluk eksiklik
       tamamlama, `m. 49/5` & Ictuzuk `m. 73/4` tedbir yenilemesi, `m. 51` kotuye kullanma)
       ve AIHM karari sonrasi Turk yargilamanin yenilenmesi kopruleri (`CMK`, `IYUK`, `HMK`).
-/

import TrLaw.Reasoning.Verdict
import TrLaw.Temporal
import TrLaw.TextReader
import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100

namespace TrLaw.Reasoning.HumanRightsIndividualAppDefeasible

open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Reasoning.Verdict

/-- Takvim tarihi gecerliligi (`d.year ≥ 1` sartiyla `TextReader.isValidCalendarDate` saricisi).
    `0000-01-01` ve `2026-02-30` gibi gecersiz tarihleri kesin olarak reddeder. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  d.year >= 1 && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- `Tatiller2429.daysBeforeYear` 1970-01-01 referansina dayandigi icin hafta sonu ve
    2429 is gunu uzamasi yalniz `year >= 1970` tarihleri icin guvenle hesaplanabilir. -/
def supportsBusinessDayCalendar (d : SimpleDate) : Bool :=
  d.year >= 1970

/-- 7226 sayili Kanun Gecici m. 1 ve 2480 sayili CB Karari uyarinca 2020 salgin
    donemi kanuni sure durma penceresi (`2020-03-13` - `2020-06-15`, dahil). -/
def trPandemic2020Start : SimpleDate := ⟨2020, 3, 13⟩
def trPandemic2020End   : SimpleDate := ⟨2020, 6, 15⟩

/-- AIHM 16 Mart 2020 ve 9 Nisan 2020 Baskanlik kararlari uyarinca 2020 salgin
    donemi 3 aylik istisnai sure uzatma penceresi (`2020-03-16` - `2020-06-15`, dahil). -/
def ecthrPandemic2020Start : SimpleDate := ⟨2020, 3, 16⟩
def ecthrPandemic2020End   : SimpleDate := ⟨2020, 6, 15⟩

/-- Bir tarihin kapali `[wStart, wEnd]` penceresi icinde olup olmadigini denetler. -/
def dateInInterval (d wStart wEnd : SimpleDate) : Bool :=
  dateLe wStart d && dateLe d wEnd

/-- Iki kapali tarih araliginin (`[aStart, aEnd]` ile `[bStart, bEnd]`) kesismesini denetler. -/
def dateIntervalsOverlap (aStart aEnd bStart bEnd : SimpleDate) : Bool :=
  dateLe aStart bEnd && dateLe bStart aEnd

/-- Verilen sure araligi 2020 Turkiye kanuni sure durma penceresiyle (`7226 Gecici m. 1`)
    ortusuyor mu? -/
def overlapsTrPandemic2020 (startDate deadlineDate : SimpleDate) : Bool :=
  dateIntervalsOverlap startDate deadlineDate trPandemic2020Start trPandemic2020End

/-- AIHM salgin donemi uygulamasi (`Hajili/Azerbaycan`, `Saakashvili/Gurcistan`):
    6 aylik surenin baslangic tarihinin (`clockStart`) veya ham bitis tarihinin
    (`deadlineDate`) `2020-03-16`..`2020-06-15` penceresine rastlamasi halinde
    istisnai uzatma devreye girer; her ikisi de pencere disindaysa uzatma uygulanmaz. -/
def inEcthrPandemic2020Window (clockStart deadlineDate : SimpleDate) : Bool :=
  dateInInterval clockStart ecthrPandemic2020Start ecthrPandemic2020End ||
  dateInInterval deadlineDate ecthrPandemic2020Start ecthrPandemic2020End

/-- Adli tatil / calismaya ara verme uzamasi (`20 Temmuz - 31 Agustos`):
    - `6100 HMK m. 104` ve `2577 IYUK m. 8/3 & m. 61`: 7 gun uzama (`7 Eylul`).
    - `5271 CMK m. 331/4`: adli tatile tabi islerde 3 gun uzama (`3 Eylul`). -/
def applyJudicialRecess (rawDeadline : SimpleDate) (septemberDay : Nat)
    (subjectToRecess : Bool := true) : SimpleDate :=
  if subjectToRecess && inJudicialRecess rawDeadline then
    ⟨rawDeadline.year, 9, septemberDay⟩
  else
    rawDeadline

/-- 2429 tatil uzamali, tarih gecerlilik denetimli, 1970-sonrasi hafta sonu korumali ve
    2020-2035 Diyanet takvimi kapsam-korumali tekil sure siniri.
    - `filingDate` veya `rawDeadline` gecersiz takvim tarihiyse (`0000-01-01`, `2026-02-30` vb.)
      daima `.undet` doner.
    - `rawDeadline.year < 1970` ise `Tatiller2429.daysBeforeYear` 1970 oncesini 0'a
      sabitlediginden sahte hafta sonu uzamasi uretmemek icin `.undet` doner.
    - `filingDate ≤ nextBusinessDay rawDeadline` ise sure korunmustur (`.sat`).
    - Asildiginda `nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035` ise
      kesin sure asimi (`.viol`) doner.
    - 2020-2035 dini tatil tablosu disinda kalindiginda bilinmeyen dini bayram uzamasi
      yok sayilarak sahte `.viol` uretilmez, `.undet` doner. -/
def evalHolidayGuardedDeadline (filingDate rawDeadline : SimpleDate)
    (expiredCode calOutCode : String) : Verdict :=
  if !(isValidSimpleDate filingDate && isValidSimpleDate rawDeadline) then
    Verdict.mkUndet (.missingFact "invalid_calendar_date")
  else if !supportsBusinessDayCalendar rawDeadline then
    Verdict.mkUndet (.missingFact "pre_1970_business_day_calendar_unsupported")
  else if dateLe filingDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe filingDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact calOutCode)

/-- 2020 salgin durma penceresi (`7226 Gecici m. 1`), 1970-sonrasi hafta sonu korumasi ve
    2429 tatil uzamasi korumali ic hukuk sure degerlendiricisi. -/
def evalTrDeadlineWithGuards (startDate filingDate effectiveRawDeadline : SimpleDate)
    (expiredCode calOutCode : String) : Verdict :=
  if !(isValidSimpleDate startDate && isValidSimpleDate filingDate && isValidSimpleDate effectiveRawDeadline) then
    Verdict.mkUndet (.missingFact "invalid_calendar_date")
  else if !supportsBusinessDayCalendar effectiveRawDeadline then
    Verdict.mkUndet (.missingFact "pre_1970_business_day_calendar_unsupported")
  else if dateLe filingDate (nextBusinessDay effectiveRawDeadline) then
    Verdict.mkSat
  else if dateLe filingDate (latestReadingBusinessDay effectiveRawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if overlapsTrPandemic2020 startDate (nextBusinessDay effectiveRawDeadline) then
    Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
  else if nextBusinessDayCalendarStatus effectiveRawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact calOutCode)

/-! ### 1. Parametrik yorum uzayi (`HrReading`, `2^4 = 16` okuma; 8 kabul edilen okuma) -/

/-- BM Insan Haklari Komitesi bireysel goruslerinin (`OP-ICCPR m. 5`, `GC No. 33`)
    ic hukuktaki agirligi uzerine doktriner okuma koordinati.
    Her iki secenek de BM HRC goruslerini asla Turk kanuni yargilamanin yenilenmesi
    sebebiyle (`CMK m. 311/1-f`, `HMK m. 375/1-i`, `IYUK m. 53/1-i`) karistirmaz. -/
inductive UnHrcViewsWeight where
  /-- Yalniz AIHS m. 46 / m. 37 / m. 39 kanuni yargilamanin yenilenmesi dogurur;
      BM HRC gorusleri ikna edici agirlik tasir, idari zorunluluk dogurmaz. -/
  | strictStatutoryOnly
  /-- BM HRC gorusleri iyi niyetli idari degerlendirme yuku dogurur; ancak yine de
      mahkeme kararlarinda kanuni yargilamanin yenilenmesi sebebi olusturmaz. -/
  | goodFaithAdministrativeConsideration
  deriving DecidableEq, Repr

/-- AY m. 148/3 ve 6216 m. 45/1 kapsaminda AYM bireysel basvuru konu alani okumasi. -/
inductive AymScopeReading where
  /-- Kanonik ortak koruma alani: `AY ∩ (AIHS + Turkiye'nin taraf oldugu ek protokoller)`. -/
  | strictEchrJointScope
  /-- Karsi-okuma: AIHS ortak koruma alani disindaki haklari da kapsama alan okuma. -/
  | expandedNonEchrCounterReading
  deriving DecidableEq, Repr

/-- 6100 HMK m. 443/2 uyarinca tahkim kararlarinda `m. 375/1-i` kanunen uygulanir;
    ancak ihtiyari tahkimde AIHM devlet sorumlulugu / isnadiyet (state attribution)
    doktrininin ic hukuk iade davasinda ayrica gozetilip gozetilmeyecegi uzerine
    doktriner ayrim (`HMK m. 443/2` pozitif hukuk kapsamindan acikca ayrilmistir). -/
inductive ArbitralStateAttributionReading where
  /-- Pozitif hukuk `6100 HMK m. 443/2`: AIHM ihlal veya dusme karari varsa tum
      ic tahkim kararlarinda `m. 375/1-i` yolu dogrudan isler. -/
  | hmkM443DirectStatutoryApplication
  /-- `HMK m. 443/2` kapsamindaki tahkim kararlarinda `m. 375/1-i` yine uygulanir;
      yalniz devlete isnat edilmeyen saf ihtiyari tahkim iddialarinda AIHM isnadiyet
      ayrimi ayrica incelenir. -/
  | distinguishVoluntaryArbitrationStateAttribution
  deriving DecidableEq, Repr

/-- Yorum koordinatlarinin adlandirilmis listesi. -/
inductive HrReadingCoordinate where
  | unHrcViewsDomesticWeight
  | aymM148_3Scope
  | arbitralStateAttribution
  | renewedMeasureAutoExpiresAfterSixMonths
  deriving DecidableEq, Repr

/-- Her yorum koordinatinin normatif oncul kokeni (`PremiseKind`).
    `AYM Ictuzugu m. 73/4` metninde yenileme sonrasi ikinci bir otomatik 6 aylik dusum
    acikca yazili olmadigindan `renewedMeasureAutoExpiresAfterSixMonths` yorumsal (`.interpretive`)
    bir koordinat olarak isaretlenir. -/
def hrCoordinatePremiseKind : HrReadingCoordinate → PremiseKind
  | .unHrcViewsDomesticWeight                => .interpretive
  | .aymM148_3Scope                          => .textual
  | .arbitralStateAttribution                => .interpretive
  | .renewedMeasureAutoExpiresAfterSixMonths => .interpretive

/-- Insan haklari ve bireysel basvuru modulu icin 4 ortogonal yorum koordinati. -/
structure HrReading where
  unHrcViewsDomesticWeight                : UnHrcViewsWeight
  aymM148_3Scope                          : AymScopeReading
  arbitralStateAttribution                : ArbitralStateAttributionReading
  /-- `AYM Ictuzugu m. 73/4`: yenilenen tedbirin yenileme tarihinden itibaren ikinci bir
      6 aylik sure sonunda kendiliginden kalkip kalkmayacagi (`true`: kiyasen 6 ayda kalkar;
      `false`: Ictuzuk metninde yazili olmadigindan esas/dusme/yeni karara kadar devam eder). -/
  renewedMeasureAutoExpiresAfterSixMonths : Bool
  deriving DecidableEq, Repr

/-- Yerlesik kanonik okuma: siki kanuni yargilamanin yenilenmesi, dar `AY ∩ AIHS` kapsami,
    `6100 HMK m. 443/2` pozitif hukuk geregi tahkim kararlarinda dogrudan `m. 375/1-i`,
    `Ictuzuk m. 73/4` lafzina sadik olarak yenilenen tedbirde yazili olmayan ikinci otomatik
    6 aylik dusum uygulanmaz (`false`). -/
def r_orthodox : HrReading :=
  ⟨.strictStatutoryOnly, .strictEchrJointScope, .hmkM443DirectStatutoryApplication, false⟩

/-- Iyi niyetli idari degerlendirme + ihtiyari tahkim devlet isnadiyeti ayrimini gozeten
    ve yenilenen tedbirde 6 aylik ikinci dusum okumasini secen alternatif kabul edilen okuma
    (`HMK m. 443/2` tahkim kararlarini yine kabul eder). -/
def r_goodFaithArbitral : HrReading :=
  ⟨.goodFaithAdministrativeConsideration, .strictEchrJointScope, .distinguishVoluntaryArbitrationStateAttribution, true⟩

/-- Tum 16 okumanin deterministik listesi. -/
def allHrReadings : List HrReading :=
  [UnHrcViewsWeight.strictStatutoryOnly, .goodFaithAdministrativeConsideration].flatMap fun w =>
    [AymScopeReading.strictEchrJointScope, .expandedNonEchrCounterReading].flatMap fun s =>
      [ArbitralStateAttributionReading.hmkM443DirectStatutoryApplication,
       .distinguishVoluntaryArbitrationStateAttribution].flatMap fun a =>
        [false, true].map fun rm =>
          ⟨w, s, a, rm⟩

/-- Anayasa m. 148/3 ve 6216 m. 45/1 lafzina uygun kabul edilen okumalar (8 okuma). -/
def isAdmissibleReading (r : HrReading) : Bool :=
  r.aymM148_3Scope == .strictEchrJointScope

/-- Kabul edilen 8 okumanin listesi. -/
def admissibleHrReadings : List HrReading :=
  allHrReadings.filter isAdmissibleReading

/-! ### 2. Alt Sistem 1: Cekirdek haklarin belge-bazli haritasi (`AY m. 15/2`, `AIHS m. 15/2`, `ICCPR m. 4/2`, `GC 29/34`) -/

/-- Bir hakkin hangi anayasal/uluslararasi metinlerce askidan muaf sayildiginin
    acik uyelik kaydi (birlesim kumesi ile uc belge ortak kesisimi karistirilmaz). -/
structure NonDerogableMembership where
  inAyM15_2       : Bool
  inAihsM15_2     : Bool
  inIccprM4_2     : Bool
  inHrcGc29Or34   : Bool
  deriving DecidableEq, Repr

/-- Uc metnin tam ortak kesisiminde mi (`AY m. 15/2 ∩ AIHS m. 15/2 ∩ ICCPR m. 4/2`)? -/
def NonDerogableMembership.inThreeInstrumentIntersection (m : NonDerogableMembership) : Bool :=
  m.inAyM15_2 && m.inAihsM15_2 && m.inIccprM4_2

/-- Turk hukuku acisindan baglayici askidan muaf cekirdek haklar birlesiminde mi?
    (`AY m. 15/2` dogrudan; `AIHS m. 15/2` ve `ICCPR m. 4/2` ise `AY m. 15/1`
    "milletlerarasi hukuktan dogan yukumlulukler" kaydiyla baglayicidir.) -/
def NonDerogableMembership.isNonDerogableInTurkey (m : NonDerogableMembership) : Bool :=
  m.inAyM15_2 || m.inAihsM15_2 || m.inIccprM4_2 || m.inHrcGc29Or34

/-- Temel hak kategorileri: belge-bazli cekirdek (askidan muaf) haklar ile olaganustu
    halde olcuye bagli askiya alinabilir haklarin acik ayrimi. -/
inductive CoreRightKind where
  /-- Uc belge ortak kesisimi (`AY m. 15/2 ∩ AIHS m. 15/2 ∩ ICCPR m. 4/2 & m. 6`):
      yasam hakki (`AY m. 15/2` / `AIHS m. 15/2` hukuka uygun savas fiilleri ve
      `AIHS m. 2/2` mutlak zorunluluk istisnasi ayri alanda modellenir). -/
  | rightToLife
  /-- `AY m. 15/2`-ozgul: kisinin maddi ve manevi varliginin butunlugu. -/
  | bodilyAndSpiritualIntegrity
  /-- Uc belge ortak kesisimi (`AY m. 15/2 ∩ AIHS m. 15/2 & m. 3 ∩ ICCPR m. 4/2 & m. 7`):
      iskence ve kotu muamele yasagi. -/
  | prohibitionOfTortureAndIllTreatment
  /-- Uluslararasi sozlesme cifti (`AIHS m. 15/2 & m. 4/1 ∩ ICCPR m. 4/2 & m. 8/1-2`;
      Turkiye'de `AY m. 15/1` milletlerarasi yukumluluk kaydi + `AY m. 18` ile baglayici):
      kolelik ve kulluk yasagi. -/
  | prohibitionOfSlavery
  /-- Uc belge ortak kesisimi (`AY m. 15/2 ∩ AIHS m. 15/2 & m. 7 ∩ ICCPR m. 4/2 & m. 15`):
      suc ve cezalarin gecmise yurumezligi. -/
  | nonRetroactivityOfCrimesAndPenalties
  /-- `AY m. 15/2` + `UN HRC GC No. 29 para. 11/16`: masumiyet karinesi. -/
  | presumptionOfInnocence
  /-- `AY m. 15/2` + `ICCPR m. 19/1` (`UN HRC GC No. 34 para. 5, 9`): dusunce/kanaat/vicdan
      ic alani (forum internum); hicbir istisna veya sinirlamaya tabi degildir. -/
  | freedomOfConscienceAndOpinionForumInternum
  /-- `ICCPR m. 4/2 & m. 11`-ozgul: sozlesmeden dogan yukumlulugu yerine getirememe
      nedeniyle ozgurlukten yoksun birakilma yasagi. -/
  | freedomFromImprisonmentForDebtIccpr11
  /-- `ICCPR m. 4/2 & m. 16`-ozgul: herkesin her yerde hukuk onunde kisi olarak taninma hakki. -/
  | recognitionAsPersonBeforeLawIccpr16
  /-- `ICCPR m. 4/2 & m. 18` (+ `AY m. 15/2` ic alan): dusunce, vicdan ve din ozgurlugu. -/
  | freedomOfThoughtConscienceReligionIccpr18
  /-- `ICCPR m. 19/2-3` & `AIHS m. 10`: ifade ozgurlugunun disavurumu (forum externum). -/
  | expressionForumExternum
  /-- `AIHS m. 8, 9, 11` vb. olaganustu halde olculu olarak askiya alinabilen diger haklar. -/
  | otherDerogableRight
  deriving DecidableEq, Repr

/-- Her hakkin `AY m. 15/2`, `AIHS m. 15/2`, `ICCPR m. 4/2` ve `GC 29/34` kapsamindaki
    tam belge uyeligi. -/
def CoreRightKind.nonDerogableMembership : CoreRightKind → NonDerogableMembership
  | .rightToLife                                => ⟨true,  true,  true,  false⟩
  | .bodilyAndSpiritualIntegrity                => ⟨true,  false, false, false⟩
  | .prohibitionOfTortureAndIllTreatment        => ⟨true,  true,  true,  false⟩
  | .prohibitionOfSlavery                       => ⟨false, true,  true,  false⟩
  | .nonRetroactivityOfCrimesAndPenalties       => ⟨true,  true,  true,  false⟩
  | .presumptionOfInnocence                     => ⟨true,  false, false, true⟩
  | .freedomOfConscienceAndOpinionForumInternum => ⟨true,  false, false, true⟩
  | .freedomFromImprisonmentForDebtIccpr11      => ⟨false, false, true,  false⟩
  | .recognitionAsPersonBeforeLawIccpr16        => ⟨false, false, true,  false⟩
  | .freedomOfThoughtConscienceReligionIccpr18  => ⟨true,  false, true,  false⟩
  | .expressionForumExternum                    => ⟨false, false, false, false⟩
  | .otherDerogableRight                        => ⟨false, false, false, false⟩

/-- Hak Turk hukukunda (anayasal + milletlerarasi yukumluluk birlesiminde) askidan muaf mi? -/
def CoreRightKind.isNonDerogableCore (k : CoreRightKind) : Bool :=
  k.nonDerogableMembership.isNonDerogableInTurkey

/-- Anayasal yonetim rejimi (`AY m. 15/1`). -/
inductive EmergencyRegime where
  | normalOrder
  | war
  | mobilization
  | stateOfEmergency
  deriving DecidableEq, Repr

/-- Savas, seferberlik veya olaganustu hal (OHAL) rejimi aktif mi? -/
def EmergencyRegime.isExtraordinary : EmergencyRegime → Bool
  | .normalOrder      => false
  | .war              => true
  | .mobilization     => true
  | .stateOfEmergency => true

/-- Temel hakka mudahale veya askiya alma tedbirine iliskin olgular.
    - `isDerogationOrUnlawfulInterference` ile `lawfulArticle2Exception` (ornegin `AY m. 15/2`
      & `AIHS m. 15/2` savas hukukuna uygun fiiller sonucu olum veya `AIHS m. 2/2` mutlak
      zorunluluk istisnasi) acikca ayrilir; yasam hakkina iliskin her olgu korlemesine
      askiya alma sayilmaz.
    - Olcululuk ve acik doku alanlari varsayilan olarak `.unknown` degerindedir. -/
structure CoreRightMeasureFacts where
  rightKind                          : CoreRightKind
  regime                             : EmergencyRegime := .normalOrder
  /-- Devlet tedbiri ilgili hakki askiya aliyor veya hukuka aykiri mudahale olusturuyor mu? -/
  isDerogationOrUnlawfulInterference : Bool := true
  /-- `AY m. 15/2` / `AIHS m. 15/2` (savas hukukuna uygun fiiller) veya `AIHS m. 2/2`
      hukuka uygun istisna kapsamina giriyor mu (yalniz `rightToLife` icin anlamli)? -/
  lawfulArticle2Exception            : TriBool := .no
  /-- AY m. 15/1: olaganustu hal tedbirinin durumun gerektirdigi olcude olmasi (acik doku). -/
  emergencyProportionality           : TriBool := .unknown
  /-- AY m. 15/1 & AIHS m. 15/1: milletlerarasi hukuktan dogan yukumluluklere uygunluk. -/
  internationalLawObligationsMet     : TriBool := .unknown
  /-- Olagan donem (`AY m. 13`, `AIHS m. 10/2`, `ICCPR m. 19/3`): kanunla ongorulme. -/
  prescribedByLaw                    : TriBool := .unknown
  /-- Olagan donem (`AIHS m. 10/2`, `ICCPR m. 19/3`): mesru amac. -/
  legitimateAim                      : TriBool := .unknown
  /-- Olagan donem (`AY m. 13`, `AIHS m. 10/2`, `ICCPR m. 19/3`): demokratik toplumda gereklilik ve olcululuk. -/
  democraticNecessityProportional    : TriBool := .unknown
  /-- AY m. 13: olagan donem sinirlamasinin hakkin ozune dokunmasi (acik ihlal kaydi). -/
  violatesEssenceOfRight             : Bool := false
  deriving DecidableEq, Repr

/-- Cekirdek hak ihlali icin belge-uyelik uyumlu norm-ozgul kod. -/
def nonDerogableViolationCode : CoreRightKind → String
  | .rightToLife                                => "ay2709_m15_2_aihs_m15_2_iccpr_m4_2_life_non_derogable"
  | .bodilyAndSpiritualIntegrity                => "ay2709_m15_2_bodily_and_spiritual_integrity_non_derogable"
  | .prohibitionOfTortureAndIllTreatment        => "ay2709_m15_2_aihs_m15_2_iccpr_m4_2_torture_non_derogable"
  | .prohibitionOfSlavery                       => "aihs_m15_2_iccpr_m4_2_slavery_non_derogable"
  | .nonRetroactivityOfCrimesAndPenalties       => "ay2709_m15_2_aihs_m15_2_iccpr_m4_2_nulla_poena_non_derogable"
  | .presumptionOfInnocence                     => "ay2709_m15_2_gc29_presumption_of_innocence_non_derogable"
  | .freedomOfConscienceAndOpinionForumInternum => "ay2709_m15_2_iccpr_m19_1_gc34_forum_internum_absolute_bar"
  | .freedomFromImprisonmentForDebtIccpr11      => "iccpr_m4_2_m11_imprisonment_for_debt_non_derogable"
  | .recognitionAsPersonBeforeLawIccpr16        => "iccpr_m4_2_m16_recognition_as_person_non_derogable"
  | .freedomOfThoughtConscienceReligionIccpr18  => "ay2709_m15_2_iccpr_m4_2_m18_thought_conscience_religion_non_derogable"
  | .expressionForumExternum                    => "derogable_expression"
  | .otherDerogableRight                        => "derogable_other"

/-- Temel hakka yonelik mudahale veya olaganustu hal askiya alma tedbirini degerlendirir.
    - Yasam hakkinda (`rightToLife`) `isDerogationOrUnlawfulInterference = false` iken
      `lawfulArticle2Exception = .yes` ise (ornegin `AY m. 15/2` / `AIHS m. 15/2` hukuka
      uygun savas fiili veya `AIHS m. 2/2` mutlak zorunluluk) `.sat`, `.unknown` iken
      acik doku (`.undet`) doner; buna karsilik `isDerogationOrUnlawfulInterference = true`
      durumunda yasam hakki askiya alinamaz (`.viol`).
    - Diger tum askidan muaf cekirdek haklar (`isNonDerogableCore = true`) mudahale veya
      askiya alma oldugunda tum rejim ve okumalarda daima `.viol` doner.
    - Askiya alinabilir haklarda OHAL/savas/seferberlik altinda olcululuk ve milletlerarasi
      hukuk yukumlulukleri kumulatif aranir; `.unknown` acik dokuyu (`.undet`) korur. -/
def evalCoreRightMeasure (_r : HrReading) (f : CoreRightMeasureFacts) : Verdict :=
  if f.rightKind == .rightToLife && !f.isDerogationOrUnlawfulInterference then
    match f.lawfulArticle2Exception with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.openTexture (.custom "ay2709_m15_2_aihs_m2_2_lawful_exception_assessment"))
  else if !f.isDerogationOrUnlawfulInterference then
    Verdict.mkSat
  else if f.rightKind.isNonDerogableCore then
    Verdict.mkViol (nonDerogableViolationCode f.rightKind)
  else if f.regime.isExtraordinary then
    let vProp : Verdict :=
      match f.emergencyProportionality with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ay2709_m15_1_emergency_measure_disproportionate"
      | .unknown => Verdict.mkUndet (.openTexture .orantililikAnayasa)
    let vIntl : Verdict :=
      match f.internationalLawObligationsMet with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ay2709_m15_1_aihs_m15_1_international_law_obligations_breached"
      | .unknown => Verdict.mkUndet (.missingFact "ay2709_m15_1_international_law_obligations_unknown")
    Verdict.and vProp vIntl
  else
    let (lawViol, lawMiss, aimViol, aimMiss, necViol) :=
      match f.rightKind with
      | .expressionForumExternum =>
          ("aihs_m10_2_iccpr_m19_3_not_prescribed_by_law",
           "aihs_m10_2_iccpr_m19_3_legality_unknown",
           "aihs_m10_2_iccpr_m19_3_no_legitimate_aim",
           "aihs_m10_2_iccpr_m19_3_legitimate_aim_unknown",
           "aihs_m10_2_iccpr_m19_3_not_necessary_in_democratic_society")
      | _ =>
          ("ay2709_m13_not_prescribed_by_law",
           "ay2709_m13_legality_unknown",
           "ay2709_m13_no_legitimate_aim",
           "ay2709_m13_legitimate_aim_unknown",
           "ay2709_m13_not_necessary_or_proportionate")
    let vLaw : Verdict :=
      match f.prescribedByLaw with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol lawViol
      | .unknown => Verdict.mkUndet (.missingFact lawMiss)
    let vAim : Verdict :=
      match f.legitimateAim with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol aimViol
      | .unknown => Verdict.mkUndet (.missingFact aimMiss)
    let vNec : Verdict :=
      match f.democraticNecessityProportional with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol necViol
      | .unknown => Verdict.mkUndet (.openTexture .orantililikAnayasa)
    let vEss : Verdict :=
      if f.violatesEssenceOfRight then
        Verdict.mkViol "ay2709_m13_essence_of_right_violated"
      else
        Verdict.mkSat
    Verdict.andAll [vLaw, vAim, vNec, vEss]

/-! ### 3. Alt Sistem 2: Sozlesme organlarinin baglayiciligi ve `AY m. 90/5` hiyerarsisi -/

/-- Uluslararasi insan haklari denetim araclari.
    `AIHS m. 39` dostane cozum (rizai / consensual) ile `AIHS m. 37/1-c` tek tarafli
    deklarasyon uzerine dusme karari (rizai olmayan, Mahkemece kabul edilen tek tarafli
    beyan) acikca ayrilir. -/
inductive TreatyInstrument where
  /-- AIHS m. 46: taraf devleti hukuken baglayan kesinlesmis AIHM ihlal karari + kanuni iade-i muhakeme. -/
  | echrJudgmentArt46
  /-- AIHS m. 39: taraflarin rizasina dayali AIHM dostane cozum karari
      (`CMK m. 311/1-f`, `HMK m. 375/1-i`, `IYUK m. 53/1-i` uyarinca kanuni yargilamanin yenilenmesi). -/
  | echrFriendlySettlement
  /-- AIHS m. 37/1-c: basvurucunun rizasini aramayan, hukumetin tek tarafli deklarasyonunun
      Mahkemece kabul edilmesiyle verilen dusme karari (`CMK m. 311/1-f`, `HMK m. 375/1-i`,
      `IYUK m. 53/1-i` uyarinca kanuni yargilamanin yenilenmesi). -/
  | echrUnilateralDeclaration
  /-- OP-ICCPR m. 5 & UN HRC GC No. 33: BM Insan Haklari Komitesi yari-yargisal bireysel gorusleri;
      tek basina Turk kanuni yargilamanin yenilenmesi sebebi degildir. -/
  | unHrcIndividualViewsOpArt5
  /-- ICCPR m. 40: periyodik rapor incelemesi sonuc gozlemleri (hukuken baglayici degil). -/
  | unHrcConcludingObservationsArt40
  /-- ICCPR m. 40/4: Genel Yorumlar (yorum kilavuzu). -/
  | unHrcGeneralComment
  deriving DecidableEq, Repr

/-- Uluslararasi denetim aracinin normatif baglayicilik ve uzlasma niteligi. -/
inductive BindingnessLevel where
  | legallyBindingRespondentJudgment
  | consensualFriendlySettlementWithRetrialBridge
  | nonConsensualUnilateralDeclStrikeOutWithRetrialBridge
  | authoritativeQuasiJudicialViews
  | nonBindingPeriodicRecommendation
  | interpretiveGuidance
  deriving DecidableEq, Repr

/-- Bir uluslararasi denetim aracinin ic hukuk etkisinin yapilandirilmis sonucu. -/
structure TreatyDomesticEffect where
  instrument                      : TreatyInstrument
  bindingness                     : BindingnessLevel
  isConsensualResolution          : Bool
  legallyBindingOnState           : Bool
  triggersTurkishStatutoryRetrial : Bool
  requiresGoodFaithConsideration  : Bool
  administrativeRemediationDuty   : Bool
  statutoryBasis                  : String
  deriving DecidableEq, Repr

/-- Uluslararasi insan haklari denetim aracinin Turk hukukundaki etkisini belirler. -/
def evalTreatyInstrumentEffect (r : HrReading) (inst : TreatyInstrument) : TreatyDomesticEffect :=
  match inst with
  | .echrJudgmentArt46 =>
      { instrument                      := inst
        bindingness                     := .legallyBindingRespondentJudgment
        isConsensualResolution          := false
        legallyBindingOnState           := true
        triggersTurkishStatutoryRetrial := true
        requiresGoodFaithConsideration  := true
        administrativeRemediationDuty   := true
        statutoryBasis                  := "aihs_m46_cmk_m311_1_f_hmk_m375_1_i_iyuk_m53_1_i" }
  | .echrFriendlySettlement =>
      { instrument                      := inst
        bindingness                     := .consensualFriendlySettlementWithRetrialBridge
        isConsensualResolution          := true
        legallyBindingOnState           := true
        triggersTurkishStatutoryRetrial := true
        requiresGoodFaithConsideration  := true
        administrativeRemediationDuty   := true
        statutoryBasis                  := "aihs_m39_consensual_settlement_cmk_m311_1_f_hmk_m375_1_i_iyuk_m53_1_i" }
  | .echrUnilateralDeclaration =>
      { instrument                      := inst
        bindingness                     := .nonConsensualUnilateralDeclStrikeOutWithRetrialBridge
        isConsensualResolution          := false
        legallyBindingOnState           := true
        triggersTurkishStatutoryRetrial := true
        requiresGoodFaithConsideration  := true
        administrativeRemediationDuty   := true
        statutoryBasis                  := "aihs_m37_1_c_unilateral_decl_strike_out_cmk_m311_1_f_hmk_m375_1_i_iyuk_m53_1_i" }
  | .unHrcIndividualViewsOpArt5 =>
      let adminDuty :=
        match r.unHrcViewsDomesticWeight with
        | .strictStatutoryOnly                  => false
        | .goodFaithAdministrativeConsideration => true
      { instrument                      := inst
        bindingness                     := .authoritativeQuasiJudicialViews
        isConsensualResolution          := false
        legallyBindingOnState           := false
        triggersTurkishStatutoryRetrial := false
        requiresGoodFaithConsideration  := true
        administrativeRemediationDuty   := adminDuty
        statutoryBasis                  := "op_iccpr_m5_gc33_no_turkish_statutory_retrial_trigger" }
  | .unHrcConcludingObservationsArt40 =>
      { instrument                      := inst
        bindingness                     := .nonBindingPeriodicRecommendation
        isConsensualResolution          := false
        legallyBindingOnState           := false
        triggersTurkishStatutoryRetrial := false
        requiresGoodFaithConsideration  := false
        administrativeRemediationDuty   := false
        statutoryBasis                  := "iccpr_m40_periodic_concluding_observations_non_binding" }
  | .unHrcGeneralComment =>
      { instrument                      := inst
        bindingness                     := .interpretiveGuidance
        isConsensualResolution          := false
        legallyBindingOnState           := false
        triggersTurkishStatutoryRetrial := false
        requiresGoodFaithConsideration  := false
        administrativeRemediationDuty   := false
        statutoryBasis                  := "iccpr_m40_4_general_comment_interpretive_guidance" }

/-- 2709 AY m. 90/5 kapsaminda uluslararasi andlasmanin konu alani. -/
inductive DomesticNormConflictSubject where
  | fundamentalRightsAndFreedoms
  | nonFundamentalRightsTechnicalMatter
  deriving DecidableEq, Repr

/-- 2709 AY m. 90/5 norm catismasi olgulari. -/
structure AyM90_5ConflictFacts where
  treatyDulyPutIntoEffect      : Bool := true
  subject                      : DomesticNormConflictSubject := .fundamentalRightsAndFreedoms
  conflictsWithDomesticStatute : Bool := true
  deriving DecidableEq, Repr

/-- 2709 AY m. 90/5 norm catismasi cozumu. -/
inductive AyM90_5Outcome where
  | treatyProvisionsPrevail
  | noConflictBothApply
  | ordinaryLexPosteriorOrSpecialis
  | treatyNotInDomesticForce
  deriving DecidableEq, Repr

/-- 2709 AY m. 90/5 son cumle: usulune gore yururluge konulmus temel hak ve ozgurluklere
    iliskin milletlerarasi andlasmalarla kanunlarin ayni konuda farkli hukumler icermesi
    nedeniyle cikabilecek uyusmazliklarda milletlerarasi andlasma hukumleri esas alinir. -/
def evalAyM90_5Hierarchy (f : AyM90_5ConflictFacts) : AyM90_5Outcome :=
  if !f.treatyDulyPutIntoEffect then
    .treatyNotInDomesticForce
  else if !f.conflictsWithDomesticStatute then
    .noConflictBothApply
  else
    match f.subject with
    | .fundamentalRightsAndFreedoms        => .treatyProvisionsPrevail
    | .nonFundamentalRightsTechnicalMatter => .ordinaryLexPosteriorOrSpecialis

/-- 2709 AY m. 90/5 uyarinca mahkemenin catisan ic hukuk kanununu temel hak andlasmasina
    tercih etmesi anayasal ihlaldir (`.viol`). -/
def evalAyM90_5CourtCompliance (f : AyM90_5ConflictFacts)
    (courtAppliedStatuteOverTreaty : Bool) : Verdict :=
  match evalAyM90_5Hierarchy f with
  | .treatyProvisionsPrevail =>
      if courtAppliedStatuteOverTreaty then
        Verdict.mkViol "ay2709_m90_5_fundamental_rights_treaty_disregarded"
      else
        Verdict.mkSat
  | _ => Verdict.mkSat

/-! ### 4. Alt Sistem 3: AIHM kabul edilebilirlik denetimi (`AIHS m. 35` & `15 No.lu Protokol`) -/

/-- AIHS 15 No.lu Protokol m. 4 & m. 8/3 uyarinca 6 aydan 4 aya gecis kesim tarihi (`2022-02-01`). -/
def protocol15CutoffDate : SimpleDate := ⟨2022, 2, 1⟩

/-- Kesinlesen son ic hukuk karari tarihine gore AIHS m. 35/1 basvuru suresi (ay).
    - `finalDomesticDecisionDate ≥ 2022-02-01`: 4 ay (15 No.lu Protokol).
    - `finalDomesticDecisionDate < 2022-02-01`: 6 ay (eski rejim). -/
def ecthrDeadlineMonths (finalDomesticDecisionDate : SimpleDate) : Nat :=
  if dateLe protocol15CutoffDate finalDomesticDecisionDate then 4 else 6

/-- AIHS m. 35/1 basvuru son gunu (Strazburg takvim ayi hesabi; ulusal tatil uzamasi yoktur).
    - Sure rejimi (`6 ay` vs `4 ay`) `finalDomesticDecisionDate` ile belirlenir.
    - Sure saati ise AIHM Kabul Edilebilirlik Rehberi §§204-207 uyarinca
      `notificationOrLearningDate` (verilmemisse `finalDomesticDecisionDate`) ile baslar. -/
def ecthrDeadlineDate (finalDomesticDecisionDate : SimpleDate)
    (notificationOrLearningDate : Option SimpleDate := none) : SimpleDate :=
  let clockStart := notificationOrLearningDate.getD finalDomesticDecisionDate
  addMonthsClamped clockStart (ecthrDeadlineMonths finalDomesticDecisionDate)

/-- AIHM bireysel basvuru kabul edilebilirlik olgulari (`AIHS m. 35`). -/
structure EcthrApplicationFacts where
  /-- Son ic hukuk kararinin kesinlesme tarihi (15 No.lu Protokol 6 ay / 4 ay rejimini belirler). -/
  finalDomesticDecisionDate         : SimpleDate
  /-- Kararin basvurucuya teblig veya ogrenilme tarihi (`Admissibility Guide §§204-207`:
      sure saatini baslatir; `none` ise kesinlesme tarihiyle ayni gun kabul edilir). -/
  notificationOrLearningDate        : Option SimpleDate := none
  /-- AIHM'ye basvuru tarihi. -/
  applicationDate                   : SimpleDate
  exhaustedDomesticRemedies         : Bool := true
  noEffectiveDomesticRemedyExists   : Bool := false
  /-- AIHS m. 35/2-b: esas itibariyla daha once incelenmis veya baska uluslararasi usule sunulmus mu? -/
  sameMatterAlreadySubmitted        : Bool := false
  /-- AIHS m. 35/2-b istisnasi: ayni konu sunulmus olsa da "ilgili yeni bilgi" iceriyor mu? -/
  containsRelevantNewInformation    : TriBool := .unknown
  anonymousOrAbusive                : Bool := false
  /-- AIHS m. 35/3-a: Sozlesme hukumleriyle bagdasmazlik (`ratione materiae/personae/temporis/loci`). -/
  incompatibleWithConventionM35_3_a : TriBool := .unknown
  manifestlyIllFounded              : TriBool := .no
  significantDisadvantage           : TriBool := .unknown
  respectForHumanRightsRequiresExam : TriBool := .unknown
  deriving DecidableEq, Repr

/-- AIHS m. 35 kabul edilebilirlik degerlendiricisi.
    - Gecersiz takvim tarihleri veya kronolojik olarak ters tarihler daima `.undet` doner.
    - `finalDomesticDecisionDate` 6 ay / 4 ay rejimini, `notificationOrLearningDate` ise
      basvuru sure saatini belirler.
    - 6 aylik surenin baslangic veya ham bitis tarihi 2020 AIHM salgin uzatma penceresine
      (`2020-03-16`..`2020-06-15`, `Hajili/Azerbaycan`) rastliyorsa sahte `.viol` yerine
      `.undet` (`pandemic_2020_statutory_suspension_window`) doner; her ikisi de pencere
      disindaysa istisnai uzatma uygulanmaz.
    - `m. 35/2-b` ayni konu engeli `containsRelevantNewInformation = .yes` ise kalkar;
      `.unknown` iken `.undet` korunur.
    - `m. 35/3-a` bagdasmazlik ve `m. 35/3-b` onemli zarar `.unknown` iken acik dokuyu korur. -/
def evalEcthrAdmissibility (f : EcthrApplicationFacts) : Verdict :=
  let clockStart := f.notificationOrLearningDate.getD f.finalDomesticDecisionDate
  let notifValid :=
    match f.notificationOrLearningDate with
    | none       => true
    | some nDate => isValidSimpleDate nDate && dateLe f.finalDomesticDecisionDate nDate
  if !(isValidSimpleDate f.finalDomesticDecisionDate && isValidSimpleDate f.applicationDate && notifValid) then
    Verdict.mkUndet (.missingFact "aihs_m35_invalid_calendar_date_or_notification")
  else if !dateLe clockStart f.applicationDate then
    Verdict.mkUndet (.missingFact "aihs_m35_application_before_clock_start")
  else
    let vExhaust : Verdict :=
      if f.exhaustedDomesticRemedies || f.noEffectiveDomesticRemedyExists then
        Verdict.mkSat
      else
        Verdict.mkViol "aihs_m35_1_domestic_remedies_not_exhausted"
    let deadline := ecthrDeadlineDate f.finalDomesticDecisionDate f.notificationOrLearningDate
    let vTimely : Verdict :=
      if dateLe f.applicationDate deadline then
        Verdict.mkSat
      else if inEcthrPandemic2020Window clockStart deadline then
        Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
      else if dateLe protocol15CutoffDate f.finalDomesticDecisionDate then
        Verdict.mkViol "aihs_m35_1_protocol15_four_month_deadline_expired"
      else
        Verdict.mkViol "aihs_m35_1_six_month_deadline_expired"
    let vAnon : Verdict :=
      if f.anonymousOrAbusive then
        Verdict.mkViol "aihs_m35_2_a_3_a_anonymous_or_abusive"
      else
        Verdict.mkSat
    let vSame : Verdict :=
      if !f.sameMatterAlreadySubmitted then
        Verdict.mkSat
      else
        match f.containsRelevantNewInformation with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "aihs_m35_2_b_same_matter_without_relevant_new_information"
        | .unknown => Verdict.mkUndet (.openTexture (.custom "aihs_m35_2_b_relevant_new_information_assessment"))
    let vCompat : Verdict :=
      match f.incompatibleWithConventionM35_3_a with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "aihs_m35_3_a_incompatible_with_convention_ratione"
      | .unknown => Verdict.mkUndet (.missingFact "aihs_m35_3_a_convention_compatibility_unknown")
    let vManifest : Verdict :=
      match f.manifestlyIllFounded with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "aihs_m35_3_a_manifestly_ill_founded"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "aihs_m35_3_a_manifestly_ill_founded"))
    let vDisadv : Verdict :=
      match f.significantDisadvantage, f.respectForHumanRightsRequiresExam with
      | .yes, _  => Verdict.mkSat
      | _, .yes  => Verdict.mkSat
      | .no, .no => Verdict.mkViol "aihs_m35_3_b_no_significant_disadvantage"
      | _, _     => Verdict.mkUndet (.openTexture (.custom "aihs_m35_3_b_significant_disadvantage"))
    Verdict.andAll [vExhaust, vTimely, vAnon, vSame, vCompat, vManifest, vDisadv]

/-! ### 5. Alt Sistem 4A: AYM bireysel basvuru (`AY m. 148/3-4`, `6216 m. 45-51`, `Gecici m. 1/8`) -/

/-- 6216 sayili Kanun Gecici m. 1/8 zaman bakimindan yetki kesimi (`2012-09-23`).
    Kanun lafzi geregi yalniz 23/9/2012 tarihinden sonra kesinlesen nihai islem ve kararlar
    (`2012-09-23 < finalizationDate`) AYM zaman bakimindan yetkisi icindedir (`2012-09-23` dahil degildir). -/
def aymTemporalJurisdictionStart : SimpleDate := ⟨2012, 9, 23⟩

/-- 6216 m. 51 bireysel basvuru hakkinin acikca kotuye kullanilmasi halinde
    hukmedilebilecek disiplin para cezasinin kanuni ust siniri (2.000 TL). -/
def aymM51MaxDisciplinaryFineTl : Nat := 2000

/-- 6216 m. 51 disiplin para cezasi miktarinin kanuni ust sinir (`≤ 2.000 TL`) icinde olup olmadigi. -/
def isValidAymM51DisciplinaryFine (amountTl : Nat) : Bool :=
  amountTl ≤ aymM51MaxDisciplinaryFineTl

/-- 6216 m. 46 bireysel basvuru ehliyeti kisi turleri. -/
inductive ApplicantKind where
  | naturalPersonCitizen
  | naturalPersonForeigner
  | privateLegalEntity
  | publicLegalEntity
  deriving DecidableEq, Repr

/-- 6216 m. 46 kisi bakimindan yetki (ehliyet) olgulari. -/
structure AymStandingFacts where
  applicantKind                  : ApplicantKind := .naturalPersonCitizen
  /-- 6216 m. 46/1: guncel ve kisisel bir hakkin dogrudan etkilenmesi (actio popularis yasagi). -/
  directCurrentPersonalRight     : Bool := true
  /-- 6216 m. 46/2: ozel hukuk tuzel kisileri yalniz tuzel kisilige ait haklar icin basvurabilir. -/
  rightBelongsToLegalPersonality : Bool := true
  /-- 6216 m. 46/3: yalniz Turk vatandaslarina taninan hak mi? -/
  citizenOnlyRight               : Bool := false
  deriving DecidableEq, Repr

/-- 6216 m. 46 bireysel basvuru ehliyeti degerlendiricisi. -/
def evalAymStanding (f : AymStandingFacts) : Verdict :=
  let vKind : Verdict :=
    match f.applicantKind with
    | .publicLegalEntity =>
        Verdict.mkViol "kanun6216_m46_2_public_legal_entity_barred"
    | .privateLegalEntity =>
        if f.rightBelongsToLegalPersonality then
          Verdict.mkSat
        else
          Verdict.mkViol "kanun6216_m46_2_private_legal_entity_non_corporate_right"
    | .naturalPersonForeigner =>
        if f.citizenOnlyRight then
          Verdict.mkViol "kanun6216_m46_3_foreigner_barred_on_citizen_only_right"
        else
          Verdict.mkSat
    | .naturalPersonCitizen =>
        Verdict.mkSat
  let vVictim : Verdict :=
    if f.directCurrentPersonalRight then
      Verdict.mkSat
    else
      Verdict.mkViol "kanun6216_m46_1_no_direct_current_personal_right_actio_popularis"
  Verdict.and vKind vVictim

/-- 6216 m. 45/3 & m. 49/6 konu bakimindan yetki kapsaminda islem turleri. -/
inductive AymChallengedActKind where
  | publicPowerActOrJudgment
  | directLegislativeAct
  | directRegulatoryAdminAct
  | aymDecision
  | constitutionallyUnreviewableAct
  | pureOrdinaryAppealComplaint
  deriving DecidableEq, Repr

/-- 6216 m. 45/1, m. 45/3 & m. 49/6 konu bakimindan yetki olgulari. -/
structure AymSubjectMatterFacts where
  actKind                   : AymChallengedActKind := .publicPowerActOrJudgment
  /-- AY m. 148/3 & 6216 m. 45/1: `AY ∩ (AIHS + Turkiye'nin taraf oldugu ek protokoller)` ortak koruma alani. -/
  withinAyAndEchrJointScope : Bool := true
  deriving DecidableEq, Repr

/-- 6216 m. 45/1, m. 45/3 & m. 49/6 konu bakimindan yetki degerlendiricisi. -/
def evalAymSubjectMatter (r : HrReading) (f : AymSubjectMatterFacts) : Verdict :=
  let vAct : Verdict :=
    match f.actKind with
    | .publicPowerActOrJudgment        => Verdict.mkSat
    | .directLegislativeAct            => Verdict.mkViol "kanun6216_m45_3_legislative_act_direct_challenge_barred"
    | .directRegulatoryAdminAct        => Verdict.mkViol "kanun6216_m45_3_regulatory_admin_act_direct_challenge_barred"
    | .aymDecision                     => Verdict.mkViol "kanun6216_m45_3_aym_decision_barred"
    | .constitutionallyUnreviewableAct => Verdict.mkViol "kanun6216_m45_3_constitutionally_unreviewable_act_barred"
    | .pureOrdinaryAppealComplaint     => Verdict.mkViol "ay2709_m148_4_kanun6216_m49_6_ordinary_appeal_complaint_barred"
  let vScope : Verdict :=
    if f.withinAyAndEchrJointScope then
      Verdict.mkSat
    else
      match r.aymM148_3Scope with
      | .strictEchrJointScope           => Verdict.mkViol "ay2709_m148_3_kanun6216_m45_1_outside_joint_echr_scope"
      | .expandedNonEchrCounterReading  => Verdict.mkSat
  Verdict.and vAct vScope

/-- 6216 m. 47/5 hakli mazeret olgulari (mazeretin kalkmasindan itibaren 15 gun + delil sunumu). -/
structure ExcuseFacts where
  excuseCessationDate : SimpleDate
  evidenceSubmitted   : Bool := true
  /-- Mazeretin hakli gorulmesi AYM takdirindedir (varsayilan `.unknown` -> `.undet`). -/
  excuseMerits        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 6216 m. 47/6 & AYM Ictuzugu m. 66 idari eksiklik giderme mekanizmasi:
    yazi isleri tarafindan 15 gunu gecmemek uzere verilen eksiklik tamamlama suresi
    ve gecerli mazeret olmaksizin tamamlanmamasi halinde reddi. -/
structure DefectCureFacts where
  hasProceduralDefectNotice   : Bool := false
  cureNoticeDate              : SimpleDate := ⟨2026, 1, 1⟩
  /-- 6216 m. 47/6: 15 gunu gecmemek uzere verilen sure (`1 ≤ grantedCureDays ≤ 15`). -/
  grantedCureDays             : Nat := 15
  defectCuredDate             : Option SimpleDate := none
  /-- Eksikligin suresinde tamamlanmamasi icin gecerli mazeret (`6216 m. 47/6`). -/
  validExcuseForUncuredDefect : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 6216 m. 47/5: 30 gunluk ham son gun (`addDays start 30`). -/
def aymRawThirtyDayDeadline (startDate : SimpleDate) : SimpleDate :=
  addDays startDate 30

/-- 6216 m. 47/5: 30 gunluk son gun + 2429 tatil uzamasi (`nextBusinessDay`, `year >= 1970` icin). -/
def aymThirtyDayDeadline (startDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (aymRawThirtyDayDeadline startDate)

/-- 6216 m. 47/5: 15 gunluk mazeret ham son gunu (`addDays cessation 15`). -/
def aymRawExcuseFifteenDayDeadline (excuseCessationDate : SimpleDate) : SimpleDate :=
  addDays excuseCessationDate 15

/-- 6216 m. 47/5: 15 gunluk mazeret son gunu + 2429 tatil uzamasi (`year >= 1970` icin). -/
def aymExcuseFifteenDayDeadline (excuseCessationDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (aymRawExcuseFifteenDayDeadline excuseCessationDate)

/-- Mazeret yolu basvuruyu erken (`noRoll`) okumada zaten suresinde sayiyor mu? Boyleyse
    30 gunluk surenin arefe okumasi sonucu degistirmez. -/
def aymExcuseTimelyAccepted (startDate filingDate : SimpleDate)
    (validExcuse : Option ExcuseFacts) : Bool :=
  validExcuse.any fun ex =>
    ex.evidenceSubmitted && ex.excuseMerits == .yes &&
      isValidSimpleDate ex.excuseCessationDate &&
      dateLe startDate ex.excuseCessationDate && dateLe ex.excuseCessationDate filingDate &&
      dateLe filingDate (nextBusinessDay (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate))

/-- 6216 m. 47/5 sure ve hakli mazeret degerlendiricisi.
    - Takvim gecerliligi ve kronolojik sira (`startDate ≤ filingDate`) denetlenir.
    - 1970 oncesi ham son gunlerde `Tatiller2429.daysBeforeYear` guvenli olmadigindan
      sahte hafta sonu uzamasi uretilmez, `.undet` doner.
    - 30 gunluk son gun 2429 tatil uzamasiyla hesaplanir; 2020 salgin durma penceresiyle
      (`7226 Gecici m. 1`) ortusme veya 2020-2035 dini tatil tablosu disinda asim varsa
      sahte `.viol` yerine `.undet` doner.
    - 30 gun dogrulanmis sekilde asildiysa `validExcuse` (15 gun + delil + mazeret esasi)
      incelenir; `excuseMerits = .unknown` iken `.undet` korunur. -/
def evalAymDeadline (startDate filingDate : SimpleDate)
    (validExcuse : Option ExcuseFacts := none) : Verdict :=
  if !(isValidSimpleDate startDate && isValidSimpleDate filingDate) then
    Verdict.mkUndet (.missingFact "kanun6216_m47_5_invalid_calendar_date")
  else if !dateLe startDate filingDate then
    Verdict.mkUndet (.missingFact "kanun6216_m47_5_filing_before_trigger_date")
  else
    let raw30 := aymRawThirtyDayDeadline startDate
    if !supportsBusinessDayCalendar raw30 then
      Verdict.mkUndet (.missingFact "kanun6216_m47_5_pre_1970_calendar_unsupported")
    else
      let end30 := nextBusinessDay raw30
      if dateLe filingDate end30 then
        Verdict.mkSat
      else if dateLe filingDate (latestReadingBusinessDay raw30) &&
          !aymExcuseTimelyAccepted startDate filingDate validExcuse then
        Verdict.mkHalfDayEveUndet
      else if overlapsTrPandemic2020 startDate end30 then
        Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
      else if nextBusinessDayCalendarStatus raw30 != .verified2020_2035 then
        Verdict.mkUndet (.missingFact "kanun6216_m47_5_religious_holiday_calendar_out_of_coverage")
      else
        match validExcuse with
        | none =>
            Verdict.mkViol "kanun6216_m47_5_thirty_day_deadline_expired"
        | some ex =>
            if !isValidSimpleDate ex.excuseCessationDate then
              Verdict.mkUndet (.missingFact "kanun6216_m47_5_invalid_excuse_cessation_date")
            else if !(dateLe startDate ex.excuseCessationDate && dateLe ex.excuseCessationDate filingDate) then
              Verdict.mkUndet (.missingFact "kanun6216_m47_5_inconsistent_excuse_chronology")
            else if !ex.evidenceSubmitted then
              Verdict.mkViol "kanun6216_m47_5_excuse_evidence_missing"
            else
              let raw15 := aymRawExcuseFifteenDayDeadline ex.excuseCessationDate
              if !supportsBusinessDayCalendar raw15 then
                Verdict.mkUndet (.missingFact "kanun6216_m47_5_pre_1970_calendar_unsupported")
              else
                let end15 := nextBusinessDay raw15
                if dateLe filingDate end15 then
                  match ex.excuseMerits with
                  | .yes     => Verdict.mkSat
                  | .no      => Verdict.mkViol "kanun6216_m47_5_excuse_merits_rejected"
                  | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m47_5_excuse_merits_discretion"))
                else if dateLe filingDate (latestReadingBusinessDay raw15) then
                  Verdict.mkHalfDayEveUndet
                else if overlapsTrPandemic2020 ex.excuseCessationDate end15 then
                  Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
                else if nextBusinessDayCalendarStatus raw15 == .verified2020_2035 then
                  Verdict.mkViol "kanun6216_m47_5_fifteen_day_excuse_deadline_expired"
                else
                  Verdict.mkUndet (.missingFact "kanun6216_m47_5_excuse_calendar_out_of_coverage")

/-- 6216 m. 47/6 & AYM Ictuzugu m. 66 eksiklik tamamlama denetimi.
    Ilk basvurudaki `m. 47/5` mazereti kabul edilmis olsa bile, idari eksiklik
    bildiriminden itibaren verilen (`≤ 15` gun, 1970-sonrasi, 2429 tatil ve 2020 salgin
    korumali) surede gecerli mazeret olmaksizin eksiklik giderilmezse basvuru reddedilir (`.viol`). -/
def evalAymDefectCure (filingDate : SimpleDate) (dc : DefectCureFacts) : Verdict :=
  if !dc.hasProceduralDefectNotice then
    Verdict.mkSat
  else if !(isValidSimpleDate filingDate && isValidSimpleDate dc.cureNoticeDate) then
    Verdict.mkUndet (.missingFact "kanun6216_m47_6_invalid_cure_notice_date")
  else if !dateLe filingDate dc.cureNoticeDate then
    Verdict.mkUndet (.missingFact "kanun6216_m47_6_cure_notice_before_filing")
  else if dc.grantedCureDays == 0 || dc.grantedCureDays > 15 then
    Verdict.mkUndet (.missingFact "kanun6216_m47_6_granted_cure_days_outside_1_to_15")
  else
    let rawCure := addDays dc.cureNoticeDate dc.grantedCureDays
    if !supportsBusinessDayCalendar rawCure then
      Verdict.mkUndet (.missingFact "kanun6216_m47_6_pre_1970_calendar_unsupported")
    else
      let endCure := nextBusinessDay rawCure
      match dc.defectCuredDate with
      | some curedDate =>
          if !isValidSimpleDate curedDate then
            Verdict.mkUndet (.missingFact "kanun6216_m47_6_invalid_cured_date")
          else if !dateLe dc.cureNoticeDate curedDate then
            Verdict.mkUndet (.missingFact "kanun6216_m47_6_cured_date_before_notice")
          else if dateLe curedDate endCure then
            Verdict.mkSat
          else if overlapsTrPandemic2020 dc.cureNoticeDate endCure then
            Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
          else if nextBusinessDayCalendarStatus rawCure != .verified2020_2035 then
            Verdict.mkUndet (.missingFact "kanun6216_m47_6_cure_calendar_out_of_coverage")
          else if dc.validExcuseForUncuredDefect == .no &&
              dateLe curedDate (latestReadingBusinessDay rawCure) then
            Verdict.mkHalfDayEveUndet
          else
            match dc.validExcuseForUncuredDefect with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "kanun6216_m47_6_ictuzuk_m66_defect_cured_late_without_valid_excuse"
            | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m47_6_defect_cure_excuse_discretion"))
      | none =>
          if overlapsTrPandemic2020 dc.cureNoticeDate endCure then
            Verdict.mkUndet (.missingFact "pandemic_2020_statutory_suspension_window")
          else
            match dc.validExcuseForUncuredDefect with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "kanun6216_m47_6_ictuzuk_m66_uncured_defect_without_valid_excuse"
            | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m47_6_defect_cure_excuse_discretion"))

/-- 6216 m. 45-51 & Gecici m. 1/8 AYM bireysel basvuru kabul edilebilirlik olgulari. -/
structure AymIndividualAppFacts where
  standing                                   : AymStandingFacts := {}
  subjectMatter                              : AymSubjectMatterFacts := {}
  /-- 6216 m. 45/2: olagan idari ve yargisal basvuru yollarinin tuketilmesi. -/
  ordinaryRemediesExhausted                  : Bool := true
  /-- 6216 m. 45/2 & m. 47/5: basvuru yolu ongoren bir mekanizma bulunmamasi. -/
  noOrdinaryRemedyExists                     : Bool := false
  /-- 6216 Gecici m. 1/8 zaman bakimindan yetki (`2012-09-23` tarihinden sonra kesinlesen
      kararlar; `2012-09-23` dahil degildir): nihai islem/kararin kesinlesme tarihi.
      `none` ise teblig/ogrenme tarihi `<= 2012-09-23` oldugunda `.viol`, `> 2012-09-23`
      oldugunda kesinlesme bilinmedigi icin `.undet` doner. -/
  finalDomesticDecisionDate                  : Option SimpleDate := none
  /-- 6216 m. 47/5: basvuru yollarinin tuketildiginin tebligi/ogrenilmesi veya ihlalin ogrenilmesi tarihi. -/
  remedyExhaustionNotificationOrLearningDate : SimpleDate
  /-- 6216 m. 47/5: bireysel basvuru tarihi. -/
  filingDate                                 : SimpleDate
  /-- 6216 m. 47/5: hakli mazeret olgulari. -/
  validExcuse                                : Option ExcuseFacts := none
  /-- 6216 m. 47/6 & Ictuzuk m. 66: yazi isleri eksiklik tamamlama bildirimi ve sureci. -/
  defectCure                                 : DefectCureFacts := {}
  /-- 6216 m. 48/2: Anayasanin uygulanmasi ve yorumlanmasi acisindan onem (varsayilan `.unknown`). -/
  constitutionalImportance                   : TriBool := .unknown
  /-- 6216 m. 48/2: temel haklarin kapsaminin ve sinirlarinin belirlenmesi acisindan onem (varsayilan `.unknown`). -/
  fundamentalRightsScopeAndLimitsImportance  : TriBool := .unknown
  /-- 6216 m. 48/2: basvurucunun onemli bir zarara ugramasi (varsayilan `.unknown`). -/
  significantDisadvantage                    : TriBool := .unknown
  /-- 6216 m. 48/2: acikca dayanaktan yoksunluk (varsayilan `.unknown`). -/
  manifestlyIllFounded                       : TriBool := .unknown
  /-- 6216 m. 51: bireysel basvuru hakkinin acikca kotuye kullanilmasi (varsayilan `.unknown`;
      tespit halinde 2.000 TL'ye kadar disiplin para cezasina hukmedilebilir). -/
  abuseOfApplicationRightM51                 : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 6216 m. 48/2 ihtiyari ("kabul edilemezligine karar verebilir") acik doku olcutleri:
    - Acikca dayanaktan yoksunluk (`manifestlyIllFounded`)
    - Anayasanin uygulanmasi/yorumlanmasi (`constitutionalImportance`), temel haklarin kapsami
      ve sinirlarinin belirlenmesi (`fundamentalRightsScopeAndLimitsImportance`) veya onemli
      zarar (`significantDisadvantage`) olcutlerinden ucunun de `.no` olmasi halinde ihtiyari
      kabul edilemezlik kosulu olusur (`.viol`); herhangi biri `.yes` ise engel kalkar (`.sat`). -/
def evalAymM48_2OpenTexture
    (constitutionalImportance fundamentalRightsScopeAndLimitsImportance
     significantDisadvantage manifestlyIllFounded : TriBool) : Verdict :=
  let vManifest : Verdict :=
    match manifestlyIllFounded with
    | .no      => Verdict.mkSat
    | .yes     => Verdict.mkViol "kanun6216_m48_2_discretionary_manifestly_ill_founded"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m48_2_manifestly_ill_founded"))
  let vImpDisadv : Verdict :=
    match constitutionalImportance, fundamentalRightsScopeAndLimitsImportance, significantDisadvantage with
    | .yes, _, _    => Verdict.mkSat
    | _, .yes, _    => Verdict.mkSat
    | _, _, .yes    => Verdict.mkSat
    | .no, .no, .no => Verdict.mkViol "kanun6216_m48_2_discretionary_no_importance_scope_or_disadvantage"
    | _, _, _       => Verdict.mkUndet (.openTexture (.custom "kanun6216_m48_2_importance_scope_or_disadvantage"))
  Verdict.and vManifest vImpDisadv

/-- 6216 m. 51 bireysel basvuru hakkinin acikca kotuye kullanilmasi denetimi. -/
def evalAymAbuseM51 (abuse : TriBool) : Verdict :=
  match abuse with
  | .no      => Verdict.mkSat
  | .yes     => Verdict.mkViol "kanun6216_m51_abuse_of_application_right_max_2000_tl_fine"
  | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m51_abuse_of_application_right"))

/-- 6216 m. 45-51 & Gecici m. 1/8 AYM bireysel basvuru tam kabul edilebilirlik degerlendiricisi. -/
def evalAymAdmissibility (r : HrReading) (f : AymIndividualAppFacts) : Verdict :=
  let finalDateValid :=
    match f.finalDomesticDecisionDate with
    | none       => true
    | some dFin  => isValidSimpleDate dFin && dateLe dFin f.remedyExhaustionNotificationOrLearningDate
  if !(isValidSimpleDate f.remedyExhaustionNotificationOrLearningDate &&
       isValidSimpleDate f.filingDate && finalDateValid) then
    Verdict.mkUndet (.missingFact "kanun6216_m47_5_invalid_calendar_date")
  else if !dateLe f.remedyExhaustionNotificationOrLearningDate f.filingDate then
    Verdict.mkUndet (.missingFact "kanun6216_m47_5_filing_before_trigger_date")
  else
    let vTemporal : Verdict :=
      match f.finalDomesticDecisionDate with
      | some dFin =>
          if dateLt aymTemporalJurisdictionStart dFin then
            Verdict.mkSat
          else
            Verdict.mkViol "kanun6216_gecici_m1_8_on_or_before_2012_09_23_temporal_jurisdiction_barred"
      | none =>
          if dateLe f.remedyExhaustionNotificationOrLearningDate aymTemporalJurisdictionStart then
            Verdict.mkViol "kanun6216_gecici_m1_8_on_or_before_2012_09_23_temporal_jurisdiction_barred"
          else
            Verdict.mkUndet (.missingFact "kanun6216_gecici_m1_8_finalization_date_unknown")
    let vStanding   := evalAymStanding f.standing
    let vSubject    := evalAymSubjectMatter r f.subjectMatter
    let vExhaust : Verdict :=
      if f.ordinaryRemediesExhausted || f.noOrdinaryRemedyExists then
        Verdict.mkSat
      else
        Verdict.mkViol "kanun6216_m45_2_ordinary_remedies_not_exhausted"
    let vDeadline   := evalAymDeadline f.remedyExhaustionNotificationOrLearningDate f.filingDate f.validExcuse
    let vDefectCure := evalAymDefectCure f.filingDate f.defectCure
    let vM48_2      := evalAymM48_2OpenTexture f.constitutionalImportance
                         f.fundamentalRightsScopeAndLimitsImportance
                         f.significantDisadvantage f.manifestlyIllFounded
    let vAbuse      := evalAymAbuseM51 f.abuseOfApplicationRightM51
    Verdict.andAll [vTemporal, vStanding, vSubject, vExhaust, vDeadline, vDefectCure, vM48_2, vAbuse]

/-! ### 6. Alt Sistem 4B: AYM tedbirinin 6 ayda kendiliginden kalkmasi (`6216 m. 49/5` & `Ictuzuk m. 73/4`)
    ve karar sinirlari (`6216 m. 50/1-2`) -/

/-- AYM tedbir hukumlerinin normatif kaynak ayrimi:
    kanun (`6216 m. 49/5`) ile ic duzenleme (`AYM Ictuzugu m. 73/4`) acikca ayrilir. -/
inductive InterimMeasureProvenance where
  | statutory6216M49_5
  | bylawsIctuzukM73_4
  | factualIndeterminacy
  deriving DecidableEq, Repr

/-- 6216 m. 49/5 & AYM Ictuzugu m. 73/4 tedbir karari yasam dongusu olgulari. -/
structure AymInterimMeasureFacts where
  measureOrderDate       : SimpleDate
  evaluationDate         : SimpleDate
  meritsDecisionRendered : Bool := false
  violationFoundOnMerits : Option Bool := none
  applicationDropped     : Bool := false
  /-- AYM Ictuzugu m. 73/4: tedbirin devami konusunda alinan yeni kararin tarihi.
      Verildigi her durumda takvim gecerliligi ve `measureOrderDate ≤ renewalDate` kronolojisi
      denetlenir; gecerli olmasi icin ilk 6 aylik pencere icinde alinmis olmalidir.
      Yenileme sonrasi ikinci 6 aylik otomatik dusum `HrReading.renewedMeasureAutoExpiresAfterSixMonths`
      parametrik yorum koordinatina baglidir. -/
  renewalDate            : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- 6216 m. 49/5 & AYM Ictuzugu m. 73/4 tedbir kararinin zamansal durumu. -/
inductive InterimMeasureStatus where
  /-- 6216 m. 49/5 (kanun): ilk 6 aylik sure icinde etkin. -/
  | activeWithinSixMonths
  /-- AYM Ictuzugu m. 73/4 (ictuzuk): ilk 6 ay icinde alinan gecerli yenileme karariyla etkin. -/
  | activeByRenewalIctuzukM73_4
  /-- 6216 m. 49/5 (kanun): 6 ay icinde esas karari veya gecerli yenileme olmadan kendiliginden kalkti. -/
  | lapsedAutomaticallySixMonths
  /-- AYM Ictuzugu m. 73/4 (ictuzuk): yenileme karari ilk 6 ay dolduktan sonra alindigi veya
      yenilenen 6 aylik sure de doldugu icin kalkti. -/
  | lapsedRenewalInvalidOrExpiredIctuzukM73_4
  /-- AYM Ictuzugu m. 73/4 (ictuzuk): ihlal edilmedigine veya dusmesine karar verildiginden kalkti. -/
  | lapsedUponNoViolationOrDropIctuzukM73_4
  /-- Esas kararinda ihlal tespit edilerek nihai hukme baglandi. -/
  | mergedIntoViolationJudgment
  /-- Esas karari verilmis ancak ihlal sonucu bilinmiyor (`violationFoundOnMerits = none`)
      veya tarih/yenileme kronolojisi gecersiz -> `.undet` (asla "ihlal yok" varsayilmaz). -/
  | undet (reason : String)
  deriving DecidableEq, Repr

/-- Tedbir durumunun kanun (`6216 m. 49/5`) ve ictuzuk (`m. 73/4`) kaynak ayrimi. -/
def InterimMeasureStatus.provenance : InterimMeasureStatus → InterimMeasureProvenance
  | .activeWithinSixMonths                      => .statutory6216M49_5
  | .lapsedAutomaticallySixMonths               => .statutory6216M49_5
  | .mergedIntoViolationJudgment                => .statutory6216M49_5
  | .activeByRenewalIctuzukM73_4                => .bylawsIctuzukM73_4
  | .lapsedRenewalInvalidOrExpiredIctuzukM73_4  => .bylawsIctuzukM73_4
  | .lapsedUponNoViolationOrDropIctuzukM73_4    => .bylawsIctuzukM73_4
  | .undet _                                    => .factualIndeterminacy

/-- 6216 m. 49/5 (kanun) & AYM Ictuzugu m. 73/4 (ictuzuk) tedbir yasam dongusu degerlendiricisi:
    - Gecersiz tarih veya ters kronoloji `.undet` doner.
    - `renewalDate = some rDate` verildiyse, ilk 6 ay icinde olunsa dahi takvim gecerliligi
      ve `measureOrderDate ≤ rDate` kronolojisi her zaman denetlenir; gecersizse `.undet` doner.
    - `meritsDecisionRendered = true` iken `violationFoundOnMerits = none` ise asla
      "ihlal bulunmadi" varsayimi yapilmaz; `.undet` doner.
    - Ilk 6 ay asildiginda `renewalDate` dogrulanir: ilk 6 ay penceresi icinde
      (`measureOrderDate ≤ renewalDate ≤ measureOrderDate + 6 ay`) alinmamis yenileme her
      okumada gecersizdir. Yenilemeden itibaren ikinci bir 6 aylik otomatik sona erme kurali
      `Ictuzuk m. 73/4` metninde acikca yazili olmadigindan `r.renewedMeasureAutoExpiresAfterSixMonths`
      parametrik yorum koordinatiyla ayrilir. -/
def evalAymInterimMeasureM49_5 (r : HrReading) (f : AymInterimMeasureFacts) : InterimMeasureStatus :=
  let renewalPreCheck : Option String :=
    match f.renewalDate with
    | none => none
    | some rDate =>
        if !isValidSimpleDate rDate then
          some "ictuzuk_m73_4_invalid_renewal_date"
        else if !dateLe f.measureOrderDate rDate then
          some "ictuzuk_m73_4_inconsistent_renewal_chronology"
        else
          none
  if !(isValidSimpleDate f.measureOrderDate && isValidSimpleDate f.evaluationDate &&
       dateLe f.measureOrderDate f.evaluationDate) then
    .undet "kanun6216_m49_5_invalid_date_or_chronology"
  else
    match renewalPreCheck with
    | some reason => .undet reason
    | none =>
        if f.applicationDropped then
          .lapsedUponNoViolationOrDropIctuzukM73_4
        else if f.meritsDecisionRendered then
          match f.violationFoundOnMerits with
          | some true  => .mergedIntoViolationJudgment
          | some false => .lapsedUponNoViolationOrDropIctuzukM73_4
          | none       => .undet "kanun6216_m49_5_merits_outcome_unknown"
        else
          let sixMonthLimit := addMonthsClamped f.measureOrderDate 6
          if dateLe f.evaluationDate sixMonthLimit then
            .activeWithinSixMonths
          else
            match f.renewalDate with
            | none => .lapsedAutomaticallySixMonths
            | some rDate =>
                if !dateLe rDate f.evaluationDate then
                  .undet "ictuzuk_m73_4_inconsistent_renewal_chronology"
                else if !dateLe rDate sixMonthLimit then
                  .lapsedRenewalInvalidOrExpiredIctuzukM73_4
                else if dateLe f.evaluationDate (addMonthsClamped rDate 6) then
                  .activeByRenewalIctuzukM73_4
                else if r.renewedMeasureAutoExpiresAfterSixMonths then
                  .lapsedRenewalInvalidOrExpiredIctuzukM73_4
                else
                  .activeByRenewalIctuzukM73_4

/-- Tedbir durumunu 4 degerli `Verdict` uzayina yansitir (`undet` -> `.undet`,
    etkin/nihai hukum -> `.sat`, kalkmis tedbir -> `.viol`). -/
def evalAymInterimMeasureM49_5Verdict (r : HrReading) (f : AymInterimMeasureFacts) : Verdict :=
  match evalAymInterimMeasureM49_5 r f with
  | .activeWithinSixMonths                     => Verdict.mkSat
  | .activeByRenewalIctuzukM73_4               => Verdict.mkSat
  | .mergedIntoViolationJudgment               => Verdict.mkSat
  | .lapsedAutomaticallySixMonths              => Verdict.mkViol "kanun6216_m49_5_lapsed_automatically_after_six_months"
  | .lapsedRenewalInvalidOrExpiredIctuzukM73_4 => Verdict.mkViol "ictuzuk_m73_4_renewal_invalid_or_expired"
  | .lapsedUponNoViolationOrDropIctuzukM73_4   => Verdict.mkViol "ictuzuk_m73_4_lapsed_upon_no_violation_or_drop"
  | .undet reason                              => Verdict.mkUndet (.missingFact reason)

/-- 6216 m. 50/1-2 kapsaminda AYM'den talep edilen veya kurulan hukum turleri. -/
inductive AymRemedyRequest where
  | declareViolationAndOrderRedress
  | referToCourtForRetrial
  | awardCompensationNoLegalInterestInRetrial
  | directGeneralCourtSuit
  | performExpediencyMeritReview
  | issueAdministrativeActOrAction
  deriving DecidableEq, Repr

/-- 6216 m. 50/1-2 esas inceleme baglami. -/
structure AymM50Context where
  violationEstablished            : Bool := true
  violationStemsFromCourtJudgment : Bool := false
  legalInterestInRetrial          : TriBool := .yes
  deriving DecidableEq, Repr

/-- 6216 m. 50/1-2 anayasal yetki siniri ve giderim degerlendiricisi.
    - Yerindelik denetimi ve idari eylem/islem niteliginde karar verilmesi (`m. 50/1` son cumle)
      ihlal saptanmis olsa dahi daima `.viol` doner.
    - Mahkeme kararindan kaynaklanan ihlalde yeniden yargilama icin dosya ilgili mahkemeye
      gonderilir (`m. 50/2`); hukuki yarar yoksa tazminat veya genel mahkeme yolu gosterilir. -/
def evalAymRemedyM50 (ctx : AymM50Context) (req : AymRemedyRequest) : Verdict :=
  match req with
  | .performExpediencyMeritReview =>
      Verdict.mkViol "kanun6216_m50_1_expediency_merit_review_prohibited"
  | .issueAdministrativeActOrAction =>
      Verdict.mkViol "kanun6216_m50_1_admin_act_creation_prohibited"
  | .declareViolationAndOrderRedress =>
      if ctx.violationEstablished then Verdict.mkSat
      else Verdict.mkViol "kanun6216_m50_1_no_violation_established"
  | .referToCourtForRetrial =>
      if !ctx.violationEstablished then
        Verdict.mkViol "kanun6216_m50_1_no_violation_established"
      else if !ctx.violationStemsFromCourtJudgment then
        Verdict.mkViol "kanun6216_m50_2_retrial_requires_court_judgment_source"
      else
        match ctx.legalInterestInRetrial with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "kanun6216_m50_2_no_legal_interest_in_retrial"
        | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m50_2_legal_interest_in_retrial"))
  | .awardCompensationNoLegalInterestInRetrial | .directGeneralCourtSuit =>
      if !ctx.violationEstablished then
        Verdict.mkViol "kanun6216_m50_1_no_violation_established"
      else if !ctx.violationStemsFromCourtJudgment then
        Verdict.mkSat
      else
        match ctx.legalInterestInRetrial with
        | .no      => Verdict.mkSat
        | .yes     => Verdict.mkViol "kanun6216_m50_2_retrial_takes_precedence_over_compensation"
        | .unknown => Verdict.mkUndet (.openTexture (.custom "kanun6216_m50_2_legal_interest_in_retrial"))

/-! ### 7. Alt Sistem 4C: AIHM karari sonrasi Turk yargilamanin yenilenmesi kopruleri
    (`5271 CMK m. 311/1-f, m. 311/2, Gecici m. 2, m. 331/4`,
     `2577 IYUK m. 53/1-i, m. 53/3, m. 8/3, m. 61`,
     `6100 HMK m. 375/1-i, m. 377/1-e, AYM E.2022/7 K.2022/79, m. 104, m. 443/2`) -/

/-- 5271 CMK m. 311/2 gecis siniri (`2003-02-04`). -/
def cmk311CutoffDate : SimpleDate := ⟨2003, 2, 4⟩

/-- 6459 sayili Kanun m. 21 (`CMK Gecici m. 2`): 15.06.2012 itibariyla Avrupa Konseyi
    Bakanlar Komitesi onunde icrasi denetlenmekte olma tarih esigi (`2012-06-15`). -/
def cmkTempArt2SupervisionDate : SimpleDate := ⟨2012, 6, 15⟩

/-- 6459 sayili Kanun m. 21 ile eklenen `5271 CMK Gecici m. 2` yururluk tarihi (`2013-04-30`, RG 28633). -/
def cmkTempArt2EffectiveDate : SimpleDate := ⟨2013, 4, 30⟩

/-- AYM E.2022/7, K.2022/79 kararinin Resmi Gazete yayim tarihi (`2022-07-01`):
    `6100 HMK m. 377/1`'deki 10 yillik kesin ust sinirin `m. 375/1-i` bendi yonunden iptali. -/
def aym2022_79AnnulmentDate : SimpleDate := ⟨2022, 7, 1⟩

/-- 5271 CMK m. 311/2 gecis kapsami + `CMK Gecici m. 2` (`6459/21`) degerlendiricisi:
    - Her dalda `ecthrApplicationDate = some appDate` verildiyse takvim gecerliligi ve
      `appDate ≤ ecthrFinalDate` kronolojisi zorunludur; aksi halde `.undet`.
    - `fallsUnderCmkTempArt2 = true` iken `ecthrFinalDate > 2012-06-15` ise 15.06.2012
      tarihinde Bakanlar Komitesi denetiminde bulunma kosuluyla celistiginden `.undet`.
    - `ecthrFinalDate ≤ 2003-02-04` ise (4.2.2003 tarihinde kesinlesmis karar) kapsamdadir (`.sat`).
    - `ecthrFinalDate > 2003-02-04` ise `ecthrApplicationDate` gerekir:
      - `some appDate` ve `2003-02-04 < appDate` ise kapsamdadir (`.sat`).
      - `some appDate` ve `appDate ≤ 2003-02-04` ise (`m. 311/2` boslugu):
        `fallsUnderCmkTempArt2 = true` (15.6.2012 itibariyla Bakanlar Komitesi onunde
        denetlenmekte olan kararlar, `6459/21`) ise `.sat`, aksi halde `.viol`.
      - `none` ise `fallsUnderCmkTempArt2 = true` degilse `.undet` doner. -/
def evalCmk311TransitionalScope (ecthrFinalDate : SimpleDate)
    (ecthrApplicationDate : Option SimpleDate) (fallsUnderCmkTempArt2 : Bool) : Verdict :=
  let appCheck : Option String :=
    match ecthrApplicationDate with
    | none => none
    | some appDate =>
        if !isValidSimpleDate appDate then
          some "cmk5271_m311_2_invalid_application_date"
        else if !dateLe appDate ecthrFinalDate then
          some "cmk5271_m311_2_application_after_finalization"
        else
          none
  match appCheck with
  | some reason => Verdict.mkUndet (.missingFact reason)
  | none =>
      if fallsUnderCmkTempArt2 && !dateLe ecthrFinalDate cmkTempArt2SupervisionDate then
        Verdict.mkUndet (.missingFact "cmk5271_gecici_m2_finalization_after_2012_06_15_supervision_date")
      else if dateLe ecthrFinalDate cmk311CutoffDate then
        Verdict.mkSat
      else
        match ecthrApplicationDate with
        | none =>
            if fallsUnderCmkTempArt2 then
              Verdict.mkSat
            else
              Verdict.mkUndet (.missingFact "cmk5271_m311_2_ecthr_application_date_required")
        | some appDate =>
            if dateLt cmk311CutoffDate appDate then
              Verdict.mkSat
            else if fallsUnderCmkTempArt2 then
              Verdict.mkSat
            else
              Verdict.mkViol "cmk5271_m311_2_gap_app_on_or_before_2003_02_04_final_after"

/-- 5271 CMK m. 311/1-f & m. 311/2 ceza yargilamasinin yenilenmesi olgulari. -/
structure CriminalRetrialFacts where
  instrument                          : TreatyInstrument := .echrJudgmentArt46
  /-- AIHM'ye basvuru tarihi (`CMK m. 311/2`: `ecthrFinalDate > 2003-02-04` ise zorunlu;
      verildigi her dalda `appDate ≤ ecthrFinalDate` kronolojisi denetlenir). -/
  ecthrApplicationDate                : Option SimpleDate := none
  ecthrFinalDate                      : SimpleDate
  retrialFilingDate                   : SimpleDate
  /-- `CMK Gecici m. 2` (`6459/21`): 15.6.2012 itibariyla Bakanlar Komitesi denetimindeki
      ihlal karari (`m. 311/2` uygulanmaz; `2013-04-30`..`2013-07-30` 3 aylik pencere). -/
  fallsUnderCmkTempArt2               : Bool := false
  /-- `CMK m. 311/1-f` (ihlal karari dali): ceza hukmunun bu aykiriliga dayanmasi. -/
  judgmentBasedOnViolation            : TriBool := .unknown
  /-- `7145 s.K. m. 19` (`CMK m. 311/1-f` dusme karari dali): dostane cozum veya tek tarafli
      deklarasyon uzerine verilen dusme kararinin yenilenmesi istenen hukme iliskin olmasi. -/
  strikeOutConcernsChallengedJudgment : TriBool := .unknown
  /-- `CMK m. 331/4`: adli tatile tabi islerde 20 Temmuz - 31 Agustos'a rastlayan sure
      3 Eylul'e uzar (tutuklu/ivedi islerde `false`). -/
  subjectToJudicialRecess             : Bool := true
  deriving DecidableEq, Repr

/-- 5271 CMK m. 311/1-f, m. 311/2, Gecici m. 2 & m. 331/4 degerlendiricisi. -/
def evalCriminalRetrialCmk311 (r : HrReading) (f : CriminalRetrialFacts) : Verdict :=
  let appPreCheck : Option String :=
    match f.ecthrApplicationDate with
    | none => none
    | some appDate =>
        if !isValidSimpleDate appDate then
          some "cmk5271_m311_2_invalid_application_date"
        else if !dateLe appDate f.ecthrFinalDate then
          some "cmk5271_m311_2_application_after_finalization"
        else
          none
  if !(isValidSimpleDate f.ecthrFinalDate && isValidSimpleDate f.retrialFilingDate) then
    Verdict.mkUndet (.missingFact "cmk5271_m311_1_f_invalid_calendar_date")
  else if !dateLe f.ecthrFinalDate f.retrialFilingDate then
    Verdict.mkUndet (.missingFact "cmk5271_m311_1_f_filing_before_ecthr_finalization")
  else
    match appPreCheck with
    | some reason => Verdict.mkUndet (.missingFact reason)
    | none =>
        if f.fallsUnderCmkTempArt2 && !dateLe f.ecthrFinalDate cmkTempArt2SupervisionDate then
          Verdict.mkUndet (.missingFact "cmk5271_gecici_m2_finalization_after_2012_06_15_supervision_date")
        else
          let vInst : Verdict :=
            if (evalTreatyInstrumentEffect r f.instrument).triggersTurkishStatutoryRetrial then
              Verdict.mkSat
            else
              Verdict.mkViol "cmk5271_m311_1_f_instrument_not_statutory_retrial_trigger"
          let vCausal : Verdict :=
            match f.instrument with
            | .echrJudgmentArt46 =>
                match f.judgmentBasedOnViolation with
                | .yes     => Verdict.mkSat
                | .no      => Verdict.mkViol "cmk5271_m311_1_f_judgment_not_based_on_violation"
                | .unknown => Verdict.mkUndet (.openTexture (.custom "cmk5271_m311_1_f_causal_link_assessment"))
            | .echrFriendlySettlement | .echrUnilateralDeclaration =>
                match f.strikeOutConcernsChallengedJudgment with
                | .yes     => Verdict.mkSat
                | .no      => Verdict.mkViol "cmk5271_m311_1_f_strike_out_does_not_concern_challenged_judgment"
                | .unknown => Verdict.mkUndet (.openTexture (.custom "cmk5271_m311_1_f_strike_out_nexus_assessment"))
            | _ => Verdict.mkSat
          let vScope := evalCmk311TransitionalScope f.ecthrFinalDate f.ecthrApplicationDate f.fallsUnderCmkTempArt2
          let isTempArt2Gap : Bool :=
            f.fallsUnderCmkTempArt2 && dateLt cmk311CutoffDate f.ecthrFinalDate &&
            (match f.ecthrApplicationDate with
             | some appDate => dateLe appDate cmk311CutoffDate
             | none         => true)
          let vTempArt2Inst : Verdict :=
            if isTempArt2Gap && f.instrument != .echrJudgmentArt46 then
              Verdict.mkViol "cmk5271_gecici_m2_requires_ecthr_violation_judgment"
            else
              Verdict.mkSat
          let vDeadline : Verdict :=
            if isTempArt2Gap then
              if !dateLe cmkTempArt2EffectiveDate f.retrialFilingDate then
                Verdict.mkViol "cmk5271_gecici_m2_filing_before_effective_date_2013_04_30"
              else
                let raw3m := addMonthsClamped cmkTempArt2EffectiveDate 3
                let afterRecess := applyJudicialRecess raw3m 3 f.subjectToJudicialRecess
                evalTrDeadlineWithGuards cmkTempArt2EffectiveDate f.retrialFilingDate afterRecess
                  "cmk5271_gecici_m2_three_month_window_expired"
                  "cmk5271_m311_1_f_religious_holiday_calendar_out_of_coverage"
            else
              let raw12m := addMonthsClamped f.ecthrFinalDate 12
              let afterRecess := applyJudicialRecess raw12m 3 f.subjectToJudicialRecess
              evalTrDeadlineWithGuards f.ecthrFinalDate f.retrialFilingDate afterRecess
                "cmk5271_m311_1_f_deadline_expired"
                "cmk5271_m311_1_f_religious_holiday_calendar_out_of_coverage"
          Verdict.andAll [vInst, vCausal, vScope, vTempArt2Inst, vDeadline]

/-- 2577 IYUK m. 53/1-i, m. 53/3, m. 8/3 & m. 61 idari yargilamanin yenilenmesi olgulari. -/
structure AdminRetrialFacts where
  instrument                          : TreatyInstrument := .echrJudgmentArt46
  ecthrFinalDate                      : SimpleDate
  retrialFilingDate                   : SimpleDate
  /-- `IYUK m. 53/1-i` (ihlal karari dali): hukmun AIHS/ek protokol ihlali suretiyle verilmesi. -/
  judgmentBasedOnViolation            : TriBool := .unknown
  /-- `7145 s.K. m. 4` (`IYUK m. 53/1-i` dusme karari dali): dostane cozum veya tek tarafli
      deklarasyon uzerine verilen dusme kararinin yenilenmesi istenen hukme iliskin olmasi. -/
  strikeOutConcernsChallengedJudgment : TriBool := .unknown
  /-- `IYUK m. 8/3 & m. 61`: calismaya ara vermeye (`20 Temmuz - 31 Agustos`) rastlayan
      sure 7 gun uzar (`7 Eylul`). -/
  subjectToJudicialRecess             : Bool := true
  deriving DecidableEq, Repr

/-- 2577 IYUK m. 53/1-i, m. 53/3, m. 8/3 & m. 61 degerlendiricisi. -/
def evalAdminRetrialIyuk53 (r : HrReading) (f : AdminRetrialFacts) : Verdict :=
  if !(isValidSimpleDate f.ecthrFinalDate && isValidSimpleDate f.retrialFilingDate) then
    Verdict.mkUndet (.missingFact "iyuk2577_m53_1_i_invalid_calendar_date")
  else if !dateLe f.ecthrFinalDate f.retrialFilingDate then
    Verdict.mkUndet (.missingFact "iyuk2577_m53_1_i_filing_before_ecthr_finalization")
  else
    let vInst : Verdict :=
      if (evalTreatyInstrumentEffect r f.instrument).triggersTurkishStatutoryRetrial then
        Verdict.mkSat
      else
        Verdict.mkViol "iyuk2577_m53_1_i_instrument_not_statutory_retrial_trigger"
    let vCausal : Verdict :=
      match f.instrument with
      | .echrJudgmentArt46 =>
          match f.judgmentBasedOnViolation with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "iyuk2577_m53_1_i_judgment_not_based_on_violation"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m53_1_i_causal_link_assessment"))
      | .echrFriendlySettlement | .echrUnilateralDeclaration =>
          match f.strikeOutConcernsChallengedJudgment with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "iyuk2577_m53_1_i_strike_out_does_not_concern_challenged_judgment"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m53_1_i_strike_out_nexus_assessment"))
      | _ => Verdict.mkSat
    let raw1y := addMonthsClamped f.ecthrFinalDate 12
    let afterRecess := applyJudicialRecess raw1y 7 f.subjectToJudicialRecess
    let vDeadline := evalTrDeadlineWithGuards f.ecthrFinalDate f.retrialFilingDate afterRecess
      "iyuk2577_m53_3_one_year_from_finalization_expired"
      "iyuk2577_m53_3_religious_holiday_calendar_out_of_coverage"
    Verdict.andAll [vInst, vCausal, vDeadline]

/-- 6100 HMK m. 375/1-i & m. 443/2 kapsaminda iade talebine konu karar turu.
    - `domesticArbitralAwardHmkM443`: `6100 HMK m. 443/2` acik lafzi uyarinca `m. 375/1-i`
      kapsamindaki tahkim/hakem kararlaridir (tum kabul edilen okumalarda uygundur);
      `6100 HMK m. 103/1-g` uyarinca tahkim isleri adli tatilde goruldugunden `m. 104`
      adli tatil uzamasi uygulanmaz.
    - `voluntaryArbitrationNonStateAttributed`: AIHM devlet isnadiyeti (voluntary vs
      statutory arbitration) doktrininin `HMK m. 443/2` kanuni yolundan ayrildigi durum. -/
inductive CivilDecisionKind where
  | courtJudgment
  | domesticArbitralAwardHmkM443
  | voluntaryArbitrationNonStateAttributed
  deriving DecidableEq, Repr

/-- 6100 HMK m. 375/1-i, m. 377/1-e (AYM E.2022/7, K.2022/79), m. 103/1-g, m. 104 & m. 443/2
    hukuk yargilamasinin iadesi olgulari. -/
structure CivilRetrialFacts where
  instrument                          : TreatyInstrument := .echrJudgmentArt46
  domesticFinalDate                   : SimpleDate
  ecthrNotificationDate               : SimpleDate
  retrialFilingDate                   : SimpleDate
  /-- Karar turu (`HMK m. 443/2` tahkim kararlari tum kabul edilen okumalarda `m. 375/1-i` kapsamindadir;
      `HMK m. 103/1-g` uyarinca tahkim isleri adli tatilde goruldugunden `m. 104` uzamasi uygulanmaz). -/
  decisionKind                        : CivilDecisionKind := .courtJudgment
  /-- `HMK m. 375/1-i` (ihlal karari dali): kararin AIHS/ek protokol ihlali suretiyle verilmesi. -/
  judgmentBasedOnViolation            : TriBool := .unknown
  /-- `7145 s.K. m. 18` (`HMK m. 375/1-i` dusme karari dali): dostane cozum veya tek tarafli
      deklarasyon uzerine verilen dusme kararinin yenilenmesi istenen hukme iliskin olmasi. -/
  strikeOutConcernsChallengedJudgment : TriBool := .unknown
  /-- `HMK m. 104`: mahkeme kararlarinda adli tatile (`20 Temmuz - 31 Agustos`) rastlayan sure
      7 Eylul'e uzar (`m. 103` kapsamindaki diger isler icin `false`; tahkim kararlarinda
      `HMK m. 103/1-g` geregi adli tatil uzamasi otomatik olarak devre disidir). -/
  subjectToJudicialRecess             : Bool := true
  deriving DecidableEq, Repr

/-- 6100 HMK m. 375/1-i, m. 377/1-e (AYM E.2022/7, K.2022/79, RG 2022-07-01),
    m. 103/1-g, m. 104 & m. 443/2 degerlendiricisi:
    - 3 takvim tarihinin gecerliligi ve `domesticFinalDate ≤ ecthrNotificationDate ≤ retrialFilingDate`
      kronolojisi denetlenir.
    - `HMK m. 443/2` kapsamindaki tahkim kararlari (`domesticArbitralAwardHmkM443`) tum
      kabul edilen okumalarda `m. 375/1-i` iade yolundan yararlanir; ancak `HMK m. 103/1-g`
      geregi tahkim isleri adli tatilde goruldugunden adli tatil uzamasi (`m. 104`) uygulanmaz.
    - `2022-07-01` ve sonrasi taleplerde `AYM E.2022/7, K.2022/79` iptali geregi 10 yillik
      kesin ust sinir uygulanmaz; yalniz AIHM tebliginden itibaren 3 aylik sure (+ `HMK m. 104`
      adli tatil, 2429 tatil ve 2020 salgin korumasi) uygulanir.
    - `2022-07-01` oncesi tarihsel taleplerde 3 ay ve 10 yil ust siniri birlikte denetlenir. -/
def evalCivilRetrialHmk375 (r : HrReading) (f : CivilRetrialFacts) : Verdict :=
  if !(isValidSimpleDate f.domesticFinalDate &&
       isValidSimpleDate f.ecthrNotificationDate &&
       isValidSimpleDate f.retrialFilingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m377_1_e_invalid_calendar_date")
  else if !(dateLe f.domesticFinalDate f.ecthrNotificationDate &&
            dateLe f.ecthrNotificationDate f.retrialFilingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m377_1_e_inconsistent_date_chronology")
  else
    let vInst : Verdict :=
      if (evalTreatyInstrumentEffect r f.instrument).triggersTurkishStatutoryRetrial then
        Verdict.mkSat
      else
        Verdict.mkViol "hmk6100_m375_1_i_instrument_not_statutory_retrial_trigger"
    let vCausal : Verdict :=
      match f.instrument with
      | .echrJudgmentArt46 =>
          match f.judgmentBasedOnViolation with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "hmk6100_m375_1_i_judgment_not_based_on_violation"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_m375_1_i_causal_link_assessment"))
      | .echrFriendlySettlement | .echrUnilateralDeclaration =>
          match f.strikeOutConcernsChallengedJudgment with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "hmk6100_m375_1_i_strike_out_does_not_concern_challenged_judgment"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_m375_1_i_strike_out_nexus_assessment"))
      | _ => Verdict.mkSat
    let vArb : Verdict :=
      match f.decisionKind with
      | .courtJudgment                => Verdict.mkSat
      | .domesticArbitralAwardHmkM443 => Verdict.mkSat
      | .voluntaryArbitrationNonStateAttributed =>
          match r.arbitralStateAttribution with
          | .hmkM443DirectStatutoryApplication =>
              Verdict.mkSat
          | .distinguishVoluntaryArbitrationStateAttribution =>
              Verdict.mkUndet (.openTexture (.custom "ecthr_voluntary_arbitration_state_attribution_doctrine"))
    let effectiveRecess : Bool :=
      match f.decisionKind with
      | .courtJudgment => f.subjectToJudicialRecess
      | .domesticArbitralAwardHmkM443 | .voluntaryArbitrationNonStateAttributed => false
    let raw3m := addMonthsClamped f.ecthrNotificationDate 3
    let afterRecess3m := applyJudicialRecess raw3m 7 effectiveRecess
    let v3m := evalTrDeadlineWithGuards f.ecthrNotificationDate f.retrialFilingDate afterRecess3m
      "hmk6100_m377_1_e_three_month_from_notification_expired"
      "hmk6100_m377_1_e_three_month_calendar_out_of_coverage"
    let v10y : Verdict :=
      if dateLe aym2022_79AnnulmentDate f.retrialFilingDate then
        Verdict.mkSat
      else
        let raw10y := addMonthsClamped f.domesticFinalDate 120
        let afterRecess10y := applyJudicialRecess raw10y 7 effectiveRecess
        evalTrDeadlineWithGuards f.domesticFinalDate f.retrialFilingDate afterRecess10y
          "hmk6100_m377_1_e_pre_2022_07_01_ten_year_cap_expired"
          "hmk6100_m377_1_e_ten_year_calendar_out_of_coverage"
    Verdict.andAll [vInst, vCausal, vArb, v3m, v10y]

/-! ### 8. Makine-kanitli evrensel ve hedefli teoremler (sifir acik kanit) -/

/-! #### 8.1 Yorum uzayi, oncul kokeni ve tarih guvenligi (N1) -/

/-- Parametrik yorum uzayi tam olarak `2^4 = 16` okumadan olusur. -/
theorem allHrReadings_count : allHrReadings.length = 16 := by decide

/-- Anayasa m. 148/3 ve 6216 m. 45/1 ile uyumlu kabul edilen 8 okuma vardir. -/
theorem admissibleHrReadings_count : admissibleHrReadings.length = 8 := by decide

/-- Tum kabul edilen okumalar AY ∩ AIHS ortak koruma alanini esas alir. -/
theorem admissibleHrReadings_all_strict_echr_scope :
    ∀ r ∈ admissibleHrReadings, r.aymM148_3Scope = .strictEchrJointScope := by
  intro r hr
  simp only [admissibleHrReadings, List.mem_filter, isAdmissibleReading, beq_iff_eq] at hr
  exact hr.2

/-- Oncul kokeni ayrimi: `aymM148_3Scope` metinsel, diger uc koordinat yorumsaldir. -/
theorem hrCoordinatePremiseKind_distinction :
    hrCoordinatePremiseKind .aymM148_3Scope = .textual ∧
    hrCoordinatePremiseKind .unHrcViewsDomesticWeight = .interpretive ∧
    hrCoordinatePremiseKind .arbitralStateAttribution = .interpretive ∧
    hrCoordinatePremiseKind .renewedMeasureAutoExpiresAfterSixMonths = .interpretive := by
  decide

/-- N1 tarih guvenligi: `0000-01-01` (sifir yili) ve `2026-02-30` gecersiz takvim tarihidir
    ve `evalHolidayGuardedDeadline` icinde daima `.undet` doner. -/
theorem invalid_year_zero_or_feb30_returns_undet :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    isValidSimpleDate ⟨2026, 2, 30⟩ = false ∧
    (evalHolidayGuardedDeadline ⟨0, 1, 1⟩ ⟨2026, 3, 1⟩ "exp" "cal").status = .undet ∧
    (evalHolidayGuardedDeadline ⟨2026, 2, 30⟩ ⟨2026, 3, 1⟩ "exp" "cal").status = .undet ∧
    (evalHolidayGuardedDeadline ⟨2026, 3, 1⟩ ⟨0, 1, 1⟩ "exp" "cal").status = .undet := by
  decide

/-- N1 1970-oncesi takvim guvenligi (evrensel): `rawDeadline.year < 1970` iken
    `evalHolidayGuardedDeadline` asla `nextBusinessDay` cagirmaz ve daima `.undet` doner. -/
theorem pre_1970_holiday_guarded_deadline_always_undet
    (filingDate rawDeadline : SimpleDate) (expiredCode calOutCode : String)
    (hPre : rawDeadline.year < 1970) :
    (evalHolidayGuardedDeadline filingDate rawDeadline expiredCode calOutCode).status = .undet := by
  have hSup : supportsBusinessDayCalendar rawDeadline = false := by
    simp [supportsBusinessDayCalendar, Nat.not_le.mpr hPre]
  unfold evalHolidayGuardedDeadline
  split
  · simp [Verdict.mkUndet]
  · simp [hSup, Verdict.mkUndet]

/-- N1 1970-oncesi somut regresyon (`03.01.1968` Carsamba -> `05.01.1968`):
    `Tatiller2429.daysBeforeYear` 1970 oncesini 0'a sabitlediginden hafta sonu uzamasi
    yapan hicbir fonksiyonda `03.01.1968` -> `05.01.1968` sahte `.sat` uretmez; daima `.undet` doner. -/
theorem pre_1970_dates_never_produce_spurious_sat_rollover :
    (evalHolidayGuardedDeadline ⟨1968, 1, 5⟩ ⟨1968, 1, 3⟩ "exp" "cal").status = .undet ∧
    (evalHolidayGuardedDeadline ⟨1968, 1, 5⟩ ⟨1968, 1, 3⟩ "exp" "cal").status ≠ .sat ∧
    (evalTrDeadlineWithGuards ⟨1967, 1, 3⟩ ⟨1968, 1, 5⟩ ⟨1968, 1, 3⟩ "exp" "cal").status = .undet ∧
    (evalAymDeadline ⟨1967, 12, 4⟩ ⟨1968, 1, 5⟩).status = .undet ∧
    (evalAymDefectCure ⟨1967, 12, 15⟩ {
      hasProceduralDefectNotice := true
      cureNoticeDate := ⟨1967, 12, 19⟩
      grantedCureDays := 15
      defectCuredDate := some ⟨1968, 1, 5⟩
    }).status = .undet := by
  decide

/-! #### 8.2 Askidan muaf cekirdek haklarin belge-bazli haritasi ve `AY m. 15/2` / `AIHS m. 2/2` ayrimi (M1) -/

/-- M1 belge uyeligi dogrulugu: uc belge ortak kesisimi (`rightToLife`, `torture`, `nullaPoena`),
    `AY m. 15/2`-ozgul (`bodilyAndSpiritualIntegrity`, `presumptionOfInnocence`),
    `ICCPR m. 4/2`-ozgul (`debt`, `personBeforeLaw`) ve sozlesme cifti (`slavery`) acikca ayrilir. -/
theorem core_right_instrument_membership_exact :
    (CoreRightKind.rightToLife.nonDerogableMembership).inThreeInstrumentIntersection = true ∧
    (CoreRightKind.prohibitionOfTortureAndIllTreatment.nonDerogableMembership).inThreeInstrumentIntersection = true ∧
    (CoreRightKind.nonRetroactivityOfCrimesAndPenalties.nonDerogableMembership).inThreeInstrumentIntersection = true ∧
    (CoreRightKind.bodilyAndSpiritualIntegrity.nonDerogableMembership) = ⟨true, false, false, false⟩ ∧
    (CoreRightKind.prohibitionOfSlavery.nonDerogableMembership) = ⟨false, true, true, false⟩ ∧
    (CoreRightKind.freedomFromImprisonmentForDebtIccpr11.nonDerogableMembership) = ⟨false, false, true, false⟩ ∧
    (CoreRightKind.recognitionAsPersonBeforeLawIccpr16.nonDerogableMembership) = ⟨false, false, true, false⟩ ∧
    (CoreRightKind.freedomOfThoughtConscienceReligionIccpr18.nonDerogableMembership) = ⟨true, false, true, false⟩ ∧
    CoreRightKind.bodilyAndSpiritualIntegrity.isNonDerogableCore = true ∧
    CoreRightKind.freedomFromImprisonmentForDebtIccpr11.isNonDerogableCore = true ∧
    CoreRightKind.recognitionAsPersonBeforeLawIccpr16.isNonDerogableCore = true ∧
    CoreRightKind.freedomOfThoughtConscienceReligionIccpr18.isNonDerogableCore = true := by
  decide

/-- Evrensel cekirdek hak degismezi: hangi okuma ve hangi rejim (olagan, savas,
    seferberlik, OHAL) gecerli olursa olsun, cekirdek hakka yonelik askiya alma veya
    hukuka aykiri mudahale daima `.viol` doner. -/
theorem core_right_derogation_always_viol_across_all_readings_and_regimes
    (r : HrReading) (f : CoreRightMeasureFacts)
    (hInt : f.isDerogationOrUnlawfulInterference = true)
    (hCore : f.rightKind.isNonDerogableCore = true) :
    (evalCoreRightMeasure r f).status = .viol := by
  simp [evalCoreRightMeasure, hInt, hCore, Verdict.mkViol]

/-- M1: `AY m. 15/2` / `AIHS m. 15/2` hukuka uygun savas fiili veya `AIHS m. 2/2` istisnasi
    askiya almadan acikca ayrilir (`isDerogationOrUnlawfulInterference = false` ile `.yes` -> `.sat`,
    `.unknown` -> `.undet`, buna karsilik askiya alma `= true` iken daima `.viol`). -/
theorem right_to_life_lawful_war_exception_distinct_from_derogation (r : HrReading) :
    (evalCoreRightMeasure r {
      rightKind := .rightToLife
      regime := .war
      isDerogationOrUnlawfulInterference := false
      lawfulArticle2Exception := .yes
    }).status = .sat ∧
    (evalCoreRightMeasure r {
      rightKind := .rightToLife
      regime := .war
      isDerogationOrUnlawfulInterference := false
      lawfulArticle2Exception := .unknown
    }).status = .undet ∧
    (evalCoreRightMeasure r {
      rightKind := .rightToLife
      regime := .war
      isDerogationOrUnlawfulInterference := true
      lawfulArticle2Exception := .no
    }).status = .viol := by
  simp [evalCoreRightMeasure, CoreRightKind.isNonDerogableCore,
    CoreRightKind.nonDerogableMembership, NonDerogableMembership.isNonDerogableInTurkey,
    Verdict.mkSat, Verdict.mkUndet, Verdict.mkViol]

/-- OHAL rejiminde dahi yasam hakki askiya alinamaz. -/
theorem ohal_cannot_derogate_right_to_life (r : HrReading) (f : CoreRightMeasureFacts)
    (hRight : f.rightKind = .rightToLife)
    (hReg : f.regime = .stateOfEmergency)
    (hInt : f.isDerogationOrUnlawfulInterference = true) :
    (evalCoreRightMeasure r f).status = .viol := by
  have _ := hReg
  apply core_right_derogation_always_viol_across_all_readings_and_regimes r f hInt
  simp [hRight, CoreRightKind.isNonDerogableCore, CoreRightKind.nonDerogableMembership,
    NonDerogableMembership.isNonDerogableInTurkey]

/-- OHAL rejiminde dahi maddi/manevi butunluk ve iskence yasagi askiya alinamaz. -/
theorem ohal_cannot_derogate_torture_or_bodily_integrity (r : HrReading) (f : CoreRightMeasureFacts)
    (hRight : f.rightKind = .prohibitionOfTortureAndIllTreatment ∨ f.rightKind = .bodilyAndSpiritualIntegrity)
    (hReg : f.regime = .stateOfEmergency)
    (hInt : f.isDerogationOrUnlawfulInterference = true) :
    (evalCoreRightMeasure r f).status = .viol := by
  have _ := hReg
  apply core_right_derogation_always_viol_across_all_readings_and_regimes r f hInt
  rcases hRight with h | h <;>
    simp [h, CoreRightKind.isNonDerogableCore, CoreRightKind.nonDerogableMembership,
      NonDerogableMembership.isNonDerogableInTurkey]

/-- Savas halinde dahi kolelik yasagi ve suc/cezalarin gecmise yurumezligi askiya alinamaz. -/
theorem war_cannot_derogate_slavery_or_nulla_poena (r : HrReading) (f : CoreRightMeasureFacts)
    (hRight : f.rightKind = .prohibitionOfSlavery ∨ f.rightKind = .nonRetroactivityOfCrimesAndPenalties)
    (hReg : f.regime = .war)
    (hInt : f.isDerogationOrUnlawfulInterference = true) :
    (evalCoreRightMeasure r f).status = .viol := by
  have _ := hReg
  apply core_right_derogation_always_viol_across_all_readings_and_regimes r f hInt
  rcases hRight with h | h <;>
    simp [h, CoreRightKind.isNonDerogableCore, CoreRightKind.nonDerogableMembership,
      NonDerogableMembership.isNonDerogableInTurkey]

/-- AY m. 15/2 & UN HRC GC No. 29: OHAL veya seferberlikte masumiyet karinesi askiya alinamaz. -/
theorem ohal_cannot_derogate_presumption_of_innocence (r : HrReading) (f : CoreRightMeasureFacts)
    (hRight : f.rightKind = .presumptionOfInnocence)
    (hInt : f.isDerogationOrUnlawfulInterference = true) :
    (evalCoreRightMeasure r f).status = .viol := by
  apply core_right_derogation_always_viol_across_all_readings_and_regimes r f hInt
  simp [hRight, CoreRightKind.isNonDerogableCore, CoreRightKind.nonDerogableMembership,
    NonDerogableMembership.isNonDerogableInTurkey]

/-- AY m. 15/2 & ICCPR m. 19/1 (`UN HRC GC No. 34`): dusunce ve kanaat ozgurlugunun ic alani
    (forum internum) hicbir rejimde, hicbir olcululuk iddiasiyla ve hicbir okumada istisna kabul etmez. -/
theorem gc34_forum_internum_opinion_absolute_no_exception
    (r : HrReading) (reg : EmergencyRegime) (p i l a n : TriBool) (e : Bool) :
    (evalCoreRightMeasure r {
      rightKind := .freedomOfConscienceAndOpinionForumInternum
      regime := reg
      isDerogationOrUnlawfulInterference := true
      emergencyProportionality := p
      internationalLawObligationsMet := i
      prescribedByLaw := l
      legitimateAim := a
      democraticNecessityProportional := n
      violatesEssenceOfRight := e
    }).status = .viol := by
  simp [evalCoreRightMeasure, CoreRightKind.isNonDerogableCore,
    CoreRightKind.nonDerogableMembership, NonDerogableMembership.isNonDerogableInTurkey,
    Verdict.mkViol]

/-- OHAL altinda askiya alinabilir hakta olcululuk `.unknown` iken sonuc `.undet` kalir. -/
theorem ohal_derogable_right_unknown_proportionality_preserves_undet
    (r : HrReading) (f : CoreRightMeasureFacts)
    (hInt : f.isDerogationOrUnlawfulInterference = true)
    (hDerog : f.rightKind.isNonDerogableCore = false)
    (hExt : f.regime.isExtraordinary = true)
    (hProp : f.emergencyProportionality = .unknown)
    (hIntl : f.internationalLawObligationsMet = .yes) :
    (evalCoreRightMeasure r f).status = .undet := by
  simp [evalCoreRightMeasure, hInt, hDerog, hExt, hProp, hIntl,
    Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- OHAL altinda askiya alinabilir hakta milletlerarasi yukumluluk `.unknown` iken sonuc `.undet` kalir. -/
theorem ohal_derogable_right_unknown_intl_obligations_preserves_undet
    (r : HrReading) (f : CoreRightMeasureFacts)
    (hInt : f.isDerogationOrUnlawfulInterference = true)
    (hDerog : f.rightKind.isNonDerogableCore = false)
    (hExt : f.regime.isExtraordinary = true)
    (hProp : f.emergencyProportionality = .yes)
    (hIntl : f.internationalLawObligationsMet = .unknown) :
    (evalCoreRightMeasure r f).status = .undet := by
  simp [evalCoreRightMeasure, hInt, hDerog, hExt, hProp, hIntl,
    Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- OHAL altinda askiya alinabilir hakta olcululuk veya milletlerarasi yukumluluk `.no` ise `.viol`. -/
theorem ohal_derogable_right_breach_is_viol
    (r : HrReading) (f : CoreRightMeasureFacts)
    (hInt : f.isDerogationOrUnlawfulInterference = true)
    (hDerog : f.rightKind.isNonDerogableCore = false)
    (hExt : f.regime.isExtraordinary = true)
    (hFail : f.emergencyProportionality = .no ∨ f.internationalLawObligationsMet = .no) :
    (evalCoreRightMeasure r f).status = .viol := by
  rcases hFail with hp | hi
  · cases hi' : f.internationalLawObligationsMet <;>
      simp [evalCoreRightMeasure, hInt, hDerog, hExt, hp, hi',
        Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases hp' : f.emergencyProportionality <;>
      simp [evalCoreRightMeasure, hInt, hDerog, hExt, hp', hi,
        Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- OHAL altinda askiya alinabilir hakta her iki sart da `.yes` ise `.sat`. -/
theorem ohal_derogable_right_both_prongs_yes_is_sat
    (r : HrReading) (f : CoreRightMeasureFacts)
    (hInt : f.isDerogationOrUnlawfulInterference = true)
    (hDerog : f.rightKind.isNonDerogableCore = false)
    (hExt : f.regime.isExtraordinary = true)
    (hProp : f.emergencyProportionality = .yes)
    (hIntl : f.internationalLawObligationsMet = .yes) :
    (evalCoreRightMeasure r f).status = .sat := by
  simp [evalCoreRightMeasure, hInt, hDerog, hExt, hProp, hIntl,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- Olagan donemde `expressionForumExternum`: demokratik gereklilik `.unknown` iken `.undet` korunur. -/
theorem expression_forum_externum_normal_order_open_texture_undet (r : HrReading) :
    (evalCoreRightMeasure r {
      rightKind := .expressionForumExternum
      regime := .normalOrder
      isDerogationOrUnlawfulInterference := true
      prescribedByLaw := .yes
      legitimateAim := .yes
      democraticNecessityProportional := .unknown
    }).status = .undet := by
  simp [evalCoreRightMeasure, CoreRightKind.isNonDerogableCore,
    CoreRightKind.nonDerogableMembership, NonDerogableMembership.isNonDerogableInTurkey,
    EmergencyRegime.isExtraordinary, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- Olagan donemde `expressionForumExternum`: herhangi bir sart `.no` veya oze dokunma varsa `.viol`. -/
theorem expression_forum_externum_normal_order_missing_prong_viol
    (r : HrReading) (law aim nec : TriBool) (ess : Bool)
    (hFail : law = .no ∨ aim = .no ∨ nec = .no ∨ ess = true) :
    (evalCoreRightMeasure r {
      rightKind := .expressionForumExternum
      regime := .normalOrder
      isDerogationOrUnlawfulInterference := true
      prescribedByLaw := law
      legitimateAim := aim
      democraticNecessityProportional := nec
      violatesEssenceOfRight := ess
    }).status = .viol := by
  cases law <;> cases aim <;> cases nec <;> cases ess <;>
    simp_all [evalCoreRightMeasure, CoreRightKind.isNonDerogableCore,
      CoreRightKind.nonDerogableMembership, NonDerogableMembership.isNonDerogableInTurkey,
      EmergencyRegime.isExtraordinary, Verdict.andAll, Verdict.and,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- Olagan donemde `expressionForumExternum`: uc sart `.yes` ve oze dokunma yoksa `.sat`. -/
theorem expression_forum_externum_normal_order_all_prongs_sat (r : HrReading) :
    (evalCoreRightMeasure r {
      rightKind := .expressionForumExternum
      regime := .normalOrder
      isDerogationOrUnlawfulInterference := true
      prescribedByLaw := .yes
      legitimateAim := .yes
      democraticNecessityProportional := .yes
      violatesEssenceOfRight := false
    }).status = .sat := by
  simp [evalCoreRightMeasure, CoreRightKind.isNonDerogableCore,
    CoreRightKind.nonDerogableMembership, NonDerogableMembership.isNonDerogableInTurkey,
    EmergencyRegime.isExtraordinary, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-! #### 8.3 Sozlesme organlarinin baglayiciligi, dostane cozum vs tek tarafli deklarasyon (M4) ve `AY m. 90/5` -/

/-- BM Insan Haklari Komitesi bireysel gorusleri (`OP-ICCPR m. 5`, `GC No. 33`) hicbir
    okumada AIHS m. 46 baglayici mahkeme karari veya kanuni yargilamanin yenilenmesi
    sebebiyle ozdeslestirilmez. -/
theorem un_hrc_views_never_conflated_with_ecthr_binding_judgment (r : HrReading) :
    (evalTreatyInstrumentEffect r .unHrcIndividualViewsOpArt5).legallyBindingOnState = false ∧
    (evalTreatyInstrumentEffect r .unHrcIndividualViewsOpArt5).triggersTurkishStatutoryRetrial = false ∧
    (evalTreatyInstrumentEffect r .echrJudgmentArt46).legallyBindingOnState = true ∧
    (evalTreatyInstrumentEffect r .echrJudgmentArt46).triggersTurkishStatutoryRetrial = true := by
  simp [evalTreatyInstrumentEffect]

/-- M4: AIHM dostane cozumu (`AIHS m. 39`, rizai) ile tek tarafli deklarasyon uzerine
    dusme karari (`AIHS m. 37/1-c`, rizai olmayan) ikisi de Turk kanunlarinda yargilamanin
    yenilenmesi sebebidir, ancak hukuki nitelik ve riza acisindan acikca ayrilir. -/
theorem ecthr_friendly_settlement_distinct_from_unilateral_declaration (r : HrReading) :
    (evalTreatyInstrumentEffect r .echrFriendlySettlement).triggersTurkishStatutoryRetrial = true ∧
    (evalTreatyInstrumentEffect r .echrFriendlySettlement).isConsensualResolution = true ∧
    (evalTreatyInstrumentEffect r .echrFriendlySettlement).bindingness = .consensualFriendlySettlementWithRetrialBridge ∧
    (evalTreatyInstrumentEffect r .echrUnilateralDeclaration).triggersTurkishStatutoryRetrial = true ∧
    (evalTreatyInstrumentEffect r .echrUnilateralDeclaration).isConsensualResolution = false ∧
    (evalTreatyInstrumentEffect r .echrUnilateralDeclaration).bindingness = .nonConsensualUnilateralDeclStrikeOutWithRetrialBridge := by
  simp [evalTreatyInstrumentEffect]

/-- BM HRC m. 40 sonuc gozlemleri ve Genel Yorumlar hukuken baglayici degildir ve
    kanuni yargilamanin yenilenmesi dogurmaz. -/
theorem un_hrc_concluding_observations_and_gc_non_binding (r : HrReading) :
    (evalTreatyInstrumentEffect r .unHrcConcludingObservationsArt40).legallyBindingOnState = false ∧
    (evalTreatyInstrumentEffect r .unHrcConcludingObservationsArt40).triggersTurkishStatutoryRetrial = false ∧
    (evalTreatyInstrumentEffect r .unHrcGeneralComment).legallyBindingOnState = false ∧
    (evalTreatyInstrumentEffect r .unHrcGeneralComment).triggersTurkishStatutoryRetrial = false := by
  simp [evalTreatyInstrumentEffect]

/-- BM HRC gorusleri icin iki yorum koordinati idari degerlendirme yukunde ayrilir; ancak
    ikisinde de kanuni yargilamanin yenilenmesi tetiklenmez. -/
theorem un_hrc_views_reading_split_never_grants_retrial
    (s : AymScopeReading) (a : ArbitralStateAttributionReading) (rm : Bool) :
    (evalTreatyInstrumentEffect ⟨.strictStatutoryOnly, s, a, rm⟩ .unHrcIndividualViewsOpArt5).administrativeRemediationDuty = false ∧
    (evalTreatyInstrumentEffect ⟨.goodFaithAdministrativeConsideration, s, a, rm⟩ .unHrcIndividualViewsOpArt5).administrativeRemediationDuty = true ∧
    (evalTreatyInstrumentEffect ⟨.goodFaithAdministrativeConsideration, s, a, rm⟩ .unHrcIndividualViewsOpArt5).triggersTurkishStatutoryRetrial = false := by
  simp [evalTreatyInstrumentEffect]

/-- 2709 AY m. 90/5: usulune gore yururluge konulmus temel hak andlasmasi catisan kanun
    hukmune ustundur; catisan kanunun uygulanmasi `.viol` uretir. -/
theorem ay_m90_5_fundamental_rights_treaty_prevails_over_conflicting_statute
    (f : AyM90_5ConflictFacts)
    (hEff : f.treatyDulyPutIntoEffect = true)
    (hSub : f.subject = .fundamentalRightsAndFreedoms)
    (hConf : f.conflictsWithDomesticStatute = true) :
    evalAyM90_5Hierarchy f = .treatyProvisionsPrevail ∧
    (evalAyM90_5CourtCompliance f true).status = .viol ∧
    (evalAyM90_5CourtCompliance f false).status = .sat := by
  simp [evalAyM90_5Hierarchy, evalAyM90_5CourtCompliance, hEff, hSub, hConf,
    Verdict.mkViol, Verdict.mkSat]

/-- 2709 AY m. 90/5: temel hak ve ozgurluklere iliskin olmayan teknik andlasmalarda
    genel `lex posterior / lex specialis` kurali uygulanir. -/
theorem ay_m90_5_non_fundamental_treaty_uses_ordinary_conflict_rule :
    evalAyM90_5Hierarchy {
      treatyDulyPutIntoEffect := true
      subject := .nonFundamentalRightsTechnicalMatter
      conflictsWithDomesticStatute := true
    } = .ordinaryLexPosteriorOrSpecialis := by
  decide

/-! #### 8.4 AIHM kabul edilebilirlik (`AIHS m. 35`, `15 No.lu Protokol`, M2, M3, M6) -/

/-- AIHM basvurusunda gecersiz takvim tarihi daima `.undet` doner. -/
theorem ecthr_invalid_calendar_date_returns_undet (f : EcthrApplicationFacts)
    (hInv : isValidSimpleDate f.finalDomesticDecisionDate = false ∨ isValidSimpleDate f.applicationDate = false) :
    (evalEcthrAdmissibility f).status = .undet := by
  rcases hInv with h1 | h2
  · simp [evalEcthrAdmissibility, h1, Verdict.mkUndet]
  · simp [evalEcthrAdmissibility, h2, Verdict.mkUndet]

/-- AIHM basvurusunda basvuru tarihi sure baslangicindan onceyse (ters kronoloji) `.undet` doner. -/
theorem ecthr_inverted_chronology_returns_undet (f : EcthrApplicationFacts)
    (hVal1 : isValidSimpleDate f.finalDomesticDecisionDate = true)
    (hVal2 : isValidSimpleDate f.applicationDate = true)
    (hNoNotif : f.notificationOrLearningDate = none)
    (hInv : dateLe f.finalDomesticDecisionDate f.applicationDate = false) :
    (evalEcthrAdmissibility f).status = .undet := by
  simp [evalEcthrAdmissibility, hVal1, hVal2, hNoNotif, hInv, Verdict.mkUndet]

/-- 15 No.lu Protokol oncesi kesinlesmis ic hukuk kararlarinda (`< 2022-02-01`) AIHM suresi 6 aydir. -/
theorem ecthr_protocol15_pre_cutoff_uses_six_months (d : SimpleDate)
    (hPre : dateLe protocol15CutoffDate d = false) :
    ecthrDeadlineMonths d = 6 := by
  simp [ecthrDeadlineMonths, hPre]

/-- 15 No.lu Protokol gecis tarihi ve sonrasinda (`≥ 2022-02-01`) AIHM suresi 4 aydir. -/
theorem ecthr_protocol15_on_or_after_cutoff_uses_four_months (d : SimpleDate)
    (hPost : dateLe protocol15CutoffDate d = true) :
    ecthrDeadlineMonths d = 4 := by
  simp [ecthrDeadlineMonths, hPost]

/-- 15 No.lu Protokol kesim siniri (`2022-01-31` vs `2022-02-01`) ve M2 teblig/ogrenme saati:
    - `2022-01-31` kesinlesme (6 ay -> `2022-07-31`): `2022-07-15` basvurusu `.sat`.
    - `2022-02-01` kesinlesme (4 ay), teblig ayni gunse (`2022-06-01`): `2022-06-10` `.viol`.
    - `2022-02-01` kesinlesme (4 ay), teblig `2022-02-15` ise (`2022-06-15`): `2022-06-10` `.sat`! -/
theorem ecthr_protocol15_boundary_and_notification_clock_start :
    ecthrDeadlineMonths ⟨2022, 1, 31⟩ = 6 ∧
    ecthrDeadlineDate ⟨2022, 1, 31⟩ = ⟨2022, 7, 31⟩ ∧
    ecthrDeadlineMonths ⟨2022, 2, 1⟩ = 4 ∧
    ecthrDeadlineDate ⟨2022, 2, 1⟩ = ⟨2022, 6, 1⟩ ∧
    ecthrDeadlineDate ⟨2022, 2, 1⟩ (some ⟨2022, 2, 15⟩) = ⟨2022, 6, 15⟩ ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2022, 1, 31⟩
      applicationDate := ⟨2022, 7, 15⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .sat ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2022, 2, 1⟩
      applicationDate := ⟨2022, 6, 10⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .viol ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2022, 2, 1⟩
      notificationOrLearningDate := some ⟨2022, 2, 15⟩
      applicationDate := ⟨2022, 6, 10⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .sat := by
  decide

private theorem andAll_status_viol_of_head_viol (v : Verdict) (vs : List Verdict)
    (hv : v.status = .viol) (hNoConf : ∀ x ∈ vs, x.status ≠ .conf) :
    (Verdict.andAll (v :: vs)).status = .viol := by
  have hfold : ∀ (acc : Verdict) (l : List Verdict),
      acc.status = .viol → (∀ x ∈ l, x.status ≠ .conf) →
      (l.foldl Verdict.and acc).status = .viol := by
    intro acc l
    induction l generalizing acc with
    | nil =>
        intro hacc _; exact hacc
    | cons x xs ih =>
        intro hacc hxnc
        apply ih
        · have hx : x.status ≠ .conf := hxnc x (List.mem_cons_self ..)
          cases hxs : x.status <;> simp_all [Verdict.and, statusAnd]
        · intro y hy; exact hxnc y (List.mem_cons_of_mem _ hy)
  exact hfold v vs hv hNoConf

private theorem andAll_status_viol_of_mem_viol (vs : List Verdict)
    (hMem : ∃ v ∈ vs, v.status = .viol) (hNoConf : ∀ x ∈ vs, x.status ≠ .conf) :
    (Verdict.andAll vs).status = .viol := by
  cases vs with
  | nil =>
      rcases hMem with ⟨_, hm, _⟩; cases hm
  | cons a as =>
      have hfold : ∀ (acc : Verdict) (l : List Verdict),
          acc.status ≠ .conf → (∀ x ∈ l, x.status ≠ .conf) →
          (acc.status = .viol ∨ ∃ v ∈ l, v.status = .viol) →
          (l.foldl Verdict.and acc).status = .viol := by
        intro acc l
        induction l generalizing acc with
        | nil =>
            intro _ _ hor
            rcases hor with ha | ⟨_, hm, _⟩
            · exact ha
            · cases hm
        | cons x xs ih =>
            intro hacc hnc hor
            have hx : x.status ≠ .conf := hnc x (List.mem_cons_self ..)
            have hstepNc : (Verdict.and acc x).status ≠ .conf := by
              cases ha' : acc.status <;> cases hx' : x.status <;>
                simp_all [Verdict.and, statusAnd]
            apply ih (Verdict.and acc x) hstepNc
              (fun y hy => hnc y (List.mem_cons_of_mem _ hy))
            rcases hor with ha | ⟨v, hv, hvs⟩
            · left
              cases hx' : x.status <;> simp_all [Verdict.and, statusAnd]
            · simp only [List.mem_cons] at hv
              rcases hv with rfl | hxs
              · left
                cases ha' : acc.status <;> simp_all [Verdict.and, statusAnd]
              · right; exact ⟨v, hxs, hvs⟩
      apply hfold a as (hNoConf a (List.mem_cons_self ..))
        (fun y hy => hNoConf y (List.mem_cons_of_mem _ hy))
      rcases hMem with ⟨v, hv, hvs⟩
      simp only [List.mem_cons] at hv
      rcases hv with rfl | has
      · left; exact hvs
      · right; exact ⟨v, has, hvs⟩

/-- AIHS m. 35/1: ic hukuk yollari tuketilmeden (ve etkin yol yoklugu bulunmadan) yapilan
    gecerli tarihli AIHM basvurusu daima `.viol` doner. -/
theorem ecthr_unexhausted_remedies_always_viol (f : EcthrApplicationFacts)
    (hVal1 : isValidSimpleDate f.finalDomesticDecisionDate = true)
    (hVal2 : isValidSimpleDate f.applicationDate = true)
    (hNoNotif : f.notificationOrLearningDate = none)
    (hOrd : dateLe f.finalDomesticDecisionDate f.applicationDate = true)
    (hUnex : f.exhaustedDomesticRemedies = false)
    (hRem : f.noEffectiveDomesticRemedyExists = false) :
    (evalEcthrAdmissibility f).status = .viol := by
  simp only [evalEcthrAdmissibility, hVal1, hVal2, hNoNotif, hOrd, hUnex, hRem,
    Option.getD_none, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
  apply andAll_status_viol_of_head_viol
  · rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkUndet]
        · split <;> simp [Verdict.mkViol]
    · split <;> simp [Verdict.mkSat, Verdict.mkViol]
    · split
      · simp [Verdict.mkSat]
      · cases f.containsRelevantNewInformation <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases f.incompatibleWithConventionM35_3_a <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases f.manifestlyIllFounded <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases f.significantDisadvantage <;> cases f.respectForHumanRightsRequiresExam <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- M3: `AIHS m. 35/2-b` ayni konu engeli "ilgili yeni bilgi" (`.yes`) varsa kalkar (`.sat`),
    `.unknown` iken `.undet` korunur, `.no` iken `.viol` doner; `AIHS m. 35/3-a` Sozlesmeyle
    bagdasmazlik `.yes` ise `.viol`, `.unknown` ise `.undet` doner. -/
theorem ecthr_m35_2_b_new_info_and_m35_3_a_incompatibility :
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      sameMatterAlreadySubmitted := true
      containsRelevantNewInformation := .yes
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .sat ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      sameMatterAlreadySubmitted := true
      containsRelevantNewInformation := .unknown
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .undet ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      sameMatterAlreadySubmitted := true
      containsRelevantNewInformation := .no
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .viol ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      incompatibleWithConventionM35_3_a := .yes
      significantDisadvantage := .yes
    }).status = .viol ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      incompatibleWithConventionM35_3_a := .unknown
      significantDisadvantage := .yes
    }).status = .undet := by
  decide

/-- AIHS m. 35/3-b: tum kesin kapilar gectiginde `significantDisadvantage` ve insan haklari
    guvencesi `.unknown` iken acik doku `.undet` korunur. -/
theorem ecthr_unknown_significant_disadvantage_preserves_undet :
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      incompatibleWithConventionM35_3_a := .no
    }).status = .undet := by
  decide

/-- AIHS m. 35/3-b guvence klozu: onemli zarar `.no` olsa bile insan haklarina saygi
    esas incelemeyi gerektiriyorsa (`.yes`) basvuru bu kapidan `.sat` gecer. -/
theorem ecthr_hr_safeguard_overrides_no_significant_disadvantage :
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2025, 1, 10⟩
      applicationDate := ⟨2025, 3, 15⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .no
      respectForHumanRightsRequiresExam := .yes
    }).status = .sat := by
  decide

/-- M6 (`Hajili/Azerbaycan` AIHM 2020 salgin penceresi `2020-03-16`..`2020-06-15`):
    - `2020-01-15` kesinlesme (ham bitis `2020-07-15`) icin ne baslangic ne ham bitis salgin
      penceresine rastladigindan `2020-07-20` basvurusu `.viol` doner (sahte `.undet` degil).
    - Baslangici pencere icinde (`2020-04-01`, bitis `2020-10-01`, basvuru `2020-11-01`) -> `.undet`.
    - Ham bitisi pencere icinde (`2019-10-01`, bitis `2020-04-01`, basvuru `2020-06-20`) -> `.undet`. -/
theorem ecthr_pandemic_2020_hajili_window_start_or_end_only :
    inEcthrPandemic2020Window ⟨2020, 1, 15⟩ ⟨2020, 7, 15⟩ = false ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2020, 1, 15⟩
      applicationDate := ⟨2020, 7, 20⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .viol ∧
    inEcthrPandemic2020Window ⟨2020, 4, 1⟩ ⟨2020, 10, 1⟩ = true ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2020, 4, 1⟩
      applicationDate := ⟨2020, 11, 1⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .undet ∧
    inEcthrPandemic2020Window ⟨2019, 10, 1⟩ ⟨2020, 4, 1⟩ = true ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2019, 10, 1⟩
      applicationDate := ⟨2020, 6, 20⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .undet := by
  decide

/-! #### 8.5 AYM bireysel basvuru ehliyet, konu, zaman yetkisi, sure, eksiklik tamamlama, m. 48/2, m. 51, m. 49/5 ve m. 50 (B4, M6, M7, M8) -/

/-- 6216 m. 46/2: kamu tuzel kisileri bireysel basvuru yapamaz (daima `.viol`). -/
theorem aym_public_legal_entity_always_barred (f : AymStandingFacts)
    (hPub : f.applicantKind = .publicLegalEntity) :
    (evalAymStanding f).status = .viol := by
  rcases f with ⟨k, d, c, cit⟩
  dsimp at hPub; subst hPub
  cases d <;> simp [evalAymStanding, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 6216 m. 46/2: ozel hukuk tuzel kisileri tuzel kisilige ait olmayan haklar icin basvuramaz. -/
theorem aym_private_legal_entity_non_corporate_right_barred (f : AymStandingFacts)
    (hPriv : f.applicantKind = .privateLegalEntity)
    (hNonCorp : f.rightBelongsToLegalPersonality = false) :
    (evalAymStanding f).status = .viol := by
  rcases f with ⟨k, d, c, cit⟩
  dsimp at hPriv hNonCorp; subst hPriv; subst hNonCorp
  cases d <;> simp [evalAymStanding, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 6216 m. 46/3: yabancilar yalniz Turk vatandaslarina taninan haklar konusunda basvuramaz. -/
theorem aym_foreigner_citizen_only_right_barred (f : AymStandingFacts)
    (hFor : f.applicantKind = .naturalPersonForeigner)
    (hCit : f.citizenOnlyRight = true) :
    (evalAymStanding f).status = .viol := by
  rcases f with ⟨k, d, c, cit⟩
  dsimp at hFor hCit; subst hFor; subst hCit
  cases d <;> simp [evalAymStanding, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 6216 m. 46/1: guncel ve kisisel hakki dogrudan etkilenmeyen kisinin actio popularis
    basvurusu daima `.viol` doner. -/
theorem aym_actio_popularis_barred (f : AymStandingFacts)
    (hNoDirect : f.directCurrentPersonalRight = false) :
    (evalAymStanding f).status = .viol := by
  rcases f with ⟨k, d, c, cit⟩
  dsimp at hNoDirect; subst hNoDirect
  cases k <;> cases c <;> cases cit <;>
    simp [evalAymStanding, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 6216 m. 45/3 & m. 49/6: yasama islemi, duzenleyici idari islem, AYM karari, anayasal
    yargi denetimi disi islem ve salt kanun yolu sikayeti tum okumalarda `.viol` doner. -/
theorem aym_m45_3_and_m49_6_excluded_acts_always_barred
    (r : HrReading) (f : AymSubjectMatterFacts)
    (hBar : f.actKind ≠ .publicPowerActOrJudgment) :
    (evalAymSubjectMatter r f).status = .viol := by
  rcases r with ⟨w, sc, a, rm⟩
  rcases f with ⟨ak, joint⟩
  dsimp at hBar
  cases ak with
  | publicPowerActOrJudgment => exact absurd rfl hBar
  | directLegislativeAct | directRegulatoryAdminAct | aymDecision | constitutionallyUnreviewableAct | pureOrdinaryAppealComplaint =>
      cases joint <;> cases sc <;>
        simp [evalAymSubjectMatter, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- AY m. 148/3 & 6216 m. 45/1: tum kabul edilen okumalarda AY ∩ AIHS ortak koruma alani
    disindaki bir hak iddiasi `.viol` doner. -/
theorem aym_outside_echr_joint_scope_barred_under_admissible_readings
    (r : HrReading) (f : AymSubjectMatterFacts)
    (hAdm : isAdmissibleReading r = true)
    (hOut : f.withinAyAndEchrJointScope = false) :
    (evalAymSubjectMatter r f).status = .viol := by
  rcases r with ⟨w, sc, a, rm⟩
  rcases f with ⟨ak, joint⟩
  simp only [isAdmissibleReading, beq_iff_eq] at hAdm
  dsimp at hAdm hOut; subst hAdm; subst hOut
  cases ak <;>
    simp [evalAymSubjectMatter, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- 6216 m. 47/5: gecersiz takvim tarihi veya baslangictan onceki basvuru tarihi daima
    `.undet` doner (asla `.sat` veya sahte `.viol` uretmez). -/
theorem aym_invalid_or_inverted_dates_always_undet (r : HrReading) (f : AymIndividualAppFacts)
    (hBad : isValidSimpleDate f.remedyExhaustionNotificationOrLearningDate = false ∨
            isValidSimpleDate f.filingDate = false ∨
            dateLe f.remedyExhaustionNotificationOrLearningDate f.filingDate = false) :
    (evalAymAdmissibility r f).status = .undet := by
  rcases hBad with h1 | h2 | h3
  · simp [evalAymAdmissibility, h1, Verdict.mkUndet]
  · simp [evalAymAdmissibility, h2, Verdict.mkUndet]
  · cases hv1 : isValidSimpleDate f.remedyExhaustionNotificationOrLearningDate <;>
    cases hv2 : isValidSimpleDate f.filingDate <;>
    cases hfv : (match f.finalDomesticDecisionDate with
      | none => true
      | some dFin => isValidSimpleDate dFin && dateLe dFin f.remedyExhaustionNotificationOrLearningDate) <;>
      simp [evalAymAdmissibility, hv1, hv2, hfv, h3, Verdict.mkUndet]

private theorem evalAymStanding_ne_conf (f : AymStandingFacts) :
    (evalAymStanding f).status ≠ .conf := by
  rcases f with ⟨k, d, c, cit⟩
  cases k <;> cases d <;> cases c <;> cases cit <;>
    simp [evalAymStanding, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

private theorem evalAymSubjectMatter_ne_conf (r : HrReading) (f : AymSubjectMatterFacts) :
    (evalAymSubjectMatter r f).status ≠ .conf := by
  rcases r with ⟨w, sc, a, rm⟩
  rcases f with ⟨ak, joint⟩
  cases ak <;> cases joint <;> cases sc <;>
    simp [evalAymSubjectMatter, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

private theorem verified_calendar_supports_business_day (d : SimpleDate)
    (h : nextBusinessDayCalendarStatus d = .verified2020_2035) :
    supportsBusinessDayCalendar d = true := by
  have hcov : nextBusinessDayLoopCovered 14 [] d = true := by
    unfold nextBusinessDayCalendarStatus at h
    split at h
    · assumption
    · cases h
  unfold nextBusinessDayLoopCovered at hcov
  dsimp only at hcov
  have hrange : inReligiousCalendarRange d = true := by
    cases hr : inReligiousCalendarRange d
    · simp [hr] at hcov
    · rfl
  simp [inReligiousCalendarRange, religiousCalendarMinYear, religiousCalendarMaxYear] at hrange
  simp [supportsBusinessDayCalendar]
  omega

private theorem evalAymDeadline_ne_conf (s d : SimpleDate) (ex : Option ExcuseFacts) :
    (evalAymDeadline s d ex).status ≠ .conf := by
  unfold evalAymDeadline
  by_cases h1 : (!(isValidSimpleDate s && isValidSimpleDate d)) = true
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1]
    by_cases h2 : (!dateLe s d) = true
    · rw [ite_eq_left h2]; decide
    · rw [ite_eq_right h2]
      by_cases h3 : (!supportsBusinessDayCalendar (aymRawThirtyDayDeadline s)) = true
      · rw [ite_eq_left h3]; decide
      · rw [ite_eq_right h3]
        by_cases h4 : dateLe d (nextBusinessDay (aymRawThirtyDayDeadline s)) = true
        · rw [ite_eq_left h4]; decide
        · rw [ite_eq_right h4]
          by_cases hE : (dateLe d (latestReadingBusinessDay (aymRawThirtyDayDeadline s)) &&
              !aymExcuseTimelyAccepted s d ex) = true
          · rw [ite_eq_left hE]; decide
          rw [ite_eq_right hE]
          by_cases h5 : overlapsTrPandemic2020 s (nextBusinessDay (aymRawThirtyDayDeadline s)) = true
          · rw [ite_eq_left h5]; decide
          · rw [ite_eq_right h5]
            by_cases h6 : (nextBusinessDayCalendarStatus (aymRawThirtyDayDeadline s) != .verified2020_2035) = true
            · rw [ite_eq_left h6]; decide
            · rw [ite_eq_right h6]
              cases ex with
              | none => dsimp only; decide
              | some ex =>
                  dsimp only
                  by_cases h7 : (!isValidSimpleDate ex.excuseCessationDate) = true
                  · rw [ite_eq_left h7]; decide
                  · rw [ite_eq_right h7]
                    by_cases h8 : (!(dateLe s ex.excuseCessationDate && dateLe ex.excuseCessationDate d)) = true
                    · rw [ite_eq_left h8]; decide
                    · rw [ite_eq_right h8]
                      by_cases h9 : (!ex.evidenceSubmitted) = true
                      · rw [ite_eq_left h9]; decide
                      · rw [ite_eq_right h9]
                        by_cases h10 : (!supportsBusinessDayCalendar (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate)) = true
                        · rw [ite_eq_left h10]; decide
                        · rw [ite_eq_right h10]
                          by_cases h11 : dateLe d (nextBusinessDay (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate)) = true
                          · rw [ite_eq_left h11]
                            cases ex.excuseMerits <;> (dsimp only; decide)
                          · rw [ite_eq_right h11]
                            by_cases hE15 : dateLe d (latestReadingBusinessDay (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate)) = true
                            · rw [ite_eq_left hE15]; decide
                            rw [ite_eq_right hE15]
                            by_cases h12 : overlapsTrPandemic2020 ex.excuseCessationDate (nextBusinessDay (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate)) = true
                            · rw [ite_eq_left h12]; decide
                            · rw [ite_eq_right h12]
                              by_cases h13 : (nextBusinessDayCalendarStatus (aymRawExcuseFifteenDayDeadline ex.excuseCessationDate) == .verified2020_2035) = true
                              · rw [ite_eq_left h13]; decide
                              · rw [ite_eq_right h13]; decide

private theorem evalAymDefectCure_ne_conf (d : SimpleDate) (dc : DefectCureFacts) :
    (evalAymDefectCure d dc).status ≠ .conf := by
  have step : ∀ {c : Prop} [Decidable c] {a b : Verdict},
      a.status ≠ .conf → b.status ≠ .conf → (if c then a else b).status ≠ .conf := by
    intro c _ a b ha hb
    split <;> assumption
  unfold evalAymDefectCure
  refine step (by decide) ?_
  refine step (by decide) ?_
  refine step (by decide) ?_
  refine step (by decide) ?_
  dsimp only
  refine step (by decide) ?_
  cases dc.defectCuredDate with
  | some c =>
      dsimp only
      refine step (by decide) ?_
      refine step (by decide) ?_
      refine step (by decide) ?_
      refine step (by decide) ?_
      refine step (by decide) ?_
      refine step (by decide) ?_
      cases dc.validExcuseForUncuredDefect <;> (dsimp only; decide)
  | none =>
      dsimp only
      refine step (by decide) ?_
      cases dc.validExcuseForUncuredDefect <;> (dsimp only; decide)

private theorem evalAymM48_2_ne_conf (c fs s m : TriBool) :
    (evalAymM48_2OpenTexture c fs s m).status ≠ .conf := by
  cases c <;> cases fs <;> cases s <;> cases m <;>
    simp [evalAymM48_2OpenTexture, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

private theorem evalAymAbuseM51_ne_conf (a : TriBool) :
    (evalAymAbuseM51 a).status ≠ .conf := by
  cases a <;> simp [evalAymAbuseM51, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- 6216 m. 45/2: gecerli kronolojik tarihli basvuruda olagan basvuru yollari tuketilmemisse
    (ve basvuru yolu mevcutsa) sonuc tum okumalarda `.viol` doner. -/
theorem aym_unexhausted_remedies_always_viol (r : HrReading) (f : AymIndividualAppFacts)
    (hVal1 : isValidSimpleDate f.remedyExhaustionNotificationOrLearningDate = true)
    (hVal2 : isValidSimpleDate f.filingDate = true)
    (hFinValid : (match f.finalDomesticDecisionDate with
      | none => true
      | some dFin => isValidSimpleDate dFin && dateLe dFin f.remedyExhaustionNotificationOrLearningDate) = true)
    (hOrd : dateLe f.remedyExhaustionNotificationOrLearningDate f.filingDate = true)
    (hUnex : f.ordinaryRemediesExhausted = false)
    (hRem : f.noOrdinaryRemedyExists = false) :
    (evalAymAdmissibility r f).status = .viol := by
  simp only [evalAymAdmissibility, hVal1, hVal2, hFinValid, hOrd, hUnex, hRem, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
  apply andAll_status_viol_of_mem_viol
  · refine ⟨Verdict.mkViol "kanun6216_m45_2_ordinary_remedies_not_exhausted", ?_, rfl⟩
    simp
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases f.finalDomesticDecisionDate <;> dsimp only <;> split <;> simp [Verdict.mkViol, Verdict.mkSat, Verdict.mkUndet]
    · exact evalAymStanding_ne_conf _
    · exact evalAymSubjectMatter_ne_conf _ _
    · simp [Verdict.mkViol]
    · exact evalAymDeadline_ne_conf _ _ _
    · exact evalAymDefectCure_ne_conf _ _
    · exact evalAymM48_2_ne_conf _ _ _ _
    · exact evalAymAbuseM51_ne_conf _

/-- 6216 m. 47/5: 2020 salgin penceresi disinda ve 2020-2035 dogrulanmis takvim araliginda
    30 gunluk sureyi mazeretsiz asan gecerli tarihli AYM basvurusu tum okumalarda `.viol` doner. -/
theorem aym_untimely_without_excuse_always_viol (r : HrReading) (f : AymIndividualAppFacts)
    (hVal1 : isValidSimpleDate f.remedyExhaustionNotificationOrLearningDate = true)
    (hVal2 : isValidSimpleDate f.filingDate = true)
    (hFinValid : (match f.finalDomesticDecisionDate with
      | none => true
      | some dFin => isValidSimpleDate dFin && dateLe dFin f.remedyExhaustionNotificationOrLearningDate) = true)
    (hOrd : dateLe f.remedyExhaustionNotificationOrLearningDate f.filingDate = true)
    (hPast : dateLe f.filingDate (nextBusinessDay (aymRawThirtyDayDeadline f.remedyExhaustionNotificationOrLearningDate)) = false)
    (hEve : dateLe f.filingDate (latestReadingBusinessDay
      (aymRawThirtyDayDeadline f.remedyExhaustionNotificationOrLearningDate)) = false)
    (hNoPand : overlapsTrPandemic2020 f.remedyExhaustionNotificationOrLearningDate
                 (nextBusinessDay (aymRawThirtyDayDeadline f.remedyExhaustionNotificationOrLearningDate)) = false)
    (hCov : nextBusinessDayCalendarStatus (aymRawThirtyDayDeadline f.remedyExhaustionNotificationOrLearningDate) = .verified2020_2035)
    (hNoEx : f.validExcuse = none) :
    (evalAymAdmissibility r f).status = .viol := by
  have hSup : supportsBusinessDayCalendar (aymRawThirtyDayDeadline f.remedyExhaustionNotificationOrLearningDate) = true :=
    verified_calendar_supports_business_day _ hCov
  have hDead : (evalAymDeadline f.remedyExhaustionNotificationOrLearningDate f.filingDate f.validExcuse).status = .viol := by
    simp [evalAymDeadline, hVal1, hVal2, hOrd, hSup, hPast, hEve, hNoPand, hCov, hNoEx, Verdict.mkViol]
  simp only [evalAymAdmissibility, hVal1, hVal2, hFinValid, hOrd, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply andAll_status_viol_of_mem_viol
  · refine ⟨evalAymDeadline f.remedyExhaustionNotificationOrLearningDate f.filingDate f.validExcuse, ?_, hDead⟩
    simp
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases f.finalDomesticDecisionDate <;> dsimp only <;> split <;> simp [Verdict.mkViol, Verdict.mkSat, Verdict.mkUndet]
    · exact evalAymStanding_ne_conf _
    · exact evalAymSubjectMatter_ne_conf _ _
    · split <;> simp [Verdict.mkSat, Verdict.mkViol]
    · exact evalAymDeadline_ne_conf _ _ _
    · exact evalAymDefectCure_ne_conf _ _
    · exact evalAymM48_2_ne_conf _ _ _ _
    · exact evalAymAbuseM51_ne_conf _

/-- 6216 m. 47/5 + 2429 tatil uzamasi (somut 2026 Ramazan Bayrami ve 29 Ekim dogrulamasi). -/
theorem aym_thirty_day_deadline_holiday_rollover_concrete :
    aymRawThirtyDayDeadline ⟨2026, 2, 18⟩ = ⟨2026, 3, 20⟩ ∧
    aymThirtyDayDeadline ⟨2026, 2, 18⟩ = ⟨2026, 3, 23⟩ ∧
    (evalAymDeadline ⟨2026, 2, 18⟩ ⟨2026, 3, 23⟩).status = .sat ∧
    (evalAymDeadline ⟨2026, 2, 18⟩ ⟨2026, 3, 24⟩).status = .viol ∧
    aymRawThirtyDayDeadline ⟨2026, 9, 29⟩ = ⟨2026, 10, 29⟩ ∧
    aymThirtyDayDeadline ⟨2026, 9, 29⟩ = ⟨2026, 10, 30⟩ ∧
    (evalAymDeadline ⟨2026, 9, 29⟩ ⟨2026, 10, 30⟩).status = .sat ∧
    (evalAymDeadline ⟨2026, 9, 29⟩ ⟨2026, 10, 31⟩).status = .viol := by
  decide

/-- 6216 m. 47/5 + ADV-047 takvim koruma kurali: 30 gunluk ham son gun 2020-2035 Diyanet
    dini tatil tablosu kapsami disindaysa (`outOfReligiousCalendarRange`), asim halinde
    asla sahte `.viol` uretilmez; sonuc `.undet` olur. -/
theorem aym_out_of_religious_calendar_range_never_false_viol
    (startDate filingDate : SimpleDate) (ex : Option ExcuseFacts)
    (hVal1 : isValidSimpleDate startDate = true)
    (hVal2 : isValidSimpleDate filingDate = true)
    (hOrd : dateLe startDate filingDate = true)
    (hPast : dateLe filingDate (nextBusinessDay (aymRawThirtyDayDeadline startDate)) = false)
    (hOut : nextBusinessDayCalendarStatus (aymRawThirtyDayDeadline startDate) = .outOfReligiousCalendarRange) :
    (evalAymDeadline startDate filingDate ex).status = .undet := by
  cases hsup : supportsBusinessDayCalendar (aymRawThirtyDayDeadline startDate)
  · simp [evalAymDeadline, hVal1, hVal2, hOrd, hsup, Verdict.mkUndet]
  · have hNe : (nextBusinessDayCalendarStatus (aymRawThirtyDayDeadline startDate)
        != .verified2020_2035) = true := by rw [hOut]; decide
    unfold evalAymDeadline
    simp only [hVal1, hVal2, hOrd, hsup, hPast, hNe, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl

/-- 2036 yili ornegiyle 2020-2035 kapsam disi AYM 30 gun sinirinda sahte `.viol` uretilmediginin
    somut kaniti. -/
theorem aym_2036_out_of_calendar_range_returns_undet :
    (evalAymDeadline ⟨2036, 4, 1⟩ ⟨2036, 5, 5⟩).status = .undet := by
  decide

/-- M6 (2020 salgin sure durmasi):
    - AYM (`7226 Gecici m. 1`, `2020-03-13`..`2020-06-15`): `2020-03-01` teblig, `2020-06-25` basvuru -> `.undet` (asla `.viol` degil).
    - AIHM (`2020-03-16`..`2020-06-15` 3 aylik salgin uygulamasi): `2019-10-01` kesinlesme, `2020-06-20` basvuru -> `.undet` (asla `.viol` degil). -/
theorem pandemic_2020_suspension_returns_undet_for_aym_and_ecthr :
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2020, 2, 25⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2020, 3, 1⟩
      filingDate := ⟨2020, 6, 25⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .undet ∧
    (evalAymDeadline ⟨2020, 3, 1⟩ ⟨2020, 6, 25⟩).status ≠ .viol ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2019, 10, 1⟩
      applicationDate := ⟨2020, 6, 20⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status = .undet ∧
    (evalEcthrAdmissibility {
      finalDomesticDecisionDate := ⟨2019, 10, 1⟩
      applicationDate := ⟨2020, 6, 20⟩
      incompatibleWithConventionM35_3_a := .no
      significantDisadvantage := .yes
    }).status ≠ .viol := by
  decide

/-- 6216 m. 47/5 mazeret kurali: 30 gun asildiktan sonra mazeretin kalkmasindan itibaren
    15 gun icinde delille yapilan basvuruda `excuseMerits = .unknown` iken `.undet` korunur. -/
theorem aym_excuse_within_15_days_unknown_merits_preserves_undet :
    (evalAymDeadline ⟨2026, 1, 10⟩ ⟨2026, 3, 1⟩
      (some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .unknown })).status = .undet := by
  decide

/-- 6216 m. 47/5 mazeret kurali: 15 gun icinde delilli ve hakli gorulen (`excuseMerits = .yes`)
    mazeret 30 gunluk sure asimini asar (`.sat`). -/
theorem aym_excuse_within_15_days_merits_yes_is_sat :
    (evalAymDeadline ⟨2026, 1, 10⟩ ⟨2026, 3, 1⟩
      (some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .yes })).status = .sat := by
  decide

/-- 6216 m. 47/5 mazeret kurali: mazeret delili sunulmamissa veya 15 gunluk sure (2020-2035
    dogrulanmis aralikta) asilmissa sonuc `.viol` doner. -/
theorem aym_excuse_missing_evidence_or_past_15_days_is_viol :
    (evalAymDeadline ⟨2026, 1, 10⟩ ⟨2026, 3, 1⟩
      (some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := false, excuseMerits := .yes })).status = .viol ∧
    (evalAymDeadline ⟨2026, 1, 10⟩ ⟨2026, 3, 15⟩
      (some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .yes })).status = .viol := by
  decide

/-- B4 (6216 m. 47/6 & Ictuzuk m. 66 eksiklik tamamlama + m. 47/5 mazeret etkilesimi):
    - Ilk basvurudaki `m. 47/5` hakli mazereti kabul edilse (`excuseMerits = .yes`) dahi,
      eksiklik bildirimine ragmen verilen surede (`≤ 15` gun) gecerli mazeret olmadan
      (`.no`) eksiklik giderilmezse basvuru reddedilir (`.viol`).
    - `validExcuseForUncuredDefect = .unknown` iken `.undet` korunur.
    - 2429 tatil uzamasi dahilinde eksiklik zamaninda tamamlanirsa `.sat` doner (`2026-03-05`
      + 15 gun = `2026-03-20` Ramazan Bayrami -> `2026-03-23` Pazartesi). -/
theorem aym_m47_6_uncured_defect_bars_even_when_m47_5_excuse_accepted :
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 3, 1⟩
      validExcuse := some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .yes }
      defectCure := {
        hasProceduralDefectNotice := true
        cureNoticeDate := ⟨2026, 3, 5⟩
        grantedCureDays := 15
        defectCuredDate := none
        validExcuseForUncuredDefect := .no
      }
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 3, 1⟩
      validExcuse := some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .yes }
      defectCure := {
        hasProceduralDefectNotice := true
        cureNoticeDate := ⟨2026, 3, 5⟩
        grantedCureDays := 15
        defectCuredDate := none
        validExcuseForUncuredDefect := .unknown
      }
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .undet ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 3, 1⟩
      validExcuse := some { excuseCessationDate := ⟨2026, 2, 20⟩, evidenceSubmitted := true, excuseMerits := .yes }
      defectCure := {
        hasProceduralDefectNotice := true
        cureNoticeDate := ⟨2026, 3, 5⟩
        grantedCureDays := 15
        defectCuredDate := some ⟨2026, 3, 23⟩
        validExcuseForUncuredDefect := .no
      }
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .sat := by
  decide

/-- M8 (`6216 Gecici m. 1/8` 23/9/2012 tarihinden sonra zaman yetkisi, `m. 48/2` temel hak
    kapsam/sinir onemi ve `m. 51` kotuye kullanma + 2.000 TL disiplin para cezasi siniri):
    - `2012-09-22` kesinlesme -> `.viol`.
    - `2012-09-23` kesinlesme -> `.viol` (kanun lafzi "23/9/2012 tarihinden sonra"; dahil degil).
    - `2012-09-24` kesinlesme -> `.sat`.
    - `finalDomesticDecisionDate = none`: teblig `2012-09-23` -> `.viol`; teblig `2012-09-25` -> `.undet`.
    - `m. 48/2`: `fundamentalRightsScopeAndLimitsImportance = .yes` tek basina yeterli (`.sat`);
      uc olcut birden `.no` ise `.viol`.
    - `m. 51`: `abuseOfApplicationRightM51 = .yes` -> `.viol`, `2000 TL` gecerli, `2001 TL` gecersiz. -/
theorem aym_m48_2_scope_importance_m51_abuse_and_gecici_m1_8_temporal_jurisdiction :
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2012, 9, 22⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2012, 9, 25⟩
      filingDate := ⟨2012, 10, 10⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2012, 9, 23⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2012, 9, 25⟩
      filingDate := ⟨2012, 10, 10⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2012, 9, 24⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2012, 9, 25⟩
      filingDate := ⟨2012, 10, 10⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .sat ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := none
      remedyExhaustionNotificationOrLearningDate := ⟨2012, 9, 23⟩
      filingDate := ⟨2012, 10, 10⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := none
      remedyExhaustionNotificationOrLearningDate := ⟨2012, 9, 25⟩
      filingDate := ⟨2012, 10, 10⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .undet ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 2, 1⟩
      constitutionalImportance := .no
      fundamentalRightsScopeAndLimitsImportance := .yes
      significantDisadvantage := .no
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .sat ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 2, 1⟩
      constitutionalImportance := .no
      fundamentalRightsScopeAndLimitsImportance := .no
      significantDisadvantage := .no
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol ∧
    (evalAymAdmissibility r_orthodox {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 2, 1⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .yes
    }).status = .viol ∧
    isValidAymM51DisciplinaryFine 2000 = true ∧
    isValidAymM51DisciplinaryFine 2001 = false := by
  decide

/-- 6216 m. 48/2 & m. 51 acik doku korunumu: varsayilan `.unknown` alanlari `.undet` korur. -/
theorem aym_m48_2_default_unknown_preserves_undet (r : HrReading) :
    (evalAymAdmissibility r {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 2, 1⟩
    }).status = .undet := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- 6216 m. 48/2 & m. 51 tam gecis: tum kapilar acikca saglandiginda `.sat`. -/
theorem aym_m48_2_resolved_sat (r : HrReading) :
    (evalAymAdmissibility r {
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 2, 1⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .sat := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- 6216 m. 49/5 tedbir karari: 6 ay icinde esas karari verilmez ve yenileme karari
    alinmazsa tedbir kendiliginden kalkar (`lapsedAutomaticallySixMonths`). -/
theorem aym_m49_5_interim_measure_lapses_automatically_after_six_months
    (r : HrReading) (f : AymInterimMeasureFacts)
    (hVal1 : isValidSimpleDate f.measureOrderDate = true)
    (hVal2 : isValidSimpleDate f.evaluationDate = true)
    (hOrd : dateLe f.measureOrderDate f.evaluationDate = true)
    (hNoMerits : f.meritsDecisionRendered = false)
    (hNoDrop : f.applicationDropped = false)
    (hNoRenew : f.renewalDate = none)
    (hPast6m : dateLe f.evaluationDate (addMonthsClamped f.measureOrderDate 6) = false) :
    evalAymInterimMeasureM49_5 r f = .lapsedAutomaticallySixMonths := by
  simp [evalAymInterimMeasureM49_5, hVal1, hVal2, hOrd, hNoMerits, hNoDrop, hNoRenew, hPast6m]

/-- M7 (`6216 m. 49/5` & `AYM Ictuzugu m. 73/4`):
    - Ilk 6 ay icinde (`2026-07-15`) kanuni etkin; `2026-07-16` yenilemesiz kalkmis.
    - Ilk 6 ay icinde verilen gecersiz yenileme tarihi (`2026-02-30`) veya tedbirden onceki
      yenileme tarihi (`2026-01-10`) goz ardi edilmez, `.undet` doner!
    - Ilk 6 ay dolmadan alinan yenileme (`2026-07-10`) `2026-12-01`'de tum okumalarda etkin.
    - Yenilemeden 6 ay gectiginde (`2027-01-11`): `renewedMeasureAutoExpiresAfterSixMonths`
      parametrik yorum koordinati iki okumayi ayirir (`true` -> kalkmis / `.viol`,
      `false` -> etkin / `.sat`).
    - Ilk 6 ay dolduktan sonra alinan gec yenileme (`2026-07-20`) her okumada gecersiz (kalkmis!).
    - Esas karari verilmis ancak `violationFoundOnMerits = none` iken asla "ihlal yok"
      varsayilmaz; `.undet` doner!
    - Kanun (`6216 m. 49/5`) ve ictuzuk (`m. 73/4`) kaynaklari acikca ayrilir. -/
theorem aym_m49_5_renewal_validation_provenance_and_unknown_merits_undet :
    evalAymInterimMeasureM49_5 r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 7, 15⟩
    } = .activeWithinSixMonths ∧
    InterimMeasureStatus.provenance .activeWithinSixMonths = .statutory6216M49_5 ∧
    evalAymInterimMeasureM49_5 r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 7, 16⟩
    } = .lapsedAutomaticallySixMonths ∧
    (evalAymInterimMeasureM49_5Verdict r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 4, 1⟩,
      renewalDate := some ⟨2026, 2, 30⟩
    }).status = .undet ∧
    (evalAymInterimMeasureM49_5Verdict r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 4, 1⟩,
      renewalDate := some ⟨2026, 1, 10⟩
    }).status = .undet ∧
    evalAymInterimMeasureM49_5 r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 12, 1⟩,
      renewalDate := some ⟨2026, 7, 10⟩
    } = .activeByRenewalIctuzukM73_4 ∧
    InterimMeasureStatus.provenance .activeByRenewalIctuzukM73_4 = .bylawsIctuzukM73_4 ∧
    evalAymInterimMeasureM49_5 { r_orthodox with renewedMeasureAutoExpiresAfterSixMonths := true } {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2027, 1, 11⟩,
      renewalDate := some ⟨2026, 7, 10⟩
    } = .lapsedRenewalInvalidOrExpiredIctuzukM73_4 ∧
    evalAymInterimMeasureM49_5 { r_orthodox with renewedMeasureAutoExpiresAfterSixMonths := false } {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2027, 1, 11⟩,
      renewalDate := some ⟨2026, 7, 10⟩
    } = .activeByRenewalIctuzukM73_4 ∧
    evalAymInterimMeasureM49_5 r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 8, 1⟩,
      renewalDate := some ⟨2026, 7, 20⟩
    } = .lapsedRenewalInvalidOrExpiredIctuzukM73_4 ∧
    (evalAymInterimMeasureM49_5Verdict r_orthodox {
      measureOrderDate := ⟨2026, 1, 15⟩, evaluationDate := ⟨2026, 4, 1⟩,
      meritsDecisionRendered := true, violationFoundOnMerits := none
    }).status = .undet := by
  decide

/-- M7 parametrik okuma ayrimi (evrensel): `renewedMeasureAutoExpiresAfterSixMonths` koordinati
    yenilemeden 6 ay sonraki degerlendirmede `.viol` ile `.sat` arasinda acikca ayrilir. -/
theorem aym_ictuzuk_m73_4_renewed_measure_second_six_month_reading_split
    (w : UnHrcViewsWeight) (s : AymScopeReading) (a : ArbitralStateAttributionReading) :
    let facts : AymInterimMeasureFacts := {
      measureOrderDate := ⟨2026, 1, 15⟩
      evaluationDate := ⟨2027, 1, 11⟩
      renewalDate := some ⟨2026, 7, 10⟩
    }
    (evalAymInterimMeasureM49_5Verdict ⟨w, s, a, true⟩ facts).status = .viol ∧
    (evalAymInterimMeasureM49_5Verdict ⟨w, s, a, false⟩ facts).status = .sat := by
  cases w <;> cases s <;> cases a <;> decide

/-- 6216 m. 50/1 son cumle: AYM ihlal tespit etse dahi asla yerindelik denetimi yapamaz
    ve idari eylem/islem niteliginde karar veremez. -/
theorem aym_m50_1_forbids_merit_review_and_admin_act_creation (ctx : AymM50Context) :
    (evalAymRemedyM50 ctx .performExpediencyMeritReview).status = .viol ∧
    (evalAymRemedyM50 ctx .issueAdministrativeActOrAction).status = .viol := by
  simp [evalAymRemedyM50, Verdict.mkViol]

/-- 6216 m. 50/2: ihlal mahkeme kararindan kaynaklanmissa ve hukuki yarar varsa yeniden
    yargilama icin dosya ilgili mahkemeye gonderilir (`.sat`); mahkeme karari kaynagi
    yoksa yeniden yargilama sevki `.viol` doner. -/
theorem aym_m50_2_retrial_referral_requires_court_judgment_source :
    (evalAymRemedyM50 {
      violationEstablished := true
      violationStemsFromCourtJudgment := true
      legalInterestInRetrial := .yes
    } .referToCourtForRetrial).status = .sat ∧
    (evalAymRemedyM50 {
      violationEstablished := true
      violationStemsFromCourtJudgment := false
      legalInterestInRetrial := .yes
    } .referToCourtForRetrial).status = .viol := by
  decide

/-! #### 8.6 AIHM karari sonrasi Turk yargilamanin yenilenmesi kopruleri (`CMK`, `IYUK`, `HMK`, B1, B2, B3, M4, M5) -/

private theorem evalHolidayGuardedDeadline_ne_conf (d raw : SimpleDate) (e c : String) :
    (evalHolidayGuardedDeadline d raw e c).status ≠ .conf := by
  unfold evalHolidayGuardedDeadline
  repeat (any_goals ((try dsimp only); split))
  all_goals (intro h; cases h)

private theorem evalTrDeadlineWithGuards_ne_conf (s d raw : SimpleDate) (e c : String) :
    (evalTrDeadlineWithGuards s d raw e c).status ≠ .conf := by
  unfold evalTrDeadlineWithGuards
  repeat (any_goals ((try dsimp only); split))
  all_goals (intro h; cases h)

private theorem evalCmk311TransitionalScope_ne_conf (fin : SimpleDate) (app : Option SimpleDate) (t2 : Bool) :
    (evalCmk311TransitionalScope fin app t2).status ≠ .conf := by
  unfold evalCmk311TransitionalScope
  repeat (any_goals ((try dsimp only); split))
  all_goals (intro h; cases h)

/-- BM Insan Haklari Komitesi bireysel gorusleri (`OP-ICCPR m. 5`) tum okumalarda uc Turk
    yargilamanin yenilenmesi yolunun tamaminda (`CMK m. 311/1-f`, `IYUK m. 53/1-i`,
    `HMK m. 375/1-i`) `.viol` doner (gecerli kronolojik tarihlerle). -/
theorem cmk_iyuk_hmk_retrial_rejects_un_hrc_views_across_all_readings
    (r : HrReading) (dDom dEcthr dFile : SimpleDate)
    (hValDom : isValidSimpleDate dDom = true)
    (hValEcthr : isValidSimpleDate dEcthr = true)
    (hValFile : isValidSimpleDate dFile = true)
    (hOrd1 : dateLe dDom dEcthr = true)
    (hOrd2 : dateLe dEcthr dFile = true) :
    (evalCriminalRetrialCmk311 r { instrument := .unHrcIndividualViewsOpArt5, ecthrFinalDate := dEcthr, retrialFilingDate := dFile }).status = .viol ∧
    (evalAdminRetrialIyuk53 r { instrument := .unHrcIndividualViewsOpArt5, ecthrFinalDate := dEcthr, retrialFilingDate := dFile }).status = .viol ∧
    (evalCivilRetrialHmk375 r { instrument := .unHrcIndividualViewsOpArt5, domesticFinalDate := dDom, ecthrNotificationDate := dEcthr, retrialFilingDate := dFile }).status = .viol := by
  have hNoTrig : (evalTreatyInstrumentEffect r .unHrcIndividualViewsOpArt5).triggersTurkishStatutoryRetrial = false :=
    (un_hrc_views_never_conflated_with_ecthr_binding_judgment r).2.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalCriminalRetrialCmk311, hValEcthr, hValFile, hOrd2, hNoTrig,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    apply andAll_status_viol_of_head_viol
    · rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [Verdict.mkSat]
      · exact evalCmk311TransitionalScope_ne_conf _ _ _
      · simp [Verdict.mkSat]
      · exact evalTrDeadlineWithGuards_ne_conf _ _ _ _ _
  · simp only [evalAdminRetrialIyuk53, hValEcthr, hValFile, hOrd2, hNoTrig,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply andAll_status_viol_of_head_viol
    · rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [Verdict.mkSat]
      · exact evalTrDeadlineWithGuards_ne_conf _ _ _ _ _
  · simp only [evalCivilRetrialHmk375, hValDom, hValEcthr, hValFile, hOrd1, hOrd2, hNoTrig,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply andAll_status_viol_of_head_viol
    · rfl
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · exact evalTrDeadlineWithGuards_ne_conf _ _ _ _ _
      · split
        · simp [Verdict.mkSat]
        · exact evalTrDeadlineWithGuards_ne_conf _ _ _ _ _

/-- M4 illiyet bagi (ihlal karari dali): `CMK m. 311/1-f`, `IYUK m. 53/1-i` ve `HMK m. 375/1-i`
    yollarinin tamaminda ihlal kararinda `judgmentBasedOnViolation = .no` ise `.viol`,
    `.unknown` ise `.undet` doner. -/
theorem retrial_causal_link_required_across_cmk_iyuk_hmk (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2022, 1, 10⟩, ecthrFinalDate := ⟨2025, 4, 10⟩,
      retrialFilingDate := ⟨2026, 4, 10⟩, judgmentBasedOnViolation := .no
    }).status = .viol ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2022, 1, 10⟩, ecthrFinalDate := ⟨2025, 4, 10⟩,
      retrialFilingDate := ⟨2026, 4, 10⟩, judgmentBasedOnViolation := .unknown
    }).status = .undet ∧
    (evalAdminRetrialIyuk53 r {
      ecthrFinalDate := ⟨2025, 4, 10⟩, retrialFilingDate := ⟨2026, 4, 10⟩,
      judgmentBasedOnViolation := .no
    }).status = .viol ∧
    (evalAdminRetrialIyuk53 r {
      ecthrFinalDate := ⟨2025, 4, 10⟩, retrialFilingDate := ⟨2026, 4, 10⟩,
      judgmentBasedOnViolation := .unknown
    }).status = .undet ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2021, 1, 10⟩, ecthrNotificationDate := ⟨2026, 1, 10⟩,
      retrialFilingDate := ⟨2026, 2, 10⟩, judgmentBasedOnViolation := .no
    }).status = .viol ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2021, 1, 10⟩, ecthrNotificationDate := ⟨2026, 1, 10⟩,
      retrialFilingDate := ⟨2026, 2, 10⟩, judgmentBasedOnViolation := .unknown
    }).status = .undet := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- M4 (`7145 s.K. m. 4, 18, 19`): dostane cozum (`AIHS m. 39`) ve tek tarafli deklarasyon
    (`AIHS m. 37/1-c`) dusme kararlari, AIHM ihlal tespitine bagli `judgmentBasedOnViolation`
    sartina baglanmaz; `judgmentBasedOnViolation = .no` veya `.unknown` iken dahi
    `strikeOutConcernsChallengedJudgment = .yes` ile CMK, IYUK ve HMK yollarinin ucunde de
    `.sat` doner; `strikeOutConcernsChallengedJudgment = .no` iken `.viol`, `.unknown` iken
    `.undet` doner. -/
theorem retrial_strike_out_decoupled_from_violation_causal_link_across_cmk_iyuk_hmk (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      instrument := .echrFriendlySettlement
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrUnilateralDeclaration
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .unknown
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrFriendlySettlement
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .yes
      strikeOutConcernsChallengedJudgment := .no
    }).status = .viol ∧
    (evalAdminRetrialIyuk53 r {
      instrument := .echrFriendlySettlement
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalAdminRetrialIyuk53 r {
      instrument := .echrUnilateralDeclaration
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .unknown
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalAdminRetrialIyuk53 r {
      instrument := .echrUnilateralDeclaration
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .yes
      strikeOutConcernsChallengedJudgment := .unknown
    }).status = .undet ∧
    (evalCivilRetrialHmk375 r {
      instrument := .echrFriendlySettlement
      domesticFinalDate := ⟨2021, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 2, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalCivilRetrialHmk375 r {
      instrument := .echrUnilateralDeclaration
      domesticFinalDate := ⟨2021, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 2, 10⟩
      judgmentBasedOnViolation := .unknown
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalCivilRetrialHmk375 r {
      instrument := .echrFriendlySettlement
      domesticFinalDate := ⟨2021, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 2, 10⟩
      judgmentBasedOnViolation := .yes
      strikeOutConcernsChallengedJudgment := .no
    }).status = .viol := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- 5271 CMK m. 311/1-f: AIHM kesinlesme tarihinden 1 yil icinde ihlal karari, dostane
    cozum ve tek tarafli deklarasyon uzerine dusme kararlari `.sat` doner. -/
theorem cmk_m311_1_f_covers_violation_settlement_and_unilateral_decl (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      instrument := .echrJudgmentArt46
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrFriendlySettlement
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrUnilateralDeclaration
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2025, 4, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- B3 (`5271 CMK m. 311/2` gecis ayrismi + `CMK Gecici m. 2` / `6459`):
    - `2003-02-03` kesinlesme -> kapsamdadir (`.sat`).
    - `2003-02-04` kesinlesme -> kapsamdadir (`.sat`).
    - `2003-02-05` kesinlesme, `ecthrApplicationDate = none` -> `.undet` (basvuru tarihi olmadan belirlenemez).
    - `2003-02-05` kesinlesme, `ecthrApplicationDate = some 2003-02-04` ve `fallsUnderCmkTempArt2 = false` -> `.viol` (`m. 311/2` boslugu).
    - `2003-02-05` kesinlesme, `ecthrApplicationDate = some 2003-02-04` ve `fallsUnderCmkTempArt2 = true` (`6459` 3 aylik penceresinde `2013-06-15`) -> `.sat`.
    - `2003-02-05` kesinlesme, `ecthrApplicationDate = some 2003-02-05` -> kapsamdadir (`.sat`). -/
theorem cmk_m311_2_transitional_scope_three_boundary_dates_and_temp_art2 (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      ecthrFinalDate := ⟨2003, 2, 3⟩, retrialFilingDate := ⟨2003, 5, 1⟩,
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrFinalDate := ⟨2003, 2, 4⟩, retrialFilingDate := ⟨2003, 5, 1⟩,
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrFinalDate := ⟨2003, 2, 5⟩, retrialFilingDate := ⟨2003, 5, 1⟩,
      judgmentBasedOnViolation := .yes
    }).status = .undet ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2003, 5, 1⟩, fallsUnderCmkTempArt2 := false,
      judgmentBasedOnViolation := .yes
    }).status = .viol ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2013, 6, 15⟩, fallsUnderCmkTempArt2 := true,
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 5⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2003, 5, 1⟩, judgmentBasedOnViolation := .yes
    }).status = .sat := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- B3 regresyon (`CMK Gecici m. 2` / `6459 s.K. m. 21`, yururluk `2013-04-30`, Bakanlar
    Komitesi denetimi `2012-06-15`, ilk dal kronoloji guvenligi):
    - `2013-04-29` tarihli talep yururlukten once oldugu icin `.viol` (asla `.sat` degil);
      `2013-04-30` yururluk gunundeki talep `.sat`.
    - Ilk dalda (`ecthrFinalDate = 2003-02-03`) basvuru tarihinin kesinlesmeden sonra olmasi
      (`2003-02-05 > 2003-02-03`) kronolojik imkansizliktir -> `.undet`.
    - `fallsUnderCmkTempArt2 = true` iken `ecthrFinalDate = 2012-06-16` (> `2012-06-15`)
      Bakanlar Komitesi denetim esigiyle celisir -> `.undet`.
    - `CMK Gecici m. 2` yalniz ihlal kararina (`echrJudgmentArt46`) uygulanir; dostane cozum
      ve tek tarafli deklarasyonda `.viol` doner. -/
theorem cmk_temp_art2_effective_date_chronology_supervision_and_instrument_guards (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2013, 4, 29⟩, fallsUnderCmkTempArt2 := true,
      judgmentBasedOnViolation := .yes
    }).status = .viol ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2013, 4, 30⟩, fallsUnderCmkTempArt2 := true,
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 5⟩, ecthrFinalDate := ⟨2003, 2, 3⟩,
      retrialFilingDate := ⟨2003, 5, 1⟩, judgmentBasedOnViolation := .yes
    }).status = .undet ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2012, 6, 16⟩,
      retrialFilingDate := ⟨2013, 6, 15⟩, fallsUnderCmkTempArt2 := true,
      judgmentBasedOnViolation := .yes
    }).status = .undet ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrFriendlySettlement,
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2013, 6, 15⟩, fallsUnderCmkTempArt2 := true,
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .viol ∧
    (evalCriminalRetrialCmk311 r {
      instrument := .echrUnilateralDeclaration,
      ecthrApplicationDate := some ⟨2003, 2, 4⟩, ecthrFinalDate := ⟨2003, 2, 5⟩,
      retrialFilingDate := ⟨2013, 6, 15⟩, fallsUnderCmkTempArt2 := true,
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .viol := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- 2577 IYUK m. 53/1-i & m. 53/3: AIHM kesinlesmesinden 1 yil icinde `.sat`, 1 yil + tatil
    uzamasi asildiginda (2020-2035 araliginda) `.viol` doner. -/
theorem iyuk_m53_1_i_one_year_from_finalization_timely_vs_expired (r : HrReading) :
    (evalAdminRetrialIyuk53 r {
      instrument := .echrJudgmentArt46
      ecthrFinalDate := ⟨2025, 3, 20⟩
      retrialFilingDate := ⟨2026, 3, 23⟩
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalAdminRetrialIyuk53 r {
      instrument := .echrJudgmentArt46
      ecthrFinalDate := ⟨2025, 3, 20⟩
      retrialFilingDate := ⟨2026, 3, 24⟩
      judgmentBasedOnViolation := .yes
    }).status = .viol := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- M5 (Adli tatil / calismaya ara verme - `IYUK m. 8/3 & 61`, `HMK m. 103/1-g & 104`, `CMK m. 331/4`):
    - IYUK: `2025-08-10` kesinlesme -> `2026-08-10` calismaya ara verme -> `2026-09-07` -> `2026-09-01` basvurusu `.sat` (`2026-09-08` `.viol`).
    - HMK (mahkeme karari): `2026-05-10` teblig -> `2026-08-10` adli tatil -> `2026-09-07` -> `2026-09-01` basvurusu `.sat`.
    - CMK: `2025-08-10` kesinlesme -> `2026-08-10` adli tatil -> `2026-09-03` (3 gun) -> `2026-09-03` `.sat`, `2026-09-04` `.viol`;
      adli tatile tabi olmayan tutuklu iste (`subjectToJudicialRecess = false`) `2026-09-01` `.viol`. -/
theorem judicial_recess_extensions_iyuk_hmk_cmk (r : HrReading) :
    (evalAdminRetrialIyuk53 r {
      ecthrFinalDate := ⟨2025, 8, 10⟩, retrialFilingDate := ⟨2026, 9, 1⟩,
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalAdminRetrialIyuk53 r {
      ecthrFinalDate := ⟨2025, 8, 10⟩, retrialFilingDate := ⟨2026, 9, 8⟩,
      judgmentBasedOnViolation := .yes
    }).status = .viol ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2020, 1, 10⟩, ecthrNotificationDate := ⟨2026, 5, 10⟩,
      retrialFilingDate := ⟨2026, 9, 1⟩, judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2022, 1, 10⟩, ecthrFinalDate := ⟨2025, 8, 10⟩,
      retrialFilingDate := ⟨2026, 9, 3⟩, judgmentBasedOnViolation := .yes,
      subjectToJudicialRecess := true
    }).status = .sat ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2022, 1, 10⟩, ecthrFinalDate := ⟨2025, 8, 10⟩,
      retrialFilingDate := ⟨2026, 9, 4⟩, judgmentBasedOnViolation := .yes,
      subjectToJudicialRecess := true
    }).status = .viol ∧
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2022, 1, 10⟩, ecthrFinalDate := ⟨2025, 8, 10⟩,
      retrialFilingDate := ⟨2026, 9, 1⟩, judgmentBasedOnViolation := .yes,
      subjectToJudicialRecess := false
    }).status = .viol := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- M5 regresyon (`6100 HMK m. 103/1-g`, `m. 104`, `m. 443`):
    Tahkim hukumlerine gore mahkemenin gorev alanina giren isler adli tatilde gorulen
    islerdendir; bu nedenle `domesticArbitralAwardHmkM443` dalinda adli tatil uzamasi
    uygulanmaz (`2026-05-11` AIHM tebligi -> 3 ay `2026-08-11`: `2026-08-11` `.sat`,
    `2026-09-01` talep `.viol`; oysa ayni tarihlerde `courtJudgment` icin `2026-09-01` `.sat`). -/
theorem hmk_m103_1_g_domestic_arbitral_award_no_judicial_recess_extension (r : HrReading) :
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2022, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 5, 11⟩
      retrialFilingDate := ⟨2026, 9, 1⟩
      decisionKind := .domesticArbitralAwardHmkM443
      judgmentBasedOnViolation := .yes
    }).status = .viol ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2022, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 5, 11⟩
      retrialFilingDate := ⟨2026, 8, 11⟩
      decisionKind := .domesticArbitralAwardHmkM443
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2022, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 5, 11⟩
      retrialFilingDate := ⟨2026, 8, 12⟩
      decisionKind := .domesticArbitralAwardHmkM443
      judgmentBasedOnViolation := .yes
    }).status = .viol ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2022, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 5, 11⟩
      retrialFilingDate := ⟨2026, 9, 1⟩
      decisionKind := .courtJudgment
      judgmentBasedOnViolation := .yes
    }).status = .sat := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- 6100 HMK m. 377/1-e (tebligden 3 ay) ile CMK m. 311/1-f & IYUK m. 53/3 (kesinlesmeden 1 yil)
    arasindaki kanuni sure farki: 4 ay sonra yapilan basvuru CMK ve IYUK'ta `.sat`, HMK'da `.viol`. -/
theorem hmk_three_month_from_notification_distinct_from_cmk_and_iyuk_one_year (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      instrument := .echrJudgmentArt46
      ecthrApplicationDate := some ⟨2022, 1, 10⟩
      ecthrFinalDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 5, 10⟩
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalAdminRetrialIyuk53 r {
      instrument := .echrJudgmentArt46
      ecthrFinalDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 5, 10⟩
      judgmentBasedOnViolation := .yes
    }).status = .sat ∧
    (evalCivilRetrialHmk375 r {
      instrument := .echrJudgmentArt46
      domesticFinalDate := ⟨2021, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 5, 10⟩
      judgmentBasedOnViolation := .yes
    }).status = .viol := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- B1 (`AYM E.2022/7, K.2022/79`, RG `2022-07-01`):
    `6100 HMK m. 377/1`'deki 10 yillik kesin ust sinir `m. 375/1-i` bendi yonunden iptal
    edilmistir. `2014-01-02` kesinlesmis ic hukuk hukmu icin `2026-01-05` AIHM tebligi
    uzerine 3 ay icinde `2026-02-05` tarihinde yapilan iade talebi tum okumalarda `.sat` doner. -/
theorem hmk_m377_1_e_ten_year_cap_annulled_by_aym_2022_79 (r : HrReading) :
    (evalCivilRetrialHmk375 r {
      instrument := .echrJudgmentArt46
      domesticFinalDate := ⟨2014, 1, 2⟩
      ecthrNotificationDate := ⟨2026, 1, 5⟩
      retrialFilingDate := ⟨2026, 2, 5⟩
      judgmentBasedOnViolation := .yes
    }).status = .sat := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- B2 (`6100 HMK m. 443/2`):
    Kanunun acik lafzi uyarinca `m. 375/1-i` tahkim/hakem kararlarina da uygulanir.
    Tum kabul edilen okumalarda (ve `r_orthodox` dahil) zamaninda ve illiyet bagli
    `domesticArbitralAwardHmkM443` talebi `.sat` doner. -/
theorem hmk_m443_2_domestic_arbitral_award_eligible_under_all_admissible_readings :
    ∀ r ∈ admissibleHrReadings,
      (evalCivilRetrialHmk375 r {
        instrument := .echrJudgmentArt46
        domesticFinalDate := ⟨2022, 1, 10⟩
        ecthrNotificationDate := ⟨2026, 1, 10⟩
        retrialFilingDate := ⟨2026, 3, 10⟩
        decisionKind := .domesticArbitralAwardHmkM443
        judgmentBasedOnViolation := .yes
      }).status = .sat := by
  decide

/-- B2 doktrin ayrimi: `HMK m. 443/2` pozitif hukuk kapsamindan ayri olarak, devlete
    isnat edilmeyen saf ihtiyari tahkim iddialarinda `arbitralStateAttribution` koordinati
    `.sat` ile acik doku (`.undet`) arasinda ayrilir. -/
theorem hmk_m443_2_voluntary_attribution_doctrinal_split
    (w : UnHrcViewsWeight) (s : AymScopeReading) (rm : Bool) :
    let facts : CivilRetrialFacts := {
      instrument := .echrJudgmentArt46
      domesticFinalDate := ⟨2022, 1, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 3, 10⟩
      decisionKind := .voluntaryArbitrationNonStateAttributed
      judgmentBasedOnViolation := .yes
    }
    (evalCivilRetrialHmk375 ⟨w, s, .hmkM443DirectStatutoryApplication, rm⟩ facts).status = .sat ∧
    (evalCivilRetrialHmk375 ⟨w, s, .distinguishVoluntaryArbitrationStateAttribution, rm⟩ facts).status = .undet := by
  cases w <;> cases s <;> cases rm <;> decide

/-- Uc yargilamanin yenilenmesi koprusunun tamaminda gecersiz takvim tarihi veya ters
    kronoloji daima `.undet` doner (asla `.sat` veya sahte `.viol`). -/
theorem retrial_bridges_invalid_or_inverted_dates_return_undet (r : HrReading) :
    (evalCriminalRetrialCmk311 r { ecthrFinalDate := ⟨2026, 2, 30⟩, retrialFilingDate := ⟨2026, 3, 1⟩ }).status = .undet ∧
    (evalCriminalRetrialCmk311 r { ecthrFinalDate := ⟨2026, 5, 10⟩, retrialFilingDate := ⟨2026, 5, 1⟩ }).status = .undet ∧
    (evalAdminRetrialIyuk53 r { ecthrFinalDate := ⟨2026, 2, 29⟩, retrialFilingDate := ⟨2026, 3, 1⟩ }).status = .undet ∧
    (evalAdminRetrialIyuk53 r { ecthrFinalDate := ⟨2026, 5, 10⟩, retrialFilingDate := ⟨2026, 5, 1⟩ }).status = .undet ∧
    (evalCivilRetrialHmk375 r { domesticFinalDate := ⟨2026, 6, 1⟩, ecthrNotificationDate := ⟨2026, 5, 1⟩, retrialFilingDate := ⟨2026, 7, 1⟩ }).status = .undet := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- Uc yargilamanin yenilenmesi koprusunun tamaminda ham son gun 2020-2035 dini tatil
    tablosu disindaysa (`outOfReligiousCalendarRange`) asim halinde sahte `.viol` yerine
    `.undet` doner. -/
theorem retrial_bridges_out_of_religious_calendar_range_return_undet (r : HrReading) :
    (evalCriminalRetrialCmk311 r {
      ecthrApplicationDate := some ⟨2030, 1, 10⟩, ecthrFinalDate := ⟨2035, 6, 10⟩,
      retrialFilingDate := ⟨2036, 6, 12⟩, judgmentBasedOnViolation := .yes
    }).status = .undet ∧
    (evalAdminRetrialIyuk53 r {
      ecthrFinalDate := ⟨2035, 6, 10⟩, retrialFilingDate := ⟨2036, 6, 12⟩,
      judgmentBasedOnViolation := .yes
    }).status = .undet ∧
    (evalCivilRetrialHmk375 r {
      domesticFinalDate := ⟨2030, 1, 10⟩, ecthrNotificationDate := ⟨2036, 1, 10⟩,
      retrialFilingDate := ⟨2036, 4, 15⟩, judgmentBasedOnViolation := .yes
    }).status = .undet := by
  cases r with
  | mk w s a rm => cases w <;> cases s <;> cases a <;> cases rm <;> decide

/-- Genel takvim koruma teoremi: `evalHolidayGuardedDeadline` hicbir zaman 2020-2035 kapsam
    disi ham son gunde `.viol` uretmez. -/
theorem holiday_guarded_deadline_never_false_viol_out_of_range
    (filingDate rawDeadline : SimpleDate) (expiredCode calOutCode : String)
    (hOut : nextBusinessDayCalendarStatus rawDeadline = .outOfReligiousCalendarRange) :
    (evalHolidayGuardedDeadline filingDate rawDeadline expiredCode calOutCode).status ≠ .viol := by
  unfold evalHolidayGuardedDeadline
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkHalfDayEveUndet, Verdict.mkUndet]
        · simp [hOut, Verdict.mkUndet]

/-! ### 9. Derleme-zamani `example` kontrolleri ve pozitif ikizler (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC28): OHAL'de iskence yasagi ve forum internum dusunce ozgurlugu
    askiya alinamaz (`.viol`). -/
example :
    (evalCoreRightMeasure r_orthodox {
      rightKind := .prohibitionOfTortureAndIllTreatment
      regime := .stateOfEmergency
      isDerogationOrUnlawfulInterference := true
      emergencyProportionality := .yes
      internationalLawObligationsMet := .yes
    }).status = .viol ∧
    (evalCoreRightMeasure r_orthodox {
      rightKind := .freedomOfConscienceAndOpinionForumInternum
      regime := .stateOfEmergency
      isDerogationOrUnlawfulInterference := true
      emergencyProportionality := .yes
      internationalLawObligationsMet := .yes
    }).status = .viol := by
  decide

/-- Pozitif ikiz (NC29): sure icinde yapilmis olsa dahi olagan basvuru yollari tuketilmeden
    yapilan AYM bireysel basvurusu kabul edilemez (`.viol`). -/
example :
    (evalAymAdmissibility r_orthodox {
      ordinaryRemediesExhausted := false
      finalDomesticDecisionDate := some ⟨2026, 1, 5⟩
      remedyExhaustionNotificationOrLearningDate := ⟨2026, 1, 10⟩
      filingDate := ⟨2026, 1, 20⟩
      constitutionalImportance := .yes
      manifestlyIllFounded := .no
      abuseOfApplicationRightM51 := .no
    }).status = .viol := by
  decide

/-- 6100 HMK m. 377/1-e (AYM E.2022/7, K.2022/79 sonrasi): AIHM tek tarafli deklarasyon
    tebliginden 3 ay icinde `judgmentBasedOnViolation = .no` iken dahi
    `strikeOutConcernsChallengedJudgment = .yes` ile `.sat`. -/
example :
    (evalCivilRetrialHmk375 r_orthodox {
      instrument := .echrUnilateralDeclaration
      domesticFinalDate := ⟨2014, 5, 10⟩
      ecthrNotificationDate := ⟨2026, 1, 10⟩
      retrialFilingDate := ⟨2026, 4, 10⟩
      judgmentBasedOnViolation := .no
      strikeOutConcernsChallengedJudgment := .yes
    }).status = .sat := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalHolidayGuardedDeadline ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .sat ∧
    (evalHolidayGuardedDeadline ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .undet ∧
    (evalHolidayGuardedDeadline ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .viol ∧
    (evalHolidayGuardedDeadline ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp" "cov").status = .undet := by
  decide

example :
    (evalTrDeadlineWithGuards ⟨2026, 9, 28⟩ ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .undet ∧
    (evalAymDeadline ⟨2026, 9, 28⟩ ⟨2026, 10, 30⟩).status = .undet ∧
    (evalAymDeadline ⟨2026, 9, 28⟩ ⟨2026, 11, 2⟩).status = .viol ∧
    (evalAymDefectCure ⟨2026, 10, 1⟩ {
      hasProceduralDefectNotice := true
      cureNoticeDate := ⟨2026, 10, 13⟩
      grantedCureDays := 15
      defectCuredDate := some ⟨2026, 10, 30⟩
      validExcuseForUncuredDefect := .no }).status = .undet := by
  decide

end TrLaw.Reasoning.HumanRightsIndividualAppDefeasible

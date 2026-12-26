/-
  TrLaw/Reasoning/CommercialCorporateTaxDefeasible.lean
  6102 sayili Turk Ticaret Kanunu (TTK m. 18/3, m. 82/5-7 [7417/55 degisikligi ve 7440/10-22
  deprem ozel hukmu dahil], m. 418, m. 421, m. 434, m. 445-447, m. 479/3-a, m. 1186, m. 1188),
  6362 sayili Sermaye Piyasasi Kanunu (SPKn m. 23, m. 29/6), 213 sayili Vergi Usul Kanunu
  (VUK m. 15, m. 18/4, m. 114, m. 253, m. 344 [7524/9 degisikligi dahil], m. 359 [7394 &
  7423/1 dahil], m. 367 + AYM E. 2019/4, K. 2021/78, RG 9/3/2022, Sayi 31773) ve 3065 sayili
  Katma Deger Vergisi Kanunu (KDV m. 28, m. 29/3 [7440/16 surekli akis ithali dahil]) uzerinde
  ticaret, sirketler, deniz ticareti ve vergi hukuku muhakeme modeli (Lean 4, sifir Mathlib,
  yalniz standart cekirdek aksiyomlari).

  Bes alt sistem:
    1. Tacir ihbar/ihtar sekli (TTK m. 18/3 okuma duyarliligi), ticari ve vergi
       defter saklama sureleri (TTK m. 82/5-6: 10 yil vs. VUK m. 253: 5 yil) ve
       zayi belgesi suresi (TTK m. 82/7, 7417 sayili Kanun m. 55: 10 yillik saklama
       suresi icinde ziya + ogrenmeden 30 gun, 7440 m. 10/22 6 Subat 2023 deprem ozel
       rejimi ve 1970+ takvim / 2020-2035 dini tatil korumasi).
    2. Anonim sirket genel kurul toplanti ve karar nisaplari (TTK m. 418, m. 421, m. 479/3-a &
       6362 SPKn m. 23, m. 29/6): esas sozlesme kaydinin gecerliligi ile somut kararin
       kanuni nisap uyumunun ayrilmasi, sermaye vs. oy imtiyazi ayrimi (`presentVotes`),
       oy-sermaye tutarliligi, TTK m. 479/3-a esas sozlesme degisikliklerinde oyda imtiyaz
       yasagi, m. 421/1 c. 4 nisap dusurme / nispi cogunluk yasagi, m. 421/2 oybirligi,
       m. 421/3 %75 agirlastirilmis nisap, m. 421/5 paylari borsada islem goren sirket
       istisnasi ve SPKn m. 29/6 toplanti nisabi aranmaksizin 2/3 nitelikli oy kurali.
    3. Genel kurul kararlarinin butlani (TTK m. 447, "ozellikle" sinirsiz sayim +
       m. 447/1-a surekli katilma hakki ihlali vs. m. 446/1-b tek toplantidan haksiz
       men ayrimi, 3 aylik sure siniri yok) ile iptali (TTK m. 445-446, 3 aylik hak
       dusurucu sure, m. 446 dava ehliyeti ve illiyet bagli usul sakatligi).
    4. Deniz tasiyaninin sorumluluk sinirlari (TTK m. 1186: 666.67 SDR/koli, 2.00 SDR/kg,
       m. 1186/4 aksi ispat edilebilir beyan degeri, m. 1186/5 kasten yanlis beyanin
       yalniz ziya/hasar sorumlulugunu kaldirmasi, m. 1186/6 gecikme 2.5x navlun,
       m. 1186/7 toplam tavanin yalniz birlikte uygulanmada devreye girmesi, m. 1186/8
       her iki tavan icin artirim serbestisi / dusurme yasagi) ve hak dusurucu sureler
       (TTK m. 1188: ziya, hasar ve gec teslim icin 1 yil; 90 gun rucu; m. 1188/4
       uzatma anlasmasi gecerliligi ile dava suresinin ayrilmasi).
    5. Vergi tarh zamanasimi (VUK m. 114: 5 yil + takdir komisyonu sevk gunu dahil ve
       zamanasimi penceresiyle kesisen takvim-yili esasli azami 1 yil durma tavani +
       VUK m. 15 mucbir sebep durmasi ve cakisimli donem birlesimi + m. 114/3 sarta bagli
       istisna ihlali + VUK m. 18/4 tatil uzamasi okuma koordinati), vergi ziyai cezalari
       (VUK m. 344 & 7524/9 yapilandirilmis kayit disi faaliyet ve ayni vergi/donem sonraki
       tarhiyatlarda %50 artirimi + m. 359/a-b-c-ch-d [7423/1] hapis araliklari + AYM
       E. 2019/4, K. 2021/78, RG 9/3/2022, Sayi 31773 maddi fiil beraat etkisi) ve KDV
       hukumleri (3065 KDV m. 28 %1-%40 oran siniri ve KDV m. 29/3 [7440/16 dahil] indirim
       hakki zaman siniri).
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.TextReader
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.CommercialCorporateTaxDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Reasoning.Verdict

/-! ### 0. Ortak takvim yardimcilari, sozluksel siralama ve 2020-2035 dini tatil korumali sure motoru -/

/-- Takvim tarihi gecerliligi: `year ≥ 1` zorunludur (0. yil gecersizdir) ve ay/gun
    Miladi takvime uygun olmalidir (`TextReader.isValidCalendarDate`). -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  d.year ≥ 1 && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Miladi tarihler arasinda kesin sozluksel siralama (`d1 ≤ d2`: once yil, sonra ay, sonra gun).
    `daysBeforeYear` 1970 oncesinde sifira doydugu icin kronoloji denetiminde asla epoch gunu
    kullanilmaz; her `year ≥ 1` icin dogru siralama verir. -/
def dateLe (d1 d2 : SimpleDate) : Bool :=
  d1.year < d2.year ||
    (d1.year == d2.year &&
      (d1.month < d2.month || (d1.month == d2.month && d1.day ≤ d2.day)))

/-- Miladi tarihler arasinda kesin sozluksel kucukluk (`d1 < d2`). -/
def dateLt (d1 d2 : SimpleDate) : Bool :=
  d1.year < d2.year ||
    (d1.year == d2.year &&
      (d1.month < d2.month || (d1.month == d2.month && d1.day < d2.day)))

/-- Takvim yili ekleme (29 Subat artik olmayan yilda 28 Subat'a kirpilir). -/
def addCalendarYears (d : SimpleDate) (yrs : Nat) : SimpleDate :=
  let ny := d.year + yrs
  let md := daysInMonth ny d.month
  ⟨ny, d.month, Nat.min d.day md⟩

/-- Ay atlayarak hizli ve kesin takvim gunu ekleme (`365/366` gun gibi uzun surelerde cekirdek
    indirgeme derinligini kucuk tutar). -/
def addDaysFast (d : SimpleDate) (n : Nat) : SimpleDate :=
  let rec loop : Nat → SimpleDate → Nat → SimpleDate
    | 0, cur, _ => cur
    | fuel + 1, cur, rem =>
        let dim := daysInMonth cur.year cur.month
        let leftInMonth := dim - cur.day
        if rem ≤ leftInMonth then
          { cur with day := cur.day + rem }
        else
          let rem' := rem - (leftInMonth + 1)
          let nextStart : SimpleDate :=
            if cur.month < 12 then
              ⟨cur.year, cur.month + 1, 1⟩
            else
              ⟨cur.year + 1, 1, 1⟩
          loop fuel nextStart rem'
  loop (n / 28 + 3) d n

/-- Tatil uzamali ve 2020-2035 Diyanet takvimi korumali hak dusurucu sure / zamanasimi
    degerlendiricisi:
    - `Tatiller2429.nextBusinessDay` 1970 epoch gunu kullandigi icin her iki tarihin de
      gecerli ve `year ≥ 1970` olmasi sarttir; 1970 oncesinde `.undet` doner.
    - `dateLe actionDate (nextBusinessDay rawDeadline)` ise sure korunmustur (`.sat`).
    - Sure asildiginda `nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035` ise
      kesin `.viol` doner; kapsam disinda sahte `.viol` yerine `.undet` korunur. -/
def evalHolidayGuardedDeadline (actionDate rawDeadline : SimpleDate)
    (expiredCode outOfCoverageCode : String) : Verdict :=
  if !(isValidSimpleDate actionDate && isValidSimpleDate rawDeadline &&
      1970 ≤ actionDate.year && 1970 ≤ rawDeadline.year) then
    Verdict.mkUndet (.missingFact "calendar_pre_1970_or_invalid_date")
  else if dateLe actionDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe actionDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact outOfCoverageCode)

/-! ### 1. Alt Sistem 1: Tacir ihbari (TTK m. 18/3), Defter saklama (TTK m. 82 & VUK m. 253) ve Zayi (TTK m. 82/7) -/

/-- TTK m. 18/3 sekil niteligi uzerinde doktrin/ictihat okuma koordinati. -/
inductive M18_3FormNature where
  /-- Baskin Yargitay ve doktrin gorusu: TTK m. 18/3 sekli ispat sartidir. -/
  | proofConditionOnly
  /-- Azinlik / kati lafzi gorus: TTK m. 18/3 sekli gecerlilik sartidir. -/
  | validityCondition
  deriving DecidableEq, Repr

/-- Ticaret ve vergi hukuku okuma profili:
    - `m18_3FormNature`: TTK m. 18/3 sekil niteligi (ispat sarti vs. gecerlilik sarti).
    - `vukM114AppliesHolidayRolloverM18_4`: 213 VUK m. 18/4 tatil uzamasinin VUK m. 114
      tarh zamanasiminda 31 Aralik son gununu ilk is gunune (orn. 2 Ocak) uzatip
      uzatmayacagi uzerindeki Danistay/doktrin ayrimi. -/
structure CommercialTaxReading where
  m18_3FormNature                    : M18_3FormNature
  vukM114AppliesHolidayRolloverM18_4 : Bool
  deriving DecidableEq, Repr

/-- Baskin uygulama okumasi (TTK m. 18/3 = ispat sarti, VUK m. 114'te m. 18/4 tatil uzamasi uygulanir). -/
def r_dominant : CommercialTaxReading :=
  { m18_3FormNature := .proofConditionOnly
    vukM114AppliesHolidayRolloverM18_4 := true }

/-- Kati lafzi okuma (TTK m. 18/3 = gecerlilik sarti, VUK m. 114'te 31 Aralik takvim yili sonu kesindir). -/
def r_strictValidity : CommercialTaxReading :=
  { m18_3FormNature := .validityCondition
    vukM114AppliesHolidayRolloverM18_4 := false }

/-- TTK m. 18/3 kapsamindaki ve kapsam disindaki bildirim turleri. -/
inductive MerchantNoticeKind where
  | defaultNotice
  | terminationNotice
  | rescissionNotice
  | otherOrdinaryNotice
  deriving DecidableEq, Repr

/-- Bildirimin yapildigi kanal (TTK m. 18/3 dort nitelikli kanal vs. olagan e-posta/mesaj). -/
inductive NoticeChannel where
  | notary
  | registeredMail
  | telegraph
  | qualifiedESignatureKep
  | ordinaryEmailOrWhatsapp
  deriving DecidableEq, Repr

/-- TTK m. 18/3 bildirim girdisi (eksik olgular `.unknown` varsayilaniyla korunur). -/
structure MerchantNoticeInput where
  bothPartiesMerchants : TriBool := .unknown
  noticeKind           : MerchantNoticeKind
  channel              : NoticeChannel
  /-- Ispat sarti okumasinda ikrar veya sair yazili delille ispat durumu. -/
  otherWrittenProof    : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Bildirim kanali TTK m. 18/3'te sayilan dort nitelikli kanaldan biri mi? -/
def isQualifiedM18_3Channel : NoticeChannel → Bool
  | .notary                  => true
  | .registeredMail          => true
  | .telegraph               => true
  | .qualifiedESignatureKep  => true
  | .ordinaryEmailOrWhatsapp => false

/-- Bildirim turu TTK m. 18/3 kapsamindaki uc bildirimden (temerrut/fesih/donme) biri mi? -/
def isM18_3RegulatedKind : MerchantNoticeKind → Bool
  | .otherOrdinaryNotice => false
  | _                    => true

/-- TTK m. 18/3 bildirim gecerlilik/ispat degerlendiricisi. -/
def evalMerchantNoticeM18_3 (r : CommercialTaxReading) (inp : MerchantNoticeInput) : Verdict :=
  if isQualifiedM18_3Channel inp.channel || !isM18_3RegulatedKind inp.noticeKind then
    Verdict.mkSat
  else
    match inp.bothPartiesMerchants with
    | .no => Verdict.mkSat
    | .unknown =>
        Verdict.mkUndet (.missingFact "ttk6102_m18_3_merchant_status_unknown")
    | .yes =>
        match r.m18_3FormNature with
        | .validityCondition =>
            Verdict.mkViol "ttk6102_m18_3_unqualified_channel_void_under_validity_reading"
        | .proofConditionOnly =>
            match inp.otherWrittenProof with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "ttk6102_m18_3_unproved_notice_under_proof_reading"
            | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m18_3_written_proof_status_unknown")

/-- 6102 TTK m. 82/5-6: ticari defter ve belgeler ilgili takvim yilinin sonundan itibaren
    10 yil saklanir (`⟨recordYear + 10, 12, 31⟩`). -/
def ttkRetentionEndDate (recordYear : Nat) : SimpleDate :=
  ⟨recordYear + 10, 12, 31⟩

/-- 213 VUK m. 253: vergi defter ve vesikalari ilgili takvim yilini takip eden takvim
    yilindan baslayarak 5 yil saklanir (`⟨recordYear + 5, 12, 31⟩`). -/
def vukRetentionEndDate (recordYear : Nat) : SimpleDate :=
  ⟨recordYear + 5, 12, 31⟩

/-- Defter ve belge saklama/imha inceleme girdisi. -/
structure BookRetentionInput where
  recordYear     : Nat
  evaluationDate : SimpleDate
  deriving DecidableEq, Repr

/-- Degerlendirme tarihinde VUK m. 253 (5 yil) saklama yukumlulugu suruyor mu? -/
def isUnderVukRetention (inp : BookRetentionInput) : Bool :=
  dateLe inp.evaluationDate (vukRetentionEndDate inp.recordYear)

/-- Degerlendirme tarihinde TTK m. 82/5-6 (10 yil) saklama yukumlulugu suruyor mu? -/
def isUnderTtkRetention (inp : BookRetentionInput) : Bool :=
  dateLe inp.evaluationDate (ttkRetentionEndDate inp.recordYear)

/-- VUK m. 253 acisindan imha hukuka uygun mu? -/
def evalVukDestructionM253 (inp : BookRetentionInput) : Verdict :=
  if !(isValidSimpleDate inp.evaluationDate && 1970 ≤ inp.recordYear &&
      inp.recordYear ≤ inp.evaluationDate.year) then
    Verdict.mkUndet (.missingFact "vuk213_m253_invalid_date_or_year")
  else if isUnderVukRetention inp then
    Verdict.mkViol "vuk213_m253_5y_tax_retention_active"
  else
    Verdict.mkSat

/-- TTK m. 82/5-6 acisindan imha hukuka uygun mu? -/
def evalTtkDestructionM82 (inp : BookRetentionInput) : Verdict :=
  if !(isValidSimpleDate inp.evaluationDate && 1970 ≤ inp.recordYear &&
      inp.recordYear ≤ inp.evaluationDate.year) then
    Verdict.mkUndet (.missingFact "ttk6102_m82_5_invalid_date_or_year")
  else if isUnderTtkRetention inp then
    Verdict.mkViol "ttk6102_m82_5_10y_commercial_retention_active"
  else
    Verdict.mkSat

/-- Birlesik VUK m. 253 + TTK m. 82/5-6 defter imha hukuka uygunluk degerlendiricisi. -/
def evalCombinedBookDestruction (inp : BookRetentionInput) : Verdict :=
  Verdict.and (evalVukDestructionM253 inp) (evalTtkDestructionM82 inp)

/-- 6102 TTK m. 82/7 (7417 sayili Kanun m. 55 ile degisik): saklamakla yukumlu olunan defter
    ve belgeler 10 yillik kanuni saklama suresi icinde yangin, su baskini, yer sarsintisi gibi
    bir afet veya hirsizlik sebebiyle ziyaa ugrarsa ogrenmeden itibaren 30 gun icinde zayi
    belgesi istenebilir.
    7440 sayili Kanun m. 10/22 ozel hukmu uyarinca 6/2/2023 Kahramanmaras depremleri nedeniyle
    defter ve belgeleri zayi olan mukellefler 31/7/2023 tarihine kadar (bu tarih dahil) basvurabilir.
    Eksik olgular `.unknown` olarak korunur. -/
structure ZayiCertificateInput where
  /-- Zayi olan defter/belgenin ait oldugu kayit takvim yili (m. 82/5-6 on yillik saklama hesabi). -/
  bookRecordYear                           : Nat
  /-- Afet veya ziya tarihi. -/
  lossDate                                 : SimpleDate
  /-- Tacirin ziyai ogrendigi tarih. -/
  learningDate                             : SimpleDate
  /-- Mahkemeden zayi belgesi isteme (basvuru) tarihi. -/
  applicationDate                          : SimpleDate
  disasterVerified                         : TriBool := .unknown
  merchantFaultless                        : TriBool := .unknown
  /-- 7440 sayili Kanun m. 10/22: 6/2/2023 Kahramanmaras depremleri ozel rejimi kapsaminda mi?
      `.yes` veya `.unknown` iken genel 30 gunluk sure uzerinden sahte `.viol` uretilmez. -/
  subjectTo7440M10_22EarthquakeSpecialRule : TriBool := .unknown
  deriving DecidableEq, Repr

/-- TTK m. 82/7 (7417 sayili Kanun m. 55) ham 30 gunluk son tarih. -/
def zayiRawDeadline (learningDate : SimpleDate) : SimpleDate :=
  addDays learningDate 30

/-- TTK m. 82/7 tatil uzamali fiili son tarih. -/
def zayiEffectiveDeadline (learningDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (zayiRawDeadline learningDate)

/-- 7440 sayili Kanun m. 10/22 6 Subat 2023 depremleri zayi belgesi ozel basvuru son tarihi
    (31/7/2023 Pazartesi, bu tarih dahil). -/
def law7440M10_22EarthquakeDeadline : SimpleDate :=
  ⟨2023, 7, 31⟩

/-- TTK m. 82/7 (7417 sayili Kanun m. 55) & 7440 m. 10/22 zayi belgesi istemi degerlendiricisi:
    - Defter kayit yili, ziya tarihi, ogrenme tarihi ve basvuru tarihinin TAMAMI `≥ 1970` ve
      gecerli takvim tarihi olmalidir; aksi halde `.undet` doner.
    - `subjectTo7440M10_22EarthquakeSpecialRule = .yes` ise 6/2/2023 ve sonrasi ziya icin
      31/7/2023 tarihine kadar (bu tarih dahil) basvuru suresindedir (`.sat`); ogrenmeden
      30 gunluk genel sure daha gecse o sure de korunur.
    - `subjectTo7440M10_22EarthquakeSpecialRule = .unknown` iken genel 30 gunluk sure
      saglanmissa `.sat`, aksi halde sahte `.viol` yerine `.undet` doner. -/
def evalZayiCertificateM82_7 (inp : ZayiCertificateInput) : Verdict :=
  if !(inp.bookRecordYear ≥ 1 &&
      isValidSimpleDate inp.lossDate &&
      isValidSimpleDate inp.learningDate &&
      isValidSimpleDate inp.applicationDate) then
    Verdict.mkUndet (.missingFact "ttk6102_m82_7_invalid_calendar_date")
  else if !(inp.bookRecordYear ≤ inp.lossDate.year &&
      dateLe inp.lossDate inp.learningDate &&
      dateLe inp.learningDate inp.applicationDate) then
    Verdict.mkUndet (.missingFact "ttk6102_m82_7_inconsistent_chronology")
  else if !(1970 ≤ inp.bookRecordYear &&
      1970 ≤ inp.lossDate.year &&
      1970 ≤ inp.learningDate.year &&
      1970 ≤ inp.applicationDate.year) then
    Verdict.mkUndet (.missingFact "ttk6102_m82_7_pre_1970_date_unsupported")
  else
    let vWithinRetention : Verdict :=
      if dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) then
        Verdict.mkSat
      else
        Verdict.mkViol "ttk6102_m82_7_loss_outside_10y_retention_period"
    let vGeneralDeadline :=
      evalHolidayGuardedDeadline inp.applicationDate (zayiRawDeadline inp.learningDate)
        "ttk6102_m82_7_30d_forfeiture_expired"
        "ttk6102_m82_7_holiday_calendar_out_of_coverage"
    let vDeadline : Verdict :=
      match inp.subjectTo7440M10_22EarthquakeSpecialRule with
      | .no => vGeneralDeadline
      | .yes =>
          if !dateLe ⟨2023, 2, 6⟩ inp.lossDate then
            Verdict.mkUndet (.missingFact "law7440_m10_22_loss_before_2023_02_06_earthquake")
          else if dateLe inp.applicationDate law7440M10_22EarthquakeDeadline then
            Verdict.mkSat
          else
            vGeneralDeadline
      | .unknown =>
          if vGeneralDeadline.status == .sat then
            Verdict.mkSat
          else
            Verdict.mkUndet (.missingFact "law7440_m10_22_earthquake_special_rule_status_unknown")
    let vDisaster : Verdict :=
      match inp.disasterVerified with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m82_7_no_qualifying_disaster_or_loss"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m82_7_disaster_fact_unknown")
    let vFaultless : Verdict :=
      match inp.merchantFaultless with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m82_7_merchant_at_fault"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk82_7_zayi_kusursuzluk_takdiri"))
    Verdict.andAll [vWithinRetention, vDeadline, vDisaster, vFaultless]

/-! ### 2. Alt Sistem 2: Anonim Sirket Genel Kurul Nisaplari (6102 TTK m. 418, m. 421 & 6362 SPKn m. 23, m. 29/6) -/

/-- Genel kurul toplanti turu (ilk toplanti vs. ikinci/izleyen toplanti). -/
inductive MeetingRound where
  | firstMeeting
  | secondOrSubsequentMeeting
  deriving DecidableEq, Repr

/-- 6102 TTK m. 418 ve m. 421 kapsamindaki genel kurul karar kategorileri. -/
inductive ResolutionCategory where
  /-- TTK m. 418: olagan genel kurul kararlari (1. toplanti 1/4 sermaye + korunma,
      2. toplanti nisapsiz; karar mevcut oylarin cogunlugu). -/
  | ordinaryM418
  /-- TTK m. 421/1: genel esas sozlesme degisikligi (1. toplanti 1/2 sermaye, 1 ay icindeki
      2. toplanti 1/3 sermaye; karar mevcut oylarin cogunlugu; nisap dusurme ve nispi cogunluk yasak). -/
  | standardCharterAmendmentM421_1
  /-- TTK m. 421/2: bilanco zararlarini kapatma ikincil yukumlulugu (a) veya sirket merkezinin
      yurt disina tasinmasi (b) -> tum sermayenin oybirligi (izleyen toplantilarda ayni, m. 421/4). -/
  | unanimityM421_2
  /-- TTK m. 421/3: isletme konusunun tamamen degistirilmesi (a), imtiyazli pay olusturulmasi (b),
      nama yazili pay devrinin sinirlandirilmasi (c) -> tum sermayenin %75'i (izleyen toplantilarda ayni, m. 421/4). -/
  | supermajority75M421_3
  /-- TTK m. 421/5: yalniz paylari borsada islem goren sirketlerde sermaye artirimi / kayitli
      sermaye tavani / birlesme-bolunme-tur degistirme -> esas sozlesmede daha agir nisap yoksa
      TTK m. 418 toplanti nisabi uygulanir; 6362 SPKn m. 23 onemli nitelikteki islemlerde
      SPKn m. 29/6 2/3 nitelikli oy kurali denetlenir. -/
  | listedCarveOutM421_5
  deriving DecidableEq, Repr

/-- Esas sozlesmedeki nisap duzenlemesi kaydi (TTK m. 421/1 c. 4 & m. 421/5). -/
structure ArticlesQuorumClause where
  /-- Esas sozlesme kanuni nisabi dusurmeye mi calisiyor? (TTK m. 421/1 c. 4 -> kesin gecersiz) -/
  attemptsToLowerStatutoryQuorum : Bool := false
  /-- Esas sozlesme nispi cogunluk mu ongoruyor? (TTK m. 421/1 c. 4 -> kesin gecersiz) -/
  specifiesRelativeMajority      : Bool := false
  /-- Esas sozlesmede kanundan daha agir yuzde nisap (0 = yok, 1..100 = yuzde).
      Kanuni alt sinirin altinda yazilan yuzde gecersiz dusurme sayilir ve kanuni nisabi dusurmez. -/
  aggravatedQuorumPercent        : Nat := 0
  deriving DecidableEq, Repr

/-- Anonim sirket genel kurul toplanti ve karar nisabi girdisi (eksik olgular `.unknown` / `none`). -/
structure GeneralAssemblyQuorumInput where
  category                        : ResolutionCategory
  round                           : MeetingRound
  totalCapital                    : Nat
  presentCapital                  : Nat
  /-- Toplantida hazir bulunan oy sayisi (TTK m. 434 & m. 479 oyda imtiyaz sebebiyle
      `presentCapital`'dan farkli olabilir; m. 418/2 ve m. 421/1 karar nisabi oya gore hesaplanir). -/
  presentVotes                    : Nat
  yesVotes                        : Nat
  /-- m. 421/2 ve m. 421/3 sermaye esasli olumlu oy nisabi icin olumlu oy veren sermaye payi.
      `none` iken yalniz `presentVotes == presentCapital` (oyda imtiyazsiz bire-bir esitlik)
      durumunda `yesVotes` esas alinir; aksi halde `.undet` doner. -/
  yesCapital                      : Option Nat := none
  /-- TTK m. 418/1: toplanti nisabinin toplanti suresince korunmasi sarti. -/
  quorumPreservedThroughout       : TriBool := .unknown
  /-- TTK m. 421/1 c. 2: ikinci toplantinin ilk toplantidan itibaren en gec 1 ay icinde yapilmasi. -/
  secondMeetingWithinOneMonth     : TriBool := .unknown
  /-- TTK m. 421/5: paylarin borsada islem gorup gormedigi (siradan halka acik sirket yetmez). -/
  sharesTradedOnExchange          : TriBool := .unknown
  /-- 6362 SPKn m. 23 & m. 29/6: islemin onemli nitelikte islem olup olmadigi
      (esas sozlesmede daha agir nisap yoksa toplanti nisabi aranmaksizin 2/3 nitelikli oy;
      sermayenin %50'si hazirsa mevcut oylarin cogunlugu). -/
  isSpknM23SignificantTransaction : TriBool := .unknown
  /-- 6102 TTK m. 479/3-a: esas sozlesme degisikligi kararinda oyda imtiyaz kullanildi mi?
      `standardCharterAmendmentM421_1`, `unanimityM421_2` ve `supermajority75M421_3`
      kategorilerinde ayrica `presentVotes > presentCapital` durumu da m. 479/3-a ihlali sayilir. -/
  privilegedVotesUsedInArticlesAmendment : Bool := false
  /-- Esas sozlesmedeki nisap kaydi. -/
  articlesClause                  : ArticlesQuorumClause := {}
  /-- Halka acik ortaklik mi (6362 SPKn m. 29/3, 29/6)? Paylari borsada islem goren
      ortaklik halka aciktir. -/
  isPublicCompany                 : TriBool := .unknown
  /-- 6362 m. 29/6: yeni pay alma hakkinin kisitlanmasi, bu yetkinin yonetim kuruluna
      verilmesi veya sermaye azaltimi karari mi? (6102 m. 436/1 kapsaminda taraf olan
      ortaklarin oydan yoksunlugu girdilerden cikarilmis varsayilir.) -/
  isPreemptionRestrictionOrCapitalReduction : TriBool := .no
  /-- Okuma: m. 29/3'un "m. 418 uygulanir" kurali TTK m. 421/3 konularini da kapsar mi
      (varsayilan: metindeki istisnalar yalniz merkez nakli ve bilanco zarari kapatma)? -/
  spkn29_3CoversM421_3            : Bool := true
  deriving DecidableEq, Repr

/-- 6102 TTK m. 418 & m. 421 degerlendirme sonucu:
    esas sozlesmedeki nisap kaydinin gecerliligi ile somut kararin kanuni (ve gecerli
    agirlastirilmis) nisaplari saglayip saglamadigi ayri alanlarda raporlanir. -/
structure GeneralAssemblyQuorumResult where
  charterClauseValidity    : Verdict
  resolutionQuorumValidity : Verdict
  deriving DecidableEq

/-- TTK m. 479/3-a: kategori dogrudan esas sozlesme degisikligi mi?
    (`m. 421/1`, `m. 421/2` ve `m. 421/3` daima esas sozlesme degisikligidir; oyda imtiyaz
    kullanilamaz.) -/
def isArticlesAmendmentCategory : ResolutionCategory → Bool
  | .standardCharterAmendmentM421_1 => true
  | .unanimityM421_2                => true
  | .supermajority75M421_3          => true
  | .ordinaryM418                   => false
  | .listedCarveOutM421_5           => false

/-- TTK m. 421/1 c. 2 somut takvim yardimcisi: ikinci toplanti ilk toplantidan itibaren en gec
    1 ay icinde yapildi mi? -/
def isSecondMeetingWithinOneMonthDate (firstMeetingDate secondMeetingDate : SimpleDate) : Bool :=
  isValidSimpleDate firstMeetingDate &&
    isValidSimpleDate secondMeetingDate &&
    dateLe firstMeetingDate secondMeetingDate &&
    dateLe secondMeetingDate (addMonthsClamped firstMeetingDate 1)

/-- Sermaye ve oy aritmetiginin tutarlilik onkosulu:
    - `totalCapital > 0`, `presentCapital ≤ totalCapital`, `yesVotes ≤ presentVotes`,
    - sermaye hazir degilken oy olamaz (`presentCapital > 0 || presentVotes == 0`),
    - `yesCapital = some yc` verildiginde:
      * `yc ≤ presentCapital`,
      * oy kullanilmadan sermaye olumlu oy veremez ve tersi (`(yc == 0) == (yesVotes == 0)`),
      * tum hazir sermaye olumlu oy vermisse tum hazir oylar olumlu olmalidir,
      * bire-bir oy-sermaye esitliginde (`presentVotes == presentCapital`) `yc == yesVotes` olmalidir. -/
def hasValidCapitalVoteArithmetic (inp : GeneralAssemblyQuorumInput) : Bool :=
  inp.totalCapital > 0 &&
    inp.presentCapital ≤ inp.totalCapital &&
    inp.yesVotes ≤ inp.presentVotes &&
    (inp.presentCapital > 0 || inp.presentVotes == 0) &&
    (match inp.yesCapital with
     | none    => true
     | some yc =>
         yc ≤ inp.presentCapital &&
         ((yc == 0) == (inp.yesVotes == 0)) &&
         !(yc == inp.presentCapital && inp.presentVotes > 0 && inp.yesVotes < inp.presentVotes) &&
         (inp.presentVotes != inp.presentCapital || yc == inp.yesVotes))

/-- Sermaye, oy ve esas sozlesme yuzdesi tam aritmetik tutarlilik onkosulu. -/
def hasValidQuorumArithmetic (inp : GeneralAssemblyQuorumInput) : Bool :=
  hasValidCapitalVoteArithmetic inp &&
    inp.articlesClause.aggravatedQuorumPercent ≤ 100

/-- Esas sozlesmede yazili yuzde nisap ilgili kategori ve toplanti turundeki kanuni alt siniri
    dusuruyor mu? (`0` = esas sozlesmede ek yuzde yok.) -/
def aggravatedPercentLowersStatutory (cat : ResolutionCategory) (round : MeetingRound) (pct : Nat) : Bool :=
  if pct == 0 then false
  else
    match cat, round with
    | .ordinaryM418, .firstMeeting => pct < 25
    | .ordinaryM418, .secondOrSubsequentMeeting => false
    | .standardCharterAmendmentM421_1, .firstMeeting => pct < 50
    | .standardCharterAmendmentM421_1, .secondOrSubsequentMeeting => 3 * pct < 100
    | .unanimityM421_2, _ => pct < 100
    | .supermajority75M421_3, _ => pct < 75
    | .listedCarveOutM421_5, .firstMeeting => pct < 25
    | .listedCarveOutM421_5, .secondOrSubsequentMeeting => false

/-- 6102 TTK m. 418, m. 421, m. 479/3-a & 6362 SPKn m. 23, m. 29/6 genel kurul nisap degerlendiricisi:
    - Tutarsiz sermaye/oy aritmetigi (orn. `yesCapital = some 100` iken `yesVotes = 0`) `.undet` doner.
    - TTK m. 479/3-a: esas sozlesme degisikliklerinde oyda imtiyaz kullanimi `.viol` uretir.
    - 6362 SPKn m. 29/6: borsada islem goren halka acik ortakliklarda onemli nitelikteki
      islemlerde esas sozlesmede daha agir nisap yoksa toplanti nisabi aranmaksizin genel kurula
      katilan oy hakkini haiz paylarin 2/3 olumlu oyu yeterlidir (sermayenin en az %50'si
      hazirsa mevcut oylarin cogunlugu). -/
def evalGeneralAssemblyQuorumTtk (inp : GeneralAssemblyQuorumInput) : GeneralAssemblyQuorumResult :=
  if !hasValidCapitalVoteArithmetic inp then
    let u := Verdict.mkUndet (.missingFact "ttk6102_ga_invalid_capital_or_vote_arithmetic")
    { charterClauseValidity := u, resolutionQuorumValidity := u }
  else if inp.articlesClause.aggravatedQuorumPercent > 100 then
    let u := Verdict.mkUndet (.missingFact "ttk6102_ga_invalid_aggravated_percent")
    { charterClauseValidity := u, resolutionQuorumValidity := u }
  else
    let isSpkn29_6 :=
      inp.category == .listedCarveOutM421_5 && inp.isSpknM23SignificantTransaction == .yes
    let lowersByPct :=
      if isSpkn29_6 then false
      else aggravatedPercentLowersStatutory inp.category inp.round inp.articlesClause.aggravatedQuorumPercent
    let vCharterClause : Verdict :=
      if inp.articlesClause.attemptsToLowerStatutoryQuorum ||
          inp.articlesClause.specifiesRelativeMajority then
        Verdict.mkViol "ttk6102_m421_1_c4_lowered_or_relative_quorum_clause_void"
      else if lowersByPct then
        Verdict.mkViol "ttk6102_ga_articles_clause_lowers_statutory_quorum"
      else
        Verdict.mkSat
    let vNoPrivilegeM479_3_a : Verdict :=
      if inp.privilegedVotesUsedInArticlesAmendment ||
          (isArticlesAmendmentCategory inp.category && inp.presentVotes > inp.presentCapital) then
        Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else
        Verdict.mkSat
    let vDecisionSimpleMajority : Verdict :=
      if 2 * inp.yesVotes > inp.presentVotes then
        Verdict.mkSat
      else
        Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met"
    let vPreserved : Verdict :=
      match inp.quorumPreservedThroughout with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown")
    let vAggravatedPresent : Verdict :=
      if inp.articlesClause.aggravatedQuorumPercent == 0 || lowersByPct ||
          100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital then
        Verdict.mkSat
      else
        Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met"
    let resolvedYesCapital? : Option Nat :=
      match inp.yesCapital with
      | some yc => some yc
      | none    => if inp.presentVotes == inp.presentCapital then some inp.yesVotes else none
    let vResolution : Verdict :=
      match inp.category with
      | .ordinaryM418 =>
          let vMeeting : Verdict :=
            match inp.round with
            | .firstMeeting =>
                let vQuarter :=
                  if 4 * inp.presentCapital ≥ inp.totalCapital then
                    Verdict.mkSat
                  else
                    Verdict.mkViol "ttk6102_m418_1_first_meeting_25pct_quorum_not_met"
                Verdict.andAll [vQuarter, vPreserved, vAggravatedPresent]
            | .secondOrSubsequentMeeting =>
                if inp.articlesClause.aggravatedQuorumPercent > 0 && !lowersByPct then
                  Verdict.and vAggravatedPresent vPreserved
                else
                  Verdict.mkSat
          Verdict.and vMeeting vDecisionSimpleMajority
      | .standardCharterAmendmentM421_1 =>
          let vMeeting : Verdict :=
            match inp.round with
            | .firstMeeting =>
                if 2 * inp.presentCapital ≥ inp.totalCapital then
                  Verdict.mkSat
                else
                  Verdict.mkViol "ttk6102_m421_1_first_meeting_50pct_quorum_not_met"
            | .secondOrSubsequentMeeting =>
                let vTiming : Verdict :=
                  match inp.secondMeetingWithinOneMonth with
                  | .yes     => Verdict.mkSat
                  | .no      => Verdict.mkViol "ttk6102_m421_1_second_meeting_after_one_month"
                  | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m421_1_second_meeting_timing_unknown")
                let vThird : Verdict :=
                  if 3 * inp.presentCapital ≥ inp.totalCapital then
                    Verdict.mkSat
                  else
                    Verdict.mkViol "ttk6102_m421_1_second_meeting_one_third_quorum_not_met"
                Verdict.and vTiming vThird
          Verdict.andAll [vNoPrivilegeM479_3_a, vMeeting, vAggravatedPresent, vDecisionSimpleMajority]
      | .unanimityM421_2 =>
          let vUnan : Verdict :=
            match resolvedYesCapital? with
            | none =>
                Verdict.mkUndet (.missingFact "ttk6102_m421_2_yes_capital_unknown_with_vote_privilege")
            | some yc =>
                if yc == inp.totalCapital then
                  Verdict.mkSat
                else
                  Verdict.mkViol "ttk6102_m421_2_unanimity_100pct_required"
          Verdict.and vNoPrivilegeM479_3_a vUnan
      | .supermajority75M421_3 =>
          let vSuperAll : Verdict :=
            match resolvedYesCapital? with
            | none =>
                Verdict.mkUndet (.missingFact "ttk6102_m421_3_yes_capital_unknown_with_vote_privilege")
            | some yc =>
                let vSuper : Verdict :=
                  if 4 * yc ≥ 3 * inp.totalCapital then
                    Verdict.mkSat
                  else
                    Verdict.mkViol "ttk6102_m421_3_75pct_supermajority_required"
                let vAggravatedYes : Verdict :=
                  if inp.articlesClause.aggravatedQuorumPercent == 0 || lowersByPct ||
                      100 * yc ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital then
                    Verdict.mkSat
                  else
                    Verdict.mkViol "ttk6102_m421_3_articles_aggravated_yes_quorum_not_met"
                Verdict.and vSuper vAggravatedYes
          Verdict.and vNoPrivilegeM479_3_a vSuperAll
      | .listedCarveOutM421_5 =>
          let vExchange : Verdict :=
            match inp.sharesTradedOnExchange with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "ttk6102_m421_5_requires_shares_traded_on_exchange"
            | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m421_5_exchange_listing_status_unknown")
          match inp.isSpknM23SignificantTransaction with
          | .no =>
              let vMeeting : Verdict :=
                match inp.round with
                | .firstMeeting =>
                    let vQuarter :=
                      if 4 * inp.presentCapital ≥ inp.totalCapital then
                        Verdict.mkSat
                      else
                        Verdict.mkViol "ttk6102_m421_5_m418_first_meeting_25pct_quorum_not_met"
                    Verdict.andAll [vQuarter, vPreserved, vAggravatedPresent]
                | .secondOrSubsequentMeeting =>
                    if inp.articlesClause.aggravatedQuorumPercent > 0 && !lowersByPct then
                      Verdict.and vAggravatedPresent vPreserved
                    else
                      Verdict.mkSat
              Verdict.andAll [vNoPrivilegeM479_3_a, vExchange, vMeeting, vDecisionSimpleMajority]
          | .yes =>
              let vSpknMeeting : Verdict :=
                if inp.articlesClause.aggravatedQuorumPercent > 0 then
                  Verdict.and vAggravatedPresent vPreserved
                else
                  Verdict.mkSat
              let vSpknDecision : Verdict :=
                if 2 * inp.presentCapital ≥ inp.totalCapital then
                  vDecisionSimpleMajority
                else if inp.presentVotes > 0 && 3 * inp.yesVotes ≥ 2 * inp.presentVotes then
                  Verdict.mkSat
                else
                  Verdict.mkViol "spkn6362_m29_6_two_thirds_vote_required"
              Verdict.andAll [vNoPrivilegeM479_3_a, vExchange, vSpknMeeting, vSpknDecision]
          | .unknown =>
              Verdict.andAll [vNoPrivilegeM479_3_a, vExchange, vDecisionSimpleMajority,
                Verdict.mkUndet (.missingFact "spkn6362_m23_m29_6_significant_transaction_status_unknown")]
    { charterClauseValidity := vCharterClause, resolutionQuorumValidity := vResolution }

/-- Halka acik ortaklik durumu (borsada islem goren paylar halka aciklik demektir). -/
def effectivePublicCompany (inp : GeneralAssemblyQuorumInput) : TriBool :=
  if inp.sharesTradedOnExchange == .yes then .yes else inp.isPublicCompany

/-- 6362 m. 29/6 kapsaminda bir karar mi? -/
def isSpkn29_6Matter (inp : GeneralAssemblyQuorumInput) : Bool :=
  inp.isSpknM23SignificantTransaction == .yes ||
    inp.isPreemptionRestrictionOrCapitalReduction == .yes

/-- 6362 m. 29/3 halka acik ortaklikta TTK m. 421'in yerine m. 418 nisabi gecen kategori mi? -/
def isSpkn29_3Category (inp : GeneralAssemblyQuorumInput) : Bool :=
  inp.category == .standardCharterAmendmentM421_1 ||
    (inp.category == .supermajority75M421_3 && inp.spkn29_3CoversM421_3)

/-- 6362 m. 29/6: esas sozlesmede daha agir oran yoksa toplanti nisabi aranmaksizin katilan
    oylarin 2/3'u; sermayenin en az yarisi hazirsa katilan oylarin cogunlugu. -/
def evalSpkn29_6Resolution (inp : GeneralAssemblyQuorumInput) : Verdict :=
  let vAggravated : Verdict :=
    if 100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital then
      Verdict.mkSat
    else
      Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met"
  let vDecision : Verdict :=
    if 2 * inp.presentCapital ≥ inp.totalCapital then
      if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met"
    else if inp.presentVotes > 0 && 3 * inp.yesVotes ≥ 2 * inp.presentVotes then
      Verdict.mkSat
    else
      Verdict.mkViol "spkn6362_m29_6_two_thirds_vote_required"
  Verdict.and vAggravated vDecision

/-- 6362 m. 29 halka acik ortaklik kurallari (m. 29/6 once, sonra m. 29/3), aksi halde TTK.
    Halka aciklik bilinmiyor ve iki rejim farkli sonuc veriyorsa `.undet`. -/
def evalGeneralAssemblyQuorum (inp : GeneralAssemblyQuorumInput) : GeneralAssemblyQuorumResult :=
  let ttk := evalGeneralAssemblyQuorumTtk inp
  if !hasValidQuorumArithmetic inp || inp.category == .unanimityM421_2 then
    ttk
  else
    let publicResult : Option Verdict :=
      if isSpkn29_6Matter inp then
        some (evalSpkn29_6Resolution inp)
      else if isSpkn29_3Category inp then
        let as418 := evalGeneralAssemblyQuorumTtk { inp with category := .ordinaryM418 }
        some (if inp.privilegedVotesUsedInArticlesAmendment || inp.presentVotes > inp.presentCapital then
          Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
        else as418.resolutionQuorumValidity)
      else none
    match publicResult, effectivePublicCompany inp with
    | none, _ => ttk
    | some _, .no => ttk
    | some v, .yes => { ttk with resolutionQuorumValidity := v }
    | some v, .unknown =>
        if v.status == ttk.resolutionQuorumValidity.status then ttk
        else
          { ttk with resolutionQuorumValidity :=
              Verdict.mkUndet (.missingFact "spkn6362_m29_public_company_status_unknown") }

/-- 6362 m. 29 kurallarinin devreye girmedigi haller (oybirligi konulari, halka kapali
    ortaklik veya m. 29 kapsami disindaki karar). -/
def spknM29Inapplicable (inp : GeneralAssemblyQuorumInput) : Bool :=
  inp.category == .unanimityM421_2 || effectivePublicCompany inp == .no ||
    (!isSpkn29_6Matter inp && !isSpkn29_3Category inp)

theorem evalGeneralAssemblyQuorum_eq_ttk (inp : GeneralAssemblyQuorumInput)
    (h : spknM29Inapplicable inp = true) :
    evalGeneralAssemblyQuorum inp = evalGeneralAssemblyQuorumTtk inp := by
  unfold spknM29Inapplicable at h
  unfold evalGeneralAssemblyQuorum
  dsimp only
  split
  · rfl
  · rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.not_eq_false] at hc
    have hu : (inp.category == .unanimityM421_2) = false := by
      simpa using hc.2
    simp only [hu, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    rcases h with h | ⟨h6, h3⟩
    · have he : effectivePublicCompany inp = .no := by simpa using h
      rw [he]
      split <;> rename_i heq <;> first | rfl | (cases heq)
    · simp [h6, h3]

theorem evalGeneralAssemblyQuorum_eq_ttk_of_invalid (inp : GeneralAssemblyQuorumInput)
    (h : hasValidQuorumArithmetic inp = false) :
    evalGeneralAssemblyQuorum inp = evalGeneralAssemblyQuorumTtk inp := by
  simp [evalGeneralAssemblyQuorum, h]

/-- 6362 m. 29/3 ve 29/6 taniklari. -/
theorem spkn_m29_public_company_witnesses :
    (evalGeneralAssemblyQuorum
      { category := .listedCarveOutM421_5, round := .firstMeeting, totalCapital := 100,
        presentCapital := 60, presentVotes := 60, yesVotes := 40, quorumPreservedThroughout := .yes,
        isPublicCompany := .yes, sharesTradedOnExchange := .no,
        isSpknM23SignificantTransaction := .yes }).resolutionQuorumValidity.status = .sat ∧
    (evalGeneralAssemblyQuorum
      { category := .ordinaryM418, round := .firstMeeting, totalCapital := 100,
        presentCapital := 40, presentVotes := 40, yesVotes := 22, quorumPreservedThroughout := .yes,
        isPublicCompany := .yes,
        isSpknM23SignificantTransaction := .yes }).resolutionQuorumValidity.status = .viol ∧
    (evalGeneralAssemblyQuorum
      { category := .standardCharterAmendmentM421_1, round := .firstMeeting, totalCapital := 100,
        presentCapital := 30, presentVotes := 30, yesVotes := 30, quorumPreservedThroughout := .yes,
        isPublicCompany := .yes }).resolutionQuorumValidity.status = .sat ∧
    (evalGeneralAssemblyQuorum
      { category := .standardCharterAmendmentM421_1, round := .firstMeeting, totalCapital := 100,
        presentCapital := 30, presentVotes := 30, yesVotes := 30,
        quorumPreservedThroughout := .yes }).resolutionQuorumValidity.status = .undet := by
  decide

/-! ### 3. Alt Sistem 3: Genel Kurul Kararlarinin Butlani (TTK m. 447) vs. Iptali (TTK m. 445-446) -/

/-- 6102 TTK m. 447 butlan tespit istemi girdisi (3 aylik hak dusurucu sureye tabi degildir).
    - Tum butlan bayraklari `.unknown` varsayilanindadir (eksik olgular sessizce `.no` sayilmaz).
    - `m. 447/1` "ozellikle" ibaresi sinirsiz sayimdir (`otherGeneralNullityGround`).
    - Moroglu ayrimi: tek bir toplantiya haksiz alinmama (`singleMeetingExclusionM446_1_b`)
      butlan degil `m. 446/1-b` iptal sebebidir; `m. 447/1-a` surekli/genel katilma hakki
      kaldirilmasi veya sinirlandirilmasini arar. -/
structure NullityClaimInputM447 where
  resolutionDate                                : SimpleDate
  claimDate                                     : SimpleDate
  /-- m. 447/1-a: pay sahibinin genel kurula katilma, asgari oy, dava vb. vazgecilmez
      haklarini genel/surekli olarak sinirlandirma veya kaldirma. -/
  permanentDeprivationOfAttendanceRightM447_1_a : TriBool := .unknown
  /-- m. 446/1-b (Moroglu ayrimi): pay sahibinin yalniz tek bir toplantiya haksiz alinmamasi/men
      edilmesi; tek basina m. 447 butlan sebebi degil, m. 446/1-b iptal nedenidir. -/
  singleMeetingExclusionM446_1_b                : TriBool := .unknown
  /-- m. 447/1-b: bilgi alma, inceleme ve denetleme haklarini kanunen izin verilen olcu disinda sinirlandirma. -/
  m447_b_limitsInfoAuditRightsUnlawfully        : TriBool := .unknown
  /-- m. 447/1-c: anonim sirketin temel yapisini bozma veya sermayenin korunmasi hukumlerine aykirilik. -/
  m447_c_breaksCoreStructureOrCapitalProt       : TriBool := .unknown
  /-- m. 447/1 "ozellikle" ibaresi kapsamindaki sair genel butlan nedenleri (orn. TBK m. 27). -/
  otherGeneralNullityGround                     : TriBool := .unknown
  deriving DecidableEq, Repr

/-- TTK m. 447 butlan tespit degerlendiricisi:
    - 3 aylik hak dusurucu sure uygulanmaz; takvim gecerliligi (`year ≥ 1`) ve sozluksel
      kronolojik sira (`dateLe resolutionDate claimDate`) denetlenir.
    - Dort butlan dayanagindan (`m447_1_a`, `m447_1_b`, `m447_1_c`, `otherGeneralNullityGround`)
      herhangi biri `.yes` ise butlan gerceklesmistir (`.sat`).
    - Uc sayili bent `.no` olsa dahi `otherGeneralNullityGround = .unknown` iken sinirsiz sayim
      ("ozellikle") nedeniyle `.undet` doner, asla sahte `.viol` uretmez.
    - Yalniz tek toplantiya haksiz alinmama (`singleMeetingExclusionM446_1_b = .yes`) tek basina
      butlan yaratmaz; tum butlan dayanaklari `.no` ise m. 446/1-b ayrim kodu ile `.viol` doner. -/
def evalNullityClaimM447 (inp : NullityClaimInputM447) : Verdict :=
  if !(isValidSimpleDate inp.resolutionDate && isValidSimpleDate inp.claimDate) then
    Verdict.mkUndet (.missingFact "ttk6102_m447_invalid_calendar_date")
  else if !dateLe inp.resolutionDate inp.claimDate then
    Verdict.mkUndet (.missingFact "ttk6102_m447_claim_before_resolution")
  else
    let noNullityCode :=
      if inp.singleMeetingExclusionM446_1_b == .yes then
        "ttk6102_m446_1_b_single_meeting_exclusion_is_annulment_not_nullity"
      else
        "ttk6102_m447_no_nullity_ground"
    let vA : Verdict :=
      match inp.permanentDeprivationOfAttendanceRightM447_1_a with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol noNullityCode
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m447_a_permanent_deprivation_unknown")
    let vB : Verdict :=
      match inp.m447_b_limitsInfoAuditRightsUnlawfully with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m447_b_not_established"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m447_b_info_audit_rights_unknown")
    let vC : Verdict :=
      match inp.m447_c_breaksCoreStructureOrCapitalProt with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m447_c_not_established"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk447_c_temel_yapi_sermaye_koruma"))
    let vOther : Verdict :=
      match inp.otherGeneralNullityGround with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m447_other_general_nullity_not_established"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk447_1_ozellikle_genel_butlan_nedeni"))
    Verdict.orAll noNullityCode [vA, vB, vC, vOther]

/-- 6102 TTK m. 446 iptal davasi acabilecek kisiler (dava ehliyeti / sifati). -/
inductive AnnulmentStandingBasis where
  /-- m. 446/1-a: toplantida hazir bulunup olumsuz oy veren ve muhalefetini tutanaga gecirten pay sahibi. -/
  | presentNegativeDissentInMinutes
  /-- m. 446/1-b: usulsuz cagri, gundem eksikligi, yetkisiz katilim veya tek toplantiya haksiz men
      (aykiriligin kararin alinmasinda etkili olmasi sartiyla). -/
  | proceduralDefectWithCausalImpact (causalImpactOnResolution : TriBool)
  /-- m. 446/1-c: yonetim kurulu. -/
  | boardOfDirectors
  /-- m. 446/1-d: kararlarin yerine getirilmesi kisisel sorumluluguna yol acacak yonetim kurulu uyesi. -/
  | directorWithPersonalLiability
  /-- m. 446 kapsaminda dava ehliyeti bulunmayan davaci. -/
  | noStatutoryStanding
  deriving DecidableEq, Repr

/-- 6102 TTK m. 445-446 genel kurul karari iptal davasi girdisi. -/
structure AnnulmentClaimInputM445 where
  resolutionDate                     : SimpleDate
  filingDate                         : SimpleDate
  standing                           : AnnulmentStandingBasis
  /-- m. 445: kanuna, esas sozlesmeye veya ozellikle durustluk kuralina aykirilik. -/
  contraryToLawOrArticlesOrGoodFaith : TriBool := .unknown
  deriving DecidableEq, Repr

/-- TTK m. 445 ham 3 aylik hak dusurucu sure sonu. -/
def annulmentRawDeadlineM445 (resolutionDate : SimpleDate) : SimpleDate :=
  addMonthsClamped resolutionDate 3

/-- TTK m. 445 tatil uzamali 3 aylik hak dusurucu sure sonu. -/
def annulmentEffectiveDeadlineM445 (resolutionDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (annulmentRawDeadlineM445 resolutionDate)

/-- TTK m. 446 iptal davasi sifati (ehliyet) degerlendiricisi. -/
def evalAnnulmentStandingM446 : AnnulmentStandingBasis → Verdict
  | .presentNegativeDissentInMinutes => Verdict.mkSat
  | .proceduralDefectWithCausalImpact .yes => Verdict.mkSat
  | .proceduralDefectWithCausalImpact .no =>
      Verdict.mkViol "ttk6102_m446_1_b_no_causal_impact_on_resolution"
  | .proceduralDefectWithCausalImpact .unknown =>
      Verdict.mkUndet (.openTexture (.custom "ttk446_1_b_karara_etki_illiyet"))
  | .boardOfDirectors => Verdict.mkSat
  | .directorWithPersonalLiability => Verdict.mkSat
  | .noStatutoryStanding => Verdict.mkViol "ttk6102_m446_lacks_statutory_standing"

/-- TTK m. 445-446 iptal davasi birlesik degerlendiricisi (3 aylik hak dusurucu sure +
    m. 446 dava sifati + m. 445 esasa iliskin aykirilik). -/
def evalAnnulmentClaimM445_446 (inp : AnnulmentClaimInputM445) : Verdict :=
  if !(isValidSimpleDate inp.resolutionDate && isValidSimpleDate inp.filingDate) then
    Verdict.mkUndet (.missingFact "ttk6102_m445_invalid_calendar_date")
  else if !dateLe inp.resolutionDate inp.filingDate then
    Verdict.mkUndet (.missingFact "ttk6102_m445_filing_before_resolution")
  else if !(1970 ≤ inp.resolutionDate.year && 1970 ≤ inp.filingDate.year) then
    Verdict.mkUndet (.missingFact "ttk6102_m445_pre_1970_date_unsupported")
  else
    let vDeadline :=
      evalHolidayGuardedDeadline inp.filingDate (annulmentRawDeadlineM445 inp.resolutionDate)
        "ttk6102_m445_3m_forfeiture_expired"
        "ttk6102_m445_holiday_calendar_out_of_coverage"
    let vStanding := evalAnnulmentStandingM446 inp.standing
    let vSubstantive : Verdict :=
      match inp.contraryToLawOrArticlesOrGoodFaith with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "ttk6102_m445_no_substantive_illegality"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk445_kanun_esas_sozlesme_durustluk"))
    Verdict.andAll [vDeadline, vStanding, vSubstantive]

/-! ### 4. Alt Sistem 4: Deniz Tasiyaninin Sorumluluk Sinirlari ve Sureleri (6102 TTK m. 1186 & m. 1188) -/

/-- TTK m. 1186/1 koli/unite basina tavan: 666.67 SDR = 66667 SDR-cent (`1 SDR = 100 sdrCents`). -/
def packageCapSdrCents (packages : Nat) : Nat :=
  66667 * packages

/-- TTK m. 1186/1 brut agirlik basina tavan: 2.00 SDR/kg = 200 SDR-cent/kg. -/
def weightCapSdrCents (grossWeightKg : Nat) : Nat :=
  200 * grossWeightKg

/-- TTK m. 1186/1 kanuni ziya/hasar tavan hesabi: koli ve agirlik tavanlarindan hangisi yuksekse o. -/
def statutoryCargoCapSdrCents (packages grossWeightKg : Nat) : Nat :=
  Nat.max (packageCapSdrCents packages) (weightCapSdrCents grossWeightKg)

/-- TTK m. 1186/6 gecikme zarari tavani (SDR-cent cinsinden taban tam sayi):
    geciken esya navlununun 2.5 kati (`(250 * delayedFreight) / 100 = (5 * delayedFreight) / 2`),
    ancak toplam navlunu asamaz.
    Aritmetik notu: cift sayili SDR-cent tutarlarinda (0.02 SDR katlarinda) sifir yuvarlama
    kaybi vardir; tek sayili SDR-cent tutarlarinda yalniz 0.5 cent asagi yuvarlanir. Yuvarlamasiz
    kesin rasyonel karsilastirma icin `withinDelayCapExact` kullanilir. -/
def delayCapSdrCents (delayedFreightSdrCents totalFreightSdrCents : Nat) : Nat :=
  Nat.min ((250 * delayedFreightSdrCents) / 100) totalFreightSdrCents

/-- TTK m. 1186/6 gecikme tavaninin yuvarlamasiz kesin rasyonel denetimi:
    `claim ≤ 2.5 * delayedFreight` (yani `2 * claim ≤ 5 * delayedFreight`) ve `claim ≤ totalFreight`. -/
def withinDelayCapExact (claimSdrCents delayedFreightSdrCents totalFreightSdrCents : Nat) : Bool :=
  2 * claimSdrCents ≤ 5 * delayedFreightSdrCents && claimSdrCents ≤ totalFreightSdrCents

/-- 6102 TTK m. 1186 deniz tasiyani sorumluluk girdisi (tum tutarlar tam sayi SDR-cent). -/
structure MaritimeLiabilityInput where
  packages                     : Nat
  grossWeightKg                : Nat
  delayedFreightSdrCents       : Nat := 0
  totalFreightSdrCents         : Nat := 0
  /-- m. 1186/1 & m. 1186/4: yuklemeden once beyan edilip tasima senedine yazilan deger (varsa). -/
  declaredValueOnBL            : Option Nat := none
  /-- m. 1186/4: tasiyanin beyan edilen degerin aksini ispat etmesiyle ortaya cikan gercek deger
      (tasima senedindeki beyan aksi ispat edilebilir karinedir, kesin tavan degildir). -/
  carrierRebuttedDeclaredValue : Option Nat := none
  /-- m. 1186/5: yukletenin esyanin cins veya degerini kasten yanlis bildirmesi.
      Yalniz ziya/hasar sorumlulugunu (`m. 1186/1`) kaldirir; gecikme (`m. 1186/6`) sinirini sifirlamaz. -/
  shipperIntentionalMisdecl    : Bool := false
  /-- m. 1186/8: sozlesmede kararlastirilan ziya/hasar sorumluluk tavani (varsa; artirilabilir, dusurulemez). -/
  contractualCapSdrCents       : Option Nat := none
  /-- m. 1186/8: sozlesmede kararlastirilan gecikme sorumluluk tavani (varsa; m. 1186/6 tavanini
      artirabilir, kanuni alt sinirin altina dusuremez). -/
  contractualHigherDelayCap    : Option Nat := none
  deriving DecidableEq, Repr

/-- TTK m. 1186 sorumluluk siniri ve sozlesme kaydi denetim sonucu. -/
structure MaritimeLiabilityResult where
  clauseVerdict          : Verdict
  effectiveCargoCapCents : Nat
  effectiveDelayCapCents : Nat
  /-- m. 1186/7 tam ziya tavan siniri (yalniz hasar/ziya ve gecikme birlikte talep edildiginde uygulanir). -/
  combinedMaxCapCents    : Nat
  deriving DecidableEq

/-- TTK m. 1186 deniz tasiyani sorumluluk tavan ve sozlesme kaydi degerlendiricisi:
    - m. 1186/4: tasima senedindeki beyan degeri tasiyan tarafindan aksi ispat edilirse (`carrierRebuttedDeclaredValue`)
      ispatlanan deger esas alinir.
    - m. 1186/8: hem ziya/hasar (`m. 1186/1`) hem gecikme (`m. 1186/6`) sinirlari sozlesmeyle
      artirilabilir; kanuni sinirin altinda sozlesmesel tavan gecersizdir (`.viol`).
    - m. 1186/5: yukletenin kasten yanlis beyani yalniz ziya/hasar (`effectiveCargoCapCents = 0`)
      sorumlulugunu kaldirir; gecikme (`effectiveDelayCapCents`) sorumlulugunu sifirlamaz.
    - m. 1186/7: hasar + gecikme toplam tazminati yalniz her iki fıkra (`m. 1186/1` ve `m. 1186/6`)
      birlikte uygulandiginda tam ziya tavanini (`combinedMaxCapCents`) asamaz. -/
def evalMaritimeLiabilityM1186 (inp : MaritimeLiabilityInput) : MaritimeLiabilityResult :=
  let statCap := statutoryCargoCapSdrCents inp.packages inp.grossWeightKg
  let dCap := delayCapSdrCents inp.delayedFreightSdrCents inp.totalFreightSdrCents
  let cargoClauseVerdict : Verdict :=
    match inp.contractualCapSdrCents with
    | none => Verdict.mkSat
    | some c =>
        if c < statCap then
          Verdict.mkViol "ttk6102_m1186_8_lower_contractual_cap_void"
        else
          Verdict.mkSat
  let delayClauseVerdict : Verdict :=
    match inp.contractualHigherDelayCap with
    | none => Verdict.mkSat
    | some dc =>
        if 2 * dc < 5 * inp.delayedFreightSdrCents && dc < inp.totalFreightSdrCents then
          Verdict.mkViol "ttk6102_m1186_8_lower_contractual_delay_cap_void"
        else
          Verdict.mkSat
  let clauseVerdict := Verdict.and cargoClauseVerdict delayClauseVerdict
  let baseCargoCap :=
    match inp.declaredValueOnBL, inp.carrierRebuttedDeclaredValue with
    | some _, some rebutted => rebutted
    | some declared, none   => declared
    | none, _               => statCap
  let nonExoneratedCargoCap :=
    match inp.contractualCapSdrCents with
    | some c => if c ≥ statCap then Nat.max baseCargoCap c else baseCargoCap
    | none   => baseCargoCap
  let effDelayCap :=
    match inp.contractualHigherDelayCap with
    | some dc =>
        if !(2 * dc < 5 * inp.delayedFreightSdrCents && dc < inp.totalFreightSdrCents) then
          Nat.max dCap dc
        else
          dCap
    | none => dCap
  let effCargoCap := if inp.shipperIntentionalMisdecl then 0 else nonExoneratedCargoCap
  { clauseVerdict := clauseVerdict
    effectiveCargoCapCents := effCargoCap
    effectiveDelayCapCents := effDelayCap
    combinedMaxCapCents := nonExoneratedCargoCap }

/-- TTK m. 1186/1, 5, 6, 7 birlesik hasar + gecikme talep edilebilir azami tazminat (SDR-cent).
    - m. 1186/7 toplam tavan kurali YALNIZ hem ziya/hasar talebi (`claimedCargoLossDamage > 0`)
      hem gecikme talebi (`claimedDelayDamage > 0`) birlikte mevcut olup m. 1186/1 ile m. 1186/6
      es zamanli uygulandiginda devreye girer.
    - Saf gecikme talebinde (`claimedCargoLossDamage = 0`) m. 1186/7 tam ziya siniri uygulanmaz. -/
def computeRecoverableCargoAndDelay (inp : MaritimeLiabilityInput)
    (claimedCargoLossDamage claimedDelayDamage : Nat) : Nat :=
  let res := evalMaritimeLiabilityM1186 inp
  let cargoRec := Nat.min claimedCargoLossDamage res.effectiveCargoCapCents
  let delayRec := Nat.min claimedDelayDamage res.effectiveDelayCapCents
  if claimedCargoLossDamage > 0 && claimedDelayDamage > 0 && !inp.shipperIntentionalMisdecl then
    Nat.min (cargoRec + delayRec) res.combinedMaxCapCents
  else
    cargoRec + delayRec

/-- 6102 TTK m. 1188 hak dusurucu sure turleri. -/
inductive MaritimeClaimKind where
  /-- m. 1188/1-2: esyanin ziyai, hasari veya gec tesliminden dogan tazminat istemleri
      (teslim veya teslim edilmesi gereken tarihten itibaren 1 yil). -/
  | cargoLossDamageOrDelayM1188_1
  /-- m. 1188/3: odeme veya dava dilekcesinin tebligi tarihinden itibaren 90 gun (rucu davasi). -/
  | recourseSuitM1188_3
  deriving DecidableEq, Repr

/-- TTK m. 1188/4 sure uzatma anlasmasi (yalniz dava sebebinin dogmasindan sonra ve sure
    dolmadan/dava acilmadan once yapilan, kanuni sureyi kisaltmayan anlasmalar gecerlidir). -/
structure MaritimeExtensionAgreement where
  agreementDate    : SimpleDate
  extendedDeadline : SimpleDate
  deriving DecidableEq, Repr

/-- TTK m. 1188 hak dusurucu sure girdisi. -/
structure MaritimeDeadlineInputM1188 where
  kind        : MaritimeClaimKind
  triggerDate : SimpleDate
  filingDate  : SimpleDate
  extension   : Option MaritimeExtensionAgreement := none
  deriving DecidableEq, Repr

/-- TTK m. 1188 degerlendirme sonucu: uzatma anlasmasinin gecerliligi (`agreementValidity`) ile
    davanin suresinde acilip acilmadigi (`suitTimeliness`) ayri raporlanir. Gecersiz bir uzatma
    kaydi, kanuni 1 yil / 90 gunluk sure icinde acilan davayi dusurmez. -/
structure MaritimeDeadlineResultM1188 where
  agreementValidity : Option Verdict
  suitTimeliness    : Verdict
  deriving DecidableEq

/-- TTK m. 1188/1-3 kanuni ham son tarih. -/
def m1188StatutoryRawDeadline (kind : MaritimeClaimKind) (triggerDate : SimpleDate) : SimpleDate :=
  match kind with
  | .cargoLossDamageOrDelayM1188_1 => addCalendarYears triggerDate 1
  | .recourseSuitM1188_3           => addDaysFast triggerDate 90

/-- TTK m. 1188 hak dusurucu sure ve m. 1188/4 uzatma anlasmasi degerlendiricisi:
    - Uzatma anlasmasi YALNIZ su kosullarin tamami saglanirsa gecerlidir:
      1. `dateLe triggerDate agreementDate` (dava sebebi dogduktan sonra),
      2. `dateLe statRaw extendedDeadline` (kanuni sureyi kisaltmamali),
      3. `dateLe agreementDate extendedDeadline` (anlasma uzatilmis son tarihten sonra olamaz),
      4. `dateLe agreementDate filingDate` (anlasma dava acildiktan sonra olamaz),
      5. `dateLe agreementDate (nextBusinessDay statRaw)` (kanuni hak dusurucu sure dolmadan).
    - Uzatma anlasmasi gecersizse (`agreementValidity = some (.viol ...)`), `suitTimeliness`
      kanuni sureye gore degerlendirilir; dava kanuni sure icinde acildiysa `.sat` doner. -/
def evalMaritimeDeadlineM1188 (inp : MaritimeDeadlineInputM1188) : MaritimeDeadlineResultM1188 :=
  if !(isValidSimpleDate inp.triggerDate && isValidSimpleDate inp.filingDate) then
    { agreementValidity := none
      suitTimeliness := Verdict.mkUndet (.missingFact "ttk6102_m1188_invalid_calendar_date") }
  else if !dateLe inp.triggerDate inp.filingDate then
    { agreementValidity := none
      suitTimeliness := Verdict.mkUndet (.missingFact "ttk6102_m1188_filing_before_trigger") }
  else if !(1970 ≤ inp.triggerDate.year && 1970 ≤ inp.filingDate.year) then
    { agreementValidity := none
      suitTimeliness := Verdict.mkUndet (.missingFact "ttk6102_m1188_pre_1970_date_unsupported") }
  else
    let statRaw := m1188StatutoryRawDeadline inp.kind inp.triggerDate
    let statSuitVerdict :=
      evalHolidayGuardedDeadline inp.filingDate statRaw
        "ttk6102_m1188_forfeiture_expired"
        "ttk6102_m1188_holiday_calendar_out_of_coverage"
    match inp.extension with
    | none =>
        { agreementValidity := none, suitTimeliness := statSuitVerdict }
    | some ext =>
        if !(isValidSimpleDate ext.agreementDate && isValidSimpleDate ext.extendedDeadline) then
          let u := Verdict.mkUndet (.missingFact "ttk6102_m1188_invalid_extension_date")
          { agreementValidity := some u, suitTimeliness := Verdict.or statSuitVerdict u }
        else if !(1970 ≤ ext.agreementDate.year && 1970 ≤ ext.extendedDeadline.year) then
          let u := Verdict.mkUndet (.missingFact "ttk6102_m1188_pre_1970_extension_date_unsupported")
          { agreementValidity := some u, suitTimeliness := Verdict.or statSuitVerdict u }
        else if !dateLe inp.triggerDate ext.agreementDate then
          { agreementValidity := some (Verdict.mkViol "ttk6102_m1188_4_pre_accrual_extension_void")
            suitTimeliness := statSuitVerdict }
        else if !dateLe statRaw ext.extendedDeadline then
          { agreementValidity := some (Verdict.mkViol "ttk6102_m1188_4_shortening_not_permitted")
            suitTimeliness := statSuitVerdict }
        else if !dateLe ext.agreementDate ext.extendedDeadline then
          { agreementValidity := some (Verdict.mkViol "ttk6102_m1188_4_agreement_after_extended_deadline")
            suitTimeliness := statSuitVerdict }
        else if !dateLe ext.agreementDate inp.filingDate then
          { agreementValidity := some (Verdict.mkViol "ttk6102_m1188_4_agreement_after_suit_filing")
            suitTimeliness := statSuitVerdict }
        else
          let vBeforeStatExpiry :=
            evalHolidayGuardedDeadline ext.agreementDate statRaw
              "ttk6102_m1188_4_extension_after_statutory_expiry"
              "ttk6102_m1188_holiday_calendar_out_of_coverage"
          match vBeforeStatExpiry.status with
          | .sat =>
              let extSuitVerdict :=
                evalHolidayGuardedDeadline inp.filingDate ext.extendedDeadline
                  "ttk6102_m1188_extended_forfeiture_expired"
                  "ttk6102_m1188_holiday_calendar_out_of_coverage"
              { agreementValidity := some Verdict.mkSat, suitTimeliness := extSuitVerdict }
          | .viol =>
              { agreementValidity := some vBeforeStatExpiry, suitTimeliness := statSuitVerdict }
          | _ =>
              { agreementValidity := some vBeforeStatExpiry
                suitTimeliness := Verdict.or statSuitVerdict vBeforeStatExpiry }

/-! ### 5. Alt Sistem 5: Vergi Tarh Zamanasimi, Vergi Ziyai Cezalari ve KDV Hukumleri (VUK m. 15, 114, 344, 359, 367 & KDV m. 28, 29/3) -/

/-- 213 VUK m. 114/3 sarta bagli istisna/muafiyet ihlali durumu (eksik bilgi sessizce 'yok' sayilmaz). -/
inductive ConditionalExemptionBreach where
  | noneApplicable
  | breachedInYear (year : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- 213 VUK m. 114/2 takdir komisyonu sevk ve karar tevdii donemi (eksik bilgi sessizce '0 gun' sayilmaz). -/
inductive ValuationTollingPeriod where
  | noReferral
  | referred (referralDate : SimpleDate) (decisionDeliveryDate : SimpleDate)
  | unknown
  deriving DecidableEq, Repr

/-- 213 VUK m. 15 mucbir sebep nedeniyle surelerin islemedigi donem
    (eksik bilgi sessizce 'yok' sayilmaz; `.unknown` varsayilanindadir). -/
inductive ForceMajeureTollingPeriod where
  | noForceMajeure
  | active (startDate : SimpleDate) (endDate : SimpleDate)
  | unknown
  deriving DecidableEq, Repr

/-- 213 VUK m. 114 & m. 15 tarh zamanasimi girdisi (eksik olgular `.unknown` varsayilanindadir). -/
structure TaxAssessmentPrescriptionInputM114 where
  /-- Vergiyi doguran olayin gerceklestigi takvim yili. -/
  taxableEventYear               : Nat
  /-- VUK m. 114/3: sarta bagli istisna veya muafiyet sartlarinin ihlal durumu. -/
  conditionalExemptionBreachYear : ConditionalExemptionBreach := .unknown
  /-- VUK m. 114/2: takdir komisyonuna sevk ve karar tevdii tarihleri. -/
  tollingPeriod                  : ValuationTollingPeriod := .unknown
  /-- VUK m. 15: mucbir sebep nedeniyle surelerin islemedigi donem. -/
  forceMajeurePeriod             : ForceMajeureTollingPeriod := .unknown
  /-- Tarh ve teblig tarihi. -/
  assessmentNotificationDate     : SimpleDate
  deriving DecidableEq, Repr

/-- VUK m. 114/2: sevk tarihinden itibaren tam bir takvim yilinin gun sayisi
    (artik yil iceriyorsa 366, icermiyorsa 365; yalniz `year ≥ 1970` icin kullanilir). -/
def oneCalendarYearDaysFrom (referralDate : SimpleDate) : Nat :=
  toEpochDay (addCalendarYears referralDate 1) - toEpochDay referralDate

/-- VUK m. 114/2 ve 400 Sira No'lu VUK Genel Tebligi: takdir komisyonunda gecen fiili sure
    sevk gunu dahil (`(toEpochDay decisionDeliveryDate - toEpochDay referralDate) + 1`)
    hesaplanir ve sevk tarihinden itibaren bir takvim yili (`oneCalendarYearDaysFrom referralDate`)
    ile sinirlanir. Ters tarihli girdide 0 doner. -/
def effectiveValuationTollDays (referralDate decisionDeliveryDate : SimpleDate) : Nat :=
  if dateLe referralDate decisionDeliveryDate then
    let actual := (toEpochDay decisionDeliveryDate - toEpochDay referralDate) + 1
    let maxOneYear := oneCalendarYearDaysFrom referralDate
    Nat.min actual maxOneYear
  else
    0

/-- Kapali epoch-gun araliginin `[a, b]` (`a ≤ b`) gun sayisi (her iki uc dahil). -/
def inclusiveIntervalDays (a b : Nat) : Nat :=
  if a ≤ b then (b - a) + 1 else 0

/-- Iki kapali epoch-gun araliginin `[a1, b1] ∪ [a2, b2]` birlesimindeki tekil gun sayisi
    (VUK m. 114/2 takdir komisyonu ve VUK m. 15 mucbir sebep donemlerinin cakisan gunleri
    asla iki kez sayilmaz). -/
def intervalUnionDays (a1 b1 a2 b2 : Nat) : Nat :=
  let d1 := inclusiveIntervalDays a1 b1
  let d2 := inclusiveIntervalDays a2 b2
  let ovStart := Nat.max a1 a2
  let ovEnd := Nat.min b1 b2
  let ov := if a1 ≤ b1 && a2 ≤ b2 && ovStart ≤ ovEnd then (ovEnd - ovStart) + 1 else 0
  d1 + d2 - ov

/-- VUK m. 114/1 ve m. 114/3 uyarinca zamanasiminin islemeye basladigi tarih:
    ilgili takvim yilini takip eden yilin basi (`⟨baseYear + 1, 1, 1⟩`). -/
def vuk114PrescriptionStartDate (baseYear : Nat) : SimpleDate :=
  ⟨baseYear + 1, 1, 1⟩

/-- VUK m. 114/1 ve m. 114/3 uyarinca esas alinacak baslangic takvim yili (`none` = bilinmiyor). -/
def vuk114EffectiveBaseYear (inp : TaxAssessmentPrescriptionInputM114) : Option Nat :=
  match inp.conditionalExemptionBreachYear with
  | .noneApplicable        => some inp.taxableEventYear
  | .breachedInYear breach => some breach
  | .unknown               => none

/-- VUK m. 114/1-3 ham zamanasimi son tarihi: `⟨baseYear + 5, 12, 31⟩ + totalTollDays`. -/
def vuk114RawDeadline (baseYear tollDays : Nat) : SimpleDate :=
  addDaysFast ⟨baseYear + 5, 12, 31⟩ tollDays

/-- Ortak VUK m. 114 & m. 15 cekirdek degerlendiricisi (hem olagan m. 114/1 hem sarta bagli
    istisna ihlali m. 114/3 dalinda ayni kurallari uygular):
    - Kronoloji: `baseYr ≤ refDate.year`, `refDate ≤ delivDate ≤ notifDate` zorunludur
      (tebligattan sonraki sevk veya teslim `.undet` doner).
    - Baslangic siniri: zamanasimi `⟨baseYr + 1, 1, 1⟩` tarihinde baslar; bu tarihten once
      tamamlanan takdir komisyonu veya mucbir sebep donemi 0 gun durma uretir.
    - Sevk gunu dahil: takdir komisyonu durmasi `(deliv - effRef) + 1` (en cok 1 takvim yili).
    - Cakisma korumasi: takdir komisyonu (m. 114/2) ve mucbir sebep (m. 15) donemlerinin
      birlesimi `intervalUnionDays` ile hesaplanir; cakisan gunler iki kez sayilmaz. -/
private def evalVukM114WithBaseYear (r : CommercialTaxReading) (baseYr : Nat)
    (tolling : ValuationTollingPeriod) (forceMajeure : ForceMajeureTollingPeriod)
    (notifDate : SimpleDate) : Verdict :=
  if notifDate.year < baseYr then
    Verdict.mkUndet (.missingFact "vuk213_m114_notification_before_base_year")
  else
    match tolling, forceMajeure with
    | .unknown, _ =>
        Verdict.mkUndet (.missingFact "vuk213_m114_2_valuation_tolling_status_unknown")
    | _, .unknown =>
        Verdict.mkUndet (.missingFact "vuk213_m15_force_majeure_status_unknown")
    | _, _ =>
        let prescStart : SimpleDate := vuk114PrescriptionStartDate baseYr
        let prescStartEpoch : Nat := toEpochDay prescStart
        let valCheck : Option (Option (Nat × Nat)) :=
          match tolling with
          | .noReferral => some none
          | .referred refDate delivDate =>
              if !(isValidSimpleDate refDate && isValidSimpleDate delivDate &&
                  1970 ≤ refDate.year && 1970 ≤ delivDate.year) then
                none
              else if !(baseYr ≤ refDate.year &&
                  dateLe refDate delivDate &&
                  dateLe delivDate notifDate) then
                none
              else if dateLt delivDate prescStart then
                some none
              else
                let effRef : SimpleDate :=
                  if dateLe prescStart refDate then refDate else prescStart
                let vDays := effectiveValuationTollDays effRef delivDate
                let vStart := toEpochDay effRef
                some (some (vStart, vStart + vDays - 1))
          | .unknown => none
        let fmCheck : Option (Option (Nat × Nat)) :=
          match forceMajeure with
          | .noForceMajeure => some none
          | .active fmStart fmEnd =>
              if !(isValidSimpleDate fmStart && isValidSimpleDate fmEnd &&
                  1970 ≤ fmStart.year && 1970 ≤ fmEnd.year) then
                none
              else if !dateLe fmStart fmEnd then
                none
              else if dateLt fmEnd prescStart then
                some none
              else
                let effStart := Nat.max (toEpochDay fmStart) prescStartEpoch
                let effEnd := toEpochDay fmEnd
                some (some (effStart, effEnd))
          | .unknown => none
        match valCheck, fmCheck with
        | none, _ =>
            Verdict.mkUndet (.missingFact "vuk213_m114_2_invalid_or_inconsistent_tolling_chronology")
        | _, none =>
            Verdict.mkUndet (.missingFact "vuk213_m15_invalid_or_inconsistent_force_majeure_dates")
        | some vInt?, some fmInt? =>
            let expiryEpoch (days : Nat) : Nat :=
              let raw := vuk114RawDeadline baseYr days
              let lim :=
                if r.vukM114AppliesHolidayRolloverM18_4 then nextBusinessDay raw else raw
              toEpochDay lim
            let totalTollDays : Nat :=
              match vInt?, fmInt? with
              | none, none => 0
              | some (a, b), none =>
                  if a ≤ expiryEpoch 0 then inclusiveIntervalDays a b else 0
              | none, some (a, b) =>
                  if a ≤ expiryEpoch 0 then inclusiveIntervalDays a b else 0
              | some (a1, b1), some (a2, b2) =>
                  let (x1, y1, x2, y2) :=
                    if a1 ≤ a2 then (a1, b1, a2, b2) else (a2, b2, a1, b1)
                  if x1 > expiryEpoch 0 then
                    0
                  else
                    let d1 := inclusiveIntervalDays x1 y1
                    if x2 ≤ expiryEpoch d1 then
                      intervalUnionDays x1 y1 x2 y2
                    else
                      d1
            let rawDl := vuk114RawDeadline baseYr totalTollDays
            if r.vukM114AppliesHolidayRolloverM18_4 then
              evalHolidayGuardedDeadline notifDate rawDl
                "vuk213_m114_assessment_prescribed"
                "vuk213_m114_holiday_calendar_out_of_coverage"
            else if dateLe notifDate rawDl then
              Verdict.mkSat
            else
              Verdict.mkViol "vuk213_m114_assessment_prescribed"

/-- VUK m. 114 & m. 15 tarh zamanasimi degerlendiricisi:
    - VUK m. 114/3 sarta bagli istisna durumu, m. 114/2 takdir komisyonu durumu veya m. 15
      mucbir sebep durumu `.unknown` ise `.undet` doner.
    - Takdir komisyonu durma suresi sevk gunu dahil ve en cok 1 takvim yili (365/366 gun) ile
      sinirlidir; zamanasimi baslangici (`⟨baseYr + 1, 1, 1⟩`) oncesindeki gunler durma uretmez;
      `refDate ≤ delivDate ≤ assessmentNotificationDate` kronolojisi zorunludur.
    - VUK m. 15 mucbir sebep donemi zamanasimi penceresiyle kesisen gunler kadar uzatma verir ve
      takdir komisyonu suresiyle cakisan gunler iki kez sayilmaz.
    - `r.vukM114AppliesHolidayRolloverM18_4 = true` ise VUK m. 18/4 tatil uzamasi uygulanir;
      `false` ise ham son gun kesindir. -/
def evalTaxAssessmentPrescriptionM114 (r : CommercialTaxReading)
    (inp : TaxAssessmentPrescriptionInputM114) : Verdict :=
  if !(isValidSimpleDate inp.assessmentNotificationDate &&
      1970 ≤ inp.taxableEventYear &&
      1970 ≤ inp.assessmentNotificationDate.year) then
    Verdict.mkUndet (.missingFact "vuk213_m114_invalid_date_or_year")
  else
    match inp.conditionalExemptionBreachYear with
    | .unknown =>
        Verdict.mkUndet (.missingFact "vuk213_m114_3_conditional_exemption_status_unknown")
    | .noneApplicable =>
        evalVukM114WithBaseYear r inp.taxableEventYear
          inp.tollingPeriod inp.forceMajeurePeriod inp.assessmentNotificationDate
    | .breachedInYear breachYr =>
        if breachYr < inp.taxableEventYear then
          Verdict.mkUndet (.missingFact "vuk213_m114_3_breach_before_taxable_event")
        else
          evalVukM114WithBaseYear r breachYr
            inp.tollingPeriod inp.forceMajeurePeriod inp.assessmentNotificationDate

/-- 213 VUK m. 344/1-3 vergi ziyai cezasi temel kategorileri. -/
inductive TaxLossCategory where
  /-- m. 344/1: olagan vergi ziyai (1 kat = %100). -/
  | ordinaryM344_1
  /-- m. 344/2: m. 359 kacakcilik fiilleriyle vergi ziyai (3 kat = %300). -/
  | smugglingCausedM344_2
  /-- m. 344/2: m. 359 fiillerine istirak (1 kat = %100). -/
  | smugglingAccompliceM344_2
  /-- m. 344/3: inceleme veya takdire sevkten once kendiliginden gec beyanname (0.5 kat = %50). -/
  | spontaneousLateReturnM344_3
  deriving DecidableEq, Repr

/-- 213 VUK m. 344/4 (28/7/2024 tarihli 7524 sayili Kanun m. 9) kayit disi faaliyet %50 ceza
    artirimi yapisal onkosullari (eksik bilgi `.unknown` olarak korunur):
    - Cumle 1: vergi kanunlarina gore mukellefiyet tesis ettirilmesi gerektigi halde bu zorunluluga
      uyulmaksizin vergi dairesinin ittilai disinda ticari/zirai/mesleki faaliyette bulunma.
    - Cumle 2: ayni vergi turu ve donemine iliskin daha sonra yapilacak tarhiyatlar nedeniyle
      kesilecek vergi ziyai cezalarina da ayni artirim hukmu tatbik edilir. -/
structure UnregisteredActivityM344_4 where
  /-- Vergi kanunlarina gore mukellefiyet tesis ettirme zorunlulugu mevcut mu? -/
  registrationRequiredByTaxLaw         : TriBool := .unknown
  /-- Vergi dairesinin ittilai (bilgisi) disinda ticari/zirai/mesleki faaliyette bulunuldu mu? -/
  operatedOutsideTaxOfficeKnowledge    : TriBool := .unknown
  /-- m. 344/4 c. 2: onceki kayit disi faaliyet tespitine konu ayni vergi turu ve donemine
      iliskin daha sonra yapilan tarhiyat mi? -/
  subsequentAssessmentSameTaxAndPeriod : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 213 VUK m. 344 (28/7/2024 tarihli 7524/9 degisikligi dahil) vergi ziyai cezasi girdisi.
    Not: `computeTaxLossPenaltyKurus` kurus cinsinden tam sayi bolmesi (`floor` / asagi yuvarlama)
    yapar; kesir yuvarlamasi olmayan kesin oran icin `computeTaxLossPenaltyRatePct` kullanilir. -/
structure TaxLossPenaltyInput where
  category                   : TaxLossCategory
  /-- m. 344/4 (7524/9): kayit disi faaliyet ve ayni vergi/donem sonraki tarhiyat onkosullari. -/
  unregisteredActivityM344_4 : UnregisteredActivityM344_4 := {}
  /-- Ziyaa ugratilan vergi tutari (kurus cinsinden tam sayi; `computeTaxLossPenaltyKurus`
      ceza hesabinda tam sayi bolmesiyle asagi yuvarlama [`floor`] uygular). -/
  lostTaxKurus               : Nat := 0
  deriving DecidableEq, Repr

/-- VUK m. 344/4 kayit disi faaliyet %50 artiriminin uygulanabilirligi (3 degerli):
    - `registrationRequiredByTaxLaw = .no` ise mukellefiyet tesis zorunlulugu olmadigindan `.no`.
    - `registrationRequiredByTaxLaw = .yes` iken:
      * `operatedOutsideTaxOfficeKnowledge = .yes` (m. 344/4 c. 1) veya
        `subsequentAssessmentSameTaxAndPeriod = .yes` (m. 344/4 c. 2) ise `.yes`;
      * her iki yol da `.no` ise `.no`;
      * aksi halde `.unknown`.
    - `registrationRequiredByTaxLaw = .unknown` iken her iki yol da `.no` ise `.no`,
      aksi halde `.unknown`. -/
def unregisteredSurchargeAppliesM344_4 (u : UnregisteredActivityM344_4) : TriBool :=
  match u.registrationRequiredByTaxLaw with
  | .no => .no
  | .yes =>
      match u.operatedOutsideTaxOfficeKnowledge, u.subsequentAssessmentSameTaxAndPeriod with
      | .yes, _    => .yes
      | _,    .yes => .yes
      | .no,  .no  => .no
      | _,    _    => .unknown
  | .unknown =>
      match u.operatedOutsideTaxOfficeKnowledge, u.subsequentAssessmentSameTaxAndPeriod with
      | .no, .no => .no
      | _,   _   => .unknown

/-- VUK m. 344/4 kayit disi faaliyet %50 artirimi hukmu. -/
def evalUnregisteredSurchargeM344_4 (u : UnregisteredActivityM344_4) : Verdict :=
  match unregisteredSurchargeAppliesM344_4 u with
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "vuk213_m344_4_unregistered_surcharge_not_applicable"
  | .unknown => Verdict.mkUndet (.missingFact "vuk213_m344_4_unregistered_prerequisites_unknown")

/-- Temel ceza carpani (yuzde cinsinden: `100 = %100 / 1 kat`, `300 = %300 / 3 kat`, `50 = %50 / 0.5 kat`). -/
def basePenaltyRatePct : TaxLossCategory → Nat
  | .ordinaryM344_1              => 100
  | .smugglingCausedM344_2       => 300
  | .smugglingAccompliceM344_2   => 100
  | .spontaneousLateReturnM344_3 => 50

/-- VUK m. 344/1-4 (7524/9 dahil) kesin ceza yuzdesi (`100 = %100`, `150 = %150`, `450 = %450`, `75 = %75`).
    Kayit disi faaliyet onkosullari `.unknown` iken sessizce temel oran donmez, `none` doner. -/
def computeTaxLossPenaltyRatePct (inp : TaxLossPenaltyInput) : Option Nat :=
  let base := basePenaltyRatePct inp.category
  match unregisteredSurchargeAppliesM344_4 inp.unregisteredActivityM344_4 with
  | .yes     => some ((base * 3) / 2)
  | .no      => some base
  | .unknown => none

/-- Tam sayi vergi ziyai cezasi tutari (kurus); onkosul belirsizse `none`.
    Yuvarlama notu (`floor` / asagi yuvarlama): dogal sayi bolmesi (`(lostTaxKurus * ratePct) / 100`)
    kurus kesirlerini asagi yuvarlar (`⌊lostTaxKurus * ratePct / 100⌋`, en fazla 0.99 kurus fark).
    Kesir kayipsiz kesin oran karsilastirmasi icin `computeTaxLossPenaltyRatePct` kullanilir. -/
def computeTaxLossPenaltyKurus (inp : TaxLossPenaltyInput) : Option Nat :=
  match computeTaxLossPenaltyRatePct inp with
  | some ratePct => some ((inp.lostTaxKurus * ratePct) / 100)
  | none         => none

/-- 213 VUK m. 359 kacakcilik suclari bentleri (7394 ve 30/11/2022 - 7423/1 degisiklikleri dahil). -/
inductive SmugglingClauseM359 where
  /-- m. 359/a: hesap ve muhasebe hileleri, cift defter, tahrifat, gizleme, yaniltici belge (18 ay - 5 yil). -/
  | m359_a_accountingFraudOrMisleadingDoc
  /-- m. 359/b: defter/kayit yok etme, sahte belge duzenleme veya kullanma (3 yil - 8 yil). -/
  | m359_b_destructionOrFakeDoc
  /-- m. 359/c: Maliye Bakanligi anlasmasi olmadan belge basma veya bilerek kullanma (2 yil - 8 yil). -/
  | m359_c_unauthorizedPrinting
  /-- m. 359/ch: odeme kaydedici cihaz / elektronik belge sistemine mudahale (3 yil - 8 yil). -/
  | m359_ch_electronicSystemTampering
  /-- m. 359/d (30/11/2022 - 7423/1): tutun ve alkollu icki izleme/bandrol sistemine mudahale (3 yil - 8 yil). -/
  | m359_d_tobaccoAlcoholMonitoringTampering
  deriving DecidableEq, Repr

/-- Hapis cezasi alt ve ust siniri (ay cinsinden tam sayi). -/
structure ImprisonmentBracketMonths where
  minMonths : Nat
  maxMonths : Nat
  deriving DecidableEq, Repr

/-- 213 VUK m. 359 (7394 & 7423/1 ile degisik guncel) hapis cezasi araliklari (ay). -/
def vukM359ImprisonmentMonths : SmugglingClauseM359 → ImprisonmentBracketMonths
  | .m359_a_accountingFraudOrMisleadingDoc     => ⟨18, 60⟩
  | .m359_b_destructionOrFakeDoc               => ⟨36, 96⟩
  | .m359_c_unauthorizedPrinting               => ⟨24, 96⟩
  | .m359_ch_electronicSystemTampering         => ⟨36, 96⟩
  | .m359_d_tobaccoAlcoholMonitoringTampering  => ⟨36, 96⟩

/-- AYM E. 2019/4, K. 2021/78 (RG 9/3/2022, Sayi 31773) isiginda ceza beraatinin niteligi. -/
inductive AcquittalBasis where
  /-- Kesinlesen ceza beraati maddi fiilin gerceklesmedigini veya mukellef tarafindan
      islenmedigini tespit etmistir; idare bu baglayici maddi tespiti yok sayamaz. -/
  | factDeterminationNegatingAct
  /-- Beraat yalniz manevi unsur (kast) yoklugu veya teknik ceza usulu nedeniyledir;
      maddi vergi ziyai olgusu ortadan kalkmamistir. -/
  | nonFactualOrNoIntentOnly
  /-- Beraat karari mevcut ancak gerekcenin maddi fiil tespiti niteligi bilinmiyor. -/
  | unknown
  deriving DecidableEq, Repr

/-- VUK m. 359 ceza yargilamasi durumu. -/
inductive CriminalProceedingState where
  | noCriminalCase
  | pendingProsecution
  | convicted
  | acquitted (basis : AcquittalBasis)
  deriving DecidableEq, Repr

/-- VUK m. 359/son, m. 367/son ve AYM E. 2019/4, K. 2021/78 (RG 9/3/2022, Sayi 31773)
    idari vergi ziyai cezasi uygulanabilirlik degerlendiricisi:
    - Ceza davasi yoksa, suruyorsa veya mahkumiyet varsa es zamanli idari m. 344 cezasi
      uygulanabilir (`.sat`).
    - Maddi fiilin gerceklesmedigini/islenmedigini tespit eden kesinlesmis beraat karsisinda
      idare bu tespiti yok sayamaz (`.viol`, AYM E. 2019/4, K. 2021/78).
    - Beraat gerekcesi belirsizse `.undet` doner. -/
def evalAdminPenaltyAllowedDespiteCriminal (taxLoss : TaxLossPenaltyInput)
    (criminalState : CriminalProceedingState) : Verdict :=
  if taxLoss.lostTaxKurus == 0 then
    Verdict.mkUndet (.missingFact "vuk213_m344_lost_tax_amount_zero_or_missing")
  else
    match criminalState with
    | .noCriminalCase | .pendingProsecution | .convicted =>
        Verdict.mkSat
    | .acquitted .nonFactualOrNoIntentOnly =>
        Verdict.mkSat
    | .acquitted .factDeterminationNegatingAct =>
        Verdict.mkViol "vuk213_aym_2019_4_binding_factual_acquittal_bars_penalty"
    | .acquitted .unknown =>
        Verdict.mkUndet (.missingFact "vuk213_aym_2019_4_acquittal_factual_basis_unknown")

/-- 3065 sayili KDV Kanunu m. 28 kanuni temel oran (%10) ve Cumhurbaskani yetki sinirlari [%1, %40].
    Oranlar baz puandir (%1 = 100), boylece %18,5 gibi kesirli oranlar (1850) ifade edilebilir. -/
def kdvStatutoryBaseRateBps : Nat := 1000
def kdvPresidentialMinRateBps : Nat := 100
def kdvPresidentialMaxRateBps : Nat := 4000

/-- 3065 KDV m. 28 Cumhurbaskani oran belirleme yetkisi sinir denetimi (`[1%, 40%]`);
    `rateBps` baz puan cinsindendir. -/
def evalPresidentialKdvRateBpsM28 (rateBps : Nat) : Verdict :=
  if kdvPresidentialMinRateBps ≤ rateBps && rateBps ≤ kdvPresidentialMaxRateBps then
    Verdict.mkSat
  else
    Verdict.mkViol "ultra_vires_kdv_rate"

/-- 3065 sayili KDV Kanunu m. 29/3 (7104/8 ve 9/3/2023-7440/16 ek cumlesi dahil) indirim hakki
    zaman siniri girdisi:
    - Genel kural: indirim hakki vergiyi doguran olayin vuku buldugu takvim yilini takip eden
      takvim yili asilmamak sartiyla, ilgili vesikalarin kanuni defterlere kaydedildigi
      vergilendirme doneminde kullanilabilir.
    - 7440/16 ozel hukmu: boru hatlari veya elektrik telleri ile tasinan ve surekli akis halinde
      olan mallarin ithaline iliskin olarak ithalatin yapildigi vergilendirme donemine ait KDV
      beyannamesinin verilme suresi sonuna kadar odenen KDV, ithalatin yapildigi donemde indirim
      konusu yapilabilir.
    - Mucbir sebep / ozel kanuni uzatma ve eksik olgular `.unknown` ile korunur. -/
structure VatDeductionInputM29_3 where
  /-- Vergiyi doguran olayin vuku buldugu tarih. -/
  taxableEventDate                    : SimpleDate
  /-- Ilgili vesikanin kanuni defterlere kaydedildigi tarih. -/
  bookRecordingDate                   : SimpleDate
  /-- Indirim hakkinin kullanildigi vergilendirme donemi yili. -/
  deductionPeriodYear                 : Nat
  /-- Indirim hakkinin kullanildigi vergilendirme donemi ayi (`1 .. 12`). -/
  deductionPeriodMonth                : Nat
  /-- Ilgili vesika kanuni defterlere kaydedildi mi? -/
  documentRecordedInStatutoryBooks    : TriBool := .unknown
  /-- 7440/16 ek cumle: boru hatlari veya elektrik telleri ile tasinan surekli akis halindeki
      mallarin ithali ozel hukmu kapsaminda mi? -/
  continuousFlowImportSpecialRule     : TriBool := .unknown
  /-- 7440/16 ozel hukmunde ithalatin yapildigi donem KDV beyannamesi verilme suresi sonuna
      kadar KDV odendi mi? -/
  continuousFlowVatPaidByReturnDueDate : TriBool := .unknown
  /-- VUK m. 15 mucbir sebep veya ozel kanuni sure uzatimi/duzenlemesi mevcut mu? -/
  forceMajeureOrSpecialExtension      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 3065 KDV m. 29/3 indirim hakki zaman siniri degerlendiricisi:
    - Gecersiz tarih, 1970 oncesi yil, `1 .. 12` disi ay veya ters kronoloji `.undet` doner.
    - 2018'den onceki olaylarda (7104 sayili Kanun oncesi metin) sinir olayin takvim yilidir;
      2018 olayinda belge 2019 takvim yili asilmadan kaydedilmisse indirilebilir (KDV Genel
      Uygulama Tebligi Seri No: 23 m. 8). Sure siniri 3297 sayili Kanunun 9 uncu maddesiyle
      eklenmistir (yururluk 20.06.1986), daha onceki olaylar `.undet`.
    - 7440/16 surekli akis kurali 12.03.2023'ten itibaren; Subat-11 Mart 2023 ithalatlarinda
      uygulanip uygulanmayacagi `.unknown` sayilir, daha oncekilerde yoktur.
    - Takip eden takvim yili (`taxableEventDate.year + 1`) asildiginda:
      `forceMajeureOrSpecialExtension = .no` ise kesin `.viol`; `.yes` veya `.unknown` ise `.undet`.
    - Sure icinde genel kuralda kanuni defter kaydi ve kayit donemiyle eslesme aranir.
    - Surekli akis halindeki mal ithalinde (`7440/16`) ithalat donemine ait KDV beyannamesi
      verilme suresi sonuna kadar odenen KDV, ithalatin yapildigi donemde indirilebilir. -/
def vatM29_3LimitYear (event : SimpleDate) : Nat :=
  if event.year < 2018 then event.year else event.year + 1

/-- 7440/16 ozel hukmunun olay tarihine gore etkin degeri. -/
def effectiveContinuousFlowM29_3 (event : SimpleDate) (flag : TriBool) : TriBool :=
  if dateLe ⟨2023, 3, 12⟩ event then flag
  else if dateLe ⟨2023, 2, 1⟩ event then
    if flag == .no then .no else .unknown
  else .no

def evalVatDeductionM29_3 (inp : VatDeductionInputM29_3) : Verdict :=
  if !(isValidSimpleDate inp.taxableEventDate &&
      isValidSimpleDate inp.bookRecordingDate &&
      1970 ≤ inp.taxableEventDate.year &&
      1970 ≤ inp.bookRecordingDate.year &&
      1970 ≤ inp.deductionPeriodYear &&
      1 ≤ inp.deductionPeriodMonth &&
      inp.deductionPeriodMonth ≤ 12) then
    Verdict.mkUndet (.missingFact "kdv3065_m29_3_invalid_or_pre1970_date_or_period")
  else
    let eventBeforeOrInDeductionPeriod : Bool :=
      inp.taxableEventDate.year < inp.deductionPeriodYear ||
        (inp.taxableEventDate.year == inp.deductionPeriodYear &&
          inp.taxableEventDate.month ≤ inp.deductionPeriodMonth)
    if !(dateLe inp.taxableEventDate inp.bookRecordingDate && eventBeforeOrInDeductionPeriod) then
      Verdict.mkUndet (.missingFact "kdv3065_m29_3_inconsistent_chronology")
    else if !dateLe ⟨1986, 6, 20⟩ inp.taxableEventDate then
      Verdict.mkUndet (.missingFact "kdv3065_m29_3_event_before_19860620")
    else if inp.deductionPeriodYear > vatM29_3LimitYear inp.taxableEventDate then
      match inp.forceMajeureOrSpecialExtension with
      | .no =>
          Verdict.mkViol "kdv3065_m29_3_exceeded_following_calendar_year"
      | .yes =>
          Verdict.mkUndet (.openTexture (.custom "kdv3065_m29_3_force_majeure_or_special_extension_review"))
      | .unknown =>
          Verdict.mkUndet (.missingFact "kdv3065_m29_3_force_majeure_status_unknown")
    else
      let matchesRecordingPeriod : Bool :=
        inp.deductionPeriodYear == inp.bookRecordingDate.year &&
          inp.deductionPeriodMonth == inp.bookRecordingDate.month
      let matchesImportPeriod : Bool :=
        inp.deductionPeriodYear == inp.taxableEventDate.year &&
          inp.deductionPeriodMonth == inp.taxableEventDate.month
      let vRecorded : Verdict :=
        match inp.documentRecordedInStatutoryBooks with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "kdv3065_m29_3_document_not_recorded_in_statutory_books"
        | .unknown => Verdict.mkUndet (.missingFact "kdv3065_m29_3_book_recording_status_unknown")
      match effectiveContinuousFlowM29_3 inp.taxableEventDate inp.continuousFlowImportSpecialRule with
      | .no =>
          if matchesRecordingPeriod then
            vRecorded
          else
            Verdict.and vRecorded (Verdict.mkViol "kdv3065_m29_3_period_mismatch_with_book_recording")
      | .yes =>
          if matchesImportPeriod then
            match inp.continuousFlowVatPaidByReturnDueDate with
            | .yes => vRecorded
            | .no =>
                Verdict.and vRecorded (Verdict.mkViol "kdv3065_m29_3_continuous_flow_not_paid_by_return_due_date")
            | .unknown =>
                Verdict.and vRecorded (Verdict.mkUndet (.missingFact "kdv3065_m29_3_continuous_flow_payment_status_unknown"))
          else if matchesRecordingPeriod then
            vRecorded
          else
            Verdict.and vRecorded (Verdict.mkViol "kdv3065_m29_3_period_mismatch_with_book_recording")
      | .unknown =>
          if matchesRecordingPeriod then
            vRecorded
          else if matchesImportPeriod then
            Verdict.and vRecorded (Verdict.mkUndet (.missingFact "kdv3065_m29_3_continuous_flow_status_unknown"))
          else
            Verdict.and vRecorded (Verdict.mkViol "kdv3065_m29_3_period_mismatch_with_book_recording")

/-- KDV m. 29/3 zaman taniklari: 2017 olayinda indirim yalniz olayin takvim yilinda;
    12.03.2023 oncesi ithalatta surekli akis ozel hukmu yoktur; 20.06.1986 oncesi olaya
    sure siniri uygulanmaz. -/
theorem kdv_m29_3_temporal_witnesses :
    (evalVatDeductionM29_3
      { taxableEventDate := ⟨2017, 5, 10⟩, bookRecordingDate := ⟨2018, 3, 1⟩,
        deductionPeriodYear := 2018, deductionPeriodMonth := 3,
        documentRecordedInStatutoryBooks := .yes, continuousFlowImportSpecialRule := .no,
        forceMajeureOrSpecialExtension := .no }).status = .viol ∧
    (evalVatDeductionM29_3
      { taxableEventDate := ⟨2020, 3, 10⟩, bookRecordingDate := ⟨2020, 4, 20⟩,
        deductionPeriodYear := 2020, deductionPeriodMonth := 3,
        documentRecordedInStatutoryBooks := .yes, continuousFlowImportSpecialRule := .yes,
        continuousFlowVatPaidByReturnDueDate := .yes,
        forceMajeureOrSpecialExtension := .no }).status = .viol ∧
    (evalVatDeductionM29_3
      { taxableEventDate := ⟨1985, 7, 1⟩, bookRecordingDate := ⟨1986, 1, 1⟩,
        deductionPeriodYear := 1986, deductionPeriodMonth := 1,
        documentRecordedInStatutoryBooks := .yes, continuousFlowImportSpecialRule := .no,
        forceMajeureOrSpecialExtension := .no }).status = .undet := by
  decide

-- Teblig Seri No: 23 m. 8: 2018 olayina ait belge 2019 icinde kaydedilirse indirilebilir.
example :
    (evalVatDeductionM29_3
      { taxableEventDate := ⟨2018, 12, 10⟩, bookRecordingDate := ⟨2019, 1, 15⟩,
        deductionPeriodYear := 2019, deductionPeriodMonth := 1,
        documentRecordedInStatutoryBooks := .yes, continuousFlowImportSpecialRule := .no,
        forceMajeureOrSpecialExtension := .no }).status = .sat := by
  decide

/-! ### 6. Referans tanik vakalari (duyarlilik ve negatif kontrol ikizleri icin) -/

/-- TTK m. 18/3 okuma duyarliligi tanigi: iki tacir arasinda e-posta ile gonderilen fesih bildirimi,
    baska yazili delille (orn. karsi tarafin yazili cevabi/ikrari) ispatlanabiliyor. -/
def witnessMerchantEmailTerminationWithProof : MerchantNoticeInput :=
  { bothPartiesMerchants := .yes
    noticeKind := .terminationNotice
    channel := .ordinaryEmailOrWhatsapp
    otherWrittenProof := .yes }

/-- NC32 ikizi: 6102 TTK m. 421/1 kapsaminda genel esas sozlesme degisikliginde ilk toplantida
    sermayenin yalniz %30'u hazirken esas sozlesmeyle dusurulmus nisap dayanagiyla karar alinmasi. -/
def witnessTtkM421LoweredQuorum : GeneralAssemblyQuorumInput :=
  { category := .standardCharterAmendmentM421_1
    isPublicCompany := .no
    round := .firstMeeting
    totalCapital := 100
    presentCapital := 30
    presentVotes := 30
    yesVotes := 25
    quorumPreservedThroughout := .yes
    articlesClause := { attemptsToLowerStatutoryQuorum := true } }

/-- NC33 ikizi: 2020 yilina iliskin vergi tarhiyatinin 5 yillik zamanasimi 2025-12-31 tarihinde
    dolduktan sonra (takdire sevk ve mucbir sebep yokken) 2026-01-05 tarihinde teblig edilmesi (213 VUK m. 114). -/
def witnessVukM114PrescribedAssessment : TaxAssessmentPrescriptionInputM114 :=
  { taxableEventYear := 2020
    conditionalExemptionBreachYear := .noneApplicable
    tollingPeriod := .noReferral
    forceMajeurePeriod := .noForceMajeure
    assessmentNotificationDate := ⟨2026, 1, 5⟩ }

/-- VUK m. 18/4 tatil uzamasi okuma duyarliligi tanigi: 2018 vergisi icin 5 yillik zamanasiminin
    son gunu 2023-12-31 Pazar, 2024-01-01 resmi tatil (Yilbasi); teblig 2024-01-02 Sali gunudur. -/
def witnessVukM114HolidayRolloverBoundary : TaxAssessmentPrescriptionInputM114 :=
  { taxableEventYear := 2018
    conditionalExemptionBreachYear := .noneApplicable
    tollingPeriod := .noReferral
    forceMajeurePeriod := .noForceMajeure
    assessmentNotificationDate := ⟨2024, 1, 2⟩ }

/-! ### 7. Ozel yardimci kanit lemalari (Verdict.and / Verdict.or / sozluksel takvim aritmetigi) -/

private theorem and_status_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem and_viol_left {a b : Verdict}
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem and_viol_right {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases hsa : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem ite_mkSat_mkViol_ne_conf (c : Bool) (code : String) :
    (if c = true then Verdict.mkSat else Verdict.mkViol code).status ≠ .conf := by
  cases c <;> simp [Verdict.mkSat, Verdict.mkViol]

private theorem ite_mkViol_mkSat_ne_conf (c : Bool) (code : String) :
    (if c = true then Verdict.mkViol code else Verdict.mkSat).status ≠ .conf := by
  cases c <;> simp [Verdict.mkSat, Verdict.mkViol]

private theorem ite_ne_conf (c : Bool) {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (if c = true then a else b).status ≠ .conf := by
  cases c <;> assumption

private theorem evalHolidayGuardedDeadline_ne_conf (actionDate rawDeadline : SimpleDate)
    (expiredCode outOfCoverageCode : String) :
    (evalHolidayGuardedDeadline actionDate rawDeadline expiredCode outOfCoverageCode).status ≠ .conf := by
  unfold evalHolidayGuardedDeadline
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

private theorem evalAnnulmentStandingM446_ne_conf (s : AnnulmentStandingBasis) :
    (evalAnnulmentStandingM446 s).status ≠ .conf := by
  cases s with
  | presentNegativeDissentInMinutes => decide
  | proceduralDefectWithCausalImpact c => cases c <;> decide
  | boardOfDirectors => decide
  | directorWithPersonalLiability => decide
  | noStatutoryStanding => decide

private theorem dateLe_of_year_lt (d1 d2 : SimpleDate) (h : d1.year < d2.year) :
    dateLe d1 d2 = true := by
  unfold dateLe
  simp [h]

private theorem dateLe_false_of_year_gt (d1 d2 : SimpleDate) (h : d2.year < d1.year) :
    dateLe d1 d2 = false := by
  unfold dateLe
  have h1 : ¬ (d1.year < d2.year) := by omega
  have h2 : (d1.year == d2.year) = false := beq_false_of_ne (by omega)
  simp [h1, h2]

private theorem dateLe_dec31_of_year_le (d : SimpleDate) (targetYear : Nat)
    (hle : d.year ≤ targetYear) (hv : isValidSimpleDate d = true) :
    dateLe d ⟨targetYear, 12, 31⟩ = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨_, ⟨⟨⟨_, hm12⟩, _⟩, hdmax⟩⟩
  have hd31 : d.day ≤ 31 := by
    have hcases :
        d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨
        d.month = 5 ∨ d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨
        d.month = 9 ∨ d.month = 10 ∨ d.month = 11 ∨ d.month = 12 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hdmax <;>
      unfold daysInMonth at hdmax <;>
      cases hleap : isLeapYear d.year <;> simp [hleap] at hdmax <;> omega
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · unfold dateLe
    by_cases hm : d.month < 12
    · simp [hm]
    · have hmEq : d.month = 12 := by omega
      simp [hmEq, hd31]
  · exact dateLe_of_year_lt d ⟨targetYear, 12, 31⟩ hlt

/-! ### 8. Takvim guvenligi ve B1 regresyon teoremleri -/

/-- B1a: 0. yil hicbir ay ve gunde gecerli takvim tarihi olamaz (`year ≥ 1` zorunludur). -/
theorem isValidSimpleDate_requires_pos_year (d : SimpleDate) (h0 : d.year = 0) :
    isValidSimpleDate d = false := by
  simp [isValidSimpleDate, h0]

/-- B1b: Sozluksel `dateLe` 1970 oncesi yillarda da kesin kronolojik siralama uygular
    (orn. 1969 tarihli karar 1968 tarihli talepten once sayilmaz). -/
theorem dateLe_pre_1970_chronology_sound :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    dateLe ⟨1969, 6, 1⟩ ⟨1968, 6, 1⟩ = false ∧
    dateLe ⟨1968, 6, 1⟩ ⟨1969, 6, 1⟩ = true := by
  decide

/-- B1c: `evalHolidayGuardedDeadline` 1970 oncesi herhangi bir tarihte `.undet` doner,
    asla `.sat` veya `.viol` uretmez. -/
theorem holiday_guarded_deadline_pre_1970_undet (actionDate rawDeadline : SimpleDate)
    (expiredCode outOfCoverageCode : String)
    (hPre : actionDate.year < 1970 ∨ rawDeadline.year < 1970) :
    (evalHolidayGuardedDeadline actionDate rawDeadline expiredCode outOfCoverageCode).status = .undet := by
  unfold evalHolidayGuardedDeadline
  rcases hPre with h | h
  · have hNot : ¬ (1970 ≤ actionDate.year) := by omega
    simp [hNot, Verdict.mkUndet]
  · have hNot : ¬ (1970 ≤ rawDeadline.year) := by omega
    simp [hNot, Verdict.mkUndet]

/-- B1d (Regresyon): Yil-0 tarihi (`⟨0,1,1⟩`), yil-0 zayi basvurusu ve 1969 kararina karsi
    1968 tarihli butlan istemi asla `.sat` donmez (`.undet` ile reddedilir). -/
theorem b1_counterexamples_never_sat :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 0,
      lossDate := ⟨0, 1, 1⟩,
      learningDate := ⟨0, 1, 1⟩,
      applicationDate := ⟨0, 1, 1⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes
    }).status = .undet ∧
    (evalNullityClaimM447 {
      resolutionDate := ⟨1969, 6, 1⟩,
      claimDate := ⟨1968, 6, 1⟩,
      permanentDeprivationOfAttendanceRightM447_1_a := .yes
    }).status = .undet := by
  decide

/-! ### 9. Alt Sistem 1 Teoremleri (TTK m. 18/3, m. 82/5-7 & VUK m. 253) -/

/-- T1: Her `y ≥ 1` icin VUK m. 253 (5 yil) saklama sonu, TTK m. 82 (10 yil) saklama
    sonundan kesin olarak oncedir. -/
theorem ttk_vuk_retention_end_dates_ordered (y : Nat) :
    dateLt (vukRetentionEndDate y) (ttkRetentionEndDate y) = true := by
  unfold dateLt vukRetentionEndDate ttkRetentionEndDate
  simp

/-- T2: TTK m. 82 (10 yil) saklama yukumlulugu VUK m. 253 (5 yil) suresini kesin olarak kapsar:
    her gecerli `y ≥ 1970` ve `y+6 .. y+10` yillarindaki her gecerli tarih `d` icin
    VUK 5 yil dolmus (`.sat`) olsa da TTK 10 yil hala yururluktedir ve imha `.viol` olur. -/
theorem ttk_10y_strictly_subsumes_vuk_5y (y : Nat) (d : SimpleDate)
    (hy : 1970 ≤ y) (hvd : isValidSimpleDate d = true)
    (hlo : y + 6 ≤ d.year) (hhi : d.year ≤ y + 10) :
    evalVukDestructionM253 ⟨y, d⟩ = Verdict.mkSat ∧
    (evalTtkDestructionM82 ⟨y, d⟩).status = .viol ∧
    (evalCombinedBookDestruction ⟨y, d⟩).status = .viol := by
  have hVukBool : isUnderVukRetention ⟨y, d⟩ = false := by
    unfold isUnderVukRetention vukRetentionEndDate
    exact dateLe_false_of_year_gt d ⟨y + 5, 12, 31⟩ (by dsimp; omega)
  have hTtkBool : isUnderTtkRetention ⟨y, d⟩ = true := by
    unfold isUnderTtkRetention ttkRetentionEndDate
    exact dateLe_dec31_of_year_le d (y + 10) hhi hvd
  have hGuard : (isValidSimpleDate d && decide (1970 ≤ y) && decide (y ≤ d.year)) = true := by
    simp [hvd, hy]
    omega
  have hVukRes : evalVukDestructionM253 ⟨y, d⟩ = Verdict.mkSat := by
    simp [evalVukDestructionM253, hGuard, hVukBool]
  have hTtkRes : evalTtkDestructionM82 ⟨y, d⟩ =
      Verdict.mkViol "ttk6102_m82_5_10y_commercial_retention_active" := by
    simp [evalTtkDestructionM82, hGuard, hTtkBool]
  refine ⟨hVukRes, ?_, ?_⟩
  · simp [hTtkRes, Verdict.mkViol]
  · simp [evalCombinedBookDestruction, hVukRes, hTtkRes, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- T3: `y .. y+5` yillari icindeki imha hem VUK m. 253'u hem TTK m. 82'yi ihlal eder. -/
theorem book_destruction_within_vuk_5y_violates_both (y : Nat) (d : SimpleDate)
    (hy : 1970 ≤ y) (hvd : isValidSimpleDate d = true)
    (hlo : y ≤ d.year) (hhi : d.year ≤ y + 5) :
    (evalVukDestructionM253 ⟨y, d⟩).status = .viol ∧
    (evalTtkDestructionM82 ⟨y, d⟩).status = .viol ∧
    (evalCombinedBookDestruction ⟨y, d⟩).status = .viol := by
  have hVukBool : isUnderVukRetention ⟨y, d⟩ = true := by
    unfold isUnderVukRetention vukRetentionEndDate
    exact dateLe_dec31_of_year_le d (y + 5) hhi hvd
  have hTtkBool : isUnderTtkRetention ⟨y, d⟩ = true := by
    unfold isUnderTtkRetention ttkRetentionEndDate
    exact dateLe_dec31_of_year_le d (y + 10) (by omega) hvd
  have hGuard : (isValidSimpleDate d && decide (1970 ≤ y) && decide (y ≤ d.year)) = true := by
    simp [hvd, hy, hlo]
  simp [evalCombinedBookDestruction, evalVukDestructionM253, evalTtkDestructionM82,
    hGuard, hVukBool, hTtkBool, Verdict.and, Verdict.mkViol, statusAnd]

/-- T4: `y+10` yilinin bitiminden sonraki (`y+11` ve sonrasi) gecerli tarihte imha her iki kanuna uygundur. -/
theorem book_destruction_after_ttk_10y_lawful (y : Nat) (d : SimpleDate)
    (hy : 1970 ≤ y) (hvd : isValidSimpleDate d = true) (hgt : y + 10 < d.year) :
    evalCombinedBookDestruction ⟨y, d⟩ = Verdict.mkSat := by
  have hVukBool : isUnderVukRetention ⟨y, d⟩ = false := by
    unfold isUnderVukRetention vukRetentionEndDate
    exact dateLe_false_of_year_gt d ⟨y + 5, 12, 31⟩ (by dsimp; omega)
  have hTtkBool : isUnderTtkRetention ⟨y, d⟩ = false := by
    unfold isUnderTtkRetention ttkRetentionEndDate
    exact dateLe_false_of_year_gt d ⟨y + 10, 12, 31⟩ (by dsimp; omega)
  have hGuard : (isValidSimpleDate d && decide (1970 ≤ y) && decide (y ≤ d.year)) = true := by
    simp [hvd, hy]; omega
  simp [evalCombinedBookDestruction, evalVukDestructionM253, evalTtkDestructionM82,
    hGuard, hVukBool, hTtkBool, Verdict.and, Verdict.mkSat, statusAnd]

/-- T5: Gecersiz takvim tarihinde defter imha incelemesi `.undet` doner, asla `.sat` veya `.viol` uretmez. -/
theorem book_destruction_invalid_date_undet (inp : BookRetentionInput)
    (hInv : isValidSimpleDate inp.evaluationDate = false) :
    (evalCombinedBookDestruction inp).status = .undet := by
  simp [evalCombinedBookDestruction, evalVukDestructionM253, evalTtkDestructionM82,
    hInv, Verdict.and, Verdict.mkUndet, statusAnd]

/-- T6: TTK m. 82/7 zayi belgesinde gecersiz takvim tarihi veya `bookRecordYear = 0` `.undet` doner. -/
theorem zayi_m82_7_invalid_date_undet (inp : ZayiCertificateInput)
    (hInv : inp.bookRecordYear = 0 ∨
      isValidSimpleDate inp.lossDate = false ∨
      isValidSimpleDate inp.learningDate = false ∨
      isValidSimpleDate inp.applicationDate = false) :
    (evalZayiCertificateM82_7 inp).status = .undet := by
  rcases hInv with h | h | h | h <;>
    simp [evalZayiCertificateM82_7, h, Verdict.mkUndet]

/-- T7: TTK m. 82/7 zayi belgesinde tutarsiz kronoloji (kayit yilindan once ziya, afetten once
    ogrenme veya ogrenmeden once basvuru) `.undet` doner. -/
theorem zayi_m82_7_inconsistent_chronology_undet (inp : ZayiCertificateInput)
    (hy : 1 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (hBad : inp.lossDate.year < inp.bookRecordYear ∨
      dateLe inp.lossDate inp.learningDate = false ∨
      dateLe inp.learningDate inp.applicationDate = false) :
    (evalZayiCertificateM82_7 inp).status = .undet := by
  have hyDec : decide (1 ≤ inp.bookRecordYear) = true := decide_eq_true hy
  rcases hBad with h | h | h
  · have hNotLe : decide (inp.bookRecordYear ≤ inp.lossDate.year) = false :=
      decide_eq_false (by omega)
    simp [evalZayiCertificateM82_7, hyDec, hv1, hv2, hv3, hNotLe, Verdict.mkUndet]
  · simp [evalZayiCertificateM82_7, hyDec, hv1, hv2, hv3, h, Verdict.mkUndet]
  · simp [evalZayiCertificateM82_7, hyDec, hv1, hv2, hv3, h, Verdict.mkUndet]

/-- T7b (M2 & M14): TTK m. 82/7 (7417/55): ziya 10 yillik kanuni saklama suresi disinda gerceklestiyse
    zayi belgesi istemi kesin `.viol` olur. -/
theorem zayi_m82_7_loss_outside_10y_retention_viol (inp : ZayiCertificateInput)
    (hy : 1970 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (ho0 : inp.bookRecordYear ≤ inp.lossDate.year)
    (ho1 : dateLe inp.lossDate inp.learningDate = true)
    (ho2 : dateLe inp.learningDate inp.applicationDate = true)
    (h1970a : 1970 ≤ inp.learningDate.year)
    (h1970b : 1970 ≤ inp.applicationDate.year)
    (hOutRet : dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) = false) :
    (evalZayiCertificateM82_7 inp).status = .viol := by
  have hy1 : 1 ≤ inp.bookRecordYear := by omega
  have h1970l : 1970 ≤ inp.lossDate.year := by omega
  unfold evalZayiCertificateM82_7
  simp only [hy1, hy, h1970l, hv1, hv2, hv3, ho0, ho1, ho2, h1970a, h1970b, hOutRet,
    decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.andAll, List.foldl]
  have hGenNe := evalHolidayGuardedDeadline_ne_conf inp.applicationDate
    (zayiRawDeadline inp.learningDate)
    "ttk6102_m82_7_30d_forfeiture_expired"
    "ttk6102_m82_7_holiday_calendar_out_of_coverage"
  have hDlNe : (match inp.subjectTo7440M10_22EarthquakeSpecialRule with
      | .no => evalHolidayGuardedDeadline inp.applicationDate (zayiRawDeadline inp.learningDate)
          "ttk6102_m82_7_30d_forfeiture_expired"
          "ttk6102_m82_7_holiday_calendar_out_of_coverage"
      | .yes =>
          if !dateLe ⟨2023, 2, 6⟩ inp.lossDate then
            Verdict.mkUndet (.missingFact "law7440_m10_22_loss_before_2023_02_06_earthquake")
          else if dateLe inp.applicationDate law7440M10_22EarthquakeDeadline then
            Verdict.mkSat
          else
            evalHolidayGuardedDeadline inp.applicationDate (zayiRawDeadline inp.learningDate)
              "ttk6102_m82_7_30d_forfeiture_expired"
              "ttk6102_m82_7_holiday_calendar_out_of_coverage"
      | .unknown =>
          if (evalHolidayGuardedDeadline inp.applicationDate (zayiRawDeadline inp.learningDate)
              "ttk6102_m82_7_30d_forfeiture_expired"
              "ttk6102_m82_7_holiday_calendar_out_of_coverage").status == StatusTag.sat then
            Verdict.mkSat
          else
            Verdict.mkUndet (.missingFact "law7440_m10_22_earthquake_special_rule_status_unknown")).status ≠ .conf := by
    cases inp.subjectTo7440M10_22EarthquakeSpecialRule with
    | no => exact hGenNe
    | yes =>
        dsimp only
        split
        · simp [Verdict.mkUndet]
        · split
          · simp [Verdict.mkSat]
          · exact hGenNe
    | unknown =>
        dsimp only
        split
        · simp [Verdict.mkSat]
        · simp [Verdict.mkUndet]
  have hDisNe : (match inp.disasterVerified with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m82_7_no_qualifying_disaster_or_loss"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m82_7_disaster_fact_unknown")).status ≠ .conf := by
    cases inp.disasterVerified <;> decide
  have hFltNe : (match inp.merchantFaultless with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m82_7_merchant_at_fault"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk82_7_zayi_kusursuzluk_takdiri"))).status ≠ .conf := by
    cases inp.merchantFaultless <;> decide
  have h1 := and_viol_left (show (Verdict.mkViol "ttk6102_m82_7_loss_outside_10y_retention_period").status = .viol from rfl) hDlNe
  have h2 := and_viol_left h1 hDisNe
  exact and_viol_left h2 hFltNe

/-- T8: TTK m. 82/7 (7417/55): 10 yillik saklama suresi icinde zayi, 30 gunluk suresinde basvuru,
    dogrulanmis afet ve kusursuz tacir halinde `.sat` doner. -/
theorem zayi_m82_7_timely_faultless_sat (inp : ZayiCertificateInput)
    (hy : 1970 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (hvRaw : isValidSimpleDate (zayiRawDeadline inp.learningDate) = true)
    (ho0 : inp.bookRecordYear ≤ inp.lossDate.year)
    (ho1 : dateLe inp.lossDate inp.learningDate = true)
    (ho2 : dateLe inp.learningDate inp.applicationDate = true)
    (h1970a : 1970 ≤ inp.learningDate.year)
    (h1970b : 1970 ≤ inp.applicationDate.year)
    (h1970r : 1970 ≤ (zayiRawDeadline inp.learningDate).year)
    (hInRet : dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) = true)
    (hTimely : dateLe inp.applicationDate (zayiEffectiveDeadline inp.learningDate) = true)
    (hNotEq : inp.subjectTo7440M10_22EarthquakeSpecialRule = .no)
    (hDis : inp.disasterVerified = .yes)
    (hFlt : inp.merchantFaultless = .yes) :
    (evalZayiCertificateM82_7 inp).status = .sat := by
  have hy1 : 1 ≤ inp.bookRecordYear := by omega
  have h1970l : 1970 ≤ inp.lossDate.year := by omega
  unfold zayiEffectiveDeadline at hTimely
  simp [evalZayiCertificateM82_7, evalHolidayGuardedDeadline,
    hy1, hy, h1970l, hv1, hv2, hv3, hvRaw, ho0, ho1, ho2, h1970a, h1970b, h1970r,
    hInRet, hTimely, hNotEq, hDis, hFlt,
    Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- T9 (M14): TTK m. 82/7 (7417/55): 7440 m. 10/22 deprem ozel rejimi disindayken (`.no`)
    30 gunluk sure 2020-2035 dogrulanmis takvimde asildiginda istem kesin `.viol` olur. -/
theorem zayi_m82_7_expired_verified_viol (inp : ZayiCertificateInput)
    (hy : 1970 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (hvRaw : isValidSimpleDate (zayiRawDeadline inp.learningDate) = true)
    (ho0 : inp.bookRecordYear ≤ inp.lossDate.year)
    (ho1 : dateLe inp.lossDate inp.learningDate = true)
    (ho2 : dateLe inp.learningDate inp.applicationDate = true)
    (h1970a : 1970 ≤ inp.learningDate.year)
    (h1970b : 1970 ≤ inp.applicationDate.year)
    (h1970r : 1970 ≤ (zayiRawDeadline inp.learningDate).year)
    (hLate : dateLe inp.applicationDate (zayiEffectiveDeadline inp.learningDate) = false)
    (hEve : dateLe inp.applicationDate (latestReadingBusinessDay (zayiRawDeadline inp.learningDate)) = false)
    (hCov : nextBusinessDayCalendarStatus (zayiRawDeadline inp.learningDate) = .verified2020_2035)
    (hNotEq : inp.subjectTo7440M10_22EarthquakeSpecialRule = .no) :
    (evalZayiCertificateM82_7 inp).status = .viol := by
  have hy1 : 1 ≤ inp.bookRecordYear := by omega
  have h1970l : 1970 ≤ inp.lossDate.year := by omega
  unfold evalZayiCertificateM82_7
  simp only [hy1, hy, h1970l, hv1, hv2, hv3, ho0, ho1, ho2, h1970a, h1970b, hNotEq,
    decide_true, Bool.and_self, Bool.not_true, Verdict.andAll, List.foldl]
  have hRetNe : (if dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) = true then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m82_7_loss_outside_10y_retention_period").status ≠ .conf := by
    split <;> decide
  have hDl : (evalHolidayGuardedDeadline inp.applicationDate (zayiRawDeadline inp.learningDate)
      "ttk6102_m82_7_30d_forfeiture_expired"
      "ttk6102_m82_7_holiday_calendar_out_of_coverage").status = .viol := by
    unfold zayiEffectiveDeadline at hLate
    simp [evalHolidayGuardedDeadline, hv3, hvRaw, h1970b, h1970r, hLate, hEve, hCov, Verdict.mkViol]
  have hDisNe : (match inp.disasterVerified with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m82_7_no_qualifying_disaster_or_loss"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m82_7_disaster_fact_unknown")).status ≠ .conf := by
    cases inp.disasterVerified <;> decide
  have hFltNe : (match inp.merchantFaultless with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m82_7_merchant_at_fault"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk82_7_zayi_kusursuzluk_takdiri"))).status ≠ .conf := by
    cases inp.merchantFaultless <;> decide
  have h1 := and_viol_right hRetNe hDl
  have h2 := and_viol_left h1 hDisNe
  exact and_viol_left h2 hFltNe

/-- T10: TTK m. 82/7 sure asimi 2020-2035 dini tatil takvimi kapsami disindaysa sahte `.viol` degil `.undet` doner. -/
theorem zayi_m82_7_out_of_calendar_coverage_no_false_viol (inp : ZayiCertificateInput)
    (hy : 1970 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (hvRaw : isValidSimpleDate (zayiRawDeadline inp.learningDate) = true)
    (ho0 : inp.bookRecordYear ≤ inp.lossDate.year)
    (ho1 : dateLe inp.lossDate inp.learningDate = true)
    (ho2 : dateLe inp.learningDate inp.applicationDate = true)
    (h1970a : 1970 ≤ inp.learningDate.year)
    (h1970b : 1970 ≤ inp.applicationDate.year)
    (h1970r : 1970 ≤ (zayiRawDeadline inp.learningDate).year)
    (hInRet : dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) = true)
    (hLate : dateLe inp.applicationDate (zayiEffectiveDeadline inp.learningDate) = false)
    (hOut : nextBusinessDayCalendarStatus (zayiRawDeadline inp.learningDate) = .outOfReligiousCalendarRange)
    (hNotEq : inp.subjectTo7440M10_22EarthquakeSpecialRule = .no)
    (hDis : inp.disasterVerified = .yes)
    (hFlt : inp.merchantFaultless = .yes) :
    (evalZayiCertificateM82_7 inp).status = .undet := by
  have hy1 : 1 ≤ inp.bookRecordYear := by omega
  have h1970l : 1970 ≤ inp.lossDate.year := by omega
  unfold zayiEffectiveDeadline at hLate
  cases hEve : dateLe inp.applicationDate
      (latestReadingBusinessDay (zayiRawDeadline inp.learningDate)) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalZayiCertificateM82_7, evalHolidayGuardedDeadline,
      hy1, hy, h1970l, hv1, hv2, hv3, hvRaw, ho0, ho1, ho2, h1970a, h1970b, h1970r,
      hInRet, hLate, hOut, hNotEq, hDis, hFlt,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- T11: TTK m. 82/7 kusursuzluk unsuru belirsiz (`.unknown`) iken acik doku `.undet` korunur. -/
theorem zayi_m82_7_unknown_faultlessness_open_texture (inp : ZayiCertificateInput)
    (hy : 1970 ≤ inp.bookRecordYear)
    (hv1 : isValidSimpleDate inp.lossDate = true)
    (hv2 : isValidSimpleDate inp.learningDate = true)
    (hv3 : isValidSimpleDate inp.applicationDate = true)
    (hvRaw : isValidSimpleDate (zayiRawDeadline inp.learningDate) = true)
    (ho0 : inp.bookRecordYear ≤ inp.lossDate.year)
    (ho1 : dateLe inp.lossDate inp.learningDate = true)
    (ho2 : dateLe inp.learningDate inp.applicationDate = true)
    (h1970a : 1970 ≤ inp.learningDate.year)
    (h1970b : 1970 ≤ inp.applicationDate.year)
    (h1970r : 1970 ≤ (zayiRawDeadline inp.learningDate).year)
    (hInRet : dateLe inp.lossDate (ttkRetentionEndDate inp.bookRecordYear) = true)
    (hTimely : dateLe inp.applicationDate (zayiEffectiveDeadline inp.learningDate) = true)
    (hNotEq : inp.subjectTo7440M10_22EarthquakeSpecialRule = .no)
    (hDis : inp.disasterVerified = .yes)
    (hFlt : inp.merchantFaultless = .unknown) :
    (evalZayiCertificateM82_7 inp).status = .undet := by
  have hy1 : 1 ≤ inp.bookRecordYear := by omega
  have h1970l : 1970 ≤ inp.lossDate.year := by omega
  unfold zayiEffectiveDeadline at hTimely
  simp [evalZayiCertificateM82_7, evalHolidayGuardedDeadline,
    hy1, hy, h1970l, hv1, hv2, hv3, hvRaw, ho0, ho1, ho2, h1970a, h1970b, h1970r,
    hInRet, hTimely, hNotEq, hDis, hFlt,
    Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- T11b (M14 Regresyon):
    1. 7440 m. 10/22 6 Subat 2023 deprem ozel rejimi kapsaminda (`.yes`) 2023-02-06 ziya,
       2023-02-10 ogrenme ve 2023-06-15 basvuru (30 gunu asmis ama 31/7/2023 icinde) `.sat` doner.
    2. 7440 m. 10/22 kapsami belirsiz (`.unknown`) iken genel 30 gun asiminda sahte `.viol` degil
       `.undet` doner.
    3. 1969 tarihli defter kayit yili veya 1969 tarihli ziya tarihi `.undet` doner. -/
theorem m14_zayi_7440_earthquake_special_rule_and_pre1970_regressions :
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2020,
      lossDate := ⟨2023, 2, 6⟩,
      learningDate := ⟨2023, 2, 10⟩,
      applicationDate := ⟨2023, 6, 15⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .yes
    }).status = .sat ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2020,
      lossDate := ⟨2023, 2, 6⟩,
      learningDate := ⟨2023, 2, 10⟩,
      applicationDate := ⟨2023, 6, 15⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .unknown
    }).status = .undet ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2020,
      lossDate := ⟨2023, 2, 6⟩,
      learningDate := ⟨2023, 2, 10⟩,
      applicationDate := ⟨2023, 8, 1⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .yes
    }).status = .viol ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 1969,
      lossDate := ⟨1969, 6, 1⟩,
      learningDate := ⟨1970, 1, 5⟩,
      applicationDate := ⟨1970, 1, 10⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .no
    }).status = .undet ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 1969,
      lossDate := ⟨1970, 1, 1⟩,
      learningDate := ⟨1970, 1, 5⟩,
      applicationDate := ⟨1970, 1, 10⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .no
    }).status = .undet := by
  decide

/-- T12: TTK m. 18/3'te sayilan dort nitelikli kanaldan biri kullanildiginda her okumada `.sat` doner. -/
theorem m18_3_qualified_channel_always_sat (r : CommercialTaxReading) (inp : MerchantNoticeInput)
    (hQ : isQualifiedM18_3Channel inp.channel = true) :
    evalMerchantNoticeM18_3 r inp = Verdict.mkSat := by
  simp [evalMerchantNoticeM18_3, hQ]

/-- T13: Taraflardan biri tacir degilse (`bothPartiesMerchants = .no`) TTK m. 18/3 uygulanmaz (`.sat`). -/
theorem m18_3_non_merchant_exempt (r : CommercialTaxReading) (inp : MerchantNoticeInput)
    (hNm : inp.bothPartiesMerchants = .no) :
    evalMerchantNoticeM18_3 r inp = Verdict.mkSat := by
  unfold evalMerchantNoticeM18_3
  split
  · rfl
  · simp [hNm]

/-- T14: Temerrut, fesih veya donme disindaki olagan bildirimler TTK m. 18/3 kapsami disindadir. -/
theorem m18_3_ordinary_notice_exempt (r : CommercialTaxReading) (inp : MerchantNoticeInput)
    (hOrd : inp.noticeKind = .otherOrdinaryNotice) :
    evalMerchantNoticeM18_3 r inp = Verdict.mkSat := by
  simp [evalMerchantNoticeM18_3, isM18_3RegulatedKind, hOrd]

/-- T14b (M1): TTK m. 18/3 niteliksiz kanalda `bothPartiesMerchants` veya `otherWrittenProof`
    eksik (`.unknown`) birakildiginda sessizce `.sat` veya sahte `.viol` uretilmez (`.undet`). -/
theorem m18_3_omitted_facts_never_silent_sat_or_viol :
    (evalMerchantNoticeM18_3 r_dominant {
      noticeKind := .terminationNotice,
      channel := .ordinaryEmailOrWhatsapp
    }).status = .undet ∧
    (evalMerchantNoticeM18_3 r_dominant {
      bothPartiesMerchants := .yes,
      noticeKind := .terminationNotice,
      channel := .ordinaryEmailOrWhatsapp
    }).status = .undet := by
  decide

/-- T15: TTK m. 18/3 okuma duyarliligi: e-posta ile fesih bildirimi baska yazili delille ispatlanabiliyorsa
    baskin ispat sarti okumasinda `.sat`, kati gecerlilik sarti okumasinda `.viol` doner. -/
theorem m18_3_reading_sensitivity_proof_vs_validity :
    (evalMerchantNoticeM18_3 r_dominant witnessMerchantEmailTerminationWithProof).status = .sat ∧
    (evalMerchantNoticeM18_3 r_strictValidity witnessMerchantEmailTerminationWithProof).status = .viol := by
  decide

/-- T16: Kati gecerlilik sarti okumasinda niteliksiz kanalla yapilan kapsam ici tacir bildirimi
    yazili delil durumu ne olursa olsun kesin `.viol` olur. -/
theorem m18_3_validity_reading_always_viol_unqualified (inp : MerchantNoticeInput)
    (hMerch : inp.bothPartiesMerchants = .yes)
    (hKind : isM18_3RegulatedKind inp.noticeKind = true)
    (hUnq : isQualifiedM18_3Channel inp.channel = false) :
    (evalMerchantNoticeM18_3 r_strictValidity inp).status = .viol := by
  simp [evalMerchantNoticeM18_3, r_strictValidity, hMerch, hKind, hUnq, Verdict.mkViol]

/-! ### 10. Alt Sistem 2 Teoremleri (Anonim Sirket Genel Kurul Nisaplari: TTK m. 418, m. 421, m. 479/3-a & SPKn m. 23, m. 29/6) -/

private theorem ga_invalid_arith_guard_false (inp : GeneralAssemblyQuorumInput)
    (hArith : hasValidQuorumArithmetic inp = true) :
    hasValidCapitalVoteArithmetic inp = true ∧
    ¬ (inp.articlesClause.aggravatedQuorumPercent > 100) := by
  unfold hasValidQuorumArithmetic at hArith
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hArith
  exact ⟨hArith.1, by omega⟩

/-- T17: Toplam sermayesi 0 olan gecersiz girdi asla `.sat` uretmez (`.undet`). -/
theorem ga_zero_total_capital_never_sat (inp : GeneralAssemblyQuorumInput)
    (hZero : inp.totalCapital = 0) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .undet := by
  rw [evalGeneralAssemblyQuorum_eq_ttk_of_invalid inp (by
      simp [hasValidQuorumArithmetic, hasValidCapitalVoteArithmetic, hZero])]
  simp [evalGeneralAssemblyQuorumTtk, hasValidCapitalVoteArithmetic, hZero, Verdict.mkUndet]

/-- T18: Hazir sermaye toplam sermayeyi asiyorsa sonuc asla `.sat` olmaz (`.undet`). -/
theorem ga_present_gt_total_never_sat (inp : GeneralAssemblyQuorumInput)
    (hGt : inp.presentCapital > inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .undet := by
  rw [evalGeneralAssemblyQuorum_eq_ttk_of_invalid inp (by
      have h : decide (inp.presentCapital ≤ inp.totalCapital) = false := decide_eq_false (by omega)
      simp [hasValidQuorumArithmetic, hasValidCapitalVoteArithmetic, h])]
  have hFalse : decide (inp.presentCapital ≤ inp.totalCapital) = false := decide_eq_false (by omega)
  simp [evalGeneralAssemblyQuorumTtk, hasValidCapitalVoteArithmetic, hFalse, Verdict.mkUndet]

/-- T19 (M4): Olumlu oy hazir oyu (`presentVotes`) asiyorsa sonuc asla `.sat` olmaz (`.undet`). -/
theorem ga_yes_gt_present_votes_never_sat (inp : GeneralAssemblyQuorumInput)
    (hGt : inp.yesVotes > inp.presentVotes) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .undet := by
  rw [evalGeneralAssemblyQuorum_eq_ttk_of_invalid inp (by
      have h : decide (inp.yesVotes ≤ inp.presentVotes) = false := decide_eq_false (by omega)
      simp [hasValidQuorumArithmetic, hasValidCapitalVoteArithmetic, h])]
  have hFalse : decide (inp.yesVotes ≤ inp.presentVotes) = false := decide_eq_false (by omega)
  simp [evalGeneralAssemblyQuorumTtk, hasValidCapitalVoteArithmetic, hFalse, Verdict.mkUndet]

/-- T20: Esas sozlesme agirlastirilmis yuzdesi %100'u asiyorsa `.undet` doner. -/
theorem ga_invalid_aggravated_percent_never_sat (inp : GeneralAssemblyQuorumInput)
    (hGt : inp.articlesClause.aggravatedQuorumPercent > 100) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .undet := by
  rw [evalGeneralAssemblyQuorum_eq_ttk_of_invalid inp (by
      have h : decide (inp.articlesClause.aggravatedQuorumPercent ≤ 100) = false := decide_eq_false (by omega)
      simp [hasValidQuorumArithmetic, h])]
  unfold evalGeneralAssemblyQuorumTtk
  by_cases h1 : hasValidCapitalVoteArithmetic inp = true
  · simp [h1, hGt, Verdict.mkUndet]
  · simp [h1, Verdict.mkUndet]

/-- T21: TTK m. 418/1 ilk toplantida sermayenin 1/4'u saglanmazsa karar `.viol` olur. -/
theorem ga_m418_first_meeting_requires_25pct (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .ordinaryM418)
    (hRnd : inp.round = .firstMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hLow : 4 * inp.presentCapital < inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNotQ : ¬ (4 * inp.presentCapital ≥ inp.totalCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hNotQ,
    Verdict.andAll, List.foldl]
  have hPresNe : (match inp.quorumPreservedThroughout with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown")).status ≠ .conf := by
    cases inp.quorumPreservedThroughout <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.ordinaryM418 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .ordinaryM418 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have h1 := and_viol_left (show (Verdict.mkViol "ttk6102_m418_1_first_meeting_25pct_quorum_not_met").status = .viol from rfl) hPresNe
  have h2 := and_viol_left h1 hAggNe
  exact and_viol_left h2 hDecNe

/-- T22: TTK m. 418/1 ilk toplantida nisap toplanti suresince korunmazsa (`.no`) karar `.viol` olur. -/
theorem ga_m418_first_meeting_requires_preserved_quorum (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .ordinaryM418)
    (hRnd : inp.round = .firstMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hLost : inp.quorumPreservedThroughout = .no) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hLost,
    Verdict.andAll, List.foldl]
  have hQNe : (if 4 * inp.presentCapital ≥ inp.totalCapital then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_1_first_meeting_25pct_quorum_not_met").status ≠ .conf := by
    split <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.ordinaryM418 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .ordinaryM418 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have h1 := and_viol_right hQNe (show (Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout").status = .viol from rfl)
  have h2 := and_viol_left h1 hAggNe
  exact and_viol_left h2 hDecNe

/-- T23: TTK m. 418/1 ikinci toplantida esas sozlesmede agir nisap yoksa toplanti nisabi aranmaz;
    mevcut oylarin cogunlugu (`2 * yesVotes > presentVotes`) yeterlidir. -/
theorem ga_m418_second_meeting_no_meeting_quorum (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .ordinaryM418)
    (hRnd : inp.round = .secondOrSubsequentMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoAgg : inp.articlesClause.aggravatedQuorumPercent = 0)
    (hMaj : 2 * inp.yesVotes > inp.presentVotes) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .sat := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, _⟩
  simp [evalGeneralAssemblyQuorumTtk, hG1, hCat, hRnd, hNoAgg, hMaj,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- T24 (M4): TTK m. 418/2 karar nisabi hazir sermayeye degil hazir oya (`presentVotes`) gore
    hesaplanir; `2 * yesVotes ≤ presentVotes` iken karar `.viol` olur (oyda imtiyaz korumasi). -/
theorem ga_m418_decision_requires_strict_vote_majority (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .ordinaryM418)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoMaj : 2 * inp.yesVotes ≤ inp.presentVotes) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNotMaj : ¬ (2 * inp.yesVotes > inp.presentVotes) := by omega
  have hPresNe : (match inp.quorumPreservedThroughout with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown")).status ≠ .conf := by
    cases inp.quorumPreservedThroughout <;> decide
  unfold evalGeneralAssemblyQuorumTtk
  cases inp.round
  · simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hNotMaj, Verdict.andAll, List.foldl]
    have hQNe : (if 4 * inp.presentCapital ≥ inp.totalCapital then Verdict.mkSat
        else Verdict.mkViol "ttk6102_m418_1_first_meeting_25pct_quorum_not_met").status ≠ .conf := by
      split <;> simp [Verdict.mkSat, Verdict.mkViol]
    have hA1 : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
        (if (ResolutionCategory.ordinaryM418 == .listedCarveOutM421_5 &&
             inp.isSpknM23SignificantTransaction == .yes) = true then false
         else aggravatedPercentLowersStatutory .ordinaryM418 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
        decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
        then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
      ite_mkSat_mkViol_ne_conf _ _
    exact and_viol_right (and_status_ne_conf (and_status_ne_conf hQNe hPresNe) hA1) rfl
  · simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hNotMaj]
    have hMeetNe : (if (decide (inp.articlesClause.aggravatedQuorumPercent > 0) &&
        !(if (ResolutionCategory.ordinaryM418 == .listedCarveOutM421_5 &&
              inp.isSpknM23SignificantTransaction == .yes) = true then false
          else aggravatedPercentLowersStatutory .ordinaryM418 .secondOrSubsequentMeeting inp.articlesClause.aggravatedQuorumPercent)) = true then
        Verdict.and
          (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
              (if (ResolutionCategory.ordinaryM418 == .listedCarveOutM421_5 &&
                   inp.isSpknM23SignificantTransaction == .yes) = true then false
               else aggravatedPercentLowersStatutory .ordinaryM418 .secondOrSubsequentMeeting inp.articlesClause.aggravatedQuorumPercent) ||
              decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
           then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met")
          (match inp.quorumPreservedThroughout with
           | .yes => Verdict.mkSat
           | .no => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
           | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown"))
      else Verdict.mkSat).status ≠ .conf :=
      ite_ne_conf _ (and_status_ne_conf (ite_mkSat_mkViol_ne_conf _ _) hPresNe) (by simp [Verdict.mkSat])
    exact and_viol_right hMeetNe rfl

/-- T24b (M4 Regresyon): Oyda imtiyaz (TTK m. 479) nedeniyle 30 sermaye payi 100 oy tasiyorsa,
    40 olumlu oy (`40 > 30` olmasina ragmen `2 * 40 ≤ 100`) m. 418/2 karar nisabini saglamaz (`.viol`). -/
theorem ga_m418_voting_privilege_40_of_100_votes_viol :
    (evalGeneralAssemblyQuorum {
      category := .ordinaryM418,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 100,
      yesVotes := 40,
      quorumPreservedThroughout := .yes
    }).resolutionQuorumValidity.status = .viol := by
  decide

/-- T25 (M3): TTK m. 421/1 c. 4: kanuni nisabi dusuren veya nispi cogunluk ongoren esas sozlesme
    kaydi her halde `charterClauseValidity = .viol` (gecersiz) olur. -/
theorem ga_m421_1_lowered_or_relative_clause_always_void (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hBad : inp.articlesClause.attemptsToLowerStatutoryQuorum = true ∨
      inp.articlesClause.specifiesRelativeMajority = true) :
    (evalGeneralAssemblyQuorum inp).charterClauseValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  rcases hBad with h | h <;>
    simp [evalGeneralAssemblyQuorumTtk, hG1, hG2, h, Verdict.mkViol]

/-- T26 (M3 Regresyon): Esas sozlesmede kanuni nisabi dusuren gecersiz bir kayit bulunsa dahi,
    fiilen 60/100 sermaye ve 40/60 olumlu oy toplayan m. 421/1 karari kanuni nisaplari saglar
    (`charterClauseValidity = .viol`, `resolutionQuorumValidity = .sat`). -/
theorem ga_m421_1_invalid_charter_clause_does_not_invalidate_statutory_resolution :
    let res := evalGeneralAssemblyQuorum {
      category := .standardCharterAmendmentM421_1,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 60,
      presentVotes := 60,
      yesVotes := 40,
      articlesClause := { attemptsToLowerStatutoryQuorum := true }
    }
    res.charterClauseValidity.status = .viol ∧
    res.resolutionQuorumValidity.status = .sat := by
  decide

/-- T27: TTK m. 421/1 esas sozlesme degisikligi ilk toplantida %50 (`2 * present ≥ total`) arar. -/
theorem ga_m421_1_first_meeting_requires_50pct (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .standardCharterAmendmentM421_1)
    (hRnd : inp.round = .firstMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hLow : 2 * inp.presentCapital < inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNot50 : ¬ (2 * inp.presentCapital ≥ inp.totalCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hNot50, Verdict.andAll, List.foldl]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (isArticlesAmendmentCategory .standardCharterAmendmentM421_1 &&
       decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.standardCharterAmendmentM421_1 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .standardCharterAmendmentM421_1 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have h1 := and_viol_right hPrivNe (show (Verdict.mkViol "ttk6102_m421_1_first_meeting_50pct_quorum_not_met").status = .viol from rfl)
  have h2 := and_viol_left h1 hAggNe
  exact and_viol_left h2 hDecNe

/-- T28: TTK m. 421/1 ikinci toplantida sermayenin en az 1/3'u (`3 * present ≥ total`) arar. -/
theorem ga_m421_1_second_meeting_requires_one_third (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .standardCharterAmendmentM421_1)
    (hRnd : inp.round = .secondOrSubsequentMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hLow : 3 * inp.presentCapital < inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNot3 : ¬ (3 * inp.presentCapital ≥ inp.totalCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hNot3, Verdict.andAll, List.foldl]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (isArticlesAmendmentCategory .standardCharterAmendmentM421_1 &&
       decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  have hTimNe : (match inp.secondMeetingWithinOneMonth with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m421_1_second_meeting_after_one_month"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m421_1_second_meeting_timing_unknown")).status ≠ .conf := by
    cases inp.secondMeetingWithinOneMonth <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.standardCharterAmendmentM421_1 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .standardCharterAmendmentM421_1 .secondOrSubsequentMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have hMeetViol := and_viol_right hTimNe (show (Verdict.mkViol "ttk6102_m421_1_second_meeting_one_third_quorum_not_met").status = .viol from rfl)
  have h1 := and_viol_right hPrivNe hMeetViol
  have h2 := and_viol_left h1 hAggNe
  exact and_viol_left h2 hDecNe

/-- T29: TTK m. 421/1 c. 2: ikinci toplanti 1 ay gectikten sonra yapilirsa karar `.viol` olur. -/
theorem ga_m421_1_second_meeting_after_one_month_viol (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .standardCharterAmendmentM421_1)
    (hRnd : inp.round = .secondOrSubsequentMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hLate : inp.secondMeetingWithinOneMonth = .no) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hLate, Verdict.andAll, List.foldl]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (isArticlesAmendmentCategory .standardCharterAmendmentM421_1 &&
       decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  have hThirdNe : (if 3 * inp.presentCapital ≥ inp.totalCapital then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m421_1_second_meeting_one_third_quorum_not_met").status ≠ .conf := by
    split <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.standardCharterAmendmentM421_1 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .standardCharterAmendmentM421_1 .secondOrSubsequentMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have hMeetViol := and_viol_left (show (Verdict.mkViol "ttk6102_m421_1_second_meeting_after_one_month").status = .viol from rfl) hThirdNe
  have h1 := and_viol_right hPrivNe hMeetViol
  have h2 := and_viol_left h1 hAggNe
  exact and_viol_left h2 hDecNe

/-- T30: TTK m. 421/2 & m. 421/4: oybirligi kararlarinda hem ilk hem izleyen toplantilarda
    olumlu sermaye payi `totalCapital`'in altindaysa kesin `.viol` olur. -/
theorem ga_m421_2_unanimity_identical_both_rounds (inp : GeneralAssemblyQuorumInput) (yc : Nat)
    (hCat : inp.category = .unanimityM421_2)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hYc : inp.yesCapital = some yc)
    (hLt : yc < inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp (by simp [spknM29Inapplicable, hCat])]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNe : (yc == inp.totalCapital) = false := beq_false_of_ne (by omega)
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hYc, hNe]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (isArticlesAmendmentCategory .unanimityM421_2 &&
       decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  exact and_viol_right hPrivNe (show (Verdict.mkViol "ttk6102_m421_2_unanimity_100pct_required").status = .viol from rfl)

/-- T31 (B8): TTK m. 421/2, m. 421/4 & m. 479/3-a: tutarli oy-sermaye aritmetigi
    (`hasValidQuorumArithmetic = true`, dolayisiyla `yesVotes > 0`) ve oyda imtiyaz kullanilmamasi
    kosuluyla tum sermayenin olumlu oyu (`yesCapital = some totalCapital`) hem ilk hem ikinci
    toplantida `.sat` doner. -/
theorem ga_m421_2_unanimity_satisfied_iff_full_capital (inp : GeneralAssemblyQuorumInput)
    (hCat : inp.category = .unanimityM421_2)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoPriv : inp.privilegedVotesUsedInArticlesAmendment = false)
    (hNoPrivArith : inp.presentVotes ≤ inp.presentCapital)
    (hFull : inp.yesCapital = some inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .sat := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp (by simp [spknM29Inapplicable, hCat])]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNotGt : ¬ (inp.presentVotes > inp.presentCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp [hG1, hG2, hCat, hNoPriv, hNotGt, hFull, isArticlesAmendmentCategory,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- T31b (B8 Regresyon):
    1. Oy-sermaye tutarsizligi (`yesCapital = some 100` iken `yesVotes = 0` veya `yesVotes = 50`;
       veya `yesVotes = 10` iken `yesCapital = some 0`) asla `.sat` uretmez, `.undet` doner.
    2. TTK m. 479/3-a: esas sozlesme degisikliginde (`m. 421/1`, `m. 421/2`, `m. 421/3`) oyda
       imtiyaz kullanimi (`presentVotes > presentCapital` veya `privilegedVotesUsedInArticlesAmendment = true`)
       kesin `.viol` olur. -/
theorem b8_vote_capital_consistency_and_m479_3_a_regressions :
    (evalGeneralAssemblyQuorum {
      category := .unanimityM421_2,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 100,
      presentVotes := 100,
      yesVotes := 0,
      yesCapital := some 100
    }).resolutionQuorumValidity.status = .undet ∧
    (evalGeneralAssemblyQuorum {
      category := .unanimityM421_2,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 100,
      presentVotes := 100,
      yesVotes := 50,
      yesCapital := some 100
    }).resolutionQuorumValidity.status = .undet ∧
    (evalGeneralAssemblyQuorum {
      category := .supermajority75M421_3,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 100,
      presentVotes := 100,
      yesVotes := 10,
      yesCapital := some 0
    }).resolutionQuorumValidity.status = .undet ∧
    (evalGeneralAssemblyQuorum {
      category := .standardCharterAmendmentM421_1,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 50,
      presentVotes := 100,
      yesVotes := 60
    }).resolutionQuorumValidity.status = .viol ∧
    (evalGeneralAssemblyQuorum {
      category := .standardCharterAmendmentM421_1,
      isPublicCompany := .no,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 60,
      presentVotes := 60,
      yesVotes := 40,
      privilegedVotesUsedInArticlesAmendment := true
    }).resolutionQuorumValidity.status = .viol := by
  decide

/-- T32: TTK m. 421/3 & m. 421/4: %75 agirlastirilmis sermaye nisabi hem ilk hem izleyen
    toplantilarda aynidir; `4 * yc < 3 * total` kesin `.viol` olur. -/
theorem ga_m421_3_supermajority_75pct_identical_both_rounds (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true) (yc : Nat)
    (hCat : inp.category = .supermajority75M421_3)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hYc : inp.yesCapital = some yc)
    (hLow : 4 * yc < 3 * inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  have hNot75 : ¬ (4 * yc ≥ 3 * inp.totalCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hYc, hNot75]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (isArticlesAmendmentCategory .supermajority75M421_3 &&
       decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.supermajority75M421_3 == .listedCarveOutM421_5 &&
           inp.isSpknM23SignificantTransaction == .yes) = true then false
       else aggravatedPercentLowersStatutory .supermajority75M421_3 inp.round inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * yc ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_m421_3_articles_aggravated_yes_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hSuperViol := and_viol_left (show (Verdict.mkViol "ttk6102_m421_3_75pct_supermajority_required").status = .viol from rfl) hAggNe
  exact and_viol_right hPrivNe hSuperViol

/-- T33: TTK m. 421/3, m. 421/4 & m. 479/3-a: oyda imtiyaz kullanilmadan %75 olumlu sermaye oyu
    (`4 * yc ≥ 3 * total`) ve agirlastirilmis ek nisap yokken hem ilk hem ikinci toplantida `.sat` doner. -/
theorem ga_m421_3_supermajority_75pct_satisfied (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true) (yc : Nat)
    (hCat : inp.category = .supermajority75M421_3)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoPriv : inp.privilegedVotesUsedInArticlesAmendment = false)
    (hNoPrivArith : inp.presentVotes ≤ inp.presentCapital)
    (hYc : inp.yesCapital = some yc)
    (hNoAgg : inp.articlesClause.aggravatedQuorumPercent = 0)
    (h75 : 4 * yc ≥ 3 * inp.totalCapital) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .sat := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, _⟩
  have hNotGt : ¬ (inp.presentVotes > inp.presentCapital) := by omega
  unfold evalGeneralAssemblyQuorumTtk
  simp [hG1, hCat, hNoPriv, hNotGt, hYc, hNoAgg, h75, isArticlesAmendmentCategory,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- T34 (M5): TTK m. 421/5 paylari borsada islem goren sirket istisnasi: paylar borsada islem
    goruyor, SPKn m. 23 onemli nitelikte islem degil, esas sozlesmede daha agir nisap yoksa
    ilk toplantida %25 (m. 418) + nisap korunumu + mevcut oylarin cogunlugu ile `.sat` doner. -/
theorem ga_m421_5_listed_carve_out_uses_m418_first_round (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .listedCarveOutM421_5)
    (hRnd : inp.round = .firstMeeting)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoPriv : inp.privilegedVotesUsedInArticlesAmendment = false)
    (hExch : inp.sharesTradedOnExchange = .yes)
    (hNotSpkn : inp.isSpknM23SignificantTransaction = .no)
    (hNoAgg : inp.articlesClause.aggravatedQuorumPercent = 0)
    (hQuarter : 4 * inp.presentCapital ≥ inp.totalCapital)
    (hPreserved : inp.quorumPreservedThroughout = .yes)
    (hMaj : 2 * inp.yesVotes > inp.presentVotes) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .sat := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, _⟩
  simp [evalGeneralAssemblyQuorumTtk, hG1, hCat, hRnd, hNoPriv, hExch, hNotSpkn, hNoAgg,
    hQuarter, hPreserved, hMaj, isArticlesAmendmentCategory,
    Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- T35 (B5 & B7): TTK m. 421/5 kapsaminda SPKn m. 23 onemli nitelikte islem DISINDAKI
    (`isSpknM23SignificantTransaction = .no`) ilk toplantida `aggravatedQuorumPercent` ne olursa
    olsun kanuni m. 418 (%25 + nisap korunumu) nisabini dusuremez veya atlayamaz. -/
theorem ga_m421_5_aggravated_cannot_bypass_m418_or_preservation (inp : GeneralAssemblyQuorumInput) (hTtk : spknM29Inapplicable inp = true)
    (hCat : inp.category = .listedCarveOutM421_5)
    (hRnd : inp.round = .firstMeeting)
    (hNotSpkn : inp.isSpknM23SignificantTransaction = .no)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hFail : 4 * inp.presentCapital < inp.totalCapital ∨
      inp.quorumPreservedThroughout = .no) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .viol := by
  rw [evalGeneralAssemblyQuorum_eq_ttk inp hTtk]
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, hG2⟩
  unfold evalGeneralAssemblyQuorumTtk
  simp only [hG1, hG2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCat, hRnd, hNotSpkn,
    isArticlesAmendmentCategory, Verdict.andAll, List.foldl]
  have hPrivNe : (if (inp.privilegedVotesUsedInArticlesAmendment ||
      (false && decide (inp.presentVotes > inp.presentCapital))) = true
      then Verdict.mkViol "ttk6102_m479_3_a_voting_privilege_prohibited_in_articles_amendment"
      else Verdict.mkSat).status ≠ .conf := by
    split <;> decide
  have hExchNe : (match inp.sharesTradedOnExchange with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m421_5_requires_shares_traded_on_exchange"
      | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m421_5_exchange_listing_status_unknown")).status ≠ .conf := by
    cases inp.sharesTradedOnExchange <;> decide
  have hAggNe : (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
      (if (ResolutionCategory.listedCarveOutM421_5 == .listedCarveOutM421_5 &&
           TriBool.no == .yes) = true then false
       else aggravatedPercentLowersStatutory .listedCarveOutM421_5 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
      decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
      then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met").status ≠ .conf :=
    ite_mkSat_mkViol_ne_conf _ _
  have hDecNe : (if 2 * inp.yesVotes > inp.presentVotes then Verdict.mkSat
      else Verdict.mkViol "ttk6102_m418_m421_decision_majority_not_met").status ≠ .conf := by
    split <;> decide
  have hMeetViol : (Verdict.and (Verdict.and
      (if 4 * inp.presentCapital ≥ inp.totalCapital then Verdict.mkSat
       else Verdict.mkViol "ttk6102_m421_5_m418_first_meeting_25pct_quorum_not_met")
      (match inp.quorumPreservedThroughout with
       | .yes => Verdict.mkSat
       | .no => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown")))
      (if (inp.articlesClause.aggravatedQuorumPercent == 0 ||
          (if (ResolutionCategory.listedCarveOutM421_5 == .listedCarveOutM421_5 &&
               TriBool.no == .yes) = true then false
           else aggravatedPercentLowersStatutory .listedCarveOutM421_5 .firstMeeting inp.articlesClause.aggravatedQuorumPercent) ||
          decide (100 * inp.presentCapital ≥ inp.articlesClause.aggravatedQuorumPercent * inp.totalCapital)) = true
       then Verdict.mkSat else Verdict.mkViol "ttk6102_ga_articles_aggravated_quorum_not_met")).status = .viol := by
    rcases hFail with hLow | hLost
    · have hNotQ : ¬ (4 * inp.presentCapital ≥ inp.totalCapital) := by omega
      simp only [hNotQ, ↓reduceIte]
      have hPresNe : (match inp.quorumPreservedThroughout with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "ttk6102_m418_1_quorum_not_preserved_throughout"
          | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m418_1_quorum_preservation_unknown")).status ≠ .conf := by
        cases inp.quorumPreservedThroughout <;> decide
      exact and_viol_left (and_viol_left rfl hPresNe) hAggNe
    · simp only [hLost]
      have hQNe : (if 4 * inp.presentCapital ≥ inp.totalCapital then Verdict.mkSat
          else Verdict.mkViol "ttk6102_m421_5_m418_first_meeting_25pct_quorum_not_met").status ≠ .conf := by
        split <;> decide
      exact and_viol_left (and_viol_right hQNe rfl) hAggNe
  exact and_viol_left (and_viol_right (and_status_ne_conf hPrivNe hExchNe) hMeetViol) hDecNe

/-- T35a (B7): 6362 SPKn m. 29/6: borsada islem goren halka acik ortakliklarda onemli nitelikteki
    islemlerde esas sozlesmede daha agir nisap yoksa toplanti nisabi aranmaksizin genel kurula
    katilan oy hakkini haiz paylarin 2/3 olumlu oyu (`3 * yesVotes ≥ 2 * presentVotes`) ile `.sat`
    doner (%25 TTK m. 418 toplanti nisabi aranmaz). -/
theorem ga_spkn_m29_6_significant_tx_no_meeting_quorum_two_thirds_sat (inp : GeneralAssemblyQuorumInput)
    (hCat : inp.category = .listedCarveOutM421_5)
    (hArith : hasValidQuorumArithmetic inp = true)
    (hNoPriv : inp.privilegedVotesUsedInArticlesAmendment = false)
    (hExch : inp.sharesTradedOnExchange = .yes)
    (hSpkn : inp.isSpknM23SignificantTransaction = .yes)
    (hNoAgg : inp.articlesClause.aggravatedQuorumPercent = 0)
    (hPosVotes : inp.presentVotes > 0)
    (hTwoThirds : 3 * inp.yesVotes ≥ 2 * inp.presentVotes) :
    (evalGeneralAssemblyQuorum inp).resolutionQuorumValidity.status = .sat := by
  have _ := hNoPriv
  rcases ga_invalid_arith_guard_false inp hArith with ⟨hG1, _⟩
  have hMaj : 2 * inp.yesVotes > inp.presentVotes := by omega
  have hPub : effectivePublicCompany inp = .yes := by simp [effectivePublicCompany, hExch]
  have hM : isSpkn29_6Matter inp = true := by simp [isSpkn29_6Matter, hSpkn]
  have hRes : (evalSpkn29_6Resolution inp).status = .sat := by
    unfold evalSpkn29_6Resolution
    by_cases hHalf : 2 * inp.presentCapital ≥ inp.totalCapital
    · simp [hNoAgg, hHalf, hMaj, Verdict.and, Verdict.mkSat, statusAnd]
    · simp [hNoAgg, hHalf, hPosVotes, hTwoThirds, Verdict.and, Verdict.mkSat, statusAnd]
  unfold evalGeneralAssemblyQuorum
  simp [hArith, hCat, hM, hPub, hRes]

/-- T35b (B5, B7 & M5 Regresyon):
    1. B5 karsi-ornegi: `presentCapital = 1, aggravatedQuorumPercent = 1, quorumPreservedThroughout = .no`
       (SPKn m. 23 disi islemde) hem `charterClauseValidity` hem `resolutionQuorumValidity` `.viol` doner.
    2. B7 karsi-ornegi (6362 SPKn m. 29/6): `totalCapital = 100, presentCapital = 20, presentVotes = 20,
       yesVotes = 20` (%25 TTK m. 418 altinda olmasina ragmen toplanti nisabi aranmaksizin 2/3 oyla) `.sat` doner.
    3. M5 SPKn m. 29/6: `present = 30, yes = 16` (< 2/3) iken onemli nitelikte islemde `.viol`,
       belirsizse `.undet`, 20 olumlu oyla (2/3) `.sat` doner; paylari borsada islem gormeyen
       sirkette `.viol` doner. -/
theorem b5_and_m5_listed_company_regressions :
    let resB5 := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 1,
      presentVotes := 1,
      yesVotes := 1,
      quorumPreservedThroughout := .no,
      sharesTradedOnExchange := .yes,
      isSpknM23SignificantTransaction := .no,
      articlesClause := { aggravatedQuorumPercent := 1 }
    }
    let resB7SpknNoMeetingQuorum := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 20,
      presentVotes := 20,
      yesVotes := 20,
      sharesTradedOnExchange := .yes,
      isSpknM23SignificantTransaction := .yes
    }
    let resM5Viol := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 30,
      yesVotes := 16,
      quorumPreservedThroughout := .yes,
      sharesTradedOnExchange := .yes,
      isSpknM23SignificantTransaction := .yes
    }
    let resM5Undet := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 30,
      yesVotes := 16,
      quorumPreservedThroughout := .yes,
      sharesTradedOnExchange := .yes
    }
    let resM5Sat := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 30,
      yesVotes := 20,
      quorumPreservedThroughout := .yes,
      sharesTradedOnExchange := .yes,
      isSpknM23SignificantTransaction := .yes
    }
    let resNonExchange := evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 30,
      yesVotes := 20,
      quorumPreservedThroughout := .yes,
      sharesTradedOnExchange := .no,
      isSpknM23SignificantTransaction := .no
    }
    resB5.charterClauseValidity.status = .viol ∧
    resB5.resolutionQuorumValidity.status = .viol ∧
    resB7SpknNoMeetingQuorum.resolutionQuorumValidity.status = .sat ∧
    resM5Viol.resolutionQuorumValidity.status = .viol ∧
    resM5Undet.resolutionQuorumValidity.status = .undet ∧
    resM5Sat.resolutionQuorumValidity.status = .sat ∧
    resNonExchange.resolutionQuorumValidity.status = .viol := by
  decide

/-! ### 11. Alt Sistem 3 Teoremleri (Butlan TTK m. 447 vs. Iptal TTK m. 445-446) -/

/-- T36: TTK m. 447 butlan tespitinde 3 aylik hak dusurucu sure yoktur:
    gecerli (`year ≥ 1`) ve sozluksel sirali herhangi bir `resolutionDate ≤ claimDate` icin
    dort butlan dayanagindan biri `.yes` ise sonuc `.sat` olur. -/
theorem m447_nullity_has_no_three_month_bar (inp : NullityClaimInputM447)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.claimDate = true)
    (hOrd : dateLe inp.resolutionDate inp.claimDate = true)
    (hGround : inp.permanentDeprivationOfAttendanceRightM447_1_a = .yes ∨
      inp.m447_b_limitsInfoAuditRightsUnlawfully = .yes ∨
      inp.m447_c_breaksCoreStructureOrCapitalProt = .yes ∨
      inp.otherGeneralNullityGround = .yes) :
    (evalNullityClaimM447 inp).status = .sat := by
  unfold evalNullityClaimM447
  simp only [hv1, hv2, hOrd, Bool.and_self, Bool.not_true, Verdict.orAll, List.foldl]
  rcases hGround with hA | hB | hC | hO
  · cases inp.m447_b_limitsInfoAuditRightsUnlawfully <;>
      cases inp.m447_c_breaksCoreStructureOrCapitalProt <;>
      cases inp.otherGeneralNullityGround <;>
      simp [hA, Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr]
  · cases inp.permanentDeprivationOfAttendanceRightM447_1_a <;>
      cases inp.m447_c_breaksCoreStructureOrCapitalProt <;>
      cases inp.otherGeneralNullityGround <;>
      simp [hB, Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr]
  · cases inp.permanentDeprivationOfAttendanceRightM447_1_a <;>
      cases inp.m447_b_limitsInfoAuditRightsUnlawfully <;>
      cases inp.otherGeneralNullityGround <;>
      simp [hC, Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr]
  · cases inp.permanentDeprivationOfAttendanceRightM447_1_a <;>
      cases inp.m447_b_limitsInfoAuditRightsUnlawfully <;>
      cases inp.m447_c_breaksCoreStructureOrCapitalProt <;>
      simp [hO, Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr]

/-- T37 (M6): TTK m. 447/1 "ozellikle" ibaresi sinirsiz sayimdir: uc sayili bent `.no` olsa dahi
    `otherGeneralNullityGround = .unknown` iken sahte `.viol` yerine `.undet` doner. -/
theorem m447_non_exhaustive_other_ground_unknown_undet (inp : NullityClaimInputM447)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.claimDate = true)
    (hOrd : dateLe inp.resolutionDate inp.claimDate = true)
    (hA : inp.permanentDeprivationOfAttendanceRightM447_1_a = .no)
    (hB : inp.m447_b_limitsInfoAuditRightsUnlawfully = .no)
    (hC : inp.m447_c_breaksCoreStructureOrCapitalProt = .no)
    (hO : inp.otherGeneralNullityGround = .unknown) :
    (evalNullityClaimM447 inp).status = .undet := by
  simp [evalNullityClaimM447, hv1, hv2, hOrd, hA, hB, hC, hO,
    Verdict.orAll, Verdict.or, Verdict.mkViol, Verdict.mkUndet, statusOr]

/-- T37b (M6 - Moroglu ayrimi): Yalniz tek bir toplantiya haksiz alinmama (`singleMeetingExclusionM446_1_b = .yes`)
    diger butlan dayanaklari `.no` iken m. 447 butlani yaratmaz (`.viol`), m. 446/1-b iptal davasina tabidir. -/
theorem m447_single_meeting_exclusion_is_annulment_not_nullity (inp : NullityClaimInputM447)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.claimDate = true)
    (hOrd : dateLe inp.resolutionDate inp.claimDate = true)
    (hSingle : inp.singleMeetingExclusionM446_1_b = .yes)
    (hA : inp.permanentDeprivationOfAttendanceRightM447_1_a = .no)
    (hB : inp.m447_b_limitsInfoAuditRightsUnlawfully = .no)
    (hC : inp.m447_c_breaksCoreStructureOrCapitalProt = .no)
    (hO : inp.otherGeneralNullityGround = .no) :
    (evalNullityClaimM447 inp).status = .viol := by
  simp [evalNullityClaimM447, hv1, hv2, hOrd, hSingle, hA, hB, hC, hO,
    Verdict.orAll, Verdict.or, Verdict.mkViol, statusOr]

/-- T38: TTK m. 445 iptal davasinda gecersiz takvim tarihi, karardan onceki dava tarihi veya
    1970 oncesi tarih `.undet` doner. -/
theorem m445_annulment_invalid_reversed_or_pre1970_dates_undet (inp : AnnulmentClaimInputM445)
    (hBad : isValidSimpleDate inp.resolutionDate = false ∨
      isValidSimpleDate inp.filingDate = false ∨
      dateLe inp.resolutionDate inp.filingDate = false ∨
      inp.resolutionDate.year < 1970 ∨
      inp.filingDate.year < 1970) :
    (evalAnnulmentClaimM445_446 inp).status = .undet := by
  unfold evalAnnulmentClaimM445_446
  rcases hBad with h | h | h | h | h
  · simp [h, Verdict.mkUndet]
  · simp [h, Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · simp [h, Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkUndet]
      · have hNot : ¬ (1970 ≤ inp.resolutionDate.year) := by omega
        simp [hNot, Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkUndet]
      · have hNot : ¬ (1970 ≤ inp.filingDate.year) := by omega
        simp [hNot, Verdict.mkUndet]

/-- T39: TTK m. 445 3 aylik hak dusurucu sure 2020-2035 takviminde asildiginda iptal davasi `.viol` olur. -/
theorem m445_annulment_expired_verified_viol (inp : AnnulmentClaimInputM445)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvRaw : isValidSimpleDate (annulmentRawDeadlineM445 inp.resolutionDate) = true)
    (hOrd : dateLe inp.resolutionDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.resolutionDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970r : 1970 ≤ (annulmentRawDeadlineM445 inp.resolutionDate).year)
    (hLate : dateLe inp.filingDate (annulmentEffectiveDeadlineM445 inp.resolutionDate) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (annulmentRawDeadlineM445 inp.resolutionDate)) = false)
    (hCov : nextBusinessDayCalendarStatus (annulmentRawDeadlineM445 inp.resolutionDate) = .verified2020_2035) :
    (evalAnnulmentClaimM445_446 inp).status = .viol := by
  unfold evalAnnulmentClaimM445_446
  simp only [hv1, hv2, hOrd, h1970a, h1970b, decide_true, Bool.and_self, Bool.not_true,
    Verdict.andAll, List.foldl]
  have hDl : (evalHolidayGuardedDeadline inp.filingDate (annulmentRawDeadlineM445 inp.resolutionDate)
      "ttk6102_m445_3m_forfeiture_expired"
      "ttk6102_m445_holiday_calendar_out_of_coverage").status = .viol := by
    unfold annulmentEffectiveDeadlineM445 at hLate
    simp [evalHolidayGuardedDeadline, hv2, hvRaw, h1970b, h1970r, hLate, hEve, hCov, Verdict.mkViol]
  have hSubNe : (match inp.contraryToLawOrArticlesOrGoodFaith with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m445_no_substantive_illegality"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk445_kanun_esas_sozlesme_durustluk"))).status ≠ .conf := by
    cases inp.contraryToLawOrArticlesOrGoodFaith <;> decide
  have h1 := and_viol_left hDl (evalAnnulmentStandingM446_ne_conf inp.standing)
  exact and_viol_left h1 hSubNe

/-- T40: TTK m. 445 3 aylik sure asimi 2020-2035 kapsami disindaysa sahte `.viol` yerine `.undet` doner. -/
theorem m445_annulment_out_of_coverage_no_false_viol (inp : AnnulmentClaimInputM445)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvRaw : isValidSimpleDate (annulmentRawDeadlineM445 inp.resolutionDate) = true)
    (hOrd : dateLe inp.resolutionDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.resolutionDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970r : 1970 ≤ (annulmentRawDeadlineM445 inp.resolutionDate).year)
    (hLate : dateLe inp.filingDate (annulmentEffectiveDeadlineM445 inp.resolutionDate) = false)
    (hOut : nextBusinessDayCalendarStatus (annulmentRawDeadlineM445 inp.resolutionDate) = .outOfReligiousCalendarRange)
    (hStand : evalAnnulmentStandingM446 inp.standing = Verdict.mkSat)
    (hSub : inp.contraryToLawOrArticlesOrGoodFaith = .yes) :
    (evalAnnulmentClaimM445_446 inp).status = .undet := by
  unfold annulmentEffectiveDeadlineM445 at hLate
  cases hEve : dateLe inp.filingDate
      (latestReadingBusinessDay (annulmentRawDeadlineM445 inp.resolutionDate)) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalAnnulmentClaimM445_446, evalHolidayGuardedDeadline,
      hv1, hv2, hvRaw, hOrd, h1970a, h1970b, h1970r, hLate, hOut, hStand, hSub,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- T41: TTK m. 446/1-b usul sakatliginin kararin alinmasina etkisi yoksa (`.no`) iptal davasi `.viol` olur. -/
theorem m446_1_b_no_causal_impact_viol (inp : AnnulmentClaimInputM445)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.resolutionDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.resolutionDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (hStand : inp.standing = .proceduralDefectWithCausalImpact .no) :
    (evalAnnulmentClaimM445_446 inp).status = .viol := by
  unfold evalAnnulmentClaimM445_446
  simp only [hv1, hv2, hOrd, h1970a, h1970b, decide_true, Bool.and_self, Bool.not_true,
    hStand, evalAnnulmentStandingM446, Verdict.andAll, List.foldl]
  have hDlNe := evalHolidayGuardedDeadline_ne_conf inp.filingDate
    (annulmentRawDeadlineM445 inp.resolutionDate)
    "ttk6102_m445_3m_forfeiture_expired"
    "ttk6102_m445_holiday_calendar_out_of_coverage"
  have hSubNe : (match inp.contraryToLawOrArticlesOrGoodFaith with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "ttk6102_m445_no_substantive_illegality"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "ttk445_kanun_esas_sozlesme_durustluk"))).status ≠ .conf := by
    cases inp.contraryToLawOrArticlesOrGoodFaith <;> decide
  have h1 := and_viol_right hDlNe (show (Verdict.mkViol "ttk6102_m446_1_b_no_causal_impact_on_resolution").status = .viol from rfl)
  exact and_viol_left h1 hSubNe

/-- T42: TTK m. 446/1-b usul sakatliginin karara etkisi `.unknown` iken suresindeki dava `.undet` kalir. -/
theorem m446_1_b_unknown_causal_impact_undet (inp : AnnulmentClaimInputM445)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvRaw : isValidSimpleDate (annulmentRawDeadlineM445 inp.resolutionDate) = true)
    (hOrd : dateLe inp.resolutionDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.resolutionDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970r : 1970 ≤ (annulmentRawDeadlineM445 inp.resolutionDate).year)
    (hTimely : dateLe inp.filingDate (annulmentEffectiveDeadlineM445 inp.resolutionDate) = true)
    (hStand : inp.standing = .proceduralDefectWithCausalImpact .unknown)
    (hSub : inp.contraryToLawOrArticlesOrGoodFaith = .yes) :
    (evalAnnulmentClaimM445_446 inp).status = .undet := by
  unfold annulmentEffectiveDeadlineM445 at hTimely
  simp [evalAnnulmentClaimM445_446, evalHolidayGuardedDeadline,
    hv1, hv2, hvRaw, hOrd, h1970a, h1970b, h1970r, hTimely, hStand, hSub,
    evalAnnulmentStandingM446, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- T43: TTK m. 445 esas aykirilik unsuru `.unknown` iken suresinde ve ehliyetli dava `.undet` kalir. -/
theorem m445_unknown_substantive_ground_undet (inp : AnnulmentClaimInputM445)
    (hv1 : isValidSimpleDate inp.resolutionDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvRaw : isValidSimpleDate (annulmentRawDeadlineM445 inp.resolutionDate) = true)
    (hOrd : dateLe inp.resolutionDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.resolutionDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970r : 1970 ≤ (annulmentRawDeadlineM445 inp.resolutionDate).year)
    (hTimely : dateLe inp.filingDate (annulmentEffectiveDeadlineM445 inp.resolutionDate) = true)
    (hStand : evalAnnulmentStandingM446 inp.standing = Verdict.mkSat)
    (hSub : inp.contraryToLawOrArticlesOrGoodFaith = .unknown) :
    (evalAnnulmentClaimM445_446 inp).status = .undet := by
  unfold annulmentEffectiveDeadlineM445 at hTimely
  simp [evalAnnulmentClaimM445_446, evalHolidayGuardedDeadline,
    hv1, hv2, hvRaw, hOrd, h1970a, h1970b, h1970r, hTimely, hStand, hSub,
    Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-! ### 12. Alt Sistem 4 Teoremleri (Deniz Tasiyani Sorumlulugu: TTK m. 1186 & m. 1188) -/

/-- T44: TTK m. 1186/1 kanuni tavan hem koli/unite tavanindan hem agirlik tavanindan buyuk veya esittir. -/
theorem maritime_statutory_cap_ge_both_bounds (packages grossWeightKg : Nat) :
    packageCapSdrCents packages ≤ statutoryCargoCapSdrCents packages grossWeightKg ∧
    weightCapSdrCents grossWeightKg ≤ statutoryCargoCapSdrCents packages grossWeightKg := by
  unfold statutoryCargoCapSdrCents
  exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- T45: Tek kolide agirlik tavani (`2.00 SDR/kg`) ancak 334 kg ve uzerinde koli tavanini (`666.67 SDR`) asar. -/
theorem maritime_single_package_weight_crossover_334kg (w : Nat) :
    weightCapSdrCents w > packageCapSdrCents 1 ↔ w ≥ 334 := by
  unfold weightCapSdrCents packageCapSdrCents
  omega

/-- T46 (B2): TTK m. 1186/5: yukletenin esya cins/degerini kasten yanlis bildirmesi YALNIZ
    esyanin ziyai ve hasari sorumlulugunu (`effectiveCargoCapCents = 0`) kaldirir; gecikme
    tavanini (`effectiveDelayCapCents`) sifirlamaz ve saf gecikme tazminatini engellemez. -/
theorem maritime_shipper_misdeclaration_exonerates_cargo_only (inp : MaritimeLiabilityInput)
    (dmg : Nat) (hMis : inp.shipperIntentionalMisdecl = true)
    (hNoConDelay : inp.contractualHigherDelayCap = none) :
    (evalMaritimeLiabilityM1186 inp).effectiveCargoCapCents = 0 ∧
    (evalMaritimeLiabilityM1186 inp).effectiveDelayCapCents =
      delayCapSdrCents inp.delayedFreightSdrCents inp.totalFreightSdrCents ∧
    computeRecoverableCargoAndDelay inp dmg 0 = 0 := by
  simp [computeRecoverableCargoAndDelay, evalMaritimeLiabilityM1186, hMis, hNoConDelay]

/-- T46b (B2 & B3 Regresyon):
    1. B2: 400 SDR geciken navlun ve 1000 SDR toplam navlunla saf gecikme zarari (1000 SDR)
       `shipperIntentionalMisdecl = true` olsa dahi m. 1186/5 ile sifirlanmaz (100000 SDR-cent).
    2. B3: Ayni saf gecikme talebi (`claimedCargoLossDamage = 0`, 1 koli 100 kg -> tam ziya
       tavani 666.67 SDR) m. 1186/7 toplam tavanina takilmaz, tam 1000.00 SDR (100000) doner. -/
theorem b2_and_b3_pure_delay_regressions :
    let inpMisdecl : MaritimeLiabilityInput := {
      packages := 1,
      grossWeightKg := 100,
      delayedFreightSdrCents := 40000,
      totalFreightSdrCents := 100000,
      shipperIntentionalMisdecl := true
    }
    let inpClean : MaritimeLiabilityInput := {
      packages := 1,
      grossWeightKg := 100,
      delayedFreightSdrCents := 40000,
      totalFreightSdrCents := 100000,
      shipperIntentionalMisdecl := false
    }
    computeRecoverableCargoAndDelay inpMisdecl 0 100000 = 100000 ∧
    computeRecoverableCargoAndDelay inpClean 0 100000 = 100000 ∧
    computeRecoverableCargoAndDelay inpClean 50000 100000 = 66667 := by
  decide

/-- T47: TTK m. 1186/8: kanuni sinirin altinda sozlesmesel ziya/hasar tavani gecersizdir (`.viol`)
    ve kanuni tavani dusuremez. -/
theorem maritime_lower_contractual_cap_void_and_preserves_statutory (inp : MaritimeLiabilityInput)
    (c : Nat)
    (hCon : inp.contractualCapSdrCents = some c)
    (hLt : c < statutoryCargoCapSdrCents inp.packages inp.grossWeightKg)
    (hNoMis : inp.shipperIntentionalMisdecl = false)
    (hNoDecl : inp.declaredValueOnBL = none) :
    (evalMaritimeLiabilityM1186 inp).clauseVerdict.status = .viol ∧
    (evalMaritimeLiabilityM1186 inp).effectiveCargoCapCents =
      statutoryCargoCapSdrCents inp.packages inp.grossWeightKg := by
  have hNotGe : ¬ (c ≥ statutoryCargoCapSdrCents inp.packages inp.grossWeightKg) := by omega
  unfold evalMaritimeLiabilityM1186
  simp only [hCon, hLt, hNotGe, hNoMis, hNoDecl, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, trivial⟩
  have hDelayNe : (match inp.contractualHigherDelayCap with
      | none => Verdict.mkSat
      | some dc =>
          if (decide (2 * dc < 5 * inp.delayedFreightSdrCents) &&
              decide (dc < inp.totalFreightSdrCents)) = true then
            Verdict.mkViol "ttk6102_m1186_8_lower_contractual_delay_cap_void"
          else Verdict.mkSat).status ≠ .conf := by
    cases inp.contractualHigherDelayCap with
    | none => simp [Verdict.mkSat]
    | some dc =>
        dsimp only
        split <;> simp [Verdict.mkSat, Verdict.mkViol]
  exact and_viol_left rfl hDelayNe

/-- T48: TTK m. 1186/8: kanuni sinira esit veya ustunde sozlesmesel ziya/hasar tavani gecerlidir
    ve uygulanir. -/
theorem maritime_higher_contractual_cap_valid (inp : MaritimeLiabilityInput)
    (c : Nat)
    (hCon : inp.contractualCapSdrCents = some c)
    (hNoConDelay : inp.contractualHigherDelayCap = none)
    (hGe : c ≥ statutoryCargoCapSdrCents inp.packages inp.grossWeightKg)
    (hNoMis : inp.shipperIntentionalMisdecl = false)
    (hNoDecl : inp.declaredValueOnBL = none) :
    (evalMaritimeLiabilityM1186 inp).clauseVerdict.status = .sat ∧
    (evalMaritimeLiabilityM1186 inp).effectiveCargoCapCents = c := by
  have hNotLt : ¬ (c < statutoryCargoCapSdrCents inp.packages inp.grossWeightKg) := by omega
  simp [evalMaritimeLiabilityM1186, hCon, hNoConDelay, hNotLt, hGe, hNoMis, hNoDecl,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- T48b (M7): TTK m. 1186/4 aksi ispat edilebilir beyan degeri ve m. 1186/8 sozlesmesel
    yuksek gecikme tavani. -/
theorem m7_rebuttable_declared_value_and_higher_delay_cap :
    let inpRebutted : MaritimeLiabilityInput := {
      packages := 1,
      grossWeightKg := 100,
      declaredValueOnBL := some 500000,
      carrierRebuttedDeclaredValue := some 120000
    }
    let inpHighDelay : MaritimeLiabilityInput := {
      packages := 1,
      grossWeightKg := 100,
      delayedFreightSdrCents := 40000,
      totalFreightSdrCents := 100000,
      contractualHigherDelayCap := some 150000
    }
    let inpLowDelay : MaritimeLiabilityInput := {
      packages := 1,
      grossWeightKg := 100,
      delayedFreightSdrCents := 40000,
      totalFreightSdrCents := 100000,
      contractualHigherDelayCap := some 50000
    }
    (evalMaritimeLiabilityM1186 inpRebutted).effectiveCargoCapCents = 120000 ∧
    (evalMaritimeLiabilityM1186 inpHighDelay).clauseVerdict.status = .sat ∧
    (evalMaritimeLiabilityM1186 inpHighDelay).effectiveDelayCapCents = 150000 ∧
    (evalMaritimeLiabilityM1186 inpLowDelay).clauseVerdict.status = .viol ∧
    (evalMaritimeLiabilityM1186 inpLowDelay).effectiveDelayCapCents = 100000 := by
  decide

/-- T49 (N1): TTK m. 1186/6 gecikme tazminati tavani hicbir halde toplam navlunu veya kesin
    `2.5 * delayedFreight` rasyonel sinirini asmaz (`withinDelayCapExact = true`). -/
theorem maritime_delay_cap_bounded_and_exact_safe (delayedFreight totalFreight : Nat) :
    delayCapSdrCents delayedFreight totalFreight ≤ totalFreight ∧
    withinDelayCapExact (delayCapSdrCents delayedFreight totalFreight) delayedFreight totalFreight = true := by
  unfold delayCapSdrCents withinDelayCapExact
  have h1 : Nat.min ((250 * delayedFreight) / 100) totalFreight ≤ totalFreight := Nat.min_le_right _ _
  have h2 : Nat.min ((250 * delayedFreight) / 100) totalFreight ≤ (250 * delayedFreight) / 100 :=
    Nat.min_le_left _ _
  refine ⟨h1, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, h1⟩

/-- T50 (B3): TTK m. 1186/7: hasar/ziya ve gecikme birlikte talep edildiginde (`dmg > 0 ∧ dly > 0`)
    ve m. 1186/5 muafiyeti uygulanmadiginda birlesik tazminat tam ziya tavanini asamaz. -/
theorem maritime_combined_concurrent_never_exceeds_full_loss_cap (inp : MaritimeLiabilityInput)
    (dmg dly : Nat) (hDmg : dmg > 0) (hDly : dly > 0)
    (hNoMis : inp.shipperIntentionalMisdecl = false) :
    computeRecoverableCargoAndDelay inp dmg dly ≤
      (evalMaritimeLiabilityM1186 inp).combinedMaxCapCents := by
  unfold computeRecoverableCargoAndDelay
  simp only [hDmg, hDly, hNoMis, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  exact Nat.min_le_right _ _

/-- T51 (B4): TTK m. 1188/4: dava sebebi dogmadan once yapilan uzatma anlasmasi gecersizdir
    (`agreementValidity = some (.viol ...)`), ancak dava kanuni 1 yil / 90 gun icinde acildiysa
    `suitTimeliness` etkilenmez ve `.sat` kalir (gecersiz uzatma kaydi suresindeki davayi dusurmez). -/
theorem m1188_pre_accrual_extension_void_but_timely_statutory_suit_sat
    (inp : MaritimeDeadlineInputM1188) (ext : MaritimeExtensionAgreement)
    (hv1 : isValidSimpleDate inp.triggerDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvStat : isValidSimpleDate (m1188StatutoryRawDeadline inp.kind inp.triggerDate) = true)
    (hOrd : dateLe inp.triggerDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.triggerDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970s : 1970 ≤ (m1188StatutoryRawDeadline inp.kind inp.triggerDate).year)
    (hExt : inp.extension = some ext)
    (hv3 : isValidSimpleDate ext.agreementDate = true)
    (hv4 : isValidSimpleDate ext.extendedDeadline = true)
    (h1970c : 1970 ≤ ext.agreementDate.year)
    (h1970d : 1970 ≤ ext.extendedDeadline.year)
    (hPre : dateLe inp.triggerDate ext.agreementDate = false)
    (hTimelyStat : dateLe inp.filingDate (nextBusinessDay (m1188StatutoryRawDeadline inp.kind inp.triggerDate)) = true) :
    (evalMaritimeDeadlineM1188 inp).agreementValidity =
      some (Verdict.mkViol "ttk6102_m1188_4_pre_accrual_extension_void") ∧
    (evalMaritimeDeadlineM1188 inp).suitTimeliness.status = .sat := by
  simp [evalMaritimeDeadlineM1188, evalHolidayGuardedDeadline,
    hv1, hv2, hvStat, hOrd, h1970a, h1970b, h1970s, hExt, hv3, hv4, h1970c, h1970d,
    hPre, hTimelyStat, Verdict.mkSat]

/-- T51b (B4 Regresyon): Uzatma anlasmasi uzatilmis son tarihten ve dava tarihinden sonra
    (orn. 2026-01-01) duzenlenmisse asla gecerli sayilmaz (`agreementValidity = some (.viol ...)`),
    ve kanuni sureyi asmis davayi kurtarmaz (`suitTimeliness = .viol`). -/
theorem b4_post_deadline_and_post_filing_extension_rejected :
    let resLateWithRetroExt := evalMaritimeDeadlineM1188 {
      kind := .cargoLossDamageOrDelayM1188_1,
      triggerDate := ⟨2024, 1, 10⟩,
      filingDate := ⟨2025, 3, 1⟩,
      extension := some {
        agreementDate := ⟨2026, 1, 1⟩,
        extendedDeadline := ⟨2025, 6, 1⟩
      }
    }
    let resTimelyWithPreAccrualExt := evalMaritimeDeadlineM1188 {
      kind := .cargoLossDamageOrDelayM1188_1,
      triggerDate := ⟨2024, 1, 10⟩,
      filingDate := ⟨2024, 10, 1⟩,
      extension := some {
        agreementDate := ⟨2023, 12, 1⟩,
        extendedDeadline := ⟨2025, 6, 1⟩
      }
    }
    (resLateWithRetroExt.agreementValidity.map (·.status)) = some .viol ∧
    resLateWithRetroExt.suitTimeliness.status = .viol ∧
    (resTimelyWithPreAccrualExt.agreementValidity.map (·.status)) = some .viol ∧
    resTimelyWithPreAccrualExt.suitTimeliness.status = .sat := by
  decide

/-- T52 (B4): TTK m. 1188/4: dava sebebi dogduktan sonra, kanuni sure dolmadan ve dava acilmadan
    once kanuni sureyi uzatan gecerli anlasma icinde acilan dava her iki alanda `.sat` olur. -/
theorem m1188_valid_post_accrual_extension_protects_timely_filing (inp : MaritimeDeadlineInputM1188)
    (ext : MaritimeExtensionAgreement)
    (hv1 : isValidSimpleDate inp.triggerDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvStat : isValidSimpleDate (m1188StatutoryRawDeadline inp.kind inp.triggerDate) = true)
    (hOrd : dateLe inp.triggerDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.triggerDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970s : 1970 ≤ (m1188StatutoryRawDeadline inp.kind inp.triggerDate).year)
    (hExt : inp.extension = some ext)
    (hv3 : isValidSimpleDate ext.agreementDate = true)
    (hv4 : isValidSimpleDate ext.extendedDeadline = true)
    (h1970c : 1970 ≤ ext.agreementDate.year)
    (h1970d : 1970 ≤ ext.extendedDeadline.year)
    (hPost : dateLe inp.triggerDate ext.agreementDate = true)
    (hExtend : dateLe (m1188StatutoryRawDeadline inp.kind inp.triggerDate) ext.extendedDeadline = true)
    (hBeforeExtEnd : dateLe ext.agreementDate ext.extendedDeadline = true)
    (hBeforeFiling : dateLe ext.agreementDate inp.filingDate = true)
    (hBeforeStatExp : dateLe ext.agreementDate (nextBusinessDay (m1188StatutoryRawDeadline inp.kind inp.triggerDate)) = true)
    (hTimely : dateLe inp.filingDate (nextBusinessDay ext.extendedDeadline) = true) :
    (evalMaritimeDeadlineM1188 inp).agreementValidity = some Verdict.mkSat ∧
    (evalMaritimeDeadlineM1188 inp).suitTimeliness.status = .sat := by
  simp [evalMaritimeDeadlineM1188, evalHolidayGuardedDeadline,
    hv1, hv2, hvStat, hOrd, h1970a, h1970b, h1970s, hExt, hv3, hv4, h1970c, h1970d,
    hPost, hExtend, hBeforeExtEnd, hBeforeFiling, hBeforeStatExp, hTimely, Verdict.mkSat]

/-- T53: TTK m. 1188/1-3: uzatma anlasmasi yokken 2020-2035 takviminde kanuni sure asilirsa `.viol` olur. -/
theorem m1188_expired_verified_viol (inp : MaritimeDeadlineInputM1188)
    (hv1 : isValidSimpleDate inp.triggerDate = true)
    (hv2 : isValidSimpleDate inp.filingDate = true)
    (hvStat : isValidSimpleDate (m1188StatutoryRawDeadline inp.kind inp.triggerDate) = true)
    (hOrd : dateLe inp.triggerDate inp.filingDate = true)
    (h1970a : 1970 ≤ inp.triggerDate.year)
    (h1970b : 1970 ≤ inp.filingDate.year)
    (h1970s : 1970 ≤ (m1188StatutoryRawDeadline inp.kind inp.triggerDate).year)
    (hNoExt : inp.extension = none)
    (hLate : dateLe inp.filingDate (nextBusinessDay (m1188StatutoryRawDeadline inp.kind inp.triggerDate)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (m1188StatutoryRawDeadline inp.kind inp.triggerDate)) = false)
    (hCov : nextBusinessDayCalendarStatus (m1188StatutoryRawDeadline inp.kind inp.triggerDate) = .verified2020_2035) :
    (evalMaritimeDeadlineM1188 inp).suitTimeliness.status = .viol := by
  simp [evalMaritimeDeadlineM1188, evalHolidayGuardedDeadline,
    hv1, hv2, hvStat, hOrd, h1970a, h1970b, h1970s, hNoExt, hLate, hEve, hCov, Verdict.mkViol]

/-! ### 13. Alt Sistem 5 Teoremleri (Vergi Zamanasimi, Vergi Ziyai & KDV: VUK m. 15, 114, 344, 359, 367 & KDV m. 28, 29/3) -/

/-- T54 (M8 & B9): 213 VUK m. 114/2 takdir komisyonu durma suresi (sevk gunu dahil) sevk
    tarihinden itibaren tam bir takvim yili (`oneCalendarYearDaysFrom ref`: artik yil
    iceriyorsa 366, icermiyorsa 365 gun) ile sinirlidir; asan sureler ust tavana kirpilir. -/
theorem vuk_m114_tolling_bounded_by_one_calendar_year (ref deliv : SimpleDate) :
    effectiveValuationTollDays ref deliv ≤ oneCalendarYearDaysFrom ref := by
  unfold effectiveValuationTollDays
  split
  · exact Nat.min_le_right _ _
  · exact Nat.zero_le _

/-- T54b (M8 & B9 Regresyon):
    1. Artik yil iceren sevk araligi (`2024-01-15` -> `2025-01-15`) 366 gun, icermeyen (`2021-01-15`) 365 gun.
    2. 400 Sira No'lu VUK Genel Tebligi 2. ornegi: `2006` vergi yili, sevk `2011-09-20`, teslim `2012-04-10`
       -> sevk gunu dahil 204 gun durma -> ham zamanasimi sonu `2012-07-22`; `r_strictValidity` okumasinda
       `2012-07-22` `.sat`, `2012-07-23` `.viol`.
    3. Guncel ornek: `2020` vergi yili, sevk `2025-12-01`, teslim `2025-12-06` (sevk gunu dahil 6 gun) ->
       `2026-01-06` teblig `.sat`, `2026-01-07` `.viol`. -/
theorem vuk_m114_leap_vs_nonleap_calendar_year_tolling :
    oneCalendarYearDaysFrom ⟨2024, 1, 15⟩ = 366 ∧
    oneCalendarYearDaysFrom ⟨2021, 1, 15⟩ = 365 ∧
    effectiveValuationTollDays ⟨2024, 1, 15⟩ ⟨2025, 6, 1⟩ = 366 ∧
    effectiveValuationTollDays ⟨2021, 1, 15⟩ ⟨2022, 6, 1⟩ = 365 ∧
    effectiveValuationTollDays ⟨2011, 9, 20⟩ ⟨2012, 4, 10⟩ = 204 ∧
    vuk114RawDeadline 2006 (effectiveValuationTollDays ⟨2011, 9, 20⟩ ⟨2012, 4, 10⟩) = ⟨2012, 7, 22⟩ ∧
    (evalTaxAssessmentPrescriptionM114 r_strictValidity {
      taxableEventYear := 2006,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2011, 9, 20⟩ ⟨2012, 4, 10⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2012, 7, 22⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_strictValidity {
      taxableEventYear := 2006,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2011, 9, 20⟩ ⟨2012, 4, 10⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2012, 7, 23⟩
    }).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2025, 12, 6⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 6⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2025, 12, 6⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 7⟩
    }).status = .viol := by
  decide

/-- T54c (B10 & M13 Regresyon):
    1. B10: Zamanasimi baslangicindan (`⟨baseYr + 1, 1, 1⟩`) once tamamlanan takdir komisyonu
       sureci (`2020` vergisi icin `2020-01-01 .. 2020-12-01`) 0 gun durma uretir -> `2026-01-05`
       teblig `.viol` (sarta bagli istisna ihlal yili `2020` dalinda da aynidir).
    2. B10 (kismi kesisme): `2020` vergisi, `2020-12-20 .. 2021-01-06` sevk-teslimde yalniz
       `2021-01-01 .. 2021-01-06` (6 gun) durma uretir -> `2026-01-06` `.sat`, `2026-01-07` `.viol`.
    3. M13: Sevk veya teslim tebligat tarihinden sonraysa (`deliv > notif` veya `ref > notif`)
       her iki dalda `.undet` doner. -/
theorem b10_and_m13_prestart_and_post_notification_tolling_regressions :
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2020, 1, 1⟩ ⟨2020, 12, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2018,
      conditionalExemptionBreachYear := .breachedInYear 2020,
      tollingPeriod := .referred ⟨2020, 1, 1⟩ ⟨2020, 12, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2020, 12, 20⟩ ⟨2021, 1, 6⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 6⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2020, 12, 20⟩ ⟨2021, 1, 6⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 7⟩
    }).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2026, 2, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 2⟩ ⟨2025, 12, 9⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2025, 12, 1⟩
    }).status = .undet ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2018,
      conditionalExemptionBreachYear := .breachedInYear 2020,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2026, 2, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet := by
  decide

/-- T54d (B11 Regresyon): 213 VUK m. 15 mucbir sebep durmasi ve takdir komisyonu cakisma korumasi:
    1. `2020` vergisi + 10 gunluk mucbir sebep (`2023-02-06 .. 2023-02-15`) + `2026-01-05` teblig -> `.sat`
       (mucbir sebep `.noForceMajeure` iken `.viol`; `.unknown` iken `.undet`).
    2. Cakisan komisyon (`2025-12-01 .. 2025-12-10`, 10 gun) ve mucbir sebep (`2025-12-06 .. 2025-12-15`,
       10 gun) birlesimi 15 gundur (20 gun degil): `2026-01-15` `.sat`, `2026-01-16` `.viol`. -/
theorem b11_vuk_m15_force_majeure_and_union_no_double_counting :
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .noReferral,
      forceMajeurePeriod := .active ⟨2023, 2, 6⟩ ⟨2023, 2, 15⟩,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .noReferral,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .noReferral,
      forceMajeurePeriod := .unknown,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2025, 12, 10⟩,
      forceMajeurePeriod := .active ⟨2025, 12, 6⟩ ⟨2025, 12, 15⟩,
      assessmentNotificationDate := ⟨2026, 1, 15⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2025, 12, 1⟩ ⟨2025, 12, 10⟩,
      forceMajeurePeriod := .active ⟨2025, 12, 6⟩ ⟨2025, 12, 15⟩,
      assessmentNotificationDate := ⟨2026, 1, 16⟩
    }).status = .viol := by
  decide

/-- T55: 213 VUK m. 114/3 sarta bagli istisna/muafiyet ihlalinde zamanasimi baslangic yili ihlal yilina sifirlanir. -/
theorem vuk_m114_conditional_exemption_breach_resets_base_year
    (inp : TaxAssessmentPrescriptionInputM114) (breachYr : Nat)
    (hBr : inp.conditionalExemptionBreachYear = .breachedInYear breachYr) :
    vuk114EffectiveBaseYear inp = some breachYr := by
  simp [vuk114EffectiveBaseYear, hBr]

/-- T55b (M1 & B11): VUK m. 114 girdisinde `conditionalExemptionBreachYear`, `tollingPeriod` veya
    `forceMajeurePeriod` eksik (`.unknown`) birakildiginda sessizce `.sat` veya sahte `.viol` uretilmez (`.undet`). -/
theorem vuk_m114_omitted_defaults_undet :
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .noReferral,
      assessmentNotificationDate := ⟨2026, 1, 5⟩
    }).status = .undet := by
  decide

/-- T56: 213 VUK m. 114 zamanasimi 2020-2035 takviminde dolduktan sonra (takdire sevksiz,
    mucbir sebepsiz, sarta bagli istisna ihlali yokken) yapilan tarhiyat `.viol` olur. -/
theorem vuk_m114_prescribed_verified_viol (r : CommercialTaxReading)
    (inp : TaxAssessmentPrescriptionInputM114)
    (hv : isValidSimpleDate inp.assessmentNotificationDate = true)
    (h1970 : 1970 ≤ inp.taxableEventYear)
    (h1970n : 1970 ≤ inp.assessmentNotificationDate.year)
    (hNoBr : inp.conditionalExemptionBreachYear = .noneApplicable)
    (hNoToll : inp.tollingPeriod = .noReferral)
    (hNoFm : inp.forceMajeurePeriod = .noForceMajeure)
    (hOrd : inp.taxableEventYear ≤ inp.assessmentNotificationDate.year)
    (hRawValid : isValidSimpleDate (vuk114RawDeadline inp.taxableEventYear 0) = true)
    (hRaw1970 : 1970 ≤ (vuk114RawDeadline inp.taxableEventYear 0).year)
    (hLateRaw : dateLe inp.assessmentNotificationDate (vuk114RawDeadline inp.taxableEventYear 0) = false)
    (hLateNext : dateLe inp.assessmentNotificationDate (nextBusinessDay (vuk114RawDeadline inp.taxableEventYear 0)) = false)
    (hEve : dateLe inp.assessmentNotificationDate (latestReadingBusinessDay (vuk114RawDeadline inp.taxableEventYear 0)) = false)
    (hCov : nextBusinessDayCalendarStatus (vuk114RawDeadline inp.taxableEventYear 0) = .verified2020_2035) :
    (evalTaxAssessmentPrescriptionM114 r inp).status = .viol := by
  have hNotLt : ¬ (inp.assessmentNotificationDate.year < inp.taxableEventYear) := by omega
  unfold evalTaxAssessmentPrescriptionM114 evalVukM114WithBaseYear
  cases r.vukM114AppliesHolidayRolloverM18_4
  · simp [hv, h1970, h1970n, hNoBr, hNoToll, hNoFm, hNotLt, hLateRaw, Verdict.mkViol]
  · simp [hv, h1970, h1970n, hNoBr, hNoToll, hNoFm, hNotLt, evalHolidayGuardedDeadline,
      hRawValid, hRaw1970, hLateNext, hEve, hCov, Verdict.mkViol]

/-- T57: 213 VUK m. 114 tatil uzamali okumada sure asimi 2020-2035 dini tatil takvimi kapsami
    disindaysa sahte `.viol` degil `.undet` doner. -/
theorem vuk_m114_out_of_coverage_no_false_viol (inp : TaxAssessmentPrescriptionInputM114)
    (hv : isValidSimpleDate inp.assessmentNotificationDate = true)
    (h1970 : 1970 ≤ inp.taxableEventYear)
    (h1970n : 1970 ≤ inp.assessmentNotificationDate.year)
    (hNoBr : inp.conditionalExemptionBreachYear = .noneApplicable)
    (hNoToll : inp.tollingPeriod = .noReferral)
    (hNoFm : inp.forceMajeurePeriod = .noForceMajeure)
    (hOrd : inp.taxableEventYear ≤ inp.assessmentNotificationDate.year)
    (hRawValid : isValidSimpleDate (vuk114RawDeadline inp.taxableEventYear 0) = true)
    (hRaw1970 : 1970 ≤ (vuk114RawDeadline inp.taxableEventYear 0).year)
    (hLate : dateLe inp.assessmentNotificationDate
      (nextBusinessDay (vuk114RawDeadline inp.taxableEventYear 0)) = false)
    (hOut : nextBusinessDayCalendarStatus (vuk114RawDeadline inp.taxableEventYear 0) = .outOfReligiousCalendarRange) :
    (evalTaxAssessmentPrescriptionM114 r_dominant inp).status = .undet := by
  have hNotLt : ¬ (inp.assessmentNotificationDate.year < inp.taxableEventYear) := by omega
  unfold evalTaxAssessmentPrescriptionM114 evalVukM114WithBaseYear
  cases hEve : dateLe inp.assessmentNotificationDate
      (latestReadingBusinessDay (vuk114RawDeadline inp.taxableEventYear 0)) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, hv, h1970, h1970n, hNoBr, hNoToll, hNoFm, hNotLt, r_dominant, evalHolidayGuardedDeadline,
      hRawValid, hRaw1970, hLate, hOut, Verdict.mkUndet]

/-- T57b (M9 - Okuma duyarliligi): 2018 vergisinin 31 Aralik 2023 (Pazar) + 1 Ocak 2024 (tatil)
    sonrasi 2 Ocak 2024'te teblig edilmesi, VUK m. 18/4 tatil uzamasini uygulayan `r_dominant`
    okumasinda `.sat`, 31 Aralik'i kesin sayan `r_strictValidity` okumasinda `.viol` doner. -/
theorem vuk_m114_reading_sensitivity_holiday_rollover_m18_4 :
    (evalTaxAssessmentPrescriptionM114 r_dominant witnessVukM114HolidayRolloverBoundary).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_strictValidity witnessVukM114HolidayRolloverBoundary).status = .viol := by
  decide

/-- T58 (M11, M15 & N2): 213 VUK m. 344/4 (7524/9, 2024):
    - Cumle 1 (`registrationRequiredByTaxLaw = .yes`, `operatedOutsideTaxOfficeKnowledge = .yes`) veya
    - Cumle 2 (`registrationRequiredByTaxLaw = .yes`, `subsequentAssessmentSameTaxAndPeriod = .yes`)
    halinde tum temel kategorilerde ceza yuzdesi (`RatePct`) tam %50 artar (sifir yuvarlama kaybi). -/
theorem vuk_m344_4_unregistered_exact_50pct_increase (cat : TaxLossCategory)
    (subsequent : TriBool) (amt : Nat) :
    let u1 : UnregisteredActivityM344_4 := {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .yes,
      subsequentAssessmentSameTaxAndPeriod := subsequent
    }
    let u2 : UnregisteredActivityM344_4 := {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .no,
      subsequentAssessmentSameTaxAndPeriod := .yes
    }
    (∃ r, computeTaxLossPenaltyRatePct ⟨cat, u1, amt⟩ = some r ∧ 2 * r = 3 * basePenaltyRatePct cat) ∧
    (∃ r, computeTaxLossPenaltyRatePct ⟨cat, u2, amt⟩ = some r ∧ 2 * r = 3 * basePenaltyRatePct cat) := by
  cases cat <;> simp [computeTaxLossPenaltyRatePct, unregisteredSurchargeAppliesM344_4, basePenaltyRatePct]

/-- T58b (M1, M11 & M15): VUK m. 344/4 kayit disi faaliyet onkosullari eksik (`.unknown`) iken
    `computeTaxLossPenaltyRatePct` sessizce temel yuzde dondurmez (`none`). -/
theorem vuk_m344_4_unknown_prerequisites_returns_none (cat : TaxLossCategory) (amt : Nat) :
    computeTaxLossPenaltyRatePct ⟨cat, {}, amt⟩ = none ∧
    (evalUnregisteredSurchargeM344_4 {}).status = .undet := by
  simp [computeTaxLossPenaltyRatePct, evalUnregisteredSurchargeM344_4,
    unregisteredSurchargeAppliesM344_4, Verdict.mkUndet]

/-- T58c (M15 & N4 Regresyon):
    1. `subsequentAssessmentSameTaxAndPeriod` alani `unregisteredSurchargeAppliesM344_4` sonucunu
       fiilen degistirir: `regReq = .yes, outside = .no` iken `subsequent = .no` -> `.no` (%100),
       `subsequent = .yes` -> `.yes` (%150), `subsequent = .unknown` -> `.unknown` (`none`).
    2. `registrationRequiredByTaxLaw = .no` ise sonraki tarhiyat bayragi olsa dahi artirim uygulanmaz (`.no`).
    3. N4: `computeTaxLossPenaltyKurus` tam sayi bolmesiyle asagi yuvarlar (`floor`: orn. 1 kurus * %75 = 0 kurus). -/
theorem m15_and_n4_vuk_m344_subsequent_sensitivity_and_floor_regressions :
    unregisteredSurchargeAppliesM344_4 {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .no,
      subsequentAssessmentSameTaxAndPeriod := .no
    } = .no ∧
    unregisteredSurchargeAppliesM344_4 {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .no,
      subsequentAssessmentSameTaxAndPeriod := .yes
    } = .yes ∧
    unregisteredSurchargeAppliesM344_4 {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .no,
      subsequentAssessmentSameTaxAndPeriod := .unknown
    } = .unknown ∧
    unregisteredSurchargeAppliesM344_4 {
      registrationRequiredByTaxLaw := .no,
      operatedOutsideTaxOfficeKnowledge := .yes,
      subsequentAssessmentSameTaxAndPeriod := .yes
    } = .no ∧
    computeTaxLossPenaltyKurus {
      category := .spontaneousLateReturnM344_3,
      unregisteredActivityM344_4 := {
        registrationRequiredByTaxLaw := .yes,
        operatedOutsideTaxOfficeKnowledge := .yes,
        subsequentAssessmentSameTaxAndPeriod := .no
      },
      lostTaxKurus := 1
    } = some 0 := by
  decide

/-- T59 (N2): 213 VUK m. 344/2: kacakcilik kaynakli vergi ziyai cezasi hem kayitli hem kayit disi
    faaliyette olagan vergi ziyai cezasinin tam 3 katidir (%300 vs %100; %450 vs %150). -/
theorem vuk_m344_smuggling_is_triple_ordinary (u : UnregisteredActivityM344_4) (amt : Nat)
    (hKnown : unregisteredSurchargeAppliesM344_4 u = .yes ∨
      unregisteredSurchargeAppliesM344_4 u = .no) :
    match computeTaxLossPenaltyRatePct ⟨.smugglingCausedM344_2, u, amt⟩,
          computeTaxLossPenaltyRatePct ⟨.ordinaryM344_1, u, amt⟩ with
    | some rSmug, some rOrd => rSmug = 3 * rOrd
    | _, _ => False := by
  rcases hKnown with h | h <;>
    simp [computeTaxLossPenaltyRatePct, basePenaltyRatePct, h]

/-- T60 (N2): 213 VUK m. 344/3: inceleme/takdire sevkten once kendiliginden gec beyanname hem kayitli
    hem kayit disi faaliyette olagan cezanin tam yarisidir (%50 vs %100; %75 vs %150). -/
theorem vuk_m344_spontaneous_is_half_ordinary (u : UnregisteredActivityM344_4) (amt : Nat)
    (hKnown : unregisteredSurchargeAppliesM344_4 u = .yes ∨
      unregisteredSurchargeAppliesM344_4 u = .no) :
    match computeTaxLossPenaltyRatePct ⟨.spontaneousLateReturnM344_3, u, amt⟩,
          computeTaxLossPenaltyRatePct ⟨.ordinaryM344_1, u, amt⟩ with
    | some rSpont, some rOrd => 2 * rSpont = rOrd
    | _, _ => False := by
  rcases hKnown with h | h <;>
    simp [computeTaxLossPenaltyRatePct, basePenaltyRatePct, h]

/-- T61 (B6 - Daraltilmis): 213 VUK m. 359/son & m. 367/son: ceza davasinin olmamasi, derdest
    kovusturma veya mahkumiyet hali es zamanli idari m. 344 vergi ziyai cezasina engel degildir. -/
theorem vuk_m359_concurrent_criminal_does_not_bar_m344_admin_penalty (taxLoss : TaxLossPenaltyInput)
    (crimState : CriminalProceedingState) (hPos : taxLoss.lostTaxKurus > 0)
    (hConcurrent : crimState = .noCriminalCase ∨ crimState = .pendingProsecution ∨ crimState = .convicted) :
    evalAdminPenaltyAllowedDespiteCriminal taxLoss crimState = Verdict.mkSat := by
  have hNe : (taxLoss.lostTaxKurus == 0) = false := beq_false_of_ne (by omega)
  rcases hConcurrent with rfl | rfl | rfl <;>
    simp [evalAdminPenaltyAllowedDespiteCriminal, hNe]

/-- T61b (B6 & N5 - AYM E. 2019/4, K. 2021/78, RG 9/3/2022, Sayi 31773): Maddi fiilin
    gerceklesmedigini/mukellefce islenmedigini tespit eden kesinlesmis ceza beraati karsisinda
    idare m. 344 cezasini dayatamaz (`.viol`); beraat gerekcesi bilinmiyorsa `.undet` doner. -/
theorem vuk_m359_acquittal_aym_2019_4_effect (taxLoss : TaxLossPenaltyInput)
    (hPos : taxLoss.lostTaxKurus > 0) :
    (evalAdminPenaltyAllowedDespiteCriminal taxLoss (.acquitted .factDeterminationNegatingAct)).status = .viol ∧
    (evalAdminPenaltyAllowedDespiteCriminal taxLoss (.acquitted .unknown)).status = .undet := by
  have hNe : (taxLoss.lostTaxKurus == 0) = false := beq_false_of_ne (by omega)
  simp [evalAdminPenaltyAllowedDespiteCriminal, hNe, Verdict.mkViol, Verdict.mkUndet]

/-- T62 (M10): 213 VUK m. 359'daki tum bes kacakcilik bendinin (7423/1 ile eklenen m. 359/d dahil)
    hapis alt siniri ust sinirindan kesin kucuktur ve m. 359/d 36-96 ay araligindadir. -/
theorem vuk_m359_brackets_ordered_and_valid (p : SmugglingClauseM359) :
    (vukM359ImprisonmentMonths p).minMonths < (vukM359ImprisonmentMonths p).maxMonths := by
  cases p <;> decide

theorem vuk_m359_d_7423_1_bracket_36_to_96_months :
    vukM359ImprisonmentMonths .m359_d_tobaccoAlcoholMonitoringTampering = ⟨36, 96⟩ := by
  decide

/-- T63: 3065 KDV m. 28: %0 oran belirlenmesi Cumhurbaskani yetkisini asar (`ultra_vires_kdv_rate`). -/
theorem kdv_m28_zero_rate_ultra_vires :
    evalPresidentialKdvRateBpsM28 0 = Verdict.mkViol "ultra_vires_kdv_rate" := by
  decide

/-- T64: 3065 KDV m. 28: %40 uzerindeki her oran Cumhurbaskani yetkisini asar (`ultra_vires_kdv_rate`). -/
theorem kdv_m28_above_40_ultra_vires (rateBps : Nat) (hGt : rateBps > 4000) :
    evalPresidentialKdvRateBpsM28 rateBps = Verdict.mkViol "ultra_vires_kdv_rate" := by
  unfold evalPresidentialKdvRateBpsM28 kdvPresidentialMinRateBps kdvPresidentialMaxRateBps
  have hFalse : decide (rateBps ≤ 4000) = false := decide_eq_false (by omega)
  simp [hFalse]

/-- T65: 3065 KDV m. 28: `%1 .. %40` araligindaki her baz puan orani Cumhurbaskani yetkisi icindedir (`.sat`). -/
theorem kdv_m28_within_1_to_40_valid (rateBps : Nat) (hLo : 100 ≤ rateBps) (hHi : rateBps ≤ 4000) :
    evalPresidentialKdvRateBpsM28 rateBps = Verdict.mkSat := by
  unfold evalPresidentialKdvRateBpsM28 kdvPresidentialMinRateBps kdvPresidentialMaxRateBps
  simp [hLo, hHi]

/-- T66 (M12): 3065 KDV m. 29/3: vergiyi doguran olayin vuku buldugu takvim yilini takip eden
    takvim yili (`taxableEventDate.year + 1`) asildiginda mucbir sebep / ozel duzenleme yoksa
    (`.no`) indirim hakki kesin `.viol` olur; mucbir sebep `.yes` veya `.unknown` iken `.undet` doner. -/
theorem kdv_m29_3_exceeded_following_calendar_year_viol_or_fm_undet (inp : VatDeductionInputM29_3)
    (hv1 : isValidSimpleDate inp.taxableEventDate = true)
    (hv2 : isValidSimpleDate inp.bookRecordingDate = true)
    (h1970a : 1970 ≤ inp.taxableEventDate.year)
    (h1970b : 1970 ≤ inp.bookRecordingDate.year)
    (hMoLo : 1 ≤ inp.deductionPeriodMonth)
    (hMoHi : inp.deductionPeriodMonth ≤ 12)
    (hOrd : dateLe inp.taxableEventDate inp.bookRecordingDate = true)
    (h1986 : dateLe ⟨1986, 6, 20⟩ inp.taxableEventDate = true)
    (hExceed : inp.deductionPeriodYear > inp.taxableEventDate.year + 1) :
    (inp.forceMajeureOrSpecialExtension = .no →
      (evalVatDeductionM29_3 inp).status = .viol) ∧
    ((inp.forceMajeureOrSpecialExtension = .yes ∨ inp.forceMajeureOrSpecialExtension = .unknown) →
      (evalVatDeductionM29_3 inp).status = .undet) := by
  have h1970d : 1970 ≤ inp.deductionPeriodYear := by omega
  have hEvLt : inp.taxableEventDate.year < inp.deductionPeriodYear := by omega
  have hLim : inp.deductionPeriodYear > vatM29_3LimitYear inp.taxableEventDate := by
    unfold vatM29_3LimitYear; split <;> omega
  constructor
  · intro hNoFm
    unfold evalVatDeductionM29_3
    simp [hv1, hv2, h1970a, h1970b, h1970d, hMoLo, hMoHi, hOrd, hEvLt, h1986, hLim, hNoFm, Verdict.mkViol]
  · intro hFm
    rcases hFm with hYes | hUnk
    · unfold evalVatDeductionM29_3
      simp [hv1, hv2, h1970a, h1970b, h1970d, hMoLo, hMoHi, hOrd, hEvLt, h1986, hLim, hYes, Verdict.mkUndet]
    · unfold evalVatDeductionM29_3
      simp [hv1, hv2, h1970a, h1970b, h1970d, hMoLo, hMoHi, hOrd, hEvLt, h1986, hLim, hUnk, Verdict.mkUndet]

/-- T67 (M12 Regresyon): 3065 KDV m. 29/3 (7440/16 surekli akis ithali dahil) tum sinir vakalari:
    1. Takip eden takvim yili icinde kanuni deftere kayit ve ayni donem indirimi -> `.sat`.
    2. Takip eden takvim yili asimi (mucbir sebep `.no`) -> `.viol`; mucbir sebep `.yes`/`.unknown` -> `.undet`.
    3. Kayit donemi uyumsuzlugu (surekli akis disi) -> `.viol`.
    4. 7440/16 surekli akis ithali: beyanname suresi sonuna kadar odenen KDV ithalat doneminde -> `.sat`;
       odenmeyen -> `.viol`.
    5. 1970 oncesi / gecersiz ay / ters tarih -> `.undet`. -/
theorem m12_kdv_m29_3_vat_deduction_regressions :
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 3, 15⟩,
      bookRecordingDate := ⟨2025, 11, 10⟩,
      deductionPeriodYear := 2025,
      deductionPeriodMonth := 11,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .sat ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 3, 15⟩,
      bookRecordingDate := ⟨2026, 1, 10⟩,
      deductionPeriodYear := 2026,
      deductionPeriodMonth := 1,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .viol ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 3, 15⟩,
      bookRecordingDate := ⟨2026, 1, 10⟩,
      deductionPeriodYear := 2026,
      deductionPeriodMonth := 1,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .yes
    }).status = .undet ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 3, 15⟩,
      bookRecordingDate := ⟨2024, 6, 10⟩,
      deductionPeriodYear := 2024,
      deductionPeriodMonth := 4,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .viol ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2025, 12, 20⟩,
      bookRecordingDate := ⟨2026, 1, 20⟩,
      deductionPeriodYear := 2025,
      deductionPeriodMonth := 12,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .yes,
      continuousFlowVatPaidByReturnDueDate := .yes,
      forceMajeureOrSpecialExtension := .no
    }).status = .sat ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2025, 12, 20⟩,
      bookRecordingDate := ⟨2026, 1, 20⟩,
      deductionPeriodYear := 2025,
      deductionPeriodMonth := 12,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .yes,
      continuousFlowVatPaidByReturnDueDate := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .viol ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨1969, 12, 1⟩,
      bookRecordingDate := ⟨1970, 1, 10⟩,
      deductionPeriodYear := 1970,
      deductionPeriodMonth := 1,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .undet ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 6, 10⟩,
      bookRecordingDate := ⟨2024, 5, 1⟩,
      deductionPeriodYear := 2024,
      deductionPeriodMonth := 6,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .undet ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 5, 5⟩,
      bookRecordingDate := ⟨2024, 5, 12⟩,
      deductionPeriodYear := 2024,
      deductionPeriodMonth := 5,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .yes,
      continuousFlowVatPaidByReturnDueDate := .no,
      forceMajeureOrSpecialExtension := .no
    }).status = .viol ∧
    (evalVatDeductionM29_3 {
      taxableEventDate := ⟨2024, 5, 5⟩,
      bookRecordingDate := ⟨2024, 5, 12⟩,
      deductionPeriodYear := 2024,
      deductionPeriodMonth := 5,
      documentRecordedInStatutoryBooks := .yes,
      continuousFlowImportSpecialRule := .yes,
      continuousFlowVatPaidByReturnDueDate := .unknown,
      forceMajeureOrSpecialExtension := .no
    }).status = .undet := by
  decide

/-! ### 14. Derleme-zamani `example` regresyon ve pozitif ikiz kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC32): TTK m. 421/1 nisabini dusurmeye calisan esas sozlesme ve %30 katilim
    hem `charterClauseValidity` hem `resolutionQuorumValidity` uzerinde `.viol` uretir. -/
example :
    (evalGeneralAssemblyQuorum witnessTtkM421LoweredQuorum).charterClauseValidity.status = .viol ∧
    (evalGeneralAssemblyQuorum witnessTtkM421LoweredQuorum).resolutionQuorumValidity.status = .viol := by
  decide

/-- Pozitif ikiz (NC33): 2020 yili vergisi icin 2026-01-05 tarihli tarhiyat her iki okumada da
    zamanasimi nedeniyle `.viol` uretir. -/
example :
    (evalTaxAssessmentPrescriptionM114 r_dominant witnessVukM114PrescribedAssessment).status = .viol ∧
    (evalTaxAssessmentPrescriptionM114 r_strictValidity witnessVukM114PrescribedAssessment).status = .viol := by
  decide

/-- Defter saklama (TTK m. 82 vs VUK m. 253): 2020 defteri 2026-06-15 tarihinde VUK'tan cikmis ama TTK'da hala yasaktir. -/
example :
    evalVukDestructionM253 ⟨2020, ⟨2026, 6, 15⟩⟩ = Verdict.mkSat ∧
    (evalTtkDestructionM82 ⟨2020, ⟨2026, 6, 15⟩⟩).status = .viol ∧
    (evalCombinedBookDestruction ⟨2020, ⟨2026, 6, 15⟩⟩).status = .viol := by
  decide

/-- TTK m. 82/7 (7417/55) zayi belgesi: 2020 defteri icin 2026-05-30 ziya (10 yil icinde),
    2026-06-01 ogrenme + 30 gun = 2026-07-01 (Carsamba, is gunu); 07-01 `.sat`, 07-02 `.viol`,
    2010 defteri icin 2026-05-30 ziya (10 yil disinda) `.viol`. -/
example :
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2020,
      lossDate := ⟨2026, 5, 30⟩,
      learningDate := ⟨2026, 6, 1⟩,
      applicationDate := ⟨2026, 7, 1⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .no
    }).status = .sat ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2020,
      lossDate := ⟨2026, 5, 30⟩,
      learningDate := ⟨2026, 6, 1⟩,
      applicationDate := ⟨2026, 7, 2⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .no
    }).status = .viol ∧
    (evalZayiCertificateM82_7 {
      bookRecordYear := 2010,
      lossDate := ⟨2026, 5, 30⟩,
      learningDate := ⟨2026, 6, 1⟩,
      applicationDate := ⟨2026, 7, 1⟩,
      disasterVerified := .yes,
      merchantFaultless := .yes,
      subjectTo7440M10_22EarthquakeSpecialRule := .no
    }).status = .viol := by
  decide

/-- TTK m. 421/5 paylari borsada islem goren sirket istisnasi: ilk toplantida %30 hazir,
    20 olumlu oy (SPKn m. 23 disi islem -> `.sat`). -/
example :
    (evalGeneralAssemblyQuorum {
      category := .listedCarveOutM421_5,
      round := .firstMeeting,
      totalCapital := 100,
      presentCapital := 30,
      presentVotes := 30,
      yesVotes := 20,
      quorumPreservedThroughout := .yes,
      sharesTradedOnExchange := .yes,
      isSpknM23SignificantTransaction := .no
    }).resolutionQuorumValidity.status = .sat := by
  decide

/-- TTK m. 445 iptal (3 ay dolmus -> `.viol`) vs TTK m. 447 butlan (5 yil sonra dahi -> `.sat`). -/
example :
    (evalAnnulmentClaimM445_446 {
      resolutionDate := ⟨2025, 3, 10⟩,
      filingDate := ⟨2025, 6, 12⟩,
      standing := .presentNegativeDissentInMinutes,
      contraryToLawOrArticlesOrGoodFaith := .yes
    }).status = .viol ∧
    (evalNullityClaimM447 {
      resolutionDate := ⟨2021, 3, 10⟩,
      claimDate := ⟨2026, 6, 12⟩,
      permanentDeprivationOfAttendanceRightM447_1_a := .yes
    }).status = .sat := by
  decide

/-- TTK m. 1186 deniz tasiyani: 1 koli 400 kg -> agirlik tavani 800.00 SDR > koli tavani 666.67 SDR;
    1 koli 100 kg -> koli tavani 666.67 SDR > agirlik tavani 200.00 SDR. -/
example :
    statutoryCargoCapSdrCents 1 400 = 80000 ∧
    statutoryCargoCapSdrCents 1 100 = 66667 := by
  decide

/-- VUK m. 344 (7524/9): kayitli ve kayit disi tum ceza yuzdeleri (100/150, 300/450, 100/150, 50/75). -/
example :
    let reg : UnregisteredActivityM344_4 := {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .no,
      subsequentAssessmentSameTaxAndPeriod := .no
    }
    let unreg : UnregisteredActivityM344_4 := {
      registrationRequiredByTaxLaw := .yes,
      operatedOutsideTaxOfficeKnowledge := .yes,
      subsequentAssessmentSameTaxAndPeriod := .yes
    }
    computeTaxLossPenaltyRatePct ⟨.ordinaryM344_1, reg, 0⟩ = some 100 ∧
    computeTaxLossPenaltyRatePct ⟨.ordinaryM344_1, unreg, 0⟩ = some 150 ∧
    computeTaxLossPenaltyRatePct ⟨.smugglingCausedM344_2, reg, 0⟩ = some 300 ∧
    computeTaxLossPenaltyRatePct ⟨.smugglingCausedM344_2, unreg, 0⟩ = some 450 ∧
    computeTaxLossPenaltyRatePct ⟨.smugglingAccompliceM344_2, reg, 0⟩ = some 100 ∧
    computeTaxLossPenaltyRatePct ⟨.smugglingAccompliceM344_2, unreg, 0⟩ = some 150 ∧
    computeTaxLossPenaltyRatePct ⟨.spontaneousLateReturnM344_3, reg, 0⟩ = some 50 ∧
    computeTaxLossPenaltyRatePct ⟨.spontaneousLateReturnM344_3, unreg, 0⟩ = some 75 := by
  decide

/-- VUK m. 114/2 takdir komisyonu takvim yili (366 gun artik yil) durma tavani: 2020 vergisi,
    2024-01-15 sevk / 2025-12-01 karar tevdii (artik 2024 Subat 29'u icerdiginden 366 gun durma)
    ile 2027-01-01 (Yilbasi -> 2027-01-04 Pazartesi); 2027-01-04 `.sat`, 2027-01-05 `.viol`. -/
example :
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2024, 1, 15⟩ ⟨2025, 12, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2027, 1, 4⟩
    }).status = .sat ∧
    (evalTaxAssessmentPrescriptionM114 r_dominant {
      taxableEventYear := 2020,
      conditionalExemptionBreachYear := .noneApplicable,
      tollingPeriod := .referred ⟨2024, 1, 15⟩ ⟨2025, 12, 1⟩,
      forceMajeurePeriod := .noForceMajeure,
      assessmentNotificationDate := ⟨2027, 1, 5⟩
    }).status = .viol := by
  decide

/-- 3065 KDV m. 28 (baz puan): %1, %10, %18,5, %40 `.sat`; %0,99 ve %40,01 `.viol` (`ultra_vires_kdv_rate`). -/
example :
    evalPresidentialKdvRateBpsM28 100 = Verdict.mkSat ∧
    evalPresidentialKdvRateBpsM28 1000 = Verdict.mkSat ∧
    evalPresidentialKdvRateBpsM28 1850 = Verdict.mkSat ∧
    evalPresidentialKdvRateBpsM28 4000 = Verdict.mkSat ∧
    evalPresidentialKdvRateBpsM28 99 = Verdict.mkViol "ultra_vires_kdv_rate" ∧
    evalPresidentialKdvRateBpsM28 4001 = Verdict.mkViol "ultra_vires_kdv_rate" := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalHolidayGuardedDeadline ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .sat ∧
    (evalHolidayGuardedDeadline ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .undet ∧
    (evalHolidayGuardedDeadline ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .viol ∧
    (evalHolidayGuardedDeadline ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp" "cov").status = .undet := by
  decide

end TrLaw.Reasoning.CommercialCorporateTaxDefeasible

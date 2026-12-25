/-
  TrLaw/Reasoning/ConsumerLeasePrescriptionIpDefeasible.lean
  Turk ozel hukukunda dort yuksek etkili alt sistemin parametrik ve def'i/istisna duyarli
  dogrulama modeli (Lean 4, sifir acik kanit, yalniz standart cekirdek aksiyomlari, 0 Mathlib):

    1. Tuketici Mesafeli Sozlesmeleri ve Ayip Rejimi
       (6502 TKHK m. 8, 10, 11, 12, 48, 58; 7392/7; Mesafeli Sozlesmeler Yonetmeligi
        m. 9, 10, 15; 24/5/2025 RG ile 1 Ocak 2026 tarihinde yururlukten kaldirilan m. 15/1-i dahil)
    2. Konut ve Catili Isyeri Kira Artisi Ust Siniri
       (6098 TBK m. 344/1-4 ve m. 138; tum oranlar tam baz puan, kayan nokta yok)
    3. Borclar Hukukunda Zamanasimi, Durma, Kesilme, Def'i ve Muteselsil Borcluluk
       (6098 TBK m. 72, 146, 147, 153, 154, 156, 157, 161, 162, 164, 166)
    4. Fikir ve Sanat Eserleri Koruma Suresi ve Kanuni Istisnalar
       (5846 FSEK m. 26, 27, 31, 35, 38)

  Tasarim ilkeleri:
    - Tum tarihli sure hesaplarinda takvim gecerliligi (`year ≥ 1` ve `isValidCalendarDate`),
      kronolojik sira, 2429 sayili Kanun tatil uzamasi (`Tatiller2429.nextBusinessDay`) ve
      2020-2035 Diyanet takvim kapsami denetimi (`nextBusinessDayCalendarStatus == .verified2020_2035`)
      uygulanir.
    - Acik doku (open texture) degerlendirmeleri (TKHK m. 8/1-2 objektif ozellikler, TKHK m. 10/1 c. 3
      nitelikle bagdasmama, TBK m. 344/2-3 hakkaniyet ve emsal kira, TBK m. 344/4-m. 138 asiri ifa
      guclugu ve kur degisimi, FSEK m. 35 maksadin hakli gosterecegi nispet ve mustakil eser,
      FSEK m. 38 uc adim testi) `.unknown` kaldiginda `.undet` olarak korunur.
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict
import TrLaw.RuleGroupAudit

namespace TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-! ### 1. Ortak takvim, sure ve baz puan yardimcilari -/

/-- Miladi takvim tarihi gecerliligi (`year ≥ 1` ve `TextReader.isValidCalendarDate`). -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  d.year ≥ 1 && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- `toEpochDay` tabanli tarih karsilastirmalari icin 1970 ve sonrasi gecerli takvim tarihi. -/
def isValidEpochDate (d : SimpleDate) : Bool :=
  d.year ≥ 1970 && isValidSimpleDate d

/-- TBK m. 92/1-3 uyarinca `months` takvim ayi ekleme
    (son ayda karsilik gelen gun yoksa ayin son gunu). -/
def addCalendarMonths (d : SimpleDate) (months : Nat) : SimpleDate :=
  let totalMonths := (d.month - 1) + months
  let ny := d.year + totalMonths / 12
  let nm := (totalMonths % 12) + 1
  let md := daysInMonth ny nm
  ⟨ny, nm, Nat.min d.day md⟩

/-- TBK m. 92/1-3 uyarinca `yrs` takvim yili ekleme
    (29 Subat -> artik olmayan yilda 28 Subat). -/
def addCalendarYears (d : SimpleDate) (yrs : Nat) : SimpleDate :=
  let ny := d.year + yrs
  let md := daysInMonth ny d.month
  ⟨ny, d.month, Nat.min d.day md⟩

/-- Bir takvim yili ekleme kisaltmasi (`TKHK m. 48/4` 1 yillik uzama siniri icin). -/
def addOneCalendarYear (d : SimpleDate) : SimpleDate :=
  addCalendarYears d 1

/-- Ay atlamali hizli gun ekleme cekirdegi (yapisal ozyineleme ile `decide` uyumlu). -/
private def addDaysFastGo : Nat → SimpleDate → Nat → SimpleDate
  | 0, d, _ => d
  | fuel + 1, d, days =>
      if days == 0 then
        d
      else
        let remInMonth := daysInMonth d.year d.month - d.day
        if days ≤ remInMonth then
          { d with day := d.day + days }
        else
          let nextMonthStart : SimpleDate :=
            if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
            else ⟨d.year + 1, 1, 1⟩
          addDaysFastGo fuel nextMonthStart (days - (remInMonth + 1))

/-- Bir gecerli takvim tarihine `days` takvim gunu ekler (ay atlamali hizli surum; cok yilli
    TBK m. 153 durma donemlerinde dahi ozyineleme derinligini dusuk tutar). -/
def addDaysFast (d : SimpleDate) (days : Nat) : SimpleDate :=
  addDaysFastGo (days / 28 + 2) d days

/-- Iki tarihten erken olani (`d2 ≤ d1` ise kesinlikle `d2` doner). -/
def dateMin (d1 d2 : SimpleDate) : SimpleDate :=
  if dateLt d1 d2 then d1 else d2

/-- Iki tarihten gec olani (`d1 ≤ d2` ise kesinlikle `d2` doner). -/
def dateMax (d1 d2 : SimpleDate) : SimpleDate :=
  if dateLe d1 d2 then d2 else d1

/-- Cumartesi okumasi: TBK m. 93 "kanunlarda tatil olarak kabul edilen gun"den soz eder; 2429
    sayili Kanun m. 3/A ise hafta tatilini Pazar olarak belirler ve tatili Cumartesi gunu en
    gec saat 13.00'ten itibaren baslatir. Burada kullanilan ortak takvim Cumartesiyi ozel hukuk
    sureleri icin de tatil sayar (son gunu Pazartesiye tasir). Cumartesinin tasimadigi okumada
    ayni sure bir veya iki gun once biter; bu okuma hesaplanmaz, sonuc Cumartesiye denk
    geldiginde ayrica degerlendirilmelidir.

    TBK m. 93 tatil uzamasi ve 2020-2035 dini tatil takvimi kapsam denetimli sure degerlendiricisi:
    - `actionDate ≤ nextBusinessDay rawDeadline` ise sure kesinlikle korunmustur (`.sat`).
    - Asildiginda `nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035` ise
      kesin `.viol expiredCode` doner; kapsam disinda sahte `.viol` yerine `.undet` doner. -/
def evalDeadlineBound (actionDate rawDeadline : SimpleDate)
    (expiredCode outOfCoverageCode : String) : Verdict :=
  if dateLe actionDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe actionDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact outOfCoverageCode)

/-! ### 2. Parametrik yorum uzayi (`2^3 = 8` okuma) -/

/-- Turk ozel hukuku alt sistemlerinde 3 ortogonal doktrin koordinati (`2^3 = 8` okuma). -/
structure PrivateLawReading where
  /-- TBK m. 162, 164 doktrin ayrimi: muteselsil borclulardan birinin ileri surdugu
      zamanasimi def'i diger muteselsil borclulari da koruyan ortak def'i sayilir mi (`true`),
      yoksa yalniz ileri suren borcluya ozgu kisisel def'i olarak mi kalir (`false`, baskin gorus)?
      (Ayni koordinat hem `evalJointDebtorCoShieldM164` hem `evalJointDebtorOmittedDefenseLiabilityM164_2`
      icinde tutarli bicimde uygulanir.) -/
  jointDebtorPrescriptionIsCommonDefense : Bool
  /-- TBK m. 72/1 c. 2 doktrin ayrimi: haksiz fiilin ayni zamanda suc olusturmasi halinde
      daha uzun ceza zamanasimi, sucun dogrudan faili olmayan kusursuz/baskasinin fiilinden
      sorumlu (orn. adam calistiran / isleten) kisilere de sirayet eder mi (`true`, Yargitay
      baskin gorusu) yoksa yalniz dogrudan faile mi uygulanir (`false`)? -/
  tortCriminalExtendsToVicariousDebtor   : Bool
  /-- 5846 FSEK m. 38/1-2 doktrin ayrimi: kar amaci gutmeyen sahsen kullanim amaciyla
      ucuncu kisiye (orn. kopyalama merkezi) sinirli cogaltma yaptirilmasi caiz mi (`true`),
      yoksa ucuncu kisi eliyle cogaltma yasak mi (`false`, siki okuma)? -/
  fsekM38ThirdPartyPersonalCopyAllowed   : Bool
  deriving DecidableEq, Repr

/-- Ana akim / Yargitay uyumlu okuma: zamanasimi kisisel def'i, ceza zamanasimi kusursuz
    sorumluya da uygulanir, ucuncu kisi eliyle kisisel cogaltma siki sinirli. -/
def r_mainstream : PrivateLawReading := ⟨false, true, false⟩

/-- Muteselsil borclulukta zamanasimini ortak def'i sayan azinlik doktrin okumasi. -/
def r_coDebtorCommonDefense : PrivateLawReading := ⟨true, true, false⟩

/-- TBK m. 72/1 c. 2 ceza zamanasimini yalniz dogrudan faile ozguleyen siki okuma. -/
def r_strictCriminalPerpetratorOnly : PrivateLawReading := ⟨false, false, false⟩

/-- FSEK m. 38 kisisel kullanimda ucuncu kisi araciligiyla sinirli cogaltmaya izin veren okuma. -/
def r_broadPersonalCopy : PrivateLawReading := ⟨false, true, true⟩

/-- Tum 8 okumanin deterministik listesi. -/
def allPrivateLawReadings : List PrivateLawReading :=
  [false, true].flatMap fun j =>
    [false, true].flatMap fun t =>
      [false, true].map fun f =>
        ⟨j, t, f⟩

/-! ### 3. Alt Sistem 1: Tuketici Mesafeli Sozlesmeleri ve Ayip Rejimi (6502 TKHK m. 8, 10, 11, 12, 48, 58) -/

/-- 6502 TKHK m. 8/3 kapsaminda montaj durumu. -/
inductive AssemblyStatusM8_3 where
  /-- Montaj gerektirmeyen mal. -/
  | noAssemblyRequired
  /-- Montaj satici tarafindan veya sorumlulugu altinda gerceklestirildi (`properlyAssembled`). -/
  | sellerResponsibleAssembly (properlyAssembled : TriBool)
  /-- Montaj tuketici tarafindan yapildi (`instructionFaultCausedDefect`: talimattaki yanlislik
      veya eksiklik nedeniyle montajin hatali yapilip yapilmadigi). -/
  | consumerAssembly (instructionFaultCausedDefect : TriBool)
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 8/1-3 ayipli mal ve sozlesmeye aykiri ifa degerlendirme girdisi. -/
structure DefectiveGoodInputM8 where
  /-- m. 8/1: taraflarca kararlastirilan ornek veya modele uygun mu? -/
  matchesAgreedSampleOrModel     : TriBool := .yes
  /-- m. 8/1-2: objektif olarak sahip olmasi gereken veya ambalaj/etiket/kilavuz/reklamda
      bildirilen nitelikleri tasiyor mu (acik doku)? -/
  hasObjectiveAndStatedQualities : TriBool := .unknown
  /-- m. 8/3 c. 1: sozlesmede kararlastirilan sure icinde teslim edildi mi? -/
  deliveredWithinAgreedPeriod    : TriBool := .yes
  /-- m. 8/3 c. 1-2: montaj durumu (satici montaji veya tuketici montajinda talimat hatasi). -/
  assemblyStatus                 : AssemblyStatusM8_3 := .noAssemblyRequired
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 8/1-3 bagimsiz ayipli mal / sozlesmeye aykiri ifa degerlendiricisi:
    - `.sat`: ifa m. 8/1-3 bakimindan sozlesmeye uygundur (ayip yoktur).
    - `.viol`: ornek/model uyumsuzlugu, objektif/bildirilen nitelik eksikligi, gec teslim,
      hatali satici montaji veya talimat hatasina bagli tuketici montaj hatasi nedeniyle
      mal ayipli veya ifa sozlesmeye aykiridir.
    - `.undet`: ihlal tespit edilmediginde olgu eksikligi veya acik doku korunur. -/
def evalDefectiveGoodM8 (inp : DefectiveGoodInputM8) : Verdict :=
  let vSample : Verdict :=
    match inp.matchesAgreedSampleOrModel with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tkhk6502_m8_1_sample_or_model_mismatch"
    | .unknown => Verdict.mkUndet (.missingFact "tkhk6502_m8_1_sample_conformance_unknown")
  let vObjective : Verdict :=
    match inp.hasObjectiveAndStatedQualities with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tkhk6502_m8_1_2_missing_objective_or_stated_qualities"
    | .unknown =>
        Verdict.mkUndet (.openTexture (.custom "tkhk6502_m8_1_2_objektif_ozellikler_makul_beklenti"))
  let vDelivery : Verdict :=
    match inp.deliveredWithinAgreedPeriod with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tkhk6502_m8_3_late_delivery_nonconforming"
    | .unknown => Verdict.mkUndet (.missingFact "tkhk6502_m8_3_delivery_timeliness_unknown")
  let vAssembly : Verdict :=
    match inp.assemblyStatus with
    | .noAssemblyRequired =>
        Verdict.mkSat
    | .sellerResponsibleAssembly .yes =>
        Verdict.mkSat
    | .sellerResponsibleAssembly .no =>
        Verdict.mkViol "tkhk6502_m8_3_defective_seller_assembly"
    | .sellerResponsibleAssembly .unknown =>
        Verdict.mkUndet (.missingFact "tkhk6502_m8_3_seller_assembly_unknown")
    | .consumerAssembly .no =>
        Verdict.mkSat
    | .consumerAssembly .yes =>
        Verdict.mkViol "tkhk6502_m8_3_faulty_assembly_instructions"
    | .consumerAssembly .unknown =>
        Verdict.mkUndet (.missingFact "tkhk6502_m8_3_assembly_instruction_fault_unknown")
  Verdict.andAll [vSample, vObjective, vDelivery, vAssembly]

/-- 6502 TKHK m. 48/3 (7392/7 degisikligi) mesafeli sozlesmede teslim suresi girdisi. -/
structure DistanceDeliveryInput where
  /-- Mal satisi mi (`true`) yoksa hizmet ifasi mi (`false`)? -/
  isGoodsContract              : Bool := true
  /-- 7392/7 istisnasi: tuketicinin istekleri veya kisisel ihtiyaclari dogrultusunda hazirlanan mal mi? -/
  isCustomMadeForConsumerNeeds : Bool := false
  /-- Mal ve hizmetin birlikte sunuldugu karma sozlesme mi? -/
  isMixedContract              : Bool := false
  /-- Satici veya saglayici tarafindan taahhut edilen teslim/ifa suresi (gun, varsa).
      Standart mal satisinda 30 gunden kisa taahhut baglayicidir (`min 30 promised`);
      30 gunden uzun taahhut 30 gunluk kanuni tavani asamaz. -/
  promisedDeliveryDays         : Option Nat := none
  /-- Siparisin saticiya ulastigi tarih. -/
  orderReceiptDate             : SimpleDate
  /-- Fiili teslim/ifa tarihi. -/
  deliveryDate                 : SimpleDate
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 48/3 teslim suresi degerlendiricisi:
    - Standart mal satisinda siparisin ulastigi tarihten itibaren hem taahhut edilen sureye
      hem her halde 30 gunluk kanuni ust sinira (`min 30 promised`, tatil uzamasiyla) uyulmalidir.
    - Hizmet ifasinda veya kisisel ihtiyaca gore hazirlanan malda 30 gunluk tavan uygulanmaz.
      Sure taahhut edilmemisse 48/3 bir son gun vermez; edim TBK m. 90 uyarinca hemen
      muaccel olabileceginden sonuc `.undet` kalir.
    - Karma sozlesmede 30 gun tavaninin sonucu degistirebildigi durumlar `.undet` kalir. -/
def evalDistanceDeliveryM48_3 (inp : DistanceDeliveryInput) : Verdict :=
  if !(isValidEpochDate inp.orderReceiptDate && isValidEpochDate inp.deliveryDate) then
    Verdict.mkUndet (.missingFact "tkhk6502_m48_3_invalid_calendar_date")
  else if !dateLe inp.orderReceiptDate inp.deliveryDate then
    Verdict.mkUndet (.missingFact "tkhk6502_m48_3_delivery_before_order")
  else
    let promised : Nat → Verdict := fun p =>
      evalDeadlineBound inp.deliveryDate (addDays inp.orderReceiptDate p)
        "tkhk6502_m48_3_promised_delivery_period_exceeded"
        "tkhk6502_m48_3_calendar_out_of_coverage"
    if inp.isMixedContract && !inp.isCustomMadeForConsumerNeeds then
      let within30 := dateLe inp.deliveryDate (nextBusinessDay (addDays inp.orderReceiptDate 30))
      match inp.promisedDeliveryDays with
      | none =>
          if within30 then Verdict.mkUndet (.missingFact "tkhk6502_m48_3_no_period_tbk90")
          else Verdict.mkUndet (.openTexture (.custom "tkhk6502_m48_3_karma_sozlesme_30_gun"))
      | some p =>
          if p ≤ 30 then promised p
          else if within30 then promised p
          else Verdict.mkUndet (.openTexture (.custom "tkhk6502_m48_3_karma_sozlesme_30_gun"))
    else if !inp.isGoodsContract || inp.isCustomMadeForConsumerNeeds then
      match inp.promisedDeliveryDays with
      | none => Verdict.mkUndet (.missingFact "tkhk6502_m48_3_no_period_tbk90")
      | some p => promised p
    else
      let v30 :=
        evalDeadlineBound inp.deliveryDate (addDays inp.orderReceiptDate 30)
          "tkhk6502_m48_3_delivery_exceeded_30_days"
          "tkhk6502_m48_3_calendar_out_of_coverage"
      match inp.promisedDeliveryDays with
      | none => v30
      | some p =>
          if p < 30 then
            Verdict.and v30 (promised p)
          else
            v30

/-- Mesafeli sozlesme turu (cayma suresinin baslangic tarihini belirler, Yonetmelik m. 9/2-3). -/
inductive DistanceContractKind where
  /-- m. 9/2: Hizmet ifasi, sozlesmenin kuruldugu gun baslar. -/
  | service
  /-- m. 9/2: Tek mal teslimi, tuketicinin veya belirledigi ucuncu kisinin mali teslim aldigi gun. -/
  | singleGood
  /-- m. 9/3-a: Tek siparis konusu olup ayri ayri teslim edilen mallar, son malin teslim edildigi gun. -/
  | multiItemSingleOrder
  /-- m. 9/3-b: Birden fazla parcadan olusan mallar, son parcanin teslim edildigi gun. -/
  | multiPartLastPartDelivery
  /-- m. 9/3-c: Belirli sure boyunca malin duzenli tesliminin yapildigi sozlesmeler, ilk malin teslim gunu. -/
  | periodicRegularFirstDelivery
  deriving DecidableEq, Repr

/-- Mesafeli Sozlesmeler Yonetmeligi m. 15/1 cayma hakki istisnalari.
    Not: Yonetmelik m. 15/1-i (cep telefonu, akilli saat, tablet ve bilgisayarlara iliskin
    istisna) 24/5/2025 tarihli Resmi Gazete'de yayimlanan degisiklikle 1 Ocak 2026 tarihinden
    gecerli olmak uzere yururlukten kaldirilmistir; bu urunler kanuni istisna kapsaminda degildir. -/
inductive WithdrawalExemptionM15 where
  | none
  /-- m. 15/1-a: Fiyati finansal piyasalardaki dalgalanmalara bagli olarak degisen mal/hizmetler. -/
  | financialMarketFluctuation
  /-- m. 15/1-b: Tuketicinin istekleri veya kisisel ihtiyaclari dogrultusunda hazirlanan mallar. -/
  | customMadeGoods
  /-- m. 15/1-c: Cabuk bozulabilen veya son kullanma tarihi gecebilecek mallar. -/
  | perishableGoods
  /-- m. 15/1-ç: Tesliminden sonra koruyucu unsurlari acilmis, iadesi saglik ve hijyen acisindan uygun olmayan mallar. -/
  | unsealedHygieneGoods
  /-- m. 15/1-d: Tesliminden sonra baska urunlerle karisan ve dogasi geregi ayrilmasi mumkun olmayan mallar. -/
  | inseparablyMixedAfterDelivery
  /-- m. 15/1-e: Tesliminden sonra ambalaj, bant, muhur, paket gibi koruyucu unsurlari acilmis
      maddi ortamdaki kitap, dijital icerik ve bilgisayar sarf malzemeleri. -/
  | unsealedBooksDigitalMediaOrComputerConsumables
  /-- m. 15/1-f: Abonelik sozlesmesi kapsaminda saglananlar disinda gazete ve dergi gibi sureli yayinlar. -/
  | nonSubscriptionPeriodicalsNewspapersOrMagazines
  /-- m. 15/1-g: Belirli bir tarihte veya donemde yapilmasi gereken konaklama, esya tasima,
      araba kiralama, yiyecek-icecek tedariki ve eglence/dinlenme amacli bos zaman degerlendirilmesi. -/
  | fixedDateAccommodationTransportCateringOrLeisure
  /-- m. 15/1-ğ: Elektronik ortamda aninda ifa edilen hizmetler veya tuketiciye
      aninda teslim edilen gayrimaddi mallar. -/
  | instantDigitalContentOrIntangibleGoods
  /-- m. 15/1-h: Cayma hakki suresi sona ermeden once tuketicinin onayi ile ifasina baslanan hizmetler. -/
  | serviceStartedWithConsumerPriorApproval
  /-- m. 15/1-ı: 2918 sayili Kanuna gore tescili zorunlu tasinirlar ile kayit veya tescil
      zorunlulugu bulunan insansiz hava araclari. (ı, j, k bentleri RG 23.08.2022 degisikligiyle
      eklendi. Gecici m. 1 (RG 04.11.2023, RG 10.08.2024 ile degisik) uyarinca bu uc bent
      01.01.2026 oncesinde uygulanmaz; bkz. `exemptionApplies`.) -/
  | registrableVehicleOrDrone
  /-- m. 15/1-j: canli muzayede seklinde acik artirmayla kurulan sozlesmeler. -/
  | liveAuction
  /-- m. 15/1-k: kurulum veya montaji satici ya da yetkili servisce yapilacagi belirtilen ve
      kurulumu yapilmis mallar. -/
  | installedGoods
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 48/4 & Mesafeli Sozlesmeler Yonetmeligi m. 9, 10, 15 cayma hakki girdisi. -/
structure DistanceWithdrawalInput where
  contractKind                                 : DistanceContractKind := .singleGood
  exemption                                    : WithdrawalExemptionM15 := .none
  /-- Yonetmelik m. 15/1 giris ("taraflarca aksi kararlastirilmadikca"): taraflar m. 15/1
      kapsamindaki bir istisnaya ragmen cayma hakkini acikca tanidiysa `true`. -/
  partiesAgreedToAllowWithdrawalDespiteExemption : Bool := false
  /-- Sozlesmenin kuruldugu tarih. -/
  contractDate                                 : SimpleDate
  /-- Tek mal tesliminde teslim tarihi (`m. 9/2`). -/
  deliveryDate                                 : Option SimpleDate := none
  /-- Tek sipariste ayri ayri teslim edilen mallarda son malin teslim tarihi (`m. 9/3-a`). -/
  lastItemDeliveryDate                         : Option SimpleDate := none
  /-- Birden fazla parcadan olusan mallarda son parcanin teslim tarihi (`m. 9/3-b`). -/
  lastPartDeliveryDate                         : Option SimpleDate := none
  /-- Duzenli teslimli sozlesmelerde ilk malin teslim tarihi (`m. 9/3-c`). -/
  firstPeriodicDeliveryDate                    : Option SimpleDate := none
  /-- Cayma hakkinin kullanildigi (bildirimin yoneltildigi) tarih. -/
  withdrawalDate                               : SimpleDate
  /-- m. 48/4 c. 4 & Yonetmelik m. 10/1: cayma hakki konusunda usulune uygun on bilgilendirme yapildi mi? -/
  withdrawalNoticeGiven                        : TriBool := .yes
  /-- m. 48/4 c. 5 & Yonetmelik m. 10/2: eksik bilgilendirme 1 yillik sure icinde sonradan
      giderildiyse giderim tarihi (14 gunluk sure giderim tarihinden itibaren isler). -/
  curedNoticeDate                              : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- Istisnanin sozlesme tarihinde uygulanip uygulanmadigi. m. 15/1-(ı), (j), (k) bentleri
    Gecici m. 1 uyarinca 01.01.2026 tarihine kadar uygulanmaz. -/
def WithdrawalExemptionM15.appliesOn (e : WithdrawalExemptionM15) (contractDate : SimpleDate) : Bool :=
  match e with
  | .none => false
  | .registrableVehicleOrDrone | .liveAuction | .installedGoods => dateLe ⟨2026, 1, 1⟩ contractDate
  | _ => true

/-- Sozlesme turune gore 14 gunluk cayma suresinin baslangic tarihini secer (Yonetmelik m. 9/2-3). -/
def withdrawalClockStart (inp : DistanceWithdrawalInput) : Option SimpleDate :=
  match inp.contractKind with
  | .service                      => some inp.contractDate
  | .singleGood                   => inp.deliveryDate
  | .multiItemSingleOrder         => inp.lastItemDeliveryDate
  | .multiPartLastPartDelivery    => inp.lastPartDeliveryDate
  | .periodicRegularFirstDelivery => inp.firstPeriodicDeliveryDate

/-- Standart 14 gunluk cayma suresinin tatil-uzamali efektif bitis tarihi (TBK m. 93 / 2429). -/
def withdrawalStandardEnd (start : SimpleDate) : SimpleDate :=
  nextBusinessDay (addDays start 14)

/-- Eksik bilgilendirmede 1 yillik uzama ust siniri (`TKHK m. 48/4 c. 5` & `Yonetmelik m. 10/1`):
    standart 14 gunluk cayma suresinin tatil-uzamali bittigi tarihten (`withdrawalStandardEnd start`)
    itibaren 1 takvim yili. -/
def withdrawalMissingNoticeOuterLimit (start : SimpleDate) : SimpleDate :=
  addOneCalendarYear (withdrawalStandardEnd start)

/-- 6502 TKHK m. 48/4 & Mesafeli Sozlesmeler Yonetmeligi m. 9, 10, 15 cayma hakki degerlendiricisi:
    - Once takvim gecerliligi ve kronolojik sira denetlenir (`contractDate ≤ withdrawalDate`,
      `curedNoticeDate` varsa takvim gecerliligi ve `contractDate ≤ cured`, teslim tarihi varsa
      takvim gecerliligi ve `contractDate ≤ start`). Bu denetim istisna ve erken donuslerden ONCE yapilir.
    - Yonetmelik m. 15/1 istisnasi mevcutsa ve taraflarca aksi kararlastirilmamissa `.viol` doner.
    - Mal teslimine iliskin sozlesmelerde sozlesmenin kurulmasindan malin teslimine kadar gecen
      surede cayma hakki kullanilabilir (`Yonetmelik m. 9/2 c. 2` -> `.sat`).
    - On bilgilendirme yapildiysa 14 gun (2429 tatil uzamasi ve 2020-2035 kapsam denetimiyle).
    - On bilgilendirme yapilmadiysa sure standart 14 gunun tatil-uzamali bitiminden itibaren 1 yil
      uzar (`TKHK m. 48/4 c. 5` & `Yonetmelik m. 10/1`).
    - Bu sure icinde bilgilendirme giderilirse (`Yonetmelik m. 10/2`), giderim tarihinden itibaren
      14 gunluk sure isler ve dis 1 yillik ust siniri asamaz (erken giderimde standart sure kisaltilmaz). -/
def evalDistanceWithdrawalM48_4 (inp : DistanceWithdrawalInput) : Verdict :=
  if !(isValidEpochDate inp.contractDate && isValidEpochDate inp.withdrawalDate) then
    Verdict.mkUndet (.missingFact "tkhk6502_m48_4_invalid_calendar_date")
  else if !dateLe inp.contractDate inp.withdrawalDate then
    Verdict.mkUndet (.missingFact "tkhk6502_m48_4_withdrawal_before_contract")
  else
    let badCured? : Option String :=
      match inp.curedNoticeDate with
      | none => none
      | some cured =>
          if !isValidEpochDate cured then
            some "tkhk6502_m48_4_invalid_cured_notice_date"
          else if !dateLe inp.contractDate cured then
            some "tkhk6502_m48_4_cured_notice_before_contract"
          else
            none
    match badCured? with
    | some err => Verdict.mkUndet (.missingFact err)
    | none =>
        let startOpt := withdrawalClockStart inp
        let badStart? : Option String :=
          match startOpt with
          | none => none
          | some start =>
              if !isValidEpochDate start then
                some "tkhk6502_m48_4_invalid_clock_start_date"
              else if !dateLe inp.contractDate start then
                some "tkhk6502_m48_4_delivery_before_contract"
              else
                none
        match badStart? with
        | some err => Verdict.mkUndet (.missingFact err)
        | none =>
            if inp.exemption.appliesOn inp.contractDate && !inp.partiesAgreedToAllowWithdrawalDespiteExemption then
              Verdict.mkViol "tkhk6502_msy_m15_withdrawal_exempted"
            else
              match startOpt with
              | none =>
                  -- Mal teslimi sozlesmesinde teslim oncesi cayma (Yonetmelik m. 9/2 c. 2)
                  Verdict.mkSat
              | some start =>
                  if inp.contractKind != .service && dateLe inp.withdrawalDate start then
                    -- Sozlesme kurulmasindan teslim gunune kadar cayma (Yonetmelik m. 9/2 c. 2)
                    Verdict.mkSat
                  else
                    let raw14 := addDays start 14
                    let stdEnd := nextBusinessDay raw14
                    let outerRaw := addOneCalendarYear stdEnd
                    let raw14Verified :=
                      nextBusinessDayCalendarStatus raw14 == .verified2020_2035
                    let outerVerified :=
                      nextBusinessDayCalendarStatus outerRaw == .verified2020_2035
                    match inp.withdrawalNoticeGiven with
                    | .yes =>
                        evalDeadlineBound inp.withdrawalDate raw14
                          "tkhk6502_m48_4_standard_14_day_window_expired"
                          "tkhk6502_m48_4_calendar_out_of_coverage"
                    | .no =>
                        match inp.curedNoticeDate with
                        | none =>
                            if dateLe inp.withdrawalDate (nextBusinessDay outerRaw) then
                              Verdict.mkSat
                            else if dateLe inp.withdrawalDate (latestReadingBusinessDay
                                (addOneCalendarYear (latestReadingBusinessDay raw14))) then
                              Verdict.mkHalfDayEveUndet
                            else if raw14Verified && outerVerified then
                              Verdict.mkViol "tkhk6502_m48_4_extended_1y14d_window_expired"
                            else
                              Verdict.mkUndet (.missingFact "tkhk6502_m48_4_calendar_out_of_coverage")
                        | some cured =>
                            -- Yonetmelik m. 10/2: giderim tarihinden 14 gun, en az standart son, en fazla 1 yillik dis sinir
                            let curedRaw := dateMin (dateMax stdEnd (addDays cured 14)) outerRaw
                            let curedVerified :=
                              nextBusinessDayCalendarStatus curedRaw == .verified2020_2035
                            if dateLe inp.withdrawalDate (nextBusinessDay curedRaw) then
                              Verdict.mkSat
                            else if dateLe inp.withdrawalDate (latestReadingBusinessDay
                                (dateMin (dateMax (latestReadingBusinessDay raw14) (addDays cured 14))
                                  (addOneCalendarYear (latestReadingBusinessDay raw14)))) then
                              Verdict.mkHalfDayEveUndet
                            else if raw14Verified && outerVerified && curedVerified then
                              Verdict.mkViol "tkhk6502_m48_4_cured_notice_window_expired"
                            else
                              Verdict.mkUndet (.missingFact "tkhk6502_m48_4_calendar_out_of_coverage")
                    | .unknown =>
                        if dateLe inp.withdrawalDate stdEnd then
                          Verdict.mkSat
                        else if !dateLe inp.withdrawalDate (nextBusinessDay outerRaw) &&
                            dateLe inp.withdrawalDate (latestReadingBusinessDay
                              (addOneCalendarYear (latestReadingBusinessDay raw14))) then
                          Verdict.mkHalfDayEveUndet
                        else if !dateLe inp.withdrawalDate (nextBusinessDay outerRaw) &&
                            raw14Verified && outerVerified then
                          Verdict.mkViol "tkhk6502_m48_4_withdrawal_expired_beyond_outer_limit"
                        else
                          Verdict.mkUndet (.missingFact "tkhk6502_m48_4_withdrawal_notice_unknown")

/-- 6502 TKHK m. 10/1-2 ilk 6 ay ayip karinesi girdisi. -/
structure DefectPresumptionInputM10 where
  deliveryDate            : SimpleDate
  defectAppearanceDate    : SimpleDate
  /-- m. 10/1 c. 3: karinenin malin veya ayibin niteligi ile bagdasmamasi (acik doku). -/
  incompatibleWithNature  : TriBool := .unknown
  /-- m. 10/2: tuketicinin sozlesmenin kuruldugu tarihte ayiptan haberdar olmasi veya olmasi gerekmesi. -/
  consumerKnewAtFormation : TriBool := .no
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 10/1-2 ayip karinesi degerlendiricisi:
    - Teslimden itibaren 6 ay icinde ortaya cikan ayibin teslim tarihinde var oldugu kabul edilir (`m. 10/1 c. 1`).
    - Tuketici kurulus aninda biliyorsa (`m. 10/2`) veya karine malin/ayibin niteligiyle bagdasmiyorsa
      (`m. 10/1 c. 3`) karine duser.
    - Nitelikle bagdasmama `.unknown` iken acik doku nedeniyle `.undet` korunur. -/
def evalDefectPresumptionM10 (inp : DefectPresumptionInputM10) : Verdict :=
  if !(isValidEpochDate inp.deliveryDate && isValidEpochDate inp.defectAppearanceDate) then
    Verdict.mkUndet (.missingFact "tkhk6502_m10_invalid_calendar_date")
  else if !dateLe inp.deliveryDate inp.defectAppearanceDate then
    Verdict.mkUndet (.missingFact "tkhk6502_m10_defect_before_delivery")
  else
    let vKnew : Verdict :=
      match inp.consumerKnewAtFormation with
      | .yes     => Verdict.mkViol "tkhk6502_m10_2_consumer_knew_defect"
      | .no      => Verdict.mkSat
      | .unknown => Verdict.mkUndet (.missingFact "tkhk6502_m10_2_consumer_knowledge_unknown")
    let vSixMonths : Verdict :=
      if dateLe inp.defectAppearanceDate (addCalendarMonths inp.deliveryDate 6) then
        Verdict.mkSat
      else
        Verdict.mkViol "tkhk6502_m10_1_outside_six_month_presumption"
    let vNature : Verdict :=
      match inp.incompatibleWithNature with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "tkhk6502_m10_1_c3_presumption_incompatible_with_nature"
      | .unknown =>
          Verdict.mkUndet (.openTexture (.custom "tkhk6502_m10_1_c3_malin_veya_ayibin_niteligiyle_bagdasmama"))
    Verdict.andAll [vKnew, vSixMonths, vNature]

/-- 6502 TKHK m. 12 ayipli mal zamanasimi kategorileri. -/
inductive ConsumerGoodCategory where
  | movableNew
  | movableSecondHand
  | residentialOrVacationImmovableNew
  | residentialOrVacationImmovableSecondHand
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 12/1 kanuni varsayilan zamanasimi suresi (yil):
    sozlesmede gecerli kisaltma yoksa ikinci el satislar dahil tasinirlarda 2 yil,
    konut ve tatil amacli tasinmazlarda 5 yil uygulanir. -/
def statutoryDefectDefaultYears : ConsumerGoodCategory → Nat
  | .movableNew                               => 2
  | .movableSecondHand                        => 2
  | .residentialOrVacationImmovableNew        => 5
  | .residentialOrVacationImmovableSecondHand => 5

/-- 6502 TKHK m. 12/1-2 emredici asgari taban suresi (yil):
    sozlesme ile bunun altina inilemez (yeni tasinir 2, ikinci el tasinir 1,
    yeni konut/tatil tasinmazi 5, ikinci el konut/tatil tasinmazi 3 yil). -/
def statutoryDefectFloorYears : ConsumerGoodCategory → Nat
  | .movableNew                               => 2
  | .movableSecondHand                        => 1
  | .residentialOrVacationImmovableNew        => 5
  | .residentialOrVacationImmovableSecondHand => 3

/-- 6502 TKHK m. 12/1-2 sozlesmesel zamanasimi kisaltma kaydi gecerlilik denetimi:
    kanuni asgari tabanin (2/1/5/3 yil) altina inen sozlesme kayitlari gecersizdir (`.viol`). -/
def evalDefectPrescriptionClauseM12 (cat : ConsumerGoodCategory) (contractualYears : Nat) : Verdict :=
  if contractualYears < statutoryDefectFloorYears cat then
    Verdict.mkViol "tkhk6502_m12_contractual_shortening_void"
  else
    Verdict.mkSat

/-- 6502 TKHK m. 12/1-2 uyarinca uygulanacak efektif ayip zamanasimi suresi (yil):
    - `contractualPeriodYears = none` ise (ikinci el dahil) kanuni varsayilan 2/5 yil uygulanir.
    - `contractualPeriodYears = some k` ve `k < floor` ise gecersiz kisaltma yok sayilarak
      kanuni varsayilan 2/5 yil uygulanir.
    - `contractualPeriodYears = some k` ve `k ≥ floor` ise sozlesmede kararlastirilan `k` yil uygulanir. -/
def effectiveDefectPrescriptionYearsM12 (cat : ConsumerGoodCategory)
    (contractualPeriodYears : Option Nat) : Nat :=
  match contractualPeriodYears with
  | none => statutoryDefectDefaultYears cat
  | some k =>
      if k < statutoryDefectFloorYears cat then
        statutoryDefectDefaultYears cat
      else
        k

/-- 6502 TKHK m. 12 ayip zamanasimi talep degerlendirme girdisi. -/
structure ConsumerDefectPrescriptionInput where
  category                          : ConsumerGoodCategory := .movableNew
  deliveryDate                      : SimpleDate
  claimDate                         : SimpleDate
  /-- Sozlesmede kararlastirilan ozel sure (yil). `none` iken ikinci el dahil kanuni
      varsayilan 2 yil (tasinir) / 5 yil (konut-tatil tasinmazi) uygulanir; `some k`
      emredici tabanin (`1/2/3/5`) altindaysa gecersiz sayilir. -/
  contractualPeriodYears            : Option Nat := none
  /-- m. 12/3: ayip agir kusur veya hile ile gizlendiyse zamanasimi hukumleri uygulanmaz. -/
  concealedByGrossNegligenceOrFraud : TriBool := .no
  /-- Okuma: ikinci el satista sure kararlastirilmamissa genel 2/5 yil mi uygulanir (varsayilan,
      m. 12/1 "daha uzun bir sure belirlenmedigi takdirde"), yoksa 1/3 yillik ikinci el
      tabani mi? -/
  secondHandSilentUsesGeneralPeriod : Bool := true
  /-- Okuma: tabandan kisa kayit gecersizse yerine genel 2/5 yil mi (varsayilan), yoksa
      kanuni asgari (1/2/3/5 yil) mi gecer? -/
  voidShorteningFallsToFloor        : Bool := false
  deriving DecidableEq, Repr

/-- `effectiveDefectPrescriptionYearsM12`'nin iki tartismali okumayi secilebilir kilan hali. -/
def effectiveDefectYearsUnderReading (inp : ConsumerDefectPrescriptionInput) : Nat :=
  match inp.contractualPeriodYears with
  | none =>
      if !inp.secondHandSilentUsesGeneralPeriod &&
          (inp.category == .movableSecondHand ||
           inp.category == .residentialOrVacationImmovableSecondHand) then
        statutoryDefectFloorYears inp.category
      else statutoryDefectDefaultYears inp.category
  | some k =>
      if k < statutoryDefectFloorYears inp.category then
        if inp.voidShorteningFallsToFloor then statutoryDefectFloorYears inp.category
        else statutoryDefectDefaultYears inp.category
      else k

/-- 6502 TKHK m. 12/1-3 ayip zamanasimi degerlendiricisi:
    - Agir kusur veya hile ile gizleme (`.yes`) halinde zamanasimi uygulanmaz (`.sat`).
    - Ikinci el satista sozlesmesel kisaltma yoksa 2/5 yillik kanuni varsayilan korunur;
      gecerli kisaltma yalniz emredici taban (1/3 yil) ve uzerinde hukum dogurur. -/
def evalConsumerDefectClaimM12 (inp : ConsumerDefectPrescriptionInput) : Verdict :=
  if !(isValidEpochDate inp.deliveryDate && isValidEpochDate inp.claimDate) then
    Verdict.mkUndet (.missingFact "tkhk6502_m12_invalid_calendar_date")
  else if !dateLe inp.deliveryDate inp.claimDate then
    Verdict.mkUndet (.missingFact "tkhk6502_m12_claim_before_delivery")
  else
    let effYrs := effectiveDefectYearsUnderReading inp
    let rawDeadline := addCalendarYears inp.deliveryDate effYrs
    match inp.concealedByGrossNegligenceOrFraud with
    | .yes => Verdict.mkSat
    | .no =>
        evalDeadlineBound inp.claimDate rawDeadline
          "tkhk6502_m12_defect_prescription_expired"
          "tkhk6502_m12_calendar_out_of_coverage"
    | .unknown =>
        if dateLe inp.claimDate (nextBusinessDay rawDeadline) then
          Verdict.mkSat
        else
          Verdict.mkUndet (.missingFact "tkhk6502_m12_3_fraud_or_gross_negligence_unknown")

/-- 6502 TKHK m. 11/4 kapsaminda tuketicinin sectigi onarim veya degisim hakki. -/
inductive RepairOrReplacementChoice where
  | freeRepair
  | replacement
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 11/4 ve m. 58 uyarinca azami yerine getirme suresi kategorisi. -/
inductive StatutoryMaxRepairWindow where
  /-- Genel tasinir mal: 30 is gunu (`m. 11/4 c. 1`). -/
  | generalMovable30BusinessDays
  /-- Konut ve tatil amacli tasinmaz: 60 is gunu (`m. 11/4 c. 1`). -/
  | residentialOrVacationImmovable60BusinessDays
  /-- TKHK m. 58 Satis Sonrasi Hizmetler Yonetmeligi eki listedeki tasinir malin azami tamir suresi
      (orn. tuketici elektronigi 20 is gunu, binek otomobil 45 is gunu; `m. 11/4 c. 2`). -/
  | regulationAnnexListedMovable (maxBusinessDays : Nat)
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 11/4 & m. 58 azami is gunu siniri:
    - Konut ve tatil amacli tasinmazlarda (onarim ve degisim): 60 is gunu.
    - Genel tasinirlarda (onarim ve degisim): 30 is gunu.
    - m. 58 yonetmelik eki listedeki tasinirlarda: ucretsiz onarimda yonetmelikteki ozel sure
      (`maxBusinessDays`), ayipsiz misliyle degisimde `m. 11/4 c. 1` genel 30 is gunu. -/
def freeRepairMaxBusinessDaysM11_4 (choice : RepairOrReplacementChoice)
    (window : StatutoryMaxRepairWindow) : Nat :=
  match window, choice with
  | .generalMovable30BusinessDays, _                    => 30
  | .residentialOrVacationImmovable60BusinessDays, _    => 60
  | .regulationAnnexListedMovable maxDays, .freeRepair  => maxDays
  | .regulationAnnexListedMovable _,       .replacement => 30

/-- 6502 TKHK m. 11/4 & m. 58 onarim / degisim suresi denetimi.
    Yonetmelik eki liste icin `maxBusinessDays = 0` gecersiz girdi sayilir (`.undet`). -/
def evalFreeRepairDurationM11_4 (choice : RepairOrReplacementChoice)
    (window : StatutoryMaxRepairWindow) (elapsedBusinessDays : Nat) : Verdict :=
  match window, choice with
  | .regulationAnnexListedMovable 0, .freeRepair =>
      Verdict.mkUndet (.missingFact "tkhk6502_m11_4_invalid_zero_regulation_limit")
  | _, _ =>
      if elapsedBusinessDays ≤ freeRepairMaxBusinessDaysM11_4 choice window then
        Verdict.mkSat
      else
        Verdict.mkViol "tkhk6502_m11_4_repair_or_replacement_deadline_exceeded"

/-! ### 4. Alt Sistem 2: Konut ve Catili Isyeri Kira Artisi Siniri (6098 TBK m. 344 ve m. 138) -/

/-- Kira sozlesmesinin para birimi (TBK m. 344/1-3 TL vs. m. 344/4 yabanci para). -/
inductive LeaseCurrency where
  | tryLease
  | foreignCurrencyLease
  deriving DecidableEq, Repr

/-- 6098 TBK m. 344 kira yenileme artisi degerlendirme girdisi.
    Tum oranlar tam baz puan cinsindendir (`10000 = %100.00`, orn. `4525 = %45.25`). -/
structure LeaseRenewalInputM344 where
  currency                            : LeaseCurrency := .tryLease
  /-- Tamamlanan toplam kira yili sayisi (`< 5`: ilk 5 yil icinde; `≥ 5`: 5 yil sonrasi). -/
  completedLeaseYears                 : Nat := 1
  /-- Daha once TBK m. 344/3 (veya m. 344/4 c. 3) uyarinca 5 yillik kira tespiti yapildiysa,
      son tespitten bu yana gecen kira yili sayisi (`none`: henuz 5 yillik tespit yapilmamis;
      `some k` ile `k < 5`: 6.-9. yil gibi ara yillarda m. 344/3 c. 2 uyarinca onceki fikralardaki
      TUFE/donma ilkelerine donulur; `k ≥ 5`: yeni 5 yillik tespit dongusu acilir). -/
  yearsSinceLastFiveYearDetermination : Option Nat := none
  /-- Taraflar yeni donem kira artis oraninda anlasti mi? -/
  hasPartyAgreement                   : Bool := true
  /-- Onerilen veya kararlastirilan artis orani (baz puan). -/
  proposedIncreaseBps                 : Nat := 0
  /-- Bir onceki kira yilinda TUFE 12 aylik ortalamalara gore degisim orani (baz puan). -/
  cpi12MonthAvgBps                    : Nat := 0
  /-- TBK m. 344/2: anlasma yoksa hakimin kiralananin durumu ve hakkaniyet degerlendirmesi. -/
  propertyConditionAndEquityAssessed  : TriBool := .unknown
  /-- TBK m. 344/3-4: 5 yil tespit dongusunde TUFE + kiralananin durumu + emsal kira + hakkaniyet. -/
  comparableAndEquityAssessed         : TriBool := .unknown
  /-- TBK m. 344/4 c. 3: 5 yil sonrasi yabanci para tespitinde yabanci paranin degerindeki
      degisiklikler goz onunde tutuldu mu? -/
  fxValueChangesConsidered            : TriBool := .unknown
  /-- TBK m. 344/4 c. 2: yabanci para kirasinda ilk 5 yil icinde TBK m. 138 asiri ifa guclugu sabit mi? -/
  hardshipM138Established             : TriBool := .unknown
  /-- TBK m. 138: asiri ifa guclugu nedeniyle mahkemece uyarlama karari verildi mi?
      (Yalniz `hardshipM138Established = .yes` olmasi tek tarafli keyfi artisi gecerli kilmaz.) -/
  courtAdaptationRendered             : TriBool := .unknown
  /-- Yeni kira doneminin basladigi tarih (TUFE kurali 01.01.2019; Gecici m. 1-2 pencereleri). -/
  renewalDate                         : SimpleDate
  /-- Konut kirasi mi? (Gecici m. 1-2 yalniz konutta; 6217 yalniz isyerinde.) -/
  isResidential                       : Bool
  /-- 6217 Gecici m. 2: kiraci tacir veya tuzel kisi mi (01.07.2020 oncesi isyeri)? -/
  tenantIsMerchantOrLegalPerson       : Option Bool := none
  /-- Mahkemeden m. 344/3 uyarinca belirleme isteniyor mu? -/
  courtDeterminationSought            : Bool := false
  /-- Okuma: bes yil gecse de belirleme istenmedigi surece anlasilan artis tavana tabi mi
      (varsayilan `true`)? -/
  capBindsAfterFiveYears              : Bool := true
  deriving DecidableEq, Repr

/-- Kira yenileme tarihi degerlendirme kapsaminda mi (gecerli ve 01.07.2012 sonrasi)? -/
def leaseRenewalDateInScope (inp : LeaseRenewalInputM344) : Bool :=
  isValidSimpleDate inp.renewalDate && dateLe ⟨2012, 7, 1⟩ inp.renewalDate

/-- 6217 Gecici m. 2 erteleme penceresinde isyeri kirasi mi? -/
def leaseRenewalIn6217Window (inp : LeaseRenewalInputM344) : Bool :=
  !inp.isResidential && !dateLe ⟨2020, 7, 1⟩ inp.renewalDate

/-- Baz puan cinsinden artisla yeni kira bedelini kurus cinsinden hesaplar (tam sayi aritmetigi). -/
def computeAdjustedRentKurus (priorRentKurus increaseBps : Nat) : Nat :=
  priorRentKurus + (priorRentKurus * increaseBps) / 10000

/-- TBK m. 344/3 (ve m. 344/4 c. 3) 5 yillik tespit dongusunun mevcut kira yilinda acik olup olmadigi:
    - `completedLeaseYears < 5` ise daima `false`.
    - `completedLeaseYears ≥ 5` ve henuz tespit yapilmadiysa (`none`) `true`.
    - Daha once tespit yapildiysa (`some k`) yalniz `k ≥ 5` iken `true`; `k < 5` ara yillarda `false`. -/
def isFiveYearDeterminationCycleOpen (inp : LeaseRenewalInputM344) : Bool :=
  if inp.completedLeaseYears < 5 then
    false
  else
    match inp.yearsSinceLastFiveYearDetermination with
    | none   => true
    | some k => k ≥ 5

/-- 6098 TBK m. 344/1-4, Gecici m. 1-2, 6217 Gecici m. 2 ve m. 138 kira artis degerlendiricisi:
    - `yearsSinceLastFiveYearDetermination = some k` iken `k + 5 > completedLeaseYears`
      kronolojik tutarsizligi `.undet` uretir.
    - 6217 penceresinde tacir/tuzel kisi kiracida m. 344 askidadir; yalniz TUFE kurali
      01.01.2019'dan itibaren TL yenilemesine uygulanir (7161 sayili Kanun). Kiracinin sifati
      bilinmiyorsa ve sonuc buna bagliysa `.undet`.
    - 01.01.2019 oncesi TL yenilemesinde tavan uretici fiyat endeksidir; girdide
      bulunmadigindan `.undet`.
    - TL kirasinda tavan `tbk344StatutoryCapBps`'tir (25/2022-2024 konut pencereleri dahil).
    - Bes yil sonrasinda emsal/hakkaniyet dali yalniz belirleme istenmisse, anlasma yoksa veya
      `capBindsAfterFiveYears = false` okumasinda calisir; aksi halde anlasma tavana tabidir.
    - Yabanci para kirasinda ilk bes yilda artis yapilamaz (m. 138 icin mahkeme uyarlamasi
      aranir). Bir tespitten sonraki ara yillarda yeni dondurma isleyip islemedigi m. 344/3-4
      metninde belli degildir (`.undet`). -/
def evalLeaseRenewalM344 (inp : LeaseRenewalInputM344) : Verdict :=
  let badCycleYears : Bool :=
    match inp.yearsSinceLastFiveYearDetermination with
    | none   => false
    | some k => k + 5 > inp.completedLeaseYears
  let cpiApplies : Bool := dateLe ⟨2019, 1, 1⟩ inp.renewalDate
  let exemptWindow : Bool := leaseRenewalIn6217Window inp
  let exempt : Bool := exemptWindow && inp.tenantIsMerchantOrLegalPerson == some true
  let statusMatters : Bool :=
    exemptWindow && (!cpiApplies || inp.currency == .foreignCurrencyLease)
  if badCycleYears then
    Verdict.mkUndet (.missingFact "tbk6098_m344_inconsistent_determination_years")
  else if !leaseRenewalDateInScope inp then
    Verdict.mkUndet (.missingFact "tbk6098_m344_renewal_date_out_of_scope")
  else if statusMatters && inp.tenantIsMerchantOrLegalPerson == none then
    Verdict.mkUndet (.missingFact "6217_gecici2_tenant_status_unknown")
  else if statusMatters && exempt then
    Verdict.mkSat
  else
    match inp.currency with
    | .foreignCurrencyLease =>
        if !isFiveYearDeterminationCycleOpen inp then
          if inp.proposedIncreaseBps == 0 then
            Verdict.mkSat
          else if inp.yearsSinceLastFiveYearDetermination.isSome then
            Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_3_4_tespit_sonrasi_yabanci_para"))
          else
            let vHardship : Verdict :=
              match inp.hardshipM138Established with
              | .yes => Verdict.mkSat
              | .no  => Verdict.mkViol "tbk6098_m344_4_foreign_currency_five_year_freeze"
              | .unknown =>
                  Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_4_m138_asiri_ifa_guclugu"))
            let vAdapt : Verdict :=
              match inp.courtAdaptationRendered with
              | .yes => Verdict.mkSat
              | .no  => Verdict.mkViol "tbk6098_m138_unilateral_increase_without_court_adaptation"
              | .unknown =>
                  Verdict.mkUndet (.missingFact "tbk6098_m138_court_adaptation_unknown")
            Verdict.andAll [vHardship, vAdapt]
        else
          let vComp : Verdict :=
            match inp.comparableAndEquityAssessed with
            | .yes => Verdict.mkSat
            | .no  => Verdict.mkViol "tbk6098_m344_4_post_five_year_criteria_not_met"
            | .unknown =>
                Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_3_4_emsal_kira_hakkaniyet"))
          let vFx : Verdict :=
            match inp.fxValueChangesConsidered with
            | .yes => Verdict.mkSat
            | .no  => Verdict.mkViol "tbk6098_m344_4_fx_value_changes_not_considered"
            | .unknown =>
                Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_4_yabanci_para_deger_degisimi"))
          Verdict.andAll [vComp, vFx]
    | .tryLease =>
        if !cpiApplies then
          Verdict.mkUndet (.missingFact "tbk6098_m344_pre_2019_ppi_ceiling_data_missing")
        else
          let courtBranch : Bool :=
            isFiveYearDeterminationCycleOpen inp && !exempt &&
              (inp.courtDeterminationSought || !inp.hasPartyAgreement || !inp.capBindsAfterFiveYears)
          if courtBranch then
            match inp.comparableAndEquityAssessed with
            | .yes => Verdict.mkSat
            | .no  => Verdict.mkViol "tbk6098_m344_3_comparable_and_equity_not_met"
            | .unknown =>
                Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_3_4_emsal_kira_hakkaniyet"))
          else if inp.proposedIncreaseBps > inp.cpi12MonthAvgBps then
            Verdict.mkViol "tbk6098_m344_1_2_exceeds_cpi_12m_avg"
          else if inp.proposedIncreaseBps >
              TrLaw.RuleGroupAudit.tbk344StatutoryCapBps
                ⟨inp.renewalDate, inp.isResidential, inp.cpi12MonthAvgBps⟩ then
            Verdict.mkViol "tbk6098_gecici1_2_residential_25pct_cap_exceeded"
          else if inp.hasPartyAgreement then
            Verdict.mkSat
          else
            match inp.propertyConditionAndEquityAssessed with
            | .yes => Verdict.mkSat
            | .no  => Verdict.mkViol "tbk6098_m344_2_equity_criteria_not_met"
            | .unknown =>
                Verdict.mkUndet (.openTexture (.custom "tbk6098_m344_2_kiralanan_durumu_hakkaniyet"))

/-! ### 5. Alt Sistem 3: Zamanasimi, Durma, Kesilme, Def'i ve Muteselsil Borcluluk (6098 TBK m. 72, 146-166) -/

/-- 6098 TBK zamanasimi rejimi. -/
inductive PrescriptionRegime where
  /-- TBK m. 146: genel 10 yillik zamanasimi. -/
  | generalTenYearsM146
  /-- TBK m. 147: 5 yillik zamanasimi (kira, faiz, ucret, otel/lokanta, kucuk perakende,
      ortaklik, vekalet/komisyon/acente, yuklenicinin agir kusuru haric eser sozlesmesi). -/
  | fiveYearsM147
  /-- TBK m. 72: haksiz fiilde ogrenmeden 2 yil, fiilden her halde 10 yil; fiil daha uzun
      ceza zamanasimina tabi suc olusturuyorsa ceza zamanasimi uygulanir. -/
  | tortM72 (actDate : SimpleDate)
            (learningDate : Option SimpleDate)
            (criminalPrescriptionYears : Option Nat)
            (defendantIsDirectPerpetrator : Bool := true)
  deriving DecidableEq, Repr

/-- 6098 TBK m. 153 zamanasiminin durmasi nedenleri (m. 153/1-7). -/
inductive TollingReasonM153 where
  | parentalAuthorityClaim
  | guardianshipClaim
  | spousalClaimDuringMarriage
  | domesticServiceEmployment
  | debtorUsufructOnClaim
  | claimImpossibleInTurkishCourts
  | temporaryMergerOfCreditorAndDebtor
  deriving DecidableEq, Repr

/-- 6098 TBK m. 153 yapilandirilmis durma donemi kaydi. -/
structure TollingPeriodM153 where
  reason    : TollingReasonM153
  startDate : SimpleDate
  endDate   : SimpleDate
  deriving DecidableEq, Repr

/-- TBK m. 154 zamanasiminin kesilmesi nedenleri (ve m. 157/3 iflas yeniden istenebilirlik tarihi). -/
inductive InterruptionGroundM154 where
  | none
  /-- m. 154/1: borclunun borcu ikrari, faiz/kismi odeme, rehin veya kefalet vermesi. -/
  | debtorAcknowledgmentOrPartialPayment
  /-- m. 154/2: alacaklinin dava veya def'i yoluyla mahkemeye yahut hakeme basvurmasi. -/
  | creditorSuitOrArbitration
  /-- m. 154/2: icra takibi (yetkisiz icra dairesinde dahi Turk doktrini uyarinca keser). -/
  | creditorEnforcementTracking (incompetentOffice : Bool := false)
  /-- m. 154/2 & m. 157/3: iflas masasina basvurma; yeni sure basvuru tarihinden degil,
      iflas hukumlerine gore alacagin yeniden istenmesi imkaninin dogdugu tarihten baslar. -/
  | bankruptcyEstateFiling (bankruptcyReassertableDate : Option SimpleDate := none)
  deriving DecidableEq, Repr

/-- Mahkemenin zamanasimi yonunden yapmak istedigi islem. -/
inductive CourtPrescriptionAction where
  | dismissOnPrescription
  | proceedOnMerits
  deriving DecidableEq, Repr

/-- 6098 TBK zamanasimi vaka girdisi. -/
structure PrescriptionCaseInput where
  regime                       : PrescriptionRegime
  /-- m. 146/147 icin alacagin muaccel oldugu tarih (haksiz fiilde `actDate` esas alinir). -/
  dueDate                      : SimpleDate
  /-- Davanin acildigi veya zamanasiminin degerlendirildigi tarih. -/
  suitDate                     : SimpleDate
  /-- TBK m. 161: borclu zamanasimi def'ini usulune uygun ileri surdu mu? -/
  debtorRaisedDefense          : Bool := false
  /-- Mahkemenin eylemi: zamanasimi nedeniyle ret mi, esasa devam mi? -/
  courtAction                  : CourtPrescriptionAction := .dismissOnPrescription
  /-- TBK m. 157/1-2: dava veya icra takibindeki son islem/karar tarihi (yeni sure bu
      tarihten isler). Yalniz dava/tahkim ve icra takibi ile kesilmede kullanilir. -/
  lastProceduralActDate        : Option SimpleDate := none
  /-- TBK m. 153 kesilme oncesi (veya tek donem) yapilandirilmis durma donemleri. -/
  preInterruptionTolling       : List TollingPeriodM153 := []
  /-- TBK m. 154 kesilme nedeni. -/
  interruptionGround           : InterruptionGroundM154 := .none
  /-- TBK m. 154 kesilme tarihi (`interruptionGround ≠ .none` iken). -/
  interruptionDate             : Option SimpleDate := none
  /-- TBK m. 156/2: borc bir senetle ikrar edilmis veya mahkeme/hakem karariyla hukme
      baglanmis mi? (`true` ise yeni sure HER ZAMAN tam 10 yildir.) -/
  acknowledgedByDeedOrJudgment : Bool := false
  /-- Kesilme sonrasinda TBK m. 153 nedeniyle yeniden isleyen yapilandirilmis durma donemleri. -/
  postInterruptionTolling      : List TollingPeriodM153 := []
  deriving DecidableEq, Repr

/-- Zamanasimi takvim durumunun ic hesaplama sonucu. -/
inductive PrescriptionExpiryStatus where
  | notExpired
  | expiredVerified
  | undetermined (code : String)
  deriving DecidableEq, Repr

/-- Tek bir ham son tarih uzerinde `targetDate` itibariyla zamanasiminin dolup dolmadigini hesaplar. -/
def checkRawPrescriptionExpiry (targetDate rawDeadline : SimpleDate) : PrescriptionExpiryStatus :=
  if dateLe targetDate (nextBusinessDay rawDeadline) then
    .notExpired
  else if dateLe targetDate (latestReadingBusinessDay rawDeadline) then
    .undetermined halfDayEveOpenCode
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    .expiredVerified
  else
    .undetermined "tbk6098_prescription_calendar_out_of_coverage"

/-- `[minRaw, maxRaw]` ham bitis araligi uzerinde `targetDate` itibariyla zamanasimi durumunu hesaplar:
    - `minRaw == maxRaw` iken tekil `checkRawPrescriptionExpiry` uygulanir.
    - `learningDate = none` nedeniyle aralik genislediginde `minRaw` ile `maxRaw` arasindaki
      tarihlerde ASLA `.notExpired` donmez; `.undetermined "tbk6098_m72_learning_date_unknown"` uretir. -/
def checkPrescriptionInterval (targetDate minRaw maxRaw : SimpleDate) : PrescriptionExpiryStatus :=
  if minRaw == maxRaw then
    checkRawPrescriptionExpiry targetDate minRaw
  else if dateLe targetDate (nextBusinessDay minRaw) then
    .notExpired
  else if !dateLe targetDate (nextBusinessDay maxRaw) then
    if dateLe targetDate (latestReadingBusinessDay maxRaw) then
      .undetermined halfDayEveOpenCode
    else if nextBusinessDayCalendarStatus maxRaw == .verified2020_2035 then
      .expiredVerified
    else
      .undetermined "tbk6098_prescription_calendar_out_of_coverage"
  else
    .undetermined "tbk6098_m72_learning_date_unknown"

/-- 6098 TBK m. 153: sure islemeye basladiktan sonra gerceklesen durma donemlerini ham son
    tarihe ekler ("baslamissa durur"). Sure 2020-2035 takvimiyle dogrulanmis bicimde dolduktan
    sonra baslayan durma donemi dolmus sureyi canlandirmaz; kapsam disindaysa `.error` doner. -/
private def applyTollingAfterStart (prevEndOpt : Option SimpleDate) (curDeadline : SimpleDate) :
    List TollingPeriodM153 → Except String SimpleDate
  | [] => .ok curDeadline
  | p :: rest =>
      if !(isValidEpochDate p.startDate && isValidEpochDate p.endDate) then
        .error "tbk6098_m153_invalid_tolling_date"
      else if !dateLe p.startDate p.endDate then
        .error "tbk6098_m153_tolling_end_before_start"
      else if (match prevEndOpt with | some pe => !dateLe pe p.startDate | none => false) then
        .error "tbk6098_m153_overlapping_or_unordered_tolling_periods"
      else if dateLe p.startDate (nextBusinessDay curDeadline) then
        let days := toEpochDay p.endDate - toEpochDay p.startDate
        applyTollingAfterStart (some p.endDate) (addDaysFast curDeadline days) rest
      else if dateLe p.startDate (latestReadingBusinessDay curDeadline) then
        .error halfDayEveOpenCode
      else if nextBusinessDayCalendarStatus curDeadline == .verified2020_2035 then
        applyTollingAfterStart (some p.endDate) curDeadline rest
      else
        .error "tbk6098_prescription_calendar_out_of_coverage"

/-- 6098 TBK m. 92, 151, 153: sure henuz islemeye baslamamisken durma donemlerini isler:
    - `effStart` oncesinde tamamen bitmis donem 0 etki yapar.
    - `start ≤ effStart ≤ end` kosulundaki durma sebebi zamanasiminin baslamasini engeller
      ("islemeye baslamaz"); takvim yili hesabi sebebin kalktigi `p.endDate` uzerinden baslar.
    - `effStart < start` olan ilk donemde sure `effStart`'tan baslayip `addCalendarYears effStart years`
      son tarihine ulasir ve kalan donemler `applyTollingAfterStart` ile islenir. -/
private def applyTollingBeforeStart (years : Nat) (prevEndOpt : Option SimpleDate)
    (effStart : SimpleDate) : List TollingPeriodM153 → Except String SimpleDate
  | [] => .ok (addCalendarYears effStart years)
  | p :: rest =>
      if !(isValidEpochDate p.startDate && isValidEpochDate p.endDate) then
        .error "tbk6098_m153_invalid_tolling_date"
      else if !dateLe p.startDate p.endDate then
        .error "tbk6098_m153_tolling_end_before_start"
      else if (match prevEndOpt with | some pe => !dateLe pe p.startDate | none => false) then
        .error "tbk6098_m153_overlapping_or_unordered_tolling_periods"
      else if !dateLe effStart p.endDate then
        applyTollingBeforeStart years (some p.endDate) effStart rest
      else if dateLe p.startDate effStart then
        applyTollingBeforeStart years (some p.endDate) p.endDate rest
      else
        let curDeadline := addCalendarYears effStart years
        if dateLe p.startDate (nextBusinessDay curDeadline) then
          let days := toEpochDay p.endDate - toEpochDay p.startDate
          applyTollingAfterStart (some p.endDate) (addDaysFast curDeadline days) rest
        else if dateLe p.startDate (latestReadingBusinessDay curDeadline) then
          .error halfDayEveOpenCode
        else if nextBusinessDayCalendarStatus curDeadline == .verified2020_2035 then
          applyTollingAfterStart (some p.endDate) curDeadline rest
        else
          .error "tbk6098_prescription_calendar_out_of_coverage"

/-- 6098 TBK m. 92, 151, 153 yapilandirilmis durma donemlerini `baseStart` baslangici ve `years`
    takvim yili suresi uzerinden dogrular ve ham son tarihi hesaplar:
    - Her donem gecerli 1970+ tarihli, sirali (`startDate ≤ endDate`) ve onceki donemle
      cakismayan (`prevEnd ≤ startDate`) yapida olmalidir.
    - `baseStart` oncesinde tamamen bitmis donem hicbir etki yapmaz.
    - Baslangic tarihinde zaten mevcut olan durma sebebi (`start ≤ baseStart ≤ end`) zamanasiminin
      islemeye baslamasini engeller; takvim yili hesabi sebebin kalktigi `end` uzerinden baslar.
    - Sure basladiktan sonra gerceklesen durma, sure dolmamissa durma gunu kadar uzama ekler;
      2020-2035 takvimiyle dogrulanmis bicimde dolmus sureyi canlandirmaz. -/
def applyTollingPeriodsM153 (baseStart : SimpleDate) (years : Nat)
    (periods : List TollingPeriodM153) : Except String SimpleDate :=
  applyTollingBeforeStart years none baseStart periods

/-- Kesilme sonrasinda isleyecek yeni surenin yil uzunlugu (TBK m. 156/1-2):
    - `acknowledgedByDeedOrJudgment = true` (TBK m. 156/2: senetle ikrar veya mahkeme/hakem karari)
      ise eski sure 10 yildan uzun (orn. 15 yillik ceza zamanasimi) olsa dahi yeni sure
      HER ZAMAN tam `10` yildir.
    - Aksi halde (`m. 156/1`) eski sureyle ayni uzunlukta yeni sure isler. -/
def freshPrescriptionYearsM156 (r : PrivateLawReading) (regime : PrescriptionRegime)
    (acknowledgedByDeedOrJudgment : Bool) : Nat :=
  if acknowledgedByDeedOrJudgment then
    10
  else
    match regime with
    | .generalTenYearsM146 => 10
    | .fiveYearsM147       => 5
    | .tortM72 _ _ crimOpt isDirect =>
        match crimOpt with
        | some cy =>
            if (isDirect || r.tortCriminalExtendsToVicariousDebtor) && cy > 2 then cy else 2
        | none => 2

/-- Ilk donemin (kesilme oncesi) baslangic tarihi ile durma-ekli `[minDeadline, maxDeadline]`
    araligini hesaplar. TBK m. 72'de 2 yillik nispi sure `learningDate`, 10 yillik mutlak sure
    ve (varsa) ceza zamanasimi `actDate` uzerinden kendi baslangic tarihleriyle ayri ayri
    `applyTollingPeriodsM153` hesabina girer. -/
def computeInitialPrescriptionBounds (r : PrivateLawReading) (inp : PrescriptionCaseInput) :
    Except String (SimpleDate × SimpleDate × SimpleDate) :=
  match inp.regime with
  | .generalTenYearsM146 =>
      if !isValidEpochDate inp.dueDate then
        .error "tbk6098_prescription_invalid_due_date"
      else if !dateLe inp.dueDate inp.suitDate then
        .error "tbk6098_prescription_suit_before_due_date"
      else
        match applyTollingPeriodsM153 inp.dueDate 10 inp.preInterruptionTolling with
        | .error e => .error e
        | .ok d    => .ok (inp.dueDate, d, d)
  | .fiveYearsM147 =>
      if !isValidEpochDate inp.dueDate then
        .error "tbk6098_prescription_invalid_due_date"
      else if !dateLe inp.dueDate inp.suitDate then
        .error "tbk6098_prescription_suit_before_due_date"
      else
        match applyTollingPeriodsM153 inp.dueDate 5 inp.preInterruptionTolling with
        | .error e => .error e
        | .ok d    => .ok (inp.dueDate, d, d)
  | .tortM72 actDate learnOpt crimOpt isDirect =>
      if !isValidEpochDate actDate then
        .error "tbk6098_m72_invalid_act_date"
      else if !dateLe actDate inp.suitDate then
        .error "tbk6098_m72_suit_before_act_date"
      else
        let tolledCrimRes : Except String (Option SimpleDate) :=
          match crimOpt with
          | some cy =>
              if (isDirect || r.tortCriminalExtendsToVicariousDebtor) && cy > 0 then
                match applyTollingPeriodsM153 actDate cy inp.preInterruptionTolling with
                | .error e => .error e
                | .ok cd   => .ok (some cd)
              else
                .ok none
          | none => .ok none
        match learnOpt with
        | some ld =>
            if !isValidEpochDate ld then
              .error "tbk6098_m72_invalid_learning_date"
            else if !(dateLe actDate ld && dateLe ld inp.suitDate) then
              .error "tbk6098_m72_inconsistent_learning_chronology"
            else
              match applyTollingPeriodsM153 ld 2 inp.preInterruptionTolling,
                    applyTollingPeriodsM153 actDate 10 inp.preInterruptionTolling,
                    tolledCrimRes with
              | .ok relD, .ok absD, .ok crimOptD =>
                  let civilD := dateMin relD absD
                  let effD :=
                    match crimOptD with
                    | some cd => dateMax civilD cd
                    | none    => civilD
                  .ok (actDate, effD, effD)
              | .error e, _, _ => .error e
              | _, .error e, _ => .error e
              | _, _, .error e => .error e
        | none =>
            match applyTollingPeriodsM153 actDate 2 inp.preInterruptionTolling,
                  applyTollingPeriodsM153 actDate 10 inp.preInterruptionTolling,
                  tolledCrimRes with
            | .ok minCivilD, .ok absD, .ok crimOptD =>
                let minBase :=
                  match crimOptD with
                  | some cd => dateMax minCivilD cd
                  | none    => minCivilD
                let maxBase :=
                  match crimOptD with
                  | some cd => dateMax absD cd
                  | none    => absD
                .ok (actDate, minBase, maxBase)
            | .error e, _, _ => .error e
            | _, .error e, _ => .error e
            | _, _, .error e => .error e

/-- TBK m. 157/1-2: dava veya takipte sure her islemden sonra yeniden isler. Son islem
    tarihi bilinmiyorsa dosyalama tarihinden hesaplanan sure dolmus sayilamaz. -/
def guardUnknownProceduralAct (ground : InterruptionGroundM154)
    (lastProceduralAct : Option SimpleDate) (status : PrescriptionExpiryStatus) :
    PrescriptionExpiryStatus :=
  match status with
  | .expiredVerified =>
      match ground, lastProceduralAct with
      | .creditorSuitOrArbitration, none
      | .creditorEnforcementTracking _, none =>
          .undetermined "tbk6098_m157_last_procedural_act_unknown"
      | _, _ => .expiredVerified
  | other => other

private theorem guardUnknownProceduralAct_ne_expired (ground : InterruptionGroundM154)
    (act : Option SimpleDate) (status : PrescriptionExpiryStatus)
    (h : status ≠ .expiredVerified) :
    guardUnknownProceduralAct ground act status ≠ .expiredVerified := by
  unfold guardUnknownProceduralAct
  split
  · exact absurd rfl h
  · exact h

/-- 6101 sayili Kanun bakimindan belirleyici tarih: haksiz fiilde fiil tarihi, digerlerinde
    muacceliyet tarihi. -/
def prescriptionTransitionDate (inp : PrescriptionCaseInput) : SimpleDate :=
  match inp.regime with
  | .tortM72 actDate _ _ _ => actDate
  | _ => inp.dueDate

/-- TBK m. 72, 146, 147, 153, 154, 156, 157 uyarinca zamanasimi dolma durumunu hesaplar. -/
def computePrescriptionExpiry (r : PrivateLawReading) (inp : PrescriptionCaseInput) :
    PrescriptionExpiryStatus :=
  if !isValidEpochDate inp.suitDate then
    .undetermined "tbk6098_prescription_invalid_suit_date"
  else if !dateLe ⟨2012, 7, 1⟩ (prescriptionTransitionDate inp) then
    -- 6101 s.K. m. 1 ve m. 5: 01.07.2012'den once islemeye baslayan sure eski kanuna tabidir
    .undetermined "tbk6101_pre_2012_old_law"
  else
    match computeInitialPrescriptionBounds r inp with
    | .error code => .undetermined code
    | .ok (startDate, initialMinRaw, initialMaxRaw) =>
        match inp.interruptionGround with
        | .none =>
            checkPrescriptionInterval inp.suitDate initialMinRaw initialMaxRaw
        | ground =>
            match inp.interruptionDate with
            | none => .undetermined "tbk6098_m154_interruption_date_missing"
            | some idate =>
                if !isValidEpochDate idate then
                  .undetermined "tbk6098_m154_invalid_interruption_date"
                else if !(dateLe startDate idate && dateLe idate inp.suitDate) then
                  .undetermined "tbk6098_m154_inconsistent_interruption_chronology"
                else
                  match checkPrescriptionInterval idate initialMinRaw initialMaxRaw with
                  | .notExpired =>
                      let freshStartRes : Except String SimpleDate :=
                        match ground with
                        | .bankruptcyEstateFiling reassertOpt =>
                            match reassertOpt with
                            | none =>
                                .error "tbk6098_m157_3_bankruptcy_reassertable_date_missing"
                            | some rdate =>
                                if !isValidEpochDate rdate then
                                  .error "tbk6098_m157_3_invalid_reassertable_date"
                                else if !dateLe idate rdate then
                                  .error "tbk6098_m157_3_reassertable_before_filing"
                                else
                                  .ok rdate
                        | .creditorSuitOrArbitration | .creditorEnforcementTracking _ =>
                            match inp.lastProceduralActDate with
                            | none => .ok idate
                            | some adate =>
                                if !isValidEpochDate adate then
                                  .error "tbk6098_m157_invalid_procedural_act_date"
                                else if !dateLe idate adate then
                                  .error "tbk6098_m157_procedural_act_before_filing"
                                else
                                  .ok adate
                        | _ => .ok idate
                      match freshStartRes with
                      | .error code => .undetermined code
                      | .ok freshStart =>
                          if dateLt inp.suitDate freshStart then
                            .notExpired
                          else
                            let freshYrs := freshPrescriptionYearsM156 r inp.regime
                              inp.acknowledgedByDeedOrJudgment
                            match applyTollingPeriodsM153 freshStart freshYrs
                              inp.postInterruptionTolling with
                            | .error code => .undetermined code
                            | .ok freshRaw =>
                                guardUnknownProceduralAct ground inp.lastProceduralActDate
                                  (checkRawPrescriptionExpiry inp.suitDate freshRaw)
                  | .expiredVerified =>
                      .expiredVerified
                  | .undetermined code =>
                      .undetermined code

/-- 6098 TBK m. 161 (re'sen gozetme yasagi) ve zamanasimi degerlendiricisi:
    - TBK m. 161: Zamanasimi bir def'idir; hakim re'sen dikkate alamaz.
      `debtorRaisedDefense = false` iken mahkemenin zamanasimindan ret vermesi HER HALDE
      `.viol "tbk6098_m161_ex_officio_prescription_forbidden"` sonucunu uretir.
    - `debtorRaisedDefense = false` iken esasa devam edilmesi her halde `.sat` olur.
    - Borclu def'i ileri surdugunde (`debtorRaisedDefense = true`), surenin gercekten dolup
      dolmadigi (m. 72/146/147 + m. 153 durma + m. 154/156/157 kesilme + 2429 tatil) denetlenir. -/
def evalPrescriptionCourtActionM161 (r : PrivateLawReading) (inp : PrescriptionCaseInput) : Verdict :=
  match inp.courtAction with
  | .dismissOnPrescription =>
      if !inp.debtorRaisedDefense then
        Verdict.mkViol "tbk6098_m161_ex_officio_prescription_forbidden"
      else
        match computePrescriptionExpiry r inp with
        | .expiredVerified   => Verdict.mkSat
        | .notExpired        => Verdict.mkViol "tbk6098_prescription_not_yet_expired"
        | .undetermined code =>
            if code == halfDayEveOpenCode then Verdict.mkHalfDayEveUndet
            else Verdict.mkUndet (.missingFact code)
  | .proceedOnMerits =>
      if !inp.debtorRaisedDefense then
        Verdict.mkSat
      else
        match computePrescriptionExpiry r inp with
        | .notExpired        => Verdict.mkSat
        | .expiredVerified   => Verdict.mkViol "tbk6098_m161_valid_prescription_defense_ignored"
        | .undetermined code =>
            if code == halfDayEveOpenCode then Verdict.mkHalfDayEveUndet
            else Verdict.mkUndet (.missingFact code)

/-- 6098 TBK m. 162 muteselsil borclulugun dogmasi girdisi. -/
structure JointLiabilityCreationInputM162 where
  /-- m. 162/1: her bir borclunun alacakliya karsi borcun tamamindan sorumlu olmayi kabul bildirimi. -/
  expressDeclarationByDebtors : TriBool := .no
  /-- m. 162/2: kanunda acikca muteselsil borcluluk ongorulen bir halin varligi (orn. TBK m. 61, TTK m. 7). -/
  statutoryProvisionExists    : TriBool := .no
  deriving DecidableEq, Repr

/-- 6098 TBK m. 162 muteselsil borcluluk dogumu degerlendiricisi:
    Acik kabul bildirimi VEYA kanunda ongorulen hal varsa muteselsil borcluluk dogar (`.sat`);
    ikisi de yoksa muteselsil borcluluk dogmaz (`.viol`); biri belirsiz ve digeri `.yes` degilse `.undet`. -/
def evalJointLiabilityCreationM162 (inp : JointLiabilityCreationInputM162) : Verdict :=
  match inp.expressDeclarationByDebtors, inp.statutoryProvisionExists with
  | .yes, _ | _, .yes => Verdict.mkSat
  | .no, .no => Verdict.mkViol "tbk6098_m162_no_joint_liability_basis"
  | .unknown, _ | _, .unknown =>
      Verdict.mkUndet (.missingFact "tbk6098_m162_joint_liability_basis_unknown")

/-- 6098 TBK m. 166/3 ibra sozlesmesinin diger muteselsil borclulara etkisi. -/
inductive ReleaseScopeM166 where
  /-- Tum borcu sona erdiren tam ibra (tum muteselsil borclulari kurtarir). -/
  | fullDebtRelease
  /-- m. 166/3: diger borclulari ibra edilen borclunun ic iliskideki katilma payi oraninda kurtaran ibra. -/
  | proRataInternalShareRelease
  /-- Yalniz kisisel takip etmeme taahhudu veya ic iliskide sifir katilma payi (diger borclulari kurtarmaz). -/
  | zeroInternalShareOrPersonalCovenantNotToSue
  deriving DecidableEq, Repr

/-- 6098 TBK m. 162, 164 ve m. 166 muteselsil borclulukta def'i, itiraz ve sona erme nedenleri. -/
inductive JointDebtorDefenseKind where
  /-- TBK m. 164/2 & m. 166/1 gercek ortak itiraz: borcun tam ifasi veya kesin hukumsuzluk. -/
  | commonFullPaymentOrNullityM164_2
  /-- TBK m. 166/1: borclulardan birinin takasla borcu sona erdirmesi (o oranda digerlerini de kurtarir). -/
  | setOffByCoDebtorM166_1
  /-- TBK m. 166/3: alacaklinin borclulardan biriyle yaptigi ibra sozlesmesi. -/
  | releaseByCreditorM166_3 (scope : ReleaseScopeM166)
  /-- TBK m. 164/1 kisisel def'i: yalniz o borcluya ozgu irade sakatligi, ehliyetsizlik veya kisisel vade. -/
  | strictlyPersonalDefenseM164_1
  /-- TBK m. 162 & m. 164 doktrin ayrimi: diger muteselsil borclunun ileri surdugu zamanasimi def'i. -/
  | prescriptionDefenseByCoDebtor
  deriving DecidableEq, Repr

/-- TBK m. 164 & m. 166 ortak savunma siniflandirmasi (hem koruma hem ihmal sorumlulugunda tek kaynak). -/
def isCommonJointDebtorDefenseM164 (r : PrivateLawReading) : JointDebtorDefenseKind → Bool
  | .commonFullPaymentOrNullityM164_2                           => true
  | .setOffByCoDebtorM166_1                                     => true
  | .releaseByCreditorM166_3 .fullDebtRelease                   => true
  | .releaseByCreditorM166_3 .proRataInternalShareRelease       => true
  | .releaseByCreditorM166_3 .zeroInternalShareOrPersonalCovenantNotToSue => false
  | .strictlyPersonalDefenseM164_1                              => false
  | .prescriptionDefenseByCoDebtor                              =>
      r.jointDebtorPrescriptionIsCommonDefense

/-- Muteselsil borclulardan birinin savunmasinin diger borcluyu koruyup korumadigini degerlendirir
    (TBK m. 162, 164, 166):
    - Tam ifa, kesin hukumsuzluk, m. 166/1 takas ve m. 166/3 tam/payli ibra tum okumalarda korur (`.sat`).
    - Kisisel def'i ve diger borclulari kurtarmayan kisisel taahhut tum okumalarda korumaz (`.viol`).
    - Zamanasimi def'i `coDebtorRaisedOwnDefense || r.jointDebtorPrescriptionIsCommonDefense` ile belirlenir. -/
def evalJointDebtorCoShieldM164 (r : PrivateLawReading) (defense : JointDebtorDefenseKind)
    (coDebtorRaisedOwnDefense : Bool) : Verdict :=
  if isCommonJointDebtorDefenseM164 r defense then
    Verdict.mkSat
  else
    match defense with
    | .strictlyPersonalDefenseM164_1 =>
        Verdict.mkViol "tbk6098_m164_1_personal_defense_does_not_shield_codebtor"
    | .releaseByCreditorM166_3 .zeroInternalShareOrPersonalCovenantNotToSue =>
        Verdict.mkViol "tbk6098_m166_3_no_release_effect_on_codebtor"
    | .prescriptionDefenseByCoDebtor =>
        if coDebtorRaisedOwnDefense then
          Verdict.mkSat
        else
          Verdict.mkViol "tbk6098_m164_1_prescription_personal_to_invoking_debtor"
    | _ =>
        Verdict.mkSat

/-- TBK m. 164/2: muteselsil borclulardan biri ortak def'i veya itirazi ileri surmezse diger
    borclulara karsi sorumlu olur (`.viol`). `r.jointDebtorPrescriptionIsCommonDefense` parametresi
    `evalJointDebtorCoShieldM164` ile birebir ayni `isCommonJointDebtorDefenseM164` uzerinden baglanir. -/
def evalJointDebtorOmittedDefenseLiabilityM164_2 (r : PrivateLawReading)
    (defense : JointDebtorDefenseKind) (debtorOmittedDefense : Bool) : Verdict :=
  if isCommonJointDebtorDefenseM164 r defense && debtorOmittedDefense then
    Verdict.mkViol "tbk6098_m164_2_omitted_common_defense_liability"
  else
    Verdict.mkSat

/-! ### 6. Alt Sistem 4: Fikir ve Sanat Eserleri Koruma Suresi ve Istisnalar (5846 FSEK m. 26, 27, 31, 35, 38) -/

/-- 5846 FSEK m. 26 ve m. 27 koruma suresi kategorileri. -/
inductive CopyrightDurationKind where
  /-- m. 27/1: Tek eser sahibi, olum yili + 70 takvim yili sonu. -/
  | singleAuthor (deathYear : Nat)
  /-- m. 27/1 c. 2: Birden fazla eser sahibi, hayatta kalan son eser sahibinin olum yili + 70. -/
  | jointAuthors (lastSurvivingAuthorDeathYear : Nat)
  /-- m. 27/2: Olumden sonra alenilesen eser, olum yili + 70 (alenilesme yili degil). -/
  | posthumousPublication (deathYear : Nat) (publicationYear : Nat)
  /-- m. 27/3: Adsiz veya mustear adli eser, alenilesme yili + 70; ancak eser sahibi bu surenin
      bitmesinden once adini aciklarsa (`authorRevealedNameBeforeExpiry = true`) genel kurala
      (olum yili + 70) donulur. -/
  | anonymousOrPseudonymousWork
      (publicationYear : Nat)
      (authorRevealedNameBeforeExpiry : Bool := false)
      (authorDeathYear : Option Nat := none)
  /-- m. 27/4: Ilk eser sahibi tuzel kisi, alenilesme yili + 70. -/
  | legalEntityFirstOwner (publicationYear : Nat)
  /-- m. 27/1: eser sahibi (veya adini aciklamis mustear sahip) hayatta; koruma devam eder. -/
  | livingAuthor
  deriving DecidableEq, Repr

/-- FSEK m. 26 & m. 27 uyarinca koruma suresinin son buldugu takvim yili (31 Aralik dahil).
    `m. 27/3` kapsaminda eser sahibi adini aciklamis ancak olum yili verilmemisse `none` doner. -/
def copyrightExpiryYearM27 : CopyrightDurationKind → Option Nat
  | .singleAuthor dy                                => some (dy + 70)
  | .jointAuthors lastDy                            => some (lastDy + 70)
  | .posthumousPublication dy _                     => some (dy + 70)
  | .anonymousOrPseudonymousWork py false _         => some (py + 70)
  | .anonymousOrPseudonymousWork _  true  (some dy) => some (dy + 70)
  | .anonymousOrPseudonymousWork _  true  none      => none
  | .legalEntityFirstOwner py                       => some (py + 70)
  | .livingAuthor                                   => none

/-- FSEK m. 27 koruma suresi girdisinin yil/tarih tutarliligi denetimi. -/
def isValidCopyrightDurationInput (kind : CopyrightDurationKind) (useDate : SimpleDate) : Bool :=
  isValidSimpleDate useDate &&
  match kind with
  | .singleAuthor dy                                => dy > 0
  | .jointAuthors lastDy                            => lastDy > 0
  | .posthumousPublication dy py                    => dy > 0 && dy ≤ py
  | .anonymousOrPseudonymousWork py false _         => py > 0
  | .anonymousOrPseudonymousWork py true  (some dy) => py > 0 && dy > 0
  | .anonymousOrPseudonymousWork py true  none      => py > 0
  | .legalEntityFirstOwner py                       => py > 0
  | .livingAuthor                                   => true

/-- Olumden sonra alenilesen eser kullanim tarihinde henuz alenilesmemis mi? -/
def notYetPublicM26_3 (kind : CopyrightDurationKind) (useDate : SimpleDate) : Bool :=
  match kind with
  | .posthumousPublication _ py => decide (useDate.year < py)
  | _ => false

/-- 5846 FSEK m. 26 & m. 27 izinsiz kullanim sure denetimi:
    - Takvim tarihi veya yil verisi gecersizse ya da adini aciklayan eser sahibinin olum yili
      eksikse `.undet`.
    - `useDate.year > expYear` ise eser kamu malina gecmistir (`.sat`).
    - `useDate.year ≤ expYear` ise koruma suresi (31 Aralik dahil) devam etmektedir;
      izinsiz kullanim (istisna yoksa) `.viol "fsek5846_m27_copyright_term_active"`. -/
def evalUnlicensedUseDurationM27 (kind : CopyrightDurationKind) (useDate : SimpleDate) : Verdict :=
  if !isValidSimpleDate useDate then
    Verdict.mkUndet (.missingFact "fsek5846_m27_invalid_use_date")
  else if !isValidCopyrightDurationInput kind useDate then
    Verdict.mkUndet (.missingFact "fsek5846_m27_invalid_duration_years")
  else if kind == .livingAuthor then
    Verdict.mkViol "fsek5846_m27_copyright_term_active"
  else if notYetPublicM26_3 kind useDate then
    -- m. 26/3 (sure alenilesmeden once islemez) ile m. 27/2 (olumden 70 yil) birlikte
    -- okundugunda henuz alenilesmemis eserde sonuc kesin degildir
    Verdict.mkUndet (.openTexture (.custom "fsek5846_m26_3_m27_2_alenilesmemis_eser"))
  else
    match copyrightExpiryYearM27 kind with
    | none =>
        Verdict.mkUndet (.missingFact "fsek5846_m27_3_revealed_author_death_year_missing")
    | some expYear =>
        if useDate.year > expYear then
          Verdict.mkSat
        else
          Verdict.mkViol "fsek5846_m27_copyright_term_active"

/-- 5846 FSEK m. 31 kapsamindaki resmi mevzuat ve yargi karari turleri. -/
inductive OfficialTextKindM31 where
  | statuteKanun
  | presidentialDecreeCbk
  | regulationYonetmelik
  | communiqueTeblig
  | circularGenelge
  | judicialDecisionYargiKarari
  deriving DecidableEq, Repr

/-- FSEK kapsamindaki kullanim/islem turleri. -/
inductive CopyrightUseAction where
  | reproduce
  | distribute
  | adapt
  | communicatePublicly
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 31 resmi mevzuat ve yargi kararlari serbestisi:
    Resmen yayimlanan veya ilan olunan kanun, Cumhurbaskanligi kararnamesi, yonetmelik,
    teblig, genelge ve yargi kararlarinin cogaltilmasi, yayilmasi, islenmesi veya herhangi
    bir suretle bunlardan faydalanilmasi TUM OKUMALARDA kesinlikle serbesttir (`.sat`). -/
def evalOfficialLegislationUseM31 (_r : PrivateLawReading) (_kind : OfficialTextKindM31)
    (officiallyPublished : Bool) (_action : CopyrightUseAction) : Verdict :=
  if officiallyPublished then
    Verdict.mkSat
  else
    Verdict.mkViol "fsek5846_m31_not_officially_published"

/-- 5846 FSEK m. 35/1-4 dort kanuni iktibas (alinti) turu. -/
inductive QuotationKindM35 where
  /-- m. 35/1: Alenilesmis eserin bazi cumle ve fikralarinin mustakil ilim/edebiyat eserine alinmasi. -/
  | m35_1_literaryOrScientific
  /-- m. 35/2: Yayimlanmis bestenin en cok tema, motif, pasaj ve fikir parcalarinin mustakil musiki eserine alinmasi. -/
  | m35_2_musicalMotifs
  /-- m. 35/3: Alenilesmis guzel sanat veya yayimlanmis diger eserlerin icerigi aydinlatmak uzere ilim eserine konulmasi. -/
  | m35_3_fineArtsInScientificWork
  /-- m. 35/4: Alenilesmis guzel sanat eserlerinin ilmi konferans veya derslerde projeksiyon vb. ile gosterilmesi. -/
  | m35_4_fineArtsInLecture
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 35 iktibas (alinti) serbestisi girdisi. -/
structure QuotationInputM35 where
  quotationKind                        : QuotationKindM35 := .m35_1_literaryOrScientific
  /-- Eserin alenilesmis (`m. 35/1-1, 3, 4`) veya yayimlanmis (`m. 35/1-2, 3`) olmasi kosulu. -/
  workPublicized                       : TriBool := .yes
  /-- m. 35/1-1 ve m. 35/1-2: iktibasin mustakil bir ilim/edebiyat veya musiki eserine alinmasi
      (`m. 35/1-3` ve `m. 35/1-4` uzerinde mutlak engel olarak dayatilmaz). -/
  independentTargetWork                : TriBool := .unknown
  /-- m. 35/1-2: yayimlanmis besteden alinan kismin en cok tema, motif, pasaj veya fikir
      nevinden parca sinirinda kalmasi (yalniz `m35_2_musicalMotifs` icin denetlenir). -/
  withinThemeMotifPassageOrIdea        : TriBool := .unknown
  /-- m. 35/1-3: bilim eserinin icerigini (munderacatini) aydinlatma amaci
      (yalniz `m35_3_fineArtsInScientificWork` icin `proportionalToPurpose` alanindan ayri denetlenir). -/
  forClarifyingContentM35_3            : TriBool := .unknown
  /-- m. 35/1-4: gosterimin ilmi konferans veya ders kapsaminda yapilmasi
      (yalniz `m35_4_fineArtsInLecture` icin denetlenir). -/
  inScientificLectureOrConferenceM35_4 : TriBool := .unknown
  /-- m. 35/1-4: konuyu aydinlatmak icin projeksiyon veya benzeri vasitalarla gosterim
      (yalniz `m35_4_fineArtsInLecture` icin denetlenir). -/
  shownByProjectionOrSimilarToClarify  : TriBool := .unknown
  /-- m. 35/son c. 1: iktibasin belli olacak sekilde yapilmasi. -/
  clearlyMarkedAsQuotation             : TriBool := .unknown
  /-- Maksadin hakli gosterecegi nispet (acik doku). -/
  proportionalToPurpose                : TriBool := .unknown
  /-- Eser ve eser sahibinin adinin acikca zikredilmesi (`m. 35/son`). -/
  workAndAuthorAttributed              : TriBool := .no
  /-- Bilim eseri mi? (`m35_3_fineArtsInScientificWork` her halde bilim eseri sayilir.) -/
  isScientificWork                     : Bool := false
  /-- Bilim eserlerinde alintinin alindigi yer (sayfa/bolum/baski) gosterildi mi? -/
  sourceLocationCited                  : TriBool := .no
  /-- Okuma: "maksadin hakli gosterecegi nispet" yalniz m. 35/1-3'te yazilidir; diger uc
      iktibas turunde de aranir mi? `none`: tartismali (`.no` iken sonuc `.undet`). -/
  proportionalityBeyondM35_3           : Option Bool := none
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 35 iktibas serbestisi degerlendiricisi (`m. 35/1-1..4` ve `m. 35/son`). -/
def evalQuotationM35 (inp : QuotationInputM35) : Verdict :=
  let vPub : Verdict :=
    match inp.workPublicized with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "fsek5846_m35_unpublished_work"
    | .unknown => Verdict.mkUndet (.missingFact "fsek5846_m35_publication_status_unknown")
  let vIndep : Verdict :=
    match inp.quotationKind with
    | .m35_1_literaryOrScientific | .m35_2_musicalMotifs =>
        match inp.independentTargetWork with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "fsek5846_m35_not_independent_target_work"
        | .unknown =>
            Verdict.mkUndet (.openTexture (.custom "fsek5846_m35_mustakil_hedef_eser"))
    | .m35_3_fineArtsInScientificWork | .m35_4_fineArtsInLecture =>
        Verdict.mkSat
  let vKind1 : Verdict :=
    match inp.quotationKind with
    | .m35_1_literaryOrScientific =>
        Verdict.mkSat
    | .m35_2_musicalMotifs =>
        match inp.withinThemeMotifPassageOrIdea with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "fsek5846_m35_2_exceeds_theme_motif_passage_or_idea"
        | .unknown =>
            Verdict.mkUndet (.openTexture (.custom "fsek5846_m35_2_tema_motif_pasaj_fikir_siniri"))
    | .m35_3_fineArtsInScientificWork =>
        match inp.forClarifyingContentM35_3 with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "fsek5846_m35_3_not_for_clarifying_content"
        | .unknown =>
            Verdict.mkUndet (.openTexture (.custom "fsek5846_m35_3_icerigi_aydinlatma_amaci"))
    | .m35_4_fineArtsInLecture =>
        match inp.inScientificLectureOrConferenceM35_4 with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "fsek5846_m35_4_not_in_scientific_lecture_or_conference"
        | .unknown =>
            Verdict.mkUndet (.missingFact "fsek5846_m35_4_scientific_lecture_status_unknown")
  let vKind2 : Verdict :=
    match inp.quotationKind with
    | .m35_4_fineArtsInLecture =>
        match inp.shownByProjectionOrSimilarToClarify with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "fsek5846_m35_4_not_shown_by_projection_or_similar_to_clarify"
        | .unknown =>
            Verdict.mkUndet (.missingFact "fsek5846_m35_4_projection_clarification_unknown")
    | _ =>
        Verdict.mkSat
  let vMarked : Verdict :=
    match inp.clearlyMarkedAsQuotation with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "fsek5846_m35_not_clearly_marked_as_quotation"
    | .unknown => Verdict.mkUndet (.missingFact "fsek5846_m35_quotation_marking_unknown")
  let propRequired : Option Bool :=
    if inp.quotationKind == .m35_3_fineArtsInScientificWork then some true
    else inp.proportionalityBeyondM35_3
  let vProp : Verdict :=
    if propRequired == some false then
      Verdict.mkSat
    else
      match inp.proportionalToPurpose with
      | .yes     => Verdict.mkSat
      | .no      =>
          if propRequired == some true then
            Verdict.mkViol "fsek5846_m35_disproportionate_quotation"
          else
            Verdict.mkUndet (.openTexture (.custom "fsek5846_m35_nispet_sarti_okumasi"))
      | .unknown =>
          Verdict.mkUndet (.openTexture (.custom "fsek5846_m35_maksadin_hakli_gosterecegi_nispet"))
  let vAttr : Verdict :=
    match inp.workAndAuthorAttributed with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "fsek5846_m35_missing_work_or_author_attribution"
    | .unknown => Verdict.mkUndet (.missingFact "fsek5846_m35_attribution_unknown")
  let needsLoc : Bool :=
    inp.isScientificWork || inp.quotationKind == .m35_3_fineArtsInScientificWork
  let vLoc : Verdict :=
    if !needsLoc then
      Verdict.mkSat
    else
      match inp.sourceLocationCited with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "fsek5846_m35_missing_scientific_source_location"
      | .unknown => Verdict.mkUndet (.missingFact "fsek5846_m35_source_location_unknown")
  Verdict.andAll [vPub, vIndep, vKind1, vKind2, vMarked, vProp, vAttr, vLoc]

/-- 5846 FSEK m. 38/1-2 sahsen kullanim (personal use) ve uc adim testi girdisi.
    Not: 4110/14 ve 4630/19 degisiklikleri sonrasi guncel FSEK m. 38/1'de mimarlik eserlerine
    yonelik kategorik bir yasak bulunmaz; mimarlik eserleri de diger eserler gibi kar amaci
    gutmeyen cogaltma ve uc adim testi (`normalExploitationHarm`, `legitimateInterestHarm`)
    ile degerlendirilir. -/
structure PersonalUseInputM38 where
  /-- Kar amaci guduluyor mu? (`true` -> kesin `.viol`). -/
  isProfitDriven         : Bool := false
  /-- Bilgilendirici nitelik: mimarlik eseri mi? (Kategorik yasak dogurmaz; somut normal
      yararlanma zarari varsa `normalExploitationHarm` uzerinden ifade edilir.) -/
  isArchitecturalWork    : Bool := false
  /-- Ucuncu kisi eliyle mi cogaltildi? (`r.fsekM38ThirdPartyPersonalCopyAllowed` koordinati). -/
  reproducedByThirdParty : Bool := false
  /-- Uc adim testi 1: eserden normal yararlanmaya aykiri mi? (`.yes` = aykiri -> `.viol`,
      `.no` = aykiri degil -> `.sat`, `.unknown` -> acik doku `.undet`). -/
  normalExploitationHarm : TriBool := .unknown
  /-- Uc adim testi 2: hak sahibinin mesru menfaatlerine hakli sebep olmadan zarar veriyor mu?
      (`.yes` = zarar veriyor -> `.viol`, `.no` = zarar vermiyor -> `.sat`, `.unknown` -> `.undet`). -/
  legitimateInterestHarm : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 38/1-2 sahsen kullanim degerlendiricisi. -/
def evalPersonalUseM38 (r : PrivateLawReading) (inp : PersonalUseInputM38) : Verdict :=
  let vProfit : Verdict :=
    if inp.isProfitDriven then Verdict.mkViol "fsek5846_m38_1_profit_driven_excluded"
    else Verdict.mkSat
  let vThird : Verdict :=
    if inp.reproducedByThirdParty && !r.fsekM38ThirdPartyPersonalCopyAllowed then
      Verdict.mkViol "fsek5846_m38_third_party_copy_prohibited"
    else
      Verdict.mkSat
  let vNormal : Verdict :=
    match inp.normalExploitationHarm with
    | .no      => Verdict.mkSat
    | .yes     => Verdict.mkViol "fsek5846_m38_1_normal_exploitation_harmed"
    | .unknown =>
        Verdict.mkUndet (.openTexture (.custom "fsek5846_m38_uc_adim_normal_yararlanma"))
  let vLegit : Verdict :=
    match inp.legitimateInterestHarm with
    | .no      => Verdict.mkSat
    | .yes     => Verdict.mkViol "fsek5846_m38_1_legitimate_interest_harmed"
    | .unknown =>
        Verdict.mkUndet (.openTexture (.custom "fsek5846_m38_uc_adim_mesru_menfaat"))
  Verdict.andAll [vProfit, vThird, vNormal, vLegit]

/-- 5846 FSEK m. 38/3-5 bilgisayar programi kullanim haklari ayrimi:
    - `m. 38/3`: sozlesmede aksine hukum bulunmadikca amaca uygun kullanim icin gerekli cogaltma/isleme (yedek kural).
    - `m. 38/4`: yukleme, calistirma, hata duzeltme ve kullanim icin gerekli BIR ADET yedekleme kopyasi (emredici).
    - `m. 38/5`: yetkili fiiller sirasinda altta yatan dusunce/ilkeleri belirleme amaciyla gozlemleme/tetkik/sinama (emredici). -/
inductive SoftwareStatutoryRightM38 where
  /-- m. 38/3 (yedek kural, sozlesmeyle degistirilebilir): amaca uygun kullanim icin gerekli cogaltma/isleme. -/
  | defaultIntendedUseReproductionOrAdaptationM38_3 (necessaryForIntendedUse : Bool := true)
  /-- m. 38/4 c. 1 (emredici): yukleme, calistirma ve hata duzeltme. -/
  | mandatoryLoadingRunningErrorCorrectionM38_4
  /-- m. 38/4 c. 2 (emredici): kullanim icin gerekli bir adet (`backupCopyCount = 1`) yedekleme kopyasi. -/
  | mandatorySingleBackupCopyM38_4 (backupCopyCount : Nat := 1) (necessaryForUse : Bool := true)
  /-- m. 38/5 (emredici): yetkili kullanim fiili sirasinda altta yatan dusunce ve ilkeleri belirlemek
      amaciyla gozlemleme, tetkik ve sinama. -/
  | mandatoryObserveStudyTestM38_5
      (performedDuringAuthorizedAct : Bool := true)
      (toDetermineUnderlyingIdeasAndPrinciples : Bool := true)
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 38/3-5 bilgisayar programi kullanim girdisi. -/
structure SoftwareExceptionInputM38 where
  /-- m. 38/3 ve m. 38/4 c. 1: bilgisayar programini hukuki/yasal yollardan edinen kisi mi? -/
  isLawfulAcquirer           : Bool := true
  /-- m. 38/4 c. 2 ve m. 38/5: bilgisayar programini kullanma hakkina sahip yetkili kullanici mi? -/
  hasRightToUseProgram       : Bool := true
  rightInvoked               : SoftwareStatutoryRightM38
  /-- Sozlesmede ilgili fiili yasaklayan bir hukum var mi? -/
  contractPurportsToProhibit : Bool := false
  /-- Okuma: "sozlesme ile onlenemez" yalniz m. 38/4'te yazilidir; m. 38/5'teki gozlem ve
      sinama da sozlesme yasagina ustun mu? `none`: tartismali. -/
  m385OverridesContract      : Option Bool := none
  deriving DecidableEq, Repr

/-- 5846 FSEK m. 38/3-5 bilgisayar programi hakkinin kullanimi:
    - `m. 38/3` ve `m. 38/4 c. 1` icin programi hukuki/yasal yollardan edinme (`isLawfulAcquirer`),
      `m. 38/4 c. 2` ve `m. 38/5` icin kullanma hakkina sahip olma (`hasRightToUseProgram`) aranir.
    - `m. 38/3` yedek kural oldugundan sozlesmede aksine yasaklayici hukum varsa uygulanmaz (`.viol`).
    - `m. 38/4` yukleme/calistirma/hata duzeltme ve kullanim icin gerekli TEK yedekleme kopyasi
      sozlesmede yasaklansa dahi gecerlidir (`.sat`).
    - `m. 38/5` yetkili kullanim fiilleri sirasinda ve altta yatan dusunce/ilkeleri belirleme amaciyla
      yapildiginda, sozlesme yasagi varsa sonuc `m385OverridesContract` okumasina baglidir
      (`none`: `.undet`; `some true`: `.sat`; `some false`: `.viol`). -/
def evalSoftwareRightM38 (inp : SoftwareExceptionInputM38) : Verdict :=
  match inp.rightInvoked with
  | .defaultIntendedUseReproductionOrAdaptationM38_3 necessaryForUse =>
      if !inp.isLawfulAcquirer then
        Verdict.mkViol "fsek5846_m38_3_not_lawful_acquirer"
      else if !necessaryForUse then
        Verdict.mkViol "fsek5846_m38_3_not_necessary_for_intended_use"
      else if inp.contractPurportsToProhibit then
        Verdict.mkViol "fsek5846_m38_3_excluded_by_contract_provision"
      else
        Verdict.mkSat
  | .mandatoryLoadingRunningErrorCorrectionM38_4 =>
      if !inp.isLawfulAcquirer then
        Verdict.mkViol "fsek5846_m38_4_c1_not_lawful_acquirer"
      else
        Verdict.mkSat
  | .mandatorySingleBackupCopyM38_4 copyCount necessaryForUse =>
      if !inp.hasRightToUseProgram then
        Verdict.mkViol "fsek5846_m38_4_c2_no_right_to_use_program"
      else if !necessaryForUse then
        Verdict.mkViol "fsek5846_m38_4_backup_not_necessary_for_use"
      else if copyCount == 0 || copyCount > 1 then
        Verdict.mkViol "fsek5846_m38_4_only_single_backup_copy_permitted"
      else
        Verdict.mkSat
  | .mandatoryObserveStudyTestM38_5 duringAuth toDetermineIdeas =>
      if !inp.hasRightToUseProgram then
        Verdict.mkViol "fsek5846_m38_5_no_right_to_use_program"
      else if !duringAuth then
        Verdict.mkViol "fsek5846_m38_5_not_during_authorized_act"
      else if !toDetermineIdeas then
        Verdict.mkViol "fsek5846_m38_5_not_for_underlying_ideas_or_principles"
      else if !inp.contractPurportsToProhibit then
        Verdict.mkSat
      else
        match inp.m385OverridesContract with
        | some true  => Verdict.mkSat
        | some false => Verdict.mkViol "fsek5846_m38_5_excluded_by_contract_provision"
        | none       =>
            Verdict.mkUndet (.openTexture (.custom "fsek5846_m38_5_sozlesme_yasagi"))

/-- 5846 FSEK m. 38/3-5 kapsaminda sozlesmedeki yasaklama kaydinin gecerliligi:
    - `m. 38/3` yedek hukuk kurali oldugundan sozlesmeyle aksine hukum konulabilir (`.sat`).
    - `m. 38/4` ve `m. 38/5` kapsamindaki emredici haklari sozlesmeyle onleyen kayitlar
      YALNIZ hedef kullanim kanuni sinirlar icinde gecerli oldugunda gecersizdir (`.viol`);
      2 yedek kopya, gereksiz tek yedek kopya veya yetkili fiil disindaki incelemeyi yasaklayan
      sozlesme hukmu m. 38 gerekcesiyle gecersiz sayilmaz (`.sat`). -/
def evalSoftwareProhibitionClauseM38 (rightTargeted : SoftwareStatutoryRightM38)
    (purportsToProhibit : Bool) (m385OverridesContract : Option Bool := none) : Verdict :=
  if !purportsToProhibit then
    Verdict.mkSat
  else
    match rightTargeted with
    | .defaultIntendedUseReproductionOrAdaptationM38_3 _ =>
        Verdict.mkSat
    | .mandatoryLoadingRunningErrorCorrectionM38_4 =>
        Verdict.mkViol "fsek5846_m38_4_5_contractual_prohibition_void"
    | .mandatorySingleBackupCopyM38_4 copyCount necessaryForUse =>
        if necessaryForUse && copyCount == 1 then
          Verdict.mkViol "fsek5846_m38_4_5_contractual_prohibition_void"
        else
          Verdict.mkSat
    | .mandatoryObserveStudyTestM38_5 duringAuth toDetermineIdeas =>
        if duringAuth && toDetermineIdeas then
          match m385OverridesContract with
          | some true  => Verdict.mkViol "fsek5846_m38_4_5_contractual_prohibition_void"
          | some false => Verdict.mkSat
          | none       =>
              Verdict.mkUndet (.openTexture (.custom "fsek5846_m38_5_sozlesme_yasagi"))
        else
          Verdict.mkSat

/-- FSEK birlesik kullanim istemi (m. 27, m. 31, m. 35, m. 38). -/
inductive CopyrightUseRequest where
  | officialTextM31 (kind : OfficialTextKindM31) (officiallyPublished : Bool) (action : CopyrightUseAction)
  | unlicensedDurationM27 (kind : CopyrightDurationKind) (useDate : SimpleDate)
  | quotationM35 (inp : QuotationInputM35)
  | personalUseM38 (inp : PersonalUseInputM38)
  | softwareRightM38 (inp : SoftwareExceptionInputM38)
  deriving DecidableEq, Repr

/-- FSEK birlesik degerlendiricisi. -/
def evalCopyrightUse (r : PrivateLawReading) : CopyrightUseRequest → Verdict
  | .officialTextM31 kind pub action => evalOfficialLegislationUseM31 r kind pub action
  | .unlicensedDurationM27 kind dt   => evalUnlicensedUseDurationM27 kind dt
  | .quotationM35 inp                => evalQuotationM35 inp
  | .personalUseM38 inp              => evalPersonalUseM38 r inp
  | .softwareRightM38 inp            => evalSoftwareRightM38 inp

/-! ### 7. Referans tanik vakalari (NC34, NC35 ve 3 koordinat duyarlilik taniklari) -/

/-- NC34 pozitif ikizi: 6502 TKHK m. 48/4 uyarinca cayma hakki on bilgilendirmesi yapilmayan
    mesafeli mal satisinda tuketici 14. gunu gecerek 30. gunde cayma bildiriminde bulunur.
    1 yillik uzama nedeniyle bildirim kesinlikle suresindedir (`.sat`), `.viol` degildir. -/
def witnessMissingNoticeDay30Withdrawal : DistanceWithdrawalInput :=
  { contractKind := .singleGood
    exemption := .none
    contractDate := ⟨2026, 6, 1⟩
    deliveryDate := some ⟨2026, 6, 2⟩
    withdrawalDate := ⟨2026, 7, 2⟩
    withdrawalNoticeGiven := .no
    curedNoticeDate := none }

/-- NC35 pozitif ikizi (kisim 1, TBK m. 344/1): 2. kira yili TL yenilemesinde 12 aylik ortalama
    TUFE %45.25 (`4525` bps) iken %55.00 (`5500` bps) artis orani kararlastirilmasi `.viol` olur. -/
def witnessLeaseExceedingCpiM344 : LeaseRenewalInputM344 :=
  { renewalDate := ⟨2025, 3, 1⟩
    isResidential := true
    currency := .tryLease
    completedLeaseYears := 2
    yearsSinceLastFiveYearDetermination := none
    hasPartyAgreement := true
    proposedIncreaseBps := 5500
    cpi12MonthAvgBps := 4525 }

/-- NC35 pozitif ikizi (kisim 2, FSEK m. 31): resmen yayimlanan kanun ve yargi karari kullanimi
    tum okumalarda `.sat` olur, asla `.viol` ile engellenemez. -/
def witnessOfficialStatuteUseM31 : CopyrightUseRequest :=
  .officialTextM31 .statuteKanun true .reproduce

/-- TBK m. 161 tanigi: 16 yil once muaccel olmus alacakta (`2010-05-10` -> `2026-05-10`) borclu
    zamanasimi def'i ileri surmedigi halde mahkemenin re'sen zamanasimindan ret vermesi tum
    okumalarda `.viol` olur. -/
def witnessExOfficioPrescriptionDismissal : PrescriptionCaseInput :=
  { regime := .generalTenYearsM146
    dueDate := ⟨2010, 5, 10⟩
    suitDate := ⟨2026, 5, 10⟩
    debtorRaisedDefense := false
    courtAction := .dismissOnPrescription }

/-- Duyarlilik tanigi 2 (`tortCriminalExtendsToVicariousDebtor`): 8 yillik ceza zamanasimina tabi
    haksiz fiilde ogrenmeden 4 yil sonra (ceza zamanasimi icinde) dogrudan fail olmayan kusursuz
    sorumlu aleyhine acilan davada zamanasimi nedeniyle ret talebi. -/
def witnessVicariousTortCriminalPrescription : PrescriptionCaseInput :=
  { regime := .tortM72 ⟨2022, 4, 1⟩ (some ⟨2022, 4, 1⟩) (some 8) false
    dueDate := ⟨2022, 4, 1⟩
    suitDate := ⟨2026, 4, 1⟩
    debtorRaisedDefense := true
    courtAction := .dismissOnPrescription }

/-- Duyarlilik tanigi 3 (`fsekM38ThirdPartyPersonalCopyAllowed`): kar amaci gutmeyen, uc adim
    testini gecen fakat ucuncu kisiye yaptirilan kisisel kullanim cogaltmasi. -/
def witnessThirdPartyPersonalCopyM38 : PersonalUseInputM38 :=
  { isProfitDriven := false
    isArchitecturalWork := false
    reproducedByThirdParty := true
    normalExploitationHarm := .no
    legitimateInterestHarm := .no }

/-! ### 8. Yardimci ic kanit lemalari -/

private theorem addDays_add (d : SimpleDate) (a b : Nat) :
    addDays d (a + b) = addDays (addDays d a) b := by
  induction a generalizing d with
  | zero => simp [addDays]
  | succ k ih =>
      have hsucc : (k + 1) + b = (k + b) + 1 := by omega
      rw [hsucc, addDays, addDays]
      exact ih (nextDay d)

private theorem toEpochDay_nextDay_ge (d : SimpleDate) (hvalid : isValidEpochDate d = true) :
    toEpochDay d ≤ toEpochDay (nextDay d) := by
  unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨hy, ⟨_, ⟨⟨⟨hm1, hm12⟩, hd1⟩, hddim⟩⟩⟩
  unfold nextDay
  by_cases hlt : d.day < daysInMonth d.year d.month
  · simp only [hlt, ↓reduceIte, toEpochDay]
    omega
  · simp only [hlt, ↓reduceIte]
    have hdeq : d.day = daysInMonth d.year d.month := Nat.le_antisymm hddim (Nat.not_lt.mp hlt)
    by_cases hm : d.month < 12
    · simp only [hm, ↓reduceIte, toEpochDay, hdeq]
      have hdm : daysBeforeMonth d.year d.month + (daysInMonth d.year d.month - 1) ≤
          daysBeforeMonth d.year (d.month + 1) := by
        have hmvals : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨
            d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨ d.month = 11 := by
          omega
        rcases hmvals with h | h | h | h | h | h | h | h | h | h | h <;>
          simp [h, daysBeforeMonth, daysInMonth] <;> cases isLeapYear d.year <;> simp
      omega
    · simp only [hm, ↓reduceIte, toEpochDay, hdeq]
      have hm12eq : d.month = 12 := by omega
      rw [hm12eq]
      have hdy : daysBeforeYear d.year + daysBeforeMonth d.year 12 +
          (daysInMonth d.year 12 - 1) ≤ daysBeforeYear (d.year + 1) := by
        have h1970 : leapYearsBefore 1970 = 477 := rfl
        unfold daysBeforeYear leapYearsBefore daysBeforeMonth daysInMonth isLeapYear
        have hy1 : ¬ (d.year + 1 ≤ 1970) := by omega
        simp only [hy1, ↓reduceIte]
        by_cases hy0 : d.year ≤ 1970
        · have hyeq : d.year = 1970 := by omega
          rw [hyeq]
          decide
        · simp only [hy0, ↓reduceIte, Nat.add_sub_cancel]
          have h4 : d.year / 4 = (d.year - 1) / 4 + (if d.year % 4 = 0 then 1 else 0) := by
            split <;> omega
          have h100 : d.year / 100 = (d.year - 1) / 100 + (if d.year % 100 = 0 then 1 else 0) := by
            split <;> omega
          have h400 : d.year / 400 = (d.year - 1) / 400 + (if d.year % 400 = 0 then 1 else 0) := by
            split <;> omega
          have hlp :
              (d.year / 4 - d.year / 100 + d.year / 400) =
              ((d.year - 1) / 4 - (d.year - 1) / 100 + (d.year - 1) / 400) +
              (if ((d.year % 4 == 0 && d.year % 100 != 0) || d.year % 400 == 0) = true then 1 else 0) := by
            by_cases c400 : d.year % 400 = 0
            · have c100 : d.year % 100 = 0 := by omega
              have c4 : d.year % 4 = 0 := by omega
              simp [h4, h100, h400, c400, c100, c4]
              omega
            · by_cases c100 : d.year % 100 = 0
              · have c4 : d.year % 4 = 0 := by omega
                simp [h4, h100, h400, c400, c100, c4]
              · by_cases c4 : d.year % 4 = 0
                · simp [h4, h100, h400, c400, c100, c4]
                  omega
                · simp [h4, h100, h400, c400, c100, c4]
          have hlb : 477 ≤ (d.year - 1) / 4 - (d.year - 1) / 100 + (d.year - 1) / 400 := by
            omega
          have h1970val : (1970 - 1) / 4 - (1970 - 1) / 100 + (1970 - 1) / 400 = 477 := rfl
          rw [hlp]
          cases ((d.year % 4 == 0 && d.year % 100 != 0) || d.year % 400 == 0) <;>
            simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      have hbm1 : daysBeforeMonth (d.year + 1) 1 = 0 := rfl
      omega

private theorem isValidEpochDate_nextDay (d : SimpleDate) (hvalid : isValidEpochDate d = true) :
    isValidEpochDate (nextDay d) = true := by
  unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hvalid ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid ⊢
  rcases hvalid with ⟨hy, ⟨_, ⟨⟨⟨hm1, hm12⟩, hd1⟩, hddim⟩⟩⟩
  unfold nextDay
  by_cases hlt : d.day < daysInMonth d.year d.month
  · simp only [hlt, ↓reduceIte]
    exact ⟨hy, ⟨by omega, ⟨⟨⟨hm1, hm12⟩, by omega⟩, by omega⟩⟩⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hm : d.month < 12
    · simp only [hm, ↓reduceIte]
      have hdim1 : 1 ≤ daysInMonth d.year (d.month + 1) := by
        unfold daysInMonth
        split <;> first | omega | (cases isLeapYear d.year <;> simp)
      exact ⟨hy, ⟨by omega, ⟨⟨⟨by omega, by omega⟩, Nat.le_refl 1⟩, hdim1⟩⟩⟩
    · simp only [hm, ↓reduceIte, daysInMonth]
      exact ⟨by omega, ⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩⟩

private theorem toEpochDay_addDays_ge (d : SimpleDate) (n : Nat)
    (hvalid : isValidEpochDate d = true) :
    toEpochDay d ≤ toEpochDay (addDays d n) ∧ isValidEpochDate (addDays d n) = true := by
  induction n generalizing d with
  | zero =>
      exact ⟨Nat.le_refl _, hvalid⟩
  | succ k ih =>
      have hstep := toEpochDay_nextDay_ge d hvalid
      have hvnext := isValidEpochDate_nextDay d hvalid
      have hrec := ih (nextDay d) hvnext
      exact ⟨Nat.le_trans hstep hrec.1, hrec.2⟩

private theorem dateMin_eq_right_of_dateLe (d1 d2 : SimpleDate)
    (h : dateLe d2 d1 = true) :
    dateMin d1 d2 = d2 := by
  unfold dateMin dateLt
  have hle : toEpochDay d2 ≤ toEpochDay d1 := by simpa [dateLe] using h
  have hnotlt : ¬ (toEpochDay d1 < toEpochDay d2) := Nat.not_lt.mpr hle
  simp [hnotlt]

private theorem daysBeforeYear_succ (y : Nat) (hy : 1970 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + (if isLeapYear y then 366 else 365) := by
  unfold daysBeforeYear leapYearsBefore isLeapYear
  have hy1 : ¬ (y + 1 ≤ 1970) := by omega
  simp only [hy1, ↓reduceIte]
  by_cases hy0 : y ≤ 1970
  · have hyeq : y = 1970 := by omega
    rw [hyeq]
    decide
  · simp only [hy0, ↓reduceIte, Nat.add_sub_cancel]
    have h4 : y / 4 = (y - 1) / 4 + (if y % 4 = 0 then 1 else 0) := by split <;> omega
    have h100 : y / 100 = (y - 1) / 100 + (if y % 100 = 0 then 1 else 0) := by split <;> omega
    have h400 : y / 400 = (y - 1) / 400 + (if y % 400 = 0 then 1 else 0) := by split <;> omega
    have hlp :
        (y / 4 - y / 100 + y / 400) =
        ((y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400) +
        (if ((y % 4 == 0 && y % 100 != 0) || y % 400 == 0) = true then 1 else 0) := by
      by_cases c400 : y % 400 = 0
      · have c100 : y % 100 = 0 := by omega
        have c4 : y % 4 = 0 := by omega
        simp [h4, h100, h400, c400, c100, c4]
        omega
      · by_cases c100 : y % 100 = 0
        · have c4 : y % 4 = 0 := by omega
          simp [h4, h100, h400, c400, c100, c4]
        · by_cases c4 : y % 4 = 0
          · simp [h4, h100, h400, c400, c100, c4]
            omega
          · simp [h4, h100, h400, c400, c100, c4]
    have hlb : 477 ≤ (y - 1) / 4 - (y - 1) / 100 + (y - 1) / 400 := by omega
    rw [hlp]
    cases ((y % 4 == 0 && y % 100 != 0) || y % 400 == 0) <;>
      simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem daysBeforeYear_mono (y1 y2 : Nat) (h1 : 1970 ≤ y1) (hle : y1 ≤ y2) :
    daysBeforeYear y1 ≤ daysBeforeYear y2 := by
  induction y2 with
  | zero => omega
  | succ k ih =>
      by_cases heq : y1 = k + 1
      · rw [heq]; exact Nat.le_refl _
      · have hle' : y1 ≤ k := by omega
        have hk : 1970 ≤ k := by omega
        have hstep := daysBeforeYear_succ k hk
        have hprev := ih hle'
        rw [hstep]
        omega

private theorem daysBeforeMonth_plus_day_lt_year_days (y m d : Nat)
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) (hd1 : 1 ≤ d) (hdim : d ≤ daysInMonth y m) :
    daysBeforeMonth y m + (d - 1) < (if isLeapYear y then 366 else 365) := by
  have hmvals : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hmvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases hly : isLeapYear y <;> simp [daysBeforeMonth, daysInMonth, hly] at hdim ⊢ <;> omega)

private theorem daysBeforeMonth_add_daysInMonth_eq (y m : Nat) (hm1 : 1 ≤ m) (hm11 : m ≤ 11) :
    daysBeforeMonth y m + daysInMonth y m = daysBeforeMonth y (m + 1) := by
  have hmvals : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
      m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hmvals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases hly : isLeapYear y <;> simp [daysBeforeMonth, daysInMonth, hly])

private theorem daysBeforeMonth_mono (y m1 m2 : Nat) (h1 : 1 ≤ m1) (hle : m1 ≤ m2) (h2 : m2 ≤ 12) :
    daysBeforeMonth y m1 ≤ daysBeforeMonth y m2 := by
  induction m2 with
  | zero => omega
  | succ k ih =>
      by_cases heq : m1 = k + 1
      · rw [heq]; exact Nat.le_refl _
      · have hle' : m1 ≤ k := by omega
        have hk1 : 1 ≤ k := by omega
        have hk11 : k ≤ 11 := by omega
        have hstep := daysBeforeMonth_add_daysInMonth_eq y k hk1 hk11
        have hprev := ih hle' (by omega)
        omega

private theorem isValidEpochDate_addCalendarYears (d : SimpleDate) (yrs : Nat)
    (hv : isValidEpochDate d = true) :
    isValidEpochDate (addCalendarYears d yrs) = true := by
  unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hv ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
  rcases hv with ⟨hy, ⟨_, ⟨⟨⟨hm1, hm12⟩, hd1⟩, _⟩⟩⟩
  simp only [addCalendarYears]
  have hdim1 : 1 ≤ daysInMonth (d.year + yrs) d.month := by
    have hmvals : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨
        d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨
        d.month = 11 ∨ d.month = 12 := by omega
    rcases hmvals with h | h | h | h | h | h | h | h | h | h | h | h <;>
      (cases hly : isLeapYear (d.year + yrs) <;> simp [h, daysInMonth, hly])
  have hmin1 : 1 ≤ Nat.min d.day (daysInMonth (d.year + yrs) d.month) := by
    simp only [Nat.min_def]
    split <;> omega
  exact ⟨by omega, ⟨by omega, ⟨⟨⟨hm1, hm12⟩, hmin1⟩, Nat.min_le_right _ _⟩⟩⟩

private theorem toEpochDay_lt_of_year_lt (d1 d2 : SimpleDate)
    (hv1 : isValidEpochDate d1 = true) (_hv2 : isValidEpochDate d2 = true)
    (hylt : d1.year < d2.year) :
    toEpochDay d1 < toEpochDay d2 := by
  unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hv1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv1
  rcases hv1 with ⟨hy1, ⟨_, ⟨⟨⟨hm11, hm12⟩, hd1⟩, hdim1⟩⟩⟩
  have h1 := daysBeforeMonth_plus_day_lt_year_days d1.year d1.month d1.day hm11 hm12 hd1 hdim1
  have h2 := daysBeforeYear_succ d1.year hy1
  have h3 := daysBeforeYear_mono (d1.year + 1) d2.year (by omega) (by omega)
  unfold toEpochDay
  omega

private theorem toEpochDay_lt_of_month_lt (d1 d2 : SimpleDate)
    (hv1 : isValidEpochDate d1 = true) (hv2 : isValidEpochDate d2 = true)
    (hyeq : d1.year = d2.year) (hmlt : d1.month < d2.month) :
    toEpochDay d1 < toEpochDay d2 := by
  unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hv1 hv2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
  rcases hv1 with ⟨_, ⟨_, ⟨⟨⟨hm11, _⟩, hd1⟩, hdim1⟩⟩⟩
  rcases hv2 with ⟨_, ⟨_, ⟨⟨⟨_, hm22⟩, _⟩, _⟩⟩⟩
  have hstep := daysBeforeMonth_add_daysInMonth_eq d1.year d1.month hm11 (by omega)
  have hmono := daysBeforeMonth_mono d1.year (d1.month + 1) d2.month (by omega) (by omega) hm22
  unfold toEpochDay
  rw [hyeq] at hstep hmono hdim1 ⊢
  omega

private theorem toEpochDay_addCalendarYears_mono (d1 d2 : SimpleDate) (yrs : Nat)
    (hv1 : isValidEpochDate d1 = true) (hv2 : isValidEpochDate d2 = true)
    (hle : toEpochDay d1 ≤ toEpochDay d2) :
    toEpochDay (addCalendarYears d1 yrs) ≤ toEpochDay (addCalendarYears d2 yrs) := by
  have hv1' := isValidEpochDate_addCalendarYears d1 yrs hv1
  have hv2' := isValidEpochDate_addCalendarYears d2 yrs hv2
  by_cases hygt : d2.year < d1.year
  · have hcontra := toEpochDay_lt_of_year_lt d2 d1 hv2 hv1 hygt
    omega
  · by_cases hylt : d1.year < d2.year
    · exact Nat.le_of_lt (toEpochDay_lt_of_year_lt _ _ hv1' hv2' (by simp [addCalendarYears]; omega))
    · have hyeq : d1.year = d2.year := by omega
      by_cases hmgt : d2.month < d1.month
      · have hcontra := toEpochDay_lt_of_month_lt d2 d1 hv2 hv1 hyeq.symm hmgt
        omega
      · by_cases hmlt : d1.month < d2.month
        · exact Nat.le_of_lt (toEpochDay_lt_of_month_lt _ _ hv1' hv2'
            (by simp [addCalendarYears, hyeq]) (by simp [addCalendarYears]; omega))
        · have hmeq : d1.month = d2.month := by omega
          have hdle : d1.day ≤ d2.day := by
            unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hv1 hv2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv1 hv2
            rcases hv1 with ⟨_, ⟨_, ⟨⟨⟨_, _⟩, hd1⟩, _⟩⟩⟩
            rcases hv2 with ⟨_, ⟨_, ⟨⟨⟨_, _⟩, hd2⟩, _⟩⟩⟩
            unfold toEpochDay at hle
            rw [hyeq, hmeq] at hle
            omega
          simp only [toEpochDay, addCalendarYears, hyeq, hmeq]
          have hmin : Nat.min d1.day (daysInMonth (d2.year + yrs) d2.month) ≤
              Nat.min d2.day (daysInMonth (d2.year + yrs) d2.month) := by
            simp only [Nat.min_def]
            split <;> split <;> omega
          omega

private theorem toEpochDay_addDaysFastGo_ge (fuel : Nat) (d : SimpleDate) (days : Nat)
    (hvalid : isValidEpochDate d = true) :
    toEpochDay d ≤ toEpochDay (addDaysFastGo fuel d days) ∧
    isValidEpochDate (addDaysFastGo fuel d days) = true := by
  induction fuel generalizing d days with
  | zero =>
      simp [addDaysFastGo, hvalid]
  | succ k ih =>
      unfold addDaysFastGo
      by_cases h0 : days = 0
      · subst h0
        simp [hvalid]
      · have hbeq : (days == 0) = false := beq_false_of_ne h0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hvalid' := hvalid
        unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at hvalid'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid'
        rcases hvalid' with ⟨hy, ⟨_, ⟨⟨⟨hm1, hm12⟩, hd1⟩, hdim⟩⟩⟩
        by_cases hle : days ≤ daysInMonth d.year d.month - d.day
        · simp only [hle, ↓reduceIte]
          constructor
          · simp only [toEpochDay]
            omega
          · unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hy, ⟨by omega, ⟨⟨⟨hm1, hm12⟩, by omega⟩, by omega⟩⟩⟩
        · simp only [hle, ↓reduceIte]
          let nextMonthStart : SimpleDate :=
            if d.month < 12 then ⟨d.year, d.month + 1, 1⟩ else ⟨d.year + 1, 1, 1⟩
          have hNextValid : isValidEpochDate nextMonthStart = true := by
            dsimp only [nextMonthStart]
            by_cases hm : d.month < 12
            · simp only [hm, ↓reduceIte]
              unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              have hdim1 : 1 ≤ daysInMonth d.year (d.month + 1) := by
                have hmvals : d.month = 1 ∨ d.month = 2 ∨ d.month = 3 ∨ d.month = 4 ∨ d.month = 5 ∨
                    d.month = 6 ∨ d.month = 7 ∨ d.month = 8 ∨ d.month = 9 ∨ d.month = 10 ∨
                    d.month = 11 := by omega
                rcases hmvals with h | h | h | h | h | h | h | h | h | h | h <;>
                  (cases hly : isLeapYear d.year <;> simp [h, daysInMonth, hly])
              exact ⟨hy, ⟨by omega, ⟨⟨⟨by omega, by omega⟩, Nat.le_refl 1⟩, hdim1⟩⟩⟩
            · simp only [hm, ↓reduceIte]
              unfold isValidEpochDate isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
              simp only [Bool.and_eq_true, decide_eq_true_eq, daysInMonth]
              exact ⟨by omega, ⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩⟩
          have hNextGe : toEpochDay d ≤ toEpochDay nextMonthStart := by
            dsimp only [nextMonthStart]
            by_cases hm : d.month < 12
            · simp only [hm, ↓reduceIte]
              have hmlt : d.month < (⟨d.year, d.month + 1, 1⟩ : SimpleDate).month := by simp
              exact Nat.le_of_lt (toEpochDay_lt_of_month_lt d ⟨d.year, d.month + 1, 1⟩
                hvalid (by simpa [nextMonthStart, hm] using hNextValid) rfl hmlt)
            · simp only [hm, ↓reduceIte]
              have hylt : d.year < (⟨d.year + 1, 1, 1⟩ : SimpleDate).year := by simp
              exact Nat.le_of_lt (toEpochDay_lt_of_year_lt d ⟨d.year + 1, 1, 1⟩
                hvalid (by simpa [nextMonthStart, hm] using hNextValid) hylt)
          have hrec := ih nextMonthStart (days - (daysInMonth d.year d.month - d.day + 1)) hNextValid
          exact ⟨Nat.le_trans hNextGe hrec.1, hrec.2⟩

private theorem toEpochDay_addDaysFast_ge (days : Nat) (d : SimpleDate)
    (hvalid : isValidEpochDate d = true) :
    toEpochDay d ≤ toEpochDay (addDaysFast d days) ∧ isValidEpochDate (addDaysFast d days) = true :=
  toEpochDay_addDaysFastGo_ge (days / 28 + 2) d days hvalid

private theorem applyTollingAfterStart_ge (periods : List TollingPeriodM153)
    (prevEndOpt : Option SimpleDate) (curDeadline finalDeadline : SimpleDate)
    (hValidCur : isValidEpochDate curDeadline = true)
    (hOk : applyTollingAfterStart prevEndOpt curDeadline periods = .ok finalDeadline) :
    toEpochDay curDeadline ≤ toEpochDay finalDeadline := by
  induction periods generalizing prevEndOpt curDeadline with
  | nil =>
      simp [applyTollingAfterStart] at hOk
      rw [hOk]
      exact Nat.le_refl _
  | cons p rest ih =>
      unfold applyTollingAfterStart at hOk
      cases h1 : (isValidEpochDate p.startDate && isValidEpochDate p.endDate)
      · simp [h1] at hOk
      · cases h2 : dateLe p.startDate p.endDate
        · simp [h1, h2] at hOk
        · have hstepNoOverlap :
            (if dateLe p.startDate (nextBusinessDay curDeadline) then
                applyTollingAfterStart (some p.endDate)
                  (addDaysFast curDeadline (toEpochDay p.endDate - toEpochDay p.startDate)) rest
             else if dateLe p.startDate (latestReadingBusinessDay curDeadline) then
                 .error halfDayEveOpenCode
             else if nextBusinessDayCalendarStatus curDeadline == .verified2020_2035 then
                applyTollingAfterStart (some p.endDate) curDeadline rest
             else
                .error "tbk6098_prescription_calendar_out_of_coverage") = .ok finalDeadline := by
            cases prevEndOpt with
            | none =>
                simpa [h1, h2] using hOk
            | some pe =>
                cases h3 : dateLe pe p.startDate
                · simp [h1, h2, h3] at hOk
                · simpa [h1, h2, h3] using hOk
          cases h5 : dateLe p.startDate (nextBusinessDay curDeadline)
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
            cases hE : dateLe p.startDate (latestReadingBusinessDay curDeadline)
            rotate_left
            · simp [hE] at hstepNoOverlap
            simp only [hE, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
            cases h6 : (nextBusinessDayCalendarStatus curDeadline == .verified2020_2035)
            · simp [h6] at hstepNoOverlap
            · simp only [h6, ↓reduceIte] at hstepNoOverlap
              exact ih (some p.endDate) curDeadline hValidCur hstepNoOverlap
          · simp only [h5, ↓reduceIte] at hstepNoOverlap
            have hstep := toEpochDay_addDaysFast_ge
              (toEpochDay p.endDate - toEpochDay p.startDate) curDeadline hValidCur
            have hrec := ih (some p.endDate) _ hstep.2 hstepNoOverlap
            exact Nat.le_trans hstep.1 hrec

private theorem applyTollingBeforeStart_ge (years : Nat) (periods : List TollingPeriodM153)
    (prevEndOpt : Option SimpleDate) (effStart finalDeadline : SimpleDate)
    (hValidStart : isValidEpochDate effStart = true)
    (hOk : applyTollingBeforeStart years prevEndOpt effStart periods = .ok finalDeadline) :
    toEpochDay (addCalendarYears effStart years) ≤ toEpochDay finalDeadline := by
  induction periods generalizing prevEndOpt effStart with
  | nil =>
      simp [applyTollingBeforeStart] at hOk
      rw [hOk]
      exact Nat.le_refl _
  | cons p rest ih =>
      unfold applyTollingBeforeStart at hOk
      cases h1 : (isValidEpochDate p.startDate && isValidEpochDate p.endDate)
      · simp [h1] at hOk
      · have hValidEnd : isValidEpochDate p.endDate = true := by
          simp only [Bool.and_eq_true] at h1
          exact h1.2
        cases h2 : dateLe p.startDate p.endDate
        · simp [h1, h2] at hOk
        · have hstepNoOverlap :
            (if !dateLe effStart p.endDate then
                applyTollingBeforeStart years (some p.endDate) effStart rest
             else if dateLe p.startDate effStart then
                applyTollingBeforeStart years (some p.endDate) p.endDate rest
             else
                let curDeadline := addCalendarYears effStart years
                if dateLe p.startDate (nextBusinessDay curDeadline) then
                  applyTollingAfterStart (some p.endDate)
                    (addDaysFast curDeadline (toEpochDay p.endDate - toEpochDay p.startDate)) rest
                else if dateLe p.startDate (latestReadingBusinessDay curDeadline) then
                    .error halfDayEveOpenCode
                else if nextBusinessDayCalendarStatus curDeadline == .verified2020_2035 then
                  applyTollingAfterStart (some p.endDate) curDeadline rest
                else
                  .error "tbk6098_prescription_calendar_out_of_coverage") = .ok finalDeadline := by
            cases prevEndOpt with
            | none =>
                simpa [h1, h2] using hOk
            | some pe =>
                cases h3 : dateLe pe p.startDate
                · simp [h1, h2, h3] at hOk
                · simpa [h1, h2, h3] using hOk
          cases h4 : dateLe effStart p.endDate
          · simp only [h4, Bool.not_false, ↓reduceIte] at hstepNoOverlap
            exact ih (some p.endDate) effStart hValidStart hstepNoOverlap
          · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
            cases h5 : dateLe p.startDate effStart
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
              have hValidCur := isValidEpochDate_addCalendarYears effStart years hValidStart
              cases h6 : dateLe p.startDate (nextBusinessDay (addCalendarYears effStart years))
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
                cases hE : dateLe p.startDate (latestReadingBusinessDay (addCalendarYears effStart years))
                rotate_left
                · simp [hE] at hstepNoOverlap
                simp only [hE, Bool.false_eq_true, ↓reduceIte] at hstepNoOverlap
                cases h7 : (nextBusinessDayCalendarStatus (addCalendarYears effStart years) == .verified2020_2035)
                · simp [h7] at hstepNoOverlap
                · simp only [h7, ↓reduceIte] at hstepNoOverlap
                  exact applyTollingAfterStart_ge rest (some p.endDate) _ finalDeadline hValidCur hstepNoOverlap
              · simp only [h6, ↓reduceIte] at hstepNoOverlap
                have hstep := toEpochDay_addDaysFast_ge
                  (toEpochDay p.endDate - toEpochDay p.startDate) (addCalendarYears effStart years) hValidCur
                have hrec := applyTollingAfterStart_ge rest (some p.endDate) _ finalDeadline hstep.2 hstepNoOverlap
                exact Nat.le_trans hstep.1 hrec
            · simp only [h5, ↓reduceIte] at hstepNoOverlap
              have hleStart : toEpochDay effStart ≤ toEpochDay p.endDate := by simpa [dateLe] using h4
              have hmono := toEpochDay_addCalendarYears_mono effStart p.endDate years hValidStart hValidEnd hleStart
              have hrec := ih (some p.endDate) p.endDate hValidEnd hstepNoOverlap
              exact Nat.le_trans hmono hrec

private theorem foldl_and_preserves_viol (acc : Verdict) (vs : List Verdict) (code : String)
    (hAccViol : acc.status = .viol) (hMem : code ∈ acc.violations)
    (hNoConf : ∀ v ∈ vs, v.status ≠ .conf) :
    (vs.foldl Verdict.and acc).status = .viol ∧ code ∈ (vs.foldl Verdict.and acc).violations := by
  induction vs generalizing acc with
  | nil =>
      exact ⟨hAccViol, hMem⟩
  | cons v rest ih =>
      have hvNoConf : v.status ≠ .conf := hNoConf v (by simp)
      have hRestNoConf : ∀ w ∈ rest, w.status ≠ .conf := fun w hw => hNoConf w (by simp [hw])
      have hNextViol : (Verdict.and acc v).status = .viol := by
        simp only [Verdict.and]
        rw [hAccViol]
        cases hv : v.status with
        | conf => exact absurd hv hvNoConf
        | sat | viol | undet => rfl
      have hNextMem : code ∈ (Verdict.and acc v).violations := by
        simp [Verdict.and, hMem]
      exact ih (Verdict.and acc v) hNextViol hNextMem hRestNoConf

private theorem foldl_and_viol_of_mem (acc : Verdict) (vs : List Verdict) (code : String)
    (hAccNoConf : acc.status ≠ .conf)
    (hNoConf : ∀ v ∈ vs, v.status ≠ .conf)
    (hHas : (acc.status = .viol ∧ code ∈ acc.violations) ∨
            ∃ v ∈ vs, v.status = .viol ∧ code ∈ v.violations) :
    (vs.foldl Verdict.and acc).status = .viol ∧ code ∈ (vs.foldl Verdict.and acc).violations := by
  induction vs generalizing acc with
  | nil =>
      rcases hHas with ⟨h1, h2⟩ | ⟨v, hv, _⟩
      · exact ⟨h1, h2⟩
      · simp at hv
  | cons v rest ih =>
      have hvNoConf : v.status ≠ .conf := hNoConf v (by simp)
      have hRestNoConf : ∀ w ∈ rest, w.status ≠ .conf := fun w hw => hNoConf w (by simp [hw])
      rcases hHas with ⟨hAccV, hAccM⟩ | ⟨w, hw, hwV, hwM⟩
      · exact foldl_and_preserves_viol acc (v :: rest) code hAccV hAccM hNoConf
      · simp only [List.mem_cons] at hw
        rcases hw with hwEq | hwRest
        · subst hwEq
          have hNextViol : (Verdict.and acc w).status = .viol := by
            simp only [Verdict.and]
            rw [hwV]
            cases ha : acc.status with
            | conf => exact absurd ha hAccNoConf
            | sat | viol | undet => rfl
          have hNextMem : code ∈ (Verdict.and acc w).violations := by
            simp [Verdict.and, hwM]
          exact foldl_and_preserves_viol (Verdict.and acc w) rest code hNextViol hNextMem hRestNoConf
        · have hNextNoConf : (Verdict.and acc v).status ≠ .conf := by
            simp only [Verdict.and]
            cases ha : acc.status <;> cases hv : v.status <;> simp_all [statusAnd]
          exact ih (Verdict.and acc v) hNextNoConf hRestNoConf (Or.inr ⟨w, hwRest, hwV, hwM⟩)

private theorem andAll_viol_of_mem_no_conf (vs : List Verdict) (code : String)
    (hNoConf : ∀ v ∈ vs, v.status ≠ .conf)
    (hHas : ∃ v ∈ vs, v.status = .viol ∧ code ∈ v.violations) :
    (Verdict.andAll vs).status = .viol ∧ code ∈ (Verdict.andAll vs).violations := by
  cases vs with
  | nil =>
      rcases hHas with ⟨v, hv, _⟩
      simp at hv
  | cons v rest =>
      simp only [Verdict.andAll]
      have hvNoConf : v.status ≠ .conf := hNoConf v (by simp)
      have hRestNoConf : ∀ w ∈ rest, w.status ≠ .conf := fun w hw => hNoConf w (by simp [hw])
      rcases hHas with ⟨w, hw, hwV, hwM⟩
      simp only [List.mem_cons] at hw
      rcases hw with hwEq | hwRest
      · subst hwEq
        exact foldl_and_preserves_viol w rest code hwV hwM hRestNoConf
      · exact foldl_and_viol_of_mem v rest code hvNoConf hRestNoConf (Or.inr ⟨w, hwRest, hwV, hwM⟩)

/-! ### 9. Makine-kanitli evrensel ve hedefli kamu teoremleri (sifir acik kanit) -/

/-! #### Grup A: Okuma uzayi ve takvim yardimcisi degismezleri -/

/-- Parametrik yorum uzayi tam olarak `2^3 = 8` okumadan olusur. -/
theorem allPrivateLawReadings_length : allPrivateLawReadings.length = 8 := rfl

/-- `isValidSimpleDate`: sifir yili (`year = 0`) hicbir ay ve gunde gecerli takvim tarihi degildir. -/
theorem isValidSimpleDate_rejects_year_zero (m d : Nat) :
    isValidSimpleDate ⟨0, m, d⟩ = false := by
  simp [isValidSimpleDate]

/-- Artik yil 29 Subat tarihine 1 takvim yili eklendiginde TBK m. 92 uyarinca 28 Subat'a sikisir. -/
theorem addOneCalendarYear_feb29_clamps_to_feb28 :
    addOneCalendarYear ⟨2024, 2, 29⟩ = ⟨2025, 2, 28⟩ := rfl

/-- 6 takvim ayi ekleme kisa ay sinirinda (31 Agustos + 6 ay) 28 Subat'a sikisir. -/
theorem addCalendarMonths_six_months_clamps_feb :
    addCalendarMonths ⟨2026, 8, 31⟩ 6 = ⟨2027, 2, 28⟩ := rfl

/-- `evalDeadlineBound`: islem tarihi tatil uzamali son gun dahilinde ise kesinlikle `.sat` doner. -/
theorem evalDeadlineBound_sat_when_timely (act raw : SimpleDate) (expCode covCode : String)
    (h : dateLe act (nextBusinessDay raw) = true) :
    (evalDeadlineBound act raw expCode covCode).status = .sat := by
  simp [evalDeadlineBound, h, Verdict.mkSat]

/-- `evalDeadlineBound`: son gun asilmissa ve 2020-2035 dini tatil takvimi dogrulanmissa
    kesinlikle `.viol` ve ilgili ihlal kodunu uretir. -/
theorem evalDeadlineBound_viol_when_late_and_verified (act raw : SimpleDate) (expCode covCode : String)
    (hLate : dateLe act (nextBusinessDay raw) = false)
    (hEve : dateLe act (latestReadingBusinessDay raw) = false)
    (hCov : nextBusinessDayCalendarStatus raw = .verified2020_2035) :
    (evalDeadlineBound act raw expCode covCode).status = .viol ∧
    expCode ∈ (evalDeadlineBound act raw expCode covCode).violations := by
  simp [evalDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]

/-- `evalDeadlineBound`: son gun asilmis ancak 2020-2035 dini tatil takvimi kapsami disindaysa
    sahte `.viol` yerine kesinlikle `.undet` doner. -/
theorem evalDeadlineBound_undet_when_late_and_out_of_coverage (act raw : SimpleDate)
    (expCode covCode : String)
    (hLate : dateLe act (nextBusinessDay raw) = false)
    (hEve : dateLe act (latestReadingBusinessDay raw) = false)
    (hCov : nextBusinessDayCalendarStatus raw = .outOfReligiousCalendarRange) :
    (evalDeadlineBound act raw expCode covCode).status = .undet ∧
    UncertaintyItem.missingFact covCode ∈ (evalDeadlineBound act raw expCode covCode).uncertain := by
  simp [evalDeadlineBound, hLate, hEve, hCov, Verdict.mkUndet]

/-! #### Grup B: Tuketici Mesafeli Sozlesmeleri ve Ayip Rejimi (6502 TKHK m. 8, 10, 11, 12, 48, 58) -/

/-- 6502 TKHK m. 8/1: taraflarca kararlastirilan ornek veya modele uymayan mal diger kosullardan
    bagimsiz olarak her halde ayipli (`.viol`) sayilir. -/
theorem tkhk_m8_1_sample_mismatch_always_viol (inp : DefectiveGoodInputM8)
    (hMismatch : inp.matchesAgreedSampleOrModel = .no) :
    (evalDefectiveGoodM8 inp).status = .viol ∧
    "tkhk6502_m8_1_sample_or_model_mismatch" ∈ (evalDefectiveGoodM8 inp).violations := by
  unfold evalDefectiveGoodM8
  apply andAll_viol_of_mem_no_conf
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp [hMismatch, Verdict.mkViol]
    · cases inp.hasObjectiveAndStatedQualities <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.deliveredWithinAgreedPeriod <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.assemblyStatus with
      | noAssemblyRequired => simp [Verdict.mkSat]
      | sellerResponsibleAssembly b => cases b <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      | consumerAssembly b => cases b <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · refine ⟨Verdict.mkViol "tkhk6502_m8_1_sample_or_model_mismatch", ?_, rfl, by simp [Verdict.mkViol]⟩
    simp [hMismatch]

/-- 6502 TKHK m. 8/3: montaj satici sorumlulugunda geregi gibi yapilmamissa veya tuketici montajinda
    talimat hatasi montaji bozmussa ifa her halde sozlesmeye aykiridir (`.viol`). -/
theorem tkhk_m8_3_defective_assembly_or_faulty_instructions_viol (inp : DefectiveGoodInputM8)
    (hAsm : inp.assemblyStatus = .sellerResponsibleAssembly .no ∨
            inp.assemblyStatus = .consumerAssembly .yes) :
    (evalDefectiveGoodM8 inp).status = .viol := by
  unfold evalDefectiveGoodM8
  rcases hAsm with h1 | h2
  · exact (andAll_viol_of_mem_no_conf _ "tkhk6502_m8_3_defective_seller_assembly" (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · cases inp.matchesAgreedSampleOrModel <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.hasObjectiveAndStatedQualities <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.deliveredWithinAgreedPeriod <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [h1, Verdict.mkViol])
      ⟨Verdict.mkViol "tkhk6502_m8_3_defective_seller_assembly", by simp [h1], rfl, by simp [Verdict.mkViol]⟩).1
  · exact (andAll_viol_of_mem_no_conf _ "tkhk6502_m8_3_faulty_assembly_instructions" (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · cases inp.matchesAgreedSampleOrModel <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.hasObjectiveAndStatedQualities <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.deliveredWithinAgreedPeriod <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [h2, Verdict.mkViol])
      ⟨Verdict.mkViol "tkhk6502_m8_3_faulty_assembly_instructions", by simp [h2], rfl, by simp [Verdict.mkViol]⟩).1

/-- 6502 TKHK m. 8/1-2 acik doku korunumu: ornek/teslim/montaj uygun iken objektif ozellikler
    `.unknown` kaldiginda sonuc `.undet` korunur. -/
theorem tkhk_m8_objective_qualities_unknown_stays_undet (inp : DefectiveGoodInputM8)
    (hSample : inp.matchesAgreedSampleOrModel = .yes)
    (hObj : inp.hasObjectiveAndStatedQualities = .unknown)
    (hDel : inp.deliveredWithinAgreedPeriod = .yes)
    (hAsm : inp.assemblyStatus = .noAssemblyRequired) :
    (evalDefectiveGoodM8 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tkhk6502_m8_1_2_objektif_ozellikler_makul_beklenti") ∈
      (evalDefectiveGoodM8 inp).uncertain := by
  simp [evalDefectiveGoodM8, hSample, hObj, hDel, hAsm,
    Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 6502 TKHK m. 48/3 (7392/7): tuketicinin kisisel ihtiyaclarina gore hazirlanan mallar,
    ozel bir teslim suresi taahhut edilmemisse (`promisedDeliveryDays = none`), 30 gunluk kanuni
    teslim ust sinirindan muaftir (gecerli sirali tarihlerde `.sat`). -/
theorem tkhk_m48_3_custom_made_goods_exempt_from_30_day_cap (inp : DistanceDeliveryInput)
    (hValidOrd : isValidEpochDate inp.orderReceiptDate = true)
    (hValidDel : isValidEpochDate inp.deliveryDate = true)
    (hOrder : dateLe inp.orderReceiptDate inp.deliveryDate = true)
    (hCustom : inp.isCustomMadeForConsumerNeeds = true)
    (hNoProm : inp.promisedDeliveryDays = none) :
    (evalDistanceDeliveryM48_3 inp).status = .undet := by
  simp [evalDistanceDeliveryM48_3, hValidOrd, hValidDel, hOrder, hCustom, hNoProm, Verdict.mkUndet]

/-- 6502 TKHK m. 48/3: hizmet sozlesmesinde sure taahhut edilmemisse 30 gunluk mal tavani
    uygulanmaz, ancak ifanin hic muaccel olmadigi da soylenemez: sonuc `.undet` (TBK m. 90). -/
theorem tkhk_m48_3_service_without_period_undet (inp : DistanceDeliveryInput)
    (hValidOrd : isValidEpochDate inp.orderReceiptDate = true)
    (hValidDel : isValidEpochDate inp.deliveryDate = true)
    (hOrder : dateLe inp.orderReceiptDate inp.deliveryDate = true)
    (hPure : inp.isMixedContract = false)
    (hServ : inp.isGoodsContract = false)
    (hNoProm : inp.promisedDeliveryDays = none) :
    (evalDistanceDeliveryM48_3 inp).status = .undet := by
  simp [evalDistanceDeliveryM48_3, hValidOrd, hValidDel, hOrder, hPure, hServ, hNoProm, Verdict.mkUndet]

/-- 6502 TKHK m. 48/3: standart mal satisinda teslimat 30 gunluk tatil-uzamali siniri astiginda
    (2020-2035 kapsaminda) taahhut edilen sureden bagimsiz olarak kesinlikle `.viol` ve
    `"tkhk6502_m48_3_delivery_exceeded_30_days"` uretilir. -/
theorem tkhk_m48_3_standard_goods_exceeding_30_days_viol (inp : DistanceDeliveryInput)
    (hValidOrd : isValidEpochDate inp.orderReceiptDate = true)
    (hValidDel : isValidEpochDate inp.deliveryDate = true)
    (hOrder : dateLe inp.orderReceiptDate inp.deliveryDate = true)
    (hPure : inp.isMixedContract = false)
    (hGoods : inp.isGoodsContract = true)
    (hNotCustom : inp.isCustomMadeForConsumerNeeds = false)
    (hLate : dateLe inp.deliveryDate (nextBusinessDay (addDays inp.orderReceiptDate 30)) = false)
    (hEve : dateLe inp.deliveryDate (latestReadingBusinessDay (addDays inp.orderReceiptDate 30)) = false)
    (hCov : nextBusinessDayCalendarStatus (addDays inp.orderReceiptDate 30) = .verified2020_2035) :
    (evalDistanceDeliveryM48_3 inp).status = .viol ∧
    "tkhk6502_m48_3_delivery_exceeded_30_days" ∈ (evalDistanceDeliveryM48_3 inp).violations := by
  unfold evalDistanceDeliveryM48_3
  simp only [hValidOrd, hValidDel, hOrder, hPure, hGoods, hNotCustom, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hv30 : evalDeadlineBound inp.deliveryDate (addDays inp.orderReceiptDate 30)
      "tkhk6502_m48_3_delivery_exceeded_30_days" "tkhk6502_m48_3_calendar_out_of_coverage" =
      Verdict.mkViol "tkhk6502_m48_3_delivery_exceeded_30_days" := by
    simp [evalDeadlineBound, hLate, hEve, hCov]
  rw [hv30]
  cases inp.promisedDeliveryDays with
  | none =>
      simp [Verdict.mkViol]
  | some p =>
      by_cases hlt : p < 30
      · simp only [hlt, ↓reduceIte]
        unfold evalDeadlineBound
        split
        · simp [Verdict.and, Verdict.mkViol, Verdict.mkSat, statusAnd]
        · repeat' split
          all_goals simp [Verdict.and, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet, statusAnd]
      · simp [hlt, Verdict.mkViol]

/-- 6502 TKHK m. 48/3: standart mal satisinda satici 30 gunden daha kisa bir teslim suresi
    taahhut ettiyse (`p < 30`), 30 gun dolmasa bile taahhut edilen surenin asilmasi (2020-2035
    kapsaminda) `.viol "tkhk6502_m48_3_promised_delivery_period_exceeded"` uretir. -/
theorem tkhk_m48_3_shorter_promised_delivery_exceeded_viol (inp : DistanceDeliveryInput) (p : Nat)
    (hValidOrd : isValidEpochDate inp.orderReceiptDate = true)
    (hValidDel : isValidEpochDate inp.deliveryDate = true)
    (hOrder : dateLe inp.orderReceiptDate inp.deliveryDate = true)
    (hPure : inp.isMixedContract = false)
    (hGoods : inp.isGoodsContract = true)
    (hNotCustom : inp.isCustomMadeForConsumerNeeds = false)
    (hProm : inp.promisedDeliveryDays = some p)
    (hShort : p < 30)
    (hLateProm : dateLe inp.deliveryDate (nextBusinessDay (addDays inp.orderReceiptDate p)) = false)
    (hEve : dateLe inp.deliveryDate (latestReadingBusinessDay (addDays inp.orderReceiptDate p)) = false)
    (hCovProm : nextBusinessDayCalendarStatus (addDays inp.orderReceiptDate p) = .verified2020_2035) :
    (evalDistanceDeliveryM48_3 inp).status = .viol ∧
    "tkhk6502_m48_3_promised_delivery_period_exceeded" ∈ (evalDistanceDeliveryM48_3 inp).violations := by
  unfold evalDistanceDeliveryM48_3
  simp only [hValidOrd, hValidDel, hOrder, hPure, hGoods, hNotCustom, hProm, hShort,
    Bool.and_self, Bool.not_true, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hvProm : evalDeadlineBound inp.deliveryDate (addDays inp.orderReceiptDate p)
      "tkhk6502_m48_3_promised_delivery_period_exceeded" "tkhk6502_m48_3_calendar_out_of_coverage" =
      Verdict.mkViol "tkhk6502_m48_3_promised_delivery_period_exceeded" := by
    simp [evalDeadlineBound, hLateProm, hEve, hCovProm]
  rw [hvProm]
  unfold evalDeadlineBound
  split
  · simp [Verdict.and, Verdict.mkViol, Verdict.mkSat, statusAnd]
  · repeat' split
    all_goals simp [Verdict.and, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet, statusAnd]

/-- 6502 TKHK m. 48/3: gecersiz takvim tarihi veya siparis oncesi teslim tarihi asla `.sat` olmaz. -/
theorem tkhk_m48_3_invalid_or_reversed_dates_undet (inp : DistanceDeliveryInput)
    (hBad : isValidEpochDate inp.orderReceiptDate = false ∨
            isValidEpochDate inp.deliveryDate = false ∨
            dateLe inp.orderReceiptDate inp.deliveryDate = false) :
    (evalDistanceDeliveryM48_3 inp).status = .undet := by
  unfold evalDistanceDeliveryM48_3
  rcases hBad with h1 | h2 | h3
  · simp [h1, Verdict.mkUndet]
  · cases isValidEpochDate inp.orderReceiptDate <;> simp [h2, Verdict.mkUndet]
  · cases isValidEpochDate inp.orderReceiptDate <;>
      cases isValidEpochDate inp.deliveryDate <;> simp [h3, Verdict.mkUndet]

/-- Mesafeli Sozlesmeler Yonetmeligi m. 15/1: gecersiz takvim tarihleri istisna kontrolunden ONCE
    denetlenir; gecersiz sozlesme veya cayma tarihi istisna olsa dahi `.undet` doner. -/
theorem tkhk_m48_4_invalid_dates_checked_before_exemption (inp : DistanceWithdrawalInput)
    (hBad : isValidEpochDate inp.contractDate = false ∨
            isValidEpochDate inp.withdrawalDate = false ∨
            dateLe inp.contractDate inp.withdrawalDate = false) :
    (evalDistanceWithdrawalM48_4 inp).status = .undet := by
  unfold evalDistanceWithdrawalM48_4
  rcases hBad with h1 | h2 | h3
  · simp [h1, Verdict.mkUndet]
  · cases isValidEpochDate inp.contractDate <;> simp [h2, Verdict.mkUndet]
  · cases isValidEpochDate inp.contractDate <;>
      cases isValidEpochDate inp.withdrawalDate <;> simp [h3, Verdict.mkUndet]

/-- Mesafeli Sozlesmeler Yonetmeligi m. 15/1: gecersiz `curedNoticeDate` (takvim gecersizligi
    veya sozlesme tarihinden once olma) istisna kontrolunden ve teslim oncesi erken donuslerden
    ONCE denetlenir ve her halde `.undet` uretir. -/
theorem tkhk_m48_4_invalid_cured_notice_checked_before_early_returns_and_exemption
    (inp : DistanceWithdrawalInput) (cured : SimpleDate)
    (hCured : inp.curedNoticeDate = some cured)
    (hBadCured : isValidEpochDate cured = false ∨ dateLe inp.contractDate cured = false) :
    (evalDistanceWithdrawalM48_4 inp).status = .undet := by
  unfold evalDistanceWithdrawalM48_4
  by_cases hValidCW : (isValidEpochDate inp.contractDate && isValidEpochDate inp.withdrawalDate) = true
  · simp only [hValidCW, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true
    · simp only [hOrdCW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCured]
      rcases hBadCured with hInv | hPre
      · simp [hInv, Verdict.mkUndet]
      · cases isValidEpochDate cured <;> simp [hPre, Verdict.mkUndet]
    · simp [hOrdCW, Verdict.mkUndet]
  · simp [hValidCW, Verdict.mkUndet]

/-- M4 regresyonu: gecersiz `curedNoticeDate := some ⟨1969, 6, 15⟩` hem `withdrawalDate = contractDate`
    erken donusunde hem `exemption = .customMadeGoods` istisna dalinda `.undet` uretir. -/
theorem tkhk_m48_4_invalid_cured_notice_counterexamples :
    let sameDayInp : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .none
        contractDate := ⟨2026, 6, 1⟩
        deliveryDate := some ⟨2026, 6, 2⟩
        withdrawalDate := ⟨2026, 6, 1⟩
        withdrawalNoticeGiven := .yes
        curedNoticeDate := some ⟨1969, 6, 15⟩ }
    let exemptInp : DistanceWithdrawalInput :=
      { sameDayInp with
        exemption := .customMadeGoods
        withdrawalDate := ⟨2026, 6, 5⟩ }
    (evalDistanceWithdrawalM48_4 sameDayInp).status = .undet ∧
    (evalDistanceWithdrawalM48_4 exemptInp).status = .undet := by
  decide

/-- Mesafeli Sozlesmeler Yonetmeligi m. 15/1: gecerli sirali tarihlerde ve taraflarca aksi
    kararlastirilmamisken (`partiesAgreedToAllowWithdrawalDespiteExemption = false`), kanuni
    cayma istisnasi mevcutsa tuketicinin kanuni cayma talebi `.viol` ile reddedilir. -/
theorem tkhk_m48_4_exemption_defeats_withdrawal (inp : DistanceWithdrawalInput)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hCuredOk : match inp.curedNoticeDate with
                | none => True
                | some c => isValidEpochDate c = true ∧ dateLe inp.contractDate c = true)
    (hStartOk : match withdrawalClockStart inp with
                | none => True
                | some s => isValidEpochDate s = true ∧ dateLe inp.contractDate s = true)
    (hEx : inp.exemption.appliesOn inp.contractDate = true)
    (hNoOverride : inp.partiesAgreedToAllowWithdrawalDespiteExemption = false) :
    (evalDistanceWithdrawalM48_4 inp).status = .viol ∧
    "tkhk6502_msy_m15_withdrawal_exempted" ∈ (evalDistanceWithdrawalM48_4 inp).violations := by
  have hBadCuredNone :
      (match inp.curedNoticeDate with
       | none => (none : Option String)
       | some cured =>
           if !isValidEpochDate cured then some "tkhk6502_m48_4_invalid_cured_notice_date"
           else if !dateLe inp.contractDate cured then some "tkhk6502_m48_4_cured_notice_before_contract"
           else none) = none := by
    cases hc : inp.curedNoticeDate with
    | none => rfl
    | some c =>
        rw [hc] at hCuredOk
        rcases hCuredOk with ⟨hvc, hcc⟩
        simp [hvc, hcc]
  unfold evalDistanceWithdrawalM48_4
  simp only [hValidC, hValidW, hOrdCW, hBadCuredNone, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  cases hs : withdrawalClockStart inp with
  | none =>
      simp [hEx, hNoOverride, Verdict.mkViol]
  | some s =>
      rw [hs] at hStartOk
      rcases hStartOk with ⟨hvs, hcs⟩
      simp [hvs, hcs, hEx, hNoOverride, Verdict.mkViol]

/-- M1 regresyonu: Mesafeli Sozlesmeler Yonetmeligi m. 15/1-e (koruyucu unsurlari acilmis maddi
    ortamdaki kitap/dijital icerik/bilgisayar sarf malzemesi) ve m. 15/1-f (abonelik disi gazete
    ve dergi gibi sureli yayinlar) istisnalari taraflarca aksi kararlastirilmadikca caymayi reddeder. -/
theorem tkhk_msy_m15_e_and_f_exemptions_defeat_withdrawal :
    let base : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .unsealedBooksDigitalMediaOrComputerConsumables
        contractDate := ⟨2026, 6, 1⟩
        deliveryDate := some ⟨2026, 6, 2⟩
        withdrawalDate := ⟨2026, 6, 5⟩
        withdrawalNoticeGiven := .yes }
    let periodicals : DistanceWithdrawalInput :=
      { base with exemption := .nonSubscriptionPeriodicalsNewspapersOrMagazines }
    (evalDistanceWithdrawalM48_4 base).status = .viol ∧
    (evalDistanceWithdrawalM48_4 periodicals).status = .viol ∧
    (evalDistanceWithdrawalM48_4 { periodicals with
      partiesAgreedToAllowWithdrawalDespiteExemption := true }).status = .sat := by
  decide

/-- Mesafeli Sozlesmeler Yonetmeligi m. 9/2 c. 2: mal teslimi sozlesmesinde teslimat henuz
    yapilmamisken (`withdrawalClockStart inp = none`) veya teslim oncesi/teslim gununde
    (`contractDate ≤ withdrawalDate ≤ deliveryDate`), cayma istisnasi yoksa (veya taraflarca
    aksi kararlastirildiysa) tuketicinin cayma bildirimi `.sat` olur. -/
theorem tkhk_m48_4_pre_delivery_withdrawal_sat (inp : DistanceWithdrawalInput)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hCuredOk : match inp.curedNoticeDate with
                | none => True
                | some c => isValidEpochDate c = true ∧ dateLe inp.contractDate c = true)
    (hNoEx : inp.exemption = .none ∨ inp.partiesAgreedToAllowWithdrawalDespiteExemption = true)
    (hPreDelivery :
      withdrawalClockStart inp = none ∨
      ∃ start, withdrawalClockStart inp = some start ∧
        isValidEpochDate start = true ∧ dateLe inp.contractDate start = true ∧
        inp.contractKind ≠ .service ∧ dateLe inp.withdrawalDate start = true) :
    (evalDistanceWithdrawalM48_4 inp).status = .sat := by
  have hExCond : (inp.exemption.appliesOn inp.contractDate &&
      !inp.partiesAgreedToAllowWithdrawalDespiteExemption) = false := by
    rcases hNoEx with h | h <;> simp [h, WithdrawalExemptionM15.appliesOn]
  have hBadCuredNone :
      (match inp.curedNoticeDate with
       | none => (none : Option String)
       | some cured =>
           if !isValidEpochDate cured then some "tkhk6502_m48_4_invalid_cured_notice_date"
           else if !dateLe inp.contractDate cured then some "tkhk6502_m48_4_cured_notice_before_contract"
           else none) = none := by
    cases hc : inp.curedNoticeDate with
    | none => rfl
    | some c =>
        rw [hc] at hCuredOk
        rcases hCuredOk with ⟨hvc, hcc⟩
        simp [hvc, hcc]
  unfold evalDistanceWithdrawalM48_4
  simp only [hValidC, hValidW, hOrdCW, hBadCuredNone, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rcases hPreDelivery with hNone | ⟨start, hSome, hvs, hcs, hNotServ, hLeStart⟩
  · simp [hNone, hExCond, Verdict.mkSat]
  · have hns : (inp.contractKind != .service) = true := by
      cases hk : inp.contractKind <;> simp_all
    simp [hSome, hvs, hcs, hExCond, hns, hLeStart, Verdict.mkSat]

/-- 6502 TKHK m. 48/4 c. 4-5 & Yonetmelik m. 10/1: on bilgilendirme yapilmamissa
    (`withdrawalNoticeGiven = .no`, giderim yok) tuketici 14 gunle bagli degildir; standart
    14 gunluk surenin tatil-uzamali bitiminden itibaren 1 takvim yillik sinir icindeki cayma
    `.sat` olur. -/
theorem tkhk_m48_4_missing_notice_extends_to_one_year_after_standard_end
    (inp : DistanceWithdrawalInput) (start : SimpleDate)
    (hNoEx : inp.exemption = .none)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hStart : withdrawalClockStart inp = some start)
    (hValidS : isValidEpochDate start = true)
    (hOrdCS : dateLe inp.contractDate start = true)
    (hNoNotice : inp.withdrawalNoticeGiven = .no)
    (hNoCure : inp.curedNoticeDate = none)
    (hWithin : dateLe inp.withdrawalDate
      (nextBusinessDay (withdrawalMissingNoticeOuterLimit start)) = true) :
    (evalDistanceWithdrawalM48_4 inp).status = .sat := by
  unfold evalDistanceWithdrawalM48_4
  simp only [hNoEx, hValidC, hValidW, hOrdCW, hStart, hValidS, hOrdCS, hNoNotice, hNoCure,
    WithdrawalExemptionM15.appliesOn, Bool.false_and, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Verdict.mkSat]
  · simp [withdrawalMissingNoticeOuterLimit, withdrawalStandardEnd] at hWithin
    simp [hWithin, Verdict.mkSat]

/-- NC34 pozitif ikizi: bilgilendirme eksikliginde 30. gunde yapilan cayma `.sat` sonucunu verir. -/
theorem tkhk_m48_4_missing_notice_day30_sat :
    (evalDistanceWithdrawalM48_4 witnessMissingNoticeDay30Withdrawal).status = .sat := by
  decide

/-- 6502 TKHK m. 48/4 c. 5 & Yonetmelik m. 10/1 tatil-uzamali 1 yil ust siniri regresyonu:
    2026-05-13 teslim -> 14. gun 2026-05-27 (Kurban Bayrami 1. gunu) -> tatil uzamali standart son
    2026-06-01 -> 1 yillik dis sinir 2027-06-01 -> 2027-05-31 cayma bildirimi `.sat` olur (`.viol` degil). -/
theorem tkhk_m48_4_missing_notice_holiday_rolled_outer_limit_regression :
    let inp : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .none
        contractDate := ⟨2026, 5, 10⟩
        deliveryDate := some ⟨2026, 5, 13⟩
        withdrawalDate := ⟨2027, 5, 31⟩
        withdrawalNoticeGiven := .no
        curedNoticeDate := none }
    withdrawalStandardEnd ⟨2026, 5, 13⟩ = ⟨2026, 6, 1⟩ ∧
    withdrawalMissingNoticeOuterLimit ⟨2026, 5, 13⟩ = ⟨2027, 6, 1⟩ ∧
    (evalDistanceWithdrawalM48_4 inp).status = .sat ∧
    (evalDistanceWithdrawalM48_4 { inp with withdrawalDate := ⟨2027, 6, 1⟩ }).status = .sat ∧
    (evalDistanceWithdrawalM48_4 { inp with withdrawalDate := ⟨2027, 6, 2⟩ }).status = .viol := by
  decide

/-- 6502 TKHK m. 48/4 c. 5 & Yonetmelik m. 10/2: eksik bilgilendirme 1 yillik sure icinde
    giderildiginde, giderim tarihinden itibaren 14 gun (standart son ile 1 yillik dis sinir
    arasinda sinirli) icinde cayma `.sat` olur. -/
theorem tkhk_m48_4_cured_notice_grants_14_days_capped
    (inp : DistanceWithdrawalInput) (start cured : SimpleDate)
    (hNoEx : inp.exemption = .none)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hStart : withdrawalClockStart inp = some start)
    (hValidS : isValidEpochDate start = true)
    (hOrdCS : dateLe inp.contractDate start = true)
    (hNoNotice : inp.withdrawalNoticeGiven = .no)
    (hCured : inp.curedNoticeDate = some cured)
    (hValidCur : isValidEpochDate cured = true)
    (hOrdCCur : dateLe inp.contractDate cured = true)
    (hWithin : dateLe inp.withdrawalDate
      (nextBusinessDay (dateMin (dateMax (withdrawalStandardEnd start) (addDays cured 14))
        (withdrawalMissingNoticeOuterLimit start))) = true) :
    (evalDistanceWithdrawalM48_4 inp).status = .sat := by
  unfold evalDistanceWithdrawalM48_4
  simp only [hNoEx, hValidC, hValidW, hOrdCW, hStart, hValidS, hOrdCS, hNoNotice, hCured,
    hValidCur, hOrdCCur, WithdrawalExemptionM15.appliesOn, Bool.false_and, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Verdict.mkSat]
  · simp [withdrawalMissingNoticeOuterLimit, withdrawalStandardEnd] at hWithin
    simp [hWithin, Verdict.mkSat]

/-- 6502 TKHK m. 48/4 c. 5 & Yonetmelik m. 10/2: teslim sonrasi caymada gec giderilen
    bilgilendirme 1 yillik dis siniri asamadigindan, giderim + 14 gun dis sinira ulastiginda
    dis sinir sonrasi cayma (2020-2035 kapsaminda) `.viol` olur. -/
theorem tkhk_m48_4_cured_notice_cannot_exceed_outer_cap
    (inp : DistanceWithdrawalInput) (start cured : SimpleDate)
    (hNoEx : inp.exemption = .none)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hStart : withdrawalClockStart inp = some start)
    (hValidS : isValidEpochDate start = true)
    (hOrdCS : dateLe inp.contractDate start = true)
    (hAfterStart : inp.contractKind = .service ∨ dateLe inp.withdrawalDate start = false)
    (hNoNotice : inp.withdrawalNoticeGiven = .no)
    (hCured : inp.curedNoticeDate = some cured)
    (hValidCur : isValidEpochDate cured = true)
    (hOrdCCur : dateLe inp.contractDate cured = true)
    (hExceedsOuter : dateLe (withdrawalMissingNoticeOuterLimit start)
      (dateMax (withdrawalStandardEnd start) (addDays cured 14)) = true)
    (hLateOuter : dateLe inp.withdrawalDate
      (nextBusinessDay (withdrawalMissingNoticeOuterLimit start)) = false)
    (hEve : dateLe inp.withdrawalDate (latestReadingBusinessDay
      (dateMin (dateMax (latestReadingBusinessDay (addDays start 14)) (addDays cured 14))
        (addOneCalendarYear (latestReadingBusinessDay (addDays start 14))))) = false)
    (hCov14 : nextBusinessDayCalendarStatus (addDays start 14) = .verified2020_2035)
    (hCovOuter : nextBusinessDayCalendarStatus (withdrawalMissingNoticeOuterLimit start) =
      .verified2020_2035) :
    (evalDistanceWithdrawalM48_4 inp).status = .viol ∧
    "tkhk6502_m48_4_cured_notice_window_expired" ∈ (evalDistanceWithdrawalM48_4 inp).violations := by
  have hPreFalse : (inp.contractKind != .service && dateLe inp.withdrawalDate start) = false := by
    rcases hAfterStart with h1 | h2
    · simp [h1]
    · simp [h2]
  have hmin := dateMin_eq_right_of_dateLe
    (dateMax (withdrawalStandardEnd start) (addDays cured 14))
    (withdrawalMissingNoticeOuterLimit start) hExceedsOuter
  unfold withdrawalMissingNoticeOuterLimit withdrawalStandardEnd at hmin hLateOuter hCovOuter
  simp [evalDistanceWithdrawalM48_4, WithdrawalExemptionM15.appliesOn, hNoEx, hValidC, hValidW, hOrdCW, hStart, hValidS, hOrdCS,
    hPreFalse, hNoNotice, hCured, hValidCur, hOrdCCur, hmin, hLateOuter, hEve, hCov14, hCovOuter,
    Verdict.mkViol]

/-- 6502 TKHK m. 48/4: on bilgilendirme durumu `.unknown` olsa dahi (gecerli giderim tarihiyle)
    standart 14 gunluk tatil-uzamali pencere icindeki cayma her halde `.sat` doner. -/
theorem tkhk_m48_4_unknown_notice_timely_within_14_days_sat
    (inp : DistanceWithdrawalInput) (start : SimpleDate)
    (hNoEx : inp.exemption = .none)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hCuredOk : match inp.curedNoticeDate with
                | none => True
                | some c => isValidEpochDate c = true ∧ dateLe inp.contractDate c = true)
    (hStart : withdrawalClockStart inp = some start)
    (hValidS : isValidEpochDate start = true)
    (hOrdCS : dateLe inp.contractDate start = true)
    (hUnk : inp.withdrawalNoticeGiven = .unknown)
    (hWithin14 : dateLe inp.withdrawalDate (withdrawalStandardEnd start) = true) :
    (evalDistanceWithdrawalM48_4 inp).status = .sat := by
  have hBadCuredNone :
      (match inp.curedNoticeDate with
       | none => (none : Option String)
       | some cured =>
           if !isValidEpochDate cured then some "tkhk6502_m48_4_invalid_cured_notice_date"
           else if !dateLe inp.contractDate cured then some "tkhk6502_m48_4_cured_notice_before_contract"
           else none) = none := by
    cases hc : inp.curedNoticeDate with
    | none => rfl
    | some c =>
        rw [hc] at hCuredOk
        rcases hCuredOk with ⟨hvc, hcc⟩
        simp [hvc, hcc]
  unfold evalDistanceWithdrawalM48_4
  simp only [hNoEx, hValidC, hValidW, hOrdCW, hBadCuredNone, hStart, hValidS, hOrdCS, hUnk,
    WithdrawalExemptionM15.appliesOn, Bool.false_and, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Verdict.mkSat]
  · unfold withdrawalStandardEnd at hWithin14
    simp [hWithin14, Verdict.mkSat]

/-- 6502 TKHK m. 48/4: on bilgilendirme durumu `.unknown` iken teslim sonrasi cayma standart
    14 gun sonrasi ile 1 yillik dis sinir arasinda kaldiginda sonuc `.undet` korunur. -/
theorem tkhk_m48_4_unknown_notice_between_14d_and_outer_undet
    (inp : DistanceWithdrawalInput) (start : SimpleDate)
    (hNoEx : inp.exemption = .none)
    (hValidC : isValidEpochDate inp.contractDate = true)
    (hValidW : isValidEpochDate inp.withdrawalDate = true)
    (hOrdCW : dateLe inp.contractDate inp.withdrawalDate = true)
    (hStart : withdrawalClockStart inp = some start)
    (hValidS : isValidEpochDate start = true)
    (hOrdCS : dateLe inp.contractDate start = true)
    (hAfterStart : inp.contractKind = .service ∨ dateLe inp.withdrawalDate start = false)
    (hUnk : inp.withdrawalNoticeGiven = .unknown)
    (hPast14 : dateLe inp.withdrawalDate (withdrawalStandardEnd start) = false)
    (hWithinOuter : dateLe inp.withdrawalDate
      (nextBusinessDay (withdrawalMissingNoticeOuterLimit start)) = true) :
    (evalDistanceWithdrawalM48_4 inp).status = .undet := by
  have hPreFalse : (inp.contractKind != .service && dateLe inp.withdrawalDate start) = false := by
    rcases hAfterStart with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold withdrawalStandardEnd at hPast14
  unfold withdrawalMissingNoticeOuterLimit withdrawalStandardEnd at hWithinOuter
  unfold evalDistanceWithdrawalM48_4
  simp only [hNoEx, WithdrawalExemptionM15.appliesOn, hValidC, hValidW, hOrdCW, Bool.false_and, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hc : inp.curedNoticeDate with
  | none =>
      simp [hStart, hValidS, hOrdCS, hPreFalse, hUnk, hPast14, hWithinOuter, Verdict.mkUndet]
  | some c =>
      by_cases hvc : isValidEpochDate c = true
      · by_cases hcc : dateLe inp.contractDate c = true
        · simp [hvc, hcc, hStart, hValidS, hOrdCS, hPreFalse, hUnk, hPast14, hWithinOuter, Verdict.mkUndet]
        · simp [hvc, hcc, Verdict.mkUndet]
      · simp [hvc, Verdict.mkUndet]

/-- 6502 TKHK m. 10/1: teslimden itibaren 6 ay icinde ortaya cikan ayip, tuketici kurulus
    aninda bilmiyorsa (`m. 10/2`) ve karine nitelikle bagdasmiyorsa degilse (`m. 10/1 c. 3`),
    teslimde var sayilir (`.sat`). -/
theorem tkhk_m10_1_defect_within_six_months_presumed (inp : DefectPresumptionInputM10)
    (hValidD : isValidEpochDate inp.deliveryDate = true)
    (hValidA : isValidEpochDate inp.defectAppearanceDate = true)
    (hOrd : dateLe inp.deliveryDate inp.defectAppearanceDate = true)
    (hWithin6m : dateLe inp.defectAppearanceDate (addCalendarMonths inp.deliveryDate 6) = true)
    (hNotKnew : inp.consumerKnewAtFormation = .no)
    (hCompat : inp.incompatibleWithNature = .no) :
    (evalDefectPresumptionM10 inp).status = .sat := by
  simp [evalDefectPresumptionM10, hValidD, hValidA, hOrd, hWithin6m, hNotKnew, hCompat,
    Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- 6502 TKHK m. 10/1 c. 3 acik doku korunumu: teslimden itibaren 6 ay icinde ortaya cikan ayipta
    nitelikle bagdasmama `.unknown` iken (tuketici bilmiyorsa) sonuc `.undet` kalir. -/
theorem tkhk_m10_1_unknown_incompatibility_stays_undet (inp : DefectPresumptionInputM10)
    (hValidD : isValidEpochDate inp.deliveryDate = true)
    (hValidA : isValidEpochDate inp.defectAppearanceDate = true)
    (hOrd : dateLe inp.deliveryDate inp.defectAppearanceDate = true)
    (hWithin6m : dateLe inp.defectAppearanceDate (addCalendarMonths inp.deliveryDate 6) = true)
    (hNotKnew : inp.consumerKnewAtFormation = .no)
    (hUnk : inp.incompatibleWithNature = .unknown) :
    (evalDefectPresumptionM10 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tkhk6502_m10_1_c3_malin_veya_ayibin_niteligiyle_bagdasmama") ∈
      (evalDefectPresumptionM10 inp).uncertain := by
  simp [evalDefectPresumptionM10, hValidD, hValidA, hOrd, hWithin6m, hNotKnew, hUnk,
    Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 6502 TKHK m. 10/2: tuketici sozlesmenin kurulusunda ayibi biliyorsa (gecerli sirali tarihlerde)
    karine her halde duser (`.viol`). -/
theorem tkhk_m10_2_consumer_knew_defeats_presumption (inp : DefectPresumptionInputM10)
    (hValidD : isValidEpochDate inp.deliveryDate = true)
    (hValidA : isValidEpochDate inp.defectAppearanceDate = true)
    (hOrd : dateLe inp.deliveryDate inp.defectAppearanceDate = true)
    (hKnew : inp.consumerKnewAtFormation = .yes) :
    (evalDefectPresumptionM10 inp).status = .viol ∧
    "tkhk6502_m10_2_consumer_knew_defect" ∈ (evalDefectPresumptionM10 inp).violations := by
  unfold evalDefectPresumptionM10
  simp only [hValidD, hValidA, hOrd, hKnew, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases dateLe inp.defectAppearanceDate (addCalendarMonths inp.deliveryDate 6) <;>
    cases inp.incompatibleWithNature <;>
    simp [Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- 6502 TKHK m. 12/3: ayip agir kusur veya hile ile gizlenmisse zamanasimi hukumleri
    uygulanmaz; ne kadar sure gecerse gecsin (gecerli sirali tarihlerde) talep `.sat` olur. -/
theorem tkhk_m12_3_fraud_or_gross_negligence_eliminates_prescription
    (inp : ConsumerDefectPrescriptionInput)
    (hValidD : isValidEpochDate inp.deliveryDate = true)
    (hValidC : isValidEpochDate inp.claimDate = true)
    (hOrd : dateLe inp.deliveryDate inp.claimDate = true)
    (hFraud : inp.concealedByGrossNegligenceOrFraud = .yes) :
    (evalConsumerDefectClaimM12 inp).status = .sat := by
  simp [evalConsumerDefectClaimM12, hValidD, hValidC, hOrd, hFraud, Verdict.mkSat]

/-- 6502 TKHK m. 12/1-2: kanuni asgari taban (2/1/5/3 yil) asla varsayilan sureden buyuk degildir
    ve efektif ayip zamanasimi her halde kanuni tabandan kisa olamaz. -/
theorem tkhk_m12_effective_years_never_below_floor (cat : ConsumerGoodCategory)
    (opt : Option Nat) :
    statutoryDefectFloorYears cat ≤ effectiveDefectPrescriptionYearsM12 cat opt := by
  cases opt with
  | none =>
      cases cat <;> decide
  | some k =>
      unfold effectiveDefectPrescriptionYearsM12
      by_cases hlt : k < statutoryDefectFloorYears cat
      · simp only [hlt, ↓reduceIte]
        cases cat <;> decide
      · simp only [hlt, ↓reduceIte]
        omega

/-- 6502 TKHK m. 12/1-2: tasinirlarda 2 (ikinci el 1), konut/tatil tasinmazlarinda 5 (ikinci el 3)
    yillik kanuni asgari tabanin altindaki sozlesmesel kisaltma kaydi gecersizdir (`.viol`). -/
theorem tkhk_m12_contractual_shortening_below_floor_void (cat : ConsumerGoodCategory)
    (cy : Nat) (hlt : cy < statutoryDefectFloorYears cat) :
    (evalDefectPrescriptionClauseM12 cat cy).status = .viol ∧
    "tkhk6502_m12_contractual_shortening_void" ∈ (evalDefectPrescriptionClauseM12 cat cy).violations := by
  simp [evalDefectPrescriptionClauseM12, hlt, Verdict.mkViol]

/-- 6502 TKHK m. 12/1-2: ikinci el satista sozlesmesel kisaltma yoksa (`contractualPeriodYears = none`)
    kanuni varsayilan 2 yil (tasinir) / 5 yil (konut-tatil tasinmazi) uygulanir; 1/3 yillik tabana
    otomatik inmez. (2024-06-03 ikinci el tasinir teslimi, kisaltma yok, 2025-10-01 talep -> `.sat`.) -/
theorem tkhk_m12_2_second_hand_without_contractual_shortening_uses_statutory_default :
    let inp : ConsumerDefectPrescriptionInput :=
      { category := .movableSecondHand
        deliveryDate := ⟨2024, 6, 3⟩
        claimDate := ⟨2025, 10, 1⟩
        contractualPeriodYears := none
        concealedByGrossNegligenceOrFraud := .no }
    effectiveDefectPrescriptionYearsM12 .movableSecondHand none = 2 ∧
    effectiveDefectPrescriptionYearsM12 .residentialOrVacationImmovableSecondHand none = 5 ∧
    (evalConsumerDefectClaimM12 inp).status = .sat ∧
    (evalConsumerDefectClaimM12 { inp with contractualPeriodYears := some 1 }).status = .viol := by
  decide

/-- 6502 TKHK m. 12/1-2: kanuni tabandan kisa sozlesme kaydi gecersiz oldugundan yok sayilir ve
    kanuni varsayilan 2/5 yil icindeki ayip talebini asla engelleyemez. -/
theorem tkhk_m12_void_shortening_cannot_bar_claim_within_statutory_default
    (inp : ConsumerDefectPrescriptionInput) (shortYrs : Nat)
    (hValidD : isValidEpochDate inp.deliveryDate = true)
    (hValidC : isValidEpochDate inp.claimDate = true)
    (hOrd : dateLe inp.deliveryDate inp.claimDate = true)
    (hNoFraud : inp.concealedByGrossNegligenceOrFraud = .no)
    (hShort : inp.contractualPeriodYears = some shortYrs)
    (hLt : shortYrs < statutoryDefectFloorYears inp.category)
    (hReading : inp.voidShorteningFallsToFloor = false)
    (hWithin : dateLe inp.claimDate
      (nextBusinessDay (addCalendarYears inp.deliveryDate
        (statutoryDefectDefaultYears inp.category))) = true) :
    (evalConsumerDefectClaimM12 inp).status = .sat := by
  simp [evalConsumerDefectClaimM12, effectiveDefectYearsUnderReading, evalDeadlineBound,
    hValidD, hValidC, hOrd, hNoFraud, hShort, hLt, hReading, hWithin, Verdict.mkSat]

/-- 6502 TKHK m. 11/4 & m. 58: genel tasinirlarda 30 is gunu, konut/tatil tasinmazlarinda 60 is gunu,
    m. 58 yonetmelik eki listedeki mallarda ise ucretsiz onarimda ozel yonetmelik suresi (`maxDays > 0`),
    degisimde genel 30 is gunu uygulanir. -/
theorem tkhk_m11_4_repair_and_replacement_deadlines (choice : RepairOrReplacementChoice)
    (window : StatutoryMaxRepairWindow) (days : Nat)
    (hNonZero : ¬ (window = .regulationAnnexListedMovable 0 ∧ choice = .freeRepair)) :
    (days ≤ freeRepairMaxBusinessDaysM11_4 choice window →
      (evalFreeRepairDurationM11_4 choice window days).status = .sat) ∧
    (days > freeRepairMaxBusinessDaysM11_4 choice window →
      (evalFreeRepairDurationM11_4 choice window days).status = .viol) := by
  constructor
  · intro hle
    unfold evalFreeRepairDurationM11_4
    cases window with
    | generalMovable30BusinessDays =>
        simp [hle, Verdict.mkSat]
    | residentialOrVacationImmovable60BusinessDays =>
        simp [hle, Verdict.mkSat]
    | regulationAnnexListedMovable n =>
        cases n with
        | zero =>
            cases choice with
            | freeRepair => exact absurd ⟨rfl, rfl⟩ hNonZero
            | replacement => simp [hle, Verdict.mkSat]
        | succ k =>
            simp [hle, Verdict.mkSat]
  · intro hgt
    have hnot : ¬ (days ≤ freeRepairMaxBusinessDaysM11_4 choice window) := by omega
    unfold evalFreeRepairDurationM11_4
    cases window with
    | generalMovable30BusinessDays =>
        simp [hnot, Verdict.mkViol]
    | residentialOrVacationImmovable60BusinessDays =>
        simp [hnot, Verdict.mkViol]
    | regulationAnnexListedMovable n =>
        cases n with
        | zero =>
            cases choice with
            | freeRepair => exact absurd ⟨rfl, rfl⟩ hNonZero
            | replacement => simp [hnot, Verdict.mkViol]
        | succ k =>
            simp [hnot, Verdict.mkViol]

/-- 6502 TKHK m. 11/4 c. 2 & m. 58 yonetmelik eki liste regresyonu:
    20 is gunune tabi tuketici elektronigi 25. is gununde `.viol`,
    45 is gunune tabi binek otomobil 35. is gununde `.sat` (degisim talebi ise 30 is gunu siniriyla `.viol`). -/
theorem tkhk_m11_4_m58_regulation_annex_counterexamples :
    (evalFreeRepairDurationM11_4 .freeRepair (.regulationAnnexListedMovable 20) 25).status = .viol ∧
    (evalFreeRepairDurationM11_4 .freeRepair (.regulationAnnexListedMovable 45) 35).status = .sat ∧
    (evalFreeRepairDurationM11_4 .replacement (.regulationAnnexListedMovable 45) 35).status = .viol := by
  decide

/-! #### Grup C: Konut ve Catili Isyeri Kira Artisi Siniri (6098 TBK m. 344 ve m. 138) -/

/-- 6098 TBK m. 344/3 gecmis tespit tutarliligi (M5): ilk 5 yillik kira tespiti en erken 5. yilin
    sonunda yapilabileceginden `yearsSinceLastFiveYearDetermination = some k` iken
    `completedLeaseYears < 5 + k` tutarsizligi her halde `.undet` doner. -/
theorem tbk_m344_3_inconsistent_past_determination_years_undet (inp : LeaseRenewalInputM344) (k : Nat)
    (hSome : inp.yearsSinceLastFiveYearDetermination = some k)
    (hBad : k + 5 > inp.completedLeaseYears) :
    (evalLeaseRenewalM344 inp).status = .undet ∧
    UncertaintyItem.missingFact "tbk6098_m344_inconsistent_determination_years" ∈
      (evalLeaseRenewalM344 inp).uncertain := by
  simp [evalLeaseRenewalM344, hSome, hBad, Verdict.mkUndet]

/-- M5 regresyonu: 6. kira yilinda (`completedLeaseYears = 6`) son 5 yillik tespitten 5 yil gecmis
    olamayacagindan (`5 + 5 = 10 > 6`) sonuc kesinlikle `.undet` olur. -/
theorem tbk_m344_3_year6_with_some5_determination_undet :
    let inconsistentInp : LeaseRenewalInputM344 :=
      { renewalDate := ⟨2025, 3, 1⟩
        isResidential := true
        currency := .tryLease
        completedLeaseYears := 6
        yearsSinceLastFiveYearDetermination := some 5
        hasPartyAgreement := true
        proposedIncreaseBps := 5500
        cpi12MonthAvgBps := 4525
        comparableAndEquityAssessed := .yes }
    (evalLeaseRenewalM344 inconsistentInp).status = .undet ∧
    UncertaintyItem.missingFact "tbk6098_m344_inconsistent_determination_years" ∈
      (evalLeaseRenewalM344 inconsistentInp).uncertain := by
  decide

/-- 6098 TBK m. 344/1: TL kirasinda 5 yillik tespit dongusu acik degilken (ilk 5 yil veya ara yillar),
    taraflarca kararlastirilan artis orani 12 aylik ortalama TUFE oranini asmiyorsa gecerlidir (`.sat`). -/
theorem tbk_m344_1_agreed_within_cpi_sat (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .tryLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hNotCycle : isFiveYearDeterminationCycleOpen inp = false)
    (hScope : leaseRenewalDateInScope inp = true)
    (hCpiDate : dateLe ⟨2019, 1, 1⟩ inp.renewalDate = true)
    (hRes : inp.isResidential = true)
    (hAgr : inp.hasPartyAgreement = true)
    (hCap : inp.proposedIncreaseBps ≤ inp.cpi12MonthAvgBps)
    (hStat : inp.proposedIncreaseBps ≤ TrLaw.RuleGroupAudit.tbk344StatutoryCapBps
      ⟨inp.renewalDate, inp.isResidential, inp.cpi12MonthAvgBps⟩) :
    (evalLeaseRenewalM344 inp).status = .sat := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hnot : ¬ (inp.proposedIncreaseBps > inp.cpi12MonthAvgBps) := Nat.not_lt.mpr hCap
  have hnot2 : ¬ (inp.proposedIncreaseBps > TrLaw.RuleGroupAudit.tbk344StatutoryCapBps
      ⟨inp.renewalDate, inp.isResidential, inp.cpi12MonthAvgBps⟩) := Nat.not_lt.mpr hStat
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  rw [hRes] at hnot2
  unfold evalLeaseRenewalM344
  simp [hBadFalse, hScope, hCpiDate, hW, hRes, hCur, hNotCycle, hAgr, hnot, hnot2, Verdict.mkSat]

/-- 6098 TBK m. 344/1-2 & m. 344/3 c. 2: TL kirasinda 5 yillik tespit dongusu acik degilken
    (ilk 5 yil veya 5 yillik tespiti izleyen ara yillar), 12 aylik ortalama TUFE oranini asan artis
    taraflar anlassa da anlasmasa da her halde gecersizdir (`.viol`). -/
theorem tbk_m344_1_2_exceeding_cpi_always_viol (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .tryLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hNotCycle : isFiveYearDeterminationCycleOpen inp = false)
    (hScope : leaseRenewalDateInScope inp = true)
    (hCpiDate : dateLe ⟨2019, 1, 1⟩ inp.renewalDate = true)
    (hRes : inp.isResidential = true)
    (hOver : inp.proposedIncreaseBps > inp.cpi12MonthAvgBps) :
    (evalLeaseRenewalM344 inp).status = .viol ∧
    "tbk6098_m344_1_2_exceeds_cpi_12m_avg" ∈ (evalLeaseRenewalM344 inp).violations := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  unfold evalLeaseRenewalM344
  simp [hBadFalse, hScope, hCpiDate, hW, hCur, hNotCycle, hOver, Verdict.mkViol]

/-- 6098 TBK m. 344/3 c. 2 ara yil regresyonu: 5. yilda m. 344/3 tespiti yapildiktan sonra
    6. yilda (`completedLeaseYears = 6`, `yearsSinceLastFiveYearDetermination = some 1 < 5`)
    TUFE tavanina donulur; %45.25 TUFE'ye karsi %55.00 artis (emsal degerlendirilse dahi) `.viol` olur;
    10. yilda (`some 5`) yeni 5 yillik tespit dongusu tekrar acilir (belirleme istenirse). -/
theorem tbk_m344_3_year6_intermediate_reverts_to_cpi_cap :
    let yr6 : LeaseRenewalInputM344 :=
      { renewalDate := ⟨2025, 3, 1⟩
        isResidential := true
        currency := .tryLease
        completedLeaseYears := 6
        yearsSinceLastFiveYearDetermination := some 1
        hasPartyAgreement := true
        proposedIncreaseBps := 5500
        cpi12MonthAvgBps := 4525
        comparableAndEquityAssessed := .yes }
    let yr10 : LeaseRenewalInputM344 :=
      { yr6 with
        completedLeaseYears := 10
        yearsSinceLastFiveYearDetermination := some 5
        courtDeterminationSought := true }
    (evalLeaseRenewalM344 yr6).status = .viol ∧
    "tbk6098_m344_1_2_exceeds_cpi_12m_avg" ∈ (evalLeaseRenewalM344 yr6).violations ∧
    (evalLeaseRenewalM344 yr10).status = .sat := by
  decide

/-- 6098 TBK m. 344/2 acik doku korunumu: 5 yillik tespit dongusu acik degilken anlasma yoksa
    ve artis TUFE icindeyse, kiralananin durumu ve hakkaniyet `.unknown` iken sonuc `.undet` olur. -/
theorem tbk_m344_2_unagreed_unknown_equity_stays_undet (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .tryLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hNotCycle : isFiveYearDeterminationCycleOpen inp = false)
    (hScope : leaseRenewalDateInScope inp = true)
    (hCpiDate : dateLe ⟨2019, 1, 1⟩ inp.renewalDate = true)
    (hRes : inp.isResidential = true)
    (hStat : inp.proposedIncreaseBps ≤ TrLaw.RuleGroupAudit.tbk344StatutoryCapBps
      ⟨inp.renewalDate, inp.isResidential, inp.cpi12MonthAvgBps⟩)
    (hNoAgr : inp.hasPartyAgreement = false)
    (hCap : inp.proposedIncreaseBps ≤ inp.cpi12MonthAvgBps)
    (hUnk : inp.propertyConditionAndEquityAssessed = .unknown) :
    (evalLeaseRenewalM344 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk6098_m344_2_kiralanan_durumu_hakkaniyet") ∈
      (evalLeaseRenewalM344 inp).uncertain := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hnot : ¬ (inp.proposedIncreaseBps > inp.cpi12MonthAvgBps) := Nat.not_lt.mpr hCap
  have hnot2 : ¬ (inp.proposedIncreaseBps > TrLaw.RuleGroupAudit.tbk344StatutoryCapBps
      ⟨inp.renewalDate, inp.isResidential, inp.cpi12MonthAvgBps⟩) := Nat.not_lt.mpr hStat
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  rw [hRes] at hnot2
  unfold evalLeaseRenewalM344
  simp [hBadFalse, hScope, hCpiDate, hW, hRes, hCur, hNotCycle, hNoAgr, hnot, hnot2, hUnk, Verdict.mkUndet]

/-- 6098 TBK m. 344/3 acik doku korunumu: 5 yillik tespit dongusu acikken emsal kira ve hakkaniyet
    degerlendirmesi `.unknown` iken sonuc `.undet` korunur. -/
theorem tbk_m344_3_post_five_years_unknown_comparable_stays_undet (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .tryLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hCycle : isFiveYearDeterminationCycleOpen inp = true)
    (hScope : leaseRenewalDateInScope inp = true)
    (hCpiDate : dateLe ⟨2019, 1, 1⟩ inp.renewalDate = true)
    (hRes : inp.isResidential = true)
    (hCourt : inp.courtDeterminationSought = true)
    (hUnk : inp.comparableAndEquityAssessed = .unknown) :
    (evalLeaseRenewalM344 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk6098_m344_3_4_emsal_kira_hakkaniyet") ∈
      (evalLeaseRenewalM344 inp).uncertain := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  unfold evalLeaseRenewalM344
  simp [hBadFalse, hScope, hCpiDate, hW, hCur, hCycle, hCourt, hUnk, Verdict.mkUndet]

/-- 6098 TBK m. 344/3: mahkemeden belirleme istendiginde TUFE + kiralananin durumu + emsal kira +
    hakkaniyet degerlendirildiginde (`.yes`), 12 aylik TUFE ust siniri asilsa dahi belirleme `.sat` olur. -/
theorem tbk_m344_3_post_five_years_assessed_allows_above_cpi (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .tryLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hCycle : isFiveYearDeterminationCycleOpen inp = true)
    (hScope : leaseRenewalDateInScope inp = true)
    (hCpiDate : dateLe ⟨2019, 1, 1⟩ inp.renewalDate = true)
    (hRes : inp.isResidential = true)
    (hCourt : inp.courtDeterminationSought = true)
    (hAssessed : inp.comparableAndEquityAssessed = .yes) :
    (evalLeaseRenewalM344 inp).status = .sat := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  unfold evalLeaseRenewalM344
  simp [hBadFalse, hScope, hCpiDate, hW, hCur, hCycle, hCourt, hAssessed, Verdict.mkSat]

/-- 6098 TBK m. 344/4: yabanci para kirasinda 5 yillik dongu acik degilken TBK m. 138 asiri ifa
    guclugu bulunmuyorsa (`.no`) herhangi bir kira artisi gecersizdir (`.viol`). -/
theorem tbk_m344_4_foreign_currency_five_year_freeze_viol_without_hardship
    (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .foreignCurrencyLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hNotCycle : isFiveYearDeterminationCycleOpen inp = false)
    (hScope : leaseRenewalDateInScope inp = true)
    (hRes : inp.isResidential = true)
    (hNoDet : inp.yearsSinceLastFiveYearDetermination = none)
    (hPos : inp.proposedIncreaseBps > 0)
    (hNoHardship : inp.hardshipM138Established = .no) :
    (evalLeaseRenewalM344 inp).status = .viol ∧
    "tbk6098_m344_4_foreign_currency_five_year_freeze" ∈ (evalLeaseRenewalM344 inp).violations := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hne : (inp.proposedIncreaseBps == 0) = false := by
    have : inp.proposedIncreaseBps ≠ 0 := by omega
    exact beq_false_of_ne this
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  cases hA : inp.courtAdaptationRendered <;>
    simp [evalLeaseRenewalM344, hNoDet, hScope, hW, hCur, hNotCycle, hne, hNoHardship, hA,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- 6098 TBK m. 344/4 & m. 138: yabanci para kirasinda ilk 5 yilda asiri ifa guclugu sabit olsa dahi
    mahkemece uyarlama karari verilmeden (`courtAdaptationRendered = .no`) tek tarafli artis (orn. %1000)
    gecersizdir (`.viol`); `courtAdaptationRendered = .unknown` iken `.undet` korunur; ancak mahkeme
    uyarlama karariyla (`.yes`) `.sat` olur. -/
theorem tbk_m344_4_m138_requires_court_adaptation_not_unilateral_increase
    (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .foreignCurrencyLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hNotCycle : isFiveYearDeterminationCycleOpen inp = false)
    (hScope : leaseRenewalDateInScope inp = true)
    (hRes : inp.isResidential = true)
    (hNoDet : inp.yearsSinceLastFiveYearDetermination = none)
    (hPos : inp.proposedIncreaseBps > 0)
    (hHardship : inp.hardshipM138Established = .yes) :
    (inp.courtAdaptationRendered = .no →
      (evalLeaseRenewalM344 inp).status = .viol ∧
      "tbk6098_m138_unilateral_increase_without_court_adaptation" ∈ (evalLeaseRenewalM344 inp).violations) ∧
    (inp.courtAdaptationRendered = .unknown →
      (evalLeaseRenewalM344 inp).status = .undet) ∧
    (inp.courtAdaptationRendered = .yes →
      (evalLeaseRenewalM344 inp).status = .sat) := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hne : (inp.proposedIncreaseBps == 0) = false := by
    have : inp.proposedIncreaseBps ≠ 0 := by omega
    exact beq_false_of_ne this
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  refine ⟨?_, ?_, ?_⟩
  · intro hNo
    simp [evalLeaseRenewalM344, hScope, hW, hNoDet, hCur, hNotCycle, hne, hHardship, hNo,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]
  · intro hUnk
    simp [evalLeaseRenewalM344, hScope, hW, hNoDet, hCur, hNotCycle, hne, hHardship, hUnk,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · intro hYes
    simp [evalLeaseRenewalM344, hScope, hW, hNoDet, hCur, hNotCycle, hne, hHardship, hYes,
      Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- 6098 TBK m. 344/4 c. 3: yabanci para kirasinda 5 yil sonrasi belirlemede emsal/hakkaniyet
    yaninda yabanci paranin degerindeki degisiklikler (`fxValueChangesConsidered`) de gozetilmelidir;
    `.no` ise `.viol`, `.unknown` ise `.undet` doner. -/
theorem tbk_m344_4_post_five_years_requires_fx_value_changes (inp : LeaseRenewalInputM344)
    (hCur : inp.currency = .foreignCurrencyLease)
    (hConsistent : match inp.yearsSinceLastFiveYearDetermination with
                   | none => True
                   | some k => k + 5 ≤ inp.completedLeaseYears)
    (hCycle : isFiveYearDeterminationCycleOpen inp = true)
    (hScope : leaseRenewalDateInScope inp = true)
    (hRes : inp.isResidential = true)
    (hComp : inp.comparableAndEquityAssessed = .yes) :
    (inp.fxValueChangesConsidered = .no →
      (evalLeaseRenewalM344 inp).status = .viol ∧
      "tbk6098_m344_4_fx_value_changes_not_considered" ∈ (evalLeaseRenewalM344 inp).violations) ∧
    (inp.fxValueChangesConsidered = .unknown →
      (evalLeaseRenewalM344 inp).status = .undet) ∧
    (inp.fxValueChangesConsidered = .yes →
      (evalLeaseRenewalM344 inp).status = .sat) := by
  have hBadFalse : (match inp.yearsSinceLastFiveYearDetermination with
                    | none => false
                    | some k => decide (k + 5 > inp.completedLeaseYears)) = false := by
    cases hy : inp.yearsSinceLastFiveYearDetermination with
    | none => rfl
    | some k =>
        rw [hy] at hConsistent
        simp [Nat.not_lt.mpr hConsistent]
  have hW : leaseRenewalIn6217Window inp = false := by
    simp [leaseRenewalIn6217Window, hRes]
  refine ⟨?_, ?_, ?_⟩
  · intro hNo
    simp [evalLeaseRenewalM344, hBadFalse, hScope, hW, hCur, hCycle, hComp, hNo,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]
  · intro hUnk
    simp [evalLeaseRenewalM344, hBadFalse, hScope, hW, hCur, hCycle, hComp, hUnk,
      Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · intro hYes
    simp [evalLeaseRenewalM344, hBadFalse, hScope, hW, hCur, hCycle, hComp, hYes,
      Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- Kira gecis taniklari: 2023 konut yenilemesinde %50 artis TUFE %70 olsa da %25 tavanini
    asar; 2018 yenilemesi TUFE ile olculemez; bes yil sonrasinda belirleme istenmedikce
    anlasma tavana tabidir, istendiginde degildir. -/
theorem tbk_m344_transition_and_five_year_witnesses :
    (evalLeaseRenewalM344 { renewalDate := ⟨2023, 3, 1⟩, isResidential := true, proposedIncreaseBps := 5000, cpi12MonthAvgBps := 7000 }).status = .viol ∧
    (evalLeaseRenewalM344 { renewalDate := ⟨2018, 3, 1⟩, isResidential := true, proposedIncreaseBps := 1200, cpi12MonthAvgBps := 1100 }).status = .undet ∧
    (evalLeaseRenewalM344 { renewalDate := ⟨2025, 3, 1⟩, isResidential := true, completedLeaseYears := 6, proposedIncreaseBps := 9000, cpi12MonthAvgBps := 4000, comparableAndEquityAssessed := .yes }).status = .viol ∧
    (evalLeaseRenewalM344 { renewalDate := ⟨2025, 3, 1⟩, isResidential := true, completedLeaseYears := 6, proposedIncreaseBps := 9000, cpi12MonthAvgBps := 4000, comparableAndEquityAssessed := .yes, courtDeterminationSought := true }).status = .sat ∧
    (evalLeaseRenewalM344 { renewalDate := ⟨2025, 3, 1⟩, isResidential := true, completedLeaseYears := 6, proposedIncreaseBps := 9000, cpi12MonthAvgBps := 4000, comparableAndEquityAssessed := .yes, capBindsAfterFiveYears := false }).status = .sat ∧
    (evalLeaseRenewalM344 { renewalDate := ⟨2019, 3, 1⟩, isResidential := false, proposedIncreaseBps := 3000, cpi12MonthAvgBps := 2000, tenantIsMerchantOrLegalPerson := some true }).status = .viol := by
  decide

/-- Tam sayi baz puan kira hesabinda monotonluk: dusuk artis orani asla daha yuksek kira uretmez. -/
theorem computeAdjustedRentKurus_monotone_in_bps (priorRent bps1 bps2 : Nat)
    (hle : bps1 ≤ bps2) :
    computeAdjustedRentKurus priorRent bps1 ≤ computeAdjustedRentKurus priorRent bps2 := by
  unfold computeAdjustedRentKurus
  have hmul : priorRent * bps1 ≤ priorRent * bps2 := Nat.mul_le_mul_left priorRent hle
  have hdiv : (priorRent * bps1) / 10000 ≤ (priorRent * bps2) / 10000 :=
    Nat.div_le_div_right hmul
  omega

/-! #### Grup D: Zamanasimi, Durma, Kesilme, Def'i ve Muteselsil Borcluluk (6098 TBK m. 72, 146-166) -/

/-- 6098 TBK m. 161 evrensel kurali: zamanasimi bir def'idir; borclu ileri surmemisse
    (`debtorRaisedDefense = false`) mahkemenin re'sen zamanasimindan ret vermesi TUM OKUMALARDA
    ve sure ne kadar gecmis olursa olsun `.viol "tbk6098_m161_ex_officio_prescription_forbidden"` olur. -/
theorem tbk_m161_ex_officio_dismissal_always_viol (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hNoDef : inp.debtorRaisedDefense = false) :
    (evalPrescriptionCourtActionM161 r inp).status = .viol ∧
    "tbk6098_m161_ex_officio_prescription_forbidden" ∈
      (evalPrescriptionCourtActionM161 r inp).violations := by
  simp [evalPrescriptionCourtActionM161, hAct, hNoDef, Verdict.mkViol]

/-- 6098 TBK m. 161: borclu zamanasimi def'i ileri surmediginde mahkemenin esasa devam etmesi
    tum okumalarda kesinlikle hukuka uygundur (`.sat`). -/
theorem tbk_m161_proceed_on_merits_without_defense_sat (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hAct : inp.courtAction = .proceedOnMerits)
    (hNoDef : inp.debtorRaisedDefense = false) :
    (evalPrescriptionCourtActionM161 r inp).status = .sat := by
  simp [evalPrescriptionCourtActionM161, hAct, hNoDef, Verdict.mkSat]

/-- 6098 TBK m. 156/2 evrensel kurali: borc bir senetle ikrar edilmis veya mahkeme/hakem
    kararina baglanmissa, eski sure 10 yildan uzun olsa dahi yeni sure HER ZAMAN tam 10 yildir. -/
theorem tbk_m156_2_deed_or_judgment_always_ten_years (r : PrivateLawReading)
    (regime : PrescriptionRegime) :
    freshPrescriptionYearsM156 r regime true = 10 := rfl

/-- 6098 TBK m. 156/2 regresyonu: 15 yillik ceza zamanasimina tabi haksiz fiil senetle ikrar
    edildiginde yeni sure 15 yil degil tam 10 yil olur (`2017-01-05` ikrar -> `2027-01-05` bitis;
    `2028-06-01` davasinda borclu def'i ile ret `.sat` olur). -/
theorem tbk_m156_2_fifteen_year_criminal_tort_deed_yields_ten_years :
    let reg : PrescriptionRegime := .tortM72 ⟨2016, 1, 5⟩ (some ⟨2016, 1, 5⟩) (some 15) true
    let inp : PrescriptionCaseInput :=
      { regime := reg
        dueDate := ⟨2016, 1, 5⟩
        suitDate := ⟨2028, 6, 1⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        interruptionGround := .debtorAcknowledgmentOrPartialPayment
        interruptionDate := some ⟨2017, 1, 5⟩
        acknowledgedByDeedOrJudgment := true }
    freshPrescriptionYearsM156 r_mainstream reg true = 10 ∧
    (evalPrescriptionCourtActionM161 r_mainstream inp).status = .sat ∧
    (evalPrescriptionCourtActionM161 r_mainstream { inp with suitDate := ⟨2027, 1, 5⟩ }).status = .viol := by
  decide

/-- 6098 TBK m. 72 eksik ogrenme tarihi guvenligi: subjektif ogrenme tarihi bilinmezken
    (`learningDate = none`) ve kesilme/dava fiil + 2 yil sonrasina ancak 10 yil siniri icine
    dustugunde ASLA `.notExpired` donmez, kesinlikle `.undetermined` doner. -/
theorem tbk_m72_missing_learning_date_interruption_past_2y_undetermined :
    let inp : PrescriptionCaseInput :=
      { regime := .tortM72 ⟨2016, 1, 4⟩ none none true
        dueDate := ⟨2016, 1, 4⟩
        suitDate := ⟨2026, 6, 2⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        interruptionGround := .debtorAcknowledgmentOrPartialPayment
        interruptionDate := some ⟨2025, 6, 2⟩ }
    computePrescriptionExpiry r_mainstream inp = .undetermined "tbk6098_m72_learning_date_unknown" ∧
    (evalPrescriptionCourtActionM161 r_mainstream inp).status = .undet := by
  decide

/-- 6098 TBK m. 146: durma ve kesilme yokken genel 10 yillik zamanasimi henuz dolmamisken
    mahkemenin zamanasimindan ret vermesi `.viol "tbk6098_prescription_not_yet_expired"` olur. -/
theorem tbk_m146_general_ten_years_timely_dismissal_viol (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hReg : inp.regime = .generalTenYearsM146)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoToll : inp.preInterruptionTolling = [])
    (hNoInt : inp.interruptionGround = .none)
    (hValidDue : isValidEpochDate inp.dueDate = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hOrd : dateLe inp.dueDate inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.dueDate = true)
    (hTimely : dateLe inp.suitDate (nextBusinessDay (addCalendarYears inp.dueDate 10)) = true) :
    (evalPrescriptionCourtActionM161 r inp).status = .viol ∧
    "tbk6098_prescription_not_yet_expired" ∈ (evalPrescriptionCourtActionM161 r inp).violations := by
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, hReg, hAct, hDef, hNoToll, hNoInt, hValidDue, hValidSuit, hOrd,
    hTimely, Verdict.mkViol]

/-- 6098 TBK m. 146: durma ve kesilme yokken genel 10 yillik sure dolmus (2020-2035 takvimiyle
    dogrulanmis) ve borclu def'i ileri surmusse mahkemenin ret karari `.sat` olur. -/
theorem tbk_m146_general_ten_years_expired_with_defense_sat (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hReg : inp.regime = .generalTenYearsM146)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoToll : inp.preInterruptionTolling = [])
    (hNoInt : inp.interruptionGround = .none)
    (hValidDue : isValidEpochDate inp.dueDate = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hOrd : dateLe inp.dueDate inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.dueDate = true)
    (hLate : dateLe inp.suitDate (nextBusinessDay (addCalendarYears inp.dueDate 10)) = false)
    (hEve : dateLe inp.suitDate (latestReadingBusinessDay (addCalendarYears inp.dueDate 10)) = false)
    (hCov : nextBusinessDayCalendarStatus (addCalendarYears inp.dueDate 10) = .verified2020_2035) :
    (evalPrescriptionCourtActionM161 r inp).status = .sat := by
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, hReg, hAct, hDef, hNoToll, hNoInt, hValidDue, hValidSuit, hOrd,
    hLate, hEve, hCov, Verdict.mkSat]

/-- 6098 TBK m. 147: durma ve kesilme yokken 5 yillik zamanasimi dolmus (2020-2035 takvimiyle
    dogrulanmis) ve borclu def'i ileri surmusse zamanasimindan ret karari `.sat` olur. -/
theorem tbk_m147_five_years_expired_with_defense_sat (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hReg : inp.regime = .fiveYearsM147)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoToll : inp.preInterruptionTolling = [])
    (hNoInt : inp.interruptionGround = .none)
    (hValidDue : isValidEpochDate inp.dueDate = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hOrd : dateLe inp.dueDate inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.dueDate = true)
    (hLate : dateLe inp.suitDate (nextBusinessDay (addCalendarYears inp.dueDate 5)) = false)
    (hEve : dateLe inp.suitDate (latestReadingBusinessDay (addCalendarYears inp.dueDate 5)) = false)
    (hCov : nextBusinessDayCalendarStatus (addCalendarYears inp.dueDate 5) = .verified2020_2035) :
    (evalPrescriptionCourtActionM161 r inp).status = .sat := by
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, hReg, hAct, hDef, hNoToll, hNoInt, hValidDue, hValidSuit, hOrd,
    hLate, hEve, hCov, Verdict.mkSat]

/-- 6098 TBK m. 153 yapilandirilmis durma monotonlugu: gecerli durma donemleri listesi ham
    zamanasimi son tarihini asla geriye cekmez (`addCalendarYears baseStart years ≤ finalDeadline`). -/
theorem tbk_m153_structured_tolling_never_shortens_deadline
    (baseStart finalDeadline : SimpleDate) (years : Nat) (periods : List TollingPeriodM153)
    (hValidStart : isValidEpochDate baseStart = true)
    (hOk : applyTollingPeriodsM153 baseStart years periods = .ok finalDeadline) :
    dateLe (addCalendarYears baseStart years) finalDeadline = true := by
  have hge := applyTollingBeforeStart_ge years periods none baseStart finalDeadline
    hValidStart hOk
  simpa [dateLe] using hge

/-- 6098 TBK m. 153 durma gunu monotonlugu: daha fazla durma gunu ham zamanasimi son tarihini
    asla geriye cekmez (`t1 ≤ t2 -> addDays d t1 ≤ addDays d t2`). -/
theorem tbk_m153_tolling_extends_deadline_monotone (d : SimpleDate) (t1 t2 : Nat)
    (hValid : isValidEpochDate d = true) (hle : t1 ≤ t2) :
    dateLe (addDays d t1) (addDays d t2) = true := by
  have hsum : t2 = t1 + (t2 - t1) := by omega
  rw [hsum, addDays_add]
  have hv1 := (toEpochDay_addDays_ge d t1 hValid).2
  have hge := (toEpochDay_addDays_ge (addDays d t1) (t2 - t1) hv1).1
  simpa [dateLe] using hge

/-- 6098 TBK m. 153: ters sirali (`endDate < startDate`) durma donemi reddedilir (`.error`). -/
theorem tbk_m153_reversed_tolling_period_rejected (baseStart : SimpleDate) (years : Nat)
    (p : TollingPeriodM153) (rest : List TollingPeriodM153)
    (hValidS : isValidEpochDate p.startDate = true)
    (hValidE : isValidEpochDate p.endDate = true)
    (hRev : dateLe p.startDate p.endDate = false) :
    applyTollingPeriodsM153 baseStart years (p :: rest) =
      .error "tbk6098_m153_tolling_end_before_start" := by
  simp [applyTollingPeriodsM153, applyTollingBeforeStart, hValidS, hValidE, hRev]

/-- B1 regresyonu (TBK m. 72 & m. 153): ogrenme tarihinden once sona ermis durma donemleri
    2 yillik nispi sureye eklenmez. Fiil 2020-01-15, evlilik durmasi 2020-02-03 .. 2021-02-03,
    ogrenme 2022-06-06, dava 2024-07-10 -> nispi 2 yillik sure 2024-06-06'da dolmustur
    (`.expiredVerified`) ve borclu def'i ileri surdugunde ret `.sat` olur. -/
theorem tbk_m72_m153_pre_learning_tolling_does_not_extend_relative_2y :
    let inp : PrescriptionCaseInput :=
      { regime := .tortM72 ⟨2020, 1, 15⟩ (some ⟨2022, 6, 6⟩) none true
        dueDate := ⟨2020, 1, 15⟩
        suitDate := ⟨2024, 7, 10⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        preInterruptionTolling :=
          [{ reason := .spousalClaimDuringMarriage
             startDate := ⟨2020, 2, 3⟩
             endDate := ⟨2021, 2, 3⟩ }] }
    computePrescriptionExpiry r_mainstream inp = .expiredVerified ∧
    (evalPrescriptionCourtActionM161 r_mainstream inp).status = .sat := by
  decide

/-- B2 regresyonu (TBK m. 92, 151, 153): baslangic tarihinde zaten mevcut durma sebebi
    (`start ≤ baseStart ≤ end`) oldugunda zamanasimi sebebin kalktigi `end` tarihinden
    takvim yili hesabina baslar (artik yil kaymasi olmaz):
    - Ornek 1: muacceliyet 2020-01-15, evlilik 2019-01-01 .. 2020-03-17, 5 yil -> son gun
      2025-03-17 -> dava 2025-03-18 `.expiredVerified`, ret `.sat` (2025-03-17 `.notExpired`).
    - Ornek 2 (TBK m. 72, ogrenme bilinmiyor): fiil 2024-01-15, baslangictaki durma sonu
      2024-03-17, dava 2026-03-18, `learningDate = none` -> en erken nispi sure 2026-03-17'de
      dolmus olabileceginden `.undetermined` (asla `.notExpired` degil). -/
theorem tbk_m153_initial_tolling_starts_from_end_date_no_leap_drift :
    let ex1 : PrescriptionCaseInput :=
      { regime := .fiveYearsM147
        dueDate := ⟨2020, 1, 15⟩
        suitDate := ⟨2025, 3, 18⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        preInterruptionTolling :=
          [{ reason := .spousalClaimDuringMarriage
             startDate := ⟨2019, 1, 1⟩
             endDate := ⟨2020, 3, 17⟩ }] }
    let ex2 : PrescriptionCaseInput :=
      { regime := .tortM72 ⟨2024, 1, 15⟩ none none true
        dueDate := ⟨2024, 1, 15⟩
        suitDate := ⟨2026, 3, 18⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        preInterruptionTolling :=
          [{ reason := .spousalClaimDuringMarriage
             startDate := ⟨2024, 1, 1⟩
             endDate := ⟨2024, 3, 17⟩ }] }
    computePrescriptionExpiry r_mainstream ex1 = .expiredVerified ∧
    (evalPrescriptionCourtActionM161 r_mainstream ex1).status = .sat ∧
    computePrescriptionExpiry r_mainstream { ex1 with suitDate := ⟨2025, 3, 17⟩ } = .notExpired ∧
    computePrescriptionExpiry r_mainstream ex2 = .undetermined "tbk6098_m72_learning_date_unknown" ∧
    (evalPrescriptionCourtActionM161 r_mainstream ex2).status = .undet := by
  decide

/-- 6098 TBK m. 157/3 iflas masasina basvurma: alacagin iflas hukumlerine gore yeniden istenmesi
    imkaninin dogdugu tarih (`bankruptcyReassertableDate`) verilmemisse sonuc `.undet` olur;
    verildiginde yeni sure basvuru tarihinden degil yeniden istenebilirlik tarihinden baslar. -/
theorem tbk_m157_3_bankruptcy_requires_reassertable_date :
    let baseInp : PrescriptionCaseInput :=
      { regime := .fiveYearsM147
        dueDate := ⟨2020, 4, 1⟩
        suitDate := ⟨2029, 7, 1⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription
        interruptionGround := .bankruptcyEstateFiling none
        interruptionDate := some ⟨2023, 4, 1⟩ }
    let withReassert : PrescriptionCaseInput :=
      { baseInp with interruptionGround := .bankruptcyEstateFiling (some ⟨2026, 4, 1⟩) }
    computePrescriptionExpiry r_mainstream baseInp =
      .undetermined "tbk6098_m157_3_bankruptcy_reassertable_date_missing" ∧
    (evalPrescriptionCourtActionM161 r_mainstream baseInp).status = .undet ∧
    -- Yeniden istenebilirlik 2026-04-01 -> +5 yil = 2031-04-01 -> 2029-07-01 dolmamis -> ret `.viol`
    (evalPrescriptionCourtActionM161 r_mainstream withReassert).status = .viol := by
  decide

/-- 6098 TBK m. 154/2 (yetkisiz icra dairesi kurali): durma donemi yokken sure dolmadan yetkisiz
    icra dairesinde yapilan takip 5 yillik zamanasimini keser ve yeni 5/10 yillik sureyi baslatir;
    yeni sure icinde acilan davanin zamanasimindan reddi tum okumalarda `.viol` olur. -/
theorem tbk_m154_incompetent_enforcement_office_interrupts_and_restarts
    (r : PrivateLawReading) (inp : PrescriptionCaseInput) (idate : SimpleDate)
    (hReg : inp.regime = .fiveYearsM147)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoPre : inp.preInterruptionTolling = [])
    (hNoPost : inp.postInterruptionTolling = [])
    (hInt : inp.interruptionGround = .creditorEnforcementTracking true)
    (hIntDate : inp.interruptionDate = some idate)
    (hValidDue : isValidEpochDate inp.dueDate = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hValidInt : isValidEpochDate idate = true)
    (hOrdDueSuit : dateLe inp.dueDate inp.suitDate = true)
    (hOrdDueInt : dateLe inp.dueDate idate = true)
    (hOrdIntSuit : dateLe idate inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.dueDate = true)
    (hNoAct : inp.lastProceduralActDate = none)
    (hIntTimely : dateLe idate (nextBusinessDay (addCalendarYears inp.dueDate 5)) = true)
    (hSuitInFresh : dateLe inp.suitDate
      (nextBusinessDay (addCalendarYears idate
        (if inp.acknowledgedByDeedOrJudgment then 10 else 5))) = true) :
    (evalPrescriptionCourtActionM161 r inp).status = .viol ∧
    "tbk6098_prescription_not_yet_expired" ∈ (evalPrescriptionCourtActionM161 r inp).violations := by
  have hNotLt : dateLt inp.suitDate idate = false := by
    unfold dateLt
    have hle : toEpochDay idate ≤ toEpochDay inp.suitDate := by simpa [dateLe] using hOrdIntSuit
    have hnot : ¬ (toEpochDay inp.suitDate < toEpochDay idate) := Nat.not_lt.mpr hle
    simp [hnot]
  have hfresh : freshPrescriptionYearsM156 r .fiveYearsM147 inp.acknowledgedByDeedOrJudgment =
      if inp.acknowledgedByDeedOrJudgment then 10 else 5 := by
    cases inp.acknowledgedByDeedOrJudgment <;> simp [freshPrescriptionYearsM156]
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, hNoAct, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, guardUnknownProceduralAct, hReg, hAct, hDef, hNoPre, hNoPost, hInt, hIntDate, hValidDue,
    hValidSuit, hValidInt, hOrdDueSuit, hOrdDueInt, hOrdIntSuit, hIntTimely, hNotLt, hfresh,
    hSuitInFresh, Verdict.mkViol]

/-- 6098 TBK m. 154/1: durma donemi yokken borclunun sure dolmadan borcu ikrari veya kismi
    odemesi genel 10 yillik zamanasimini keser ve yeni 10 yillik sureyi baslatir. -/
theorem tbk_m154_debtor_acknowledgment_restarts_period
    (r : PrivateLawReading) (inp : PrescriptionCaseInput) (idate : SimpleDate)
    (hReg : inp.regime = .generalTenYearsM146)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoPre : inp.preInterruptionTolling = [])
    (hNoPost : inp.postInterruptionTolling = [])
    (hInt : inp.interruptionGround = .debtorAcknowledgmentOrPartialPayment)
    (hIntDate : inp.interruptionDate = some idate)
    (hValidDue : isValidEpochDate inp.dueDate = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hValidInt : isValidEpochDate idate = true)
    (hOrdDueSuit : dateLe inp.dueDate inp.suitDate = true)
    (hOrdDueInt : dateLe inp.dueDate idate = true)
    (hOrdIntSuit : dateLe idate inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.dueDate = true)
    (hIntTimely : dateLe idate (nextBusinessDay (addCalendarYears inp.dueDate 10)) = true)
    (hSuitInFresh : dateLe inp.suitDate (nextBusinessDay (addCalendarYears idate 10)) = true) :
    (evalPrescriptionCourtActionM161 r inp).status = .viol := by
  have hNotLt : dateLt inp.suitDate idate = false := by
    unfold dateLt
    have hle : toEpochDay idate ≤ toEpochDay inp.suitDate := by simpa [dateLe] using hOrdIntSuit
    have hnot : ¬ (toEpochDay inp.suitDate < toEpochDay idate) := Nat.not_lt.mpr hle
    simp [hnot]
  have hfresh : freshPrescriptionYearsM156 r .generalTenYearsM146 inp.acknowledgedByDeedOrJudgment = 10 := by
    cases inp.acknowledgedByDeedOrJudgment <;> simp [freshPrescriptionYearsM156]
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, guardUnknownProceduralAct, hReg, hAct, hDef, hNoPre, hNoPost, hInt, hIntDate, hValidDue,
    hValidSuit, hValidInt, hOrdDueSuit, hOrdDueInt, hOrdIntSuit, hIntTimely, hNotLt, hfresh,
    hSuitInFresh, Verdict.mkViol]

/-- 6098 TBK m. 72/1 c. 2: suc olusturan haksiz fiilin dogrudan faili bakimindan (durma ve kesilme
    yokken) daha uzun ceza zamanasimi TUM OKUMALARDA uygulanir; ceza zamanasimi dolmamisken ret
    karari `.viol` olur. -/
theorem tbk_m72_direct_perpetrator_criminal_prescription_all_readings
    (r : PrivateLawReading) (inp : PrescriptionCaseInput)
    (actDate ld : SimpleDate) (cy : Nat)
    (hReg : inp.regime = .tortM72 actDate (some ld) (some cy) true)
    (hCyPos : cy > 0)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hNoToll : inp.preInterruptionTolling = [])
    (hNoInt : inp.interruptionGround = .none)
    (hValidAct : isValidEpochDate actDate = true)
    (hValidLd : isValidEpochDate ld = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hOrd1 : dateLe actDate inp.suitDate = true)
    (hOrd2 : dateLe actDate ld = true)
    (hOrd3 : dateLe ld inp.suitDate = true)
    (hPost : dateLe ⟨2012, 7, 1⟩ actDate = true)
    (hCrimLonger : dateLe (dateMin (addCalendarYears ld 2) (addCalendarYears actDate 10))
      (addCalendarYears actDate cy) = true)
    (hWithinCrim : dateLe inp.suitDate (nextBusinessDay (addCalendarYears actDate cy)) = true) :
    (evalPrescriptionCourtActionM161 r inp).status = .viol := by
  have hmax : dateMax (dateMin (addCalendarYears ld 2) (addCalendarYears actDate 10))
      (addCalendarYears actDate cy) = addCalendarYears actDate cy := by
    simp [dateMax, hCrimLonger]
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, prescriptionTransitionDate, hPost, computeInitialPrescriptionBounds,
    applyTollingPeriodsM153, applyTollingBeforeStart, checkPrescriptionInterval,
    checkRawPrescriptionExpiry, hReg, hCyPos, hAct, hDef, hNoToll, hNoInt, hValidAct, hValidLd,
    hValidSuit, hOrd1, hOrd2, hOrd3, hmax, hWithinCrim, Verdict.mkViol]

/-- 6098 TBK m. 162: muteselsil borcluluk acik kabul bildirimi veya kanun hukmu varsa dogar (`.sat`);
    her ikisi de yoksa dogmaz (`.viol`). -/
theorem tbk_m162_joint_liability_creation_rules (inp : JointLiabilityCreationInputM162) :
    ((inp.expressDeclarationByDebtors = .yes ∨ inp.statutoryProvisionExists = .yes) →
      (evalJointLiabilityCreationM162 inp).status = .sat) ∧
    ((inp.expressDeclarationByDebtors = .no ∧ inp.statutoryProvisionExists = .no) →
      (evalJointLiabilityCreationM162 inp).status = .viol) := by
  constructor
  · intro h
    rcases h with h1 | h2
    · simp [evalJointLiabilityCreationM162, h1, Verdict.mkSat]
    · cases hExp : inp.expressDeclarationByDebtors <;>
        simp [evalJointLiabilityCreationM162, hExp, h2, Verdict.mkSat]
  · intro ⟨h1, h2⟩
    simp [evalJointLiabilityCreationM162, h1, h2, Verdict.mkViol]

/-- 6098 TBK m. 164 & m. 166 tutarlilik teoremi: TUM okumalarda ve TUM savunma turlerinde,
    bir savunmanin diger muteselsil borcluyu kendisi ileri surmeden korumasi (`.sat`) ile
    o savunmayi ihmal eden borclunun m. 164/2 kapsaminda sorumlu olmasi (`.viol`) birebir esdegerdir. -/
theorem tbk_m164_shield_and_omission_liability_agree (r : PrivateLawReading)
    (defense : JointDebtorDefenseKind) :
    ((evalJointDebtorCoShieldM164 r defense false).status = .sat) ↔
    ((evalJointDebtorOmittedDefenseLiabilityM164_2 r defense true).status = .viol) := by
  cases defense with
  | commonFullPaymentOrNullityM164_2 =>
      simp [evalJointDebtorCoShieldM164, evalJointDebtorOmittedDefenseLiabilityM164_2,
        isCommonJointDebtorDefenseM164, Verdict.mkSat, Verdict.mkViol]
  | setOffByCoDebtorM166_1 =>
      simp [evalJointDebtorCoShieldM164, evalJointDebtorOmittedDefenseLiabilityM164_2,
        isCommonJointDebtorDefenseM164, Verdict.mkSat, Verdict.mkViol]
  | releaseByCreditorM166_3 scope =>
      cases scope <;>
        simp [evalJointDebtorCoShieldM164, evalJointDebtorOmittedDefenseLiabilityM164_2,
          isCommonJointDebtorDefenseM164, Verdict.mkSat, Verdict.mkViol]
  | strictlyPersonalDefenseM164_1 =>
      simp [evalJointDebtorCoShieldM164, evalJointDebtorOmittedDefenseLiabilityM164_2,
        isCommonJointDebtorDefenseM164, Verdict.mkSat, Verdict.mkViol]
  | prescriptionDefenseByCoDebtor =>
      cases hCom : r.jointDebtorPrescriptionIsCommonDefense <;>
        simp [evalJointDebtorCoShieldM164, evalJointDebtorOmittedDefenseLiabilityM164_2,
          isCommonJointDebtorDefenseM164, hCom, Verdict.mkSat, Verdict.mkViol]

/-- 6098 TBK m. 164/2 & m. 166/1: tam ifa, kesin hukumsuzluk ve m. 166/1 takas TUM OKUMALARDA
    diger muteselsil borclulari da korur (`.sat`). -/
theorem tbk_m164_m166_common_extinguishment_shields_all_readings
    (r : PrivateLawReading) (coRaised : Bool) :
    (evalJointDebtorCoShieldM164 r .commonFullPaymentOrNullityM164_2 coRaised).status = .sat ∧
    (evalJointDebtorCoShieldM164 r .setOffByCoDebtorM166_1 coRaised).status = .sat ∧
    (evalJointDebtorCoShieldM164 r (.releaseByCreditorM166_3 .proRataInternalShareRelease) coRaised).status = .sat :=
  ⟨rfl, rfl, rfl⟩

/-- 6098 TBK m. 164/1: yalniz bir borcluya ozgu kisisel def'i TUM OKUMALARDA diger muteselsil
    borcluyu korumaz (`.viol`). -/
theorem tbk_m164_1_strictly_personal_never_shields_all_readings
    (r : PrivateLawReading) (coRaised : Bool) :
    (evalJointDebtorCoShieldM164 r .strictlyPersonalDefenseM164_1 coRaised).status = .viol ∧
    "tbk6098_m164_1_personal_defense_does_not_shield_codebtor" ∈
      (evalJointDebtorCoShieldM164 r .strictlyPersonalDefenseM164_1 coRaised).violations := by
  simp [evalJointDebtorCoShieldM164, isCommonJointDebtorDefenseM164, Verdict.mkViol]

/-- Zamanasimi degerlendirmesinde gecersiz dava tarihi asla `.sat` ret karari uretmez (`.undet`). -/
theorem tbk_prescription_invalid_suit_date_undet (r : PrivateLawReading)
    (inp : PrescriptionCaseInput)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hBadSuit : isValidEpochDate inp.suitDate = false) :
    (evalPrescriptionCourtActionM161 r inp).status = .undet := by
  simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, hAct, hDef, hBadSuit,
    Verdict.mkUndet, halfDayEveOpenCode]

/-- Genellestirilmis 2020-2035 takvim kapsami korumasi (kesilmesiz ve kesilmeli tum durumlar, m3):
    herhangi bir zamanasimi rejimi, durma listesi ve kesilme halinde, ilgili ust ham bitis tarihi
    (ilk donem `maxRaw` ve kesilme sonrasi `freshRaw`) 2020-2035 Diyanet takvimi kapsami disindaysa
    mahkemenin zamanasimindan ret karari ASLA sahte `.sat` olmaz. -/
theorem tbk_prescription_out_of_coverage_never_sat_dismissal (r : PrivateLawReading)
    (inp : PrescriptionCaseInput) (start minRaw maxRaw : SimpleDate)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hBounds : computeInitialPrescriptionBounds r inp = .ok (start, minRaw, maxRaw))
    (hOutInit : nextBusinessDayCalendarStatus maxRaw = .outOfReligiousCalendarRange)
    (hOutPost : ∀ fs freshRaw,
      applyTollingPeriodsM153 fs
        (freshPrescriptionYearsM156 r inp.regime inp.acknowledgedByDeedOrJudgment)
        inp.postInterruptionTolling = .ok freshRaw →
      nextBusinessDayCalendarStatus freshRaw = .outOfReligiousCalendarRange) :
    (evalPrescriptionCourtActionM161 r inp).status ≠ .sat := by
  have hIntervalNotExpiredVerified : ∀ target,
      checkPrescriptionInterval target minRaw maxRaw ≠ .expiredVerified := by
    intro target
    unfold checkPrescriptionInterval checkRawPrescriptionExpiry
    by_cases heq : (minRaw == maxRaw) = true
    · have hmeq : minRaw = maxRaw := by simpa using heq
      subst hmeq
      cases dateLe target (nextBusinessDay minRaw) <;>
        cases dateLe target (latestReadingBusinessDay minRaw) <;> simp [hOutInit]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      cases dateLe target (nextBusinessDay minRaw) <;>
        cases dateLe target (nextBusinessDay maxRaw) <;>
        cases dateLe target (latestReadingBusinessDay maxRaw) <;> simp [hOutInit]
  have hPostBranch : ∀ (g : InterruptionGroundM154) (fs : SimpleDate),
      (if dateLt inp.suitDate fs then PrescriptionExpiryStatus.notExpired
       else
         match applyTollingPeriodsM153 fs
           (freshPrescriptionYearsM156 r inp.regime inp.acknowledgedByDeedOrJudgment)
           inp.postInterruptionTolling with
         | .error code => .undetermined code
         | .ok freshRaw => guardUnknownProceduralAct g inp.lastProceduralActDate
             (checkRawPrescriptionExpiry inp.suitDate freshRaw)) ≠ .expiredVerified := by
    intro g fs
    cases dateLt inp.suitDate fs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpost : applyTollingPeriodsM153 fs
        (freshPrescriptionYearsM156 r inp.regime inp.acknowledgedByDeedOrJudgment)
        inp.postInterruptionTolling with
      | error code => simp
      | ok freshRaw =>
          have hOutFresh := hOutPost fs freshRaw hpost
          apply guardUnknownProceduralAct_ne_expired
          unfold checkRawPrescriptionExpiry
          by_cases hle : dateLe inp.suitDate (nextBusinessDay freshRaw) = true <;>
            by_cases hle' : dateLe inp.suitDate (latestReadingBusinessDay freshRaw) = true <;>
            simp [hle, hle', hOutFresh]
    · simp
  have hNotExp : computePrescriptionExpiry r inp ≠ .expiredVerified := by
    unfold computePrescriptionExpiry
    by_cases htr : (!dateLe ⟨2012, 7, 1⟩ (prescriptionTransitionDate inp)) = true
    · simp [hValidSuit, htr]
    simp only [hValidSuit, hBounds, htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases inp.interruptionGround with
    | none =>
        exact hIntervalNotExpiredVerified inp.suitDate
    | debtorAcknowledgmentOrPartialPayment =>
        cases inp.interruptionDate with
        | none => simp
        | some idate =>
            by_cases hvid : isValidEpochDate idate = true
            · by_cases hord : (dateLe start idate && dateLe idate inp.suitDate) = true
              · simp only [hvid, hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hci : checkPrescriptionInterval idate minRaw maxRaw with
                | expiredVerified => exact absurd hci (hIntervalNotExpiredVerified idate)
                | undetermined code => simp
                | notExpired => exact hPostBranch _ idate
              · simp [hvid, hord]
            · simp [hvid]
    | creditorSuitOrArbitration | creditorEnforcementTracking _ =>
        cases inp.interruptionDate with
        | none => simp
        | some idate =>
            by_cases hvid : isValidEpochDate idate = true
            · by_cases hord : (dateLe start idate && dateLe idate inp.suitDate) = true
              · simp only [hvid, hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hci : checkPrescriptionInterval idate minRaw maxRaw with
                | expiredVerified => exact absurd hci (hIntervalNotExpiredVerified idate)
                | undetermined code => simp
                | notExpired =>
                    cases hAct' : inp.lastProceduralActDate with
                    | none =>
                        simp only
                        have h := hPostBranch .creditorSuitOrArbitration idate
                        have h' := hPostBranch (.creditorEnforcementTracking true) idate
                        have h'' := hPostBranch (.creditorEnforcementTracking false) idate
                        rw [hAct'] at h h' h''
                        first | exact h | exact h' | exact h''
                    | some adate =>
                        by_cases hva : isValidEpochDate adate = true
                        · by_cases horda : dateLe idate adate = true
                          · simp only [hva, horda, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            have h := hPostBranch .creditorSuitOrArbitration adate
                            have h' := hPostBranch (.creditorEnforcementTracking true) adate
                            have h'' := hPostBranch (.creditorEnforcementTracking false) adate
                            rw [hAct'] at h h' h''
                            first | exact h | exact h' | exact h''
                          · simp [hva, horda]
                        · simp [hva]
              · simp [hvid, hord]
            · simp [hvid]
    | bankruptcyEstateFiling reassertOpt =>
        cases inp.interruptionDate with
        | none => simp
        | some idate =>
            by_cases hvid : isValidEpochDate idate = true
            · by_cases hord : (dateLe start idate && dateLe idate inp.suitDate) = true
              · simp only [hvid, hord, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hci : checkPrescriptionInterval idate minRaw maxRaw with
                | expiredVerified => exact absurd hci (hIntervalNotExpiredVerified idate)
                | undetermined code => simp
                | notExpired =>
                    cases reassertOpt with
                    | none => simp
                    | some rdate =>
                        by_cases hvr : isValidEpochDate rdate = true
                        · by_cases hordr : dateLe idate rdate = true
                          · simp only [hvr, hordr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            exact hPostBranch _ rdate
                          · simp [hvr, hordr]
                        · simp [hvr]
              · simp [hvid, hord]
            · simp [hvid]
  unfold evalPrescriptionCourtActionM161
  simp only [hAct, hDef, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hce : computePrescriptionExpiry r inp with
  | expiredVerified => exact absurd hce hNotExp
  | notExpired => simp [Verdict.mkViol]
  | undetermined code =>
      by_cases hc : (code == halfDayEveOpenCode) = true <;>
        simp [hc, Verdict.mkHalfDayEveUndet, Verdict.mkUndet]

/-- Kesilmeli 2020-2035 kapsam disi korumasi (m3): kesilme sonrasinda isleyen yeni surenin
    ham bitisi 2020-2035 Diyanet takvimi kapsami disindaysa ve dava tarihi bu bitisi asmissa
    zamanasimindan ret karari kesinlikle `.undet` olur (sahte `.sat` uretmez). -/
theorem tbk_prescription_interrupted_out_of_coverage_undet (r : PrivateLawReading)
    (inp : PrescriptionCaseInput) (start minRaw maxRaw idate freshRaw : SimpleDate)
    (hAct : inp.courtAction = .dismissOnPrescription)
    (hDef : inp.debtorRaisedDefense = true)
    (hValidSuit : isValidEpochDate inp.suitDate = true)
    (hBounds : computeInitialPrescriptionBounds r inp = .ok (start, minRaw, maxRaw))
    (hInt : inp.interruptionGround = .debtorAcknowledgmentOrPartialPayment)
    (hIntDate : inp.interruptionDate = some idate)
    (hValidInt : isValidEpochDate idate = true)
    (hOrd : dateLe start idate = true ∧ dateLe idate inp.suitDate = true)
    (hIntNotExp : checkPrescriptionInterval idate minRaw maxRaw = .notExpired)
    (hPost : applyTollingPeriodsM153 idate
      (freshPrescriptionYearsM156 r inp.regime inp.acknowledgedByDeedOrJudgment)
      inp.postInterruptionTolling = .ok freshRaw)
    (hPastFresh : dateLe inp.suitDate (nextBusinessDay freshRaw) = false)
    (hOutFresh : nextBusinessDayCalendarStatus freshRaw = .outOfReligiousCalendarRange) :
    (evalPrescriptionCourtActionM161 r inp).status = .undet := by
  have hNotLt : dateLt inp.suitDate idate = false := by
    unfold dateLt
    have hle : toEpochDay idate ≤ toEpochDay inp.suitDate := by simpa [dateLe] using hOrd.2
    have hnot : ¬ (toEpochDay inp.suitDate < toEpochDay idate) := Nat.not_lt.mpr hle
    simp [hnot]
  by_cases htr : (!dateLe ⟨2012, 7, 1⟩ (prescriptionTransitionDate inp)) = true
  · simp [evalPrescriptionCourtActionM161, computePrescriptionExpiry, hAct, hDef, hValidSuit, htr,
      Verdict.mkUndet, halfDayEveOpenCode]
  cases hEve : dateLe inp.suitDate (latestReadingBusinessDay freshRaw) <;>
    simp [hEve, halfDayEveOpenCode, Verdict.mkHalfDayEveUndet, evalPrescriptionCourtActionM161, computePrescriptionExpiry, checkRawPrescriptionExpiry,
      guardUnknownProceduralAct, htr,
      hAct, hDef, hValidSuit, hBounds, hInt, hIntDate, hValidInt, hOrd.1, hOrd.2, hIntNotExp,
      hNotLt, hPost, hPastFresh, hOutFresh, Verdict.mkUndet]

/-! #### Grup E: Fikir ve Sanat Eserleri Koruma Suresi ve Istisnalar (5846 FSEK m. 26, 27, 31, 35, 38) -/

/-- 5846 FSEK m. 31 evrensel serbestisi: resmen yayimlanan kanun, CBK, yonetmelik, teblig,
    genelge ve yargi kararlarinin cogaltilmasi, yayilmasi, islenmesi veya kullanilmasi
    TUM OKUMALARDA kesinlikle serbesttir (`.sat`). -/
theorem fsek_m31_official_texts_categorically_free_all_readings
    (r : PrivateLawReading) (kind : OfficialTextKindM31) (action : CopyrightUseAction) :
    (evalCopyrightUse r (.officialTextM31 kind true action)).status = .sat := rfl

/-- 5846 FSEK m. 31: resmen yayimlanmamis/ilan edilmemis taslak veya gizli metin m. 31
    kapsaminda serbest sayilmaz (`.viol`). -/
theorem fsek_m31_unpublished_text_not_free
    (r : PrivateLawReading) (kind : OfficialTextKindM31) (action : CopyrightUseAction) :
    (evalCopyrightUse r (.officialTextM31 kind false action)).status = .viol ∧
    "fsek5846_m31_not_officially_published" ∈
      (evalCopyrightUse r (.officialTextM31 kind false action)).violations := by
  simp [evalCopyrightUse, evalOfficialLegislationUseM31, Verdict.mkViol]

/-- 5846 FSEK m. 26 & m. 27: bilinen 70 takvim yili koruma suresi icinde (31 Aralik dahil) izinsiz
    kullanim `.viol "fsek5846_m27_copyright_term_active"` olur. -/
theorem fsek_m27_protected_within_70_calendar_years (kind : CopyrightDurationKind)
    (useDate : SimpleDate) (expYear : Nat)
    (hValid : isValidCopyrightDurationInput kind useDate = true)
    (hExp : copyrightExpiryYearM27 kind = some expYear)
    (hPublic : ∀ dy py, kind = .posthumousPublication dy py → py ≤ useDate.year)
    (hWithin : useDate.year ≤ expYear) :
    (evalUnlicensedUseDurationM27 kind useDate).status = .viol ∧
    "fsek5846_m27_copyright_term_active" ∈ (evalUnlicensedUseDurationM27 kind useDate).violations := by
  have hDateValid : isValidSimpleDate useDate = true := by
    unfold isValidCopyrightDurationInput at hValid
    simp only [Bool.and_eq_true] at hValid
    exact hValid.1
  have hnotgt : ¬ (useDate.year > expYear) := Nat.not_lt.mpr hWithin
  have hNotLive : kind ≠ .livingAuthor := by
    intro h; subst h; simp [copyrightExpiryYearM27] at hExp
  have hPub : notYetPublicM26_3 kind useDate = false := by
    unfold notYetPublicM26_3
    split
    · rename_i dy py
      have := hPublic dy py rfl
      simpa using this
    · rfl
  simp [evalUnlicensedUseDurationM27, hDateValid, hValid, hNotLive, hPub, hExp, hnotgt, Verdict.mkViol]

/-- 5846 FSEK m. 26 & m. 27: bilinen 70. takvim yili gectikten sonra (ertesi yilin 1 Ocagindan
    itibaren) eser kamu malina gecer ve izinsiz kullanim `.sat` olur. -/
theorem fsek_m27_public_domain_after_70_calendar_years (kind : CopyrightDurationKind)
    (useDate : SimpleDate) (expYear : Nat)
    (hValid : isValidCopyrightDurationInput kind useDate = true)
    (hExp : copyrightExpiryYearM27 kind = some expYear)
    (hPublic : ∀ dy py, kind = .posthumousPublication dy py → py ≤ useDate.year)
    (hAfter : useDate.year > expYear) :
    (evalUnlicensedUseDurationM27 kind useDate).status = .sat := by
  have hDateValid : isValidSimpleDate useDate = true := by
    unfold isValidCopyrightDurationInput at hValid
    simp only [Bool.and_eq_true] at hValid
    exact hValid.1
  have hNotLive : kind ≠ .livingAuthor := by
    intro h; subst h; simp [copyrightExpiryYearM27] at hExp
  have hPub : notYetPublicM26_3 kind useDate = false := by
    unfold notYetPublicM26_3
    split
    · rename_i dy py
      have := hPublic dy py rfl
      simpa using this
    · rfl
  simp [evalUnlicensedUseDurationM27, hDateValid, hValid, hNotLive, hPub, hExp, hAfter, Verdict.mkSat]

/-- 5846 FSEK m. 27/2: eser sahibinin olumunden sonra alenilesen eserlerde 70 yil alenilesme
    yilindan degil, olum yilindan baslar. -/
theorem fsek_m27_posthumous_runs_from_death_not_publication (dy py1 py2 : Nat) :
    copyrightExpiryYearM27 (.posthumousPublication dy py1) = some (dy + 70) ∧
    copyrightExpiryYearM27 (.posthumousPublication dy py1) =
      copyrightExpiryYearM27 (.posthumousPublication dy py2) := ⟨rfl, rfl⟩

/-- 5846 FSEK m. 27/3 vs. m. 27/4 ayrimi: adsiz/mustear eserde eser sahibi sure dolmadan adini
    aciklarsa genel kural (olum yili + 70) devreye girer; ilk eser sahibi tuzel kisi ise her halde
    alenilesme yili + 70 uygulanir. -/
theorem fsek_m27_3_anonymous_revealed_vs_m27_4_legal_entity :
    -- 1950 yayimli adsiz eser: ad aciklanmazsa 2020 sonu -> 2021-01-01 kamu mali (`.sat`)
    (evalUnlicensedUseDurationM27 (.anonymousOrPseudonymousWork 1950 false none) ⟨2021, 1, 1⟩).status = .sat ∧
    -- Eser sahibi sure dolmadan adini aciklarsa (olum 1980) -> 2050 sonuna kadar koruma (`.viol`)
    (evalUnlicensedUseDurationM27 (.anonymousOrPseudonymousWork 1950 true (some 1980)) ⟨2021, 1, 1⟩).status = .viol ∧
    -- Ad aciklanmis ama olum yili eksik/hayatta -> `.undet`
    (evalUnlicensedUseDurationM27 (.anonymousOrPseudonymousWork 1950 true none) ⟨2021, 1, 1⟩).status = .undet ∧
    -- Ilk eser sahibi tuzel kisi (m. 27/4): 1950 + 70 = 2020 -> 2021-01-01 `.sat`
    (evalUnlicensedUseDurationM27 (.legalEntityFirstOwner 1950) ⟨2021, 1, 1⟩).status = .sat := by
  decide

/-- 5846 FSEK m. 27: gecersiz kullanim tarihi veya olumden once yayim tutarsizligi `.undet` olur. -/
theorem fsek_m27_invalid_date_or_posthumous_chronology_undet (dy py : Nat) (useDate : SimpleDate)
    (hBad : isValidSimpleDate useDate = false ∨ py < dy) :
    (evalUnlicensedUseDurationM27 (.posthumousPublication dy py) useDate).status = .undet := by
  unfold evalUnlicensedUseDurationM27
  rcases hBad with hdate | hlt
  · simp [hdate, Verdict.mkUndet]
  · have hnotle : ¬ (dy ≤ py) := Nat.not_le.mpr hlt
    by_cases hvalidDate : isValidSimpleDate useDate = true
    · simp [hvalidDate, isValidCopyrightDurationInput, hnotle, Verdict.mkUndet]
    · simp [hvalidDate, Verdict.mkUndet]

/-- 5846 FSEK m. 35: henuz alenilesmemis bir eserden iktibas yapilamaz (`.viol`). -/
theorem fsek_m35_unpublished_work_quotation_viol (inp : QuotationInputM35)
    (hUnpub : inp.workPublicized = .no) :
    (evalQuotationM35 inp).status = .viol ∧
    "fsek5846_m35_unpublished_work" ∈ (evalQuotationM35 inp).violations := by
  unfold evalQuotationM35
  apply andAll_viol_of_mem_no_conf
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hUnpub, Verdict.mkViol]
    · cases inp.quotationKind
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · cases inp.withinThemeMotifPassageOrIdea <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.forClarifyingContentM35_3 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.inScientificLectureOrConferenceM35_4 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · cases inp.shownByProjectionOrSimilarToClarify <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.clearlyMarkedAsQuotation <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · (repeat' split) <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.workAndAuthorAttributed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · split
      · simp [Verdict.mkSat]
      · cases inp.sourceLocationCited <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · refine ⟨Verdict.mkViol "fsek5846_m35_unpublished_work", ?_, rfl, by simp [Verdict.mkViol]⟩
    simp [hUnpub]

/-- 5846 FSEK m. 35/son c. 1: iktibas belli olacak sekilde yapilmamissa (`clearlyMarkedAsQuotation = .no`)
    her dort iktibas turunde de hukuka aykiridir (`.viol`). -/
theorem fsek_m35_unmarked_quotation_viol (inp : QuotationInputM35)
    (hNotMarked : inp.clearlyMarkedAsQuotation = .no) :
    (evalQuotationM35 inp).status = .viol ∧
    "fsek5846_m35_not_clearly_marked_as_quotation" ∈ (evalQuotationM35 inp).violations := by
  unfold evalQuotationM35
  apply andAll_viol_of_mem_no_conf
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases inp.workPublicized <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.quotationKind
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · cases inp.withinThemeMotifPassageOrIdea <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.forClarifyingContentM35_3 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.inScientificLectureOrConferenceM35_4 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · cases inp.shownByProjectionOrSimilarToClarify <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · simp [hNotMarked, Verdict.mkViol]
    · (repeat' split) <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.workAndAuthorAttributed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · split
      · simp [Verdict.mkSat]
      · cases inp.sourceLocationCited <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · refine ⟨Verdict.mkViol "fsek5846_m35_not_clearly_marked_as_quotation", ?_, rfl, by simp [Verdict.mkViol]⟩
    simp [hNotMarked]

/-- 5846 FSEK m. 35 acik doku korunumu: ture ozgu ve diger tum kosullar tamamken maksadin hakli
    gosterecegi nispet `.unknown` iken sonuc `.undet` korunur. -/
theorem fsek_m35_unknown_proportionality_stays_undet (inp : QuotationInputM35)
    (hPub : inp.workPublicized = .yes)
    (hKindOk : match inp.quotationKind with
               | .m35_1_literaryOrScientific => inp.independentTargetWork = .yes
               | .m35_2_musicalMotifs =>
                   inp.independentTargetWork = .yes ∧ inp.withinThemeMotifPassageOrIdea = .yes
               | .m35_3_fineArtsInScientificWork => inp.forClarifyingContentM35_3 = .yes
               | .m35_4_fineArtsInLecture =>
                   inp.inScientificLectureOrConferenceM35_4 = .yes ∧
                   inp.shownByProjectionOrSimilarToClarify = .yes)
    (hMarked : inp.clearlyMarkedAsQuotation = .yes)
    (hAttr : inp.workAndAuthorAttributed = .yes)
    (hLoc : (inp.isScientificWork = false ∧ inp.quotationKind ≠ .m35_3_fineArtsInScientificWork) ∨
            inp.sourceLocationCited = .yes)
    (hProp : inp.proportionalToPurpose = .unknown)
    (hRead : inp.proportionalityBeyondM35_3 = none) :
    (evalQuotationM35 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "fsek5846_m35_maksadin_hakli_gosterecegi_nispet") ∈
      (evalQuotationM35 inp).uncertain := by
  unfold evalQuotationM35
  cases hk : inp.quotationKind <;> rw [hk] at hKindOk hLoc
  · rcases hLoc with ⟨hNonSci, _⟩ | hCited
    · simp [hPub, hKindOk, hMarked, hAttr, hNonSci, hProp, hRead,
        Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · cases inp.isScientificWork <;>
        simp [hPub, hKindOk, hMarked, hAttr, hCited, hProp, hRead,
          Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · rcases hKindOk with ⟨hInd, hMotif⟩
    rcases hLoc with ⟨hNonSci, _⟩ | hCited
    · simp [hPub, hInd, hMotif, hMarked, hAttr, hNonSci, hProp, hRead,
        Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · cases inp.isScientificWork <;>
        simp [hPub, hInd, hMotif, hMarked, hAttr, hCited, hProp, hRead,
          Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · rcases hLoc with ⟨_, hNot3⟩ | hCited
    · exact absurd rfl hNot3
    · simp [hPub, hKindOk, hMarked, hAttr, hCited, hProp,
        Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · rcases hKindOk with ⟨hLec, hProj⟩
    rcases hLoc with ⟨hNonSci, _⟩ | hCited
    · simp [hPub, hLec, hProj, hMarked, hAttr, hNonSci, hProp, hRead,
        Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · cases inp.isScientificWork <;>
        simp [hPub, hLec, hProj, hMarked, hAttr, hCited, hProp, hRead,
          Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 5846 FSEK m. 35/3 & m. 35/son: bilim eserlerinde (ve dogasi geregi m. 35/3 kapsaminda)
    alintinin alindigi yer gosterilmemisse iktibas hukuka aykiridir (`.viol`). -/
theorem fsek_m35_scientific_work_requires_source_location (inp : QuotationInputM35)
    (hSci : inp.isScientificWork = true ∨ inp.quotationKind = .m35_3_fineArtsInScientificWork)
    (hNoLoc : inp.sourceLocationCited = .no) :
    (evalQuotationM35 inp).status = .viol ∧
    "fsek5846_m35_missing_scientific_source_location" ∈ (evalQuotationM35 inp).violations := by
  have hNeeds : (inp.isScientificWork || inp.quotationKind == .m35_3_fineArtsInScientificWork) = true := by
    rcases hSci with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold evalQuotationM35
  apply andAll_viol_of_mem_no_conf
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases inp.workPublicized <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.quotationKind
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.independentTargetWork <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · cases inp.withinThemeMotifPassageOrIdea <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.forClarifyingContentM35_3 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.inScientificLectureOrConferenceM35_4 <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.quotationKind
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
      · cases inp.shownByProjectionOrSimilarToClarify <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.clearlyMarkedAsQuotation <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · (repeat' split) <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases inp.workAndAuthorAttributed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · simp [hNeeds, hNoLoc, Verdict.mkViol]
  · refine ⟨Verdict.mkViol "fsek5846_m35_missing_scientific_source_location", ?_, rfl, by simp [Verdict.mkViol]⟩
    simp [hNeeds, hNoLoc]

/-- M3 regresyonu: 5846 FSEK m. 35/1-1..4 dort iktibas turunun kendine ozgu kosullari:
    - `m. 35/1-2`: tema/motif/pasaj/fikir siniri asildiginda `.viol`.
    - `m. 35/1-3`: `independentTargetWork = .no` olsa dahi mutlak engel sayilmaz; ancak
      icerigi aydinlatma amaci (`forClarifyingContentM35_3`) ayri denetlenir (`.no` -> `.viol`,
      `.unknown` -> `.undet`).
    - `m. 35/1-4`: ilmi ders/konferans niteligi ve projeksiyon/benzeri gosterim ayri denetlenir. -/
theorem fsek_m35_four_quotation_kinds_distinct_conditions :
    let m2Ok : QuotationInputM35 :=
      { quotationKind := .m35_2_musicalMotifs
        workPublicized := .yes
        independentTargetWork := .yes
        withinThemeMotifPassageOrIdea := .yes
        clearlyMarkedAsQuotation := .yes
        proportionalToPurpose := .yes
        workAndAuthorAttributed := .yes }
    let m3OkWithoutIndep : QuotationInputM35 :=
      { quotationKind := .m35_3_fineArtsInScientificWork
        workPublicized := .yes
        independentTargetWork := .no
        forClarifyingContentM35_3 := .yes
        clearlyMarkedAsQuotation := .yes
        proportionalToPurpose := .yes
        workAndAuthorAttributed := .yes
        isScientificWork := true
        sourceLocationCited := .yes }
    let m4Ok : QuotationInputM35 :=
      { quotationKind := .m35_4_fineArtsInLecture
        workPublicized := .yes
        inScientificLectureOrConferenceM35_4 := .yes
        shownByProjectionOrSimilarToClarify := .yes
        clearlyMarkedAsQuotation := .yes
        proportionalToPurpose := .yes
        workAndAuthorAttributed := .yes }
    (evalQuotationM35 m2Ok).status = .sat ∧
    (evalQuotationM35 { m2Ok with withinThemeMotifPassageOrIdea := .no }).status = .viol ∧
    (evalQuotationM35 m3OkWithoutIndep).status = .sat ∧
    (evalQuotationM35 { m3OkWithoutIndep with forClarifyingContentM35_3 := .no }).status = .viol ∧
    (evalQuotationM35 { m3OkWithoutIndep with forClarifyingContentM35_3 := .unknown }).status = .undet ∧
    (evalQuotationM35 m4Ok).status = .sat ∧
    (evalQuotationM35 { m4Ok with inScientificLectureOrConferenceM35_4 := .no }).status = .viol ∧
    (evalQuotationM35 { m4Ok with shownByProjectionOrSimilarToClarify := .no }).status = .viol := by
  decide

/-- 5846 FSEK m. 38/1: kar amaci guden cogaltma tum okumalarda sahsen kullanim istisnasi
    disindadir (`.viol`). -/
theorem fsek_m38_profit_driven_personal_use_viol (r : PrivateLawReading) (inp : PersonalUseInputM38)
    (hProfit : inp.isProfitDriven = true) :
    (evalPersonalUseM38 r inp).status = .viol ∧
    "fsek5846_m38_1_profit_driven_excluded" ∈ (evalPersonalUseM38 r inp).violations := by
  unfold evalPersonalUseM38
  simp only [hProfit, ↓reduceIte]
  cases (inp.reproducedByThirdParty && !r.fsekM38ThirdPartyPersonalCopyAllowed) <;>
    cases inp.normalExploitationHarm <;> cases inp.legitimateInterestHarm <;>
    simp [Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- 5846 FSEK m. 38/1 (`4110/14` degisikligi): mimarlik eserlerine yonelik kategorik yasak
    yoktur; kar amacsiz sahsen kullanim uc adim testi (`normalExploitationHarm`,
    `legitimateInterestHarm`) uzerinden degerlendirilir (`.no`/`.no` -> `.sat`, `.yes` -> `.viol`). -/
theorem fsek_m38_1_architectural_work_governed_by_three_step_test (r : PrivateLawReading) :
    let archOk : PersonalUseInputM38 :=
      { isProfitDriven := false
        isArchitecturalWork := true
        reproducedByThirdParty := false
        normalExploitationHarm := .no
        legitimateInterestHarm := .no }
    (evalPersonalUseM38 r archOk).status = .sat ∧
    (evalPersonalUseM38 r { archOk with normalExploitationHarm := .yes }).status = .viol ∧
    (evalPersonalUseM38 r { archOk with normalExploitationHarm := .unknown }).status = .undet := by
  simp [evalPersonalUseM38, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol,
    Verdict.mkUndet, statusAnd]

/-- 5846 FSEK m. 38/1 uc adim testi acik doku korunumu: kar amacsiz bireysel cogaltmada
    normal yararlanma veya mesru menfaat zarari `.unknown` kaldiginda (digeri `.yes` degilse)
    sonuc `.undet` korunur. -/
theorem fsek_m38_unknown_three_step_test_stays_undet (r : PrivateLawReading) (inp : PersonalUseInputM38)
    (hNoProfit : inp.isProfitDriven = false)
    (hNoThird : inp.reproducedByThirdParty = false)
    (hNoHarm1 : inp.normalExploitationHarm ≠ .yes)
    (hNoHarm2 : inp.legitimateInterestHarm ≠ .yes)
    (hSomeUnk : inp.normalExploitationHarm = .unknown ∨ inp.legitimateInterestHarm = .unknown) :
    (evalPersonalUseM38 r inp).status = .undet := by
  unfold evalPersonalUseM38
  simp only [hNoProfit, hNoThird, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases hSomeUnk with h1 | h2
  · cases h2' : inp.legitimateInterestHarm
    · exact absurd h2' hNoHarm2
    · simp [h1, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · simp [h1, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · cases h1' : inp.normalExploitationHarm
    · exact absurd h1' hNoHarm1
    · simp [h2, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
    · simp [h2, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- 5846 FSEK m. 38/3 vs. m. 38/4-5 yazilim haklari ayrimi ve sozlesmesel yasak sinirlari (M2):
    - `m. 38/3` yedek kural oldugundan sozlesmeyle yasaklanabilir (`evalSoftwareRightM38` -> `.viol`,
      `evalSoftwareProhibitionClauseM38` -> `.sat`).
    - `m. 38/4` (yukleme/calistirma/hata duzeltme ve gerekli TEK yedekleme kopyasi) sozlesme
      yasagina ragmen gecerlidir (`.sat`); `m. 38/5` bakimindan yasagin etkisi okumaya baglidir, bunlari yasaklayan sozlesme kaydi YALNIZ kanuni sinirlar icinde
      gecersizdir (`.viol`).
    - 2 yedek kopya, gereksiz tek yedek kopya veya yetkili fiil disindaki incelemeyi yasaklayan
      sozlesme kaydi m. 38 gerekcesiyle gecersiz sayilmaz (`.sat`).
    - `isLawfulAcquirer` (`m. 38/3` ve `m. 38/4 c. 1`) ile `hasRightToUseProgram` (`m. 38/4 c. 2`
      ve `m. 38/5`) ayri denetlenir. -/
theorem fsek_m38_3_4_5_software_rights_separation (prohibitedByContract : Bool) :
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := true,
      rightInvoked := .defaultIntendedUseReproductionOrAdaptationM38_3 true,
      contractPurportsToProhibit := true
    }).status = .viol ∧
    (evalSoftwareProhibitionClauseM38
      (.defaultIntendedUseReproductionOrAdaptationM38_3 true) true).status = .sat ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := false,
      rightInvoked := .mandatoryLoadingRunningErrorCorrectionM38_4,
      contractPurportsToProhibit := prohibitedByContract
    }).status = .sat ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := false,
      hasRightToUseProgram := true,
      rightInvoked := .mandatorySingleBackupCopyM38_4 1 true,
      contractPurportsToProhibit := prohibitedByContract
    }).status = .sat ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := false,
      rightInvoked := .mandatorySingleBackupCopyM38_4 1 true,
      contractPurportsToProhibit := false
    }).status = .viol ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := false,
      hasRightToUseProgram := true,
      rightInvoked := .defaultIntendedUseReproductionOrAdaptationM38_3 true,
      contractPurportsToProhibit := false
    }).status = .viol ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := true,
      rightInvoked := .mandatorySingleBackupCopyM38_4 2 true,
      contractPurportsToProhibit := false
    }).status = .viol ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := false,
      hasRightToUseProgram := true,
      rightInvoked := .mandatoryObserveStudyTestM38_5 true true,
      contractPurportsToProhibit := prohibitedByContract
    }).status = (if prohibitedByContract then .undet else .sat) ∧
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := true,
      rightInvoked := .mandatoryObserveStudyTestM38_5 false true,
      contractPurportsToProhibit := false
    }).status = .viol ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatorySingleBackupCopyM38_4 1 true) true).status = .viol ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatorySingleBackupCopyM38_4 2 true) true).status = .sat ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatorySingleBackupCopyM38_4 1 false) true).status = .sat ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatoryObserveStudyTestM38_5 true true) true).status = .undet ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatoryObserveStudyTestM38_5 true true) true (some true)).status = .viol ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatoryObserveStudyTestM38_5 false true) true).status = .sat ∧
    (evalSoftwareProhibitionClauseM38
      (.mandatoryObserveStudyTestM38_5 true false) true).status = .sat := by
  cases prohibitedByContract <;> decide

/-- FSEK ve TKHK duzeltme taniklari. -/
theorem fsek_tkhk_reading_witnesses :
    (evalUnlicensedUseDurationM27 (.posthumousPublication 1940 2030) ⟨2025, 1, 1⟩).status = .undet ∧
    (evalUnlicensedUseDurationM27 .livingAuthor ⟨2025, 1, 1⟩).status = .viol ∧
    (evalQuotationM35 { quotationKind := .m35_4_fineArtsInLecture, inScientificLectureOrConferenceM35_4 := .yes, shownByProjectionOrSimilarToClarify := .yes, clearlyMarkedAsQuotation := .yes, workAndAuthorAttributed := .yes, proportionalToPurpose := .no }).status = .undet ∧
    (evalDistanceDeliveryM48_3 { isGoodsContract := false, orderReceiptDate := ⟨2025, 1, 6⟩, deliveryDate := ⟨2026, 1, 6⟩ }).status = .undet := by
  decide

/-- Zamanasimi duzeltme taniklari: dava devam ederken (son islem bilinmiyorsa) sure dolmus
    sayilmaz (TBK m. 157); 01.07.2012 oncesi fiilde eski kanun (6101 m. 1, 5). -/
theorem tbk_prescription_m157_and_transition_witnesses :
    (evalPrescriptionCourtActionM161 r_mainstream
      { regime := .fiveYearsM147, dueDate := ⟨2019, 1, 7⟩, suitDate := ⟨2026, 3, 2⟩, debtorRaisedDefense := true,
        courtAction := .proceedOnMerits, interruptionGround := .creditorSuitOrArbitration, interruptionDate := some ⟨2020, 3, 2⟩ }).status = .undet ∧
    (evalPrescriptionCourtActionM161 r_mainstream
      { regime := .fiveYearsM147, dueDate := ⟨2019, 1, 7⟩, suitDate := ⟨2026, 3, 2⟩, debtorRaisedDefense := true,
        courtAction := .proceedOnMerits, interruptionGround := .creditorSuitOrArbitration, interruptionDate := some ⟨2020, 3, 2⟩,
        lastProceduralActDate := some ⟨2025, 5, 2⟩ }).status = .sat ∧
    (evalPrescriptionCourtActionM161 r_mainstream
      { regime := .tortM72 ⟨2008, 3, 3⟩ (some ⟨2008, 3, 3⟩) none true, dueDate := ⟨2008, 3, 3⟩, suitDate := ⟨2009, 9, 1⟩,
        debtorRaisedDefense := true, courtAction := .proceedOnMerits }).status = .undet := by
  decide

/-- Yonetmelik m. 15/1-ı ve Gecici m. 1: tescili zorunlu tasit istisnasi 01.01.2026'dan itibaren
    uygulanir; daha once kurulan sozlesmede cayma hakki suresinde kullanilabilir. -/
theorem tkhk_msy_m15_vehicle_exemption_witness :
    let car (year : Nat) : DistanceWithdrawalInput :=
      { exemption := .registrableVehicleOrDrone
        contractDate := ⟨year, 3, 3⟩
        deliveryDate := some ⟨year, 3, 6⟩
        withdrawalDate := ⟨year, 3, 10⟩ }
    (evalDistanceWithdrawalM48_4 (car 2025)).status = .sat ∧
    (evalDistanceWithdrawalM48_4 (car 2026)).status = .viol := by
  decide

/-! #### Grup F: 3 ortogonal doktrin koordinati duyarlilik taniklari ve 8-okuma degismezi -/

/-- Duyarlilik tanigi 1 (`jointDebtorPrescriptionIsCommonDefense`): diger muteselsil borclunun
    ileri surdugu zamanasimi def'inin kendisi def'i ileri surmeyen borcluyu korumasi ve ihmal
    sorumlulugu baskin okumada `.viol`/`.sat`, ortak def'i okumasinda `.sat`/`.viol` olur. -/
theorem sensitivity_jointDebtorPrescriptionIsCommonDefense :
    (evalJointDebtorCoShieldM164 ⟨false, true, false⟩ .prescriptionDefenseByCoDebtor false).status = .viol ∧
    (evalJointDebtorCoShieldM164 ⟨true,  true, false⟩ .prescriptionDefenseByCoDebtor false).status = .sat ∧
    (evalJointDebtorOmittedDefenseLiabilityM164_2 ⟨false, true, false⟩ .prescriptionDefenseByCoDebtor true).status = .sat ∧
    (evalJointDebtorOmittedDefenseLiabilityM164_2 ⟨true,  true, false⟩ .prescriptionDefenseByCoDebtor true).status = .viol := by
  decide

/-- Duyarlilik tanigi 2 (`tortCriminalExtendsToVicariousDebtor`): 8 yillik ceza zamanasimina tabi
    haksiz fiilde 4. yilda dogrudan fail olmayan kusursuz sorumluya karsi zamanasimi reddi
    Yargitay baskin okumasinda `.viol` (ceza zamanasimi surer), siki fail-ozgu okumada `.sat` olur. -/
theorem sensitivity_tortCriminalExtendsToVicariousDebtor :
    (evalPrescriptionCourtActionM161 ⟨false, true,  false⟩
      witnessVicariousTortCriminalPrescription).status = .viol ∧
    (evalPrescriptionCourtActionM161 ⟨false, false, false⟩
      witnessVicariousTortCriminalPrescription).status = .sat := by
  decide

/-- Duyarlilik tanigi 3 (`fsekM38ThirdPartyPersonalCopyAllowed`): uc adim testini gecen kisisel
    kullanimda ucuncu kisiye cogaltma yaptirilmasi siki okumada `.viol`, genis okumada `.sat` olur. -/
theorem sensitivity_fsekM38ThirdPartyPersonalCopyAllowed :
    (evalPersonalUseM38 ⟨false, true, false⟩ witnessThirdPartyPersonalCopyM38).status = .viol ∧
    (evalPersonalUseM38 ⟨false, true, true⟩  witnessThirdPartyPersonalCopyM38).status = .sat := by
  decide

/-- 8 okumanin tamaminda evrensel degismez:
    - 6502 TKHK m. 48/4 eksik bilgilendirmede 30. gun cayma `.sat`,
    - 6098 TBK m. 344/1 TUFE ustu kira artisi `.viol`,
    - 6098 TBK m. 161 re'sen zamanasimi reddi `.viol`,
    - 5846 FSEK m. 31 resmi mevzuat kullanimi `.sat`,
    - 5846 FSEK m. 38/4 gerekli tek yedekleme kopyasi hakki sozlesme yasagina ragmen `.sat`. -/
theorem all_8_readings_universal_invariants :
    ∀ r ∈ allPrivateLawReadings,
      (evalDistanceWithdrawalM48_4 witnessMissingNoticeDay30Withdrawal).status = .sat ∧
      (evalLeaseRenewalM344 witnessLeaseExceedingCpiM344).status = .viol ∧
      (evalPrescriptionCourtActionM161 r witnessExOfficioPrescriptionDismissal).status = .viol ∧
      (evalCopyrightUse r witnessOfficialStatuteUseM31).status = .sat ∧
      (evalCopyrightUse r (.softwareRightM38 {
        isLawfulAcquirer := true,
        hasRightToUseProgram := true,
        rightInvoked := .mandatorySingleBackupCopyM38_4 1 true,
        contractPurportsToProhibit := true
      })).status = .sat := by
  intro r _
  rcases r with ⟨j, t, f⟩
  cases j <;> cases t <;> cases f <;> decide

/-! ### 10. Derleme-zamani `example` regresyon ve pozitif ikiz kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC34) + Yonetmelik m. 9/2-3, m. 10/1-2 ve m. 15/1 (2026-01-01 m. 15/1-i ilga) regresyonu. -/
example :
    let missingDay30 := witnessMissingNoticeDay30Withdrawal
    let missingDay379Ok : DistanceWithdrawalInput :=
      { missingDay30 with withdrawalDate := ⟨2027, 6, 16⟩ }
    let missingDay380Late : DistanceWithdrawalInput :=
      { missingDay30 with withdrawalDate := ⟨2027, 6, 17⟩ }
    -- Yonetmelik m. 10/2 giderim 2026-09-01 -> +14 gun = 2026-09-15 (Sali)
    let curedMidOk : DistanceWithdrawalInput :=
      { missingDay30 with curedNoticeDate := some ⟨2026, 9, 1⟩, withdrawalDate := ⟨2026, 9, 15⟩ }
    let curedMidLate : DistanceWithdrawalInput :=
      { missingDay30 with curedNoticeDate := some ⟨2026, 9, 1⟩, withdrawalDate := ⟨2026, 9, 16⟩ }
    -- Gec giderim 2027-06-10 -> dis sinir 2027-06-16 (Carsamba) -> 2027-06-17 `.viol`
    let curedNearCapLate : DistanceWithdrawalInput :=
      { missingDay30 with curedNoticeDate := some ⟨2027, 6, 10⟩, withdrawalDate := ⟨2027, 6, 17⟩ }
    -- 2026 Kurban Bayrami: 2026-05-13 teslim -> standart son 2026-06-01 -> 1 yil dis sinir 2027-06-01
    let kurbanHolidayOk : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .none
        contractDate := ⟨2026, 5, 10⟩
        deliveryDate := some ⟨2026, 5, 13⟩
        withdrawalDate := ⟨2026, 6, 1⟩
        withdrawalNoticeGiven := .yes }
    let kurbanHolidayLate : DistanceWithdrawalInput :=
      { kurbanHolidayOk with withdrawalDate := ⟨2026, 6, 2⟩ }
    -- Yonetmelik m. 9/2 c. 2 teslim oncesi cayma (deliveryDate = none) -> `.sat`
    let preDelivery : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .none
        contractDate := ⟨2026, 6, 1⟩
        deliveryDate := none
        withdrawalDate := ⟨2026, 6, 4⟩
        withdrawalNoticeGiven := .yes }
    -- Yonetmelik m. 9/3-b son parca teslimi & m. 9/3-c duzenli teslim ilk mal
    let multiPartOk : DistanceWithdrawalInput :=
      { contractKind := .multiPartLastPartDelivery
        exemption := .none
        contractDate := ⟨2026, 6, 1⟩
        lastPartDeliveryDate := some ⟨2026, 6, 10⟩
        withdrawalDate := ⟨2026, 6, 24⟩
        withdrawalNoticeGiven := .yes }
    let periodicLate : DistanceWithdrawalInput :=
      { contractKind := .periodicRegularFirstDelivery
        exemption := .none
        contractDate := ⟨2026, 6, 1⟩
        firstPeriodicDeliveryDate := some ⟨2026, 6, 2⟩
        withdrawalDate := ⟨2026, 6, 17⟩
        withdrawalNoticeGiven := .yes }
    -- Yonetmelik m. 15/1 taraflarca aksi kararlastirildiginda istisnaya ragmen cayma `.sat`
    let exemptionWaived : DistanceWithdrawalInput :=
      { kurbanHolidayOk with
        exemption := .customMadeGoods
        partiesAgreedToAllowWithdrawalDespiteExemption := true }
    -- 2026-01-01 sonrasi m. 15/1-i ilga: elektronik urun (cep telefonu) istisna disi (`exemption := .none`) -> `.sat`
    let electronics2026 : DistanceWithdrawalInput :=
      { contractKind := .singleGood
        exemption := .none
        contractDate := ⟨2026, 2, 1⟩
        deliveryDate := some ⟨2026, 2, 3⟩
        withdrawalDate := ⟨2026, 2, 10⟩
        withdrawalNoticeGiven := .yes }
    (evalDistanceWithdrawalM48_4 missingDay30).status = .sat ∧
    (evalDistanceWithdrawalM48_4 missingDay379Ok).status = .sat ∧
    (evalDistanceWithdrawalM48_4 missingDay380Late).status = .viol ∧
    (evalDistanceWithdrawalM48_4 curedMidOk).status = .sat ∧
    (evalDistanceWithdrawalM48_4 curedMidLate).status = .viol ∧
    (evalDistanceWithdrawalM48_4 curedNearCapLate).status = .viol ∧
    (evalDistanceWithdrawalM48_4 kurbanHolidayOk).status = .sat ∧
    (evalDistanceWithdrawalM48_4 kurbanHolidayLate).status = .viol ∧
    (evalDistanceWithdrawalM48_4 preDelivery).status = .sat ∧
    (evalDistanceWithdrawalM48_4 multiPartOk).status = .sat ∧
    (evalDistanceWithdrawalM48_4 periodicLate).status = .viol ∧
    (evalDistanceWithdrawalM48_4 exemptionWaived).status = .sat ∧
    (evalDistanceWithdrawalM48_4 electronics2026).status = .sat := by
  decide

/-- Pozitif ikiz (NC35) + TBK m. 344/4-m. 138 uyarlama ve TKHK m. 8 ayip regresyonu. -/
example :
    -- Yabanci para kirasinda ilk 5 yilda mahkeme uyarlamasi olmadan %1000 tek tarafli artis `.viol`
    let fxUnilateral1000 : LeaseRenewalInputM344 :=
      { renewalDate := ⟨2025, 3, 1⟩
        isResidential := true
        currency := .foreignCurrencyLease
        completedLeaseYears := 2
        proposedIncreaseBps := 100000
        hardshipM138Established := .yes
        courtAdaptationRendered := .no }
    -- TKHK m. 8/3 talimat hatasina bagli tuketici montaj hatasi `.viol`
    let faultyInstrDefect : DefectiveGoodInputM8 :=
      { matchesAgreedSampleOrModel := .yes
        hasObjectiveAndStatedQualities := .yes
        deliveredWithinAgreedPeriod := .yes
        assemblyStatus := .consumerAssembly .yes }
    (evalLeaseRenewalM344 witnessLeaseExceedingCpiM344).status = .viol ∧
    (evalLeaseRenewalM344 fxUnilateral1000).status = .viol ∧
    (evalDefectiveGoodM8 faultyInstrDefect).status = .viol ∧
    (evalCopyrightUse r_mainstream witnessOfficialStatuteUseM31).status = .sat ∧
    (evalCopyrightUse r_mainstream (.officialTextM31 .judicialDecisionYargiKarari true .adapt)).status = .sat ∧
    computeAdjustedRentKurus 2000000 4525 = 2905000 := by
  decide

/-- TBK m. 153 yapilandirilmis durma, m. 154 yetkisiz icra dairesi kesilmesi, m. 157/3 iflas ve
    2020-2035 kapsam disi sinir testi. -/
example :
    -- 2020-04-01 muaccel 5 yillik kira alacagi: 2025-04-01 Ramazan Bayrami 3. gunu -> 2025-04-02 dolmamis
    let holidayNotExpired : PrescriptionCaseInput :=
      { regime := .fiveYearsM147
        dueDate := ⟨2020, 4, 1⟩
        suitDate := ⟨2025, 4, 2⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription }
    -- 2025-04-03 itibariyla dolmus -> borclu def'i ile ret `.sat`
    let holidayExpired : PrescriptionCaseInput :=
      { holidayNotExpired with suitDate := ⟨2025, 4, 3⟩ }
    -- TBK m. 153 evlilik suresince durma (2024-05-01 .. 2024-06-01, 31 gun): 2025-04-03 henuz dolmamis -> ret `.viol`
    let marriageTolled : PrescriptionCaseInput :=
      { holidayExpired with
        preInterruptionTolling :=
          [{ reason := .spousalClaimDuringMarriage
             startDate := ⟨2024, 5, 1⟩
             endDate := ⟨2024, 6, 1⟩ }] }
    -- Sure dolduktan sonra baslayan evlilik (2025-06-01 .. 2026-06-01) dolmus sureyi canlandirmaz -> ret `.sat`
    let postExpiryTolling : PrescriptionCaseInput :=
      { holidayExpired with
        suitDate := ⟨2026, 7, 1⟩
        preInterruptionTolling :=
          [{ reason := .spousalClaimDuringMarriage
             startDate := ⟨2025, 6, 1⟩
             endDate := ⟨2026, 6, 1⟩ }] }
    -- Yetkisiz icra dairesinde 2024-06-01 takip -> yeni 5 yil 2029-06-01 -> 2027-06-01 ret `.viol`
    let incompetentInterrupted : PrescriptionCaseInput :=
      { holidayExpired with
        suitDate := ⟨2027, 6, 1⟩
        interruptionGround := .creditorEnforcementTracking true
        interruptionDate := some ⟨2024, 6, 1⟩ }
    -- 2020-2035 kapsami disi (2008-06-01 + 10 yil = 2018-06-01) -> sahte `.sat` yerine `.undet`
    let outOfCoverage : PrescriptionCaseInput :=
      { regime := .generalTenYearsM146
        dueDate := ⟨2008, 6, 1⟩
        suitDate := ⟨2018, 6, 10⟩
        debtorRaisedDefense := true
        courtAction := .dismissOnPrescription }
    (evalPrescriptionCourtActionM161 r_mainstream holidayNotExpired).status = .viol ∧
    (evalPrescriptionCourtActionM161 r_mainstream holidayExpired).status = .sat ∧
    (evalPrescriptionCourtActionM161 r_mainstream marriageTolled).status = .viol ∧
    (evalPrescriptionCourtActionM161 r_mainstream postExpiryTolling).status = .sat ∧
    (evalPrescriptionCourtActionM161 r_mainstream incompetentInterrupted).status = .viol ∧
    (evalPrescriptionCourtActionM161 r_mainstream outOfCoverage).status = .undet := by
  decide

/-- 5846 FSEK m. 26-27 takvim yili sonu siniri, m. 35 dort iktibas turunun tamami (1, 2, 3, 4) ve
    m. 38 uc adim testi ile bilgisayar programi haklari regresyonu. -/
example :
    -- 1955'te olen eser sahibi -> 1955 + 70 = 2025 sonuna kadar koruma; 2025-12-31 `.viol`, 2026-01-01 `.sat`
    (evalUnlicensedUseDurationM27 (.singleAuthor 1955) ⟨2025, 12, 31⟩).status = .viol ∧
    (evalUnlicensedUseDurationM27 (.singleAuthor 1955) ⟨2026, 1, 1⟩).status = .sat ∧
    -- Olumden sonra 1980'de yayimlanan eser (olum 1950): 1950 + 70 = 2020 -> 2021-01-01 kamu mali `.sat`
    (evalUnlicensedUseDurationM27 (.posthumousPublication 1950 1980) ⟨2021, 1, 1⟩).status = .sat ∧
    -- m. 35/1-1 mustakil ilim/edebiyat eserine bazi cumle ve fikralarin alinmasi -> `.sat`
    (evalQuotationM35 {
      quotationKind := .m35_1_literaryOrScientific,
      workPublicized := .yes,
      independentTargetWork := .yes,
      clearlyMarkedAsQuotation := .yes,
      proportionalToPurpose := .yes,
      workAndAuthorAttributed := .yes,
      isScientificWork := false
    }).status = .sat ∧
    -- m. 35/1-2 yayimlanmis bestenin tema/motif/pasaj/fikir parcalarinin mustakil musiki eserine alinmasi -> `.sat`
    (evalQuotationM35 {
      quotationKind := .m35_2_musicalMotifs,
      workPublicized := .yes,
      independentTargetWork := .yes,
      withinThemeMotifPassageOrIdea := .yes,
      clearlyMarkedAsQuotation := .yes,
      proportionalToPurpose := .yes,
      workAndAuthorAttributed := .yes,
      isScientificWork := false
    }).status = .sat ∧
    -- m. 35/1-3 bilim eserinde icerigi aydinlatma amaci + nispet + kaynak yeri tam -> `.sat`
    (evalQuotationM35 {
      quotationKind := .m35_3_fineArtsInScientificWork,
      workPublicized := .yes,
      forClarifyingContentM35_3 := .yes,
      clearlyMarkedAsQuotation := .yes,
      proportionalToPurpose := .yes,
      workAndAuthorAttributed := .yes,
      isScientificWork := true,
      sourceLocationCited := .yes
    }).status = .sat ∧
    -- m. 35/1-4 bilimsel ders/konferansta projeksiyon vb. ile konuyu aydinlatma gosterimi -> `.sat`
    (evalQuotationM35 {
      quotationKind := .m35_4_fineArtsInLecture,
      workPublicized := .yes,
      inScientificLectureOrConferenceM35_4 := .yes,
      shownByProjectionOrSimilarToClarify := .yes,
      clearlyMarkedAsQuotation := .yes,
      proportionalToPurpose := .yes,
      workAndAuthorAttributed := .yes
    }).status = .sat ∧
    -- m. 38/1 uc adim testi: kar amacsiz sahsen kullanim (mimarlik eseri dahil) zararsizsa `.sat`,
    -- normal yararlanmaya aykiriysa `.viol`, belirsizse `.undet`
    (evalPersonalUseM38 r_mainstream {
      isProfitDriven := false,
      isArchitecturalWork := true,
      reproducedByThirdParty := false,
      normalExploitationHarm := .no,
      legitimateInterestHarm := .no
    }).status = .sat ∧
    (evalPersonalUseM38 r_mainstream {
      isProfitDriven := false,
      isArchitecturalWork := true,
      reproducedByThirdParty := false,
      normalExploitationHarm := .yes,
      legitimateInterestHarm := .no
    }).status = .viol ∧
    (evalPersonalUseM38 r_mainstream {
      isProfitDriven := false,
      isArchitecturalWork := false,
      reproducedByThirdParty := false,
      normalExploitationHarm := .unknown,
      legitimateInterestHarm := .no
    }).status = .undet ∧
    -- m. 38/3-5 bilgisayar programi haklari
    (evalSoftwareRightM38 {
      isLawfulAcquirer := true,
      hasRightToUseProgram := true,
      rightInvoked := .mandatorySingleBackupCopyM38_4 1 true,
      contractPurportsToProhibit := true
    }).status = .sat := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalDeadlineBound ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .sat ∧
    (evalDeadlineBound ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .undet ∧
    (evalDeadlineBound ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .viol ∧
    (evalDeadlineBound ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp" "cov").status = .undet := by
  decide

example :
    checkRawPrescriptionExpiry ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ = .undetermined halfDayEveOpenCode ∧
    checkPrescriptionInterval ⟨2026, 10, 30⟩ ⟨2026, 10, 1⟩ ⟨2026, 10, 28⟩
      = .undetermined halfDayEveOpenCode ∧
    applyTollingPeriodsM153 ⟨2016, 10, 28⟩ 10 [⟨.guardianshipClaim, ⟨2026, 10, 30⟩, ⟨2026, 11, 30⟩⟩]
      = .error halfDayEveOpenCode := by
  refine ⟨by decide, by decide, by rfl⟩

end TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible

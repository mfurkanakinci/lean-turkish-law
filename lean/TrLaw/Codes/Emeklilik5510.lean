/-
  TrLaw/Codes/Emeklilik5510.lean
  5510 sayılı Sosyal Sigortalar ve Genel Sağlık Sigortası Kanunu (m. 28, m. 38/2, m. 41, m. 53/6,
  m. 108, Geçici m. 2, Geçici m. 4/6, Geçici m. 6, Geçici m. 7/7, Geçici m. 9, Geçici m. 95 [7438/1 EYT]),
  506 sayılı Kanun Geçici m. 81 (A/B/C) ve mülga Geçici m. 87 (15.01.2025 öncesi 4/a engellilik),
  1479 sayılı Kanun Geçici m. 10 (1-3), 5434 sayılı Kanun Geçici m. 205 ve 2829 sayılı Kanun m. 8
  seçili emeklilik ve EYT matrisi biçimsel modeli.

  Kapsam ilkeleri:
    - SGK 30 gün = 1 ay, 360 gün = 1 yıl tarih çıkarma aritmetiği (`subSgkYmd`) hem m. 41/3
      giriş öncesi askerlik borçlanmasında hem m. 28/8 bakıma muhtaç ağır engelli çocuk yaş
      indiriminde kullanılır (örn. 08.03.2000 - 180 gün = 08.09.1999; 01.01.2026 - 360 gün = 01.01.2025).
    - 5510 Geçici m. 7/7 gereği 01.10.2008 (ayın 15'inde aylık alan kamu görevlilerinde 15.10.2008,
      m. 108/d) sonrası ilk defa 4/c kapsamında sigortalı olanların borçlanmaları sigortalılık
      başlangıcını geriye çekmez.
    - 2829 m. 8 ve 5510 m. 53/6 üç statülü eşitlikte en son ve sondan ikinci statü sırasıyla
      eşit hizmet sürelerinden sonuncusunun tabi olduğu statü seçilir.
    - 506 Geçici m. 81/(A) kapsamındaki kazanılmış haklar (08.09.1999'da kadın >= 18 yıl,
      erkek >= 23 yıl) hem tam yolda hem 3.600 günlük kısmi yolda (50/55 yaş, 15 yıl) korunur.
      81/(A) ve 81/(B) "sigortalılık süresi"ne bakar; süre, tescil tarihinden değil sigortalılık
      süresi başlangıcından (506 m. 60/G, 01.04.1981 öncesi tescil istisnasıyla; 5510 m. 38/2 ve
      Geçici m. 6/1) ölçülür. EYT kapsamı (kohort) ise tescil tarihine göre belirlenir.
    - 30.04.2008 sonrasında 5434'e göre ilk defa iştirakçi olanların yaşlılık aylığında
      5510 Geçici m. 7 uyarınca m. 28/2-3 uygulanır.
    - 01.10.2008 (m. 108/d) öncesi aylık talebine m. 28/5 ve Geçici m. 4 rakamları uygulanmaz.
    - Kapsam dışı: m. 28/4, m. 28/6, m. 28/7, Geçici m. 9/5-7, Geçici m. 10/1 engellilik yolu ve
      2925 sayılı Kanun sigortalıları (`InsuranceStatus` 2925 değeri taşımaz).
    - 1479 Geçici m. 10/3 kısmi yaşlılık basamakları 01.10.1999 referans tarihinden sayılır;
      03.03.2023 öncesi 4/b ve 4/c tam emeklilik talepleri 1479 G.10/2 ve 5434 G.205 tablolarıyla
      hesaplanır (2002 hizmet günü girilmemişse kesin hak sonucu yerine `needs2002ServiceData` döner).
    - 5510 Geçici m. 4/6 uyarınca 01.10.2008 öncesi 5434 iştirakçisi 4/c engellilikte
      %50-59 için 5.760 gün, %40-49 için 6.480 gün aranır; 4/a engellilikte 7538/14 (RG 15.01.2025)
      öncesi taleplerde eski 506 Geçici m. 87 üçüncü derece tablosu uygulanır.
-/

import TrLaw.Codes.Tatiller2429

namespace TrLaw.Codes.Emeklilik5510

open TrLaw.Iyuk

/-- Basit tarih karşılaştırması için deterministik tamsayı anahtarı (YYYYMMDD). -/
def dateKey (d : SimpleDate) : Nat :=
  d.year * 10000 + d.month * 100 + d.day

def dateLe (a b : SimpleDate) : Bool := dateKey a ≤ dateKey b
def dateLt (a b : SimpleDate) : Bool := dateKey a < dateKey b
def dateMax (a b : SimpleDate) : SimpleDate := if dateLe a b then b else a

/-- SGK tarih çıkarma aritmetiği (1 ay = 30 gün, 1 yıl = 360 gün;
    SGK Sigortalılık İşlemleri Genelgesi & 2018/38 Bölüm 3.2.3):
    `sgkDays` gününü `(y, m, d)` olarak ayırır ve takvim tarihinden düşer;
    sıfır günde girdiyi aynen korur. -/
def subSgkYmd (dt : SimpleDate) (sgkDays : Nat) : SimpleDate :=
  if sgkDays == 0 then
    dt
  else
    let subY := sgkDays / 360
    let remAfterY := sgkDays % 360
    let subM := remAfterY / 30
    let subD := remAfterY % 30
    let (dayAfterD, borrowM) :=
      if dt.day > subD then (dt.day - subD, 0)
      else (dt.day + 30 - subD, 1)
    let totalSubM := subM + borrowM
    let totalCurMonths := dt.year * 12 + (dt.month - 1)
    let totalSubMonths := subY * 12 + totalSubM
    if totalCurMonths ≤ totalSubMonths then
      ⟨1, 1, 1⟩
    else
      let newTotalMonths := totalCurMonths - totalSubMonths
      let ny := newTotalMonths / 12
      let nm := (newTotalMonths % 12) + 1
      let md := daysInMonth ny nm
      ⟨ny, nm, Nat.min dayAfterD md⟩

/-- Tarihe `yrs` yıl ekler (29 Şubat artık yıl kırpmalı). -/
def addYearsClamped (d : SimpleDate) (yrs : Nat) : SimpleDate :=
  let ny := d.year + yrs
  let md := daysInMonth ny d.month
  ⟨ny, d.month, Nat.min d.day md⟩

/-- Kanundaki kritik tarih eşikleri. -/
def date1981Apr1     : SimpleDate := ⟨1981, 4, 1⟩   -- 5510 Geçici m. 6/1 (506 kapsamlı 18 yaş öncesi istisna)
def date1999Sep8     : SimpleDate := ⟨1999, 9, 8⟩   -- 4447 s.K. RG 8/9/1999 (EYT üst sınırı, dahil)
def date2008Apr30    : SimpleDate := ⟨2008, 4, 30⟩  -- 5510 Geçici m. 9/1-4 üst sınırı (ve Geçici m. 6/7-b çakışma günü)
def date2008May1     : SimpleDate := ⟨2008, 5, 1⟩   -- 5510 m. 28 dönemi başlangıcı
def date2008Oct1     : SimpleDate := ⟨2008, 10, 1⟩  -- 5510 m. 108/d genel yürürlük
def date2008Oct15    : SimpleDate := ⟨2008, 10, 15⟩ -- 5510 m. 108/d (ayın 15'inde aylık alan 4/c kapsamı)
def dateEytEffective : SimpleDate := ⟨2023, 3, 3⟩   -- 7438/1 RG 3/3/2023 (5510 Geçici m. 95 EYT yürürlük)
def dateLaw7538Eff   : SimpleDate := ⟨2025, 1, 15⟩  -- 7538/14 RG 15/1/2025 (4/a engellilik geçişi yürürlük)
def dateDefaultClaim : SimpleDate := ⟨2026, 12, 10⟩ -- Varsayılan talep tarihi

/-- Cinsiyet. -/
inductive Gender where
  | female
  | male
  deriving DecidableEq, Repr

/-- Sigortalılık statüsü (5510 m. 4/1-a, b, c). -/
inductive InsuranceStatus where
  | s4a -- 4/1-a (eski SSK / 506)
  | s4b -- 4/1-b (eski Bağ-Kur / 1479)
  | s4c -- 4/1-c (eski Emekli Sandığı / 5434)
  deriving DecidableEq, Repr

/-- Emeklilik yolu (tam vs kısmi vs çalışma gücü kaybı m. 28/5 & Geçici m. 4/6). -/
inductive RetirementPath where
  | full                 -- Tam (olağan) yaşlılık aylığı
  | partialAge           -- Kısmi (yaştan) yaşlılık aylığı (3600 / 4500 / 5400)
  | disability50to59     -- %50-%59 çalışma gücü kaybı (yaşsız)
  | disability40to49     -- %40-%49 çalışma gücü kaybı (yaşsız)
  deriving DecidableEq, Repr

/-- Sigortalılık dönemi kohortu. -/
inductive EntryCohort where
  | pre1999Sep8          -- <= 08.09.1999 (506 G.81 / 1479 G.10 / 5434 G.205 + EYT)
  | mid1999To2008Apr30   -- 09.09.1999 .. 30.04.2008 (5510 Geçici m. 9)
  | post2008May1         -- >= 01.05.2008 (5510 m. 28 + Geçici m. 6/7)
  deriving DecidableEq, Repr

/-- Hizmet birleştirme / statü belirleme kuralı. -/
inductive StatusRuleKind where
  | law2829Last7Years    -- İlk tescil < Ekim 2008 başı (2829 m. 8, son 2520 prim günü)
  | law5510TotalMajority -- İlk tescil >= Ekim 2008 başı (5510 m. 53/6, tüm hizmet çoğunluğu)
  deriving DecidableEq, Repr

/-- Hesaplama sonuç durumu (eksik tarihsel veri, eksik vergi indirimi kaydı veya çelişkili girdide kesin hak sonucu verilmez). -/
inductive RetirementOutcomeKind where
  | computed                 -- Tüm gerekli girdiler mevcut, yaş/süre/prim koşulları hesaplandı
  | needs2002ServiceData     -- 03.03.2023 öncesi 4/b veya 4/c EYT-dönemi talebi: 2002 referans hizmet günü gerekli
  | needs1999ServiceData     -- 03.03.2023 öncesi 4/b veya 4/c talebinde 2002 hizmeti 1999 eşiğiyle örtüşüyor: 1999 referans hizmeti gerekli
  | needsTaxDeductionRight   -- 15.01.2025 öncesi 4/a engellilik yolunda vergi indiriminden yararlanma hakkı gerekli (mülga 506 m. 60/C-b & G.87)
  | needsLast7YearsData      -- Karma hizmette 2829 m. 8 için son 7 yılın statü dağılımı gerekli
  | requires4cAtClaim        -- 5510 Geçici m. 4/6 & SSİY G.14 engellilik yolu aylık talep tarihinde fiilen 4/c sigortalılığı arar
  | contradictoryFulfillment -- Prim tamamlama tarihi talep tarihinden ileri seçilmiş (çelişkili girdi)
  | claimBeforeCommencement -- 5510 m. 108/d: talep tarihinde m. 28/5 ve Geçici m. 4 henüz yürürlükte değil
  deriving DecidableEq, Repr

/-- Emeklilik matrisi girdisi. -/
structure RetirementInput where
  gender                   : Gender
  birthDate                : SimpleDate
  firstInsuranceDate       : SimpleDate
  firstEntryStatus         : InsuranceStatus := .s4a -- İlk tescil statüsü (G.7/7 ve G.6/1 için)
  paidOn15th               : Bool := false           -- Ayın 15'inde aylık alan 4/c için 15.10.2008 eşiği (m. 108/d)
  emancipatedMinorStart    : Bool := false           -- Kazai rüşt + meslek/sanat okulu okuması (yalnız 4/b ve 4/c; m. 38/2 metni istisna tanımaz)
  hasPre2008Law5434Status  : Bool := false           -- Ekim 2008 öncesi 5434 iştirakçiliği var mı? (Geçici m. 4/6 için; ilk tescil Ekim 2008 öncesi 4/c ise otomatik true)
  disabilityBeforeWork     : Bool := false           -- Geçici m. 4/6: göreve başlamadan önce usulüne uygun %40+ engelli raporu (5.400 gün yolu)
  hasTaxDeductionRight     : Bool := false           -- hak tespit edilmedikçe var sayılmaz; 15.01.2025 öncesi 4/a engellilikte vergi indirimi hakkı tespiti (mülga 506 m. 60/C-b & G.87)
  preStartBorrowDays       : Nat := 0                -- İlk tescil öncesi askerlik vb. borçlanma (m. 41/3, SGK 30/360 gün)
  path                     : RetirementPath := .full
  -- Statü belirleme günleri (son 7 yıl = 2520 gün penceresi ve toplam günler)
  last7y4a                 : Nat := 0
  last7y4b                 : Nat := 0
  last7y4c                 : Nat := 0
  total4a                  : Nat := 0
  total4b                  : Nat := 0
  total4c                  : Nat := 0
  lastStatus               : InsuranceStatus := .s4a -- En son tabi olunan statü
  secondLastStatus         : InsuranceStatus := .s4b -- 3 statülü eşitlikte sondan ikinci statü (2829 m. 8)
  -- Prim gün şartının doldurulduğu tarih (tüm yollarda talep tarihiyle tutarlılık ve kademe belirleme için)
  premiumFulfillmentDate   : SimpleDate := dateDefaultClaim
  -- Talep / değerlendirme tarihi (EYT 03.03.2023 ve 7538/14 15.01.2025 kontrolü için)
  claimDate                : SimpleDate := dateDefaultClaim
  -- 03.03.2023 öncesi 4/b (01.06.2002) veya 4/c (23.05.2002) tam emeklilik için 2002 referans hizmet günü
  serviceDaysAt2002Ref     : Option Nat := none
  -- 03.03.2023 öncesi 5434 G.205 (08.09.1999) veya 1479 G.10/1 (01.10.1999) saklı/38-43 basamağı için 1999 hizmet günü
  serviceDaysAt1999Ref     : Option Nat := none
  -- 5510 m. 28/8: Sürekli bakıma muhtaç ağır engelli çocuğu olan kadın sigortalı (Ekim 2008 sonrası fiili gün)
  hasSeverelyDisabledChild : Bool := false
  post2008CareDays         : Nat := 0
  -- m. 28/2-(a) prim gün sayısının (7200 / 9000) dolduğu tarih; yalnız m. 28/3 kısmi yolda
  -- yaş basamağının diğer okumasını raporlamak için
  fullDaysFulfillmentDate  : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- Emeklilik matrisi sonucu. -/
structure RetirementResult where
  outcomeKind                 : RetirementOutcomeKind
  effectiveStartDate          : SimpleDate        -- Borçlanma sonrası başlangıç tarihi (Geçici m. 7/7 dahil)
  insurancePeriodStartDate    : SimpleDate        -- Sigortalılık süresi başlangıcı (m. 38/2 & G.6/1)
  cohort                      : EntryCohort
  statusRule                  : StatusRuleKind
  determinedStatus            : InsuranceStatus
  eytApplies                  : Bool              -- Geçici m. 95 (7438/1) yaş muafiyeti uygulandı mı?
  april30TextOverlapFlag      : Bool              -- 30.04.2008 Geçici m. 9 vs Geçici m. 6/7-b metin çakışma bayrağı
  gecici7_7BlockedBorrow      : Bool              -- 01/15.10.2008 sonrası ilk 4/c tescilinde borçlanma başlangıcı geri çekmedi
  law5434BorrowNoBackshift    : Bool              -- Ekim 2008 öncesi 5434 4/c iştirakçisinde borçlanma başlangıcı geri çekmedi (SGK 2023/13)
  pre7538TaxRegimeApplied     : Bool              -- 15.01.2025 öncesi 4/a engellilikte eski 506 G.87 tablosu uygulandı
  requiredPremiumDays         : Nat               -- Gereken asgari prim günü
  requiredInsuranceYears      : Nat               -- Gereken sigortalılık süresi (yıl; yoksa 0)
  statutoryAgeYears           : Option Nat        -- Kanuni yaş şartı (yıl; EYT/engelli/81-A tamda none)
  preEytAgeYears              : Option Nat        -- EYT öncesi (veya m. 28/8 indirimsiz) yaş şartı (yıl)
  careChildBonusDays          : Nat               -- m. 28/8 1/4 prim ilavesi (toplam primle sınırlı)
  careChildAgeReductionDays   : Nat               -- m. 28/8 yaştan indirilen gün (SGK 30/360)
  effectiveTotalPremiumDays   : Nat               -- Toplam prim + m. 28/8 ilave prim
  premiumSatisfied            : Bool
  insurancePeriodSatisfied    : Bool
  ageSatisfied                : Bool
  eligibleNow                 : Bool              -- Yalnız yaş, sigortalılık süresi ve prim günü koşullarının sağlandığını gösterir
  earliestAgeDate             : Option SimpleDate -- Yaş şartının dolduğu (indirimli) tarih
  earliestPeriodDate          : Option SimpleDate -- Sigortalılık süresinin dolduğu tarih
  emancipationExceptionReadingApplied : Bool      -- Sonuç, m. 38/2 metninde olmayan kazai rüşt istisnasına dayanıyor
  eytBoundaryDayFlag          : Bool              -- Talep tam 03.03.2023'te: Geçici m. 95 "yürürlük tarihinden sonra" der
  partialAgeAlternativeReadingYears : Option Nat  -- m. 28/3 yaşının 7200/9000 gün tarihine göre okunması (farklıysa)
  gecici4StatusReadingFlag    : Bool              -- Talepte 4/c, belirlenen statü farklı: Geçici m. 4 okuması tartışmalı
  fullAgeLastRowReadingFlag   : Bool              -- 4/b: 3 tam yıldan az hizmet; lafzi okuma 55/58, uygulama 58/60
  deriving DecidableEq, Repr

/-- Üç statü arasında çoğunluğu, eşitlikte eşit hizmet sürelerinden sonuncusunun tabi olduğu statüyü seçer
    (2829 m. 8 ve 5510 m. 53/6). `lastStatus` en son, `secondLastStatus` sondan ikinci statüdür. -/
def pickMajorityStatus (d4a d4b d4c : Nat) (lastStatus secondLastStatus : InsuranceStatus) : InsuranceStatus :=
  let mx := Nat.max d4a (Nat.max d4b d4c)
  let aIsMax := d4a == mx
  let bIsMax := d4b == mx
  let cIsMax := d4c == mx
  let isMax : InsuranceStatus → Bool
    | .s4a => aIsMax
    | .s4b => bIsMax
    | .s4c => cIsMax
  let maxCount := (if aIsMax then 1 else 0) + (if bIsMax then 1 else 0) + (if cIsMax then 1 else 0)
  if maxCount == 1 then
    if aIsMax then .s4a else if bIsMax then .s4b else .s4c
  else if isMax lastStatus then
    lastStatus
  else if isMax secondLastStatus then
    secondLastStatus
  else if aIsMax then
    .s4a
  else if bIsMax then
    .s4b
  else
    .s4c

/-- İlk sigorta başlangıç tarihine göre dönem kohortu (30.04.2008 dahil orta dönem). -/
def classifyCohort (effStart : SimpleDate) : EntryCohort :=
  if dateLe effStart date1999Sep8 then
    .pre1999Sep8
  else if dateLe effStart date2008Apr30 then
    .mid1999To2008Apr30
  else
    .post2008May1

/-- 5510 Geçici m. 9/1 ("30/4/2008 tarihine kadar") ile Geçici m. 6/7-b ("30/4/2008 tarihi ile 31/12/2008")
    arasındaki kanun metni çakışma günü kontrolü. -/
def isApril30OverlapDate (effStart : SimpleDate) : Bool :=
  effStart == date2008Apr30

/-- 5510 m. 38/2, 506 m. 60/G ve Geçici m. 6/1:
    - 01.04.1981 öncesi **506 kapsamlı (4/a)** ilk tescillerde sigortalılık süresi `effStart` tarihinde başlar.
    - Diğer tüm tescillerde (4/a dahil) sigortalılık süresi 18 yaşın doldurulduğu tarihten başlar.
    - `emancipatedMinorStart && firstEntryStatus != .s4a` ayrı bir okumadır: m. 38/2 metni istisna
      tanımaz. 2829 sayılı Kanunun uygulama yönetmeliği m. 4, meslek öğrenimi sonrası kazai rüşt ile
      5434'e tabi göreve girenlerin haklarını saklı tutar; 4/b için aynı açıklıkta bir metin yoktur.
      Seçildiğinde `emancipationExceptionReadingApplied` ile raporlanır. -/
def computeInsurancePeriodStart (birthDate effStart : SimpleDate)
    (firstEntryStatus : InsuranceStatus) (emancipatedMinorStart : Bool) : SimpleDate :=
  if (emancipatedMinorStart && firstEntryStatus != .s4a) ||
     (firstEntryStatus == .s4a && dateLt effStart date1981Apr1) then
    effStart
  else
    dateMax effStart (addYearsClamped birthDate 18)

/-- 506 Geçici m. 81/(A) kapsamı kontrolü:
    08.09.1999 tarihinde kadında 18 yıl ve üzeri (`<= 08.09.1981`), erkekte 23 yıl ve üzeri (`<= 08.09.1976`).
    `periodStart` sigortalılık süresi başlangıcıdır (`computeInsurancePeriodStart`), tescil tarihi değil. -/
def is506Gecici81A (gender : Gender) (periodStart : SimpleDate) : Bool :=
  match gender with
  | .female => dateLe periodStart ⟨1981, 9, 8⟩
  | .male   => dateLe periodStart ⟨1976, 9, 8⟩

/-- 506 Geçici m. 81 (A) ve (B) tam kademe tablosu (kadın 18, erkek 15 basamak).
    Dönen çift: `(preEytAge : Option Nat, requiredPremiumDays : Nat)`.
    `periodStart` sigortalılık süresi başlangıcıdır. 18 yaş kuralıyla süresi 23.05.2002'de en alt
    bendin de altında kalan (veya henüz başlamamış) sigortalıya son basamak uygulanır; metin bu hali
    ayrıca düzenlemez. -/
def table506Gecici81AB (gender : Gender) (periodStart : SimpleDate) : Option Nat × Nat :=
  let k := dateKey periodStart
  match gender with
  | .female =>
    if k ≤ 19810908 then (none, 5000)       -- Geçici 81/(A): 08.09.1999'da >= 18 yıl -> yaş şartı yok!
    else if k ≤ 19840523 then (some 40, 5000)
    else if k ≤ 19850523 then (some 41, 5000)
    else if k ≤ 19860523 then (some 42, 5075)
    else if k ≤ 19870523 then (some 43, 5150)
    else if k ≤ 19880523 then (some 44, 5225)
    else if k ≤ 19890523 then (some 45, 5300)
    else if k ≤ 19900523 then (some 46, 5375)
    else if k ≤ 19910523 then (some 47, 5450)
    else if k ≤ 19920523 then (some 48, 5525)
    else if k ≤ 19930523 then (some 49, 5600)
    else if k ≤ 19940523 then (some 50, 5675)
    else if k ≤ 19950523 then (some 51, 5750)
    else if k ≤ 19960523 then (some 52, 5825)
    else if k ≤ 19970523 then (some 53, 5900)
    else if k ≤ 19980523 then (some 54, 5975)
    else if k ≤ 19990523 then (some 55, 5975)
    else (some 56, 5975)
  | .male =>
    if k ≤ 19760908 then (none, 5000)       -- Geçici 81/(A): 08.09.1999'da >= 23 yıl -> yaş şartı yok!
    else if k ≤ 19790523 then (some 44, 5000)
    else if k ≤ 19801123 then (some 45, 5000)
    else if k ≤ 19820523 then (some 46, 5075)
    else if k ≤ 19831123 then (some 47, 5150)
    else if k ≤ 19850523 then (some 48, 5225)
    else if k ≤ 19861123 then (some 49, 5300)
    else if k ≤ 19880523 then (some 50, 5375)
    else if k ≤ 19891123 then (some 51, 5450)
    else if k ≤ 19910523 then (some 52, 5525)
    else if k ≤ 19921123 then (some 53, 5600)
    else if k ≤ 19940523 then (some 54, 5675)
    else if k ≤ 19951123 then (some 55, 5750)
    else if k ≤ 19970523 then (some 56, 5825)
    else if k ≤ 19981123 then (some 57, 5900)
    else (some 58, 5975)

/-- 506 Geçici m. 81/(C) (3.600 gün + 15 yıl + 50/55 yaş koşulunun tamamlandığı tarihe göre kademe).
    ÖNEMLİ: 5510 Geçici m. 95 (EYT) bu bendi kapsamaz; ancak 81/(A) kapsamındakiler 50/55 yaşla korunur! -/
def age506Gecici81C (gender : Gender) (milestoneDate : SimpleDate) : Nat :=
  let k := dateKey milestoneDate
  match gender with
  | .female =>
    if k ≤ 20020523 then 50
    else if k ≤ 20050523 then 52
    else if k ≤ 20080523 then 54
    else if k ≤ 20110523 then 56
    else 58
  | .male =>
    if k ≤ 20020523 then 55
    else if k ≤ 20050523 then 56
    else if k ≤ 20080523 then 57
    else if k ≤ 20110523 then 58
    else if k ≤ 20140523 then 59
    else 60

/-- 1479 Geçici m. 10/1-2 ve 5434 Geçici m. 205 tam emeklilik yaş tablosu (03.03.2023 EYT öncesi talepler):
    - `serviceDaysAt1999Ref`: 5434 G.205 için 08.09.1999 (20/25 yıl tamam ise `none`; < 2 yıl kalan kadın 38, erkek 43),
      1479 G.10/1 için 01.10.1999 (<= 2 yıl kalan tam yaşlılık hakkı saklı -> `none`).
    - `serviceDaysAt2002Ref`: 4/b için 01.06.2002, 4/c için 23.05.2002 tarihindeki fiili hizmet/prim günü (360 gün = 1 yıl).
      23.05.2002 (4/c) veya 01.06.2002 (4/b) tarihinde 3 tam yıldan az hizmeti olanların yaşı
      kademelendirilmez; EYT öncesi talepte kadın 58, erkek 60 yaş aranır (SGK 2023/13 Genelgesi).
      4/c'de son bent "17 (22) tam yıl kalan" ile kapalıdır (5434 G.205/(p),(r)).
      4/b'de 1479 G.10/2-(o),(p) "... fazla veya 22 (17) tam yıl kalan" der; lafzi okuma daha uzun
      kalan süreyi de son bende (55/58) sokabilir. Kurum uygulaması izlenir, diğer okuma sonuçta
      `fullAgeLastRowReadingFlag` ile raporlanır. -/
def agePreEyt4b4cFull (status : InsuranceStatus) (gender : Gender)
    (serviceDaysAt2002Ref : Nat) (serviceDaysAt1999Ref : Option Nat := none) : Option Nat :=
  let target := if gender == .female then 7200 else 9000
  match serviceDaysAt1999Ref with
  | some d1999 =>
    if d1999 ≥ target then
      none
    else if status == .s4b && target - d1999 ≤ 720 then
      none -- 1479 Geçici m. 10/1: 01.10.1999 itibarıyla <= 2 tam yıl kalanların tam yaşlılık hakkı saklı
    else if status == .s4c && target - d1999 < 720 then
      some (if gender == .female then 38 else 43) -- 5434 Geçici m. 205/(a): 08.09.1999'da < 2 yıl kalanlar 38/43 yaş
    else
      let rem := target - serviceDaysAt2002Ref
      match gender with
      | .female =>
        if rem ≤ 720 then some 40
        else if rem ≤ 1080 then some 41
        else if rem ≤ 1440 then some 42
        else if rem ≤ 1800 then some 43
        else if rem ≤ 2160 then some 44
        else if rem ≤ 2520 then some 45
        else if rem ≤ 2880 then some 46
        else if rem ≤ 3240 then some 47
        else if rem ≤ 3600 then some 48
        else if rem ≤ 3960 then some 49
        else if rem ≤ 4320 then some 50
        else if rem ≤ 4680 then some 51
        else if rem ≤ 5040 then some 52
        else if rem ≤ 5400 then some 53
        else if rem ≤ 5760 then some 54
        else if rem ≤ 6120 then some 55
        else some 58 -- 2002'de 3 tam yıldan az hizmet: yaş kademelendirilmez
      | .male =>
        if rem ≤ 720 then some 44
        else if rem ≤ 1260 then some 45
        else if rem ≤ 1800 then some 46
        else if rem ≤ 2340 then some 47
        else if rem ≤ 2880 then some 48
        else if rem ≤ 3420 then some 49
        else if rem ≤ 3960 then some 50
        else if rem ≤ 4500 then some 51
        else if rem ≤ 5040 then some 52
        else if rem ≤ 5580 then some 53
        else if rem ≤ 6120 then some 54
        else if rem ≤ 6660 then some 55
        else if rem ≤ 7200 then some 56
        else if rem ≤ 7740 then some 57
        else if rem ≤ 7920 then some 58
        else some 60 -- 2002'de 3 tam yıldan az hizmet: yaş kademelendirilmez
  | none =>
    let rem := target - serviceDaysAt2002Ref
    match gender with
    | .female =>
      if rem ≤ 720 then some 40
      else if rem ≤ 1080 then some 41
      else if rem ≤ 1440 then some 42
      else if rem ≤ 1800 then some 43
      else if rem ≤ 2160 then some 44
      else if rem ≤ 2520 then some 45
      else if rem ≤ 2880 then some 46
      else if rem ≤ 3240 then some 47
      else if rem ≤ 3600 then some 48
      else if rem ≤ 3960 then some 49
      else if rem ≤ 4320 then some 50
      else if rem ≤ 4680 then some 51
      else if rem ≤ 5040 then some 52
      else if rem ≤ 5400 then some 53
      else if rem ≤ 5760 then some 54
      else if rem ≤ 6120 then some 55
      else some 58
    | .male =>
      if rem ≤ 720 then some 44
      else if rem ≤ 1260 then some 45
      else if rem ≤ 1800 then some 46
      else if rem ≤ 2340 then some 47
      else if rem ≤ 2880 then some 48
      else if rem ≤ 3420 then some 49
      else if rem ≤ 3960 then some 50
      else if rem ≤ 4500 then some 51
      else if rem ≤ 5040 then some 52
      else if rem ≤ 5580 then some 53
      else if rem ≤ 6120 then some 54
      else if rem ≤ 6660 then some 55
      else if rem ≤ 7200 then some 56
      else if rem ≤ 7740 then some 57
      else if rem ≤ 7920 then some 58
      else some 60

/-- 1479 Geçici m. 10/1 ve m. 10/3 (4/b 5.400 gün kısmi yaşlılık kademesi; EYT kapsam dışıdır).
    Kanun referans tarihi 4447'nin yürürlüğünü izleyen aybaşı olan **01.10.1999**'dur:
      - <= 01.10.2001 (2 tam yıl veya daha az): 10/1 saklı hak -> kadın 50, erkek 55
      - <= 01.10.2003 (2-4 tam yıl): kadın 51, erkek 56
      - <= 01.10.2005 (4-6 tam yıl): kadın 52, erkek 56
      - <= 01.10.2007 (6-8 tam yıl): kadın 53, erkek 57
      - <= 01.10.2009 (8-10 tam yıl): kadın 54, erkek 57
      - > 01.10.2009 (10 tam yıldan fazla): kadın 56, erkek 58 -/
def age1479Gecici10Partial (gender : Gender) (milestoneDate : SimpleDate) : Nat :=
  let k := dateKey milestoneDate
  match gender with
  | .female =>
    if k ≤ 20011001 then 50
    else if k ≤ 20031001 then 51
    else if k ≤ 20051001 then 52
    else if k ≤ 20071001 then 53
    else if k ≤ 20091001 then 54
    else 56
  | .male =>
    if k ≤ 20011001 then 55
    else if k ≤ 20031001 then 56
    else if k ≤ 20051001 then 56
    else if k ≤ 20071001 then 57
    else if k ≤ 20091001 then 57
    else 58

/-- 5510 m. 28/2-(b) 2036-2048 kademeli yaş tablosu (01.05.2008 ve sonrası girişliler). -/
def age5510M28Step (gender : Gender) (fulfillDate : SimpleDate) : Nat :=
  let y := fulfillDate.year
  match gender with
  | .female =>
    if y ≤ 2035 then 58
    else if y ≤ 2037 then 59
    else if y ≤ 2039 then 60
    else if y ≤ 2041 then 61
    else if y ≤ 2043 then 62
    else if y ≤ 2045 then 63
    else if y ≤ 2047 then 64
    else 65
  | .male =>
    if y ≤ 2035 then 60
    else if y ≤ 2037 then 61
    else if y ≤ 2039 then 62
    else if y ≤ 2041 then 63
    else if y ≤ 2043 then 64
    else 65

/-- 5510 Geçici m. 6/7-(b) 4/a kısmi emeklilik (m. 28/3) kademeli prim tablosu (4.600 -> 5.400). -/
def partial4aPremium5510Gecici6 (startYear : Nat) : Nat :=
  if startYear ≤ 2008 then 4600
  else Nat.min 5400 (4600 + 100 * (startYear - 2008))

/-- 5510 m. 28/5 ve Geçici m. 6/7-(d,e) (7538/14 RG 15.01.2025 sonrası) 4/a engellilik prim tablosu:
    %50-59: 3700 -> 4320 (+100/yıl), %40-49: 4100 -> 4680 (+100/yıl). -/
def disability4aPremiumPost7538 (is50to59 : Bool) (startYear : Nat) : Nat :=
  if is50to59 then
    if startYear ≤ 2008 then 3700
    else Nat.min 4320 (3700 + 100 * (startYear - 2008))
  else
    if startYear ≤ 2008 then 4100
    else Nat.min 4680 (4100 + 100 * (startYear - 2008))

/-- Mülga 506 m. 60/C-b ve Geçici m. 87 (15.01.2025 öncesi 4/a 3. derece %40-59 vergi indirimi tablosu):
    SGK eşikleri 06.08.xxxx dahil (sonraki kademe 07.08.xxxx tarihinde başlar).
    Dönen çift: `(requiredInsuranceYears, requiredPremiumDays)`. -/
def disability4aPre7538ThirdDegree (effStart : SimpleDate) : Nat × Nat :=
  let k := dateKey effStart
  if k ≤ 19910806 then (15, 3600)
  else if k ≤ 19940806 then (16, 3760)
  else if k ≤ 19970806 then (17, 3920)
  else if k ≤ 20000806 then (18, 4080)
  else if k ≤ 20030806 then (19, 4240)
  else (20, 4400)

/-- 5510 m. 53/6 (Ekim 2008 sonrası) veya 2829 m. 8 (Ekim 2008 öncesi) statü seçici. -/
def resolveStatusForRule (inp : RetirementInput) (rule : StatusRuleKind) : InsuranceStatus :=
  match rule with
  | .law2829Last7Years    =>
    -- Son 7 yıl dağılımı girilmemişse toplam hizmet kullanılır (tek statüde sonuç kesindir;
    -- karma hizmette hesap `needsLast7YearsData` ile durur).
    if inp.last7y4a + inp.last7y4b + inp.last7y4c == 0 then
      pickMajorityStatus inp.total4a inp.total4b inp.total4c inp.lastStatus inp.secondLastStatus
    else
      pickMajorityStatus inp.last7y4a inp.last7y4b inp.last7y4c inp.lastStatus inp.secondLastStatus
  | .law5510TotalMajority => pickMajorityStatus inp.total4a inp.total4b inp.total4c inp.lastStatus inp.secondLastStatus

/-- 2829 m. 8 uygulanacak karma hizmette son 7 yıl dağılımının girilmemiş olması. -/
def lacksLast7YearsData (inp : RetirementInput) (rule : StatusRuleKind) : Bool :=
  rule == .law2829Last7Years && inp.last7y4a + inp.last7y4b + inp.last7y4c == 0 &&
    ([inp.total4a, inp.total4b, inp.total4c].filter (· > 0)).length > 1

/-- Tam 5510 Emeklilik ve EYT Matrisi hesaplayıcısı. -/
def computeRetirement (inp : RetirementInput) : RetirementResult :=
  -- 1. 5510 m. 108/d Ekim aybaşı sınırı (ayın 15'inde aylık alan ilk 4/c'de 15.10.2008, diğerlerinde 01.10.2008)
  let octCutoff := if inp.firstEntryStatus == .s4c && inp.paidOn15th then date2008Oct15 else date2008Oct1
  -- 2. 5510 Geçici m. 7/7 (Ekim 2008 sonrası 4/c) ve 5434 / SGK 2023/13 Genelgesi (Ekim 2008 öncesi 4/c):
  --    ilk 4/c tescillerinde olağan giriş öncesi askerlik borçlanması sigortalılık başlangıcını geriye çekmez
  let law5434BorrowBlocked :=
    inp.firstEntryStatus == .s4c && dateLt inp.firstInsuranceDate octCutoff && inp.preStartBorrowDays > 0
  let gec77Blocked :=
    inp.firstEntryStatus == .s4c && dateLe octCutoff inp.firstInsuranceDate && inp.preStartBorrowDays > 0
  let effStart :=
    if inp.firstEntryStatus == .s4c && inp.preStartBorrowDays > 0 then inp.firstInsuranceDate
    else subSgkYmd inp.firstInsuranceDate inp.preStartBorrowDays
  let periodStart := computeInsurancePeriodStart inp.birthDate effStart inp.firstEntryStatus inp.emancipatedMinorStart
  let cohort := classifyCohort effStart
  let april30Overlap := isApril30OverlapDate effStart

  -- 3. Statü belirleme kuralı (Ekim 2008 öncesi 2829 m. 8; sonrası 5510 m. 53/6)
  let statusRule : StatusRuleKind :=
    if dateLt effStart octCutoff then .law2829Last7Years else .law5510TotalMajority
  let status : InsuranceStatus := resolveStatusForRule inp statusRule

  -- 4. 5510 m. 28/8 bakıma muhtaç ağır engelli çocuk (yalnız kadın, toplam fiili primle sınırlı)
  let rawTotalDays := inp.total4a + inp.total4b + inp.total4c
  let qualifyingCareDays := Nat.min inp.post2008CareDays rawTotalDays
  let careBonus : Nat :=
    if inp.gender == .female && inp.hasSeverelyDisabledChild then qualifyingCareDays / 4 else 0
  let effTotalDays := rawTotalDays + careBonus

  -- 5. EYT (7438/1, 5510 Geçici m. 95, RG 03.03.2023), 7538/14 (RG 15.01.2025) ve 5434 iştirakçiliği
  let eytInForce := dateLe dateEytEffective inp.claimDate
  let law7538InForce := dateLe dateLaw7538Eff inp.claimDate
  -- 5510 Geçici m. 4/6 yalnız Ekim 2008 öncesi 5434 iştirakçisi olan 4/c sigortalılarına uygulanır
  let isOld5434Participant :=
    (inp.firstEntryStatus == .s4c && dateLt effStart octCutoff) || inp.hasPre2008Law5434Status

  -- 6. Seçilen yol + kohort + statüye göre gereken prim, sigortalılık yılı ve yaş
  let (outcomeBase, reqPrem, reqYears, statAge, preEytAge, eytApplies, pre7538Applied) :
      RetirementOutcomeKind × Nat × Nat × Option Nat × Option Nat × Bool × Bool :=
    match inp.path with
    | .disability50to59 =>
      if status == .s4c && isOld5434Participant then
        -- 5510 Geçici m. 4/6 & SSİY G.14: aylık talep tarihinde fiilen 4/c sigortalılığı arar
        let pr := if inp.disabilityBeforeWork then 5400 else 5760
        if dateLt inp.claimDate octCutoff then
          (.claimBeforeCommencement, pr, 0, none, none, false, false)
        else if inp.lastStatus == .s4c then
          (.computed, pr, 0, none, none, false, false)
        else
          (.requires4cAtClaim, pr, 0, none, none, false, false)
      else if status == .s4a && dateLt effStart octCutoff && !law7538InForce then
        -- 15.01.2025 öncesi 4/a engellilik: mülga 506 m. 60/C-b & G.87 (vergi indirimi hakkı şart)
        let (yOld, pOld) := disability4aPre7538ThirdDegree effStart
        if inp.hasTaxDeductionRight then
          (.computed, pOld, yOld, none, none, false, true)
        else
          (.needsTaxDeductionRight, pOld, yOld, none, none, false, true)
      else
        let pr := if status == .s4a then disability4aPremiumPost7538 true effStart.year else 4320
        (if dateLt inp.claimDate octCutoff then .claimBeforeCommencement else .computed,
          pr, 16, none, none, false, false)
    | .disability40to49 =>
      if status == .s4c && isOld5434Participant then
        -- 5510 Geçici m. 4/6 & SSİY G.14: aylık talep tarihinde fiilen 4/c sigortalılığı arar
        let pr := if inp.disabilityBeforeWork then 5400 else 6480
        if dateLt inp.claimDate octCutoff then
          (.claimBeforeCommencement, pr, 0, none, none, false, false)
        else if inp.lastStatus == .s4c then
          (.computed, pr, 0, none, none, false, false)
        else
          (.requires4cAtClaim, pr, 0, none, none, false, false)
      else if status == .s4a && dateLt effStart octCutoff && !law7538InForce then
        let (yOld, pOld) := disability4aPre7538ThirdDegree effStart
        if inp.hasTaxDeductionRight then
          (.computed, pOld, yOld, none, none, false, true)
        else
          (.needsTaxDeductionRight, pOld, yOld, none, none, false, true)
      else
        let pr := if status == .s4a then disability4aPremiumPost7538 false effStart.year else 4680
        (if dateLt inp.claimDate octCutoff then .claimBeforeCommencement else .computed,
          pr, 18, none, none, false, false)
    | .full =>
      match cohort with
      | .pre1999Sep8 =>
        match status with
        | .s4a =>
          let (preA, pr) := table506Gecici81AB inp.gender periodStart
          let yrs := if inp.gender == .female then 20 else 25
          if eytInForce then (.computed, pr, yrs, none, preA, preA.isSome, false)
          else (.computed, pr, yrs, preA, preA, false, false)
        | .s4b | .s4c =>
          let pr := if inp.gender == .female then 7200 else 9000
          if eytInForce then
            (.computed, pr, 0, none, none, true, false)
          else
            match inp.serviceDaysAt2002Ref with
            | some d2002 =>
              let target := if inp.gender == .female then 7200 else 9000
              let needs1999 :=
                inp.serviceDaysAt1999Ref.isNone &&
                (if status == .s4b then d2002 ≥ target - 720 else d2002 > target - 720)
              if needs1999 then
                (.needs1999ServiceData, pr, 0, none, none, false, false)
              else
                let exactAge := agePreEyt4b4cFull status inp.gender d2002 inp.serviceDaysAt1999Ref
                (.computed, pr, 0, exactAge, exactAge, false, false)
            | none =>
              match inp.serviceDaysAt1999Ref with
              | some d1999 =>
                let target := if inp.gender == .female then 7200 else 9000
                if d1999 ≥ target || (status == .s4b && target - d1999 ≤ 720) then
                  (.computed, pr, 0, none, none, false, false)
                else if status == .s4c && target - d1999 < 720 then
                  let a := if inp.gender == .female then 38 else 43
                  (.computed, pr, 0, some a, some a, false, false)
                else
                  (.needs2002ServiceData, pr, 0, none, none, false, false)
              | none =>
                (.needs2002ServiceData, pr, 0, none, none, false, false)
      | .mid1999To2008Apr30 =>
        let baseAge := if inp.gender == .female then 58 else 60
        let pr := if status == .s4a then 7000 else 9000
        (.computed, pr, 0, some baseAge, some baseAge, false, false)
      | .post2008May1 =>
        -- 5510 Geçici m. 7: 30.04.2008 sonrası ilk tescillerde (5434 iştirakçileri dahil) m. 28/2
        let pr := if status == .s4a then 7200 else 9000
        let stepAge := age5510M28Step inp.gender inp.premiumFulfillmentDate
        (.computed, pr, 0, some stepAge, some stepAge, false, false)
    | .partialAge =>
      match cohort with
      | .pre1999Sep8 =>
        match status with
        | .s4a =>
          if is506Gecici81A inp.gender periodStart then
            -- 506 Geçici m. 81/(A) kazanılmış hak: 50/55 yaş, 15 yıl, 3.600 gün (81/C kademesine girmez!)
            let preservedAge := if inp.gender == .female then 50 else 55
            (.computed, 3600, 15, some preservedAge, some preservedAge, false, false)
          else
            -- 506 Geçici m. 81/(C): 15 yıl + 3.600 gün + 50/55 yaş şartlarının EN SON tamamlandığı tarih
            let age50or55Date := addYearsClamped inp.birthDate (if inp.gender == .female then 50 else 55)
            let period15Date := addYearsClamped periodStart 15
            let milestone := dateMax inp.premiumFulfillmentDate (dateMax age50or55Date period15Date)
            let rAge := age506Gecici81C inp.gender milestone
            (.computed, 3600, 15, some rAge, some rAge, false, false)
        | .s4b =>
          -- 1479 Geçici m. 10/1 ve 10/3 (01.10.1999 referansı; EYT kapsam dışı)
          let age50or55Date := addYearsClamped inp.birthDate (if inp.gender == .female then 50 else 55)
          let milestone := dateMax inp.premiumFulfillmentDate age50or55Date
          let rAge := age1479Gecici10Partial inp.gender milestone
          (.computed, 5400, 0, some rAge, some rAge, false, false)
        | .s4c =>
          -- 5434 m. 39/(c)-(d) ve 5510 Geçici m. 9/3: 15 fiili hizmet yılı (5.400 gün) ve 61 yaş
          (.computed, 5400, 0, some 61, some 61, false, false)
      | .mid1999To2008Apr30 =>
        match status with
        | .s4a =>
          let rAge := if inp.gender == .female then 58 else 60
          (.computed, 4500, 25, some rAge, some rAge, false, false)
        | .s4b =>
          let rAge := if inp.gender == .female then 60 else 62
          (.computed, 5400, 0, some rAge, some rAge, false, false)
        | .s4c =>
          (.computed, 5400, 0, some 61, some 61, false, false)
      | .post2008May1 =>
        -- 5510 Geçici m. 7: 30.04.2008 sonrası ilk tescillerde (5434 iştirakçileri dahil) m. 28/3
        let pr := if status == .s4a then partial4aPremium5510Gecici6 effStart.year else 5400
        let rAge := Nat.min 65 (age5510M28Step inp.gender inp.premiumFulfillmentDate + 3)
        (.computed, pr, 0, some rAge, some rAge, false, false)

  -- 7. Çelişkili prim tamamlama tarihi kontrolü (TÜM yollarda ve diğer önkoşullardan önce)
  let fulfillContradiction :=
    effTotalDays ≥ reqPrem && dateLt inp.claimDate inp.premiumFulfillmentDate
  let missingLast7Years := lacksLast7YearsData inp statusRule
  let finalOutcome :=
    if fulfillContradiction then .contradictoryFulfillment
    else if missingLast7Years then .needsLast7YearsData
    else outcomeBase

  -- 8. En erken yaş (SGK 30/360 m. 28/8 indirimi düşülmüş) ve sigortalılık süresi dolum tarihleri
  let earliestAgeDate : Option SimpleDate :=
    match statAge with
    | none => none
    | some a => some (subSgkYmd (addYearsClamped inp.birthDate a) careBonus)
  let earliestPeriodDate : Option SimpleDate :=
    if reqYears == 0 then none
    else some (addYearsClamped periodStart reqYears)

  let premOk := effTotalDays ≥ reqPrem && dateLe inp.premiumFulfillmentDate inp.claimDate
  let periodOk :=
    match earliestPeriodDate with
    | none => true
    | some d => dateLe d inp.claimDate
  let ageOk :=
    match earliestAgeDate with
    | none => true
    | some d => dateLe d inp.claimDate
  let eligible := finalOutcome == .computed && premOk && periodOk && ageOk

  { outcomeKind := finalOutcome
  , effectiveStartDate := effStart
  , insurancePeriodStartDate := periodStart
  , cohort := cohort
  , statusRule := statusRule
  , determinedStatus := status
  , eytApplies := eytApplies
  , april30TextOverlapFlag := april30Overlap
  , gecici7_7BlockedBorrow := gec77Blocked
  , law5434BorrowNoBackshift := law5434BorrowBlocked
  , pre7538TaxRegimeApplied := pre7538Applied
  , requiredPremiumDays := reqPrem
  , requiredInsuranceYears := reqYears
  , statutoryAgeYears := statAge
  , preEytAgeYears := preEytAge
  , careChildBonusDays := careBonus
  , careChildAgeReductionDays := if statAge.isSome then careBonus else 0
  , effectiveTotalPremiumDays := effTotalDays
  , premiumSatisfied := premOk
  , insurancePeriodSatisfied := periodOk
  , ageSatisfied := ageOk
  , eligibleNow := eligible
  , earliestAgeDate := earliestAgeDate
  , earliestPeriodDate := earliestPeriodDate
  , emancipationExceptionReadingApplied :=
      periodStart != computeInsurancePeriodStart inp.birthDate effStart inp.firstEntryStatus false
  , eytBoundaryDayFlag := inp.claimDate == dateEytEffective
  , partialAgeAlternativeReadingYears :=
      match inp.fullDaysFulfillmentDate with
      | none => none
      | some d =>
        let alt := Nat.min 65 (age5510M28Step inp.gender d + 3)
        if inp.path == .partialAge && cohort == .post2008May1 && statAge != some alt then some alt
        else none
  , gecici4StatusReadingFlag :=
      (inp.path == .disability50to59 || inp.path == .disability40to49) &&
        isOld5434Participant && inp.lastStatus == .s4c && status != .s4c
  , fullAgeLastRowReadingFlag :=
      inp.path == .full && cohort == .pre1999Sep8 && status == .s4b && statAge.isSome &&
        inp.serviceDaysAt2002Ref.any fun d =>
          if inp.gender == .female then 7200 - d > 17 * 360 else 9000 - d > 22 * 360 }

/-! ### Evrensel 5510 Emeklilik ve EYT Teoremleri (Sıfır `sorry`) -/

/-- 1. Statü çoğunluk teoremi (2829 m. 8 & 5510 m. 53/6): Bir statü diğer ikisinden kesin büyükse
    en son ve sondan ikinci statü ne olursa olsun o statü seçilir. -/
theorem status_strict_majority_wins (a b c : Nat) (last secondLast : InsuranceStatus) :
    (a > b → a > c → pickMajorityStatus a b c last secondLast = .s4a) ∧
    (b > a → b > c → pickMajorityStatus a b c last secondLast = .s4b) ∧
    (c > a → c > b → pickMajorityStatus a b c last secondLast = .s4c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab hac
    unfold pickMajorityStatus
    have hmx : Nat.max a (Nat.max b c) = a := by
      simp only [Nat.max_def]; repeat (first | omega | split)
    rw [hmx]
    have hba : (b == a) = false := by simp; omega
    have hca : (c == a) = false := by simp; omega
    simp [hba, hca]
  · intro hba hbc
    unfold pickMajorityStatus
    have hmx : Nat.max a (Nat.max b c) = b := by
      simp only [Nat.max_def]; repeat (first | omega | split)
    rw [hmx]
    have hab : (a == b) = false := by simp; omega
    have hcb : (c == b) = false := by simp; omega
    simp [hab, hcb]
  · intro hca hcb
    unfold pickMajorityStatus
    have hmx : Nat.max a (Nat.max b c) = c := by
      simp only [Nat.max_def]; repeat (first | omega | split)
    rw [hmx]
    have hac : (a == c) = false := by simp; omega
    have hbc : (b == c) = false := by simp; omega
    simp [hac, hbc]

/-- 2. 2829 m. 8 (1.261 gün) ve 3 statülü eşitlik teoremi:
    (a) Son 2.520 günde 4/b >= 1.261 günse 4/b kesin kazanır;
    (b) Eşit iki hizmette (4/a = 4/b > 4/c) en son statü 4/c olsa bile eşit hizmetlerden
        sonuncusu olan `secondLast = 4/b` kazanır. -/
theorem law2829_1261_and_three_way_tie (b : Nat) (last secondLast : InsuranceStatus)
    (h1261 : b ≥ 1261) (hCap : b ≤ 2520) :
    pickMajorityStatus (2520 - b) b 0 last secondLast = .s4b ∧
    pickMajorityStatus 1200 1200 120 .s4c .s4b = .s4b := by
  refine ⟨?_, by decide⟩
  exact (status_strict_majority_wins (2520 - b) b 0 last secondLast).2.1 (by omega) (by omega)

/-- 3. 5510 m. 28/2-(b) kademeli yaş sınırları teoremi. -/
theorem m28_step_age_bounds (g : Gender) (d : SimpleDate) :
    match g with
    | .female => 58 ≤ age5510M28Step g d ∧ age5510M28Step g d ≤ 65
    | .male   => 60 ≤ age5510M28Step g d ∧ age5510M28Step g d ≤ 65 := by
  cases g <;> unfold age5510M28Step <;> dsimp only <;> constructor <;> repeat (first | omega | split)

/-- 4. 5510 m. 28/2-(b) monotonluk teoremi. -/
theorem m28_step_age_monotone (g : Gender) (d1 d2 : SimpleDate)
    (hYear : d1.year ≤ d2.year) :
    age5510M28Step g d1 ≤ age5510M28Step g d2 := by
  cases g <;> unfold age5510M28Step <;> dsimp only <;> repeat (first | omega | split)

/-- 5. 5510 m. 28/3 kısmi yaşlılık tavan teoremi: 01.05.2008 sonrası kısmi yaşlılık
    yolunda `computeRetirement` çıktısındaki yaş şartı hiçbir girdide 65 yaşı aşmaz. -/
theorem m28_partial_age_le_65 (inp : RetirementInput)
    (hPartial : inp.path = .partialAge)
    (hPost08 : classifyCohort (computeRetirement inp).effectiveStartDate = .post2008May1) :
    ∀ a, (computeRetirement inp).statutoryAgeYears = some a → a ≤ 65 := by
  intro a ha
  unfold computeRetirement at hPost08 ha
  dsimp only at hPost08 ha
  rw [hPartial, hPost08] at ha
  simp only [Option.some.injEq] at ha
  exact ha ▸ Nat.min_le_left 65 _

/-- 6. 5510 Geçici m. 6/7-(b) kısmi 4/a prim basamakları sınır ve monotonluk teoremi. -/
theorem gecici6_partial4a_bounds_and_monotone (y1 y2 : Nat) (h : y1 ≤ y2) :
    4600 ≤ partial4aPremium5510Gecici6 y1 ∧
    partial4aPremium5510Gecici6 y1 ≤ 5400 ∧
    partial4aPremium5510Gecici6 y1 ≤ partial4aPremium5510Gecici6 y2 := by
  unfold partial4aPremium5510Gecici6
  simp only [Nat.min_def]
  repeat (first | omega | split)

/-- 7. 5510 m. 28/5 (7538/14 sonrası) 4/a engellilik prim sıralama teoremi (%50-59 <= %40-49). -/
theorem disability_4a_premium_ordered (y : Nat) :
    disability4aPremiumPost7538 true y ≤ disability4aPremiumPost7538 false y ∧
    3700 ≤ disability4aPremiumPost7538 true y ∧
    disability4aPremiumPost7538 true y ≤ 4320 ∧
    4100 ≤ disability4aPremiumPost7538 false y ∧
    disability4aPremiumPost7538 false y ≤ 4680 := by
  unfold disability4aPremiumPost7538
  by_cases hy : y ≤ 2008 <;> simp [hy, Nat.min_def] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> repeat (first | omega | split)

/-- 8. EYT (5510 Geçici m. 95, 7438/1) evrensel yaş muafiyeti teoremi:
    08.09.1999 ve öncesi etkin başlangıçlı, tam emeklilik yolunda ve 03.03.2023 sonrası
    talepte bulunan tüm sigortalılarda (4/a, 4/b, 4/c) kanuni yaş şartı `none`'dır. -/
theorem eyt_removes_age_for_all_pre1999_full (inp : RetirementInput)
    (hFull : inp.path = .full)
    (hPre99 : classifyCohort (computeRetirement inp).effectiveStartDate = .pre1999Sep8)
    (hPostEyt : dateLe dateEytEffective inp.claimDate = true) :
    (computeRetirement inp).statutoryAgeYears = none ∧
    (computeRetirement inp).earliestAgeDate = none := by
  unfold computeRetirement at hPre99 ⊢
  dsimp only at hPre99 ⊢
  rw [hFull, hPre99, hPostEyt]
  dsimp only
  cases resolveStatusForRule inp _ <;> simp

/-- 9. EYT kısmi emeklilik dışlama teoremi: Geçici m. 95 hiçbir kısmi yaşlılık girdisinde
    yaş şartını kaldırmaz (`eytApplies = false` ve `statutoryAgeYears.isSome = true`). -/
theorem eyt_never_applies_to_partial (inp : RetirementInput)
    (hPartial : inp.path = .partialAge) :
    (computeRetirement inp).eytApplies = false ∧
    (computeRetirement inp).statutoryAgeYears.isSome = true := by
  unfold computeRetirement
  rw [hPartial]
  dsimp only
  cases classifyCohort _ <;>
    cases resolveStatusForRule inp _ <;>
    try (cases is506Gecici81A _ _) <;>
    simp only [apply_ite Prod.fst, apply_ite Prod.snd, apply_ite Option.isSome, Option.isSome_some, ite_self, and_self]

/-- 10. 5510 m. 28/8 bakıma muhtaç ağır engelli çocuk teoremi (hem prim hem yaş indirimi tarihine):
    Erkek sigortalılarda `careChildBonusDays = 0`, `careChildAgeReductionDays = 0` ve bakım
    günü değiştirilse bile `earliestAgeDate` hiç değişmez; ayrıca kadınlarda bakım bonusu
    toplam fiili primin 1/4'ünü aşmaz. -/
theorem care_child_bonus_female_only (inp : RetirementInput) :
    (inp.gender = .male →
      (computeRetirement inp).careChildBonusDays = 0 ∧
      (computeRetirement inp).careChildAgeReductionDays = 0 ∧
      (computeRetirement inp).earliestAgeDate =
        (computeRetirement { inp with hasSeverelyDisabledChild := false, post2008CareDays := 0 }).earliestAgeDate) ∧
    (computeRetirement inp).careChildBonusDays ≤ (inp.total4a + inp.total4b + inp.total4c) / 4 := by
  refine ⟨?_, ?_⟩
  · intro hMale
    unfold computeRetirement resolveStatusForRule
    simp [hMale]
  · unfold computeRetirement
    dsimp only
    split
    · exact Nat.div_le_div_right (Nat.min_le_right _ _)
    · exact Nat.zero_le _

private theorem ite_snd_bounds {c : Prop} [Decidable c] {a b : Option Nat × Nat}
    (ha : 5000 ≤ a.2 ∧ a.2 ≤ 5975) (hb : 5000 ≤ b.2 ∧ b.2 ≤ 5975) :
    5000 ≤ (if c then a else b).2 ∧ (if c then a else b).2 ≤ 5975 := by
  split <;> assumption

/-- 11. 506 Geçici m. 81/(B) prim aralığı teoremi (5.000 <= prim <= 5.975). -/
theorem table506_premium_bounds (g : Gender) (d : SimpleDate) :
    5000 ≤ (table506Gecici81AB g d).2 ∧ (table506Gecici81AB g d).2 ≤ 5975 := by
  cases g <;> unfold table506Gecici81AB <;> dsimp only <;>
    repeat (first | exact ⟨by decide, by decide⟩ | apply ite_snd_bounds)

/-- 12. 5510 m. 38/2 & Geçici m. 6/1 (18 yaş öncesi sigortalılık başlangıcı teoremi):
    Kazai rüşt yoksa 01.04.1981 sonrası tescillerde sigortalılık süresi başlangıcı 18 yaş gününden önce olamaz. -/
theorem period_start_respects_age18_post1981 (birth effStart : SimpleDate)
    (st : InsuranceStatus)
    (hPost81 : dateLt effStart date1981Apr1 = false) :
    dateKey (addYearsClamped birth 18) ≤ dateKey (computeInsurancePeriodStart birth effStart st false) := by
  unfold computeInsurancePeriodStart dateMax dateLe
  simp only [hPost81, Bool.false_and, Bool.and_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Nat.le_refl _
  · next h =>
    have hGt : ¬(dateKey effStart ≤ dateKey (addYearsClamped birth 18)) := by simpa using h
    omega

/-- 13. 5510 Geçici m. 7/7 teoremi: Ekim 2008 sonrası ilk defa 4/c statüsünde tescil edilen
    sigortalıda giriş öncesi borçlanma `effectiveStartDate`'i geriye çekmez ve `statusRule`
    daima `law5510TotalMajority` kalır. -/
theorem gecici7_7_blocks_post2008_4c_backshift (inp : RetirementInput)
    (hFirst4c : inp.firstEntryStatus = .s4c)
    (hPostOct : dateLe (if inp.paidOn15th then date2008Oct15 else date2008Oct1) inp.firstInsuranceDate = true) :
    (computeRetirement inp).effectiveStartDate = inp.firstInsuranceDate ∧
    (computeRetirement inp).statusRule = .law5510TotalMajority := by
  have hNotLt : dateLt inp.firstInsuranceDate (if inp.paidOn15th then date2008Oct15 else date2008Oct1) = false := by
    unfold dateLe at hPostOct
    unfold dateLt
    simp only [decide_eq_true_eq] at hPostOct
    simp only [decide_eq_false_iff_not]
    omega
  unfold computeRetirement
  dsimp only
  simp only [hFirst4c, beq_self_eq_true, Bool.true_and]
  by_cases hPos : inp.preStartBorrowDays > 0
  · simp [hPos, hNotLt]
  · have hZero : inp.preStartBorrowDays = 0 := by omega
    simp [hZero, subSgkYmd, hNotLt]

/-- 14. 5434 / SGK 2023/13 ve 5510 Geçici m. 7/7 teoremi: İlk tescili 4/c olan hiçbir
    sigortalıda (Ekim 2008 öncesi 5434 iştirakçisi dahil) giriş öncesi olağan borçlanma
    `effectiveStartDate` tarihini geriye çekmez. -/
theorem borrow_4c_never_backshifts_start (inp : RetirementInput)
    (hFirst4c : inp.firstEntryStatus = .s4c) :
    (computeRetirement inp).effectiveStartDate = inp.firstInsuranceDate := by
  unfold computeRetirement
  dsimp only
  simp only [hFirst4c, beq_self_eq_true, Bool.true_and]
  by_cases hPos : inp.preStartBorrowDays > 0
  · simp [hPos]
  · have hZero : inp.preStartBorrowDays = 0 := by omega
    simp [hZero, subSgkYmd]

/-! ### Kanıtlı 5510 Emeklilik ve EYT Eşik Anomalileri (8 Somut Teorem) -/

/-- ANOMALİ 1 (08.09.1999 vs 09.09.1999, 1 günlük EYT uçurumu). -/
theorem anomaly_1999_sep8_eyt_one_day_cliff :
    let sep8 := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩,
      last7y4a := 2520, total4a := 6000, lastStatus := .s4a
    }
    let sep9 := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 9⟩,
      last7y4a := 2520, total4a := 6000, lastStatus := .s4a
    }
    sep8.eytApplies = true ∧ sep8.statutoryAgeYears = none ∧ sep8.requiredPremiumDays = 5975 ∧ sep8.eligibleNow = true ∧
    sep9.eytApplies = false ∧ sep9.statutoryAgeYears = some 60 ∧ sep9.requiredPremiumDays = 7000 ∧ sep9.eligibleNow = false := by
  decide

/-- ANOMALİ 2 (2829 m. 8, 1.260 vs 1.261 gün statü tuzağı). -/
theorem anomaly_2829_1261_day_status_trap :
    let safe4a := computeRetirement {
      gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩,
      last7y4a := 1260, last7y4b := 1260, total4a := 4740, total4b := 1260, lastStatus := .s4a
    }
    let trap4b := computeRetirement {
      gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩,
      last7y4a := 1259, last7y4b := 1261, total4a := 4739, total4b := 1261, lastStatus := .s4b
    }
    safe4a.determinedStatus = .s4a ∧ safe4a.requiredPremiumDays = 5900 ∧ safe4a.eligibleNow = true ∧
    trap4b.determinedStatus = .s4b ∧ trap4b.requiredPremiumDays = 9000 ∧ trap4b.eligibleNow = false := by
  decide

/-- ANOMALİ 3 (30.04.2008 kanun metni çakışması, Geçici m. 9/1 vs Geçici m. 6/7-b). -/
theorem anomaly_2008_apr30_statutory_overlap :
    let apr30 := computeRetirement {
      gender := .male, birthDate := ⟨1986, 1, 1⟩, firstInsuranceDate := ⟨2008, 4, 30⟩,
      last7y4a := 2520, total4a := 7000, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2036, 6, 1⟩, claimDate := ⟨2047, 1, 1⟩
    }
    let may1 := computeRetirement {
      gender := .male, birthDate := ⟨1986, 1, 1⟩, firstInsuranceDate := ⟨2008, 5, 1⟩,
      last7y4a := 2520, total4a := 7000, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2036, 6, 1⟩, claimDate := ⟨2047, 1, 1⟩
    }
    apr30.april30TextOverlapFlag = true ∧ apr30.cohort = .mid1999To2008Apr30 ∧
    apr30.requiredPremiumDays = 7000 ∧ apr30.statutoryAgeYears = some 60 ∧
    may1.april30TextOverlapFlag = false ∧ may1.cohort = .post2008May1 ∧
    may1.requiredPremiumDays = 7200 ∧ may1.statutoryAgeYears = some 61 := by
  decide

/-- ANOMALİ 4 (5510 m. 28/2-b, 31.12.2035 vs 01.01.2036 prim tamamlama eşiği). -/
theorem anomaly_2035_dec31_m28_fulfillment_cliff :
    let end2035 := computeRetirement {
      gender := .male, birthDate := ⟨1988, 1, 1⟩, firstInsuranceDate := ⟨2010, 1, 1⟩,
      total4a := 7200, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2035, 12, 31⟩, claimDate := ⟨2048, 6, 1⟩
    }
    let jan2036 := computeRetirement {
      gender := .male, birthDate := ⟨1988, 1, 1⟩, firstInsuranceDate := ⟨2010, 1, 1⟩,
      total4a := 7200, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2036, 1, 1⟩, claimDate := ⟨2048, 6, 1⟩
    }
    end2035.statutoryAgeYears = some 60 ∧ end2035.eligibleNow = true ∧
    jan2036.statutoryAgeYears = some 61 ∧ jan2036.eligibleNow = false := by
  decide

/-- ANOMALİ 5 (EYT kapsam sınırı, 506 Geçici m. 81/(C) 3.600 gün kısmi yaşlılık EYT dışıdır). -/
theorem anomaly_eyt_excludes_3600_partial :
    let r := computeRetirement {
      gender := .female, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩,
      path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2025, 1, 1⟩, claimDate := ⟨2026, 12, 10⟩
    }
    r.cohort = .pre1999Sep8 ∧ r.eytApplies = false ∧ r.requiredPremiumDays = 3600 ∧
    r.statutoryAgeYears = some 58 ∧ r.eligibleNow = false := by
  decide

/-- ANOMALİ 6 (5510 m. 41/3, 08.03.2000 girişine 180 gün [6 SGK ayı] askerlik borçlanması
    başlangıcı tam 08.09.1999'a çekip EYT bandına taşır). -/
theorem anomaly_military_borrowing_crosses_eyt :
    let withoutBorrow := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨2000, 3, 8⟩,
      preStartBorrowDays := 0, last7y4a := 2520, total4a := 6000, lastStatus := .s4a
    }
    let withBorrow := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨2000, 3, 8⟩,
      preStartBorrowDays := 180, last7y4a := 2520, total4a := 6000, lastStatus := .s4a
    }
    withoutBorrow.cohort = .mid1999To2008Apr30 ∧ withoutBorrow.eytApplies = false ∧
    withoutBorrow.requiredPremiumDays = 7000 ∧ withoutBorrow.statutoryAgeYears = some 60 ∧
    withBorrow.effectiveStartDate = ⟨1999, 9, 8⟩ ∧ withBorrow.cohort = .pre1999Sep8 ∧
    withBorrow.eytApplies = true ∧ withBorrow.requiredPremiumDays = 5975 ∧
    withBorrow.statutoryAgeYears = none ∧ withBorrow.eligibleNow = true := by
  decide

/-- ANOMALİ 7 (5510 Geçici m. 9/3, 4/b vs 4/c kısmi yaş asimetrisi: 60 vs 61 kadın, 62 vs 61 erkek). -/
theorem anomaly_gecici9_4b_vs_4c_partial_asymmetry :
    let f4b := computeRetirement {
      gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨2003, 1, 1⟩,
      path := .partialAge, last7y4b := 2520, total4b := 5400, lastStatus := .s4b
    }
    let f4c := computeRetirement {
      gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨2003, 1, 1⟩,
      path := .partialAge, last7y4c := 2520, total4c := 5400, lastStatus := .s4c
    }
    let m4b := computeRetirement {
      gender := .male, birthDate := ⟨1964, 1, 1⟩, firstInsuranceDate := ⟨2003, 1, 1⟩,
      path := .partialAge, last7y4b := 2520, total4b := 5400, lastStatus := .s4b
    }
    let m4c := computeRetirement {
      gender := .male, birthDate := ⟨1964, 1, 1⟩, firstInsuranceDate := ⟨2003, 1, 1⟩,
      path := .partialAge, last7y4c := 2520, total4c := 5400, lastStatus := .s4c
    }
    f4b.statutoryAgeYears = some 60 ∧ f4c.statutoryAgeYears = some 61 ∧
    m4b.statutoryAgeYears = some 62 ∧ m4c.statutoryAgeYears = some 61 := by
  decide

/-- ANOMALİ 8 (7538/14 15.01.2025 eşiği, 5510 Geçici m. 4/6 [5.400/5.760/6.480 vs 4.680],
    06.08.1994 3. derece eşiği, 1479 G.10/2 son bent (<3 yıl hizmet -> 55 yaş) ve 506 G.81/A 3.600 gün 50 yaş). -/
theorem anomaly_disability_7538_gecici4_and_81a_3600 :
    let pre7538 := computeRetirement {
      gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩,
      hasTaxDeductionRight := true, path := .disability40to49, last7y4a := 2520, total4a := 4100, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2025, 1, 14⟩, claimDate := ⟨2025, 1, 14⟩
    }
    let post7538 := computeRetirement {
      gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩,
      path := .disability40to49, last7y4a := 2520, total4a := 4100, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2025, 1, 15⟩, claimDate := ⟨2025, 1, 15⟩
    }
    let aug6 := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1994, 8, 6⟩,
      hasTaxDeductionRight := true, path := .disability40to49, last7y4a := 2520, total4a := 3760, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2025, 1, 14⟩, claimDate := ⟨2025, 1, 14⟩
    }
    let old4c := computeRetirement {
      gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩,
      firstEntryStatus := .s4c, path := .disability40to49, last7y4c := 2520, total4c := 4680,
      lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩
    }
    let old4cPreWork := computeRetirement {
      gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩,
      firstEntryStatus := .s4c, disabilityBeforeWork := true, path := .disability40to49,
      last7y4c := 2520, total4c := 5400, lastStatus := .s4c,
      premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩
    }
    let post084cFrom4a := computeRetirement {
      gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩,
      firstEntryStatus := .s4a, hasPre2008Law5434Status := false, path := .disability40to49,
      last7y4c := 2520, total4a := 360, total4c := 4320, lastStatus := .s4c,
      premiumFulfillmentDate := ⟨2026, 1, 1⟩, claimDate := ⟨2026, 1, 1⟩
    }
    let keep81a := computeRetirement {
      gender := .female, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1980, 1, 1⟩,
      path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2010, 1, 1⟩, claimDate := ⟨2010, 1, 2⟩
    }
    let under3y4b := computeRetirement {
      gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩,
      last7y4b := 2520, total4b := 7200, lastStatus := .s4b,
      serviceDaysAt2002Ref := some 1000,
      premiumFulfillmentDate := ⟨2022, 3, 2⟩, claimDate := ⟨2022, 3, 2⟩
    }
    pre7538.pre7538TaxRegimeApplied = true ∧ pre7538.requiredPremiumDays = 4400 ∧
    pre7538.requiredInsuranceYears = 20 ∧ pre7538.eligibleNow = false ∧
    post7538.pre7538TaxRegimeApplied = false ∧ post7538.requiredPremiumDays = 4100 ∧
    post7538.requiredInsuranceYears = 18 ∧ post7538.eligibleNow = true ∧
    aug6.requiredInsuranceYears = 16 ∧ aug6.requiredPremiumDays = 3760 ∧ aug6.eligibleNow = true ∧
    old4c.requiredPremiumDays = 6480 ∧ old4c.eligibleNow = false ∧
    old4cPreWork.requiredPremiumDays = 5400 ∧ old4cPreWork.eligibleNow = true ∧
    post084cFrom4a.requiredPremiumDays = 4680 ∧ post084cFrom4a.requiredInsuranceYears = 18 ∧
    post084cFrom4a.eligibleNow = true ∧
    keep81a.statutoryAgeYears = some 50 ∧ keep81a.eligibleNow = true ∧
    under3y4b.statutoryAgeYears = some 58 ∧ under3y4b.eligibleNow = false := by
  decide

/-! ### Regresyon Tanıkları -/

/-- 506 Geçici m. 81 yaş basamağı ve (A) muafiyeti sigortalılık süresinden ölçülür (506 m. 60/G):
    (1) 18 yaş altında tescil edilen kadında basamak 18 yaşından başlar (5.075 gün);
    (2) tescili 81/(A) sınırından önce, süresi sonra başlayan kadına yaş koşulu uygulanır;
    (3) aynı kişi 3.600 günlük yolda 81/(C) kademesine girer. -/
theorem gecici81_measured_from_insurance_period :
    let w1 := computeRetirement {
      gender := .female, birthDate := ⟨1968, 1, 1⟩, firstInsuranceDate := ⟨1984, 1, 1⟩,
      last7y4a := 2520, total4a := 5000, lastStatus := .s4a
    }
    let w2 := computeRetirement {
      gender := .female, birthDate := ⟨1965, 6, 1⟩, firstInsuranceDate := ⟨1981, 6, 1⟩,
      last7y4a := 2520, total4a := 5000, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2003, 1, 1⟩, claimDate := ⟨2004, 1, 1⟩
    }
    let w3 := computeRetirement {
      gender := .female, birthDate := ⟨1965, 6, 1⟩, firstInsuranceDate := ⟨1981, 6, 1⟩,
      path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2015, 1, 1⟩, claimDate := ⟨2016, 1, 1⟩
    }
    w1.insurancePeriodStartDate = ⟨1986, 1, 1⟩ ∧ w1.requiredPremiumDays = 5075 ∧ w1.eligibleNow = false ∧
    w2.statutoryAgeYears = some 40 ∧ w2.eligibleNow = false ∧
    w3.statutoryAgeYears = some 58 ∧ w3.eligibleNow = false := by
  decide

/-- 1479 G.10/2 ve 5434 G.205 son bentleri (3 tam yıl hizmet: kadın 55, erkek 58) ile
    3 tam yıldan az hizmet (yaş kademelendirilmez: 58/60). -/
theorem pre_eyt_4b4c_last_rows :
    agePreEyt4b4cFull .s4b .female 1080 = some 55 ∧ agePreEyt4b4cFull .s4b .male 1080 = some 58 ∧
    agePreEyt4b4cFull .s4c .female 1080 = some 55 ∧ agePreEyt4b4cFull .s4c .male 1080 = some 58 ∧
    agePreEyt4b4cFull .s4b .female 1079 = some 58 ∧ agePreEyt4b4cFull .s4b .male 1079 = some 60 ∧
    agePreEyt4b4cFull .s4c .female 960 = some 58 ∧ agePreEyt4b4cFull .s4c .male 960 = some 60 := by
  decide

-- 3 tam yıldan az hizmet: yaş 58'dir; lafzi okuma bayrağı yalnız 4/b için kalkar.
example :
    let mk (st : InsuranceStatus) (d2002 : Nat) := computeRetirement {
      gender := .female, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨1990, 1, 1⟩,
      firstEntryStatus := st, total4b := if st == .s4b then 7200 else 0,
      total4c := if st == .s4c then 7200 else 0,
      last7y4b := if st == .s4b then 2520 else 0, last7y4c := if st == .s4c then 2520 else 0,
      lastStatus := st, serviceDaysAt2002Ref := some d2002, serviceDaysAt1999Ref := some 360,
      premiumFulfillmentDate := ⟨2021, 1, 1⟩, claimDate := ⟨2022, 1, 1⟩ }
    (mk .s4b 960).statutoryAgeYears = some 58 ∧ (mk .s4b 960).fullAgeLastRowReadingFlag = true ∧
    (mk .s4b 960).eligibleNow = false ∧
    (mk .s4c 960).statutoryAgeYears = some 58 ∧ (mk .s4c 960).fullAgeLastRowReadingFlag = false ∧
    (mk .s4c 960).eligibleNow = false ∧
    (mk .s4b 1080).statutoryAgeYears = some 55 ∧ (mk .s4b 1080).fullAgeLastRowReadingFlag = false := by
  decide

-- 2829 m. 8: son 7 yıl dağılımı yoksa tek statülü hizmet o statüde değerlendirilir,
-- karma hizmette sonuç verilmez.
example :
    let only4b := computeRetirement {
      gender := .female, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 1⟩,
      firstEntryStatus := .s4b, total4b := 6000,
      premiumFulfillmentDate := ⟨2023, 3, 3⟩, claimDate := ⟨2023, 3, 3⟩ }
    let mixed := computeRetirement {
      gender := .female, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 1⟩,
      firstEntryStatus := .s4b, total4a := 100, total4b := 6000,
      premiumFulfillmentDate := ⟨2023, 3, 3⟩, claimDate := ⟨2023, 3, 3⟩ }
    only4b.determinedStatus = .s4b ∧ only4b.requiredPremiumDays = 7200 ∧ only4b.eligibleNow = false ∧
    mixed.outcomeKind = .needsLast7YearsData ∧ mixed.eligibleNow = false := by
  decide

/-- 5510 Geçici m. 7: 30.04.2008 sonrası ilk defa 5434 iştirakçisi olana m. 28/2-3 uygulanır. -/
theorem post_april_2008_5434_entrants_follow_m28 :
    let full := computeRetirement {
      gender := .male, birthDate := ⟨1977, 6, 1⟩, firstInsuranceDate := ⟨2008, 7, 1⟩,
      firstEntryStatus := .s4c, last7y4c := 2520, total4c := 9000, lastStatus := .s4c,
      premiumFulfillmentDate := ⟨2038, 1, 1⟩, claimDate := ⟨2038, 1, 2⟩
    }
    let part := computeRetirement {
      gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨2008, 7, 1⟩,
      firstEntryStatus := .s4c, path := .partialAge, last7y4c := 2520, total4c := 5400, lastStatus := .s4c,
      premiumFulfillmentDate := ⟨2030, 1, 1⟩, claimDate := ⟨2036, 6, 1⟩
    }
    full.statutoryAgeYears = some 62 ∧ full.eligibleNow = false ∧
    part.statutoryAgeYears = some 63 ∧ part.eligibleNow = false := by
  decide

/-- 5510 m. 108/d: Ekim 2008 öncesi talepte m. 28/5 rakamlarıyla hak sonucu üretilmez. -/
theorem disability_claim_before_commencement :
    let r := computeRetirement {
      gender := .male, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1985, 1, 1⟩,
      firstEntryStatus := .s4b, path := .disability50to59, last7y4b := 2520, total4b := 4320,
      lastStatus := .s4b, premiumFulfillmentDate := ⟨2005, 1, 1⟩, claimDate := ⟨2005, 6, 1⟩
    }
    r.outcomeKind = .claimBeforeCommencement ∧ r.eligibleNow = false := by
  decide

/-- Kayıtlı belirsizliklerin raporlanması: kazai rüşt okuması, 03.03.2023 sınır günü ve
    m. 28/3 yaşının 7200 gün tarihine göre diğer okuması. -/
theorem retirement_reading_flags :
    let emanc := computeRetirement {
      gender := .male, birthDate := ⟨1995, 1, 1⟩, firstInsuranceDate := ⟨2012, 1, 1⟩,
      firstEntryStatus := .s4b, emancipatedMinorStart := true, total4b := 100, lastStatus := .s4b
    }
    let eytDay := computeRetirement {
      gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩,
      last7y4a := 2520, total4a := 6000, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2023, 3, 3⟩, claimDate := ⟨2023, 3, 3⟩
    }
    let partial28 := computeRetirement {
      gender := .female, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2010, 1, 1⟩,
      path := .partialAge, total4a := 7200, lastStatus := .s4a,
      premiumFulfillmentDate := ⟨2035, 12, 31⟩, claimDate := ⟨2048, 1, 1⟩,
      fullDaysFulfillmentDate := some ⟨2040, 6, 1⟩
    }
    emanc.emancipationExceptionReadingApplied = true ∧ emanc.insurancePeriodStartDate = ⟨2012, 1, 1⟩ ∧
    eytDay.eytBoundaryDayFlag = true ∧ eytDay.eytApplies = true ∧
    partial28.statutoryAgeYears = some 61 ∧ partial28.partialAgeAlternativeReadingYears = some 64 := by
  decide

end TrLaw.Codes.Emeklilik5510

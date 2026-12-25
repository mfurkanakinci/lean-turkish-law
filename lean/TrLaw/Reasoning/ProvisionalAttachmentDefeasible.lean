/-
  TrLaw/Reasoning/ProvisionalAttachmentDefeasible.lean
  2004 sayili Icra ve Iflas Kanunu (IIK m. 19, m. 257, m. 258, m. 261, m. 264, m. 265)
  uzerinde ihtiyati haciz kosullari, vadesi gelmemis borcta yalniz fiilen icra edilmis
  ihtiyati hacizle ve yalniz borclu bakimindan muacceliyet, uc asamali hak dusurucu
  tamamlama sureleri, dusme sebepleri, icrai hacze donusme ve itiraz / kesin istinaf
  modeli (Lean 4, sifir Mathlib, yalniz standart cekirdek aksiyomlari).

  Mimari, kapsam ve guvenlik ilkeleri:
    - Alt sistem 1 (`IIK m. 257/1-3`, `m. 258/1`): Para borcu (`isMonetaryClaim`),
      rehinle temin edilmemis olma, vadesi gelmis/gelmemis borc ayrimi (`debtMatured`),
      iki ayri vadesiz borc kanadi (`m. 257/2-1` yerlesim yeri yoklugu; `m. 257/2-2`
      taahhutlerden kurtulmak maksadi + mal gizleme/kacirma/kacma veya alacakli haklarini
      ihlal eden hileli islem) ve `m. 257/3` muacceliyet etkisi (yalniz uygun ve fiilen
      icra edilmis ihtiyati hacizde ve yalniz asil borclu bakimindan; ucuncu kisiye asla
      sirayet etmez).
    - `IIK m. 258/1` kapsami: Bu modulde `m. 258/1` bakimindan yalniz alacak ve haciz
      sebeplerine iliskin yaklasik ispat olcutu (`approxProofOfClaim` ve R2 koordinati)
      acik doku (open texture) kapisi olarak modellenir. `m. 258/1` kapsamindaki gorevli
      ve yetkili mahkeme (`m. 50` / HMK yetki kurallari), `m. 258/2` kapsamindaki borcluyu
      dinleyip dinlememe takdiri (sonraki asamada `m. 265/1` `orderedWithoutHearingDebtor`
      alani uzerinden izlenir) ve `m. 259` kapsamindaki teminat miktari veya teminattan
      muafiyet hesabi (sonraki asamada `m. 265/1-2` `security` itiraz sebebi uzerinden
      izlenir) `evalEligibility` fonksiyonunun dogrudan kapsami disindadir.
    - Alt sistem 2 (`IIK m. 19`, `m. 261/1`, `m. 264/1-5`): 10 gunluk yetkili icra
      dairesinden infaz istemi (`filedAtCompetentEnforcementOfficeM261_1`), 7 gunluk
      tamamlama merasimi (`executedInCreditorPresence` huzur/giyap ayrimi), 7 gunluk odeme
      emri itirazina karsi kaldirma/dava ve ret sonrasi 7 gunluk dava, yalniz dava sirasinda
      veya `m. 264/1` uyarinca dogrudan acilan esas davalarinda uygulanan 1 aylik ilam
      sonrasi takip (`m. 264/3`; mevcut takip uzerindeki `m. 264/2` itirazin iptali
      davasinda yeniden takip istenmez), `m. 264/4` dusme sebepleri (istege bagli 1 aylik
      dosya yenileme tarih hesabi dahil) ve `m. 264/5` uc acik kanuni donusme kosulu.
    - Alt sistem 3 (`IIK m. 265`): Dinlenmeden verilen karara borclu itirazi (7 gun;
      `executedInDebtorPresence` huzur/giyap ayrimi; sebepler, yetki, teminat), menfaati
      ihlal edilen ucuncu kisi itirazi (7 gun; yalniz sebepler veya teminat, yetki haric)
      ve `m. 265/5` kesin BAM istinafi (istinafin kabul edilebilirligi ile icranin
      durdurulmasi talebi ayri alanlarda degerlendirilir; temyiz yolu kapali; istinaf
      icrayi asla durdurmaz).
    - Tum sonuc belirleyici `TriBool` olgu alanlari `.unknown` varsayilan degerindedir.
    - Her takvim suresi `isValidSimpleDate` (baslangic, ham son gun ve islem tarihi dahil),
      asama-arasi tam kronolojik sira (`dateLe`) ve
      `Tatiller2429.nextBusinessDayCalendarStatus == .verified2020_2035` denetimi
      yapilmadan `.viol` hak dusumu veya `.convertedToDefinitiveSeizure` uretmez.
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.ProvisionalAttachmentDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-! ### 1. Takvim gecerliligi, kronoloji ve `2004 IIK m. 19` sure cekirdegi -/

/-- Miladi takvim tarihi gecerliligi (`year >= 1970` + `TextReader.isValidCalendarDate`). -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  d.year ≥ 1970 && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Istege bagli takvim tarihinin gecerliligi (`none` gecerli sayilir). -/
def optDateValid : Option SimpleDate → Bool
  | none   => true
  | some d => isValidSimpleDate d

/-- Verilen tarih listesinde her ardisik ciftin `dateLe` sirasina uyup uymadigini denetler. -/
def isMonotonicDatesAux : SimpleDate → List SimpleDate → Bool
  | _, []      => true
  | p, d :: ds => dateLe p d && isMonotonicDatesAux d ds

/-- Istege bagli tarihler dizisinde tum mevcut tarihlerin takvimce gecerli ve ardisik
    olarak artan/esit (`dateLe`) sirada olup olmadigini denetler. -/
def isMonotonicOptionDates (dates : List (Option SimpleDate)) : Bool :=
  let present := dates.filterMap id
  present.all isValidSimpleDate &&
  match present with
  | []      => true
  | d :: ds => isMonotonicDatesAux d ds

/-- `2004 IIK m. 19/1` ve `m. 19/3`: gun bazli surede ilk gun sayilmaz; son gun
    hafta sonuna veya 2429 resmi tatiline rastlarsa takip eden ilk is gunune uzar. -/
def iikM19DayDeadline (trigger : SimpleDate) (days : Nat) : SimpleDate :=
  nextBusinessDay (addDays trigger days)

/-- `2004 IIK m. 19/2` ve `m. 19/3`: ay bazli surede bitis ayinda karsilik gun yoksa
    ayin son gunu esas alinir (`addMonthsClamped`); resmi tatile denk gelirse ilk is
    gunune uzar. -/
def iikM19MonthDeadline (trigger : SimpleDate) (months : Nat) : SimpleDate :=
  nextBusinessDay (addMonthsClamped trigger months)

/-- Sureli bir usul isleminin (icra istemi, takip, dava, itiraz) gerceklesme kaydi. -/
inductive FilingEvent where
  /-- Islem belirli bir takvim tarihinde yapildi. -/
  | filedOn (date : SimpleDate)
  /-- Islem belirli bir denetim tarihi itibariyla halen yapilmadi. -/
  | notFiled (asOf : SimpleDate)
  /-- Islemin yapilip yapilmadigi veya tarihi bilinmiyor. -/
  | unknown
  deriving DecidableEq, Repr

/-- `FilingEvent` icindeki tarih alanini dondurur (varsa). -/
def FilingEvent.eventDate? : FilingEvent → Option SimpleDate
  | .filedOn d  => some d
  | .notFiled d => some d
  | .unknown    => none

/-- `FilingEvent` icinde fiilen yapilmis bir basvuru (`.filedOn`) olup olmadigini bildirir. -/
def FilingEvent.isFiled : FilingEvent → Bool
  | .filedOn _ => true
  | _          => false

/-- `FilingEvent` icindeki tarihin gecerliligi (`.unknown` gecerli sayilir). -/
def filingEventDateValid (ev : FilingEvent) : Bool :=
  optDateValid ev.eventDate?

/-- `2004 IIK m. 19` + `2429` takvim korumali tekil sure degerlendiricisi:
    - Baslangic, ham son gun (`rawDeadline`) veya islem tarihi takvim disiysa `.undet` doner.
    - Kronoloji tersse (`triggerDate > eventDate`) `.undet` doner.
    - Islem suresi icindeyse (`dateLe d (nextBusinessDay rawDeadline)`) `.sat` doner.
    - Sure asildiginda yalniz `nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035`
      dogrulandiysa `.viol` hak dusumu uretir; tablo disi yillarda (2019 veya 2036+) sahte
      hak dusumu yerine `.undet` doner. -/
def evalIikM19Deadline
    (triggerDate rawDeadline : SimpleDate)
    (event : FilingEvent)
    (missingCode invalidDateCode chronologyCode outOfCalendarCode expiredCode : String) :
    Verdict :=
  if !isValidSimpleDate triggerDate || !isValidSimpleDate rawDeadline then
    Verdict.mkUndet (.missingFact invalidDateCode)
  else
    match event with
    | .unknown =>
        Verdict.mkUndet (.missingFact missingCode)
    | .filedOn d =>
        if !isValidSimpleDate d then
          Verdict.mkUndet (.missingFact invalidDateCode)
        else if !dateLe triggerDate d then
          Verdict.mkUndet (.missingFact chronologyCode)
        else if dateLe d (nextBusinessDay rawDeadline) then
          Verdict.mkSat
        else if dateLe d (latestReadingBusinessDay rawDeadline) then
          Verdict.mkHalfDayEveUndet
        else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
          Verdict.mkViol expiredCode
        else
          Verdict.mkUndet (.missingFact outOfCalendarCode)
    | .notFiled asOf =>
        if !isValidSimpleDate asOf then
          Verdict.mkUndet (.missingFact invalidDateCode)
        else if !dateLe triggerDate asOf then
          Verdict.mkUndet (.missingFact chronologyCode)
        else if dateLe asOf (nextBusinessDay rawDeadline) then
          Verdict.mkUndet (.missingFact (missingCode ++ "_window_open"))
        else if dateLe asOf (latestReadingBusinessDay rawDeadline) then
          Verdict.mkHalfDayEveUndet
        else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
          Verdict.mkViol expiredCode
        else
          Verdict.mkUndet (.missingFact outOfCalendarCode)

/-! ### 2. Parametrik yorum uzayi (`2^3 = 8` okuma) -/

/-- Ihtiyati haciz hukukunda gercek doktrin/ictihat ayrimlarina karsilik gelen
    uc ortogonal yorum koordinati. Acik kanun kurallari (`m. 257/1` para borcu,
    `m. 257/3` fiili icra sarti ve ucuncu kisiye muacceliyet yasagi, `m. 261/1` ve
    `m. 264` sureleri, `m. 265/2` ucuncu kisinin yetki itirazi yasagi, `m. 265/5`
    temyiz yasagi ve icranin durmamasi) hicbir okuma tarafindan degistirilemez. -/
inductive AttachmentReadingCoordinate where
  | r1_allowPledgeDeficiencyException
  | r2_strictApproxProofStandard
  | r3_thirdPartyDirectInterestOnly
  deriving DecidableEq, Repr

/-- Her yorum koordinatinin normatif oncul kokeni (`PremiseKind`). -/
def coordinatePremiseKind : AttachmentReadingCoordinate → PremiseKind
  | .r1_allowPledgeDeficiencyException => .institutional
  | .r2_strictApproxProofStandard      => .interpretive
  | .r3_thirdPartyDirectInterestOnly   => .interpretive

/-- Ihtiyati haciz degerlendirmesinde `2^3 = 8` okumali parametrik yapilandirma. -/
structure ProvisionalAttachmentReading where
  /-- `IIK m. 257/1` & `m. 45/1`: Rehnin alacagi karsilamayacagi acikca anlasilan
      hallerde acik kalan bakiye kisim icin ihtiyati haciz istisnasi taninir mi?
      `false`: dar lafzi okuma (rehinle temin edilmis tum alacaklarda red).
      `true`: yerlesik doktrin/ictihat okumasi (yalniz `pledgeClearlyInsufficientForBalance = .yes`
      ise acik bakiye icin izin verir; tam rehinli alacakta tum okumalarda `.viol`). -/
  allowPledgeDeficiencyException : Bool
  /-- `IIK m. 258/1`: Sinirda kalan yaklasik ispat delillerinde kati standart uygulanir mi? -/
  strictApproxProofStandard      : Bool
  /-- `IIK m. 265/2`: Ucuncu kisi itirazinda sinirda kalan dolayli menfaat reddedilir mi? -/
  thirdPartyDirectInterestOnly   : Bool
  deriving DecidableEq, Repr

/-- Dar lafzi kanun okumasi: rehin acigi istisnasi yok, yaklasik ispat ve menfaat olagan. -/
def r_statutory : ProvisionalAttachmentReading := ⟨false, false, false⟩

/-- Yerlesik uygulama/doktrin okumasi: yalniz acikca yetersiz rehin bakiyesinde istisna tanir. -/
def r_orthodox : ProvisionalAttachmentReading := ⟨true, false, false⟩

/-- Kati okuma: rehin acigi istisnasi yok, sinirda yaklasik ispat ve dolayli menfaat reddedilir. -/
def r_strict : ProvisionalAttachmentReading := ⟨false, true, true⟩

/-- Tum 8 okumanin deterministik listesi. -/
def allAttachmentReadings : List ProvisionalAttachmentReading :=
  [false, true].flatMap fun p =>
    [false, true].flatMap fun a =>
      [false, true].map fun t =>
        ⟨p, a, t⟩

/-! ### 3. Alt sistem 1: Ihtiyati haciz kosullari ve sinirli muacceliyet (`2004 IIK m. 257/1-3`, `m. 258/1`) -/

/-- `IIK m. 257/3` muacceliyet iddiasinin yoneltildigi kisi. -/
inductive AccelerationTarget where
  | primaryDebtor
  | jointCoDebtor
  | surety
  | thirdPartyPledgor
  deriving DecidableEq, Repr

/-- Ihtiyati haczin kapsayabilecegi alacak alani. -/
inductive AttachmentScope where
  | fullClaim
  | uncoveredPledgeBalanceOnly
  | none
  deriving DecidableEq, Repr

/-- `IIK m. 257/3` uyarinca vadesi gelmemis borcta ihtiyati haczin muacceliyet etkisi.
    `acceleratesDebtor` yalniz vadesi gelmemis borcta ihtiyati haciz kosullari saglanmis
    ve haciz fiilen icra edilmisse (`attachmentActuallyLevied = .yes`) `.yes` olur;
    ucuncu kisiler bakimindan muacceliyet (`acceleratesThirdParties`) daima `false` olur. -/
structure AccelerationEffect where
  /-- Yalniz asil borclu hakkinda muacceliyet dogdu mu? (`.yes` / `.no` / `.unknown`) -/
  acceleratesDebtor       : TriBool
  /-- Muteselsil borclu, kefil veya ucuncu kisiler hakkinda muacceliyet (daima `false`). -/
  acceleratesThirdParties : Bool
  deriving DecidableEq, Repr

/-- `2004 IIK m. 257/1-3` ve `m. 258/1` ihtiyati haciz kosul girdisi.
    Tum sonuc belirleyici olgu alanlari `TriBool := .unknown` varsayilan degerindedir;
    eksik bir alan asla sessizce `.sat` veya `.viol` uretmez.
    Kapsam notu (`m. 258/1`): Bu yapi yalniz `m. 258/1` yaklasik ispat sartini
    (`approxProofOfClaim`, `borderlineApproxProof`) modeller; `m. 258/1` mahkeme
    gorev/yetkisi, `m. 258/2` dinleyip dinlememe takdiri ve `m. 259` teminat miktari
    bu uygunluk kapisinin disindadir. -/
structure EligibilityInput where
  /-- `m. 257/1`: Alacagin para borcu olup olmadigi (`.yes` = para borcu, `.no` = para disi). -/
  isMonetaryClaim                          : TriBool := .unknown
  /-- `m. 257/1`: Alacagin rehinle temin edilmis olup olmadigi. -/
  securedByPledge                          : TriBool := .unknown
  /-- Rehinle temin edilmisse, rehnin alacagi karsilamayacaginin acikca anlasilip anlasilmadigi. -/
  pledgeClearlyInsufficientForBalance      : TriBool := .unknown
  /-- `m. 257/1-2`: Borcun vadesinin gelmis olup olmadigi (`.yes` = vadesi gelmis, `.no` = gelmemis). -/
  debtMatured                              : TriBool := .unknown
  /-- `m. 258/1`: Alacak ve ihtiyati haciz sebebinin mahkemeye yaklasik olarak ispati. -/
  approxProofOfClaim                       : TriBool := .unknown
  /-- `m. 258/1` (R2 koordinati): Delilin sinirda kalan yaklasik ispat niteliginde olup olmadigi. -/
  borderlineApproxProof                    : Bool := false
  /-- `m. 257/2-1`: Borclunun muayyen yerlesim yerinin bulunmamasi. -/
  noFixedDomicile                          : TriBool := .unknown
  /-- `m. 257/2-2` (oznel unsur): Borclunun taahhutlerinden kurtulmak maksadiyla hareket etmesi. -/
  evasionPurposeToEscapeObligations        : TriBool := .unknown
  /-- `m. 257/2-2` (nesnel unsur): Mal gizleme/kacirma, kacmaya hazirlanma/kacma veya
      alacaklinin haklarini ihlal eden hileli islemlerde bulunma. -/
  concealmentFlightOrCreditorRightsFraudAct : TriBool := .unknown
  /-- `m. 257/3`: Ihtiyati haczin fiilen icra/infaz edilip edilmedigi.
      Yalniz karar veya kosullarin varligi vadesi gelmemis borcu muaccel kilmaz;
      fiili icra (`.yes`) zorunludur. -/
  attachmentActuallyLevied                 : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Ihtiyati haciz uygunluk ve muacceliyet degerlendirme ciktisi. -/
structure EligibilityOutcome where
  verdict                  : Verdict
  debtMatured              : TriBool
  attachmentActuallyLevied : TriBool
  scope                    : AttachmentScope
  acceleration             : AccelerationEffect
  deriving DecidableEq

/-- `m. 257/1` para borcu kapisi (`TriBool`: `.unknown` asla `.sat`/`.viol` olmaz). -/
def evalMonetaryGate : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iik2004_m257_1_non_monetary_claim"
  | .unknown => Verdict.mkUndet (.missingFact "iik2004_m257_1_monetary_claim_status_unknown")

/-- `m. 257/1` rehinle temin edilmemis olma kapisi (R1 koordinatina duyarli). -/
def evalPledgeGate (r : ProvisionalAttachmentReading)
    (secured deficiency : TriBool) : Verdict :=
  match secured with
  | .no      => Verdict.mkSat
  | .unknown => Verdict.mkUndet (.missingFact "iik2004_m257_1_pledge_status_unknown")
  | .yes     =>
      if !r.allowPledgeDeficiencyException then
        Verdict.mkViol "iik2004_m257_1_debt_secured_by_pledge"
      else
        match deficiency with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "iik2004_m257_1_debt_secured_by_pledge"
        | .unknown => Verdict.mkUndet (.missingFact "iik2004_m257_1_pledge_deficiency_unknown")

/-- `m. 258/1` yaklasik ispat kapisi (belirsizlikte acik doku `.openTexture` uretir).
    Not: `m. 258/1` yetki, `m. 258/2` dinleme takdiri ve `m. 259` teminat kurallari
    bu kapinin kapsami disindadir. -/
def evalApproxProofGate (r : ProvisionalAttachmentReading)
    (proof : TriBool) (borderline : Bool) : Verdict :=
  match proof with
  | .yes =>
      if r.strictApproxProofStandard && borderline then
        Verdict.mkViol "iik2004_m258_1_borderline_approx_proof_rejected"
      else
        Verdict.mkSat
  | .no =>
      Verdict.mkViol "iik2004_m258_1_no_approx_proof"
  | .unknown =>
      Verdict.mkUndet (.openTexture (.custom "iik2004_m258_1_yaklasik_ispat"))

/-- `m. 257/2-2` ikinci kanadi: borclunun taahhutlerinden kurtulmak maksadi
    (`evasionPurposeToEscapeObligations`) VE mal gizleme/kacirma, kacmaya
    hazirlanma/kacma veya alacakli haklarini ihlal eden hileli islem
    (`concealmentFlightOrCreditorRightsFraudAct`) birlikte (`.yes` ∧ `.yes`) aranir. -/
def evalUnmaturedProng2M257_2_2
    (evasionPurposeToEscapeObligations concealmentFlightOrCreditorRightsFraudAct : TriBool) :
    Verdict :=
  let vPurpose := triToGroundVerdict
    "iik2004_m257_2_2_evasion_purpose_unknown"
    "iik2004_m257_2_2_no_evasion_purpose"
    evasionPurposeToEscapeObligations
  let vAct := triToGroundVerdict
    "iik2004_m257_2_2_evasion_or_fraud_act_unknown"
    "iik2004_m257_2_2_no_evasion_or_fraud_act"
    concealmentFlightOrCreditorRightsFraudAct
  Verdict.and vPurpose vAct

/-- `m. 257/2` vadesi gelmemis borc iki kanatli kapisi:
    Kanat 1 (`m. 257/2-1`) veya Kanat 2 (`m. 257/2-2` her iki unsuruyla) yeterlidir (`Verdict.or`).
    Ikisi de `.viol` ise `.viol`; hicbiri `.sat` degil ve en az biri `.undet` ise `.undet`. -/
def evalUnmaturedGroundsM257_2
    (noFixedDomicile evasionPurposeToEscapeObligations
     concealmentFlightOrCreditorRightsFraudAct : TriBool) : Verdict :=
  let v1 := triToGroundVerdict
    "iik2004_m257_2_1_domicile_unknown"
    "iik2004_m257_2_1_has_fixed_domicile"
    noFixedDomicile
  let v2 := evalUnmaturedProng2M257_2_2
    evasionPurposeToEscapeObligations concealmentFlightOrCreditorRightsFraudAct
  Verdict.or v1 v2

/-- `m. 257/1-2` vade kapisi (`debtMatured : TriBool`). -/
def evalMaturityGate (inp : EligibilityInput) : Verdict :=
  match inp.debtMatured with
  | .yes => Verdict.mkSat
  | .no =>
      evalUnmaturedGroundsM257_2
        inp.noFixedDomicile
        inp.evasionPurposeToEscapeObligations
        inp.concealmentFlightOrCreditorRightsFraudAct
  | .unknown =>
      Verdict.mkUndet (.missingFact "iik2004_m257_1_2_maturity_status_unknown")

/-- `2004 IIK m. 257/3` borclu bakimindan muacceliyet hesabi:
    - Borc zaten muaccelse (`debtMatured = .yes`), kosullar olusmadiysa (`status = .viol`)
      veya haciz fiilen icra edilmediyse (`attachmentActuallyLevied = .no`) -> `.no`.
    - Vadesi gelmemis borcta kosullar `.sat` VE `attachmentActuallyLevied = .yes` -> `.yes`.
    - Diger hallerde (eksik vade, belirsiz uygunluk veya belirsiz fiili icra) -> `.unknown`. -/
def computeDebtorAccelerationM257_3
    (combinedStatus : StatusTag) (debtMatured attachmentActuallyLevied : TriBool) : TriBool :=
  if debtMatured == .yes || combinedStatus == .viol || attachmentActuallyLevied == .no then
    .no
  else if debtMatured == .no && combinedStatus == .sat && attachmentActuallyLevied == .yes then
    .yes
  else
    .unknown

/-- `2004 IIK m. 257/1-3` & `m. 258/1` tam ihtiyati haciz uygunluk degerlendiricisi. -/
def evalEligibility (r : ProvisionalAttachmentReading) (inp : EligibilityInput) :
    EligibilityOutcome :=
  let vMonetary := evalMonetaryGate inp.isMonetaryClaim
  let vPledge   := evalPledgeGate r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance
  let vProof    := evalApproxProofGate r inp.approxProofOfClaim inp.borderlineApproxProof
  let vMaturity := evalMaturityGate inp
  let combined  := Verdict.andAll [vMonetary, vPledge, vProof, vMaturity]
  let scope : AttachmentScope :=
    if combined.status == .sat then
      if inp.securedByPledge == .yes then .uncoveredPledgeBalanceOnly else .fullClaim
    else
      .none
  let acc : AccelerationEffect :=
    { acceleratesDebtor       :=
        computeDebtorAccelerationM257_3 combined.status inp.debtMatured inp.attachmentActuallyLevied
      acceleratesThirdParties := false }
  { verdict                  := combined
    debtMatured              := inp.debtMatured
    attachmentActuallyLevied := inp.attachmentActuallyLevied
    scope                    := scope
    acceleration             := acc }

/-- `2004 IIK m. 257/3` muacceliyet iddiasi degerlendiricisi:
    Vadesi gelmemis borcta yalniz uygun ve fiilen icra edilmis ihtiyati haciz asil
    borclu hakkinda muacceliyet dogurur (`.sat`); fiili icra `.no` ise `.viol`,
    `.unknown` ise `.undet` doner. Muteselsil borclu, kefil veya rehin veren ucuncu
    kisiye karsi muacceliyet iddiasi her durumda `.viol` olur. -/
def evalAccelerationClaim (elig : EligibilityOutcome) (target : AccelerationTarget) : Verdict :=
  match target with
  | .primaryDebtor =>
      if elig.acceleration.acceleratesDebtor == .yes then
        Verdict.mkSat
      else if elig.debtMatured == .yes then
        Verdict.mkViol "iik2004_m257_3_debt_already_matured"
      else if elig.verdict.status == .viol then
        Verdict.mkViol "iik2004_m257_3_attachment_ineligible"
      else if elig.attachmentActuallyLevied == .no then
        Verdict.mkViol "iik2004_m257_3_attachment_not_levied"
      else if elig.debtMatured == .unknown then
        Verdict.mkUndet (.missingFact "iik2004_m257_3_maturity_unknown")
      else if elig.verdict.status != .sat then
        Verdict.mkUndet (.missingFact "iik2004_m257_3_eligibility_undetermined")
      else
        Verdict.mkUndet (.missingFact "iik2004_m257_3_actual_levy_unknown")
  | .jointCoDebtor | .surety | .thirdPartyPledgor =>
      Verdict.mkViol "iik2004_m257_3_no_third_party_acceleration"

/-! ### 4. Alt sistem 2: Uc asamali tamamlama sureleri, dusme ve icrai hacze donusme (`IIK m. 261/1`, `m. 264/1-5`) -/

/-- Ihtiyati haczin hangi usul asamasinda alindigi. -/
inductive AttachmentContext where
  /-- Dava acilmadan veya icra takibine baslanmadan once (`m. 264/1`). -/
  | beforeSuitOrTracking
  /-- Derdest dava sirasinda (`m. 264/3`). -/
  | duringPendingSuit
  /-- Baslamis icra takibi sirasinda (`m. 264/2`, `m. 264/5`). -/
  | duringPendingTracking
  deriving DecidableEq, Repr

/-- `IIK m. 264/1` kapsaminda secilen tamamlama merasimi. -/
inductive ComplementaryActionKind where
  | trackingRequest
  | mainLawsuit
  | unknown
  deriving DecidableEq, Repr

/-- `IIK m. 264/2` kapsaminda borclunun odeme emrine itirazina karsi secilen yol. -/
inductive ObjectionResponseKind where
  | removalAtEnforcementCourt
  | lawsuitAtGeneralCourt
  | unknown
  deriving DecidableEq, Repr

/-- Esas davasinin sonucu (`IIK m. 264/3-4`). -/
inductive MeritsOutcome where
  | creditorWon
  | creditorLost
  | pending
  | unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 264/4` dusme / hukumsuzluk sebepleri.
    Tum `TriBool` alanlari `.unknown` varsayilan degerindedir.
    `fileRemovedFromDocketDate` ile birlikte `docketRenewalDate` veya
    `docketRenewalCheckAsOf` verildiginde 1 aylik yenileme suresi `IIK m. 19` + `2429`
    takvim korumasiyla otomatik hesaplanir. -/
structure LapseTriggersM264_4 where
  /-- Takip talebinden veya davadan feragat edildi mi? -/
  waivedTrackingOrSuit                : TriBool := .unknown
  /-- Takip talebi kanuni sebeplerle dustu mu? -/
  trackingFileExpired                 : TriBool := .unknown
  /-- Dava dosyasi islemden kaldirilip 1 ay icinde yenilenmedi mi? -/
  suitFileRemovedNotRenewedInOneMonth : TriBool := .unknown
  /-- Istege bagli `m. 264/4` tarih hesabi: dava dosyasinin islemden kaldirilma tarihi. -/
  fileRemovedFromDocketDate           : Option SimpleDate := none
  /-- Istege bagli `m. 264/4` tarih hesabi: dosyanin yenilenme tarihi. -/
  docketRenewalDate                   : Option SimpleDate := none
  /-- Istege bagli `m. 264/4` tarih hesabi: yenileme yapilmadiginda denetim tarihi. -/
  docketRenewalCheckAsOf              : Option SimpleDate := none
  /-- Alacakli actigi davada haksiz cikti mi? -/
  lostMainSuit                        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Hicbir `m. 264/4` dusme sebebinin gerceklesmedigi temiz kayit yardimcisi. -/
def noLapseTriggers : LapseTriggersM264_4 :=
  { waivedTrackingOrSuit                := .no
    trackingFileExpired                 := .no
    suitFileRemovedNotRenewedInOneMonth := .no
    lostMainSuit                        := .no }

/-- `2004 IIK m. 261/1` ve `m. 264/1-5` tam tamamlama yasam dongusu girdisi.
    `context` ve `orderDate` acikca verilmek zorundadir; tum sonuc belirleyici `TriBool`
    alanlari `.unknown` varsayilan degerindedir. -/
structure ComplementaryLifecycleInput where
  /-- Ihtiyati haczin alindigi usul asamasi (varsayilan yok). -/
  context                                            : AttachmentContext
  /-- Ihtiyati haciz karar tarihi (`m. 261/1` 10 gunluk surenin baslangici). -/
  orderDate                                          : SimpleDate
  /-- `m. 261/1`: Karar tarihinden itibaren 10 gun icinde icra istemi. -/
  executionRequest                                   : FilingEvent := .unknown
  /-- `m. 261/1`: Infaz istemi karari veren mahkemenin yargi cevresindeki yetkili
      icra dairesine mi yapildi? -/
  filedAtCompetentEnforcementOfficeM261_1            : TriBool := .unknown
  /-- `m. 261/1`: Yetkisiz icra dairesine basvuru halinde 10 gunluk surenin dolup
      dolmadigini denetlemek icin istege bagli kontrol tarihi (`none` ise basvuru
      tarihi esas alinir). -/
  executionRequestCheckAsOf                          : Option SimpleDate := none
  /-- `m. 264/1`: Ihtiyati haciz alacaklinin huzurunda mi icra edildi?
      `.yes` = huzurda icra (icra tarihinden 7 gun), `.no` = giyapta icra
      (tutanak teblig tarihinden 7 gun), `.unknown` = belirsiz (`.undet`). -/
  executedInCreditorPresence                         : TriBool := .unknown
  /-- Ihtiyati haczin icra edildigi tarih. -/
  executionDate                                      : Option SimpleDate := none
  /-- Giyapta icrada haciz tutanaginin alacakliya teblig edildigi tarih. -/
  recordServiceDate                                  : Option SimpleDate := none
  /-- `m. 264/1`: Tamamlama merasimi turu (takip talebi veya dava). -/
  complementaryAction                                : ComplementaryActionKind := .unknown
  /-- `m. 264/1`: 7 gunluk tamamlama merasimi basvurusu. -/
  complementaryFiling                                : FilingEvent := .unknown
  /-- 6325 m. 18/A-16: zorunlu arabuluculukta arabuluculuk burosuna basvuru tarihi (varsa). -/
  mediationStartDate                                 : Option SimpleDate := none
  /-- 6325 m. 18/A-16: arabuluculuk son tutanaginin duzenlendigi tarih (varsa). -/
  mediationFinalMinutesDate                          : Option SimpleDate := none
  /-- `m. 264/2`: Borclu odeme emrine itiraz etti mi? -/
  debtorObjectedToPaymentOrder                       : TriBool := .unknown
  /-- `m. 264/2`: Itirazin alacakliya teblig tarihi. -/
  objectionServiceDate                               : Option SimpleDate := none
  /-- `m. 264/2`: Itiraza karsi secilen yol (icra mahkemesinden kaldirma / genel mahkemede dava). -/
  objectionResponseKind                              : ObjectionResponseKind := .unknown
  /-- `m. 264/2`: Itirazin tebliginden itibaren 7 gunluk basvuru. -/
  objectionResponseFiling                            : FilingEvent := .unknown
  /-- `m. 264/2`: Icra mahkemesi itirazin kaldirilmasi talebini reddetti mi? -/
  enforcementCourtRejectedRemoval                    : TriBool := .unknown
  /-- `m. 264/2`: Ret kararinin tefhim veya teblig tarihi. -/
  removalRejectionNoticeDate                         : Option SimpleDate := none
  /-- `m. 264/2`: Ret kararindan itibaren 7 gun icinde acilan dava. -/
  postRejectionLawsuitFiling                         : FilingEvent := .unknown
  /-- `m. 264/3-4`: Esas davasinin veya itirazin iptali davasinin sonucu. -/
  meritsOutcome                                      : MeritsOutcome := .unknown
  /-- `m. 264/3`: Esas hakkindaki kararin teblig tarihi. -/
  judgmentNoticeDate                                 : Option SimpleDate := none
  /-- `m. 264/3`: Kararin tebliginden itibaren 1 ay icinde icra takibi talebi. -/
  postJudgmentTrackingFiling                         : FilingEvent := .unknown
  /-- `m. 264/5` (1. kanuni hal): Odeme emrine suresinde itiraz edilmedi ve itiraz suresi doldu. -/
  objectionPeriodExpiredWithoutObjectionM264_5       : TriBool := .unknown
  /-- `m. 264/5` (2. kanuni hal): Icra mahkemesince itiraz KESIN olarak kaldirildi
      (gecici kaldirma veya derdest inceleme yetmez). -/
  objectionDefinitivelyRemovedByEnforcementCourtM264_5 : TriBool := .unknown
  /-- `m. 264/5` (3. kanuni hal): Mahkemece itiraz iptal edildi. -/
  objectionAnnulledByMeritsCourtM264_5               : TriBool := .unknown
  /-- `m. 264/4`: Ek dusme sebepleri. -/
  lapseTriggers                                      : LapseTriggersM264_4 := {}
  deriving DecidableEq, Repr

/-- Ihtiyati haczin tamamlama yasam dongusundeki hukuki durumu. -/
inductive AttachmentLifecycleStatus where
  | activeProvisional
  | convertedToDefinitiveSeizure
  | lapsedOrVoid
  | undetermined
  deriving DecidableEq, Repr

/-- Tamamlama yasam dongusu ayrintili degerlendirme ciktisi. -/
structure LifecycleEvaluation where
  stage1Verdict        : Verdict
  stage2Verdict        : Verdict
  stage2bVerdict       : Verdict
  stage3Verdict        : Verdict
  lapseVerdict         : Verdict
  overallVerdict       : Verdict
  lifecycleStatus      : AttachmentLifecycleStatus
  convertsToIcraiHaciz : Bool
  deriving DecidableEq

/-- Yasam dongusundeki tum asamalarin ana tarih zinciri:
    `orderDate <= execReq <= executionDate <= recordServiceDate <= complementaryFiling
     <= objectionServiceDate <= objectionResponseFiling <= removalRejectionNoticeDate
     <= postRejectionLawsuitFiling <= judgmentNoticeDate <= postJudgmentTrackingFiling`. -/
def lifecycleMainDateChain (inp : ComplementaryLifecycleInput) : List (Option SimpleDate) :=
  [ some inp.orderDate,
    inp.executionRequest.eventDate?,
    inp.executionDate,
    inp.recordServiceDate,
    inp.complementaryFiling.eventDate?,
    inp.objectionServiceDate,
    inp.objectionResponseFiling.eventDate?,
    inp.removalRejectionNoticeDate,
    inp.postRejectionLawsuitFiling.eventDate?,
    inp.judgmentNoticeDate,
    inp.postJudgmentTrackingFiling.eventDate? ]

/-- `m. 264/4` islemden kaldirma ve yenileme tarihlerinin takvim gecerliligi ve
    dava/hukum/yenileme kronolojisi denetimi: `judgmentNoticeDate` mevcutsa ayni davanin
    islemden kaldirilma ve yenileme tarihleri hukum teblig tarihinden sonra olamaz. -/
def docketDatesValid (inp : ComplementaryLifecycleInput) : Bool :=
  let l := inp.lapseTriggers
  let allValid :=
    optDateValid l.fileRemovedFromDocketDate &&
    optDateValid l.docketRenewalDate &&
    optDateValid l.docketRenewalCheckAsOf
  let beforeJudgment :=
    match inp.judgmentNoticeDate with
    | none       => true
    | some jDate =>
        let remBeforeJ :=
          match l.fileRemovedFromDocketDate with
          | none         => true
          | some remDate => dateLe remDate jDate
        let renBeforeJ :=
          match l.docketRenewalDate with
          | none         => true
          | some renDate => dateLe renDate jDate
        remBeforeJ && renBeforeJ
  let chronOk :=
    beforeJudgment &&
    match l.fileRemovedFromDocketDate with
    | none         => true
    | some remDate =>
        let afterComp :=
          match inp.complementaryFiling with
          | .filedOn cfDate => dateLe cfDate remDate
          | _               => true
        let afterObjResp :=
          match inp.objectionResponseFiling with
          | .filedOn rfDate =>
              if inp.objectionResponseKind == .lawsuitAtGeneralCourt then
                dateLe rfDate remDate
              else
                true
          | _ => true
        let afterPostRej :=
          match inp.postRejectionLawsuitFiling with
          | .filedOn prDate => dateLe prDate remDate
          | _               => true
        let beforeRenewal :=
          match l.docketRenewalDate with
          | none         => true
          | some renDate => dateLe remDate renDate
        let beforeCheck :=
          match l.docketRenewalCheckAsOf with
          | none      => true
          | some asOf => dateLe remDate asOf
        afterComp && afterObjResp && afterPostRej && beforeRenewal && beforeCheck
  allValid && chronOk

/-- `m. 261/1` istege bagli kontrol tarihinin (`executionRequestCheckAsOf`) takvim
    gecerliligi ve karar/basvuru tarihiyle kronoloji denetimi. -/
def stage1CheckDateValid (inp : ComplementaryLifecycleInput) : Bool :=
  match inp.executionRequestCheckAsOf with
  | none      => true
  | some asOf =>
      isValidSimpleDate asOf &&
      dateLe inp.orderDate asOf &&
      match inp.executionRequest.eventDate? with
      | none   => true
      | some d => dateLe d asOf

/-- Tum asamalar (mevcut takip ve derdest dava kipinde dahi) icin tam takvim gecerliligi
    ve asama-arasi kronolojik sira denetimi. -/
def lifecycleChronologyAndDatesValid (inp : ComplementaryLifecycleInput) : Bool :=
  isMonotonicOptionDates (lifecycleMainDateChain inp) &&
  docketDatesValid inp &&
  stage1CheckDateValid inp

/-- Asama 1 (`2004 IIK m. 261/1`): Karar tarihinden itibaren 10 gun icinde karari veren
    mahkemenin yargi cevresindeki yetkili icra dairesinden infaz isteme zorunlulugu;
    aksi halde ihtiyati haciz kendiliginden kalkar.
    Yetkisiz icra dairesine yapilan basvuru (`filedAtCompetentEnforcementOfficeM261_1 = .no`)
    yetkili daireye yapilmis gecerli icra talebi sayilmaz; ancak 10 gunluk sure henuz
    dolmadiysa (basvuru tarihi veya `checkAsOf` 10 gunluk siniri asmadiysa) ihtiyati haciz
    henuz kendiliginden kalkmaz (`.undet`); 10 gunluk sure asildiginda kesin `.viol` olur. -/
def evalStage1ExecutionM261
    (orderDate : SimpleDate)
    (executionRequest : FilingEvent)
    (filedAtCompetentEnforcementOfficeM261_1 : TriBool := .unknown)
    (checkAsOf : Option SimpleDate := none) : Verdict :=
  let rawDeadline := addDays orderDate 10
  let vDeadline :=
    evalIikM19Deadline
      orderDate
      rawDeadline
      executionRequest
      "iik2004_m261_1_execution_request_unknown"
      "iik2004_m261_1_invalid_calendar_date"
      "iik2004_m261_1_request_before_order_date"
      "iik2004_m261_1_calendar_out_of_coverage"
      "iik2004_m261_1_ten_day_execution_request_lapsed"
  let checkValidAndChron :=
    match checkAsOf with
    | none      => true
    | some asOf =>
        isValidSimpleDate asOf &&
        dateLe orderDate asOf &&
        match executionRequest.eventDate? with
        | none   => true
        | some d => dateLe d asOf
  if !checkValidAndChron then
    Verdict.mkUndet (.missingFact "iik2004_m261_1_invalid_or_inverted_check_date")
  else
    match executionRequest with
    | .filedOn d =>
        if !isValidSimpleDate orderDate || !isValidSimpleDate rawDeadline ||
           !isValidSimpleDate d || !dateLe orderDate d then
          vDeadline
        else
          match filedAtCompetentEnforcementOfficeM261_1 with
          | .yes =>
              vDeadline
          | .unknown =>
              Verdict.and vDeadline
                (Verdict.mkUndet (.missingFact "iik2004_m261_1_competent_office_unknown"))
          | .no =>
              let evalDate := checkAsOf.getD d
              evalIikM19Deadline
                orderDate
                rawDeadline
                (.notFiled evalDate)
                "iik2004_m261_1_incompetent_enforcement_office"
                "iik2004_m261_1_invalid_calendar_date"
                "iik2004_m261_1_request_before_order_date"
                "iik2004_m261_1_calendar_out_of_coverage"
                "iik2004_m261_1_ten_day_execution_request_lapsed"
    | .notFiled _ | .unknown =>
        vDeadline

/-- `IIK m. 264/1` 7 gunluk tamamlama suresinin baslangic tarihini `executedInCreditorPresence`
    durumuna gore secer (`.yes` -> icra tarihi; `.no` -> tutanak teblig tarihi; `.unknown` -> `none`). -/
def stage2TriggerDate (inp : ComplementaryLifecycleInput) : Option SimpleDate :=
  match inp.executedInCreditorPresence with
  | .yes     => inp.executionDate
  | .no      => inp.recordServiceDate
  | .unknown => none

/-- `IIK m. 264/1` yerel kronoloji yardimcisi. -/
def stage2ChronologyValid (inp : ComplementaryLifecycleInput) : Bool :=
  isMonotonicOptionDates
    [ some inp.orderDate,
      inp.executionRequest.eventDate?,
      inp.executionDate,
      inp.recordServiceDate ]

/-- 6325 m. 18/A-16: m. 264/1'deki dava acma suresi arabuluculuk burosuna basvurudan son
    tutanaga kadar islemez. Ham son gun uzerine durulan gun eklenir; arabuluculuk tatil
    uzamasi icindeki gunlerde basladiysa tatil sonrasi son gun esas alinir; sure dolduktan
    sonra baslayan arabuluculuk suresi diriltmez. -/
def m264_1SuspendedRawDeadline (trigger mediationStart mediationEnd : SimpleDate)
    (eve : EveRule := .noRoll) : SimpleDate :=
  let baseRaw := addDays trigger 7
  let baseDeadline := nextBusinessDay baseRaw [] eve
  if dateLt mediationEnd trigger || dateLt baseDeadline mediationStart then
    baseRaw
  else
    let effectiveStart := if dateLe trigger mediationStart then mediationStart else trigger
    let suspDays := toEpochDay mediationEnd - toEpochDay effectiveStart
    let anchorEnd := if dateLt baseRaw effectiveStart then baseDeadline else baseRaw
    addDays anchorEnd suspDays

/-- m. 264/1 sure degerlendirmesi, arabuluculuk durmasi dahil. Durma metni "dava acma suresi"
    dedigi icin takip talebinde durmanin uygulanmasi belirsizdir: durmasiz suresinde ise
    `.sat`, yalniz durmayla suresinde ise `.undet`. -/
def evalM264_1Deadline (inp : ComplementaryLifecycleInput) (trig : SimpleDate) : Verdict :=
  let eval (raw : SimpleDate) : Verdict :=
    evalIikM19Deadline
      trig
      raw
      inp.complementaryFiling
      "iik2004_m264_1_complementary_filing_unknown"
      "iik2004_m264_1_invalid_calendar_date"
      "iik2004_m264_1_filing_before_trigger"
      "iik2004_m264_1_calendar_out_of_coverage"
      "iik2004_m264_1_seven_day_complementary_filing_void"
  match inp.mediationStartDate, inp.mediationFinalMinutesDate with
  | none, none => eval (addDays trig 7)
  | some s, some f =>
      if !(isValidSimpleDate s && isValidSimpleDate f && dateLe s f) then
        Verdict.mkUndet (.missingFact "huak6325_m18A_16_gecersiz_arabuluculuk_tarihleri")
      else
        let early := eval (m264_1SuspendedRawDeadline trig s f)
        -- Arefe okumasi durmanin baglandigi temel son gunu de oteler.
        let suspended :=
          if early.status == .viol &&
              (eval (m264_1SuspendedRawDeadline trig s f .roll)).status != .viol then
            Verdict.mkHalfDayEveUndet
          else early
        if inp.complementaryAction == .mainLawsuit then
          suspended
        else if (eval (addDays trig 7)).status == .sat then
          Verdict.mkSat
        else if suspended.status == .sat then
          Verdict.mkUndet (.openTexture (.custom "huak6325_m18A_16_takip_talebinde_durma_okumasi"))
        else
          suspended
  | _, _ =>
      Verdict.mkUndet (.missingFact "huak6325_m18A_16_arabuluculuk_tarihi_eksik")

/-- Asama 2 (`2004 IIK m. 264/1`): Dava veya takip oncesi alinan ihtiyati hacizde
    icra (huzurda) veya tutanak tebligi (giyapta) tarihinden itibaren 7 gun icinde
    takip talebinde bulunma veya dava acma zorunlulugu. -/
def evalStage2ComplementaryM264_1 (inp : ComplementaryLifecycleInput) : Verdict :=
  if inp.context != .beforeSuitOrTracking then
    Verdict.mkSat
  else if !stage2ChronologyValid inp then
    Verdict.mkUndet (.missingFact "iik2004_m264_1_invalid_or_inconsistent_chronology")
  else
    match inp.executedInCreditorPresence with
    | .unknown =>
        Verdict.mkUndet (.missingFact "iik2004_m264_1_creditor_presence_unknown")
    | .yes | .no =>
        match stage2TriggerDate inp with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m264_1_trigger_date_unknown")
        | some trig =>
            let vDeadline := evalM264_1Deadline inp trig
            let vAction :=
              match inp.complementaryAction with
              | .trackingRequest | .mainLawsuit => Verdict.mkSat
              | .unknown => Verdict.mkUndet (.missingFact "iik2004_m264_1_complementary_action_unknown")
            Verdict.and vDeadline vAction

/-- Mevcut bir icra takibi yolunun etkin olup olmadigini belirler (`m. 264/2` & `m. 264/5`). -/
def isTrackingPath (inp : ComplementaryLifecycleInput) : Bool :=
  (inp.context == .duringPendingTracking) ||
  (inp.context == .beforeSuitOrTracking && inp.complementaryAction == .trackingRequest)

/-- Mevcut icra takibine yapilan itiraz uzerine `m. 264/2` kapsaminda genel mahkemede
    itirazin iptali davasi acilip acilmadigini belirler. Bu davada kazanilan hukum
    mevcut takibi devam ettirir ve `m. 264/5` uyarinca haczi kesinlestirir; `m. 264/3`
    kapsaminda 1 ay icinde yeniden takip talebi gerektirmez. -/
def isM264_2AnnulmentSuitPath (inp : ComplementaryLifecycleInput) : Bool :=
  isTrackingPath inp && inp.debtorObjectedToPaymentOrder == .yes &&
  (inp.objectionResponseKind == .lawsuitAtGeneralCourt ||
    (inp.objectionResponseKind == .removalAtEnforcementCourt &&
     inp.enforcementCourtRejectedRemoval == .yes))

/-- Asama 2b (`2004 IIK m. 264/2`): Takip yolunda borclu odeme emrine itiraz ederse
    alacakli itirazin tebliginden itibaren 7 gun icinde icra mahkemesinden itirazin
    kaldirilmasini istemeli veya mahkemede dava acmalidir; kaldirma talebi reddedilirse
    kararin tefhim/tebliginden itibaren 7 gun icinde dava acilmalidir. -/
def evalStage2bObjectionResponseM264_2 (inp : ComplementaryLifecycleInput) : Verdict :=
  if !isTrackingPath inp then
    Verdict.mkSat
  else
    match inp.debtorObjectedToPaymentOrder with
    | .no =>
        Verdict.mkSat
    | .unknown =>
        Verdict.mkUndet (.missingFact "iik2004_m264_2_payment_order_objection_status_unknown")
    | .yes =>
        match inp.objectionServiceDate with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m264_2_objection_service_date_unknown")
        | some objDate =>
            let orderChronOk :=
              isMonotonicOptionDates
                [ some inp.orderDate,
                  inp.complementaryFiling.eventDate?,
                  some objDate ]
            if !orderChronOk then
              Verdict.mkUndet (.missingFact "iik2004_m264_2_inconsistent_objection_chronology")
            else
              let vRespDeadline :=
                evalIikM19Deadline
                  objDate
                  (addDays objDate 7)
                  inp.objectionResponseFiling
                  "iik2004_m264_2_objection_response_unknown"
                  "iik2004_m264_2_invalid_calendar_date"
                  "iik2004_m264_2_response_before_objection_service"
                  "iik2004_m264_2_calendar_out_of_coverage"
                  "iik2004_m264_2_seven_day_objection_response_void"
              let vRespKind :=
                match inp.objectionResponseKind with
                | .removalAtEnforcementCourt | .lawsuitAtGeneralCourt => Verdict.mkSat
                | .unknown =>
                    Verdict.mkUndet (.missingFact "iik2004_m264_2_objection_response_kind_unknown")
              let vPostRej :=
                match inp.objectionResponseKind with
                | .lawsuitAtGeneralCourt | .unknown => Verdict.mkSat
                | .removalAtEnforcementCourt =>
                    match inp.enforcementCourtRejectedRemoval with
                    | .no => Verdict.mkSat
                    | .unknown =>
                        Verdict.mkUndet (.missingFact "iik2004_m264_2_removal_ruling_status_unknown")
                    | .yes =>
                        match inp.removalRejectionNoticeDate with
                        | none =>
                            Verdict.mkUndet (.missingFact "iik2004_m264_2_removal_rejection_date_unknown")
                        | some rejDate =>
                            let rejChronOk :=
                              isMonotonicOptionDates
                                [ some objDate,
                                  inp.objectionResponseFiling.eventDate?,
                                  some rejDate ]
                            if !rejChronOk then
                              Verdict.mkUndet (.missingFact "iik2004_m264_2_inconsistent_rejection_chronology")
                            else
                              evalIikM19Deadline
                                rejDate
                                (addDays rejDate 7)
                                inp.postRejectionLawsuitFiling
                                "iik2004_m264_2_post_rejection_suit_unknown"
                                "iik2004_m264_2_invalid_calendar_date"
                                "iik2004_m264_2_suit_before_rejection_notice"
                                "iik2004_m264_2_calendar_out_of_coverage"
                                "iik2004_m264_2_seven_day_post_rejection_suit_void"
              Verdict.andAll [vRespDeadline, vRespKind, vPostRej]

/-- Asama 3 (`IIK m. 264/3`) 1 aylik ilam sonrasi takip zorunlulugu YALNIZ henuz bir
    icra takibi bulunmayan hallerde dogar:
    - Derdest dava sirasinda alinan ihtiyati haciz (`duringPendingSuit`), VEYA
    - `m. 264/1` uyarinca dogrudan esas davasi acilarak tamamlanan ihtiyati haciz.
    Mevcut icra takibi uzerinde `m. 264/2` uyarinca acilan itirazin iptali davasi
    bu kapiya tabi degildir; kazanildiginda mevcut takip devam eder ve `m. 264/5` ile
    kesin hacze donusur. -/
def requiresPostJudgmentStage3 (inp : ComplementaryLifecycleInput) : Bool :=
  (inp.context == .duringPendingSuit) ||
  (inp.context == .beforeSuitOrTracking && inp.complementaryAction == .mainLawsuit)

/-- Asama 3 (`2004 IIK m. 264/3`): Dava sirasinda veya `m. 264/1` uyarinca dogrudan
    acilan esas davasinda verilen hukum teblig edildikten sonra 1 ay (`addMonthsClamped`)
    icinde icra takibi talebinde bulunma zorunlulugu.
    Mevcut takip uzerindeki `m. 264/2` itirazin iptali davasinda yeni takip istenmez;
    ancak alacaklinin bu davayi kaybetmesi (`creditorLost`) `m. 264/4` geregi haczi
    hukumsuz kilar. -/
def evalStage3PostJudgmentM264_3 (inp : ComplementaryLifecycleInput) : Verdict :=
  if requiresPostJudgmentStage3 inp then
    match inp.meritsOutcome with
    | .creditorLost =>
        Verdict.mkViol "iik2004_m264_4_creditor_lost_main_suit_void"
    | .pending =>
        Verdict.mkSat
    | .unknown =>
        Verdict.mkUndet (.missingFact "iik2004_m264_3_merits_outcome_unknown")
    | .creditorWon =>
        match inp.judgmentNoticeDate with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m264_3_judgment_notice_date_unknown")
        | some jDate =>
            if !isMonotonicOptionDates
                [ some inp.orderDate,
                  inp.executionRequest.eventDate?,
                  inp.executionDate,
                  inp.recordServiceDate,
                  inp.complementaryFiling.eventDate?,
                  some jDate ] then
              Verdict.mkUndet (.missingFact "iik2004_m264_3_inconsistent_judgment_chronology")
            else
              evalIikM19Deadline
                jDate
                (addMonthsClamped jDate 1)
                inp.postJudgmentTrackingFiling
                "iik2004_m264_3_post_judgment_tracking_unknown"
                "iik2004_m264_3_invalid_calendar_date"
                "iik2004_m264_3_tracking_before_judgment_notice"
                "iik2004_m264_3_calendar_out_of_coverage"
                "iik2004_m264_3_one_month_post_judgment_tracking_void"
  else if isM264_2AnnulmentSuitPath inp && inp.meritsOutcome == .creditorLost then
    Verdict.mkViol "iik2004_m264_4_creditor_lost_annulment_suit_void"
  else
    Verdict.mkSat

/-- Tekil `m. 264/4` dusme sebebi yardimcisi: `.no` = gerceklesmedi (`.sat`),
    `.yes` = gerceklesti (`.viol`), `.unknown` = belirsiz (`.undet`). -/
def evalNoLapseFlag (missingCode violCode : String) : TriBool → Verdict
  | .no      => Verdict.mkSat
  | .yes     => Verdict.mkViol violCode
  | .unknown => Verdict.mkUndet (.missingFact missingCode)

/-- `2004 IIK m. 264/4` islemden kaldirilan dava dosyasinin 1 ay icinde yenilenmemesi
    denetimi: istege bagli tarih alanlari (`fileRemovedFromDocketDate`, `docketRenewalDate`,
    `docketRenewalCheckAsOf`) verilmisse `addMonthsClamped ... 1` + `IIK m. 19` + `2429`
    takvim korumasiyla hesaplanir; tarihler verilmediyse `suitFileRemovedNotRenewedInOneMonth`
    bayragi degerlendirilir. -/
def evalDocketRenewalLapseM264_4 (l : LapseTriggersM264_4) : Verdict :=
  if !(optDateValid l.fileRemovedFromDocketDate &&
       optDateValid l.docketRenewalDate &&
       optDateValid l.docketRenewalCheckAsOf) then
    Verdict.mkUndet (.missingFact "iik2004_m264_4_invalid_docket_date")
  else if l.suitFileRemovedNotRenewedInOneMonth == .yes then
    Verdict.mkViol "iik2004_m264_4_unrenewed_removed_file_void"
  else
    match l.fileRemovedFromDocketDate with
    | none =>
        evalNoLapseFlag
          "iik2004_m264_4_removed_file_renewal_unknown"
          "iik2004_m264_4_unrenewed_removed_file_void"
          l.suitFileRemovedNotRenewedInOneMonth
    | some remDate =>
        match l.docketRenewalDate with
        | some renDate =>
            evalIikM19Deadline
              remDate
              (addMonthsClamped remDate 1)
              (.filedOn renDate)
              "iik2004_m264_4_removed_file_renewal_unknown"
              "iik2004_m264_4_invalid_docket_date"
              "iik2004_m264_4_renewal_before_removal"
              "iik2004_m264_4_calendar_out_of_coverage"
              "iik2004_m264_4_unrenewed_removed_file_void"
        | none =>
            match l.docketRenewalCheckAsOf with
            | some asOf =>
                evalIikM19Deadline
                  remDate
                  (addMonthsClamped remDate 1)
                  (.notFiled asOf)
                  "iik2004_m264_4_removed_file_renewal_unknown"
                  "iik2004_m264_4_invalid_docket_date"
                  "iik2004_m264_4_check_before_removal"
                  "iik2004_m264_4_calendar_out_of_coverage"
                  "iik2004_m264_4_unrenewed_removed_file_void"
            | none =>
                evalNoLapseFlag
                  "iik2004_m264_4_removed_file_renewal_unknown"
                  "iik2004_m264_4_unrenewed_removed_file_void"
                  l.suitFileRemovedNotRenewedInOneMonth

/-- `2004 IIK m. 264/4` dusme ve hukumsuzluk sebeplerinin toplu denetimi. -/
def evalLapseTriggersM264_4 (l : LapseTriggersM264_4) : Verdict :=
  Verdict.andAll [
    evalNoLapseFlag "iik2004_m264_4_waiver_status_unknown" "iik2004_m264_4_waived_void"
      l.waivedTrackingOrSuit,
    evalNoLapseFlag "iik2004_m264_4_tracking_expiry_unknown" "iik2004_m264_4_tracking_expired_void"
      l.trackingFileExpired,
    evalDocketRenewalLapseM264_4 l,
    evalNoLapseFlag "iik2004_m264_4_lost_suit_status_unknown" "iik2004_m264_4_lost_suit_void"
      l.lostMainSuit
  ]

/-- Yasam dongusu kaydinda fiilen baslatilmis bir icra takibi olup olmadigini belirler.
    - `duringPendingTracking`: mevcut takip zaten derdesttir.
    - `beforeSuitOrTracking` + `trackingRequest`: 7 gunluk takip talebi fiilen yapilmis olmalidir.
    - Dava yolu (`duringPendingSuit` veya `mainLawsuit`): esas davasi alacakli lehine
      sonuclanmis ve ilam sonrasi takip talebi (`postJudgmentTrackingFiling`) fiilen
      yapilmis olmalidir; derdest esas davasinda henuz baslatilmis takip yoktur. -/
def hasInitiatedTracking (inp : ComplementaryLifecycleInput) : Bool :=
  (inp.context == .duringPendingTracking) ||
  (inp.context == .beforeSuitOrTracking &&
    inp.complementaryAction == .trackingRequest &&
    inp.complementaryFiling.isFiled) ||
  (requiresPostJudgmentStage3 inp &&
    inp.meritsOutcome == .creditorWon &&
    inp.postJudgmentTrackingFiling.isFiled)

/-- `2004 IIK m. 264/5` 1. kanuni halin olgu tutarliligi:
    takip baslatilmis olmali ve borclu odeme emrine itiraz etmemis olmalidir. -/
def conversionGround1ConsistentM264_5 (inp : ComplementaryLifecycleInput) : Bool :=
  hasInitiatedTracking inp && inp.debtorObjectedToPaymentOrder != .yes

/-- `2004 IIK m. 264/5` 2. kanuni halin olgu tutarliligi:
    takip yolunda borclu itiraz etmis, icra mahkemesinden kaldirma yoluna gidilmis
    ve icra mahkemesi kaldirma talebini reddetmemis olmalidir. -/
def conversionGround2ConsistentM264_5 (inp : ComplementaryLifecycleInput) : Bool :=
  hasInitiatedTracking inp &&
  isTrackingPath inp &&
  inp.debtorObjectedToPaymentOrder == .yes &&
  inp.objectionResponseKind == .removalAtEnforcementCourt &&
  inp.enforcementCourtRejectedRemoval != .yes

/-- `2004 IIK m. 264/5` 3. kanuni halin olgu tutarliligi:
    takip yolunda borclu itiraz etmis, itirazin iptali davasi yoluna gidilmis
    ve mahkeme davayi alacakli lehine sonuclandirmis (`creditorWon`) olmalidir. -/
def conversionGround3ConsistentM264_5 (inp : ComplementaryLifecycleInput) : Bool :=
  hasInitiatedTracking inp &&
  isM264_2AnnulmentSuitPath inp &&
  inp.meritsOutcome == .creditorWon

/-- `2004 IIK m. 264/5` donusme bayraklarinin diger yasam dongusu olgulariyla
    tutarliligini denetler. Herhangi bir kanuni donusme bayragi `.yes` isaretlenmis
    ancak ilgili olgusal onkosul saglanmiyorsa celiskili kayit `.undet` doner ve
    asla `.convertedToDefinitiveSeizure` uretmez. -/
def evalConversionConsistencyM264_5 (inp : ComplementaryLifecycleInput) : Verdict :=
  let v1 :=
    if inp.objectionPeriodExpiredWithoutObjectionM264_5 == .yes &&
       !conversionGround1ConsistentM264_5 inp then
      Verdict.mkUndet (.missingFact "iik2004_m264_5_inconsistent_no_objection_expiry_claim")
    else
      Verdict.mkSat
  let v2 :=
    if inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 == .yes &&
       !conversionGround2ConsistentM264_5 inp then
      Verdict.mkUndet (.missingFact "iik2004_m264_5_inconsistent_definitive_removal_claim")
    else
      Verdict.mkSat
  let v3 :=
    if inp.objectionAnnulledByMeritsCourtM264_5 == .yes &&
       !conversionGround3ConsistentM264_5 inp then
      Verdict.mkUndet (.missingFact "iik2004_m264_5_inconsistent_annulment_claim")
    else
      Verdict.mkSat
  Verdict.andAll [v1, v2, v3]

/-- `2004 IIK m. 264/5` kesin icrai hacze donusme kosulu:
    Yalniz kanunda sayilan uc acik halden en az biri `.yes` ve ilgili takip/dava yolu
    ile diger olgularla tam tutarli ise donusme tetiklenir:
    1. Takip baslatilmis ve odeme emrine itiraz edilmeden sure dolmus olmasi,
    2. Borclu itiraz etmisken icra mahkemesince itirazin KESIN olarak kaldirilmasi,
    3. Borclu itiraz etmisken itirazin iptali davasinin alacakli lehine sonuclanmasi.
    Salt `debtorObjected = .no`, `enforcementCourtRejectedRemoval = .no` (gecici kaldirma
    veya derdest inceleme) ya da `meritsOutcome = .creditorWon` tek basina donusme uretmez. -/
def conversionTriggerMetM264_5 (inp : ComplementaryLifecycleInput) : Bool :=
  (inp.objectionPeriodExpiredWithoutObjectionM264_5 == .yes &&
    conversionGround1ConsistentM264_5 inp) ||
  (inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 == .yes &&
    conversionGround2ConsistentM264_5 inp) ||
  (inp.objectionAnnulledByMeritsCourtM264_5 == .yes &&
    conversionGround3ConsistentM264_5 inp)

/-- `2004 IIK m. 261/1` ve `m. 264/1-5` tam tamamlama yasam dongusu degerlendiricisi.
    Herhangi bir asamada takvim disi tarih veya asama-arasi kronoloji tersligi varsa
    sonuc dogrudan `.undet` / `.undetermined` doner (asla `.viol` veya `.convertedToDefinitiveSeizure`
    uretmez). `m. 264/5` donusme bayraklari diger olgularla celisiyorsa sonuc yine
    `.undet` / `.undetermined` doner. -/
def evalComplementaryLifecycle (inp : ComplementaryLifecycleInput) : LifecycleEvaluation :=
  let v1     := evalStage1ExecutionM261 inp.orderDate inp.executionRequest
                  inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf
  let v2     := evalStage2ComplementaryM264_1 inp
  let v2b    := evalStage2bObjectionResponseM264_2 inp
  let v3     := evalStage3PostJudgmentM264_3 inp
  let vLapse := evalLapseTriggersM264_4 inp.lapseTriggers
  let vConv  := evalConversionConsistencyM264_5 inp
  if !lifecycleChronologyAndDatesValid inp then
    let vChron := Verdict.mkUndet (.missingFact "iik2004_lifecycle_invalid_date_or_cross_stage_chronology")
    { stage1Verdict        := v1
      stage2Verdict        := v2
      stage2bVerdict       := v2b
      stage3Verdict        := v3
      lapseVerdict         := vLapse
      overallVerdict       := vChron
      lifecycleStatus      := .undetermined
      convertsToIcraiHaciz := false }
  else
    let overall := Verdict.andAll [v1, v2, v2b, v3, vLapse, vConv]
    let converts := (overall.status == .sat) && conversionTriggerMetM264_5 inp
    let lStatus : AttachmentLifecycleStatus :=
      match overall.status with
      | .viol  => .lapsedOrVoid
      | .undet => .undetermined
      | .conf  => .undetermined
      | .sat   => if converts then .convertedToDefinitiveSeizure else .activeProvisional
    { stage1Verdict        := v1
      stage2Verdict        := v2
      stage2bVerdict       := v2b
      stage3Verdict        := v3
      lapseVerdict         := vLapse
      overallVerdict       := overall
      lifecycleStatus      := lStatus
      convertsToIcraiHaciz := converts }

/-! ### 5. Alt sistem 3: Ihtiyati haciz kararina itiraz ve kesin istinaf (`2004 IIK m. 265`) -/

/-- `IIK m. 265/1-2` itiraz eden kisi sifati. -/
inductive ObjectingParty where
  | debtor
  | thirdParty
  deriving DecidableEq, Repr

/-- `IIK m. 265/1-2` itiraz sebebi. -/
inductive ObjectionGround where
  | attachmentGrounds
  | courtVenue
  | security
  | meritsOrOther
  deriving DecidableEq, Repr

/-- `2004 IIK m. 265/1-2` itiraz girdisi.
    Tum sonuc belirleyici `TriBool` alanlari `.unknown` varsayilan degerindedir. -/
structure ObjectionInputM265 where
  party                                : ObjectingParty
  ground                               : ObjectionGround
  /-- `m. 265/1`: Ihtiyati haciz karari borclu dinlenmeden mi verildi? -/
  orderedWithoutHearingDebtor          : TriBool := .unknown
  /-- `m. 265/2`: Ucuncu kisinin menfaati ihlal ediliyor mu? -/
  thirdPartyInterestAffected           : TriBool := .unknown
  /-- `m. 265/2` (R3 koordinati): Menfaatin dolayli/sinirda olup olmadigi. -/
  thirdPartyBorderlineIndirectInterest : Bool := false
  /-- `m. 265/1`: Ihtiyati haciz borclunun huzurunda mi icra edildi?
      `.yes` = huzurda icra (icra tarihinden 7 gun), `.no` = giyapta icra
      (tutanak teblig tarihinden 7 gun), `.unknown` = belirsiz (`.undet`). -/
  executedInDebtorPresence             : TriBool := .unknown
  /-- Ihtiyati haczin icra tarihi. -/
  executionDate                        : Option SimpleDate := none
  /-- Borclunun yoklugunda icrada tutanagin teblig tarihi. -/
  recordServiceDate                    : Option SimpleDate := none
  /-- `m. 265/2`: Ucuncu kisinin ihtiyati haczi ogrendigi tarih. -/
  thirdPartyLearningDate               : Option SimpleDate := none
  /-- Itiraz basvurusu (`m. 265/1-2` 7 gunluk sure). -/
  objectionFiling                      : FilingEvent := .unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 265/1-2` itiraz girdisindeki tum tarihlerin takvim gecerliligi ve
    kronolojik sirasi denetimi. -/
def objectionDatesAndChronologyValid (inp : ObjectionInputM265) : Bool :=
  let allValid :=
    optDateValid inp.executionDate &&
    optDateValid inp.recordServiceDate &&
    optDateValid inp.thirdPartyLearningDate &&
    filingEventDateValid inp.objectionFiling
  let execBeforeService :=
    match inp.executionDate, inp.recordServiceDate with
    | some ed, some rsd => dateLe ed rsd
    | _, _              => true
  let execBeforeLearning :=
    match inp.executionDate, inp.thirdPartyLearningDate with
    | some ed, some ld => dateLe ed ld
    | _, _             => true
  allValid && execBeforeService && execBeforeLearning

/-- `2004 IIK m. 265/1-2` sinirli itiraz sebepleri kapisi:
    - Borclu: sebepler, mahkemenin yetkisi veya teminat.
    - Ucuncu kisi: yalniz sebepler veya teminat (`courtVenue` kesinlikle yasaktir). -/
def evalObjectionGroundM265 (party : ObjectingParty) (ground : ObjectionGround) : Verdict :=
  match party, ground with
  | .debtor, .attachmentGrounds     => Verdict.mkSat
  | .debtor, .courtVenue            => Verdict.mkSat
  | .debtor, .security              => Verdict.mkSat
  | .debtor, .meritsOrOther         => Verdict.mkViol "iik2004_m265_1_unenumerated_objection_ground"
  | .thirdParty, .attachmentGrounds => Verdict.mkSat
  | .thirdParty, .security          => Verdict.mkSat
  | .thirdParty, .courtVenue        => Verdict.mkViol "iik2004_m265_2_third_party_cannot_object_to_venue"
  | .thirdParty, .meritsOrOther     => Verdict.mkViol "iik2004_m265_2_unenumerated_objection_ground"

/-- `2004 IIK m. 265/1-2` itiraz ehliyeti / onkosul kapisi. -/
def evalObjectionStandingM265 (r : ProvisionalAttachmentReading) (inp : ObjectionInputM265) : Verdict :=
  match inp.party with
  | .debtor =>
      match inp.orderedWithoutHearingDebtor with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m265_1_debtor_was_heard_objection_barred"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m265_1_ex_parte_status_unknown")
  | .thirdParty =>
      match inp.thirdPartyInterestAffected with
      | .yes =>
          if r.thirdPartyDirectInterestOnly && inp.thirdPartyBorderlineIndirectInterest then
            Verdict.mkViol "iik2004_m265_2_indirect_interest_rejected"
          else
            Verdict.mkSat
      | .no =>
          Verdict.mkViol "iik2004_m265_2_third_party_no_affected_interest"
      | .unknown =>
          Verdict.mkUndet (.openTexture (.custom "iik2004_m265_2_ucuncu_kisi_menfaati"))

/-- `2004 IIK m. 265/1-2` 7 gunluk itiraz suresi degerlendiricisi (`IIK m. 19` +
    `Tatiller2429` takvim korumasi + tam tarih ve kronoloji denetimi). -/
def evalObjectionDeadlineM265 (inp : ObjectionInputM265) : Verdict :=
  if !objectionDatesAndChronologyValid inp then
    Verdict.mkUndet (.missingFact "iik2004_m265_invalid_date_or_chronology")
  else
    match inp.party with
    | .debtor =>
        match inp.executedInDebtorPresence with
        | .unknown =>
            Verdict.mkUndet (.missingFact "iik2004_m265_1_debtor_presence_unknown")
        | .yes =>
            match inp.executionDate with
            | none =>
                Verdict.mkUndet (.missingFact "iik2004_m265_1_execution_date_unknown")
            | some ed =>
                evalIikM19Deadline
                  ed
                  (addDays ed 7)
                  inp.objectionFiling
                  "iik2004_m265_1_objection_filing_unknown"
                  "iik2004_m265_1_invalid_calendar_date"
                  "iik2004_m265_1_objection_before_execution"
                  "iik2004_m265_1_calendar_out_of_coverage"
                  "iik2004_m265_1_seven_day_objection_expired"
        | .no =>
            match inp.recordServiceDate with
            | none =>
                Verdict.mkUndet (.missingFact "iik2004_m265_1_record_service_date_unknown")
            | some rsd =>
                evalIikM19Deadline
                  rsd
                  (addDays rsd 7)
                  inp.objectionFiling
                  "iik2004_m265_1_objection_filing_unknown"
                  "iik2004_m265_1_invalid_calendar_date"
                  "iik2004_m265_1_objection_before_service"
                  "iik2004_m265_1_calendar_out_of_coverage"
                  "iik2004_m265_1_seven_day_objection_expired"
    | .thirdParty =>
        match inp.thirdPartyLearningDate with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m265_2_learning_date_unknown")
        | some ld =>
            evalIikM19Deadline
              ld
              (addDays ld 7)
              inp.objectionFiling
              "iik2004_m265_2_objection_filing_unknown"
              "iik2004_m265_2_invalid_calendar_date"
              "iik2004_m265_2_objection_before_learning"
              "iik2004_m265_2_calendar_out_of_coverage"
              "iik2004_m265_2_seven_day_objection_expired"

/-- `2004 IIK m. 265/1-2` tam itiraz degerlendiricisi. -/
def evalObjectionM265 (r : ProvisionalAttachmentReading) (inp : ObjectionInputM265) : Verdict :=
  Verdict.andAll [
    evalObjectionStandingM265 r inp,
    evalObjectionGroundM265 inp.party inp.ground,
    evalObjectionDeadlineM265 inp
  ]

/-- `2004 IIK m. 265/5` itiraz kararina karsi kanun yolu secenegi. -/
inductive ObjectionRemedyKind where
  | istinafToBam
  | temyizToYargitay
  deriving DecidableEq, Repr

/-- `2004 IIK m. 265/5` kanun yolu degerlendirme ciktisi:
    Istinaf basvurusunun kabul edilebilirligi (`appealAdmissibility`) ile icranin
    durdurulmasi talebinin sonucu (`stayRequestResult`) ayri alanlarda izlenir;
    icranin durdurulmasinin istenmesi istinaf basvurusunu kabul edilemez kilmaz. -/
structure RemedyEvaluationM265_5 where
  /-- Kanun yolu basvurusunun kabul edilebilirligi (`istinafToBam` -> `.sat`,
      `temyizToYargitay` -> `.viol`). -/
  appealAdmissibility : Verdict
  /-- Icranin durdurulmasi talep edildiyse talebin sonucu (`none` = talep yok;
      `some (.viol)` = `m. 265/5 c. 3` geregi durdurma talebi reddedilir). -/
  stayRequestResult   : Option Verdict
  /-- BAM karari kesin midir? (`m. 265/5` uyarinca daima `true`). -/
  bamDecisionFinal    : Bool
  /-- Istinaf basvurusu ihtiyati haczin icrasini durdurur mu? (`m. 265/5 c. 3` geregi daima `false`). -/
  staysExecution      : Bool
  deriving DecidableEq

/-- `2004 IIK m. 265/5`: Itiraz kararina karsi istinaf yolu her halde aciktir
    (`appealAdmissibility = .sat`); BAM karari kesindir (temyiz edilemez: `.viol`)
    ve istinaf basvurusu ihtiyati haciz kararinin icrasini durdurmaz (`staysExecution = false`).
    Icranin durdurulmasi istenmisse yalniz durdurma talebi reddedilir (`stayRequestResult = some .viol`),
    istinaf basvurusunun kendisi kabul edilebilir kalir. -/
def evalObjectionRemedyM265_5 (remedy : ObjectionRemedyKind)
    (requestsExecutionStay : Bool := false) : RemedyEvaluationM265_5 :=
  let stayRes : Option Verdict :=
    if requestsExecutionStay then
      some (Verdict.mkViol "iik2004_m265_5_istinaf_does_not_stay_execution")
    else
      none
  match remedy with
  | .istinafToBam =>
      { appealAdmissibility := Verdict.mkSat
        stayRequestResult   := stayRes
        bamDecisionFinal    := true
        staysExecution      := false }
  | .temyizToYargitay =>
      { appealAdmissibility := Verdict.mkViol "iik2004_m265_5_bam_decision_final_no_temyiz"
        stayRequestResult   := stayRes
        bamDecisionFinal    := true
        staysExecution      := false }

/-! ### 6. Ic yardimci kanit lemmalari (`Verdict.and` / `Verdict.andAll`) -/

private theorem statusAnd_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    statusAnd a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [statusAnd]

private theorem statusAnd_eq_viol_left {a b : StatusTag} (ha : a = .viol) (hb : b ≠ .conf) :
    statusAnd a b = .viol := by
  subst ha; cases b <;> simp_all [statusAnd]

private theorem statusAnd_eq_viol_right {a b : StatusTag} (ha : a ≠ .conf) (hb : b = .viol) :
    statusAnd a b = .viol := by
  subst hb; cases a <;> simp_all [statusAnd]

private theorem statusAnd_ne_sat_left {a b : StatusTag} (ha : a ≠ .sat) :
    statusAnd a b ≠ .sat := by
  cases a <;> cases b <;> simp_all [statusAnd]

private theorem statusAnd_ne_sat_right {a b : StatusTag} (hb : b ≠ .sat) :
    statusAnd a b ≠ .sat := by
  cases a <;> cases b <;> simp_all [statusAnd]

private theorem ite_ne_conf (c : Bool) (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (if c then a else b).status ≠ .conf := by
  cases c <;> simp [ha, hb]

private theorem evalIikM19Deadline_ne_conf
    (t r : SimpleDate) (e : FilingEvent) (m i c o x : String) :
    (evalIikM19Deadline t r e m i c o x).status ≠ .conf := by
  unfold evalIikM19Deadline
  cases e <;> repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

private theorem evalMonetaryGate_ne_conf (m : TriBool) :
    (evalMonetaryGate m).status ≠ .conf := by
  cases m <;> simp [evalMonetaryGate, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalPledgeGate_ne_conf (r : ProvisionalAttachmentReading) (s d : TriBool) :
    (evalPledgeGate r s d).status ≠ .conf := by
  unfold evalPledgeGate
  cases s
  · dsimp only
    apply ite_ne_conf
    · simp [Verdict.mkViol]
    · cases d <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · simp [Verdict.mkSat]
  · simp [Verdict.mkUndet]

private theorem evalApproxProofGate_ne_conf (r : ProvisionalAttachmentReading) (p : TriBool) (b : Bool) :
    (evalApproxProofGate r p b).status ≠ .conf := by
  unfold evalApproxProofGate
  cases p
  · dsimp only
    apply ite_ne_conf <;> simp [Verdict.mkSat, Verdict.mkViol]
  · simp [Verdict.mkViol]
  · simp [Verdict.mkUndet]

private theorem evalUnmaturedProng2_ne_conf (p a : TriBool) :
    (evalUnmaturedProng2M257_2_2 p a).status ≠ .conf := by
  unfold evalUnmaturedProng2M257_2_2
  cases p <;> cases a <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

private theorem evalUnmaturedGrounds_ne_conf (d p a : TriBool) :
    (evalUnmaturedGroundsM257_2 d p a).status ≠ .conf := by
  unfold evalUnmaturedGroundsM257_2
  cases d <;> cases p <;> cases a <;>
    simp [evalUnmaturedProng2M257_2_2, triToGroundVerdict, Verdict.and, Verdict.or,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]

private theorem evalMaturityGate_ne_conf (inp : EligibilityInput) :
    (evalMaturityGate inp).status ≠ .conf := by
  unfold evalMaturityGate
  cases inp.debtMatured
  · simp [Verdict.mkSat]
  · exact evalUnmaturedGrounds_ne_conf _ _ _
  · simp [Verdict.mkUndet]

private theorem evalStage1_ne_conf (od : SimpleDate) (ev : FilingEvent) (off : TriBool)
    (asOf : Option SimpleDate := none) :
    (evalStage1ExecutionM261 od ev off asOf).status ≠ .conf := by
  unfold evalStage1ExecutionM261
  apply ite_ne_conf
  · simp [Verdict.mkUndet]
  · cases ev with
    | unknown => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
    | notFiled _ => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
    | filedOn d =>
        dsimp only
        apply ite_ne_conf
        · exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
        · cases off with
          | yes => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
          | unknown =>
              apply statusAnd_ne_conf
              · exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
              · simp [Verdict.mkUndet]
          | no => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _

private theorem evalConversionConsistency_ne_conf (inp : ComplementaryLifecycleInput) :
    (evalConversionConsistencyM264_5 inp).status ≠ .conf := by
  unfold evalConversionConsistencyM264_5
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  apply statusAnd_ne_conf
  · apply statusAnd_ne_conf
    · apply ite_ne_conf <;> simp [Verdict.mkUndet, Verdict.mkSat]
    · apply ite_ne_conf <;> simp [Verdict.mkUndet, Verdict.mkSat]
  · apply ite_ne_conf <;> simp [Verdict.mkUndet, Verdict.mkSat]

private theorem evalM264_1Deadline_ne_conf (inp : ComplementaryLifecycleInput) (trig : SimpleDate) :
    (evalM264_1Deadline inp trig).status ≠ .conf := by
  unfold evalM264_1Deadline
  dsimp only
  repeat' split
  all_goals first
    | exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
    | simp [Verdict.mkSat, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

private theorem evalStage2_ne_conf (inp : ComplementaryLifecycleInput) :
    (evalStage2ComplementaryM264_1 inp).status ≠ .conf := by
  unfold evalStage2ComplementaryM264_1
  apply ite_ne_conf
  · simp [Verdict.mkSat]
  · apply ite_ne_conf
    · simp [Verdict.mkUndet]
    · cases inp.executedInCreditorPresence with
      | unknown => simp [Verdict.mkUndet]
      | yes =>
          dsimp only
          cases stage2TriggerDate inp with
          | none => simp [Verdict.mkUndet]
          | some trig =>
              dsimp only
              apply statusAnd_ne_conf
              · exact evalM264_1Deadline_ne_conf inp trig
              · cases inp.complementaryAction <;> simp [Verdict.mkSat, Verdict.mkUndet]
      | no =>
          dsimp only
          cases stage2TriggerDate inp with
          | none => simp [Verdict.mkUndet]
          | some trig =>
              dsimp only
              apply statusAnd_ne_conf
              · exact evalM264_1Deadline_ne_conf inp trig
              · cases inp.complementaryAction <;> simp [Verdict.mkSat, Verdict.mkUndet]

private theorem evalStage2b_ne_conf (inp : ComplementaryLifecycleInput) :
    (evalStage2bObjectionResponseM264_2 inp).status ≠ .conf := by
  unfold evalStage2bObjectionResponseM264_2
  apply ite_ne_conf
  · simp [Verdict.mkSat]
  · cases inp.debtorObjectedToPaymentOrder
    · dsimp only
      cases inp.objectionServiceDate with
      | none => simp [Verdict.mkUndet]
      | some objDate =>
          dsimp only
          apply ite_ne_conf
          · simp [Verdict.mkUndet]
          · simp only [Verdict.andAll, List.foldl, Verdict.and]
            apply statusAnd_ne_conf
            · apply statusAnd_ne_conf
              · exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
              · cases inp.objectionResponseKind <;> simp [Verdict.mkSat, Verdict.mkUndet]
            · cases inp.objectionResponseKind
              · dsimp only
                cases inp.enforcementCourtRejectedRemoval
                · dsimp only
                  cases inp.removalRejectionNoticeDate with
                  | none => simp [Verdict.mkUndet]
                  | some rejDate =>
                      dsimp only
                      apply ite_ne_conf
                      · simp [Verdict.mkUndet]
                      · exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
                · simp [Verdict.mkSat]
                · simp [Verdict.mkUndet]
              · simp [Verdict.mkSat]
              · simp [Verdict.mkSat]
    · simp [Verdict.mkSat]
    · simp [Verdict.mkUndet]

private theorem evalStage3_ne_conf (inp : ComplementaryLifecycleInput) :
    (evalStage3PostJudgmentM264_3 inp).status ≠ .conf := by
  unfold evalStage3PostJudgmentM264_3
  apply ite_ne_conf
  · cases inp.meritsOutcome
    · dsimp only
      cases inp.judgmentNoticeDate with
      | none => simp [Verdict.mkUndet]
      | some jDate =>
          dsimp only
          apply ite_ne_conf
          · simp [Verdict.mkUndet]
          · exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
    · simp [Verdict.mkViol]
    · simp [Verdict.mkSat]
    · simp [Verdict.mkUndet]
  · apply ite_ne_conf
    · simp [Verdict.mkViol]
    · simp [Verdict.mkSat]

private theorem evalNoLapseFlag_ne_conf (m v : String) (t : TriBool) :
    (evalNoLapseFlag m v t).status ≠ .conf := by
  cases t <;> simp [evalNoLapseFlag, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalDocketRenewalLapse_ne_conf (l : LapseTriggersM264_4) :
    (evalDocketRenewalLapseM264_4 l).status ≠ .conf := by
  unfold evalDocketRenewalLapseM264_4
  apply ite_ne_conf
  · simp [Verdict.mkUndet]
  · apply ite_ne_conf
    · simp [Verdict.mkViol]
    · cases l.fileRemovedFromDocketDate with
      | none => exact evalNoLapseFlag_ne_conf _ _ _
      | some remDate =>
          dsimp only
          cases l.docketRenewalDate with
          | some renDate => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
          | none =>
              dsimp only
              cases l.docketRenewalCheckAsOf with
              | some asOf => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
              | none => exact evalNoLapseFlag_ne_conf _ _ _

private theorem evalLapse_ne_conf (l : LapseTriggersM264_4) :
    (evalLapseTriggersM264_4 l).status ≠ .conf := by
  unfold evalLapseTriggersM264_4
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  exact statusAnd_ne_conf
    (statusAnd_ne_conf
      (statusAnd_ne_conf (evalNoLapseFlag_ne_conf _ _ _) (evalNoLapseFlag_ne_conf _ _ _))
      (evalDocketRenewalLapse_ne_conf l))
    (evalNoLapseFlag_ne_conf _ _ _)

private theorem evalObjectionStanding_ne_conf (r : ProvisionalAttachmentReading) (inp : ObjectionInputM265) :
    (evalObjectionStandingM265 r inp).status ≠ .conf := by
  unfold evalObjectionStandingM265
  cases inp.party
  · dsimp only
    cases inp.orderedWithoutHearingDebtor <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · dsimp only
    cases inp.thirdPartyInterestAffected
    · dsimp only
      apply ite_ne_conf <;> simp [Verdict.mkSat, Verdict.mkViol]
    · simp [Verdict.mkViol]
    · simp [Verdict.mkUndet]

private theorem evalObjectionGround_ne_conf (p : ObjectingParty) (g : ObjectionGround) :
    (evalObjectionGroundM265 p g).status ≠ .conf := by
  cases p <;> cases g <;> simp [evalObjectionGroundM265, Verdict.mkSat, Verdict.mkViol]

private theorem evalObjectionDeadline_ne_conf (inp : ObjectionInputM265) :
    (evalObjectionDeadlineM265 inp).status ≠ .conf := by
  unfold evalObjectionDeadlineM265
  apply ite_ne_conf
  · simp [Verdict.mkUndet]
  · cases inp.party
    · dsimp only
      cases inp.executedInDebtorPresence with
      | unknown => simp [Verdict.mkUndet]
      | yes =>
          dsimp only
          cases inp.executionDate with
          | none => simp [Verdict.mkUndet]
          | some ed => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
      | no =>
          dsimp only
          cases inp.recordServiceDate with
          | none => simp [Verdict.mkUndet]
          | some rsd => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _
    · dsimp only
      cases inp.thirdPartyLearningDate with
      | none => simp [Verdict.mkUndet]
      | some ld => exact evalIikM19Deadline_ne_conf _ _ _ _ _ _ _ _

/-! ### 7. Evrensel ve hedefli kamu teoremleri (Alt sistem 1-3 + Takvim + Okuma uzayi) -/

/-! #### 7.1. Okuma uzayi ve `IIK m. 19` takvim guvenlik teoremleri -/

/-- Parametrik yorum uzayi tam olarak `2^3 = 8` farkli okuma icerir. -/
theorem allAttachmentReadings_length : allAttachmentReadings.length = 8 := by
  decide

/-- Gecersiz ay numarasi (`m = 0` veya `m > 12`) hicbir tarihte gecerli sayilmaz. -/
theorem isValidSimpleDate_rejects_invalid_month (d : SimpleDate)
    (h : d.month = 0 ∨ d.month > 12) :
    isValidSimpleDate d = false := by
  unfold isValidSimpleDate
  have hm := TrLaw.TextReader.isValidCalendarDate_rejects_invalid_month d.year d.month d.day h
  simp [hm]

/-- 1970 oncesi yillar `SimpleDate` donem disi olarak reddedilir. -/
theorem isValidSimpleDate_rejects_pre1970 (d : SimpleDate) (h : d.year < 1970) :
    isValidSimpleDate d = false := by
  unfold isValidSimpleDate
  have hnot : ¬ (d.year ≥ 1970) := Nat.not_le.mpr h
  simp [hnot]

/-- Baslangic tarihi takvim disiysa `evalIikM19Deadline` asla `.viol` uretmez; `.undet` doner. -/
theorem iikM19_invalid_trigger_is_undet
    (trigger raw : SimpleDate) (ev : FilingEvent) (m i c o x : String)
    (hInv : isValidSimpleDate trigger = false) :
    (evalIikM19Deadline trigger raw ev m i c o x).status = .undet := by
  simp [evalIikM19Deadline, hInv, Verdict.mkUndet]

/-- Ham son gun (`rawDeadline`) takvim disiysa (`orn. 2026-02-30`) `evalIikM19Deadline`
    asla `.viol` uretmez; `.undet` doner. -/
theorem iikM19_invalid_rawDeadline_is_undet
    (trigger raw : SimpleDate) (ev : FilingEvent) (m i c o x : String)
    (hInv : isValidSimpleDate raw = false) :
    (evalIikM19Deadline trigger raw ev m i c o x).status = .undet := by
  simp [evalIikM19Deadline, hInv, Verdict.mkUndet]

/-- Bilinmeyen islem kaydi (`.unknown`) her durumda `.undet` doner. -/
theorem iikM19_unknown_event_is_undet
    (trigger raw : SimpleDate) (m i c o x : String) :
    (evalIikM19Deadline trigger raw .unknown m i c o x).status = .undet := by
  unfold evalIikM19Deadline
  split <;> simp [Verdict.mkUndet]

/-- Islem tarihi baslangic tarihinden onceyse (`dateLe trigger d = false`) sahte `.viol`
    uretilmez; `.undet` doner. -/
theorem iikM19_chronology_inversion_filed_is_undet
    (trigger raw d : SimpleDate) (m i c o x : String)
    (hChron : dateLe trigger d = false) :
    (evalIikM19Deadline trigger raw (.filedOn d) m i c o x).status = .undet := by
  unfold evalIikM19Deadline
  split
  · simp [Verdict.mkUndet]
  · dsimp only
    split
    · simp [Verdict.mkUndet]
    · simp [hChron, Verdict.mkUndet]

/-- Denetim tarihi baslangic tarihinden onceyse (`notFiled`) sahte `.viol` uretilmez; `.undet` doner. -/
theorem iikM19_chronology_inversion_notFiled_is_undet
    (trigger raw d : SimpleDate) (m i c o x : String)
    (hChron : dateLe trigger d = false) :
    (evalIikM19Deadline trigger raw (.notFiled d) m i c o x).status = .undet := by
  unfold evalIikM19Deadline
  split
  · simp [Verdict.mkUndet]
  · dsimp only
    split
    · simp [Verdict.mkUndet]
    · simp [hChron, Verdict.mkUndet]

/-- 2020-2035 Diyanet dini tatil tablosu disinda kalan sure sinirlarinda `evalIikM19Deadline`
    asla sahte `.viol` hak dusumu uretmez. -/
theorem iikM19_out_of_calendar_coverage_never_viol
    (trigger raw : SimpleDate) (ev : FilingEvent) (m i c o x : String)
    (hOut : nextBusinessDayCalendarStatus raw = .outOfReligiousCalendarRange) :
    (evalIikM19Deadline trigger raw ev m i c o x).status ≠ .viol := by
  unfold evalIikM19Deadline
  cases ev <;> repeat' split
  all_goals simp_all [Verdict.mkSat, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

/-- Gecerli ve kronolojik basvuru `nextBusinessDay raw` icindeyse kesinlikle `.sat` doner. -/
theorem iikM19_timely_filing_is_sat
    (trigger raw d : SimpleDate) (m i c o x : String)
    (hValT : isValidSimpleDate trigger = true)
    (hValR : isValidSimpleDate raw = true)
    (hValD : isValidSimpleDate d = true)
    (hChron : dateLe trigger d = true)
    (hTimely : dateLe d (nextBusinessDay raw) = true) :
    (evalIikM19Deadline trigger raw (.filedOn d) m i c o x).status = .sat := by
  simp [evalIikM19Deadline, hValT, hValR, hValD, hChron, hTimely, Verdict.mkSat]

/-- Gecerli ve kronolojik basvuru 2020-2035 dogrulanmis takvimde sureyi astiysa kesinlikle `.viol` doner. -/
theorem iikM19_late_verified_filing_is_viol
    (trigger raw d : SimpleDate) (m i c o x : String)
    (hValT : isValidSimpleDate trigger = true)
    (hValR : isValidSimpleDate raw = true)
    (hValD : isValidSimpleDate d = true)
    (hChron : dateLe trigger d = true)
    (hLate : dateLe d (nextBusinessDay raw) = false)
    (hEve : dateLe d (latestReadingBusinessDay raw) = false)
    (hCov : nextBusinessDayCalendarStatus raw = .verified2020_2035) :
    (evalIikM19Deadline trigger raw (.filedOn d) m i c o x).status = .viol := by
  simp [evalIikM19Deadline, hValT, hValR, hValD, hChron, hLate, hEve, hCov, Verdict.mkViol]

/-- `2004 IIK m. 19` somut takvim teoremi: hafta sonu, 23 Nisan, Ramazan Bayrami
    uzamasi, 31 Ocak + 1 ay ay sonu kenetlenmesi (28 Subat 2026 / 29 Subat 2024),
    2036 takvim disi korumasi ve gecersiz `rawDeadline` (`2026-02-30`) korumasi. -/
theorem iikM19_calendar_rollover_and_clamping_examples :
    iikM19DayDeadline ⟨2026, 4, 13⟩ 10 = ⟨2026, 4, 24⟩ ∧
    iikM19DayDeadline ⟨2026, 3, 13⟩ 7 = ⟨2026, 3, 23⟩ ∧
    iikM19DayDeadline ⟨2026, 3, 12⟩ 7 = ⟨2026, 3, 19⟩ ∧
    addMonthsClamped ⟨2026, 1, 31⟩ 1 = ⟨2026, 2, 28⟩ ∧
    addMonthsClamped ⟨2024, 1, 31⟩ 1 = ⟨2024, 2, 29⟩ ∧
    iikM19MonthDeadline ⟨2026, 1, 31⟩ 1 = ⟨2026, 3, 2⟩ ∧
    (evalIikM19Deadline ⟨2036, 5, 1⟩ (addDays ⟨2036, 5, 1⟩ 10) (.filedOn ⟨2036, 5, 20⟩)
      "m" "i" "c" "o" "x").status = .undet ∧
    (evalIikM19Deadline ⟨2026, 2, 1⟩ ⟨2026, 2, 30⟩ (.filedOn ⟨2026, 3, 5⟩)
      "m" "i" "c" "o" "x").status = .undet := by
  decide

/-! #### 7.2. Alt sistem 1 teoremleri (`2004 IIK m. 257/1-3`, `m. 258/1`) -/

/-- Para borcu disindaki alacaklarda (`isMonetaryClaim = .no`) tum 8 okumada `.viol` olur. -/
theorem m257_non_monetary_always_viol (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (h : inp.isMonetaryClaim = .no) :
    (evalEligibility r inp).verdict.status = .viol := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and, h, evalMonetaryGate]
  have hp := evalPledgeGate_ne_conf r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance
  have ha := evalApproxProofGate_ne_conf r inp.approxProofOfClaim inp.borderlineApproxProof
  have hm := evalMaturityGate_ne_conf inp
  have h2 : statusAnd (statusAnd (Verdict.mkViol "iik2004_m257_1_non_monetary_claim").status
      (evalPledgeGate r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance).status)
      (evalApproxProofGate r inp.approxProofOfClaim inp.borderlineApproxProof).status = .viol :=
    statusAnd_eq_viol_left (statusAnd_eq_viol_left rfl hp) ha
  exact statusAnd_eq_viol_left h2 hm

/-- `isMonetaryClaim = .unknown` veya `debtMatured = .unknown` iken uygunluk asla `.sat` olmaz. -/
theorem m257_missing_monetary_or_maturity_never_sat (r : ProvisionalAttachmentReading)
    (inp : EligibilityInput)
    (h : inp.isMonetaryClaim = .unknown ∨ inp.debtMatured = .unknown) :
    (evalEligibility r inp).verdict.status ≠ .sat := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  rcases h with hm | hd
  · have hMon : (evalMonetaryGate inp.isMonetaryClaim).status ≠ .sat := by
      simp [evalMonetaryGate, hm, Verdict.mkUndet]
    exact statusAnd_ne_sat_left (statusAnd_ne_sat_left (statusAnd_ne_sat_left hMon))
  · have hMat : (evalMaturityGate inp).status ≠ .sat := by
      simp [evalMaturityGate, hd, Verdict.mkUndet]
    exact statusAnd_ne_sat_right hMat

/-- Dar lafzi okumada (`allowPledgeDeficiencyException = false`) rehinle temin edilmis
    borc her durumda `.viol` olur (`NC49` pozitif ikizi). -/
theorem m257_statutory_pledged_debt_always_viol (r : ProvisionalAttachmentReading)
    (inp : EligibilityInput)
    (hr : r.allowPledgeDeficiencyException = false)
    (hp : inp.securedByPledge = .yes) :
    (evalEligibility r inp).verdict.status = .viol := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hMon := evalMonetaryGate_ne_conf inp.isMonetaryClaim
  have hPl : (evalPledgeGate r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance).status = .viol := by
    simp [evalPledgeGate, hr, hp, Verdict.mkViol]
  have hAp := evalApproxProofGate_ne_conf r inp.approxProofOfClaim inp.borderlineApproxProof
  have hMat := evalMaturityGate_ne_conf inp
  have s1 := statusAnd_eq_viol_right hMon hPl
  have s2 := statusAnd_eq_viol_left s1 hAp
  exact statusAnd_eq_viol_left s2 hMat

/-- Rehnin alacagi karsiladigi (`pledgeClearlyInsufficientForBalance = .no`) tam rehinli
    borc, doktrin okumasi dahil TUM 8 okumada kesinlikle `.viol` olur (`NC49` pozitif ikizi). -/
theorem m257_fully_pledged_debt_viol_across_all_readings (r : ProvisionalAttachmentReading)
    (inp : EligibilityInput)
    (hp : inp.securedByPledge = .yes)
    (hsuf : inp.pledgeClearlyInsufficientForBalance = .no) :
    (evalEligibility r inp).verdict.status = .viol := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hMon := evalMonetaryGate_ne_conf inp.isMonetaryClaim
  have hPl : (evalPledgeGate r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance).status = .viol := by
    unfold evalPledgeGate
    cases r.allowPledgeDeficiencyException <;> simp [hp, hsuf, Verdict.mkViol]
  have hAp := evalApproxProofGate_ne_conf r inp.approxProofOfClaim inp.borderlineApproxProof
  have hMat := evalMaturityGate_ne_conf inp
  have s1 := statusAnd_eq_viol_right hMon hPl
  have s2 := statusAnd_eq_viol_left s1 hAp
  exact statusAnd_eq_viol_left s2 hMat

/-- R1 okuma duyarliligi tanigi: rehnin acikca yetersiz oldugu bakiye kisimda
    `r_orthodox` `.sat` (`uncoveredPledgeBalanceOnly`), `r_statutory` `.viol` uretir. -/
theorem m257_pledge_deficiency_reading_sensitivity :
    let inp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .yes
        pledgeClearlyInsufficientForBalance := .yes
        debtMatured := .yes
        approxProofOfClaim := .yes }
    (evalEligibility r_orthodox inp).verdict.status = .sat ∧
    (evalEligibility r_orthodox inp).scope = .uncoveredPledgeBalanceOnly ∧
    (evalEligibility r_statutory inp).verdict.status = .viol := by
  decide

/-- Rehin durumu bilinmiyorken (`securedByPledge = .unknown`) sonuc asla `.sat` olmaz. -/
theorem m257_pledge_unknown_never_sat (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hp : inp.securedByPledge = .unknown) :
    (evalEligibility r inp).verdict.status ≠ .sat := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hPl : (evalPledgeGate r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance).status ≠ .sat := by
    simp [evalPledgeGate, hp, Verdict.mkUndet]
  exact statusAnd_ne_sat_left (statusAnd_ne_sat_left (statusAnd_ne_sat_right hPl))

/-- `m. 258/1` yaklasik ispat `.unknown` iken sonuc asla `.sat` olmaz. -/
theorem m258_approx_proof_unknown_never_sat (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hp : inp.approxProofOfClaim = .unknown) :
    (evalEligibility r inp).verdict.status ≠ .sat := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hAp : (evalApproxProofGate r inp.approxProofOfClaim inp.borderlineApproxProof).status ≠ .sat := by
    simp [evalApproxProofGate, hp, Verdict.mkUndet]
  exact statusAnd_ne_sat_left (statusAnd_ne_sat_right hAp)

/-- `m. 258/1` yaklasik ispat `.no` ise tum 8 okumada `.viol` uretilir. -/
theorem m258_approx_proof_no_always_viol (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hp : inp.approxProofOfClaim = .no) :
    (evalEligibility r inp).verdict.status = .viol := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have h1 := statusAnd_ne_conf (evalMonetaryGate_ne_conf inp.isMonetaryClaim)
    (evalPledgeGate_ne_conf r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance)
  have hAp : (evalApproxProofGate r inp.approxProofOfClaim inp.borderlineApproxProof).status = .viol := by
    simp [evalApproxProofGate, hp, Verdict.mkViol]
  have hMat := evalMaturityGate_ne_conf inp
  exact statusAnd_eq_viol_left (statusAnd_eq_viol_right h1 hAp) hMat

/-- `m. 258/1` yaklasik ispatin belirsizligi olgu eksikligi degil, acik doku (`openTexture`) uretir. -/
theorem m258_approx_proof_unknown_is_open_texture (r : ProvisionalAttachmentReading) (b : Bool) :
    evalApproxProofGate r .unknown b =
      Verdict.mkUndet (.openTexture (.custom "iik2004_m258_1_yaklasik_ispat")) := by
  rfl

/-- Vadesi gelmis, rehinsiz para borcunda olagan yaklasik ispatla ihtiyati haciz uygundur
    ve borc zaten muaccel oldugundan ek muacceliyet etkisi olusmaz (`acceleratesDebtor = .no`). -/
theorem m257_matured_eligible_sat (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hc : inp.isMonetaryClaim = .yes)
    (hp : inp.securedByPledge = .no)
    (hm : inp.debtMatured = .yes)
    (ha : inp.approxProofOfClaim = .yes)
    (hb : inp.borderlineApproxProof = false) :
    let res := evalEligibility r inp
    res.verdict.status = .sat ∧
    res.scope = .fullClaim ∧
    res.acceleration.acceleratesDebtor = .no ∧
    res.acceleration.acceleratesThirdParties = false := by
  simp [evalEligibility, evalMonetaryGate, evalPledgeGate, evalApproxProofGate,
    evalMaturityGate, computeDebtorAccelerationM257_3, Verdict.andAll, Verdict.and,
    Verdict.mkSat, statusAnd, hc, hp, hm, ha, hb]

/-- `m. 257/2-1` kanadi tek basina (`noFixedDomicile = .yes`) vadesi gelmemis borc
    kosulunu `.sat` yapar. -/
theorem m257_2_unmatured_prong1_domicile_suffices (p a : TriBool) :
    (evalUnmaturedGroundsM257_2 .yes p a).status = .sat := by
  cases p <;> cases a <;> decide

/-- `m. 257/2-2` kanadi her iki unsuruyla (`evasionPurposeToEscapeObligations = .yes` ve
    `concealmentFlightOrCreditorRightsFraudAct = .yes`) tek basina `.sat` yapar. -/
theorem m257_2_unmatured_prong2_both_elements_suffice (d : TriBool) :
    (evalUnmaturedGroundsM257_2 d .yes .yes).status = .sat := by
  cases d <;> decide

/-- `m. 257/2-2` kanadinda oznel maksat veya nesnel fiilden herhangi biri `.yes` degilse
    ikinci kanat asla `.sat` olmaz; herhangi biri `.no` ise kesinlikle `.viol` olur. -/
theorem m257_2_2_requires_both_evasion_purpose_and_act (p a : TriBool) :
    ((p ≠ .yes ∨ a ≠ .yes) → (evalUnmaturedProng2M257_2_2 p a).status ≠ .sat) ∧
    ((p = .no ∨ a = .no) → (evalUnmaturedProng2M257_2_2 p a).status = .viol) := by
  cases p <;> cases a <;> decide

/-- Vadesi gelmemis borcta `m. 257/2-1` `.no` iken `m. 257/2-2` unsurlarindan biri `.no`
    ise tum 8 okumada `.viol` doner. -/
theorem m257_2_unmatured_both_prongs_failed_always_viol (r : ProvisionalAttachmentReading)
    (inp : EligibilityInput)
    (hm : inp.debtMatured = .no)
    (h1 : inp.noFixedDomicile = .no)
    (h2 : inp.evasionPurposeToEscapeObligations = .no ∨
          inp.concealmentFlightOrCreditorRightsFraudAct = .no) :
    (evalEligibility r inp).verdict.status = .viol := by
  unfold evalEligibility
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hPrefix := statusAnd_ne_conf
    (statusAnd_ne_conf (evalMonetaryGate_ne_conf inp.isMonetaryClaim)
      (evalPledgeGate_ne_conf r inp.securedByPledge inp.pledgeClearlyInsufficientForBalance))
    (evalApproxProofGate_ne_conf r inp.approxProofOfClaim inp.borderlineApproxProof)
  have hUnm : (evalMaturityGate inp).status = .viol := by
    unfold evalMaturityGate
    simp only [hm]
    unfold evalUnmaturedGroundsM257_2
    have hv2 : (evalUnmaturedProng2M257_2_2 inp.evasionPurposeToEscapeObligations
        inp.concealmentFlightOrCreditorRightsFraudAct).status = .viol :=
      (m257_2_2_requires_both_evasion_purpose_and_act _ _).2 h2
    simp [h1, hv2, triToGroundVerdict, Verdict.or, Verdict.mkViol, statusOr]
  exact statusAnd_eq_viol_right hPrefix hUnm

/-- Vadesi gelmemis borcta `m. 257/2-2` unsurlarindan tek basina yalniz biri `.yes` iken
    (diger unsur `.no` veya `.unknown` ve `noFixedDomicile = .no`) uygunluk `.sat` olmaz. -/
theorem m257_2_2_single_element_insufficient_regression :
    let base : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .no
        approxProofOfClaim := .yes
        noFixedDomicile := .no }
    let purposeOnlyNoAct :=
      { base with
        evasionPurposeToEscapeObligations := .yes
        concealmentFlightOrCreditorRightsFraudAct := .no }
    let actOnlyNoPurpose :=
      { base with
        evasionPurposeToEscapeObligations := .no
        concealmentFlightOrCreditorRightsFraudAct := .yes }
    let actOnlyPurposeUnknown :=
      { base with
        evasionPurposeToEscapeObligations := .unknown
        concealmentFlightOrCreditorRightsFraudAct := .yes }
    let bothPresent :=
      { base with
        evasionPurposeToEscapeObligations := .yes
        concealmentFlightOrCreditorRightsFraudAct := .yes }
    (evalEligibility r_orthodox purposeOnlyNoAct).verdict.status = .viol ∧
    (evalEligibility r_orthodox actOnlyNoPurpose).verdict.status = .viol ∧
    (evalEligibility r_orthodox actOnlyPurposeUnknown).verdict.status = .undet ∧
    (evalEligibility r_orthodox bothPresent).verdict.status = .sat := by
  decide

/-- `2004 IIK m. 257/3` evrensel degismezi: ihtiyati haciz hicbir okumada ve hicbir
    girdide ucuncu kisiler (kefil, muteselsil borclu) hakkinda muacceliyet dogurmaz
    (`NC49` pozitif ikizi). -/
theorem m257_3_never_accelerates_third_parties (r : ProvisionalAttachmentReading)
    (inp : EligibilityInput) :
    (evalEligibility r inp).acceleration.acceleratesThirdParties = false := by
  rfl

/-- `2004 IIK m. 257/3`: asil borclu disindaki her muhataba yonelik muacceliyet
    iddiasi evrensel olarak `.viol` olur (`NC49` pozitif ikizi). -/
theorem m257_3_third_party_acceleration_claim_always_viol
    (r : ProvisionalAttachmentReading) (inp : EligibilityInput) (target : AccelerationTarget)
    (ht : target ≠ .primaryDebtor) :
    (evalAccelerationClaim (evalEligibility r inp) target).status = .viol := by
  cases target
  · exact absurd rfl ht
  · rfl
  · rfl
  · rfl

/-- `2004 IIK m. 257/3` (B1): Fiilen icra edilmemis (`attachmentActuallyLevied = .no`)
    ihtiyati haciz, vadesi gelmemis borc kosullari saglansa bile borcluyu muaccel kilmaz. -/
theorem m257_3_unlevied_eligible_unmatured_does_not_accelerate
    (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hNoLevy : inp.attachmentActuallyLevied = .no) :
    let res := evalEligibility r inp
    res.acceleration.acceleratesDebtor = .no ∧
    (evalAccelerationClaim res .primaryDebtor).status = .viol := by
  have hAcc : (evalEligibility r inp).acceleration.acceleratesDebtor = .no := by
    simp [evalEligibility, computeDebtorAccelerationM257_3, hNoLevy]
  refine ⟨hAcc, ?_⟩
  have hLev : (evalEligibility r inp).attachmentActuallyLevied = .no := hNoLevy
  simp only [evalAccelerationClaim, hAcc, hLev]
  have hNoYes : (TriBool.no == TriBool.yes) = false := rfl
  simp only [hNoYes, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- `2004 IIK m. 257/3` (B1): Fiili icra durumu bilinmiyorsa (`attachmentActuallyLevied = .unknown`),
    uygun vadesi gelmemis ihtiyati haciz asla `.sat` muacceliyet uretmez; `.undet` doner. -/
theorem m257_3_unknown_levy_eligible_unmatured_is_undet
    (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hm : inp.debtMatured = .no)
    (hsat : (evalEligibility r inp).verdict.status = .sat)
    (hUnk : inp.attachmentActuallyLevied = .unknown) :
    let res := evalEligibility r inp
    res.acceleration.acceleratesDebtor = .unknown ∧
    (evalAccelerationClaim res .primaryDebtor).status = .undet := by
  have hAcc : (evalEligibility r inp).acceleration.acceleratesDebtor = .unknown := by
    change computeDebtorAccelerationM257_3 (evalEligibility r inp).verdict.status
      inp.debtMatured inp.attachmentActuallyLevied = .unknown
    simp [computeDebtorAccelerationM257_3, hsat, hm, hUnk]
  refine ⟨hAcc, ?_⟩
  have hMat : (evalEligibility r inp).debtMatured = .no := hm
  have hLev : (evalEligibility r inp).attachmentActuallyLevied = .unknown := hUnk
  simp [evalAccelerationClaim, hAcc, hMat, hsat, hLev, Verdict.mkUndet]

/-- `2004 IIK m. 257/3` (B1): Vadesi gelmemis borcta uygun VE fiilen icra edilmis
    (`attachmentActuallyLevied = .yes`) ihtiyati haciz yalniz asil borclu hakkinda
    muacceliyet dogurur (`acceleratesDebtor = .yes`, `acceleratesThirdParties = false`). -/
theorem m257_3_unmatured_eligible_levied_accelerates_only_debtor
    (r : ProvisionalAttachmentReading) (inp : EligibilityInput)
    (hm : inp.debtMatured = .no)
    (hsat : (evalEligibility r inp).verdict.status = .sat)
    (hLev : inp.attachmentActuallyLevied = .yes) :
    let res := evalEligibility r inp
    res.acceleration.acceleratesDebtor = .yes ∧
    res.acceleration.acceleratesThirdParties = false ∧
    (evalAccelerationClaim res .primaryDebtor).status = .sat := by
  have hAcc : (evalEligibility r inp).acceleration.acceleratesDebtor = .yes := by
    change computeDebtorAccelerationM257_3 (evalEligibility r inp).verdict.status
      inp.debtMatured inp.attachmentActuallyLevied = .yes
    simp [computeDebtorAccelerationM257_3, hsat, hm, hLev]
  refine ⟨hAcc, rfl, ?_⟩
  simp [evalAccelerationClaim, hAcc, Verdict.mkSat]

/-- `2004 IIK m. 257/3` (B1) somut regresyon teoremi: uygun vadesi gelmemis alacakta
    fiili icra `.no` ise muacceliyet `.no`/`.viol`, `.unknown` ise `.unknown`/`.undet`,
    yalniz `.yes` iken `.yes`/`.sat` (ve kefile karsi yine `.viol`). -/
theorem m257_3_unlevied_eligible_unmatured_regression :
    let base : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .no
        approxProofOfClaim := .yes
        noFixedDomicile := .yes }
    let unlevied := evalEligibility r_orthodox { base with attachmentActuallyLevied := .no }
    let unknownLevy := evalEligibility r_orthodox base
    let levied := evalEligibility r_orthodox { base with attachmentActuallyLevied := .yes }
    unlevied.verdict.status = .sat ∧
    unlevied.acceleration.acceleratesDebtor = .no ∧
    (evalAccelerationClaim unlevied .primaryDebtor).status = .viol ∧
    unknownLevy.verdict.status = .sat ∧
    unknownLevy.acceleration.acceleratesDebtor = .unknown ∧
    (evalAccelerationClaim unknownLevy .primaryDebtor).status = .undet ∧
    levied.verdict.status = .sat ∧
    levied.acceleration.acceleratesDebtor = .yes ∧
    (evalAccelerationClaim levied .primaryDebtor).status = .sat ∧
    (evalAccelerationClaim levied .surety).status = .viol := by
  decide

/-- Varsayilan bos `EligibilityInput` (tum `TriBool` alanlari `.unknown`) hicbir
    okumada `.sat` veya `.viol` uretmez; `.undet` doner. -/
theorem m257_default_input_is_undet (r : ProvisionalAttachmentReading) :
    (evalEligibility r {}).verdict.status = .undet := by
  cases r with
  | mk p a t => cases p <;> cases a <;> cases t <;> decide

/-! #### 7.3. Alt sistem 2 teoremleri (`2004 IIK m. 261/1`, `m. 264/1-5`) -/

/-- Herhangi bir asamada gecersiz takvim tarihi veya asama-arasi kronoloji tersligi varsa
    `evalComplementaryLifecycle` her durumda `.undet` / `.undetermined` doner ve asla
    icrai hacze donusmez (M2). -/
theorem lifecycle_invalid_date_or_chronology_always_undet (inp : ComplementaryLifecycleInput)
    (hBad : lifecycleChronologyAndDatesValid inp = false) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .undet ∧
    res.lifecycleStatus = .undetermined ∧
    res.convertsToIcraiHaciz = false := by
  simp [evalComplementaryLifecycle, hBad, Verdict.mkUndet]

/-- `2004 IIK m. 261/1`: 10 gunluk icra isteme suresi kactiginda (`.viol`) ve tarihler
    kronolojik olarak tutarliyken tum yasam dongusu kendiliginden kalkar (`lapsedOrVoid`)
    ve asla icrai hacze donusmez (`NC48` pozitif ikizi). -/
theorem m261_ten_day_lapse_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h1 : (evalStage1ExecutionM261 inp.orderDate inp.executionRequest
            inp.filedAtCompetentEnforcementOfficeM261_1
            inp.executionRequestCheckAsOf).status = .viol) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .viol ∧
    res.lifecycleStatus = .lapsedOrVoid ∧
    res.convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  simp only [hChron, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hOv : (Verdict.andAll [
      evalStage1ExecutionM261 inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
      evalStage2ComplementaryM264_1 inp,
      evalStage2bObjectionResponseM264_2 inp,
      evalStage3PostJudgmentM264_3 inp,
      evalLapseTriggersM264_4 inp.lapseTriggers,
      evalConversionConsistencyM264_5 inp]).status = .viol := by
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    have s1 := statusAnd_eq_viol_left h1 (evalStage2_ne_conf inp)
    have s2 := statusAnd_eq_viol_left s1 (evalStage2b_ne_conf inp)
    have s3 := statusAnd_eq_viol_left s2 (evalStage3_ne_conf inp)
    have s4 := statusAnd_eq_viol_left s3 (evalLapse_ne_conf inp.lapseTriggers)
    exact statusAnd_eq_viol_left s4 (evalConversionConsistency_ne_conf inp)
  simp [hOv]

/-- `2004 IIK m. 261/1` evrensel kurali: Yetkisiz icra dairesine yapilan basvuruda
    10 gunluk sure henuz dolmadiysa (`dateLe evalDate (nextBusinessDay (addDays orderDate 10)) = true`),
    basvuru gecerli sayilmaz (`.sat` degildir) ancak ihtiyati haciz henuz kendiliginden
    kalkmaz (`.undet` doner, asla `.viol` olmaz). -/
theorem m261_incompetent_office_within_ten_days_is_undet
    (orderDate d : SimpleDate) (checkAsOf : Option SimpleDate)
    (hValO : isValidSimpleDate orderDate = true)
    (hValR : isValidSimpleDate (addDays orderDate 10) = true)
    (hValD : isValidSimpleDate d = true)
    (hOrdD : dateLe orderDate d = true)
    (hCheckOk : match checkAsOf with
      | none => true
      | some asOf => isValidSimpleDate asOf && dateLe orderDate asOf && dateLe d asOf)
    (hWithin : dateLe (checkAsOf.getD d) (nextBusinessDay (addDays orderDate 10)) = true) :
    (evalStage1ExecutionM261 orderDate (.filedOn d) .no checkAsOf).status = .undet := by
  cases checkAsOf with
  | none =>
      simp only [Option.getD] at hWithin
      simp [evalStage1ExecutionM261, evalIikM19Deadline, hValO, hValR, hValD, hOrdD,
        hWithin, Verdict.mkUndet]
  | some asOf =>
      simp only [Option.getD] at hWithin
      simp only [Bool.and_eq_true] at hCheckOk
      simp [evalStage1ExecutionM261, FilingEvent.eventDate?, evalIikM19Deadline,
        hValO, hValR, hValD, hOrdD, hCheckOk.1.1, hCheckOk.1.2, hCheckOk.2,
        hWithin, Verdict.mkUndet]

/-- `IIK m. 261/1` somut sinir teoremi: 10. gun yetkili dairede suresinde (`.sat`),
    yetkili daire bilinmiyorsa (`.unknown`) `.undet`, yetkisiz dairede (`.no`) 10 gunluk
    sure dolmadan `.undet` (henuz dusmedi), 10 gunluk sure gecirildiginde `.viol` (dustu),
    11. gun dogrulanmis takvimde dusme (`.viol`), 10. gun 23 Nisan tatiline geldiginde
    ertesi is gunune uzama (`.sat`). -/
theorem m261_ten_day_concrete_boundaries :
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 11⟩) .yes).status = .sat ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 11⟩) .unknown).status = .undet ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 2⟩) .no).status = .undet ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 11⟩) .no).status = .undet ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 2⟩) .no (some ⟨2026, 6, 12⟩)).status = .viol ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 12⟩) .no).status = .viol ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.filedOn ⟨2026, 6, 12⟩) .yes).status = .viol ∧
    (evalStage1ExecutionM261 ⟨2026, 4, 13⟩ (.filedOn ⟨2026, 4, 24⟩) .yes).status = .sat ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.notFiled ⟨2026, 6, 10⟩) .unknown).status = .undet ∧
    (evalStage1ExecutionM261 ⟨2026, 6, 1⟩ (.notFiled ⟨2026, 6, 12⟩) .unknown).status = .viol := by
  decide

/-- `2004 IIK m. 261/1` yetkisiz icra dairesine basvuru regresyon teoremi:
    Karar `2026-06-01`, yetkisiz icra dairesine basvuru `2026-06-02` iken 10 gunluk sure
    henuz dolmadigindan ihtiyati haciz `.lapsedOrVoid` olmaz (`.undet` / `.undetermined`
    kalir); 10 gunluk sure gecirildiginde (`checkAsOf = 2026-06-12` veya yetkisiz basvuru
    `2026-06-12`) kesinlikle `.viol` / `.lapsedOrVoid` olur. -/
theorem m261_incompetent_office_window_regression :
    let base : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 2⟩
        filedAtCompetentEnforcementOfficeM261_1 := .no
        lapseTriggers := noLapseTriggers }
    let checkedSameDay := { base with executionRequestCheckAsOf := some ⟨2026, 6, 2⟩ }
    let checkedAfterTenDays := { base with executionRequestCheckAsOf := some ⟨2026, 6, 12⟩ }
    let filedLateIncompetent := { base with executionRequest := .filedOn ⟨2026, 6, 12⟩ }
    (evalComplementaryLifecycle base).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle base).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle base).lifecycleStatus ≠ .lapsedOrVoid ∧
    (evalComplementaryLifecycle base).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle checkedSameDay).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle checkedSameDay).lifecycleStatus ≠ .lapsedOrVoid ∧
    (evalComplementaryLifecycle checkedAfterTenDays).overallVerdict.status = .viol ∧
    (evalComplementaryLifecycle checkedAfterTenDays).lifecycleStatus = .lapsedOrVoid ∧
    (evalComplementaryLifecycle filedLateIncompetent).overallVerdict.status = .viol ∧
    (evalComplementaryLifecycle filedLateIncompetent).lifecycleStatus = .lapsedOrVoid := by
  decide

/-- `2004 IIK m. 264/1`: 7 gunluk tamamlama merasimi suresi kactiginda (`.viol`) tum
    yasam dongusu hukumsuz kalir (`lapsedOrVoid`) ve asla icrai hacze donusmez
    (`NC48` pozitif ikizi). -/
theorem m264_1_seven_day_lapse_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h2 : (evalStage2ComplementaryM264_1 inp).status = .viol) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .viol ∧
    res.lifecycleStatus = .lapsedOrVoid ∧
    res.convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  simp only [hChron, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hOv : (Verdict.andAll [
      evalStage1ExecutionM261 inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
      evalStage2ComplementaryM264_1 inp,
      evalStage2bObjectionResponseM264_2 inp,
      evalStage3PostJudgmentM264_3 inp,
      evalLapseTriggersM264_4 inp.lapseTriggers,
      evalConversionConsistencyM264_5 inp]).status = .viol := by
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    have s1 := statusAnd_eq_viol_right
      (evalStage1_ne_conf inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf) h2
    have s2 := statusAnd_eq_viol_left s1 (evalStage2b_ne_conf inp)
    have s3 := statusAnd_eq_viol_left s2 (evalStage3_ne_conf inp)
    have s4 := statusAnd_eq_viol_left s3 (evalLapse_ne_conf inp.lapseTriggers)
    exact statusAnd_eq_viol_left s4 (evalConversionConsistency_ne_conf inp)
  simp [hOv]

/-- `m. 264/1`: Huzurda icrada (`executedInCreditorPresence = .yes`) 7 gunluk sure
    icra tarihinden (`executionDate`) baslar. -/
theorem m264_1_present_uses_execution_date (inp : ComplementaryLifecycleInput)
    (h : inp.executedInCreditorPresence = .yes) :
    stage2TriggerDate inp = inp.executionDate := by
  simp [stage2TriggerDate, h]

/-- `m. 264/1`: Giyapta icrada (`executedInCreditorPresence = .no`) 7 gunluk sure
    tutanak teblig tarihinden (`recordServiceDate`) baslar. -/
theorem m264_1_absent_uses_record_service_date (inp : ComplementaryLifecycleInput)
    (h : inp.executedInCreditorPresence = .no) :
    stage2TriggerDate inp = inp.recordServiceDate := by
  simp [stage2TriggerDate, h]

/-- `m. 264/1` (M1): Alacaklinin huzur/giyap durumu bilinmiyorsa (`executedInCreditorPresence = .unknown`)
    dava/takip oncesi asamada Asama 2 asla `.sat` veya `.viol` uretmez; `.undet` doner. -/
theorem m264_1_missing_creditor_presence_is_undet (inp : ComplementaryLifecycleInput)
    (hCtx : inp.context = .beforeSuitOrTracking)
    (hUnk : inp.executedInCreditorPresence = .unknown) :
    (evalStage2ComplementaryM264_1 inp).status = .undet := by
  unfold evalStage2ComplementaryM264_1
  simp only [hCtx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Verdict.mkUndet]
  · simp [hUnk, Verdict.mkUndet]

/-- Dava acildiktan sonra alinan ihtiyati hacizde Asama 2 (`m. 264/1`) aranmaz. -/
theorem m264_1_during_pending_suit_skips_stage2 (inp : ComplementaryLifecycleInput)
    (h : inp.context = .duringPendingSuit) :
    evalStage2ComplementaryM264_1 inp = Verdict.mkSat := by
  simp [evalStage2ComplementaryM264_1, h]

/-- `2004 IIK m. 264/2`: Odeme emrine itiraz uzerine 7 gunluk kaldirma/dava veya ret
    sonrasi 7 gunluk dava suresi kactiginda tum yasam dongusu hukumsuz kalir. -/
theorem m264_2_objection_response_lapse_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h2b : (evalStage2bObjectionResponseM264_2 inp).status = .viol) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .viol ∧
    res.lifecycleStatus = .lapsedOrVoid ∧
    res.convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  simp only [hChron, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hOv : (Verdict.andAll [
      evalStage1ExecutionM261 inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
      evalStage2ComplementaryM264_1 inp,
      evalStage2bObjectionResponseM264_2 inp,
      evalStage3PostJudgmentM264_3 inp,
      evalLapseTriggersM264_4 inp.lapseTriggers,
      evalConversionConsistencyM264_5 inp]).status = .viol := by
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    have p1 := statusAnd_ne_conf
      (evalStage1_ne_conf inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf)
      (evalStage2_ne_conf inp)
    have s2 := statusAnd_eq_viol_right p1 h2b
    have s3 := statusAnd_eq_viol_left s2 (evalStage3_ne_conf inp)
    have s4 := statusAnd_eq_viol_left s3 (evalLapse_ne_conf inp.lapseTriggers)
    exact statusAnd_eq_viol_left s4 (evalConversionConsistency_ne_conf inp)
  simp [hOv]

/-- Takip yolunda borclu odeme emrine itiraz etmezse Asama 2b (`m. 264/2`) `.sat` doner. -/
theorem m264_2_no_objection_passes_stage2b (inp : ComplementaryLifecycleInput)
    (hNo : inp.debtorObjectedToPaymentOrder = .no) :
    evalStage2bObjectionResponseM264_2 inp = Verdict.mkSat := by
  unfold evalStage2bObjectionResponseM264_2
  split
  · rfl
  · simp [hNo]

/-- `m. 264/2` ikinci kademe: icra mahkemesi itirazin kaldirilmasini reddettigi halde
    7 gun icinde genel mahkemede dava acilmazsa ihtiyati haciz hukumsuz kalir. -/
theorem m264_2_post_rejection_seven_day_suit_boundary :
    let base : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 8⟩
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 15⟩
        objectionResponseKind := .removalAtEnforcementCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 18⟩
        enforcementCourtRejectedRemoval := .yes
        removalRejectionNoticeDate := some ⟨2026, 6, 25⟩
        meritsOutcome := .pending
        lapseTriggers := noLapseTriggers }
    let timely := { base with postRejectionLawsuitFiling := .filedOn ⟨2026, 7, 2⟩ }
    let late   := { base with postRejectionLawsuitFiling := .filedOn ⟨2026, 7, 3⟩ }
    (evalComplementaryLifecycle timely).lifecycleStatus = .activeProvisional ∧
    (evalComplementaryLifecycle late).lifecycleStatus = .lapsedOrVoid := by
  decide

/-- `2004 IIK m. 264/3` (B3): Mevcut icra takibi yolundaki (`isTrackingPath = true`)
    hicbir senaryoda `m. 264/3` kapsaminda yeniden 1 aylik takip zorunlulugu dogmaz. -/
theorem m264_3_existing_tracking_never_requires_stage3 (inp : ComplementaryLifecycleInput)
    (hTrack : isTrackingPath inp = true) :
    requiresPostJudgmentStage3 inp = false := by
  unfold isTrackingPath at hTrack
  unfold requiresPostJudgmentStage3
  cases hCtx : inp.context <;> cases hAct : inp.complementaryAction <;> simp_all

/-- `2004 IIK m. 264/3` (B3) somut regresyon teoremi:
    Mevcut takip uzerine borclunun itirazina karsi `m. 264/2` uyarinca acilan itirazin
    iptali davasi kazanildiginda (`judgmentNoticeDate = 2026-09-01`, denetim `2026-10-02`,
    yeni takip talebi yok) ihtiyati haciz asla `.lapsedOrVoid` olmaz; mevcut takip devam
    eder ve `objectionAnnulledByMeritsCourtM264_5 = .yes` ile kesin hacze donusur
    (hem dogrudan genel mahkemede acilan hem de kaldirma reddi sonrasi acilan dava icin). -/
theorem m264_3_existing_tracking_annulment_suit_no_new_tracking_regression :
    let directAnnulment : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 8⟩
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 15⟩
        objectionResponseKind := .lawsuitAtGeneralCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 19⟩
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 9, 1⟩
        postJudgmentTrackingFiling := .notFiled ⟨2026, 10, 2⟩
        objectionAnnulledByMeritsCourtM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let postRejectionAnnulment : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 8⟩
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 15⟩
        objectionResponseKind := .removalAtEnforcementCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 18⟩
        enforcementCourtRejectedRemoval := .yes
        removalRejectionNoticeDate := some ⟨2026, 6, 25⟩
        postRejectionLawsuitFiling := .filedOn ⟨2026, 7, 1⟩
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 9, 1⟩
        postJudgmentTrackingFiling := .notFiled ⟨2026, 10, 2⟩
        objectionAnnulledByMeritsCourtM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let directNoConversionFlag :=
      { directAnnulment with objectionAnnulledByMeritsCourtM264_5 := .unknown }
    (evalComplementaryLifecycle directAnnulment).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle directAnnulment).lifecycleStatus ≠ .lapsedOrVoid ∧
    (evalComplementaryLifecycle postRejectionAnnulment).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle directNoConversionFlag).lifecycleStatus = .activeProvisional := by
  decide

/-- `2004 IIK m. 264/3`: 1 aylik ilam sonrasi takip suresi kactiginda veya esas davasi
    kaybedildiginde tum yasam dongusu hukumsuz kalir. -/
theorem m264_3_one_month_post_judgment_lapse_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h3 : (evalStage3PostJudgmentM264_3 inp).status = .viol) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .viol ∧
    res.lifecycleStatus = .lapsedOrVoid ∧
    res.convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  simp only [hChron, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hOv : (Verdict.andAll [
      evalStage1ExecutionM261 inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
      evalStage2ComplementaryM264_1 inp,
      evalStage2bObjectionResponseM264_2 inp,
      evalStage3PostJudgmentM264_3 inp,
      evalLapseTriggersM264_4 inp.lapseTriggers,
      evalConversionConsistencyM264_5 inp]).status = .viol := by
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    have p1 := statusAnd_ne_conf
      (evalStage1_ne_conf inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf)
      (evalStage2_ne_conf inp)
    have p2 := statusAnd_ne_conf p1 (evalStage2b_ne_conf inp)
    have s3 := statusAnd_eq_viol_right p2 h3
    have s4 := statusAnd_eq_viol_left s3 (evalLapse_ne_conf inp.lapseTriggers)
    exact statusAnd_eq_viol_left s4 (evalConversionConsistency_ne_conf inp)
  simp [hOv]

/-- Esas davasi derdestken (`pending`) Asama 3 (`m. 264/3`) henuz hak dusumu uretmez. -/
theorem m264_3_pending_suit_passes_stage3 (inp : ComplementaryLifecycleInput)
    (h : inp.meritsOutcome = .pending) :
    evalStage3PostJudgmentM264_3 inp = Verdict.mkSat := by
  unfold evalStage3PostJudgmentM264_3
  split
  · simp [h]
  · simp [h]

/-- Esas davasi yolunda alacakli davayi kaybederse (`creditorLost`) Asama 3 `.viol` olur. -/
theorem m264_3_creditor_lost_voids_stage3 (inp : ComplementaryLifecycleInput)
    (hReq : requiresPostJudgmentStage3 inp = true)
    (hLost : inp.meritsOutcome = .creditorLost) :
    (evalStage3PostJudgmentM264_3 inp).status = .viol := by
  simp [evalStage3PostJudgmentM264_3, hReq, hLost, Verdict.mkViol]

/-- `m. 264/4` dusme kapisi yardimcisi: `evalLapseTriggersM264_4 = .viol` tum yasam dongusunu dusurur. -/
theorem m264_4_lapse_verdict_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (hL : (evalLapseTriggersM264_4 inp.lapseTriggers).status = .viol) :
    let res := evalComplementaryLifecycle inp
    res.overallVerdict.status = .viol ∧
    res.lifecycleStatus = .lapsedOrVoid ∧
    res.convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  simp only [hChron, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hOv : (Verdict.andAll [
      evalStage1ExecutionM261 inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
      evalStage2ComplementaryM264_1 inp,
      evalStage2bObjectionResponseM264_2 inp,
      evalStage3PostJudgmentM264_3 inp,
      evalLapseTriggersM264_4 inp.lapseTriggers,
      evalConversionConsistencyM264_5 inp]).status = .viol := by
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    have p1 := statusAnd_ne_conf
      (evalStage1_ne_conf inp.orderDate inp.executionRequest
        inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf)
      (evalStage2_ne_conf inp)
    have p2 := statusAnd_ne_conf p1 (evalStage2b_ne_conf inp)
    have p3 := statusAnd_ne_conf p2 (evalStage3_ne_conf inp)
    have s4 := statusAnd_eq_viol_right p3 hL
    exact statusAnd_eq_viol_left s4 (evalConversionConsistency_ne_conf inp)
  simp [hOv]

/-- `2004 IIK m. 264/4`: Takip veya davadan feragat ihtiyati haczi hukumsuz kilar. -/
theorem m264_4_waiver_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h : inp.lapseTriggers.waivedTrackingOrSuit = .yes) :
    (evalComplementaryLifecycle inp).lifecycleStatus = .lapsedOrVoid := by
  apply (m264_4_lapse_verdict_voids_lifecycle inp hChron ?_).2.1
  unfold evalLapseTriggersM264_4
  simp only [Verdict.andAll, List.foldl, Verdict.and, h]
  apply statusAnd_eq_viol_left _ (evalNoLapseFlag_ne_conf _ _ _)
  apply statusAnd_eq_viol_left _ (evalDocketRenewalLapse_ne_conf inp.lapseTriggers)
  exact statusAnd_eq_viol_left rfl (evalNoLapseFlag_ne_conf _ _ _)

/-- `2004 IIK m. 264/4`: Takip talebinin kanuni sebeplerle dusmesi ihtiyati haczi hukumsuz kilar. -/
theorem m264_4_tracking_expired_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h : inp.lapseTriggers.trackingFileExpired = .yes) :
    (evalComplementaryLifecycle inp).lifecycleStatus = .lapsedOrVoid := by
  apply (m264_4_lapse_verdict_voids_lifecycle inp hChron ?_).2.1
  unfold evalLapseTriggersM264_4
  simp only [Verdict.andAll, List.foldl, Verdict.and, h]
  apply statusAnd_eq_viol_left _ (evalNoLapseFlag_ne_conf _ _ _)
  apply statusAnd_eq_viol_left _ (evalDocketRenewalLapse_ne_conf inp.lapseTriggers)
  exact statusAnd_eq_viol_right (evalNoLapseFlag_ne_conf _ _ _) rfl

/-- `2004 IIK m. 264/4`: Islemden kaldirilan dava dosyasinin 1 ay icinde yenilenmemesi
    ihtiyati haczi hukumsuz kilar. -/
theorem m264_4_unrenewed_removed_file_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h : inp.lapseTriggers.suitFileRemovedNotRenewedInOneMonth = .yes) :
    (evalComplementaryLifecycle inp).lifecycleStatus = .lapsedOrVoid := by
  apply (m264_4_lapse_verdict_voids_lifecycle inp hChron ?_).2.1
  have hDockVal :
      optDateValid inp.lapseTriggers.fileRemovedFromDocketDate = true ∧
      optDateValid inp.lapseTriggers.docketRenewalDate = true ∧
      optDateValid inp.lapseTriggers.docketRenewalCheckAsOf = true := by
    unfold lifecycleChronologyAndDatesValid docketDatesValid at hChron
    simp only [Bool.and_eq_true] at hChron
    exact ⟨hChron.1.2.1.1.1, hChron.1.2.1.1.2, hChron.1.2.1.2⟩
  have hDockViol : (evalDocketRenewalLapseM264_4 inp.lapseTriggers).status = .viol := by
    simp [evalDocketRenewalLapseM264_4, hDockVal.1, hDockVal.2.1, hDockVal.2.2, h, Verdict.mkViol]
  unfold evalLapseTriggersM264_4
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  apply statusAnd_eq_viol_left _ (evalNoLapseFlag_ne_conf _ _ _)
  exact statusAnd_eq_viol_right
    (statusAnd_ne_conf (evalNoLapseFlag_ne_conf _ _ _) (evalNoLapseFlag_ne_conf _ _ _)) hDockViol

/-- `2004 IIK m. 264/4`: Davada haksiz cikma ihtiyati haczi hukumsuz kilar. -/
theorem m264_4_lost_suit_trigger_voids_lifecycle (inp : ComplementaryLifecycleInput)
    (hChron : lifecycleChronologyAndDatesValid inp = true)
    (h : inp.lapseTriggers.lostMainSuit = .yes) :
    (evalComplementaryLifecycle inp).lifecycleStatus = .lapsedOrVoid := by
  apply (m264_4_lapse_verdict_voids_lifecycle inp hChron ?_).2.1
  unfold evalLapseTriggersM264_4
  simp only [Verdict.andAll, List.foldl, Verdict.and, h]
  exact statusAnd_eq_viol_right
    (statusAnd_ne_conf
      (statusAnd_ne_conf (evalNoLapseFlag_ne_conf _ _ _) (evalNoLapseFlag_ne_conf _ _ _))
      (evalDocketRenewalLapse_ne_conf inp.lapseTriggers)) rfl

/-- `2004 IIK m. 264/4` istege bagli dosya yenileme 1 aylik tarih hesabi sinirlari:
    31 Ocak kaldirma -> 28 Subat Cumartesi -> 2 Mart Pazartesi yenileme (`.sat`),
    3 Mart gec yenileme (`.viol`), ters kronoloji (`.undet`), 2036 takvim disi (`.undet`),
    ve `docketRenewalCheckAsOf` acik/gecmis pencere denetimleri. -/
theorem m264_4_docket_renewal_one_month_boundaries :
    let base : LapseTriggersM264_4 :=
      { waivedTrackingOrSuit := .no
        trackingFileExpired := .no
        lostMainSuit := .no }
    let timelyClamped :=
      { base with
        fileRemovedFromDocketDate := some ⟨2026, 1, 31⟩
        docketRenewalDate := some ⟨2026, 3, 2⟩ }
    let lateClamped :=
      { base with
        fileRemovedFromDocketDate := some ⟨2026, 1, 31⟩
        docketRenewalDate := some ⟨2026, 3, 3⟩ }
    let invertedRenewal :=
      { base with
        fileRemovedFromDocketDate := some ⟨2026, 6, 10⟩
        docketRenewalDate := some ⟨2026, 6, 1⟩ }
    let outOfCoverage2036 :=
      { base with
        fileRemovedFromDocketDate := some ⟨2036, 5, 1⟩
        docketRenewalDate := some ⟨2036, 6, 10⟩ }
    let openCheck :=
      { base with
        fileRemovedFromDocketDate := some ⟨2026, 6, 1⟩
        docketRenewalCheckAsOf := some ⟨2026, 6, 20⟩ }
    let expiredCheck :=
      { base with
        fileRemovedFromDocketDate := some ⟨2026, 6, 1⟩
        docketRenewalCheckAsOf := some ⟨2026, 7, 2⟩ }
    (evalLapseTriggersM264_4 timelyClamped).status = .sat ∧
    (evalLapseTriggersM264_4 lateClamped).status = .viol ∧
    (evalLapseTriggersM264_4 invertedRenewal).status = .undet ∧
    (evalLapseTriggersM264_4 outOfCoverage2036).status = .undet ∧
    (evalLapseTriggersM264_4 openCheck).status = .undet ∧
    (evalLapseTriggersM264_4 expiredCheck).status = .viol := by
  decide

/-- `2004 IIK m. 264/5` (B2): Kesin icrai hacze donusme yalniz tarih/kronoloji gecerli,
    tum asamalar `.sat` VE kanunda sayilan uc acik halden en az biri `.yes` oldugunda
    gerceklesir. -/
theorem m264_5_conversion_requires_overall_sat_and_explicit_ground (inp : ComplementaryLifecycleInput)
    (hConv : (evalComplementaryLifecycle inp).convertsToIcraiHaciz = true) :
    lifecycleChronologyAndDatesValid inp = true ∧
    (evalComplementaryLifecycle inp).overallVerdict.status = .sat ∧
    (evalComplementaryLifecycle inp).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (inp.objectionPeriodExpiredWithoutObjectionM264_5 = .yes ∨
     inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 = .yes ∨
     inp.objectionAnnulledByMeritsCourtM264_5 = .yes) := by
  unfold evalComplementaryLifecycle at hConv ⊢
  cases hC : lifecycleChronologyAndDatesValid inp
  · simp [hC] at hConv
  · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hConv ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hConv
    rcases hConv with ⟨hSat, hTrig⟩
    refine ⟨trivial, hSat, by simp [hSat, hTrig], ?_⟩
    unfold conversionTriggerMetM264_5 at hTrig
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTrig
    rcases hTrig with (⟨h1, _⟩ | ⟨h2, _⟩) | ⟨h3, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

/-- `2004 IIK m. 264/5` (B2): Uc acik kanuni donusme halinden hicbiri `.yes` degilse
    ihtiyati haciz asla icrai hacze donusmez. -/
theorem m264_5_no_conversion_without_explicit_ground (inp : ComplementaryLifecycleInput)
    (h1 : inp.objectionPeriodExpiredWithoutObjectionM264_5 ≠ .yes)
    (h2 : inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 ≠ .yes)
    (h3 : inp.objectionAnnulledByMeritsCourtM264_5 ≠ .yes) :
    (evalComplementaryLifecycle inp).convertsToIcraiHaciz = false := by
  have hTrig : conversionTriggerMetM264_5 inp = false := by
    unfold conversionTriggerMetM264_5
    cases hc1 : inp.objectionPeriodExpiredWithoutObjectionM264_5 <;>
    cases hc2 : inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 <;>
    cases hc3 : inp.objectionAnnulledByMeritsCourtM264_5 <;>
    simp_all
  unfold evalComplementaryLifecycle
  split
  · rfl
  · simp [hTrig]

/-- `2004 IIK m. 264/5` (B2) somut regresyon teoremi:
    (1) Itiraz suresi dolmadan salt `debtorObjectedToPaymentOrder = .no` kesin hacze donusturmez;
    (2) Gecici kaldirma veya derdest incelemede salt `enforcementCourtRejectedRemoval = .no`
        kesin hacze donusturmez; yalniz uc acik kanuni halden biri `.yes` iken donusme olur. -/
theorem m264_5_conversion_witnesses_and_nonconversion_regression :
    let baseTracking : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 5⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .no
        executionDate := some ⟨2026, 6, 6⟩
        recordServiceDate := some ⟨2026, 6, 10⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 17⟩
        debtorObjectedToPaymentOrder := .no
        lapseTriggers := noLapseTriggers }
    let prematureNoObjection := baseTracking
    let path1ExpiredNoObjection :=
      { baseTracking with objectionPeriodExpiredWithoutObjectionM264_5 := .yes }
    let provisionalOrPendingRemoval : ComplementaryLifecycleInput :=
      { baseTracking with
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 22⟩
        objectionResponseKind := .removalAtEnforcementCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 29⟩
        enforcementCourtRejectedRemoval := .no
        objectionDefinitivelyRemovedByEnforcementCourtM264_5 := .no }
    let path2DefinitiveRemoval :=
      { provisionalOrPendingRemoval with
        objectionDefinitivelyRemovedByEnforcementCourtM264_5 := .yes }
    let path3AnnulledByMeritsCourt : ComplementaryLifecycleInput :=
      { baseTracking with
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 22⟩
        objectionResponseKind := .lawsuitAtGeneralCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 29⟩
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 9, 1⟩
        objectionAnnulledByMeritsCourtM264_5 := .yes }
    (evalComplementaryLifecycle prematureNoObjection).lifecycleStatus = .activeProvisional ∧
    (evalComplementaryLifecycle prematureNoObjection).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle provisionalOrPendingRemoval).lifecycleStatus = .activeProvisional ∧
    (evalComplementaryLifecycle provisionalOrPendingRemoval).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle path1ExpiredNoObjection).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle path2DefinitiveRemoval).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle path3AnnulledByMeritsCourt).lifecycleStatus = .convertedToDefinitiveSeizure := by
  decide

/-- `2004 IIK m. 264/5` (B2): Kesin icrai hacze donusme yalniz ilgili takip/dava yolu
    ve diger olgularla tam tutarli bir kanuni donusme sebebinin saglanmasi halinde olusur. -/
theorem m264_5_conversion_requires_consistent_ground (inp : ComplementaryLifecycleInput)
    (hConv : (evalComplementaryLifecycle inp).convertsToIcraiHaciz = true) :
    (inp.objectionPeriodExpiredWithoutObjectionM264_5 = .yes ∧
      hasInitiatedTracking inp = true ∧
      inp.debtorObjectedToPaymentOrder ≠ .yes) ∨
    (inp.objectionDefinitivelyRemovedByEnforcementCourtM264_5 = .yes ∧
      hasInitiatedTracking inp = true ∧
      isTrackingPath inp = true ∧
      inp.debtorObjectedToPaymentOrder = .yes ∧
      inp.objectionResponseKind = .removalAtEnforcementCourt ∧
      inp.enforcementCourtRejectedRemoval ≠ .yes) ∨
    (inp.objectionAnnulledByMeritsCourtM264_5 = .yes ∧
      hasInitiatedTracking inp = true ∧
      isM264_2AnnulmentSuitPath inp = true ∧
      inp.meritsOutcome = .creditorWon) := by
  unfold evalComplementaryLifecycle at hConv
  cases hC : lifecycleChronologyAndDatesValid inp
  · simp [hC] at hConv
  · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hConv
    simp only [Bool.and_eq_true, beq_iff_eq] at hConv
    have hTrig := hConv.2
    unfold conversionTriggerMetM264_5 conversionGround1ConsistentM264_5
      conversionGround2ConsistentM264_5 conversionGround3ConsistentM264_5 at hTrig
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hTrig
    rcases hTrig with (⟨h1, hTr, hNoObj⟩ | ⟨h2, ⟨⟨⟨⟨hTr, hPath⟩, hObj⟩, hKind⟩, hNoRej⟩⟩) |
      ⟨h3, ⟨⟨hTr, hAnn⟩, hWon⟩⟩
    · exact Or.inl ⟨h1, hTr, hNoObj⟩
    · exact Or.inr (Or.inl ⟨h2, hTr, hPath, hObj, hKind, hNoRej⟩)
    · exact Or.inr (Or.inr ⟨h3, hTr, hAnn, hWon⟩)

/-- `2004 IIK m. 264/5` (B2): Olgularla celiskili herhangi bir donusme bayragi
    (`evalConversionConsistencyM264_5 = .undet`) asla `.sat` veya
    `.convertedToDefinitiveSeizure` uretmez. -/
theorem m264_5_inconsistent_conversion_never_converts (inp : ComplementaryLifecycleInput)
    (hInc : (evalConversionConsistencyM264_5 inp).status = .undet) :
    (evalComplementaryLifecycle inp).overallVerdict.status ≠ .sat ∧
    (evalComplementaryLifecycle inp).lifecycleStatus ≠ .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle inp).convertsToIcraiHaciz = false := by
  unfold evalComplementaryLifecycle
  cases hC : lifecycleChronologyAndDatesValid inp
  · simp [Verdict.mkUndet]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNotSat : (Verdict.andAll [
        evalStage1ExecutionM261 inp.orderDate inp.executionRequest
          inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
        evalStage2ComplementaryM264_1 inp,
        evalStage2bObjectionResponseM264_2 inp,
        evalStage3PostJudgmentM264_3 inp,
        evalLapseTriggersM264_4 inp.lapseTriggers,
        evalConversionConsistencyM264_5 inp]).status ≠ .sat := by
      simp only [Verdict.andAll, List.foldl, Verdict.and]
      exact statusAnd_ne_sat_right (by rw [hInc]; decide)
    have hBeqFalse : ((Verdict.andAll [
        evalStage1ExecutionM261 inp.orderDate inp.executionRequest
          inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
        evalStage2ComplementaryM264_1 inp,
        evalStage2bObjectionResponseM264_2 inp,
        evalStage3PostJudgmentM264_3 inp,
        evalLapseTriggersM264_4 inp.lapseTriggers,
        evalConversionConsistencyM264_5 inp]).status == .sat) = false := by
      cases hS : (Verdict.andAll [
          evalStage1ExecutionM261 inp.orderDate inp.executionRequest
            inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
          evalStage2ComplementaryM264_1 inp,
          evalStage2bObjectionResponseM264_2 inp,
          evalStage3PostJudgmentM264_3 inp,
          evalLapseTriggersM264_4 inp.lapseTriggers,
          evalConversionConsistencyM264_5 inp]).status
      · exact absurd hS hNotSat
      · rfl
      · rfl
      · rfl
    refine ⟨hNotSat, ?_, by simp [hBeqFalse]⟩
    cases hS : (Verdict.andAll [
        evalStage1ExecutionM261 inp.orderDate inp.executionRequest
          inp.filedAtCompetentEnforcementOfficeM261_1 inp.executionRequestCheckAsOf,
        evalStage2ComplementaryM264_1 inp,
        evalStage2bObjectionResponseM264_2 inp,
        evalStage3PostJudgmentM264_3 inp,
        evalLapseTriggersM264_4 inp.lapseTriggers,
        evalConversionConsistencyM264_5 inp]).status
    · exact absurd hS hNotSat
    · simp
    · simp
    · simp

/-- `2004 IIK m. 264/5` (B2) celiskili donusme kayitlari karsi-ornek regresyon teoremi:
    (1) Borclu odeme emrine itiraz etmemisken icra mahkemesince kesin kaldirma iddiasi -> `.undet`;
    (2) Takip baslatilmamis derdest esas davasinda (`beforeSuitOrTracking` + `mainLawsuit`
        ve `duringPendingSuit`) itiraz suresi dolumu iddiasi -> `.undet`;
    (3) Derdest itirazin iptali davasinda (`meritsOutcome = .pending`) mahkemece itirazin
        iptali iddiasi -> `.undet`;
    (4) Icra mahkemesi kaldirmayi reddetmisken kesin kaldirma iddiasi -> `.undet`. -/
theorem m264_5_inconsistent_conversion_counterexamples_regression :
    let baseTracking : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 8⟩
        debtorObjectedToPaymentOrder := .no
        lapseTriggers := noLapseTriggers }
    let removalWithoutObjection : ComplementaryLifecycleInput :=
      { baseTracking with
        objectionDefinitivelyRemovedByEnforcementCourtM264_5 := .yes }
    let expiryInPendingMainSuit : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .mainLawsuit
        complementaryFiling := .filedOn ⟨2026, 6, 8⟩
        meritsOutcome := .pending
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let expiryInDuringPendingSuit : ComplementaryLifecycleInput :=
      { context := .duringPendingSuit
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        meritsOutcome := .pending
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let annulmentWhileSuitPending : ComplementaryLifecycleInput :=
      { baseTracking with
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 15⟩
        objectionResponseKind := .lawsuitAtGeneralCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 19⟩
        meritsOutcome := .pending
        objectionAnnulledByMeritsCourtM264_5 := .yes }
    let definitiveRemovalAfterRejection : ComplementaryLifecycleInput :=
      { baseTracking with
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 15⟩
        objectionResponseKind := .removalAtEnforcementCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 18⟩
        enforcementCourtRejectedRemoval := .yes
        removalRejectionNoticeDate := some ⟨2026, 6, 25⟩
        postRejectionLawsuitFiling := .filedOn ⟨2026, 7, 1⟩
        meritsOutcome := .pending
        objectionDefinitivelyRemovedByEnforcementCourtM264_5 := .yes }
    (evalComplementaryLifecycle removalWithoutObjection).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle removalWithoutObjection).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle removalWithoutObjection).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle expiryInPendingMainSuit).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle expiryInPendingMainSuit).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle expiryInPendingMainSuit).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle expiryInDuringPendingSuit).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle expiryInDuringPendingSuit).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle expiryInDuringPendingSuit).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle annulmentWhileSuitPending).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle annulmentWhileSuitPending).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle annulmentWhileSuitPending).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle definitiveRemovalAfterRejection).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle definitiveRemovalAfterRejection).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle definitiveRemovalAfterRejection).convertsToIcraiHaciz = false := by
  decide

/-- `2004 IIK m. 264/4` (M2) evrensel kronoloji teoremi: `judgmentNoticeDate` (`some j`)
    mevcutken ayni davanin islemden kaldirilma (`fileRemovedFromDocketDate`) veya yenileme
    (`docketRenewalDate`) tarihi `j` tarihinden sonraysa `docketDatesValid` ve
    `lifecycleChronologyAndDatesValid` `false` olur ve yasam dongusu `.undet` doner. -/
theorem m264_4_docket_after_judgment_invalidates_chronology (inp : ComplementaryLifecycleInput)
    (jDate : SimpleDate)
    (hJ : inp.judgmentNoticeDate = some jDate)
    (hAfter :
      (∃ remDate, inp.lapseTriggers.fileRemovedFromDocketDate = some remDate ∧
        dateLe remDate jDate = false) ∨
      (∃ renDate, inp.lapseTriggers.docketRenewalDate = some renDate ∧
        dateLe renDate jDate = false)) :
    docketDatesValid inp = false ∧
    lifecycleChronologyAndDatesValid inp = false ∧
    (evalComplementaryLifecycle inp).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle inp).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle inp).convertsToIcraiHaciz = false := by
  have hDock : docketDatesValid inp = false := by
    unfold docketDatesValid
    rcases hAfter with ⟨remDate, hRem, hLt⟩ | ⟨renDate, hRen, hLt⟩
    · simp [hJ, hRem, hLt]
    · simp [hJ, hRen, hLt]
  have hChron : lifecycleChronologyAndDatesValid inp = false := by
    simp [lifecycleChronologyAndDatesValid, hDock]
  have hUnd := lifecycle_invalid_date_or_chronology_always_undet inp hChron
  exact ⟨hDock, hChron, hUnd.1, hUnd.2.1, hUnd.2.2⟩

/-- `2004 IIK m. 264/4` (M2) somut karsi-ornek regresyon teoremi:
    Itirazin iptali davasi `2026-06-05`, hukum tebligi `2026-09-01` iken, hukumden sonraki
    islemden kaldirma (`2026-10-01`) ve yenileme (`2026-10-02` veya `2026-11-04`) kayitlari
    ile hukumden once kaldirilip hukumden sonra yenilenen (`2026-08-15` -> `2026-09-05`)
    kayitlarin tamami `.undet` doner; hukumden once kaldirilip suresinde yenilenen
    (`2026-08-01` -> `2026-08-20`) kayit ise gecerli kronolojiyle donusur. -/
theorem m264_4_docket_after_judgment_counterexamples_regression :
    let base : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 5, 20⟩
        executionRequest := .filedOn ⟨2026, 5, 21⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 5, 22⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 5, 25⟩
        debtorObjectedToPaymentOrder := .yes
        objectionServiceDate := some ⟨2026, 6, 1⟩
        objectionResponseKind := .lawsuitAtGeneralCourt
        objectionResponseFiling := .filedOn ⟨2026, 6, 5⟩
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 9, 1⟩
        objectionAnnulledByMeritsCourtM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let afterJudgmentTimelyRenewal :=
      { base with
        lapseTriggers :=
          { noLapseTriggers with
            fileRemovedFromDocketDate := some ⟨2026, 10, 1⟩
            docketRenewalDate := some ⟨2026, 10, 2⟩ } }
    let afterJudgmentLateRenewal :=
      { base with
        lapseTriggers :=
          { noLapseTriggers with
            fileRemovedFromDocketDate := some ⟨2026, 10, 1⟩
            docketRenewalDate := some ⟨2026, 11, 4⟩ } }
    let renewedAfterJudgment :=
      { base with
        lapseTriggers :=
          { noLapseTriggers with
            fileRemovedFromDocketDate := some ⟨2026, 8, 15⟩
            docketRenewalDate := some ⟨2026, 9, 5⟩ } }
    let validBeforeJudgment :=
      { base with
        lapseTriggers :=
          { noLapseTriggers with
            fileRemovedFromDocketDate := some ⟨2026, 8, 1⟩
            docketRenewalDate := some ⟨2026, 8, 20⟩ } }
    lifecycleChronologyAndDatesValid afterJudgmentTimelyRenewal = false ∧
    (evalComplementaryLifecycle afterJudgmentTimelyRenewal).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle afterJudgmentTimelyRenewal).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle afterJudgmentTimelyRenewal).convertsToIcraiHaciz = false ∧
    lifecycleChronologyAndDatesValid afterJudgmentLateRenewal = false ∧
    (evalComplementaryLifecycle afterJudgmentLateRenewal).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle afterJudgmentLateRenewal).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle afterJudgmentLateRenewal).convertsToIcraiHaciz = false ∧
    lifecycleChronologyAndDatesValid renewedAfterJudgment = false ∧
    (evalComplementaryLifecycle renewedAfterJudgment).overallVerdict.status = .undet ∧
    lifecycleChronologyAndDatesValid validBeforeJudgment = true ∧
    (evalComplementaryLifecycle validBeforeJudgment).lifecycleStatus = .convertedToDefinitiveSeizure := by
  decide

/-- Asama-arasi takvim gecerliligi ve kronoloji regresyonu (M2):
    (1) `duringPendingTracking` kipinde `2026-02-30` gecersiz tarihi asla donusme uretmez (`.undet`);
    (2) `duringPendingTracking` kipinde ters `execReqDate > executionDate` `.undet` doner;
    (3) Ters `complementaryFiling > judgmentNoticeDate` `.undet` doner;
    (4) Ters `executionDate > recordServiceDate` `.undet` doner;
    (5) Ters `judgmentNoticeDate > postJudgmentTrackingFiling` `.undet` doner. -/
theorem lifecycle_cross_stage_invalid_and_inverted_dates_regression :
    let invalidDateInPendingTracking : ComplementaryLifecycleInput :=
      { context := .duringPendingTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executionDate := some ⟨2026, 2, 30⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let invertedExecBeforeReqInPendingTracking : ComplementaryLifecycleInput :=
      { context := .duringPendingTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 8⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executionDate := some ⟨2026, 6, 5⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let invertedJudgmentBeforeStage2 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .mainLawsuit
        complementaryFiling := .filedOn ⟨2026, 6, 10⟩
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 6, 8⟩
        postJudgmentTrackingFiling := .filedOn ⟨2026, 6, 20⟩
        lapseTriggers := noLapseTriggers }
    let invertedServiceBeforeExec : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 10⟩
        recordServiceDate := some ⟨2026, 6, 6⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 12⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let invertedTrackingBeforeJudgment : ComplementaryLifecycleInput :=
      { context := .duringPendingSuit
        orderDate := ⟨2026, 1, 10⟩
        executionRequest := .filedOn ⟨2026, 1, 15⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 1, 31⟩
        postJudgmentTrackingFiling := .filedOn ⟨2026, 1, 25⟩
        lapseTriggers := noLapseTriggers }
    (evalComplementaryLifecycle invalidDateInPendingTracking).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle invalidDateInPendingTracking).lifecycleStatus = .undetermined ∧
    (evalComplementaryLifecycle invalidDateInPendingTracking).convertsToIcraiHaciz = false ∧
    (evalComplementaryLifecycle invertedExecBeforeReqInPendingTracking).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle invertedJudgmentBeforeStage2).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle invertedServiceBeforeExec).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle invertedTrackingBeforeJudgment).overallVerdict.status = .undet := by
  decide

/-! #### 7.4. Alt sistem 3 teoremleri (`2004 IIK m. 265`) -/

/-- `2004 IIK m. 265/1`: Borclu dinlenerek verilen ihtiyati haciz kararina karsi
    borclunun itiraz yolu tum 8 okumada kapalidir (`.viol`). -/
theorem m265_1_heard_debtor_cannot_object (r : ProvisionalAttachmentReading)
    (inp : ObjectionInputM265)
    (hp : inp.party = .debtor)
    (hh : inp.orderedWithoutHearingDebtor = .no) :
    (evalObjectionM265 r inp).status = .viol := by
  unfold evalObjectionM265
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hSt : (evalObjectionStandingM265 r inp).status = .viol := by
    simp [evalObjectionStandingM265, hp, hh, Verdict.mkViol]
  have s1 := statusAnd_eq_viol_left hSt (evalObjectionGround_ne_conf inp.party inp.ground)
  exact statusAnd_eq_viol_left s1 (evalObjectionDeadline_ne_conf inp)

/-- `2004 IIK m. 265/1`: Borclunun dinlenip dinlenmedigi bilinmiyorsa (`.unknown`)
    itiraz asla `.sat` olmaz. -/
theorem m265_1_ex_parte_unknown_debtor_never_sat (r : ProvisionalAttachmentReading)
    (inp : ObjectionInputM265)
    (hp : inp.party = .debtor)
    (hu : inp.orderedWithoutHearingDebtor = .unknown) :
    (evalObjectionM265 r inp).status ≠ .sat := by
  unfold evalObjectionM265
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hSt : (evalObjectionStandingM265 r inp).status ≠ .sat := by
    simp [evalObjectionStandingM265, hp, hu, Verdict.mkUndet]
  exact statusAnd_ne_sat_left (statusAnd_ne_sat_left hSt)

/-- `2004 IIK m. 265/1` (M1) regresyon teoremi:
    Haciz `2026-06-01`, tutanak tebligi `2026-06-08`, borclu itirazi `2026-06-10` iken
    `executedInDebtorPresence` alani bos birakildiginda (`.unknown`) sonuc asla sessizce
    huzurda icra varsayilarak `.viol` olmaz; tum 8 okumada `.undet` doner. -/
theorem m265_1_omitted_debtor_presence_is_undet_regression (r : ProvisionalAttachmentReading) :
    let inp : ObjectionInputM265 :=
      { party := .debtor
        ground := .attachmentGrounds
        orderedWithoutHearingDebtor := .yes
        executionDate := some ⟨2026, 6, 1⟩
        recordServiceDate := some ⟨2026, 6, 8⟩
        objectionFiling := .filedOn ⟨2026, 6, 10⟩ }
    (evalObjectionM265 r inp).status = .undet := by
  cases r with
  | mk p a t => cases p <;> cases a <;> cases t <;> decide

/-- `2004 IIK m. 265/1`: Borclunun kabul edilen itiraz sebepleri sebepler, yetki ve
    teminat ile sinirlidir; esas/diger sebepler `.viol` olur. -/
theorem m265_1_debtor_allowed_grounds :
    (evalObjectionGroundM265 .debtor .attachmentGrounds).status = .sat ∧
    (evalObjectionGroundM265 .debtor .courtVenue).status = .sat ∧
    (evalObjectionGroundM265 .debtor .security).status = .sat ∧
    (evalObjectionGroundM265 .debtor .meritsOrOther).status = .viol := by
  decide

/-- `2004 IIK m. 265/2`: Ucuncu kisi mahkemenin yetkisine itiraz edemez; `courtVenue`
    sebebi tum 8 okumada kesinlikle `.viol` olur. -/
theorem m265_2_third_party_cannot_object_to_venue (r : ProvisionalAttachmentReading)
    (inp : ObjectionInputM265)
    (hp : inp.party = .thirdParty)
    (hg : inp.ground = .courtVenue) :
    (evalObjectionM265 r inp).status = .viol := by
  unfold evalObjectionM265
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hGr : (evalObjectionGroundM265 inp.party inp.ground).status = .viol := by
    simp [evalObjectionGroundM265, hp, hg, Verdict.mkViol]
  have s1 := statusAnd_eq_viol_right (evalObjectionStanding_ne_conf r inp) hGr
  exact statusAnd_eq_viol_left s1 (evalObjectionDeadline_ne_conf inp)

/-- `2004 IIK m. 265/2`: Ucuncu kisinin kabul edilen itiraz sebepleri yalniz sebepler
    veya teminattir; yetki ve esas/diger sebepler `.viol` olur. -/
theorem m265_2_third_party_allowed_grounds :
    (evalObjectionGroundM265 .thirdParty .attachmentGrounds).status = .sat ∧
    (evalObjectionGroundM265 .thirdParty .security).status = .sat ∧
    (evalObjectionGroundM265 .thirdParty .courtVenue).status = .viol ∧
    (evalObjectionGroundM265 .thirdParty .meritsOrOther).status = .viol := by
  decide

/-- `2004 IIK m. 265/2`: Menfaati ihlal edilmeyen ucuncu kisinin itirazi tum 8 okumada `.viol` olur. -/
theorem m265_2_third_party_no_interest_always_viol (r : ProvisionalAttachmentReading)
    (inp : ObjectionInputM265)
    (hp : inp.party = .thirdParty)
    (hi : inp.thirdPartyInterestAffected = .no) :
    (evalObjectionM265 r inp).status = .viol := by
  unfold evalObjectionM265
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have hSt : (evalObjectionStandingM265 r inp).status = .viol := by
    simp [evalObjectionStandingM265, hp, hi, Verdict.mkViol]
  have s1 := statusAnd_eq_viol_left hSt (evalObjectionGround_ne_conf inp.party inp.ground)
  exact statusAnd_eq_viol_left s1 (evalObjectionDeadline_ne_conf inp)

/-- R3 okuma duyarliligi tanigi: sinirda kalan dolayli ucuncu kisi menfaatinde
    `r_orthodox` `.sat`, `r_strict` `.viol` uretir. -/
theorem m265_2_third_party_direct_interest_reading_sensitivity :
    let inp : ObjectionInputM265 :=
      { party := .thirdParty
        ground := .security
        thirdPartyInterestAffected := .yes
        thirdPartyBorderlineIndirectInterest := true
        executionDate := some ⟨2026, 6, 4⟩
        thirdPartyLearningDate := some ⟨2026, 6, 10⟩
        objectionFiling := .filedOn ⟨2026, 6, 17⟩ }
    (evalObjectionM265 r_orthodox inp).status = .sat ∧
    (evalObjectionM265 r_strict inp).status = .viol := by
  decide

/-- `2004 IIK m. 265/1-2`: 7 gunluk itiraz suresi kactiginda (`.viol`) itiraz tum 8
    okumada reddedilir (`.viol`). -/
theorem m265_deadline_expired_voids_objection (r : ProvisionalAttachmentReading)
    (inp : ObjectionInputM265)
    (hd : (evalObjectionDeadlineM265 inp).status = .viol) :
    (evalObjectionM265 r inp).status = .viol := by
  unfold evalObjectionM265
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  have p1 := statusAnd_ne_conf (evalObjectionStanding_ne_conf r inp)
    (evalObjectionGround_ne_conf inp.party inp.ground)
  exact statusAnd_eq_viol_right p1 hd

/-- `2004 IIK m. 265/1-2` somut 7 gunluk sure taniklari: borclu huzurda, borclu
    yoklugunda (tutanak tebligi) ve ucuncu kisi ogrenme tarihinden 7 gun siniri. -/
theorem m265_concrete_seven_day_objection_examples :
    let debtorPresentTimely : ObjectionInputM265 :=
      { party := .debtor
        ground := .courtVenue
        orderedWithoutHearingDebtor := .yes
        executedInDebtorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        objectionFiling := .filedOn ⟨2026, 6, 11⟩ }
    let debtorAbsentLate : ObjectionInputM265 :=
      { party := .debtor
        ground := .attachmentGrounds
        orderedWithoutHearingDebtor := .yes
        executedInDebtorPresence := .no
        executionDate := some ⟨2026, 6, 4⟩
        recordServiceDate := some ⟨2026, 6, 8⟩
        objectionFiling := .filedOn ⟨2026, 6, 16⟩ }
    let thirdPartyTimely : ObjectionInputM265 :=
      { party := .thirdParty
        ground := .attachmentGrounds
        thirdPartyInterestAffected := .yes
        executionDate := some ⟨2026, 6, 4⟩
        thirdPartyLearningDate := some ⟨2026, 6, 10⟩
        objectionFiling := .filedOn ⟨2026, 6, 17⟩ }
    (evalObjectionM265 r_orthodox debtorPresentTimely).status = .sat ∧
    (evalObjectionM265 r_orthodox debtorAbsentLate).status = .viol ∧
    (evalObjectionM265 r_orthodox thirdPartyTimely).status = .sat := by
  decide

/-- `2004 IIK m. 265/5` evrensel degismezi: Bolge Adliye Mahkemesinin itiraz uzerine
    verecegi karar her durumda kesindir. -/
theorem m265_5_bam_decision_always_final (remedy : ObjectionRemedyKind) (stay : Bool) :
    (evalObjectionRemedyM265_5 remedy stay).bamDecisionFinal = true := by
  cases remedy <;> cases stay <;> rfl

/-- `2004 IIK m. 265/5` evrensel degismezi: istinaf basvurusu ihtiyati haciz
    kararinin icrasini hicbir halde durdurmaz (`m. 265/5 c. 3`). -/
theorem m265_5_istinaf_never_stays_execution (remedy : ObjectionRemedyKind) (stay : Bool) :
    (evalObjectionRemedyM265_5 remedy stay).staysExecution = false := by
  cases remedy <;> cases stay <;> rfl

/-- `2004 IIK m. 265/5` (M4): Istinaf basvurusu icranin durdurulmasi talep edilse dahi
    her durumda kabul edilebilirdir (`appealAdmissibility = .sat`). -/
theorem m265_5_istinaf_always_admissible (stay : Bool) :
    (evalObjectionRemedyM265_5 .istinafToBam stay).appealAdmissibility.status = .sat := by
  cases stay <;> rfl

/-- `2004 IIK m. 265/5` (M4): Icranin durdurulmasi talebi her durumda reddedilir
    (`stayRequestResult = some .viol`), talep yoksa `none` doner. -/
theorem m265_5_stay_request_separated (remedy : ObjectionRemedyKind) :
    ((evalObjectionRemedyM265_5 remedy true).stayRequestResult.map Verdict.status) = some .viol ∧
    (evalObjectionRemedyM265_5 remedy false).stayRequestResult = none := by
  cases remedy <;> decide

/-- `2004 IIK m. 265/5`: BAM kararina karsi temyiz yolu her durumda `.viol` olarak kapanir. -/
theorem m265_5_temyiz_always_viol (stay : Bool) :
    (evalObjectionRemedyM265_5 .temyizToYargitay stay).appealAdmissibility.status = .viol := by
  cases stay <;> rfl

/-- `2004 IIK m. 265/5` (M4) somut regresyon teoremi: durdurma talepli istinafta
    istinaf basvurusu `.sat` kalirken yalniz durdurma talebi `.viol` olur ve icra durmaz. -/
theorem m265_5_istinaf_admissibility_vs_stay_regression :
    let plain := evalObjectionRemedyM265_5 .istinafToBam false
    let withStay := evalObjectionRemedyM265_5 .istinafToBam true
    let temyiz := evalObjectionRemedyM265_5 .temyizToYargitay false
    plain.appealAdmissibility.status = .sat ∧
    plain.stayRequestResult = none ∧
    plain.staysExecution = false ∧
    withStay.appealAdmissibility.status = .sat ∧
    withStay.stayRequestResult.map Verdict.status = some .viol ∧
    withStay.staysExecution = false ∧
    temyiz.appealAdmissibility.status = .viol := by
  decide

/-! ### 8. Derleme-zamani `example` regresyon ve negatif kontrol pozitif ikizleri -/

/-- Pozitif ikiz (`NC48`): 10 gunluk `m. 261/1` suresi ve 7 gunluk `m. 264/1` suresi
    kactiginda her iki senaryo da kesinlikle `.viol` / `.lapsedOrVoid` verir. -/
example :
    let lapsed261 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 12⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 13⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 15⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let lapsed264 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2026, 6, 1⟩
        executionRequest := .filedOn ⟨2026, 6, 3⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2026, 6, 4⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2026, 6, 12⟩
        debtorObjectedToPaymentOrder := .no
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    (evalComplementaryLifecycle lapsed261).overallVerdict.status = .viol ∧
    (evalComplementaryLifecycle lapsed261).lifecycleStatus = .lapsedOrVoid ∧
    (evalComplementaryLifecycle lapsed264).overallVerdict.status = .viol ∧
    (evalComplementaryLifecycle lapsed264).lifecycleStatus = .lapsedOrVoid := by
  decide

/-- Pozitif ikiz (`NC49`): Tam rehinli alacak kesinlikle `.viol` olur; vadesi gelmemis
    borcta uygun ve fiilen icra edilmis ihtiyati haciz ise yalniz asil borcluyu muaccel
    kilar, kefile veya muteselsil borcluya sirayet etmez. -/
example :
    let pledgedInp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .yes
        pledgeClearlyInsufficientForBalance := .no
        debtMatured := .yes
        approxProofOfClaim := .yes }
    let unmaturedInp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .no
        approxProofOfClaim := .yes
        noFixedDomicile := .no
        evasionPurposeToEscapeObligations := .yes
        concealmentFlightOrCreditorRightsFraudAct := .yes
        attachmentActuallyLevied := .yes }
    let unmRes := evalEligibility r_orthodox unmaturedInp
    (evalEligibility r_orthodox pledgedInp).verdict.status = .viol ∧
    unmRes.verdict.status = .sat ∧
    unmRes.acceleration.acceleratesDebtor = .yes ∧
    unmRes.acceleration.acceleratesThirdParties = false ∧
    (evalAccelerationClaim unmRes .primaryDebtor).status = .sat ∧
    (evalAccelerationClaim unmRes .surety).status = .viol ∧
    (evalAccelerationClaim unmRes .jointCoDebtor).status = .viol := by
  decide

/-- R2 okuma duyarliligi, `m. 264/3` derdest dava 1 aylik uzama ve takvim disi (2036)
    koruma regresyonu. -/
example :
    let borderlineInp : EligibilityInput :=
      { isMonetaryClaim := .yes
        securedByPledge := .no
        debtMatured := .yes
        approxProofOfClaim := .yes
        borderlineApproxProof := true }
    let pendingSuitTimelyClamped : ComplementaryLifecycleInput :=
      { context := .duringPendingSuit
        orderDate := ⟨2026, 1, 10⟩
        executionRequest := .filedOn ⟨2026, 1, 15⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        meritsOutcome := .creditorWon
        judgmentNoticeDate := some ⟨2026, 1, 31⟩
        postJudgmentTrackingFiling := .filedOn ⟨2026, 3, 2⟩
        objectionPeriodExpiredWithoutObjectionM264_5 := .yes
        lapseTriggers := noLapseTriggers }
    let outOfRange2036 : ComplementaryLifecycleInput :=
      { context := .beforeSuitOrTracking
        orderDate := ⟨2036, 5, 1⟩
        executionRequest := .filedOn ⟨2036, 5, 15⟩
        filedAtCompetentEnforcementOfficeM261_1 := .yes
        executedInCreditorPresence := .yes
        executionDate := some ⟨2036, 5, 16⟩
        complementaryAction := .trackingRequest
        complementaryFiling := .filedOn ⟨2036, 5, 18⟩
        debtorObjectedToPaymentOrder := .no
        lapseTriggers := noLapseTriggers }
    (evalEligibility r_orthodox borderlineInp).verdict.status = .sat ∧
    (evalEligibility r_strict borderlineInp).verdict.status = .viol ∧
    (evalComplementaryLifecycle pendingSuitTimelyClamped).lifecycleStatus = .convertedToDefinitiveSeizure ∧
    (evalComplementaryLifecycle outOfRange2036).overallVerdict.status = .undet ∧
    (evalComplementaryLifecycle outOfRange2036).lifecycleStatus = .undetermined := by
  decide

/-- 6325 m. 18/A-16 regresyonu: 03.03.2026 huzurda icra, 04.03-24.03 arabuluculuk; dava
    27.03.2026'da suresindedir. Arabuluculuk olmadan ayni dava gectir; takip talebinde yalniz
    durmayla suresinde kalan basvuru `.undet`'tir. -/
theorem m264_1_mediation_suspension_regression :
    let base : ComplementaryLifecycleInput := {
      context := .beforeSuitOrTracking, orderDate := ⟨2026, 3, 2⟩,
      executedInCreditorPresence := .yes, executionDate := some ⟨2026, 3, 3⟩,
      complementaryAction := .mainLawsuit, complementaryFiling := .filedOn ⟨2026, 3, 27⟩ }
    let mediated : ComplementaryLifecycleInput := { base with
      mediationStartDate := some ⟨2026, 3, 4⟩, mediationFinalMinutesDate := some ⟨2026, 3, 24⟩ }
    (evalStage2ComplementaryM264_1 base).status = .viol ∧
    (evalStage2ComplementaryM264_1 mediated).status = .sat ∧
    (evalStage2ComplementaryM264_1 { mediated with complementaryAction := .trackingRequest }).status =
      .undet := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalIikM19Deadline ⟨2026, 10, 21⟩ ⟨2026, 10, 28⟩ (.filedOn ⟨2026, 10, 30⟩)
      "a" "b" "c" "d" "e").status = .undet ∧
    (evalIikM19Deadline ⟨2026, 10, 21⟩ ⟨2026, 10, 28⟩ (.notFiled ⟨2026, 10, 30⟩)
      "a" "b" "c" "d" "e").status = .undet ∧
    (evalIikM19Deadline ⟨2026, 10, 21⟩ ⟨2026, 10, 28⟩ (.filedOn ⟨2026, 11, 2⟩)
      "a" "b" "c" "d" "e").status = .viol := by
  decide

end TrLaw.Reasoning.ProvisionalAttachmentDefeasible

/-
  TrLaw/Reasoning/CivilProcedureRemediesDefeasible.lean
  6100 sayili Hukuk Muhakemeleri Kanunu (HMK m. 77, m. 94, m. 102-104, m. 114,
  m. 115, m. 120, m. 303, m. 341, m. 345, m. 348, m. 361, m. 362, m. 366, Ek m. 1,
  m. 389-391, m. 394, m. 397, m. 439; 7550/20, AYM K.2026/48 ve 7589/25
  degisiklikleri dahil), 4686 sayili Milletlerarasi Tahkim Kanunu (MTK m. 15),
  6102 sayili Turk Ticaret Kanunu (TTK m. 5/A) ve 6325 sayili Hukuk
  Uyusmazliklarinda Arabuluculuk Kanunu (HUAK m. 18/A) uzerinde bozulabilir
  (defeasible) medeni usul, kanun yollari, gecici hukuki koruma ve hakem karari
  iptali modeli (Lean 4, sifir acik kanit, sifir Mathlib, yalniz standart cekirdek
  aksiyomlari).

  Dort alt sistem:
    1. Dava sartlari, kesin hukum, derdestlik ve ticari zorunlu arabuluculuk
       (HMK m. 77, 94, 114/1-c-ch-f-g-ı-i, 115, 120/2, 303/1-5; TTK m. 5/A; HUAK m. 18/A)
    2. Kanun yollari (istinaf & temyiz), 7550/20 parasal sinir tarih rejimi,
       AYM K.2026/48 ara donemi, 7589/25 BAM yeni esas karari istisnasi (m. 362/3),
       katilma yoluyla basvuru (m. 348, m. 366) ve aleyhe bozma yasagi
    3. Ihtiyati tedbir kosullari, m. 397/1 2 haftalik tamamlayici islem dusumu,
       HUAK m. 18/A-16 arabuluculuk durmasi ve m. 341/1-b - m. 391/3 - m. 394 - m. 362/1-f
       kanun yolu / itiraz ayrimi
    4. Hakem kararinin iptali: ic tahkim (HMK m. 439) vs milletlerarasi tahkim
       (MTK m. 15), esastan inceleme (revision au fond) yasagi, resen iptal
       nedenleri, kismi/tam feragat ve icranin durdurulmasi
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.CivilProcedureRemediesDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-! ### 0. Takvim, tarih sirasi ve sure yardimcilari -/

/-- Takvim tarihi gecerliligi: `year ≥ 1970` sarti ile `TextReader.isValidCalendarDate` saricisi.
    `Tatiller2429.daysBeforeYear` 1970 oncesini 0'a sabitlediginden `1970` oncesi tum tarihler
    ve `0000-01-01` gibi gecersiz tarihler reddedilir (guvenli `.undet`). -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  d.year ≥ 1970 && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Iki tarihin hem takvimce gecerli (`year ≥ 1970` dahil) hem kronolojik sirali (`d1 <= d2`) olmasi. -/
def isValidOrderedDates (d1 d2 : SimpleDate) : Bool :=
  isValidSimpleDate d1 && isValidSimpleDate d2 && dateLe d1 d2

/-- HMK m. 102-104 adli tatil uzamasi: adli tatile tabi surelerde ham son gun
    20 Temmuz - 31 Agustos araligina rastlarsa 7 Eylul'e uzar. -/
def applyRecessExtension (raw : SimpleDate) (subjectToRecess : Bool) : SimpleDate :=
  if subjectToRecess && inHmkRecess raw then ⟨raw.year, 9, 7⟩ else raw

/-- Ham son gun uzerinden adli tatil (varsa) ve `HMK m. 93` / `2429` is gunu uzamasi. -/
def computeProceduralDeadline (raw : SimpleDate) (subjectToRecess : Bool) : SimpleDate :=
  nextBusinessDay (applyRecessExtension raw subjectToRecess)

/-- Sure hesabinda hem ham son gunun hem de `nextBusinessDay` taramasinin
    2020-2035 Diyanet dini tatil tablosu kapsaminda oldugunu denetler. -/
def proceduralDeadlineCalendarVerified (raw : SimpleDate) (subjectToRecess : Bool) : Bool :=
  let afterRecess := applyRecessExtension raw subjectToRecess
  inReligiousCalendarRange raw &&
    (nextBusinessDayCalendarStatus afterRecess == .verified2020_2035)

/-- Sure denetimi, erken (guvenli) ve gec okuma ayrimiyla:
    - `primarySubject`: erken okumada m. 104 uzamasi uygulanir mi?
    - `latestSubject`: gec okumada uygulanir mi? (Is sinifi bilinmiyorsa erken okuma uzatmaz,
      gec okuma uzatir.)
    - `periodStart`: surenin basladigi gun; 2020 durma penceresiyle (7226 gecici m. 1)
      ortusme denetimi icindir.

    Sonuc:
    - Gecersiz tarih → `.undet`.
    - Erken son gune kadar → `.sat`.
    - Erken ve gec son gun arasinda → `.undet` (okumaya duyarli: HGK'nin 8 Eylul sayimi,
      is gunune kaydirmanin tatile dusurdugu son gun, is sinifi veya yarim gun arefe); asla `.viol`.
    - Gec son gunden sonra: 7226 durma penceresiyle ortusuyorsa `.undet`; 2020-2035 dini tatil
      takvimi dogrulanmissa `.viol`; aksi halde `.undet`. -/
def evalDeadlineBoundWith (actionDate rawDeadline : SimpleDate)
    (primarySubject latestSubject : Bool)
    (expiredCode outOfCoverageCode : String) (periodStart : Option SimpleDate := none) : Verdict :=
  if !(isValidSimpleDate actionDate && isValidSimpleDate rawDeadline) then
    Verdict.mkUndet (.missingFact "gecersiz_takvim_tarihi_veya_ham_son_gun")
  else if dateLe actionDate (computeProceduralDeadline rawDeadline primarySubject) then
    Verdict.mkSat
  else if dateLe actionDate (hmkLatestReadingDeadline rawDeadline latestSubject) then
    Verdict.mkUndet (.openTexture (.custom "hmk6100_m102_104_sure_sonu_okumaya_duyarli"))
  else if periodStart.any
      (fun st => overlapsSuspension7226 st (hmkLatestReadingDeadline rawDeadline latestSubject)) then
    Verdict.mkUndet (.missingFact "sk7226_gecici1_2020_durma_suresi_hesaplanmadi")
  else if proceduralDeadlineCalendarVerified rawDeadline primarySubject then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact outOfCoverageCode)

/-- Adli tatile tabiligi belli surelerde `evalDeadlineBoundWith`. -/
def evalDeadlineBound (actionDate rawDeadline : SimpleDate) (subjectToRecess : Bool)
    (expiredCode outOfCoverageCode : String) (periodStart : Option SimpleDate := none) : Verdict :=
  evalDeadlineBoundWith actionDate rawDeadline subjectToRecess subjectToRecess
    expiredCode outOfCoverageCode periodStart

/-- Uc degerli mantiksal baglac (`TriBool`). -/
def triAnd : TriBool → TriBool → TriBool
  | .no, _        => .no
  | _, .no        => .no
  | .yes, .yes    => .yes
  | _, _          => .unknown

/-! ### 1. Parametrik yorum uzayi (`2^4 = 16` okuma) ve oncul kokeni -/

/-- Medeni usul ve tahkim alaninda dort ortogonal yorum koordinati. -/
inductive CivilReadingCoordinate where
  | r1_broadFactNucleusResJudicata
  | r2_extendReformatioBanToProceduralCosts
  | r3_strictPublicOrderAnnulmentScope
  | r4_m362_3IncludesEqualToTemyizThreshold
  deriving DecidableEq, Repr

/-- Yorum koordinatlarinin hukuki kokeni (`PremiseKind`). -/
def civilCoordinatePremiseKind : CivilReadingCoordinate → PremiseKind
  | .r1_broadFactNucleusResJudicata          => .interpretive
  | .r2_extendReformatioBanToProceduralCosts => .institutional
  | .r3_strictPublicOrderAnnulmentScope      => .interpretive
  | .r4_m362_3IncludesEqualToTemyizThreshold => .interpretive

/-- Aleyhe bozma yasagi (`reformatio in peius`) kurumsal/ictihadi oncul kokeni. -/
def reformatioInPeiusPremiseKind : PremiseKind := .institutional

/-- Gorev ve kesin yetkinin kesin hukum ile derdestlikten once incelenmesinin
    kurumsal/ictihadi oncul kokeni (`PremiseKind.institutional`). -/
def jurisdictionBeforeResJudicataPremiseKind : PremiseKind := .institutional

/-- Ic tahkimde (`6100 HMK m. 439`) iptal davasindan onceden feragat yasaginin
    kurumsal/ictihadi oncul kokeni (`PremiseKind.institutional`). -/
def domesticArbitrationPreWaiverBarPremiseKind : PremiseKind := .institutional

/-- Medeni usul ve tahkim yorum koordinatlari (`2^4 = 16` okuma).
    Acik kanun hukumleri (`m. 114/1-c,ch,f,g,ı,i`, `m. 303/1-5`, `TTK m. 5/A`,
    `m. 341/2-4`, `m. 348`, `m. 362/1-3`, `m. 366`, `m. 389-397`, `m. 439`,
    `MTK m. 15`, cekirdek aleyhe bozma yasagi ve esastan inceleme yasagi) tum
    16 okumada degismezdir. -/
structure CivilProcedureReading where
  /-- HMK m. 303/1 dava sebebi ayniliginda sinirda kalan kismi ortusen vakialar
      ayni dava sebebi sayilir mi? -/
  broadFactNucleusResJudicata            : Bool
  /-- Aleyhe bozma yasagi yalnizca yargilama gideri / vekalet ucreti gibi feri
      kalemlere de genisletilir mi? (Esasa iliskin aleyhe agirlastirma tum okumalarda yasaktir.) -/
  extendReformatioBanToProceduralCosts   : Bool
  /-- Hakem karari iptalinde sinirda kalan usul/emredici kural aykiriliklari
      kamu duzeni kapsamina alinir mi? (Acik `publicOrderViolation = .yes` tum okumalarda iptal eder;
      salt esastan hata tum okumalarda yasaktir.) -/
  strictPublicOrderAnnulmentScope        : Bool
  /-- HMK m. 362/1-a "bu tutar dahil" (`<= temyizSiniri`) ifadesi ile 7589/25 `m. 362/3`
      `(a)` ve `(b)` kapatma bentlerindeki "temyiz sinirinin altinda kalan" (`<` vs `<=`)
      kaydinin tam esitlik (`newJudgmentDisputedAmount == temyizSiniri`) siniri:
      - `true`: amacsal/uyumlu okuma (`<= temyizSiniri`, kapatma bentleri tam esitlikte de uygulanir)
      - `false`: lafzi/dar okuma (`< temyizSiniri`, kapatma bentleri tam esitlikte uygulanmaz;
        ilk cumlenin genel acilma kosulu temyiz yolunu acik tutar) -/
  m362_3IncludesEqualToTemyizThreshold   : Bool
  deriving DecidableEq, Repr

/-- Yerlesik uygulama okumasi. -/
def r_orthodox : CivilProcedureReading := ⟨false, true, false, true⟩

/-- Dar/siki okuma. -/
def r_strict : CivilProcedureReading := ⟨true, true, true, false⟩

/-- Tum 16 okumanin deterministik listesi. -/
def allCivilReadings : List CivilProcedureReading :=
  [false, true].flatMap fun b =>
    [false, true].flatMap fun c =>
      [false, true].flatMap fun p =>
        [false, true].map fun eq =>
          ⟨b, c, p, eq⟩

/-! ### 2. Alt Sistem 1: Dava sartlari, kesin hukum, derdestlik ve ticari zorunlu arabuluculuk
    (`6100 HMK m. 77, 94, 114, 115, 120, 303`, `6102 TTK m. 5/A`, `6325 HUAK m. 18/A`) -/

/-- HMK m. 303/4 uyarinca kesin hukumden sonraki cuzi halefiyet turu:
    - `transfereeOfOwnership`: dava konusunu devralan
    - `limitedRealRightOrDerivativePossession`: dava konusu uzerinde sinirli ayni hak
      veya fer'i zilyetlik kazanan -/
inductive PostFinalizationSuccessorKind where
  | transfereeOfOwnership
  | limitedRealRightOrDerivativePossession
  deriving DecidableEq, Repr

/-- HMK m. 303/1, 3, 4, 5 uyarinca taraf ayniligi durumu.
    - `sameOriginalParties`: ayni taraflar (`m. 303/1`)
    - `universalSuccessorM303_3`: kulli halefler (`m. 303/3`) -> ayni taraf sayilir
    - `postFinalizationSuccessorM303_4`: kesin hukumden sonra konuyu devralan veya
      uzerinde sinirli ayni hak / fer'i zilyetlik kazanan (`m. 303/4`) -> TMK iyiniyetli
      kazanim sakli kalmak kaydiyla ayni taraf sayilir
    - `nonPartyJointDebtorOrCreditorM303_5`: davada taraf olmayan muteselsil borclu veya
      alacakli (`m. 303/5`) -> KESINLIKLE ayni taraf sayilmaz! -/
inductive PartyIdentityStatus where
  | sameOriginalParties
  | universalSuccessorM303_3
  | postFinalizationSuccessorM303_4 (kind : PostFinalizationSuccessorKind)
  | nonPartyJointDebtorOrCreditorM303_5
  | unrelatedThirdParty
  deriving DecidableEq, Repr

/-- HMK m. 303/1, 3, 4, 5 ve TMK iyiniyetli kazanim istisnasiyla 3 degerli taraf ayniligi:
    - `postFinalizationSuccessorM303_4` durumunda `acquiredInGoodFaithTmk = .yes` ise
      kesin hukum baglamaz (`.no`); `.no` ise baglar (`.yes`); `.unknown` ise belirsizdir (`.unknown`). -/
def PartyIdentityStatus.countsAsSameParty (acquiredInGoodFaithTmk : TriBool) :
    PartyIdentityStatus → TriBool
  | .sameOriginalParties                 => .yes
  | .universalSuccessorM303_3            => .yes
  | .postFinalizationSuccessorM303_4 _   =>
      match acquiredInGoodFaithTmk with
      | .yes     => .no
      | .no      => .yes
      | .unknown => .unknown
  | .nonPartyJointDebtorOrCreditorM303_5 => .no
  | .unrelatedThirdParty                 => .no

/-- HMK m. 303/1 dava sebebi (maddi vakialar) ayniligi.
    Dava sebebi salt hukuki nitelendirme degil, maddi vakialardir. -/
inductive CauseOfActionStatus where
  | identicalMaterialFacts
  | borderlineOverlappingFacts
  | differentMaterialFacts
  deriving DecidableEq, Repr

def CauseOfActionStatus.matches (r : CivilProcedureReading) : CauseOfActionStatus → Bool
  | .identicalMaterialFacts     => true
  | .borderlineOverlappingFacts => r.broadFactNucleusResJudicata
  | .differentMaterialFacts     => false

/-- Onceki yargilama durumu (`m. 114/1-i` kesin hukum vs `m. 114/1-ı` derdestlik). -/
inductive PriorProceedingStatus where
  | none
  | priorFinalJudgment
  | priorPendingSuit
  deriving DecidableEq, Repr

/-- HMK m. 303/1-5 uclu aynilik olgulari (taraflar + hukum fikrasi/talep sonucu + maddi vakialar +
    `m. 303/2` hukme baglanma + `m. 303/4` TMK iyiniyetli kazanim istisnasi). -/
structure TripleIdentityInput where
  partyIdentity                   : PartyIdentityStatus := .unrelatedThirdParty
  /-- HMK m. 303/4 c. 2: TMK iyiniyetli kazanim hukumleri uygulanir mi? (Varsayilan `.unknown`.) -/
  acquiredInGoodFaithTmk          : TriBool := .unknown
  /-- HMK m. 303/1: ilk davanin hukum fikrasi (veya derdest davadaki talep sonucu) ile ikinci
      davanin talep sonucunun ayni olmasi. -/
  sameOperativePartAndClaimResult : Bool := false
  /-- HMK m. 303/2: ileri surulen talebin onceki hukumde gercekten hukme baglanmis olmasi
      (yalniz `priorFinalJudgment` icin aranir; varsayilan `.unknown`). -/
  claimActuallyAdjudicatedM303_2  : TriBool := .unknown
  causeOfAction                   : CauseOfActionStatus := .differentMaterialFacts
  /-- Yalniz hukuki nitelendirme / kanun maddesi etiketi degisti mi? (Maddi vakialar ayniysa
      kesin hukmu veya derdestligi engellemez.) -/
  differentLegalLabelOnly         : Bool := false
  /-- Kesin hukmun olusmasindan sonra kanun degisikligi yapildi mi?
      (Mevcut `m. 303` kesin hukmunu kendiliginden ortadan kaldirmaz.) -/
  subsequentStatuteAmendment      : Bool := false
  /-- Kesin hukmun olusmasindan sonra Yargitay IBK degisti mi?
      (Mevcut `m. 303` kesin hukmunu kendiliginden ortadan kaldirmaz.) -/
  subsequentIbkChange             : Bool := false
  deriving DecidableEq, Repr

/-- HMK m. 303/1-5 (kesin hukum) ve m. 114/1-ı (derdestlik) 3 degerli uclu aynilik denetimi.
    `forFinalJudgment = true` iken `m. 303/2` uyarinca `claimActuallyAdjudicatedM303_2` de aranir. -/
def evalTripleIdentity (r : CivilProcedureReading) (forFinalJudgment : Bool)
    (t : TripleIdentityInput) : TriBool :=
  let p := t.partyIdentity.countsAsSameParty t.acquiredInGoodFaithTmk
  let s : TriBool := if t.sameOperativePartAndClaimResult then .yes else .no
  let c : TriBool := if t.causeOfAction.matches r then .yes else .no
  let adj : TriBool := if forFinalJudgment then t.claimActuallyAdjudicatedM303_2 else .yes
  triAnd p (triAnd s (triAnd c adj))

/-- 6102 TTK m. 5/A (7445/37 degisikligi dahil) ticari zorunlu arabuluculuk dava kategorileri.
    Zorunlu arabuluculuk yalnizca `TTK m. 4` ticari davasi (`isCommercialSuitM4 = true`) ve
    konusu bir miktar paraya iliskin (`claimHasMonetarySubject = true`) olan bu bes kategoride
    uygulanir. -/
inductive CommercialClaimKind where
  | nonCommercialOrExempt
  | monetaryClaim
  | indemnityClaim
  | annulmentOfObjection
  | negativeDeclaratory
  | restitutionClaim
  deriving DecidableEq, Repr

def CommercialClaimKind.isTtkM5ACategory : CommercialClaimKind → Bool
  | .nonCommercialOrExempt => false
  | .monetaryClaim         => true
  | .indemnityClaim        => true
  | .annulmentOfObjection  => true
  | .negativeDeclaratory   => true
  | .restitutionClaim      => true

/-- 6102 TTK m. 5/A zorunlu ticari arabuluculuk kapsami:
    hem ticari dava (`TTK m. 4` veya ozel kanun), hem konusu bir miktar para (`claimHasMonetarySubject`),
    hem de m. 5/A'daki bes talep turunden biri birlikte bulunmalidir. -/
def requiresCommercialMandatoryMediation (isCommercialSuitM4 claimHasMonetarySubject : Bool)
    (kind : CommercialClaimKind) : Bool :=
  isCommercialSuitM4 && claimHasMonetarySubject && kind.isTtkM5ACategory

/-- HMK m. 77, 94, 114-115, 120, 303, TTK m. 5/A ve 6325 HUAK m. 18/A dava sarti girdisi. -/
structure ActionConditionsInput where
  /-- HMK m. 114/1-c: mahkemenin gorevli olmasi (kesin hukum ve derdestlikten ONCE incelenir). -/
  subjectMatterJurisdiction           : Bool := true
  /-- HMK m. 114/1-ch: kesin yetki kuralina uygunluk (kesin hukum ve derdestlikten ONCE incelenir). -/
  exclusiveVenueSatisfied             : Bool := true
  /-- Onceki kesinlesmis hukum (`m. 114/1-i`) veya derdest dava (`m. 114/1-ı`). -/
  priorProceeding                     : PriorProceedingStatus := .none
  /-- Uclu aynilik olgulari (`m. 303/1-5`). -/
  tripleIdentity                      : TripleIdentityInput := {}
  /-- TTK m. 4 ve diger kanunlar uyarinca ticari dava mi? -/
  isCommercialSuitM4                  : Bool := false
  /-- TTK m. 5/A: davanin konusu bir miktar paraya iliskin mi? (Parasal olmayan tespit/tazminat
      davalari TTK m. 5/A zorunlu arabuluculuga tabi degildir.) -/
  claimHasMonetarySubject             : Bool := false
  /-- TTK m. 5/A kapsaminda ticari talep kategorisi. -/
  commercialClaim                     : CommercialClaimKind := .nonCommercialOrExempt
  /-- 6325 m. 18/A-18: ozel kanunda tahkim veya baska bir alternatif cozum yoluna basvurma
      zorunlulugu ya da tahkim sozlesmesi varsa dava sarti arabuluculuk hukumleri uygulanmaz.
      (Tahkim ilk itirazi ayri bir HMK sorunudur.) -/
  arbitrationAgreementOrMandatoryAdr  : TriBool := .no
  /-- 6325 m. 18/A-2: dava acilmadan once arabulucuya basvuruldu mu? (Basvurulmamasi tamamlanamaz.) -/
  mediationApplied                    : Bool := true
  /-- 6325 m. 18/A-2 c. 2: arabuluculuk son tutanagi dilekceye eklendi mi? (1 haftalik kesin sure ile tamamlanabilir.) -/
  mediationFinalMinutesAttached       : Bool := true
  /-- HMK m. 114/1-g & m. 120/2: gider avansi eksigi (2 haftalik kesin sure ile tamamlanabilir). -/
  missingExpenseAdvanceM114_1_g       : Bool := false
  /-- HMK m. 114/1-f & m. 77/1: vekaletname eksigi (kesin sure ile tamamlanabilir; giderilmez
      ve asil taraf da kesin sure icinde islemleri kabul ettigini dilekceyle bildirmezse dava
      acilmamis veya yapilan islem gerceklesmemis sayilir). -/
  missingPowerOfAttorneyM114_1_f      : Bool := false
  /-- HMK m. 77/1: vekaletname sunulmasa dahi asil taraf verilen kesin sure icinde yapilan
      islemleri kabul ettigini dilekceyle mahkemeye bildirdi mi? (`.yes` ise dava acilmamis
      sayilmaz; `.no` ise `.viol`; `.unknown` ise kesin sure dolsa dahi `.undet` korunur.) -/
  principalRatifiedActionsInTime      : TriBool := .unknown
  /-- HMK m. 115/3: eksiklik esasa girilmeden once mahkemece fark edilmis veya taraflarca
      ileri surulmus mu? (`true` ise `m. 115/3` kendiliginden kurtarma istisnasi uygulanmaz.) -/
  noticedOrRaisedBeforeMerits         : Bool := false
  /-- HMK m. 115/3: esasa girilmeden fark edilmemis/ileri surulmemis tamamlanabilir eksiklik
      karar anina kadar giderildi mi? -/
  curedByJudgmentDateM115_3           : Bool := false
  /-- HMK m. 115/2, m. 94/3, m. 120/2, m. 77/1 & 6325 m. 18/A-2: verilen kesin sure icinde
      giderilmeden sure doldu mu? (`true` ise `m. 115/3` artik davayi kurtaramaz.) -/
  peremptoryCurePeriodGivenAndExpired : Bool := false
  deriving DecidableEq, Repr

/-- Dava sartlari inceleme karari (`HMK m. 77/1`, `m. 115/2-3`, `m. 120/2`, `6325 m. 18/A-2`). -/
inductive ActionConditionsDisposition where
  | proceedToMerits
  | dismissLackOfJurisdiction
  | dismissExclusiveVenue
  | dismissNonCurableResJudicata
  | dismissNonCurableLisPendens
  | undeterminedPriorProceedingIdentity
  | dismissNonCurableMandatoryMediation
  | undeterminedMandatoryMediationApplicability
  | grantPeremptoryCurePeriod (statutoryDays? : Option Nat) (reasonCode : String)
  | dismissAfterExpiredCurePeriod
  | deemedNotFiledOrActNotPerformedM77
  | undeterminedPoaRatificationM77
  deriving DecidableEq, Repr

structure ActionConditionsOutcome where
  disposition : ActionConditionsDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- HMK m. 77, 94, 114, 115, 120, 303 + TTK m. 5/A + 6325 m. 18/A sirali dava sarti degerlendiricisi:
    1. Gorev (`m. 114/1-c`) ve kesin yetki (`m. 114/1-ch`) kesin hukum ve derdestlikten ONCE incelenir
       (`PremiseKind.institutional`).
    2. Tamamlanamaz engeller: kesin hukum (`m. 114/1-i`, `m. 303/1-5`), derdestlik (`m. 114/1-ı`)
       ve zorunlu ticari arabuluculuga hic basvurulmamasi (`TTK m. 5/A`, `6325 m. 18/A-2 c. 4`).
       `m. 303/4` iyiniyetli kazanim veya `m. 303/2` hukme baglanma `.unknown` kaldiginda `.undet` doner.
    3. Tamamlanabilir eksiklikler:
       - Kesin sure verilip dolmussa (`peremptoryCurePeriodGivenAndExpired = true`), `m. 115/3`
         karar aninda giderilme bayragi davayi kurtaramaz (`m. 94/3`, `m. 115/2`, `6325 m. 18/A-2`):
         son tutanak veya gider avansi icin usulden ret, yalniz vekaletname icin `m. 77/1`
         `deemedNotFiledOrActNotPerformedM77` verilir.
       - Kesin sure dolmamis ve esasa girilmeden fark edilmemis/ileri surulmemisken karar aninda
         giderilmisse (`m. 115/3`), esasa gecilir.
       - Aksi halde kesin sure verilir: son tutanak `6325 m. 18/A-2` = 7 gun (1 hafta),
         gider avansi `HMK m. 120/2` = 14 gun (2 hafta), vekaletname `HMK m. 77/1` = hakimin belirledigi kesin sure. -/
def evalActionConditions (r : CivilProcedureReading) (inp : ActionConditionsInput) :
    ActionConditionsOutcome :=
  if !inp.subjectMatterJurisdiction then
    { disposition := .dismissLackOfJurisdiction
      verdict := Verdict.mkViol "hmk6100_m114_1_c_gorevsizlik" }
  else if !inp.exclusiveVenueSatisfied then
    { disposition := .dismissExclusiveVenue
      verdict := Verdict.mkViol "hmk6100_m114_1_ch_kesin_yetkisizlik" }
  else
    let priorCheck : Option ActionConditionsOutcome :=
      match inp.priorProceeding with
      | .none => none
      | .priorFinalJudgment =>
          match evalTripleIdentity r true inp.tripleIdentity with
          | .yes =>
              some { disposition := .dismissNonCurableResJudicata
                     verdict := Verdict.mkViol "hmk6100_m114_1_i_m303_kesin_hukum" }
          | .unknown =>
              some { disposition := .undeterminedPriorProceedingIdentity
                     verdict := Verdict.mkUndet (.missingFact "hmk6100_m303_2_4_kesin_hukum_olgusu_belirsiz") }
          | .no => none
      | .priorPendingSuit =>
          match evalTripleIdentity r false inp.tripleIdentity with
          | .yes =>
              some { disposition := .dismissNonCurableLisPendens
                     verdict := Verdict.mkViol "hmk6100_m114_1_ı_derdestlik" }
          | .unknown =>
              some { disposition := .undeterminedPriorProceedingIdentity
                     verdict := Verdict.mkUndet (.missingFact "hmk6100_m114_1_ı_derdestlik_taraf_olgusu_belirsiz") }
          | .no => none
    match priorCheck with
    | some out => out
    | none =>
        let reqMed := requiresCommercialMandatoryMediation
          inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim &&
          inp.arbitrationAgreementOrMandatoryAdr != .yes
        if reqMed && inp.arbitrationAgreementOrMandatoryAdr == .unknown &&
            (!inp.mediationApplied || !inp.mediationFinalMinutesAttached) then
          { disposition := .undeterminedMandatoryMediationApplicability
            verdict := Verdict.mkUndet (.missingFact "huak6325_m18A_18_tahkim_veya_zorunlu_adr_belirsiz") }
        else if reqMed && !inp.mediationApplied then
          { disposition := .dismissNonCurableMandatoryMediation
            verdict := Verdict.mkViol "ttk6102_m5A_huak6325_m18A_2_arabuluculuk_basvurusu_yok" }
        else
          let missingMinutes := reqMed && !inp.mediationFinalMinutesAttached
          let missingExpense := inp.missingExpenseAdvanceM114_1_g
          let missingPoa := inp.missingPowerOfAttorneyM114_1_f &&
            (inp.principalRatifiedActionsInTime != .yes)
          let hasCurableDefect := missingMinutes || missingExpense || missingPoa
          if !hasCurableDefect then
            { disposition := .proceedToMerits
              verdict := Verdict.mkSat }
          else if inp.peremptoryCurePeriodGivenAndExpired then
            if missingMinutes || missingExpense then
              { disposition := .dismissAfterExpiredCurePeriod
                verdict := Verdict.mkViol "hmk6100_m115_2_m94_3_kesin_surede_giderilmeyen_dava_sarti" }
            else
              match inp.principalRatifiedActionsInTime with
              | .yes =>
                  { disposition := .proceedToMerits
                    verdict := Verdict.mkSat }
              | .no =>
                  { disposition := .deemedNotFiledOrActNotPerformedM77
                    verdict := Verdict.mkViol "hmk6100_m77_1_vekaletname_ve_asil_taraf_kabul_dilekcesi_yok_dava_acilmamis_sayilir" }
              | .unknown =>
                  { disposition := .undeterminedPoaRatificationM77
                    verdict := Verdict.mkUndet (.missingFact "hmk6100_m77_1_asil_taraf_kabul_dilekcesi_belirsiz") }
          else if inp.curedByJudgmentDateM115_3 && !inp.noticedOrRaisedBeforeMerits then
            { disposition := .proceedToMerits
              verdict := Verdict.mkSat }
          else if missingMinutes then
            { disposition := .grantPeremptoryCurePeriod (some 7)
                "huak6325_m18A_2_son_tutanak_bir_hafta_kesin_sure"
              verdict := Verdict.mkUndet (.missingFact "huak6325_m18A_2_son_tutanak_tamamlanmali") }
          else if missingExpense then
            { disposition := .grantPeremptoryCurePeriod (some 14)
                "hmk6100_m120_2_gider_avansi_iki_hafta_kesin_sure"
              verdict := Verdict.mkUndet (.missingFact "hmk6100_m120_2_gider_avansi_tamamlanmali") }
          else
            { disposition := .grantPeremptoryCurePeriod none
                "hmk6100_m77_1_vekaletname_kesin_sure"
              verdict := Verdict.mkUndet (.missingFact "hmk6100_m77_1_vekaletname_tamamlanmali") }

/-! ### 3. Alt Sistem 2: Kanun yollari (istinaf & temyiz), 7550/20, AYM K.2026/48,
    7589/25 degisiklikleri, katilma yoluyla basvuru ve aleyhe bozma yasagi
    (`6100 HMK m. 341, 345, 348, 361, 362, 366, Ek m. 1`) -/

/-- 7550 sayili Kanun m. 20 (HMK Ek m. 1/2 degisikligi) yururluk tarihi: 4 Haziran 2025. -/
def dateLaw7550Effective : SimpleDate := ⟨2025, 6, 4⟩

/-- AYM E.2026/49, K.2026/48 yayim tarihi: 21 Mayis 2026 (BAM yeni esas kararlarinda
    `m. 362/1-a` uygulamasinin iptali). -/
def aym2026_48PublicationDate : SimpleDate := ⟨2026, 5, 21⟩

/-- 7589 sayili Kanun (kabul: 16/7/2026) m. 25 ile eklenen `HMK m. 362/3` yururluk tarihi:
    31 Temmuz 2026 (7589 s. K. m. 26/1-c). -/
def law7589M25EffectiveDate : SimpleDate := ⟨2026, 7, 31⟩

/-- HMK Ek m. 1/2 parasal sinir esas tarih rejimi:
    - `pre7550_judgmentDate`: 4 Haziran 2025 oncesi karar tarihindeki parasal sinir
    - `post7550_filingDate`: 4 Haziran 2025 ve sonrasi (7550/20 md.) dava acilis tarihindeki parasal sinir -/
inductive ThresholdAnchorRegime where
  | pre7550_judgmentDate
  | post7550_filingDate
  deriving DecidableEq, Repr

/-- Verilen karar tarihine gore `Ek m. 1/2` parasal sinir rejimini belirler. -/
def thresholdRegimeForDate (d : SimpleDate) : ThresholdAnchorRegime :=
  if dateLe dateLaw7550Effective d then
    .post7550_filingDate
  else
    .pre7550_judgmentDate

/-- Secili rejime gore uygulanacak opsiyonel parasal kesinlik sinirini (`Option Nat`) secer.
    Varsayilan `0` yerine `Option Nat` kullanilarak eksik sinirin sessizce 0 sayilmasi engellenir. -/
def selectApplicableThreshold (regime : ThresholdAnchorRegime)
    (thresholdAtJudgmentDate thresholdAtFilingDate : Option Nat) : Option Nat :=
  match regime with
  | .pre7550_judgmentDate => thresholdAtJudgmentDate
  | .post7550_filingDate  => thresholdAtFilingDate

/-- Secili `Ek m. 1/2` rejimine gore parasal sinira esas alinacak tarihi dondurur
    (`post7550_filingDate` -> `suitFilingDate`, `pre7550_judgmentDate` -> `decisionDate`). -/
def thresholdAnchorDate (decisionDate suitFilingDate : SimpleDate) : SimpleDate :=
  match thresholdRegimeForDate decisionDate with
  | .pre7550_judgmentDate => decisionDate
  | .post7550_filingDate  => suitFilingDate

/-- `HMK m. 362/3` zamansal rejimi (`bamJudgmentDate` uzerinden). Okuma kaydi: AYM K.2026/48
    burada yalniz karar tarihine gore uygulanir; 21.05.2026'dan once verilmis ve sinirin
    altindaki BAM karari verildiginde kesin oldugu kabul edilmistir. Iptalin henuz
    kesinlesmemis islere uygulanacagi yonundeki gorus (IYUK bakimindan savunulan) burada
    modellenmemistir.
    - `preAym2026_48`: `bamJudgmentDate < 2026-05-21` -> `m. 362/3` yok, yalniz `m. 362/1-a` uygulanir
    - `interimGapAymK2026_48`: `2026-05-21 <= bamJudgmentDate < 2026-07-31` -> AYM K.2026/48 ile
      `7589/25` yururlugu arasi bosluk donemi (`.undet`)
    - `postLaw7589M25Effective`: `2026-07-31 <= bamJudgmentDate` -> `7589/25` `HMK m. 362/3` yururlukte -/
inductive M362_3TemporalRegime where
  | preAym2026_48
  | interimGapAymK2026_48
  | postLaw7589M25Effective
  deriving DecidableEq, Repr

def m362_3RegimeForBamDate (bamJudgmentDate : SimpleDate) : M362_3TemporalRegime :=
  if dateLe law7589M25EffectiveDate bamJudgmentDate then
    .postLaw7589M25Effective
  else if dateLe aym2026_48PublicationDate bamJudgmentDate then
    .interimGapAymK2026_48
  else
    .preAym2026_48

/-- HMK m. 341/3, m. 341/4 ve m. 362/2 kismi dava / tam dava parasal esas tutari:
    - Kismi davada alacagin TAMAMI (`fullClaimAmount`, `m. 341/3`, `m. 362/2`) esas alinir.
    - Tam davada basvuran tarafin reddedilen / aleyhine hukmedilen kismi
      (`rejectedPortionAmount`, `m. 341/4`, `m. 362/2`) esas alinir. -/
def effectiveMonetaryBase (isPartialSuit : Bool)
    (fullClaimAmount rejectedPortionAmount : Nat) : Nat :=
  if isPartialSuit then fullClaimAmount else rejectedPortionAmount

/-- HMK m. 345 / m. 361 iki haftalik (14 gun) kanun yolu suresinin kesin son gunu
    (`addDays serviceDate 14` + adli tatil uzamasi + `Tatiller2429.nextBusinessDay`). -/
def computeAppealDeadline (serviceDate : SimpleDate) (subjectToRecess : Bool := true) : SimpleDate :=
  computeProceduralDeadline (addDays serviceDate 14) subjectToRecess

/-- Istinaf basvurusu kabul edilebilirlik girdisi (`HMK m. 341, 345, 348, Ek m. 1`).
    Parasal sinir alanlari `Option Nat := none` olup `thresholdRegimeForDate` dogrudan
    `firstInstanceJudgmentDate` / `suitFilingDate` uzerinden baglanir. -/
structure IstinafAdmissibilityInput where
  suitFilingDate                          : SimpleDate
  firstInstanceJudgmentDate               : SimpleDate
  serviceDate                             : SimpleDate
  filingDate                              : SimpleDate
  /-- HMK m. 103 is sinifi. `unknown` ise adli tatil uzamasina bagli basvurular `.undet` kalir. -/
  recessClass                             : CaseRecessClass := .unknown
  /-- Kamulastirma bedelinin tespitine iliskin dava mi? (AYM E.2021/34, K.2022/21, RG
      15.04.2022: m. 341/2 parasal siniri bu davalarda iptal.) -/
  isExpropriationPriceCase                : Bool := false
  /-- Malvarligi davasi mi? (Malvarligi disi davalarda parasal sinir uygulanmaz.) -/
  isPropertyDispute                       : Bool := true
  /-- HMK m. 341/2: manevi tazminat davalarinda parasal sinira bakilmaksizin istinaf aciktir. -/
  isMoralDamagesClaim                     : Bool := false
  /-- HMK m. 348: katilma yoluyla istinaf basvurusu mu? -/
  isCrossAppealByJoinder                  : Bool := false
  /-- HMK m. 347/2 ve m. 348/1: karsi tarafin istinaf dilekcesinin teblig tarihi
      (katilma yoluyla istinafta 2 haftalik cevap/katilma suresi bu tarihten baslar;
      katilma yolunda zorunludur). -/
  counterpartyAppealPetitionServiceDate   : Option SimpleDate := none
  /-- HMK m. 348/1: karsi tarafin asil istinaf basvurusu mevcut mu? -/
  opponentMainAppealExists                : Bool := false
  /-- HMK m. 348/2: asil basvuran feragat etti veya asil basvuru esasa girilmeden reddedildi mi? -/
  mainAppealWithdrawnOrProcedurallyRejected : Bool := false
  /-- HMK m. 341/3 (kismi dava) vs m. 341/4 (tam dava). -/
  isPartialSuit                           : Bool := false
  fullClaimAmount                         : Nat := 0
  rejectedPortionAmount                   : Nat := 0
  /-- `firstInstanceJudgmentDate` tarihindeki istinaf parasal siniri (TRY, `Option Nat`). -/
  istinafThresholdAtJudgment              : Option Nat := none
  /-- `suitFilingDate` tarihindeki istinaf parasal siniri (TRY, `Option Nat`). -/
  istinafThresholdAtFiling                : Option Nat := none
  deriving DecidableEq, Repr

/-- AYM E.2021/34, K.2022/21'in Resmi Gazete yayim tarihi. -/
def aym2022_21PublicationDate : SimpleDate := ⟨2022, 4, 15⟩

/-- AYM E.2025/124, K.2025/203 (RG 20.01.2026): m. 362/1-a kamulastirma bedeli davalari
    yonunden iptal; yayimdan dokuz ay sonra yururluge girer. -/
def aym2025_203EffectiveDate : SimpleDate := ⟨2026, 10, 20⟩

/-- Istinaf parasal sinir ve `m. 348` katilma yoluyla basvuru denetimi (`HMK m. 341/2-4`, `m. 348`, `Ek m. 1/2`).
    Gerekli parasal sinir `none` ise `.undet` doner; 1 TL gibi kucuk bir alacak asla sahte `.sat` almaz. -/
def evalIstinafMonetaryGate (inp : IstinafAdmissibilityInput) : Verdict :=
  if inp.isCrossAppealByJoinder then
    if !inp.opponentMainAppealExists then
      Verdict.mkViol "hmk6100_m348_1_katilma_icin_asil_istinaf_basvurusu_yok"
    else if inp.mainAppealWithdrawnOrProcedurallyRejected then
      Verdict.mkViol "hmk6100_m348_2_asil_basvuru_feragat_veya_esasa_girilmeden_red_katilma_duser"
    else
      Verdict.mkSat
  else if !inp.isPropertyDispute || inp.isMoralDamagesClaim then
    Verdict.mkSat
  else if inp.isExpropriationPriceCase &&
      dateLe aym2022_21PublicationDate inp.firstInstanceJudgmentDate then
    Verdict.mkSat
  else
    let regime := thresholdRegimeForDate inp.firstInstanceJudgmentDate
    match selectApplicableThreshold regime inp.istinafThresholdAtJudgment inp.istinafThresholdAtFiling with
    | none =>
        Verdict.mkUndet (.missingFact "hmk6100_m341_istinaf_parasal_siniri_belirsiz")
    | some thr =>
        let baseAmt := effectiveMonetaryBase inp.isPartialSuit
          inp.fullClaimAmount inp.rejectedPortionAmount
        if baseAmt > thr then
          Verdict.mkSat
        else if inp.isExpropriationPriceCase then
          -- 15.04.2022 oncesi karar: iptalin kesinlesmemis islere etkisi tartismali.
          Verdict.mkUndet (.openTexture (.custom "aym_k2022_21_iptalinin_onceki_karara_etkisi"))
        else
          Verdict.mkViol "hmk6100_m341_2_istinaf_parasal_kesinlik_siniri"

/-- Istinaf basvurusunun tarih gecerliligi, kronoloji, sure (`m. 345` veya katilma yolunda
    `m. 347-348` karsi dilekce tebliginden 2 hafta) ve parasal sinir yonunden degerlendirmesi. -/
def evalIstinafAdmissibility (inp : IstinafAdmissibilityInput) : Verdict :=
  if !(isValidSimpleDate inp.suitFilingDate &&
       isValidSimpleDate inp.firstInstanceJudgmentDate &&
       isValidSimpleDate inp.serviceDate &&
       isValidSimpleDate inp.filingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m345_gecersiz_takvim_tarihi")
  else if !(dateLe inp.suitFilingDate inp.firstInstanceJudgmentDate &&
            dateLe inp.firstInstanceJudgmentDate inp.serviceDate &&
            dateLe inp.serviceDate inp.filingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m345_tarih_sirasi_tutarsiz")
  else if inp.isCrossAppealByJoinder then
    match inp.counterpartyAppealPetitionServiceDate with
    | none =>
        let vTime := Verdict.mkUndet (.missingFact "hmk6100_m348_1_karsi_istinaf_dilekcesi_teblig_tarihi_eksik")
        let vMoney := evalIstinafMonetaryGate inp
        Verdict.and vTime vMoney
    | some cpServDate =>
        if !isValidSimpleDate cpServDate then
          Verdict.mkUndet (.missingFact "hmk6100_m348_1_gecersiz_karsi_dilekce_teblig_tarihi")
        else if !(dateLe inp.firstInstanceJudgmentDate cpServDate &&
                  dateLe cpServDate inp.filingDate) then
          Verdict.mkUndet (.missingFact "hmk6100_m348_1_karsi_dilekce_tarih_sirasi_tutarsiz")
        else
          let vTime := evalDeadlineBoundWith inp.filingDate (addDays cpServDate 14)
            (inp.recessClass.subjectToM104?.getD false) (inp.recessClass.subjectToM104?.getD true)
            "hmk6100_m348_1_katilma_istinaf_suresi_asildi"
            "hmk6100_m348_1_dini_tatil_takvimi_kapsam_disi" (some cpServDate)
          let vMoney := evalIstinafMonetaryGate inp
          Verdict.and vTime vMoney
  else
    let vTime := evalDeadlineBoundWith inp.filingDate (addDays inp.serviceDate 14)
      (inp.recessClass.subjectToM104?.getD false) (inp.recessClass.subjectToM104?.getD true)
      "hmk6100_m345_iki_haftalik_istinaf_suresi_asildi"
      "hmk6100_m345_dini_tatil_takvimi_kapsam_disi" (some inp.serviceDate)
    let vMoney := evalIstinafMonetaryGate inp
    Verdict.and vTime vMoney

/-- HMK m. 362/1-a..g temyiz kategorileri. -/
inductive TemyizCategory where
  | ordinaryPropertyOrMerits
  | nonPropertyPersonalStatus
  /-- m. 362/1-d istisnasi: soybagina iliskin sonuclar doguran nufus kaydi duzeltme davalari
      temyiz yoluna ACIKTIR. -/
  | paternityRelatedCivilRegistryM362_1_d_exempt
  /-- m. 362/1-b: istisnalar disinda sulh hukuk mahkemesinin gorevine giren davalar (temyize kapali). -/
  | peaceCivilCourtNonExemptM362_1_b
  /-- m. 362/1-c: yargi cevresi icindeki ilk derece mahkemeleri arasindaki yetki ve gorev kararlari. -/
  | jurisdictionVenueWithinCircuitM362_1_c
  /-- m. 362/1-ch: cekismesiz yargi islerinde verilen kararlar. -/
  | nonContentiousM362_1_ch
  /-- m. 362/1-d: soybagina iliskin olmayan nufus kayitlarinin duzeltilmesi davalari (temyize kapali). -/
  | civilRegistryNonPaternityM362_1_d
  /-- m. 362/1-e: hakimin hukuki/fiili engeli nedeniyle yargi cevresi ici nakil kararlari. -/
  | judgeImpedimentTransferM362_1_e
  /-- m. 362/1-f: gecici hukuki korumalar (ihtiyati tedbir, ihtiyati haciz) hakkinda verilen kararlar. -/
  | interimMeasureM362_1_f
  /-- m. 362/1-g: 353/1-a bendi kapsamindaki BAM kararlari. -/
  | bamProceduralRemandM362_1_g
  deriving DecidableEq, Repr

def TemyizCategory.isCategoricallyBarred : TemyizCategory → Bool
  | .ordinaryPropertyOrMerits                    => false
  | .nonPropertyPersonalStatus                   => false
  | .paternityRelatedCivilRegistryM362_1_d_exempt => false
  | .peaceCivilCourtNonExemptM362_1_b            => true
  | .jurisdictionVenueWithinCircuitM362_1_c      => true
  | .nonContentiousM362_1_ch                     => true
  | .civilRegistryNonPaternityM362_1_d           => true
  | .judgeImpedimentTransferM362_1_e             => true
  | .interimMeasureM362_1_f                      => true
  | .bamProceduralRemandM362_1_g                 => true

/-- HMK m. 103/1-a, b, c, gh ve m. 103/4 uyarinca adli tatilde de gorulen temyiz kategorileri:
    soybagi ve nufus kaydi duzeltme davalari (`m. 103/1-b, c`), cekismesiz yargi isleri
    (`m. 103/1-gh`) ve gecici hukuki korumalar (`m. 103/1-a`) adli tatil uzamasina tabi degildir. -/
def TemyizCategory.isExemptFromJudicialRecessM103 : TemyizCategory → Bool
  | .paternityRelatedCivilRegistryM362_1_d_exempt => true
  | .civilRegistryNonPaternityM362_1_d           => true
  | .nonContentiousM362_1_ch                     => true
  | .interimMeasureM362_1_f                      => true
  | _                                            => false

/-- 2026 tarihli 7589 sayili Kanun m. 25 ile eklenen `HMK m. 362/3` (yururluk: `2026-07-31`) girdisi:
    - Ilk cumle (genel acilma kosulu): BAM istinaf basvurusunu kabul edip yeniden esas hakkinda
      karar verdiginde, yeni kararda uyusmazlik konusu tutar istinaf sinirini asiyorsa temyiz acilir.
    - Ikinci cumle (`(a)` ve `(b)` kapatma bentleri): miktar veya degeri "temyiz sinirinin altinda
      kalan" uyusmazliklarda (`r.m362_3IncludesEqualToTemyizThreshold` tam esitlik sinirini belirler),
      (a) BAM karari ile ilk derece karari arasindaki fark <= istinaf siniri ise VEYA
      (b) yeni karar yalniz yargilama giderleri / vekalet ucretine iliskinse temyiz acilmaz. -/
structure BamNewMeritsM362_3Input where
  bamAcceptedAndRenderedNewMerits   : Bool := false
  newJudgmentDisputedAmount         : Nat := 0
  deltaFromFirstInstance            : Nat := 0
  onlyLitigationCostsOrAttorneyFees : Bool := false
  deriving DecidableEq, Repr

/-- 7589/25 md. `HMK m. 362/3` ilk cumle (genel acilma kosulu): BAM istinaf basvurusunu
    kabul ederek yeni esas karari vermis ve yeni karardaki uyusmazlik tutari istinaf sinirini asmistir. -/
def m362_3GeneralOpeningMet (istinafThreshold : Nat) (b : BamNewMeritsM362_3Input) : Bool :=
  b.bamAcceptedAndRenderedNewMerits && (b.newJudgmentDisputedAmount > istinafThreshold)

/-- 7589/25 md. `HMK m. 362/3` `(a)` ve `(b)` kapatma bentlerindeki "temyiz sinirinin
    altinda kalan" kaydinin parametrik esitlik denetimi:
    - `true`: amacsal/uyumlu okuma (`<= temyizThreshold`)
    - `false`: lafzi/dar okuma (`< temyizThreshold`) -/
def m362_3UnderTemyizForClosingClauses (r : CivilProcedureReading) (temyizThreshold : Nat)
    (b : BamNewMeritsM362_3Input) : Bool :=
  if r.m362_3IncludesEqualToTemyizThreshold then
    b.newJudgmentDisputedAmount ≤ temyizThreshold
  else
    b.newJudgmentDisputedAmount < temyizThreshold

/-- 7589/25 md. `HMK m. 362/3` `(a)` kapatma bendi: temyiz siniri altinda kalan uyusmazlikta
    BAM karari ile ilk derece karari arasindaki fark istinaf sinirini asmiyorsa temyiz kapanir. -/
def m362_3BarredByClauseA (r : CivilProcedureReading) (istinafThreshold temyizThreshold : Nat)
    (b : BamNewMeritsM362_3Input) : Bool :=
  m362_3UnderTemyizForClosingClauses r temyizThreshold b &&
    (b.deltaFromFirstInstance ≤ istinafThreshold)

/-- 7589/25 md. `HMK m. 362/3` `(b)` kapatma bendi: temyiz siniri altinda kalan uyusmazlikta
    yeni karar yalniz yargilama giderleri ve vekalet ucretine iliskinse temyiz kapanir. -/
def m362_3BarredByClauseB (r : CivilProcedureReading) (temyizThreshold : Nat)
    (b : BamNewMeritsM362_3Input) : Bool :=
  m362_3UnderTemyizForClosingClauses r temyizThreshold b &&
    b.onlyLitigationCostsOrAttorneyFees

/-- 7589/25 md. `HMK m. 362/3` yeni esas karari temyiz acilma kosulu:
    ilk cumlenin genel acilma kosulu saglanmis VE `(a)` ile `(b)` kapatma bentlerinden
    hicbiri devreye girmemis olmalidir. -/
def qualifiesUnderM362_3 (r : CivilProcedureReading) (istinafThreshold temyizThreshold : Nat)
    (b : BamNewMeritsM362_3Input) : Bool :=
  m362_3GeneralOpeningMet istinafThreshold b &&
    !m362_3BarredByClauseA r istinafThreshold temyizThreshold b &&
    !m362_3BarredByClauseB r temyizThreshold b

/-- Temyiz basvurusu kabul edilebilirlik girdisi (`HMK m. 361, 362, 366, Ek m. 1`,
    `7550/20`, `AYM K.2026/48`, `7589/25`). -/
structure TemyizAdmissibilityInput where
  suitFilingDate                            : SimpleDate
  firstInstanceJudgmentDate                 : SimpleDate
  bamJudgmentDate                           : SimpleDate
  serviceDate                               : SimpleDate
  filingDate                                : SimpleDate
  /-- HMK m. 103 is sinifi (`unknown` ise adli tatil uzamasina bagli basvurular `.undet`). -/
  recessClass                               : CaseRecessClass := .unknown
  /-- Kamulastirma bedelinin tespitine iliskin dava mi? (AYM E.2025/124, K.2025/203.) -/
  isExpropriationPriceCase                  : Bool := false
  category                                  : TemyizCategory := .ordinaryPropertyOrMerits
  /-- HMK m. 366 & m. 348: katilma yoluyla temyiz basvurusu mu? -/
  isCrossAppealByJoinder                    : Bool := false
  /-- HMK m. 366, m. 347/2 ve m. 348/1: karsi tarafin temyiz dilekcesinin teblig tarihi
      (katilma yoluyla temyizde 2 haftalik cevap/katilma suresi bu tarihten baslar;
      katilma yolunda zorunludur). -/
  counterpartyAppealPetitionServiceDate     : Option SimpleDate := none
  /-- Karsi tarafin asil temyiz basvurusu mevcut mu? -/
  opponentMainAppealExists                  : Bool := false
  /-- HMK m. 366 & m. 348/2: asil temyiz basvurusundan feragat edildi veya esasa girilmeden reddedildi mi? -/
  mainAppealWithdrawnOrProcedurallyRejected : Bool := false
  isPartialSuit                             : Bool := false
  fullClaimAmount                           : Nat := 0
  rejectedPortionAmount                     : Nat := 0
  /-- `bamJudgmentDate` tarihindeki temyiz parasal siniri (TRY, `Option Nat`). -/
  temyizThresholdAtJudgment                 : Option Nat := none
  /-- `suitFilingDate` tarihindeki temyiz parasal siniri (TRY, `Option Nat`). -/
  temyizThresholdAtFiling                   : Option Nat := none
  /-- `bamJudgmentDate` tarihindeki istinaf parasal siniri (TRY, `Option Nat`, `m. 362/3` icin). -/
  istinafThresholdAtJudgment                : Option Nat := none
  /-- `suitFilingDate` tarihindeki istinaf parasal siniri (TRY, `Option Nat`, `m. 362/3` icin). -/
  istinafThresholdAtFiling                  : Option Nat := none
  bamNewMerits                              : BamNewMeritsM362_3Input := {}
  deriving DecidableEq, Repr

/-- Temyiz kategori, `m. 366`/`m. 348` katilma yoluyla basvuru, `Ek m. 1/2` parasal sinir,
    `AYM K.2026/48` ara donemi ve `7589/25` `m. 362/3` denetimi. -/
def evalTemyizSubjectAndMonetaryGate (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) :
    Verdict :=
  match inp.category with
  | .peaceCivilCourtNonExemptM362_1_b =>
      Verdict.mkViol "hmk6100_m362_1_b_sulh_hukuk_temyiz_yasagi"
  | .jurisdictionVenueWithinCircuitM362_1_c =>
      Verdict.mkViol "hmk6100_m362_1_c_yargi_cevresi_gorev_yetki_temyiz_yasagi"
  | .nonContentiousM362_1_ch =>
      Verdict.mkViol "hmk6100_m362_1_ch_cekismesiz_yargi_temyiz_yasagi"
  | .civilRegistryNonPaternityM362_1_d =>
      Verdict.mkViol "hmk6100_m362_1_d_soybagi_disi_nufus_kaydi_temyiz_yasagi"
  | .judgeImpedimentTransferM362_1_e =>
      Verdict.mkViol "hmk6100_m362_1_e_hakim_engeli_nakil_temyiz_yasagi"
  | .interimMeasureM362_1_f =>
      Verdict.mkViol "hmk6100_m362_1_f_gecici_hukuki_koruma_temyiz_yasagi"
  | .bamProceduralRemandM362_1_g =>
      Verdict.mkViol "hmk6100_m362_1_g_m353_1_a_temyiz_yasagi"
  | .nonPropertyPersonalStatus | .paternityRelatedCivilRegistryM362_1_d_exempt =>
      if inp.isCrossAppealByJoinder then
        if !inp.opponentMainAppealExists then
          Verdict.mkViol "hmk6100_m366_m348_1_katilma_icin_asil_temyiz_basvurusu_yok"
        else if inp.mainAppealWithdrawnOrProcedurallyRejected then
          Verdict.mkViol "hmk6100_m366_m348_2_asil_temyiz_feragat_veya_esasa_girilmeden_red_katilma_duser"
        else
          Verdict.mkSat
      else
        Verdict.mkSat
  | .ordinaryPropertyOrMerits =>
      if inp.isCrossAppealByJoinder then
        if !inp.opponentMainAppealExists then
          Verdict.mkViol "hmk6100_m366_m348_1_katilma_icin_asil_temyiz_basvurusu_yok"
        else if inp.mainAppealWithdrawnOrProcedurallyRejected then
          Verdict.mkViol "hmk6100_m366_m348_2_asil_temyiz_feragat_veya_esasa_girilmeden_red_katilma_duser"
        else
          Verdict.mkSat
      else if !(isValidSimpleDate inp.suitFilingDate &&
                isValidSimpleDate inp.firstInstanceJudgmentDate &&
                isValidSimpleDate inp.bamJudgmentDate) then
        Verdict.mkUndet (.missingFact "hmk6100_m362_gecersiz_karar_veya_dava_tarihi")
      else
        let anchorRegime := thresholdRegimeForDate inp.bamJudgmentDate
        match selectApplicableThreshold anchorRegime inp.temyizThresholdAtJudgment inp.temyizThresholdAtFiling with
        | none =>
            Verdict.mkUndet (.missingFact "hmk6100_m362_temyiz_parasal_siniri_belirsiz")
        | some temyizThr =>
            let baseAmt := effectiveMonetaryBase inp.isPartialSuit
              inp.fullClaimAmount inp.rejectedPortionAmount
            if baseAmt > temyizThr then
              Verdict.mkSat
            else if inp.isExpropriationPriceCase &&
                dateLe aym2025_203EffectiveDate inp.bamJudgmentDate then
              Verdict.mkSat
            else if inp.isExpropriationPriceCase &&
                dateLe aym2022_21PublicationDate inp.bamJudgmentDate then
              -- Yargitay 5. HD 2022'den itibaren bu davalarda temyiz siniri uygulamamaktadir.
              Verdict.mkUndet (.openTexture (.custom "kamulastirma_bedeli_temyiz_siniri_5hd_uygulamasi"))
            else if !inp.bamNewMerits.bamAcceptedAndRenderedNewMerits then
              Verdict.mkViol "hmk6100_m362_1_a_temyiz_parasal_kesinlik_siniri"
            else
              match m362_3RegimeForBamDate inp.bamJudgmentDate with
              | .preAym2026_48 =>
                  Verdict.mkViol "hmk6100_m362_1_a_temyiz_parasal_kesinlik_siniri_7589_oncesi"
              | .interimGapAymK2026_48 =>
                  Verdict.mkUndet (.openTexture (.custom "aym_k2026_48_interim_gap"))
              | .postLaw7589M25Effective =>
                  match selectApplicableThreshold anchorRegime inp.istinafThresholdAtJudgment inp.istinafThresholdAtFiling with
                  | none =>
                      Verdict.mkUndet (.missingFact "hmk6100_m362_3_istinaf_parasal_siniri_belirsiz")
                  | some istinafThr =>
                      if qualifiesUnderM362_3 r istinafThr temyizThr inp.bamNewMerits then
                        Verdict.mkSat
                      else if m362_3BarredByClauseB r temyizThr inp.bamNewMerits then
                        Verdict.mkViol "hmk6100_m362_3_b_yalniz_yargilama_gideri_vekalet_ucreti_temyiz_kapali"
                      else if m362_3BarredByClauseA r istinafThr temyizThr inp.bamNewMerits then
                        Verdict.mkViol "hmk6100_m362_3_a_bam_ilk_derece_farki_istinaf_sinirini_asmiyor"
                      else
                        Verdict.mkViol "hmk6100_m362_1_a_temyiz_parasal_kesinlik_siniri"

/-- Temyiz sure hesabinda efektif adli tatil tabiligi (`HMK m. 103/1-a, b, c, gh & m. 103/4`):
    soybagi / nufus kaydi duzeltme gibi adli tatilde de gorulen kategorilerde `subjectToRecess`
    varsayilani `true` olsa dahi adli tatil uzamasi kendiliginden dislanir (`false`). -/
def effectiveTemyizSubjectToRecess (inp : TemyizAdmissibilityInput) : Option Bool :=
  if inp.category.isExemptFromJudicialRecessM103 then some false
  else inp.recessClass.subjectToM104?

/-- Temyiz basvurusunun tarih gecerliligi, kronoloji, sure (`m. 361` veya katilma yolunda
    `m. 366` / `m. 347-348` karsi dilekce tebliginden 2 hafta; `m. 103` adli tatil istisnasi
    dahil), kategori ve parasal sinir degerlendirmesi. -/
def evalTemyizAdmissibility (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) : Verdict :=
  if !(isValidSimpleDate inp.suitFilingDate &&
       isValidSimpleDate inp.firstInstanceJudgmentDate &&
       isValidSimpleDate inp.bamJudgmentDate &&
       isValidSimpleDate inp.serviceDate &&
       isValidSimpleDate inp.filingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m361_gecersiz_takvim_tarihi")
  else if !(dateLe inp.suitFilingDate inp.firstInstanceJudgmentDate &&
            dateLe inp.firstInstanceJudgmentDate inp.bamJudgmentDate &&
            dateLe inp.bamJudgmentDate inp.serviceDate &&
            dateLe inp.serviceDate inp.filingDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m361_tarih_sirasi_tutarsiz")
  else
    let effectiveRecess := effectiveTemyizSubjectToRecess inp
    if inp.isCrossAppealByJoinder then
      match inp.counterpartyAppealPetitionServiceDate with
      | none =>
          let vTime := Verdict.mkUndet (.missingFact "hmk6100_m366_m348_1_karsi_temyiz_dilekcesi_teblig_tarihi_eksik")
          let vGate := evalTemyizSubjectAndMonetaryGate r inp
          Verdict.and vTime vGate
      | some cpServDate =>
          if !isValidSimpleDate cpServDate then
            Verdict.mkUndet (.missingFact "hmk6100_m366_m348_1_gecersiz_karsi_dilekce_teblig_tarihi")
          else if !(dateLe inp.bamJudgmentDate cpServDate &&
                    dateLe cpServDate inp.filingDate) then
            Verdict.mkUndet (.missingFact "hmk6100_m366_m348_1_karsi_dilekce_tarih_sirasi_tutarsiz")
          else
            let vTime := evalDeadlineBoundWith inp.filingDate (addDays cpServDate 14)
              (effectiveRecess.getD false) (effectiveRecess.getD true)
              "hmk6100_m366_m348_1_katilma_temyiz_suresi_asildi"
              "hmk6100_m366_m348_1_dini_tatil_takvimi_kapsam_disi" (some cpServDate)
            let vGate := evalTemyizSubjectAndMonetaryGate r inp
            Verdict.and vTime vGate
    else
      let vTime := evalDeadlineBoundWith inp.filingDate (addDays inp.serviceDate 14)
        (effectiveRecess.getD false) (effectiveRecess.getD true)
        "hmk6100_m361_iki_haftalik_temyiz_suresi_asildi"
        "hmk6100_m361_dini_tatil_takvimi_kapsam_disi" (some inp.serviceDate)
      let vGate := evalTemyizSubjectAndMonetaryGate r inp
      Verdict.and vTime vGate

/-- Aleyhe bozma / aleyhe hukum verme yasagi (`reformatio in peius`, `PremiseKind.institutional`). -/
structure ReformatioInPeiusInput where
  /-- Yalniz tek taraf kanun yoluna basvurdu mu? -/
  onlyOnePartyAppealed         : Bool := true
  /-- Karsi tarafin da bagimsiz veya katilma yoluyla basvurusu var mi? -/
  crossAppeal                  : Bool := false
  /-- Kamu duzeni (resen gozetilen husus) soz konusu mu? Varsayilan `.unknown` belirsizligi korur. -/
  publicOrderImplicated        : TriBool := .unknown
  /-- Inceleme sonucu yalniz basvuran tarafin durumu aleyhine agirlastirildi mi? -/
  worsensSoleAppellantJudgment : Bool := false
  /-- Agirlastirma yalnizca yargilama gideri / vekalet ucreti gibi feri kaleme mi iliskin? -/
  ancillaryCostsOnly           : Bool := false
  deriving DecidableEq, Repr

/-- Aleyhe bozma yasagi bozulabilir degerlendiricisi:
    - Tek basvuran tarafin hukuki durumu agirlastirilmiyorsa `.sat`.
    - Her iki taraf basvurduysa (`crossAppeal = true` veya `onlyOnePartyAppealed = false`) yasak yenilir (`.sat`).
    - Kamu duzeni soz konusuysa (`publicOrderImplicated = .yes`) yasak yenilir (`.sat`).
    - Tek basvuranin esas hukmu aleyhine agirlastiriliyor ve kamu duzeni yoksa (`.no`) -> tum okumalarda `.viol`!
    - Kamu duzeni `.unknown` ise belirsizlik korunur (`.undet`). -/
def evalReformatioInPeius (r : CivilProcedureReading) (inp : ReformatioInPeiusInput) : Verdict :=
  if !inp.worsensSoleAppellantJudgment then
    Verdict.mkSat
  else if !inp.onlyOnePartyAppealed || inp.crossAppeal then
    Verdict.mkSat
  else if inp.ancillaryCostsOnly && !r.extendReformatioBanToProceduralCosts then
    Verdict.mkSat
  else
    match inp.publicOrderImplicated with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "hmk6100_aleyhe_bozma_yasagi_ihlali"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_kamu_duzeni_aleyhe_bozma_siniri"))

/-! ### 4. Alt Sistem 3: Ihtiyati tedbir (`6100 HMK m. 341/1-b, 389, 390, 391, 394, 397`;
    `6325 HUAK m. 18/A-16`) -/

/-- Ihtiyati tedbir karari verilme kosullari (`HMK m. 389/1`, `m. 390/3`).
    Her iki olgu varsayilan olarak `.unknown` degerindedir; eksik dosya asla `.sat` uretmez. -/
structure InterimInjunctionGrantInput where
  /-- HMK m. 390/3: hakliligin yaklasik olarak ispati (`yaklasik ispat`). -/
  approxProofOfMerits         : TriBool := .unknown
  /-- HMK m. 389/1: mevcut durumda meydana gelebilecek degisme nedeniyle hakkin elde edilmesinin
      onemli olcude zorlasacagi ya da tamamen imkansiz hale gelecegi veya gecikme sebebiyle bir
      sakincanin yahut ciddi bir zararin dogacagi endisesi. -/
  dangerOfHarmOrImpossibility : TriBool := .unknown
  deriving DecidableEq, Repr

/-- HMK m. 389/1 ve m. 390/3 kumulatif ihtiyati tedbir kosullari degerlendiricisi. -/
def evalInterimInjunctionGrant (inp : InterimInjunctionGrantInput) : Verdict :=
  let vProof :=
    match inp.approxProofOfMerits with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "hmk6100_m390_3_yaklasik_ispat_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_m390_3_yaklasik_ispat_takdiri"))
  let vDanger :=
    match inp.dangerOfHarmOrImpossibility with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "hmk6100_m389_1_gecikme_sakincasi_ciddi_zarar_veya_imkansizlik_tehlikesi_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_m389_1_tedbir_tehlikesi_takdiri"))
  Verdict.and vProof vDanger

/-- 6325 HUAK m. 18/A-16 uyarinca `m. 397/1` penceresindeki arabuluculuk durma sonucu.
    `validDays` hem duran gun sayisini hem de tatil uzamasi dahil durma sonrasi ham son gunu tasir. -/
inductive MediationSuspensionResult where
  | none
  | validDays (days : Nat) (suspendedRawDeadline : SimpleDate)
  | invalidDates
  | unverifiedBaseCalendar
  deriving DecidableEq, Repr

/-- 6325 HUAK m. 18/A-16 uyarinca zorunlu arabuluculuk basvurusundan son tutanagin duzenlendigi
    tarihe kadar `HMK m. 397/1` 2 haftalik tamamlayici islem suresini durduran gun sayisini
    ve durma sonrasi ham son gunu hesaplar.
    - `executionRequestDate` gecersizse `.invalidDates`.
    - Her iki tarih `none` ise `.none`.
    - Yalniz biri verilmis, takvimce gecersiz (`year ≥ 1970` dahil) veya `start > final` ise `.invalidDates`.
    - Arabuluculuk `executionRequestDate` oncesinde bittiyse durma `0` gun (`baseRaw` degismez).
    - Arabuluculuk temel 2 haftalik surenin (`nextBusinessDay (addDays executionRequestDate 14)`)
      sonrasinda basladiysa, takvim 2020-2035 icinde dogrulanmissa durma `0` gun (dusmus sureyi diriltmez),
      takvim kapsam disindaysa `.unverifiedBaseCalendar`.
    - Pencere icinde kesisen gecerli arabuluculukta `effectiveStart = max executionRequestDate start`
      ve `suspDays = toEpochDay final - toEpochDay effectiveStart` olur:
      - Arabuluculuk resmi tatil / hafta sonu uzamasi nedeniyle uzayan son gunlerde
        (`baseRaw < effectiveStart <= baseDeadline`) basladiysa durma ham son gun yerine tatil
        sonrasi uzayan `baseDeadline` uzerinden hesaplanir (`addDays baseDeadline suspDays`).
      - Aksi halde (`effectiveStart <= baseRaw`) ham son gun uzerinden `addDays baseRaw suspDays`
        hesaplanir. -/
def computeM397MediationSuspension (executionRequestDate : SimpleDate)
    (startOpt finalOpt : Option SimpleDate) (eve : EveRule := .noRoll) :
    MediationSuspensionResult :=
  if !isValidSimpleDate executionRequestDate then
    .invalidDates
  else
    let baseRaw := addDays executionRequestDate 14
    let baseDeadline := nextBusinessDay baseRaw [] eve
    match startOpt, finalOpt with
    | none, none => .none
    | some s, some f =>
        if !(isValidSimpleDate s && isValidSimpleDate f && dateLe s f) then
          .invalidDates
        else if dateLt f executionRequestDate then
          .validDays 0 baseRaw
        else if dateLt baseDeadline s then
          if proceduralDeadlineCalendarVerified baseRaw false then
            .validDays 0 baseRaw
          else
            .unverifiedBaseCalendar
        else
          let effectiveStart := if dateLe executionRequestDate s then s else executionRequestDate
          let suspDays := toEpochDay f - toEpochDay effectiveStart
          let anchorEnd := if dateLt baseRaw effectiveStart then baseDeadline else baseRaw
          .validDays suspDays (addDays anchorEnd suspDays)
    | _, _ => .invalidDates

/-- HMK m. 397/1 dava oncesi ihtiyati tedbirin 2 haftalik tamamlayici islem girdisi
    (`6325 HUAK m. 18/A-16` arabuluculuk durmasi, `evalDate` ve memurdan makbuz/belge sarti dahil). -/
structure PreSuitMeasureComplementaryInput where
  /-- Dava acilmadan once verilmis ihtiyati tedbir mi? (`m. 397/1`) -/
  isPreSuitMeasure                 : Bool := true
  /-- Tedbir kararinin uygulanmasinin talep edildigi tarih (`m. 397/1` baslangic tarihi). -/
  executionRequestDate             : SimpleDate
  /-- Degerlendirmenin yapildigi tarih (`evalDate`). Pencere henuz dolmamissa tedbir
      kendiliginden kalkmis sayilamaz (`.pendingWithinComplementaryWindow`, `.undet`). -/
  evalDate                         : SimpleDate
  /-- 6325 HUAK m. 18/A-16: zorunlu arabuluculuk basvuru tarihi (varsa). -/
  mediationStartDate               : Option SimpleDate := none
  /-- 6325 HUAK m. 18/A-16: arabuluculuk son tutanak duzenlenme tarihi (varsa). -/
  mediationFinalMinutesDate        : Option SimpleDate := none
  /-- Esas hakkinda dava acildi mi? -/
  mainLawsuitFiled                 : Bool := false
  /-- Esas davanin acildigi tarih. -/
  mainLawsuitFilingDate            : Option SimpleDate := none
  /-- Dava acildigina iliskin evrak tedbiri uygulayan memura ibraz edilip dosyaya koyduruldu mu? -/
  proofSubmittedToExecutingOfficer : Bool := false
  /-- Evrakin uygulayan memura ibraz edildigi tarih. -/
  proofSubmissionDate              : Option SimpleDate := none
  /-- HMK m. 397/1: evrakin ibrazi karsiliginda uygulayan memurdan belge/makbuz alindi mi? -/
  receiptObtainedFromOfficer       : TriBool := .unknown
  deriving DecidableEq, Repr

/-- HMK m. 397/1 tamamlayici islem sonucu. -/
inductive ComplementaryMeasureStatus where
  | notApplicableDuringSuit
  | measureRemainsActive
  | pendingWithinComplementaryWindow
  | automaticallyLapsed
  | undeterminedDatesOrCalendar
  deriving DecidableEq, Repr

structure ComplementaryMeasureOutcome where
  status  : ComplementaryMeasureStatus
  verdict : Verdict
  deriving DecidableEq

/-- HMK m. 397/1 tamamlayici islem 2 haftalik sure son gunu (arabuluculuk durmasi dahil).
    Okuma kaydi: `HMK m. 103/1-a` gecici koruma talepleri ve itirazlar hakkinda "karar
    verilmesi"ni sayar; esas davayi acma suresini acikca saymaz. Surenin adli tatilde
    uzamadigi okumasi (erken, guvenli sonuc) benimsenmistir; aksi yonde karar bulunamamistir.
    Yalniz `HMK m. 93` ve `2429` tatil uzamasi uygulanir. 7226 gecici m. 1/2-c bu sureyi
    2020 durmasinin disinda tutar. -/
def m397ComplementaryDeadline (executionRequestDate : SimpleDate)
    (mediationSuspensionDays : Nat := 0) : SimpleDate :=
  computeProceduralDeadline (addDays executionRequestDate (14 + mediationSuspensionDays)) false

/-- HMK m. 397/1 girdisindeki tum opsiyonel tarih alanlarinin (`mainLawsuitFilingDate`,
    `proofSubmissionDate`) takvimce gecerliligi, kronolojik tutarliligi ve islem bayraklariyla
    celismemesi (orn. `mainLawsuitFiled = false` iken `proofSubmittedToExecutingOfficer = true`,
    `proofSubmissionDate = some ...` veya `receiptObtainedFromOfficer = .yes` olamaz). -/
def m397OptionalFieldsConsistent (inp : PreSuitMeasureComplementaryInput) : Bool :=
  let suitDateValid := match inp.mainLawsuitFilingDate with
    | none    => true
    | some sd => isValidSimpleDate sd && dateLe inp.executionRequestDate sd && dateLe sd inp.evalDate
  let proofDateValid := match inp.proofSubmissionDate with
    | none    => true
    | some pd => isValidSimpleDate pd && dateLe inp.executionRequestDate pd && dateLe pd inp.evalDate
  let suitBeforeProof := match inp.mainLawsuitFilingDate, inp.proofSubmissionDate with
    | some sd, some pd => dateLe sd pd
    | _, _             => true
  let flagsConsistent :=
    (!inp.proofSubmittedToExecutingOfficer || inp.mainLawsuitFiled) &&
    (inp.mainLawsuitFiled || inp.mainLawsuitFilingDate.isNone) &&
    (inp.proofSubmittedToExecutingOfficer || inp.proofSubmissionDate.isNone) &&
    (inp.proofSubmittedToExecutingOfficer || inp.receiptObtainedFromOfficer != .yes)
  suitDateValid && proofDateValid && suitBeforeProof && flagsConsistent

/-- HMK m. 397/1 + 6325 HUAK m. 18/A-16 dava oncesi ihtiyati tedbir degerlendiricisi:
    - Ilk olarak tarih gecerliligi (`year ≥ 1970`), kronolojik sira (`executionRequestDate <= evalDate`),
      verilen tum opsiyonel tarihler ile islem bayraklarinin tutarliligi ve arabuluculuk durma
      araligi dogrulanir; gecersiz, celiskili veya 2020-2035 kapsam disi girdiler ASLA sahte
      `.automaticallyLapsed` uretmez.
    - `evalDate` henuz 2 haftalik (+ arabuluculuk durmasi) pencere icindeyse ve tamamlayici islem
      henuz yapilmamissa `.pendingWithinComplementaryWindow` (`.undet`) doner.
    - Hem esas dava acilmis hem evrak uygulayan memura suresinde ibraz edilmis hem de memurdan
      belge/makbuz alinmissa (`.yes`) tedbir yururlukte kalir (`.measureRemainsActive`, `.sat`). -/
def evalM397ComplementaryAction (inp : PreSuitMeasureComplementaryInput) :
    ComplementaryMeasureOutcome :=
  if !inp.isPreSuitMeasure then
    { status := .notApplicableDuringSuit
      verdict := Verdict.mkSat }
  else if !(isValidSimpleDate inp.executionRequestDate && isValidSimpleDate inp.evalDate) then
    { status := .undeterminedDatesOrCalendar
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_gecersiz_tarih") }
  else if !dateLe inp.executionRequestDate inp.evalDate then
    { status := .undeterminedDatesOrCalendar
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_degerlendirme_uygulama_talebimden_once") }
  else if !m397OptionalFieldsConsistent inp then
    { status := .undeterminedDatesOrCalendar
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_gecersiz_veya_celiskili_tamamlayici_islem_bilgisi") }
  else
    match computeM397MediationSuspension inp.executionRequestDate
            inp.mediationStartDate inp.mediationFinalMinutesDate with
    | .invalidDates =>
        { status := .undeterminedDatesOrCalendar
          verdict := Verdict.mkUndet (.missingFact "huak6325_m18A_16_gecersiz_arabuluculuk_tarihleri") }
    | .unverifiedBaseCalendar =>
        { status := .undeterminedDatesOrCalendar
          verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_temel_dini_tatil_takvimi_kapsam_disi") }
    | medRes =>
        let raw := match medRes with
          | .validDays _ suspendedRaw => suspendedRaw
          | _ => addDays inp.executionRequestDate 14
        let deadline := nextBusinessDay raw
        let latest := latestReadingBusinessDay
          (match computeM397MediationSuspension inp.executionRequestDate
                  inp.mediationStartDate inp.mediationFinalMinutesDate .roll with
            | .validDays _ suspendedRaw => suspendedRaw
            | _ => addDays inp.executionRequestDate 14)
        let eveOutcome : ComplementaryMeasureOutcome :=
          { status := .undeterminedDatesOrCalendar, verdict := Verdict.mkHalfDayEveUndet }
        if inp.mainLawsuitFiled && inp.proofSubmittedToExecutingOfficer then
          match inp.mainLawsuitFilingDate, inp.proofSubmissionDate with
          | some suitDate, some proofDate =>
              if dateLe suitDate deadline && dateLe proofDate deadline then
                match inp.receiptObtainedFromOfficer with
                | .yes =>
                    { status := .measureRemainsActive
                      verdict := Verdict.mkSat }
                | .unknown =>
                    if dateLe inp.evalDate deadline then
                      { status := .pendingWithinComplementaryWindow
                        verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_memur_belgesi_belirsiz_sure_suruyor") }
                    else
                      { status := .undeterminedDatesOrCalendar
                        verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_memur_belgesi_belirsiz") }
                | .no =>
                    if dateLe inp.evalDate deadline then
                      { status := .pendingWithinComplementaryWindow
                        verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_memur_belgesi_henuz_alinmadi_sure_suruyor") }
                    else if dateLe inp.evalDate latest then
                      eveOutcome
                    else if proceduralDeadlineCalendarVerified raw false then
                      { status := .automaticallyLapsed
                        verdict := Verdict.mkViol "hmk6100_m397_1_memurdan_belge_alinmadi_tedbir_kendiliginden_kalkti" }
                    else
                      { status := .undeterminedDatesOrCalendar
                        verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_dini_tatil_takvimi_kapsam_disi") }
              else if dateLe suitDate latest && dateLe proofDate latest &&
                  (inp.receiptObtainedFromOfficer != .no || dateLe inp.evalDate latest) then
                eveOutcome
              else if proceduralDeadlineCalendarVerified raw false then
                { status := .automaticallyLapsed
                  verdict := Verdict.mkViol "hmk6100_m397_1_iki_hafta_asildi_tedbir_kendiliginden_kalkti" }
              else
                { status := .undeterminedDatesOrCalendar
                  verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_dini_tatil_takvimi_kapsam_disi") }
          | _, _ =>
              { status := .undeterminedDatesOrCalendar
                verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_tamamlayici_islem_tarihi_eksik") }
        else if dateLe inp.evalDate deadline then
          { status := .pendingWithinComplementaryWindow
            verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_iki_haftalik_tamamlayici_sure_henuz_dolmadi") }
        else if dateLe inp.evalDate latest then
          eveOutcome
        else if !proceduralDeadlineCalendarVerified raw false then
          { status := .undeterminedDatesOrCalendar
            verdict := Verdict.mkUndet (.missingFact "hmk6100_m397_1_dini_tatil_takvimi_kapsam_disi") }
        else if !inp.mainLawsuitFiled then
          { status := .automaticallyLapsed
            verdict := Verdict.mkViol "hmk6100_m397_1_esas_dava_acilmadi_tedbir_kendiliginden_kalkti" }
        else
          { status := .automaticallyLapsed
            verdict := Verdict.mkViol "hmk6100_m397_1_evrak_memura_ibraz_edilmedi_tedbir_kendiliginden_kalkti" }

/-- HMK m. 341/1-b, m. 391/3 ve m. 394 uyarinca ihtiyati tedbir kararinin usuli konumu. -/
inductive InjunctionDecisionPosture where
  /-- m. 391/3: ihtiyati tedbir talebinin reddi (istinaf acik). -/
  | denied
  /-- m. 341/1-b: karsi taraf dinlenerek verilen kabul karari (istinaf acik). -/
  | grantedInterPartes
  /-- m. 394/1: karsi taraf dinlenmeden verilen kabul karari (dogrudan istinaf yerine once m. 394 itiraz zorunlu). -/
  | grantedExParteBeforeObjection
  /-- m. 394/5: dinlenmeden verilen tedbire itiraz uzerine verilen karar (istinaf acik). -/
  | rulingOnExParteObjection
  deriving DecidableEq, Repr

/-- Ihtiyati tedbir kararina karsi kanun yolu veya itiraz secenegi (`HMK m. 394`, `m. 341/1-b`,
    `m. 391/3`, `m. 362/1-f`). -/
inductive InterimMeasureRemedyKind where
  | objectionM394
  | istinafM341_1_b
  | temyizM362_1_f
  deriving DecidableEq, Repr

/-- HMK m. 394/1-3 uyarinca ihtiyati tedbir kararina karsi basvuran kisi turu:
    - `opposingParty`: tedbirin karsi tarafi (`m. 394/1-2`)
    - `thirdPartyWithDirectInterestViolation`: tedbirin uygulanmasi sebebiyle menfaati
      acikca ihlal edilen ucuncu kisi (`m. 394/3`) -/
inductive InterimMeasureChallengerKind where
  | opposingParty
  | thirdPartyWithDirectInterestViolation
  deriving DecidableEq, Repr

/-- HMK m. 341/1-b, m. 391/3, m. 394/1-5 & m. 362/1-f:
    - Karsi taraf (`opposingParty`): dinlenmeden verilen tedbirde dogrudan istinaf acilamaz,
      once `m. 394/1` itiraz gerekir; yuz yuze (`grantedInterPartes`) verilen tedbirde itiraz
      degil istinaf aciktir (`m. 341/1-b`). Ret ve itiraz uzerine verilen kararlarda istinaf aciktir.
    - Ucuncu kisi (`thirdPartyWithDirectInterestViolation`): tedbir yuz yuze (`grantedInterPartes`)
      verilmis olsa dahi, tedbirin uygulanmasi sebebiyle menfaati acikca ihlal edilen ucuncu kisi
      `HMK m. 394/3` uyarinca itiraz edebilir (`.sat`); itiraz uzerine verilen karara karsi istinaf
      aciktir (`m. 394/5`).
    - Temyiz yolu tum konumlarda ve tum basvuranlar icin kesin olarak kapalidir (`m. 362/1-f`). -/
def evalInterimMeasureAppeal (posture : InjunctionDecisionPosture)
    (remedy : InterimMeasureRemedyKind)
    (challengerKind : InterimMeasureChallengerKind := .opposingParty) : Verdict :=
  match remedy with
  | .temyizM362_1_f =>
      Verdict.mkViol "hmk6100_m362_1_f_ihtiyati_tedbir_temyiz_yasagi"
  | .objectionM394 =>
      match challengerKind, posture with
      | .opposingParty, .grantedExParteBeforeObjection => Verdict.mkSat
      | .opposingParty, _ =>
          Verdict.mkViol "hmk6100_m394_1_karsi_taraf_itirazi_yalniz_dinlenmeden_verilen_tedbirde_aciktir"
      | .thirdPartyWithDirectInterestViolation, .grantedExParteBeforeObjection => Verdict.mkSat
      | .thirdPartyWithDirectInterestViolation, .grantedInterPartes => Verdict.mkSat
      | .thirdPartyWithDirectInterestViolation, .denied =>
          Verdict.mkViol "hmk6100_m394_3_reddedilen_tedbirde_ucuncu_kisi_itirazi_yok"
      | .thirdPartyWithDirectInterestViolation, .rulingOnExParteObjection =>
          Verdict.mkViol "hmk6100_m394_5_itiraz_kararina_karsi_yeniden_itiraz_degil_istinaf_aciktir"
  | .istinafM341_1_b =>
      match challengerKind, posture with
      | .opposingParty, .denied                   => Verdict.mkSat
      | .opposingParty, .grantedInterPartes       => Verdict.mkSat
      | .opposingParty, .rulingOnExParteObjection => Verdict.mkSat
      | .opposingParty, .grantedExParteBeforeObjection =>
          Verdict.mkViol "hmk6100_m394_1_m341_1_b_dinlenmeden_verilen_tedbirde_once_itiraz_zorunlu"
      | .thirdPartyWithDirectInterestViolation, .rulingOnExParteObjection => Verdict.mkSat
      | .thirdPartyWithDirectInterestViolation, .denied =>
          Verdict.mkViol "hmk6100_m394_3_reddedilen_tedbirde_ucuncu_kisi_istinafi_yok"
      | .thirdPartyWithDirectInterestViolation, _ =>
          Verdict.mkViol "hmk6100_m394_3_ucuncu_kisi_once_itiraz_yoluna_basvurmalidir"

/-- HMK m. 394/1-3 itiraz kosullari girdisi (basvuran turu, usuli konum, 1 haftalik adli tatile
    tabi olmayan sure ve ucuncu kisi icin menfaatin acikca ihlali kosulu). -/
structure InterimMeasureObjectionM394Input where
  posture                 : InjunctionDecisionPosture
  challengerKind          : InterimMeasureChallengerKind := .opposingParty
  /-- HMK m. 394/2-3: karsi taraf icin uygulama/teblig tarihi, ucuncu kisi icin tedbiri ogrenme tarihi. -/
  triggerDate             : SimpleDate
  /-- Itiraz dilekcesinin verildigi tarih. -/
  objectionDate           : SimpleDate
  /-- HMK m. 394/3: tedbirin uygulanmasi sebebiyle ucuncu kisinin menfaati acikca ihlal edildi mi? -/
  directInterestViolation : TriBool := .unknown
  deriving DecidableEq, Repr

/-- HMK m. 394/1-3 itiraz degerlendiricisi (`HMK m. 103/1-a` uyarinca 1 haftalik itiraz suresi
    adli tatile tabi degildir; yalniz `HMK m. 93` / `2429` is gunu uzamasi uygulanir). -/
def evalInterimMeasureObjectionM394 (inp : InterimMeasureObjectionM394Input) : Verdict :=
  if !(isValidSimpleDate inp.triggerDate && isValidSimpleDate inp.objectionDate) then
    Verdict.mkUndet (.missingFact "hmk6100_m394_gecersiz_takvim_tarihi")
  else if !dateLe inp.triggerDate inp.objectionDate then
    Verdict.mkUndet (.missingFact "hmk6100_m394_itiraz_baslangic_tarihinden_once")
  else
    let vPosture := evalInterimMeasureAppeal inp.posture .objectionM394 inp.challengerKind
    let vTime := evalDeadlineBound inp.objectionDate (addDays inp.triggerDate 7) false
      "hmk6100_m394_bir_haftalik_itiraz_suresi_asildi"
      "hmk6100_m394_dini_tatil_takvimi_kapsam_disi" (some inp.triggerDate)
    let vInterest :=
      match inp.challengerKind with
      | .opposingParty => Verdict.mkSat
      | .thirdPartyWithDirectInterestViolation =>
          match inp.directInterestViolation with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "hmk6100_m394_3_ucuncu_kisinin_menfaati_acikca_ihlal_edilmemis"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "hmk6100_m394_3_menfaat_ihlali_takdiri"))
    Verdict.and vPosture (Verdict.and vTime vInterest)

/-! ### 5. Alt Sistem 4: Hakem kararinin iptali (`6100 HMK m. 439` vs `4686 MTK m. 15`) -/

/-- Tahkim rejimi: ic tahkim (`6100 HMK m. 439`) vs milletlerarasi tahkim (`4686 MTK m. 15`). -/
inductive ArbitrationRegime where
  | domesticHmkM439
  | internationalMtkM15
  deriving DecidableEq, Repr

/-- Iptal davasi acilmasinin icrayi kendiliginden durdurup durdurmadigi:
    - `domesticHmkM439` (`HMK m. 439/4`): kendiliginden durdurmaz (`false`; taraf talebi,
      yeterli teminat ve mahkeme karari gerekir).
    - `internationalMtkM15` (`MTK m. 15/A`): kendiliginden durdurur (`true`). -/
def ArbitrationRegime.autoStaysEnforcement : ArbitrationRegime → Bool
  | .domesticHmkM439     => false
  | .internationalMtkM15 => true

/-- Iptal davasi ham sure son gunu:
    - `domesticHmkM439` (`HMK m. 439/4`): tebligden itibaren 1 ay (`addMonthsClamped notifyDate 1`).
    - `internationalMtkM15` (`MTK m. 15/A`): tebligden itibaren 30 gun (`addDays notifyDate 30`). -/
def arbitrationRawDeadline (regime : ArbitrationRegime) (notifyDate : SimpleDate) : SimpleDate :=
  match regime with
  | .domesticHmkM439     => addMonthsClamped notifyDate 1
  | .internationalMtkM15 => addDays notifyDate 30

/-- Tahkim iptal davasi is gunu uzamali son gun
    (`HMK m. 103/1-g` uyarinca tahkim hukumlerine gore mahkemenin gorev alanina giren
    dava ve isler adli tatile tabi degildir). -/
def arbitrationFinalDeadline (regime : ArbitrationRegime) (notifyDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (arbitrationRawDeadline regime notifyDate)

/-- 4686 MTK m. 15/A f. 5 uyarinca iptal davasindan feragat kapsami. -/
inductive AnnulmentWaiverScope where
  | none
  | full
  | partialSpecificGrounds
  deriving DecidableEq, Repr

/-- Iptal davasindan feragatin gecerlilik durumu (`HMK m. 439` vs `4686 MTK m. 15/A f. 5`). -/
inductive WaiverValidityStatus where
  | notApplicableOrInvalid
  | validFullWaiver
  | validPartialWaiver
  | undeterminedForm
  deriving DecidableEq, Repr

/-- Iptal davasi acma hakkindan onceden feragatin gecerlilik degerlendirmesi:
    - `domesticHmkM439` (`PremiseKind.institutional`): onceden feragat hicbir kapsamda gecerli degildir.
    - `internationalMtkM15` (`MTK m. 15/A f. 5`): yalniz yerlesim yeri / olagan oturma yeri
      Turkiye disinda olan taraflarin tahkim anlasmasindaki acik beyani veya sonradan yazili
      anlasmasiyla (`inArbAgreementOrPostWritten = .yes`) tam veya kismi feragat gecerlidir;
      sekil `.unknown` ise `.undeterminedForm` doner. -/
def evalAnnulmentWaiverStatus (regime : ArbitrationRegime)
    (scope : AnnulmentWaiverScope)
    (domicileOutsideTurkey : Bool)
    (inArbAgreementOrPostWritten : TriBool) : WaiverValidityStatus :=
  match regime, scope with
  | .domesticHmkM439, _ => .notApplicableOrInvalid
  | .internationalMtkM15, .none => .notApplicableOrInvalid
  | .internationalMtkM15, .full =>
      if !domicileOutsideTurkey then .notApplicableOrInvalid
      else
        match inArbAgreementOrPostWritten with
        | .yes     => .validFullWaiver
        | .no      => .notApplicableOrInvalid
        | .unknown => .undeterminedForm
  | .internationalMtkM15, .partialSpecificGrounds =>
      if !domicileOutsideTurkey then .notApplicableOrInvalid
      else
        match inArbAgreementOrPostWritten with
        | .yes     => .validPartialWaiver
        | .no      => .notApplicableOrInvalid
        | .unknown => .undeterminedForm

/-- Hakem karari iptal davasi girdisi (`6100 HMK m. 439` / `4686 MTK m. 15`). -/
structure ArbitrationAnnulmentInput where
  regime                                  : ArbitrationRegime := .domesticHmkM439
  notifyDate                              : SimpleDate
  filingDate                              : SimpleDate
  /-- 4686 MTK m. 15/A f. 5: feragat kapsami (`none`, `full`, `partialSpecificGrounds`). -/
  waiverScope                             : AnnulmentWaiverScope := .none
  /-- Feragat eden taraflarin yerlesim yeri / olagan oturma yeri Turkiye disinda mi? (`MTK m. 15/A`) -/
  waivingPartiesDomicileOutsideTurkey     : Bool := false
  /-- 4686 MTK m. 15/A f. 5: feragat tahkim anlasmasinda acik beyanla veya sonradan yazili
      anlasmayla mi yapildi? (Varsayilan `.unknown`.) -/
  waiverInArbitrationAgreementOrPostWritten : TriBool := .unknown
  /-- Kismi feragat (`partialSpecificGrounds`) durumunda ileri surulen iptal nedeni feragat
      kapsaminda mi? (`.no` ise feragat disi kalan neden incelenebilir.) -/
  pleadedGroundCoveredByPartialWaiver     : TriBool := .unknown
  /-- `HMK m. 439/4`: taraflardan biri icranin durdurulmasini talep etti mi? -/
  stayRequestedByParty                    : Bool := false
  /-- `HMK m. 439/4`: hukmolunan para veya esyanin degerini karsilayacak yeterli teminat gosterildi mi? -/
  sufficientSecurityPosted                : TriBool := .unknown
  /-- `HMK m. 439/4`: mahkemece icranin durdurulmasina karar verildi mi? -/
  courtOrderedStay                        : Bool := false
  /-- Tarafca ileri surulup ispatlanan sinirli sayili kanuni iptal nedeni (`m. 439/2-a..f` / `MTK m. 15/A-1`) var mi? -/
  pleadedStatutoryGround                  : Bool := false
  /-- Resen gozetilen neden 1: uyusmazligin tahkime elverissizligi (`m. 439/2-g` / `MTK m. 15/A-2-a`). -/
  nonArbitrableSubject                    : TriBool := .unknown
  /-- Resen gozetilen neden 2: kamu duzenine aykirilik (`m. 439/2-gh` / `MTK m. 15/A-2-b`). -/
  publicOrderViolation                    : TriBool := .unknown
  /-- Sinirda kalan kamu duzeni tartismasi (yalniz `strictPublicOrderAnnulmentScope` koordinatina duyarli). -/
  borderlinePublicOrderAnomaly            : Bool := false
  /-- Salt esastan hukuk/vakia hatasi iddiasi (`revision au fond`; kanuni iptal nedeni olmadan asla iptal dogurmaz). -/
  meritsErrorOnly                         : Bool := false
  deriving DecidableEq, Repr

/-- Hakem karari iptal davasi degerlendirme sonucu. -/
structure ArbitrationAnnulmentOutcome where
  autoStaysEnforcement : Bool
  /-- Icranin durmus olup olmadigi. MTK m. 15/A'daki kendiliginden durma yalniz dinlenebilir
      bir iptal davasiyla dogar: gecerli tam feragat veya sure asimi varsa `.no`, bunlar
      belirsizse `.unknown`. -/
  enforcementStayed    : TriBool
  waiverStatus         : WaiverValidityStatus
  waiverIsValid        : Bool
  /-- Salt esastan inceleme (`revision au fond`) talebinin kendi basina hukuki durumu. -/
  meritsReviewVerdict  : Verdict
  /-- Tum iptal davasinin (sure + feragat + taraf nedenleri + resen nedenler) bilesik sonucu. -/
  verdict              : Verdict
  deriving DecidableEq

/-- Salt esastan inceleme (`revision au fond`) talebinin ayrik degerlendiricisi:
    kanuni iptal nedeni ileri surulmeksizin yalniz esastan hata iddiasi (`meritsErrorOnly = true`)
    resen iptal nedenlerinin bilinip bilinmemesinden bagimsiz olarak daima `.viol` uretir. -/
def evalMeritsReviewRequest (inp : ArbitrationAnnulmentInput) : Verdict :=
  if inp.meritsErrorOnly && !inp.pleadedStatutoryGround then
    Verdict.mkViol "hmk6100_m439_mtk4686_m15_esastan_inceleme_revision_au_fond_yasagi"
  else
    Verdict.mkSat

/-- Hakem karari iptal nedenlerinin sinirli sayim (`numerus clausus`), resen inceleme, kismi
    feragat ve esastan inceleme (`revision au fond`) yasagi degerlendiricisi.
    Tarafca kanuni neden bulunmasa ve `meritsErrorOnly = true` olsa dahi, resen gozetilen
    `nonArbitrableSubject` veya `publicOrderViolation` `.unknown` ise tam iptal davasi
    sonucu `.undet` olarak korunur. -/
def evalArbitrationGrounds (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (waiverStatus : WaiverValidityStatus := .notApplicableOrInvalid) : Verdict :=
  let pleadedBlockedByPartialWaiver : Bool :=
    waiverStatus == .validPartialWaiver && inp.pleadedGroundCoveredByPartialWaiver == .yes
  let pleadedUncertainUnderPartialWaiver : Bool :=
    waiverStatus == .validPartialWaiver && inp.pleadedStatutoryGround &&
      inp.pleadedGroundCoveredByPartialWaiver == .unknown
  let effectivePleaded : Bool := inp.pleadedStatutoryGround && !pleadedBlockedByPartialWaiver &&
    !pleadedUncertainUnderPartialWaiver
  if effectivePleaded then
    Verdict.mkSat
  else if inp.nonArbitrableSubject == .yes || inp.publicOrderViolation == .yes then
    Verdict.mkSat
  else if !inp.meritsErrorOnly && inp.borderlinePublicOrderAnomaly && r.strictPublicOrderAnnulmentScope then
    Verdict.mkSat
  else if pleadedUncertainUnderPartialWaiver then
    Verdict.mkUndet (.missingFact "mtk4686_m15_A_kismi_feragat_kapsami_belirsiz")
  else if inp.nonArbitrableSubject == .unknown || inp.publicOrderViolation == .unknown then
    let uNonArb :=
      if inp.nonArbitrableSubject == .unknown then
        [UncertaintyItem.missingFact "arbitration_ex_officio_non_arbitrability_unknown"]
      else []
    let uPub :=
      if inp.publicOrderViolation == .unknown then
        [UncertaintyItem.openTexture (.custom "arbitration_ex_officio_public_order_unknown")]
      else []
    match uNonArb ++ uPub with
    | h :: t => Verdict.mkUndet h t
    | []     => Verdict.mkViol "hmk6100_m439_mtk4686_m15_kanuni_iptal_nedeni_yok"
  else if inp.meritsErrorOnly then
    Verdict.mkViol "hmk6100_m439_mtk4686_m15_esastan_inceleme_revision_au_fond_yasagi"
  else if pleadedBlockedByPartialWaiver && inp.pleadedStatutoryGround then
    Verdict.mkViol "mtk4686_m15_A_kismi_feragat_kapsamindaki_iptal_nedeni"
  else
    Verdict.mkViol "hmk6100_m439_mtk4686_m15_kanuni_iptal_nedeni_yok"

/-- Hakem kararinin iptali bilesik degerlendiricisi (`6100 HMK m. 439` vs `4686 MTK m. 15`).
    Ic tahkimde (`HMK m. 439/4`) icranin durmasi yalnizca `stayRequestedByParty &&
    sufficientSecurityPosted == .yes && courtOrderedStay` birlikte gerceklestiginde `true` olur. -/
def evalArbitrationAnnulment (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput) :
    ArbitrationAnnulmentOutcome :=
  let autoStay := inp.regime.autoStaysEnforcement
  let domesticStayGranted :=
    inp.stayRequestedByParty && (inp.sufficientSecurityPosted == .yes) && inp.courtOrderedStay
  let wStatus := evalAnnulmentWaiverStatus inp.regime inp.waiverScope
    inp.waivingPartiesDomicileOutsideTurkey inp.waiverInArbitrationAgreementOrPostWritten
  let timeStatus :=
    if !(isValidOrderedDates inp.notifyDate inp.filingDate) then StatusTag.undet
    else (evalDeadlineBound inp.filingDate (arbitrationRawDeadline inp.regime inp.notifyDate) false
      "mtk4686_m15_A_otuz_gunluk_iptal_suresi_asildi" "arbitration_dini_tatil_takvimi_kapsam_disi"
      (some inp.notifyDate)).status
  let stayed : TriBool :=
    if domesticStayGranted then .yes
    else if !autoStay then .no
    else if wStatus == .validFullWaiver || timeStatus == .viol then .no
    else if wStatus == .undeterminedForm || timeStatus != .sat then .unknown
    else .yes
  let wValid := match wStatus with
    | .validFullWaiver | .validPartialWaiver => true
    | _ => false
  let mVerdict := evalMeritsReviewRequest inp
  let verdict : Verdict :=
    if !(isValidSimpleDate inp.notifyDate && isValidSimpleDate inp.filingDate) then
      Verdict.mkUndet (.missingFact "arbitration_gecersiz_takvim_tarihi")
    else if !dateLe inp.notifyDate inp.filingDate then
      Verdict.mkUndet (.missingFact "arbitration_dava_tebligden_once")
    else
      match wStatus with
      | .undeterminedForm =>
          Verdict.mkUndet (.missingFact "mtk4686_m15_A_feragat_yazili_sekil_belirsiz")
      | .validFullWaiver =>
          Verdict.mkViol "mtk4686_m15_A_gecerli_tam_feragat_iptal_davasi_engeli"
      | _ =>
          let raw := arbitrationRawDeadline inp.regime inp.notifyDate
          let expiredCode :=
            match inp.regime with
            | .domesticHmkM439     => "hmk6100_m439_4_bir_aylik_iptal_suresi_asildi"
            | .internationalMtkM15 => "mtk4686_m15_A_otuz_gunluk_iptal_suresi_asildi"
          let vTime := evalDeadlineBound inp.filingDate raw false
            expiredCode "arbitration_dini_tatil_takvimi_kapsam_disi" (some inp.notifyDate)
          let vGrounds := evalArbitrationGrounds r inp wStatus
          Verdict.and vTime vGrounds
  { autoStaysEnforcement := autoStay
    enforcementStayed := stayed
    waiverStatus := wStatus
    waiverIsValid := wValid
    meritsReviewVerdict := mVerdict
    verdict := verdict }

/-! ### Yardimci (private) tarih ve cebir lemmalari -/

private theorem daysInMonth_ge_28 (y m : Nat) : 28 ≤ daysInMonth y m := by
  unfold daysInMonth
  split
  all_goals first | omega | (cases isLeapYear y <;> simp)

private theorem isValidSimpleDate_nextDay (d : SimpleDate) (h : isValidSimpleDate d = true) :
    isValidSimpleDate (nextDay d) = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨⟨hM1, hM12⟩, hD1⟩, hDmax⟩⟩
  by_cases hLt : d.day < daysInMonth d.year d.month
  · have hEq : nextDay d = { d with day := d.day + 1 } := by
      unfold nextDay
      simp [hLt]
    rw [hEq]
    unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hY, ⟨⟨⟨hM1, hM12⟩, by omega⟩, by omega⟩⟩
  · by_cases hMLt : d.month < 12
    · have hEq : nextDay d = { year := d.year, month := d.month + 1, day := 1 } := by
        unfold nextDay
        simp [hLt, hMLt]
      rw [hEq]
      have hDim := daysInMonth_ge_28 d.year (d.month + 1)
      unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hY, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩
    · have hEq : nextDay d = { year := d.year + 1, month := 1, day := 1 } := by
        unfold nextDay
        simp [hLt, hMLt]
      rw [hEq]
      have hDim := daysInMonth_ge_28 (d.year + 1) 1
      unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩⟩

private theorem isValidSimpleDate_addDays (d : SimpleDate) (n : Nat)
    (h : isValidSimpleDate d = true) : isValidSimpleDate (addDays d n) = true := by
  induction n generalizing d with
  | zero => exact h
  | succ k ih => exact ih (nextDay d) (isValidSimpleDate_nextDay d h)

private theorem isValidSimpleDate_addMonthsClamped (d : SimpleDate) (m : Nat)
    (h : isValidSimpleDate d = true) : isValidSimpleDate (addMonthsClamped d m) = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨_, hD1⟩, _⟩⟩
  unfold addMonthsClamped
  dsimp only
  have hDim := daysInMonth_ge_28 (d.year + (d.month - 1 + m) / 12) ((d.month - 1 + m) % 12 + 1)
  have hTm1 : 1 ≤ (d.month - 1 + m) % 12 + 1 := by omega
  have hTm12 : (d.month - 1 + m) % 12 + 1 ≤ 12 := by omega
  have hTy : 1970 ≤ d.year + (d.month - 1 + m) / 12 := by omega
  have hDayNotZero : (d.day == 0) = false := by
    cases hd : d.day with
    | zero => omega
    | succ k => rfl
  by_cases hGt : d.day > daysInMonth (d.year + (d.month - 1 + m) / 12) ((d.month - 1 + m) % 12 + 1)
  · unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
    simp only [hGt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hTy, ⟨⟨⟨hTm1, hTm12⟩, by omega⟩, Nat.le_refl _⟩⟩
  · unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate
    simp only [hGt, hDayNotZero, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hTy, ⟨⟨⟨hTm1, hTm12⟩, hD1⟩, by omega⟩⟩

private theorem isValidSimpleDate_arbitrationRawDeadline (reg : ArbitrationRegime) (d : SimpleDate)
    (h : isValidSimpleDate d = true) : isValidSimpleDate (arbitrationRawDeadline reg d) = true := by
  cases reg
  · exact isValidSimpleDate_addMonthsClamped d 1 h
  · exact isValidSimpleDate_addDays d 30 h

private theorem evalDeadlineBoundWith_ne_conf (actionDate rawDeadline : SimpleDate)
    (p q : Bool) (eCode oCode : String) (st : Option SimpleDate) :
    (evalDeadlineBoundWith actionDate rawDeadline p q eCode oCode st).status ≠ .conf := by
  unfold evalDeadlineBoundWith
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalDeadlineBound_ne_conf (actionDate rawDeadline : SimpleDate) (rec : Bool)
    (eCode oCode : String) (st : Option SimpleDate := none) :
    (evalDeadlineBound actionDate rawDeadline rec eCode oCode st).status ≠ .conf :=
  evalDeadlineBoundWith_ne_conf _ _ _ _ _ _ _

private theorem evalIstinafMonetaryGate_ne_conf (inp : IstinafAdmissibilityInput) :
    (evalIstinafMonetaryGate inp).status ≠ .conf := by
  unfold evalIstinafMonetaryGate
  dsimp only
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalTemyizGate_ne_conf (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) :
    (evalTemyizSubjectAndMonetaryGate r inp).status ≠ .conf := by
  unfold evalTemyizSubjectAndMonetaryGate
  cases inp.category <;> dsimp only <;> repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalArbitrationGrounds_ne_conf (r : CivilProcedureReading)
    (inp : ArbitrationAnnulmentInput) (ws : WaiverValidityStatus) :
    (evalArbitrationGrounds r inp ws).status ≠ .conf := by
  unfold evalArbitrationGrounds
  dsimp only
  split
  · simp [Verdict.mkSat]
  · split
    · simp [Verdict.mkSat]
    · split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkUndet]
        · split
          · split <;> simp [Verdict.mkUndet, Verdict.mkViol]
          · split
            · simp [Verdict.mkViol]
            · split
              · simp [Verdict.mkViol]
              · simp [Verdict.mkViol]

private theorem and_status_viol_left {a b : Verdict}
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hs : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem and_status_viol_right {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases hs : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem and_status_sat_of_both {a b : Verdict}
    (ha : a.status = .sat) (hb : b.status = .sat) :
    (Verdict.and a b).status = .sat := by
  simp [Verdict.and, statusAnd, ha, hb]

private theorem and_status_undet_of_sat_left {a b : Verdict}
    (ha : a.status = .sat) (hb : b.status = .undet) :
    (Verdict.and a b).status = .undet := by
  simp [Verdict.and, statusAnd, ha, hb]

private theorem and_status_undet_of_sat_right {a b : Verdict}
    (ha : a.status = .undet) (hb : b.status = .sat) :
    (Verdict.and a b).status = .undet := by
  simp [Verdict.and, statusAnd, ha, hb]

/-! ### 6. Resmi teoremler - Grup A: Okuma uzayi, tarih dogrulayici ve oncul kokeni -/

/-- `allCivilReadings` tam 16 (`2^4`) okuma icerir ve her `CivilProcedureReading` bu listede yer alir. -/
theorem civil_procedure_reading_space_complete (r : CivilProcedureReading) :
    allCivilReadings.length = 16 ∧ r ∈ allCivilReadings := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- Kurumsal/ictihadi oncul kokenleri (`PremiseKind.institutional`) acikca siniflandirilmistir:
    aleyhe bozma yasagi, gorevin kesin hukumden once incelenmesi ve ic tahkimde onceden feragat yasagi. -/
theorem institutional_premises_classified :
    reformatioInPeiusPremiseKind = .institutional ∧
    jurisdictionBeforeResJudicataPremiseKind = .institutional ∧
    domesticArbitrationPreWaiverBarPremiseKind = .institutional := by
  decide

/-- Dort yorum koordinatinin oncul kokenleri acikca ayrilmistir. -/
theorem reading_coordinate_premise_kinds_classified :
    civilCoordinatePremiseKind .r1_broadFactNucleusResJudicata = .interpretive ∧
    civilCoordinatePremiseKind .r2_extendReformatioBanToProceduralCosts = .institutional ∧
    civilCoordinatePremiseKind .r3_strictPublicOrderAnnulmentScope = .interpretive ∧
    civilCoordinatePremiseKind .r4_m362_3IncludesEqualToTemyizThreshold = .interpretive := by
  decide

/-- Tarih dogrulama gerileme teoremi: sifir yili (`0000-01-01`) gecersizdir ve `evalDeadlineBound`
    gecersiz ham son gunu (`2026-02-30`) `.undet` ile reddeder. -/
theorem date_validator_rejects_year_zero_and_invalid_raw_deadline :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    isValidSimpleDate ⟨2026, 2, 30⟩ = false ∧
    (evalDeadlineBound ⟨2026, 2, 20⟩ ⟨2026, 2, 30⟩ false "exp" "cov").status = .undet ∧
    (evalDeadlineBound ⟨0, 1, 1⟩ ⟨2026, 3, 15⟩ false "exp" "cov").status = .undet := by
  decide

/-- M6 gerileme teoremi (`Tatiller2429.daysBeforeYear` 1970 alt siniri):
    1970 oncesi tum tarihler `isValidSimpleDate` ile reddedilir; `1969-01-02` ile `1968-12-31`
    arasinda sahte kronolojik siralama veya sahte `.sat`/`.viol` uretilmez (`.undet`). -/
theorem date_validator_rejects_pre_1970_dates_and_inverted_bounds :
    isValidSimpleDate ⟨1969, 1, 2⟩ = false ∧
    isValidSimpleDate ⟨1968, 12, 31⟩ = false ∧
    isValidOrderedDates ⟨1969, 1, 2⟩ ⟨1968, 12, 31⟩ = false ∧
    (evalDeadlineBound ⟨1969, 1, 2⟩ ⟨1968, 12, 31⟩ false "exp" "cov").status = .undet ∧
    isValidSimpleDate ⟨1970, 1, 1⟩ = true := by
  decide

/-! ### 7. Resmi teoremler - Grup B: Dava sartlari, kesin hukum, derdestlik ve ticari arabuluculuk -/

/-- HMK m. 114/1-c gorev eksikligi, kesin hukum, derdestlik ve arabuluculuktan ONCE incelenir. -/
theorem jurisdiction_evaluated_before_res_judicata_and_lis_pendens
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (h : inp.subjectMatterJurisdiction = false) :
    (evalActionConditions r inp).disposition = .dismissLackOfJurisdiction ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, h, Verdict.mkViol]

/-- HMK m. 114/1-ch kesin yetkisizlik, gorev tamamken kesin hukum ve derdestlikten ONCE incelenir. -/
theorem exclusive_venue_evaluated_before_res_judicata_and_lis_pendens
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = false) :
    (evalActionConditions r inp).disposition = .dismissExclusiveVenue ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, hJur, hVen, Verdict.mkViol]

/-- HMK m. 114/1-i ve m. 303/1-2: uclu aynilikli ve onceki hukumde hukme baglanmis kesin hukum
    tamamlanamaz usulden ret nedenidir ve `m. 115/3` bayragiyla asla asilamaz. -/
theorem res_judicata_triple_identity_non_curable_dismissal
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorFinalJudgment)
    (hParty : inp.tripleIdentity.partyIdentity = .sameOriginalParties)
    (hSubj : inp.tripleIdentity.sameOperativePartAndClaimResult = true)
    (hAdj : inp.tripleIdentity.claimActuallyAdjudicatedM303_2 = .yes)
    (hCause : inp.tripleIdentity.causeOfAction = .identicalMaterialFacts) :
    (evalActionConditions r inp).disposition = .dismissNonCurableResJudicata ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, evalTripleIdentity, PartyIdentityStatus.countsAsSameParty,
    CauseOfActionStatus.matches, triAnd, hJur, hVen, hPrior, hParty, hSubj, hAdj, hCause,
    Verdict.mkViol]

/-- HMK m. 303/2: onceki hukumde gercekten hukme baglanmamis (`.no`) talep kesin hukum engeli
    olusturmaz; hukme baglanip baglanmadigi belirsizse (`.unknown`) `.undet` korunur. -/
theorem res_judicata_m303_2_requires_actual_adjudication
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorFinalJudgment)
    (hParty : inp.tripleIdentity.partyIdentity = .sameOriginalParties)
    (hSubj : inp.tripleIdentity.sameOperativePartAndClaimResult = true)
    (hCause : inp.tripleIdentity.causeOfAction = .identicalMaterialFacts) :
    evalTripleIdentity r true { inp.tripleIdentity with claimActuallyAdjudicatedM303_2 := .no } = .no ∧
    (evalActionConditions r { inp with
      tripleIdentity := { inp.tripleIdentity with claimActuallyAdjudicatedM303_2 := .unknown }
    }).verdict.status = .undet := by
  constructor
  · simp [evalTripleIdentity, PartyIdentityStatus.countsAsSameParty, CauseOfActionStatus.matches,
      triAnd, hParty, hSubj, hCause]
  · simp [evalActionConditions, evalTripleIdentity, PartyIdentityStatus.countsAsSameParty,
      CauseOfActionStatus.matches, triAnd, hJur, hVen, hPrior, hParty, hSubj, hCause,
      Verdict.mkUndet]

/-- HMK m. 303/3: kesin hukum taraflarin kulli haleflerini de baglar. -/
theorem res_judicata_binds_universal_successor_m303_3
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorFinalJudgment)
    (hParty : inp.tripleIdentity.partyIdentity = .universalSuccessorM303_3)
    (hSubj : inp.tripleIdentity.sameOperativePartAndClaimResult = true)
    (hAdj : inp.tripleIdentity.claimActuallyAdjudicatedM303_2 = .yes)
    (hCause : inp.tripleIdentity.causeOfAction = .identicalMaterialFacts) :
    (evalActionConditions r inp).disposition = .dismissNonCurableResJudicata ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, evalTripleIdentity, PartyIdentityStatus.countsAsSameParty,
    CauseOfActionStatus.matches, triAnd, hJur, hVen, hPrior, hParty, hSubj, hAdj, hCause,
    Verdict.mkViol]

/-- HMK m. 303/4: kesin hukumden sonra dava konusunu devralan veya uzerinde sinirli ayni hak /
    fer'i zilyetlik kazanan kisiler (TMK iyiniyetli kazanimi yoksa `.no`) kesin hukumle baglidir;
    TMK iyiniyetli kazanimi varsa (`.yes`) kesin hukum baglamaz; `.unknown` ise `.undet` doner. -/
theorem res_judicata_m303_4_post_finalization_successor_and_good_faith_exception
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (kind : PostFinalizationSuccessorKind)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorFinalJudgment)
    (hParty : inp.tripleIdentity.partyIdentity = .postFinalizationSuccessorM303_4 kind)
    (hSubj : inp.tripleIdentity.sameOperativePartAndClaimResult = true)
    (hAdj : inp.tripleIdentity.claimActuallyAdjudicatedM303_2 = .yes)
    (hCause : inp.tripleIdentity.causeOfAction = .identicalMaterialFacts) :
    (evalActionConditions r { inp with
      tripleIdentity := { inp.tripleIdentity with acquiredInGoodFaithTmk := .no }
    }).disposition = .dismissNonCurableResJudicata ∧
    evalTripleIdentity r true { inp.tripleIdentity with acquiredInGoodFaithTmk := .yes } = .no ∧
    (evalActionConditions r { inp with
      tripleIdentity := { inp.tripleIdentity with acquiredInGoodFaithTmk := .unknown }
    }).verdict.status = .undet := by
  refine ⟨?_, ?_, ?_⟩
  · simp [evalActionConditions, evalTripleIdentity, PartyIdentityStatus.countsAsSameParty,
      CauseOfActionStatus.matches, triAnd, hJur, hVen, hPrior, hParty, hSubj, hAdj, hCause]
  · simp [evalTripleIdentity, PartyIdentityStatus.countsAsSameParty, CauseOfActionStatus.matches,
      triAnd, hParty, hSubj, hAdj, hCause]
  · simp [evalActionConditions, evalTripleIdentity, PartyIdentityStatus.countsAsSameParty,
      CauseOfActionStatus.matches, triAnd, hJur, hVen, hPrior, hParty, hSubj, hAdj, hCause,
      Verdict.mkUndet]

/-- HMK m. 303/5: davada taraf olmayan muteselsil borclu veya alacakli hakkinda uclu aynilik
    olusmaz; kesin hukum veya derdestlik engeli dogmaz. -/
theorem res_judicata_excludes_non_party_joint_debtor_creditor_m303_5
    (r : CivilProcedureReading) (forFinal : Bool) (t : TripleIdentityInput)
    (hJoint : t.partyIdentity = .nonPartyJointDebtorOrCreditorM303_5) :
    evalTripleIdentity r forFinal t = .no := by
  simp [evalTripleIdentity, PartyIdentityStatus.countsAsSameParty, triAnd, hJoint]

/-- HMK m. 303/1: dava sebebi maddi vakialardir; yalniz hukuki nitelendirme etiketinin degismesi
    degerlendirme sonucunu degistirmez. -/
theorem res_judicata_invariant_under_legal_label_change
    (r : CivilProcedureReading) (inp : ActionConditionsInput) (lbl : Bool) :
    evalActionConditions r { inp with tripleIdentity := { inp.tripleIdentity with differentLegalLabelOnly := lbl } } =
      evalActionConditions r inp := by
  simp [evalActionConditions, evalTripleIdentity]

/-- Sonradan yapilan kanun degisikligi veya Yargitay IBK degisikligi mevcut `HMK m. 303`
    kesin hukmunu kendiliginden ortadan kaldirmaz. -/
theorem res_judicata_not_undone_by_statute_amendment_or_ibk
    (r : CivilProcedureReading) (inp : ActionConditionsInput) (amend ibk : Bool)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorFinalJudgment)
    (hId : evalTripleIdentity r true inp.tripleIdentity = .yes) :
    let inp' := { inp with tripleIdentity := { inp.tripleIdentity with
      subsequentStatuteAmendment := amend, subsequentIbkChange := ibk } }
    (evalActionConditions r inp').disposition = .dismissNonCurableResJudicata ∧
    (evalActionConditions r inp').verdict.status = .viol := by
  have hId' : evalTripleIdentity r true { inp.tripleIdentity with
      subsequentStatuteAmendment := amend, subsequentIbkChange := ibk } = .yes := by
    simpa [evalTripleIdentity] using hId
  simp [evalActionConditions, hJur, hVen, hPrior, hId', Verdict.mkViol]

/-- HMK m. 114/1-ı derdestlik: uclu aynilikli onceki derdest dava varsa usulden ret verilir. -/
theorem lis_pendens_triple_identity_dismissal_m114_1_ı
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hPrior : inp.priorProceeding = .priorPendingSuit)
    (hId : evalTripleIdentity r false inp.tripleIdentity = .yes) :
    (evalActionConditions r inp).disposition = .dismissNonCurableLisPendens ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, hJur, hVen, hPrior, hId, Verdict.mkViol]

/-- 6102 TTK m. 5/A + 6325 m. 18/A-2 c. 4: zorunlu ticari arabuluculuga tabi (ticari + parasal)
    davada arabulucuya hic basvurulmamasi tamamlanamaz eksiklik olup usulden ret gerektirir. -/
theorem mandatory_commercial_mediation_unapplied_non_curable
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hNoPrior : inp.priorProceeding = .none)
    (hComm : inp.isCommercialSuitM4 = true)
    (hMon : inp.claimHasMonetarySubject = true)
    (hCat : inp.commercialClaim.isTtkM5ACategory = true)
    (hNotApp : inp.mediationApplied = false)
    (hArb : inp.arbitrationAgreementOrMandatoryAdr = .no) :
    (evalActionConditions r inp).disposition = .dismissNonCurableMandatoryMediation ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  simp [evalActionConditions, requiresCommercialMandatoryMediation,
    hJur, hVen, hNoPrior, hComm, hMon, hCat, hNotApp, hArb, Verdict.mkViol]

/-- 6325 m. 18/A-18: tahkim sozlesmesi veya ozel kanunda zorunlu alternatif cozum yolu varsa
    arabulucuya basvurulmamasi dava sartindan ret sonucu dogurmaz; bilgi belirsizse `.undet`. -/
theorem m18A_18_arbitration_disapplies_mediation_condition (r : CivilProcedureReading) :
    let base : ActionConditionsInput := {
      isCommercialSuitM4 := true, claimHasMonetarySubject := true,
      commercialClaim := .monetaryClaim, mediationApplied := false }
    (evalActionConditions r base).disposition = .dismissNonCurableMandatoryMediation ∧
    (evalActionConditions r { base with arbitrationAgreementOrMandatoryAdr := .yes }).disposition =
      .proceedToMerits ∧
    (evalActionConditions r { base with arbitrationAgreementOrMandatoryAdr := .unknown }).verdict.status =
      .undet := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- 6102 TTK m. 5/A (7445/37 dahil): bes ticari kategori YALNIZCA ticari dava ve konusu para
    oldugunda zorunlu arabuluculuga tabidir; parasal olmayan tespit/tazminat davalari tabi degildir. -/
theorem ttk_m5A_monetary_scope_across_all_five_categories :
    requiresCommercialMandatoryMediation true true .monetaryClaim = true ∧
    requiresCommercialMandatoryMediation true true .indemnityClaim = true ∧
    requiresCommercialMandatoryMediation true true .annulmentOfObjection = true ∧
    requiresCommercialMandatoryMediation true true .negativeDeclaratory = true ∧
    requiresCommercialMandatoryMediation true true .restitutionClaim = true ∧
    requiresCommercialMandatoryMediation true false .negativeDeclaratory = false ∧
    requiresCommercialMandatoryMediation true false .indemnityClaim = false ∧
    requiresCommercialMandatoryMediation false true .monetaryClaim = false ∧
    requiresCommercialMandatoryMediation true true .nonCommercialOrExempt = false := by
  decide

/-- 6325 m. 18/A-2 c. 2-3: arabuluculuga basvurulmus ancak son tutanak dilekceye eklenmemisse
    1 haftalik (7 gun) kesin sure verilir; HMK m. 120/2 gider avansi eksiginde 2 haftalik (14 gun)
    kesin sure verilir. -/
theorem missing_minutes_7_days_and_expense_advance_14_days_cure_periods
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hNoPrior : inp.priorProceeding = .none)
    (hNotCured : inp.curedByJudgmentDateM115_3 = false)
    (hNotExp : inp.peremptoryCurePeriodGivenAndExpired = false)
    (hArb : inp.arbitrationAgreementOrMandatoryAdr = .no) :
    (evalActionConditions r { inp with
      isCommercialSuitM4 := true, claimHasMonetarySubject := true,
      commercialClaim := .monetaryClaim, mediationApplied := true,
      mediationFinalMinutesAttached := false
    }).disposition =
      .grantPeremptoryCurePeriod (some 7) "huak6325_m18A_2_son_tutanak_bir_hafta_kesin_sure" ∧
    (evalActionConditions r { inp with
      commercialClaim := .nonCommercialOrExempt,
      missingExpenseAdvanceM114_1_g := true
    }).disposition =
      .grantPeremptoryCurePeriod (some 14) "hmk6100_m120_2_gider_avansi_iki_hafta_kesin_sure" := by
  constructor
  · simp [evalActionConditions, requiresCommercialMandatoryMediation,
      CommercialClaimKind.isTtkM5ACategory, hJur, hVen, hNoPrior, hNotCured, hNotExp, hArb]
  · simp [evalActionConditions, requiresCommercialMandatoryMediation,
      CommercialClaimKind.isTtkM5ACategory, hJur, hVen, hNoPrior, hNotCured, hNotExp, hArb]

/-- HMK m. 77/1: vekaletname eksigi kesin surede giderilmez ve asil taraf da kesin sure icinde
    islemleri kabul ettigini dilekceyle bildirmezse (`.no`), sonuc genel usulden ret degil,
    davanin acilmamis veya yapilan islemin gerceklesmemis sayilmasidir (`.deemedNotFiledOrActNotPerformedM77`). -/
theorem missing_poa_m77_distinct_outcome_after_expired_cure_period
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hNoPrior : inp.priorProceeding = .none)
    (hNoMin : requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim = false ∨
              (inp.mediationApplied = true ∧ inp.mediationFinalMinutesAttached = true))
    (hNoExpAdv : inp.missingExpenseAdvanceM114_1_g = false)
    (hPoa : inp.missingPowerOfAttorneyM114_1_f = true)
    (hNoRat : inp.principalRatifiedActionsInTime = .no)
    (hExp : inp.peremptoryCurePeriodGivenAndExpired = true)
    (hArb : inp.arbitrationAgreementOrMandatoryAdr = .no) :
    (evalActionConditions r inp).disposition = .deemedNotFiledOrActNotPerformedM77 ∧
    (evalActionConditions r inp).verdict.status = .viol := by
  have hMed : (requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim && !inp.mediationApplied) = false ∧
              (requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim && !inp.mediationFinalMinutesAttached) = false := by
    rcases hNoMin with h0 | ⟨ha, hm⟩
    · simp [h0]
    · simp [ha, hm]
  have hb : (TriBool.no != TriBool.yes) = true := rfl
  have hu : (TriBool.no == TriBool.unknown) = false := rfl
  simp [evalActionConditions, hJur, hVen, hNoPrior, hArb, hb, hu, hMed.1, hMed.2, hNoExpAdv, hPoa, hNoRat, hExp, Verdict.mkViol]

/-- M4 gerileme teoremi (`HMK m. 77/1`): vekaletname kesin sure icinde sunulmasa dahi
    asil taraf verilen kesin sure icinde yapilan islemleri kabul ettigini dilekceyle mahkemeye
    bildirirse (`.yes`) dava acilmamis sayilmaz (`.proceedToMerits`, `.sat`); bildirmezse (`.no`)
    `.deemedNotFiledOrActNotPerformedM77` (`.viol`); bilinmiyorsa (`.unknown`) `.undet` korunur. -/
theorem m77_1_principal_ratification_in_time_saves_suit_and_unknown_preserves_undet
    (r : CivilProcedureReading) :
    let base : ActionConditionsInput := {
      missingPowerOfAttorneyM114_1_f := true,
      peremptoryCurePeriodGivenAndExpired := true
    }
    let ratified : ActionConditionsInput := { base with principalRatifiedActionsInTime := .yes }
    let notRatified : ActionConditionsInput := { base with principalRatifiedActionsInTime := .no }
    let unknownRat : ActionConditionsInput := { base with principalRatifiedActionsInTime := .unknown }
    (evalActionConditions r ratified).disposition = .proceedToMerits ∧
    (evalActionConditions r ratified).verdict.status = .sat ∧
    (evalActionConditions r notRatified).disposition = .deemedNotFiledOrActNotPerformedM77 ∧
    (evalActionConditions r notRatified).verdict.status = .viol ∧
    (evalActionConditions r unknownRat).disposition = .undeterminedPoaRatificationM77 ∧
    (evalActionConditions r unknownRat).verdict.status = .undet := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- HMK m. 115/3: esasa girilmeden once fark edilmemis/ileri surulmemis ve hakkinda kesin sure
    dolmamis tamamlanabilir eksiklik karar anina kadar giderilmisse usulden ret verilemez (`.sat`). -/
theorem curable_defect_cured_by_judgment_date_proceeds_m115_3
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hNoPrior : inp.priorProceeding = .none)
    (hMedOk : requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim = false ∨
              inp.mediationApplied = true)
    (hNotExp : inp.peremptoryCurePeriodGivenAndExpired = false)
    (hNotNoticed : inp.noticedOrRaisedBeforeMerits = false)
    (hCured : inp.curedByJudgmentDateM115_3 = true)
    (hArb : inp.arbitrationAgreementOrMandatoryAdr = .no) :
    (evalActionConditions r inp).disposition = .proceedToMerits ∧
    (evalActionConditions r inp).verdict.status = .sat := by
  have hMed : (requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim && !inp.mediationApplied) = false := by
    rcases hMedOk with h1 | h2
    · simp [h1]
    · simp [h2]
  have hb : (TriBool.no != TriBool.yes) = true := rfl
  have hu : (TriBool.no == TriBool.unknown) = false := rfl
  unfold evalActionConditions
  simp only [hJur, hVen, hNoPrior, hArb, hb, hu, Bool.and_true, Bool.and_false, Bool.false_and,
    hMed, hNotExp, hNotNoticed, hCured, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self]
  split
  · simp [Verdict.mkSat]
  · simp [Verdict.mkSat]

/-- B4 gerileme teoremi (`HMK m. 115/2`, `m. 94/3`, `m. 77/1`, `6325 m. 18/A-2`): verilmis kesin sure
    giderilmeden dolduktan sonra (vekaletnamede asil taraf kabul dilekcesi de yoksa `.no`)
    `curedByJudgmentDateM115_3 = true` bayragi davayi ASLA `.proceedToMerits` durumuna kurtaramaz;
    kesin `.viol` sonucunu dogurur. -/
theorem m115_3_cure_cannot_override_expired_peremptory_period
    (r : CivilProcedureReading) (inp : ActionConditionsInput)
    (hJur : inp.subjectMatterJurisdiction = true)
    (hVen : inp.exclusiveVenueSatisfied = true)
    (hNoPrior : inp.priorProceeding = .none)
    (hMedOk : requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim = false ∨
              inp.mediationApplied = true)
    (hDef : (requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim && !inp.mediationFinalMinutesAttached) = true ∨
            inp.missingExpenseAdvanceM114_1_g = true ∨
            (inp.missingPowerOfAttorneyM114_1_f = true ∧ inp.principalRatifiedActionsInTime = .no))
    (hExp : inp.peremptoryCurePeriodGivenAndExpired = true)
    (hArb : inp.arbitrationAgreementOrMandatoryAdr = .no) :
    (evalActionConditions r { inp with curedByJudgmentDateM115_3 := true }).disposition ≠ .proceedToMerits ∧
    (evalActionConditions r { inp with curedByJudgmentDateM115_3 := true }).verdict.status = .viol := by
  have hMed : (requiresCommercialMandatoryMediation inp.isCommercialSuitM4 inp.claimHasMonetarySubject inp.commercialClaim && !inp.mediationApplied) = false := by
    rcases hMedOk with h1 | h2
    · simp [h1]
    · simp [h2]
  have hb : (TriBool.no != TriBool.yes) = true := rfl
  have hu : (TriBool.no == TriBool.unknown) = false := rfl
  unfold evalActionConditions
  simp only [hJur, hVen, hNoPrior, hArb, hb, hu, Bool.and_true, Bool.and_false, Bool.false_and,
    hMed, hExp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hDef with h1 | h2 | ⟨h3a, h3b⟩
  · simp [h1, Verdict.mkViol]
  · simp [h2, Verdict.mkViol]
  · have hNe : (TriBool.no != TriBool.yes) = true := rfl
    simp only [h3a, h3b, hNe, Bool.true_and, Bool.or_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    split <;> simp [Verdict.mkViol]

/-! ### 8. Resmi teoremler - Grup C: Kanun yollari (istinaf & temyiz), 7550/20,
    AYM K.2026/48, 7589/25, katilma yoluyla basvuru ve aleyhe bozma yasagi -/

/-- `computeAppealDeadline d true` tam olarak `Hmk6100.computeHmkDeadline d .istinafBasvurusu false`
    sonucunu uretir. -/
theorem appeal_deadline_matches_hmk6100_istinaf (d : SimpleDate) :
    computeAppealDeadline d true = computeHmkDeadline d .istinafBasvurusu false := by
  rfl

/-- HMK m. 345 / m. 361 adli tatil ve 2429 dini/resmi tatil uzama ornekleri (`by decide`). -/
theorem appeal_deadline_recess_and_holiday_examples :
    computeAppealDeadline ⟨2026, 7, 10⟩ true = ⟨2026, 9, 7⟩ ∧
    computeAppealDeadline ⟨2025, 7, 10⟩ true = ⟨2025, 9, 8⟩ ∧
    computeAppealDeadline ⟨2026, 3, 5⟩ true = ⟨2026, 3, 19⟩ ∧
    computeAppealDeadline ⟨2026, 10, 15⟩ true = ⟨2026, 10, 30⟩ := by
  decide

/-- Gecersiz takvim tarihi veya tebligden once yapilan basvuru hem istinafta hem temyizde
    `.undet` uretir; sahte `.sat` veya sahte `.viol` uretmez. -/
theorem appeal_invalid_or_inverted_dates_undet
    (r : CivilProcedureReading) (inpI : IstinafAdmissibilityInput) (inpT : TemyizAdmissibilityInput)
    (hBadI : isValidOrderedDates inpI.serviceDate inpI.filingDate = false)
    (hBadT : isValidOrderedDates inpT.serviceDate inpT.filingDate = false) :
    (evalIstinafAdmissibility inpI).status = .undet ∧
    (evalTemyizAdmissibility r inpT).status = .undet := by
  constructor
  · unfold isValidOrderedDates at hBadI
    unfold evalIstinafAdmissibility
    cases hv : (isValidSimpleDate inpI.suitFilingDate &&
                isValidSimpleDate inpI.firstInstanceJudgmentDate &&
                isValidSimpleDate inpI.serviceDate &&
                isValidSimpleDate inpI.filingDate)
    · simp [Verdict.mkUndet]
    · simp only [Bool.and_eq_true] at hv
      simp only [hv.1.2, hv.2, Bool.and_self, Bool.true_and] at hBadI
      simp [hBadI, Verdict.mkUndet]
  · unfold isValidOrderedDates at hBadT
    unfold evalTemyizAdmissibility
    cases hv : (isValidSimpleDate inpT.suitFilingDate &&
                isValidSimpleDate inpT.firstInstanceJudgmentDate &&
                isValidSimpleDate inpT.bamJudgmentDate &&
                isValidSimpleDate inpT.serviceDate &&
                isValidSimpleDate inpT.filingDate)
    · simp [Verdict.mkUndet]
    · simp only [Bool.and_eq_true] at hv
      simp only [hv.1.2, hv.2, Bool.and_self, Bool.true_and] at hBadT
      simp [hBadT, Verdict.mkUndet]

/-- 2020-2035 dini tatil takvimi kapsami disindaki sure asimlarinda `evalDeadlineBound`
    sahte `.viol` uretmez, `.undet` doner. -/
theorem appeal_out_of_calendar_coverage_never_spurious_viol
    (actionDate rawDeadline : SimpleDate) (rec : Bool) (eCode oCode : String)
    (hValA : isValidSimpleDate actionDate = true)
    (hValR : isValidSimpleDate rawDeadline = true)
    (hPast : dateLe actionDate (computeProceduralDeadline rawDeadline rec) = false)
    (hOut : proceduralDeadlineCalendarVerified rawDeadline rec = false) :
    (evalDeadlineBound actionDate rawDeadline rec eCode oCode).status = .undet := by
  simp only [evalDeadlineBound, evalDeadlineBoundWith, hValA, hValR, hPast, hOut, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.any_none]
  split <;> simp [Verdict.mkUndet]

/-- m. 103'te sayilmayan iste, dogrulanmis 2020-2035 takvimi icinde, hem erken hem gec okumanin
    iki haftalik son gununu asan ve 2020 durma penceresiyle ortusmeyen istinaf ve temyiz
    basvurulari kesin `.viol` uretir. -/
theorem appeal_late_filing_within_verified_calendar_viol
    (r : CivilProcedureReading) (inpI : IstinafAdmissibilityInput) (inpT : TemyizAdmissibilityInput)
    (hNoJoinI : inpI.isCrossAppealByJoinder = false)
    (hValI : isValidSimpleDate inpI.suitFilingDate = true ∧
             isValidSimpleDate inpI.firstInstanceJudgmentDate = true ∧
             isValidSimpleDate inpI.serviceDate = true ∧
             isValidSimpleDate inpI.filingDate = true)
    (hOrdI : dateLe inpI.suitFilingDate inpI.firstInstanceJudgmentDate = true ∧
             dateLe inpI.firstInstanceJudgmentDate inpI.serviceDate = true ∧
             dateLe inpI.serviceDate inpI.filingDate = true)
    (hClsI : inpI.recessClass = .notListedInM103)
    (hLateI : dateLe inpI.filingDate (computeAppealDeadline inpI.serviceDate true) = false)
    (hLatestI : dateLe inpI.filingDate (hmkLatestReadingDeadline (addDays inpI.serviceDate 14) true) = false)
    (hSuspI : overlapsSuspension7226 inpI.serviceDate
                (hmkLatestReadingDeadline (addDays inpI.serviceDate 14) true) = false)
    (hCovI : proceduralDeadlineCalendarVerified (addDays inpI.serviceDate 14) true = true)
    (hNoJoinT : inpT.isCrossAppealByJoinder = false)
    (hValT : isValidSimpleDate inpT.suitFilingDate = true ∧
             isValidSimpleDate inpT.firstInstanceJudgmentDate = true ∧
             isValidSimpleDate inpT.bamJudgmentDate = true ∧
             isValidSimpleDate inpT.serviceDate = true ∧
             isValidSimpleDate inpT.filingDate = true)
    (hOrdT : dateLe inpT.suitFilingDate inpT.firstInstanceJudgmentDate = true ∧
             dateLe inpT.firstInstanceJudgmentDate inpT.bamJudgmentDate = true ∧
             dateLe inpT.bamJudgmentDate inpT.serviceDate = true ∧
             dateLe inpT.serviceDate inpT.filingDate = true)
    (hClsT : effectiveTemyizSubjectToRecess inpT = some true)
    (hLateT : dateLe inpT.filingDate (computeAppealDeadline inpT.serviceDate true) = false)
    (hLatestT : dateLe inpT.filingDate (hmkLatestReadingDeadline (addDays inpT.serviceDate 14) true) = false)
    (hSuspT : overlapsSuspension7226 inpT.serviceDate
                (hmkLatestReadingDeadline (addDays inpT.serviceDate 14) true) = false)
    (hCovT : proceduralDeadlineCalendarVerified (addDays inpT.serviceDate 14) true = true) :
    (evalIstinafAdmissibility inpI).status = .viol ∧
    (evalTemyizAdmissibility r inpT).status = .viol := by
  constructor
  · have hRawI := isValidSimpleDate_addDays inpI.serviceDate 14 hValI.2.2.1
    unfold evalIstinafAdmissibility
    simp only [hValI.1, hValI.2.1, hValI.2.2.1, hValI.2.2.2, hOrdI.1, hOrdI.2.1, hOrdI.2.2,
      hNoJoinI, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply and_status_viol_left _ (evalIstinafMonetaryGate_ne_conf inpI)
    have hPrim : dateLe inpI.filingDate
        (computeProceduralDeadline (addDays inpI.serviceDate 14) true) = false := hLateI
    simp [evalDeadlineBoundWith, hClsI, CaseRecessClass.subjectToM104?, hValI.2.2.2, hRawI,
      hPrim, hLatestI, hSuspI, hCovI, Verdict.mkViol]
  · have hRawT := isValidSimpleDate_addDays inpT.serviceDate 14 hValT.2.2.2.1
    unfold evalTemyizAdmissibility
    simp only [hValT.1, hValT.2.1, hValT.2.2.1, hValT.2.2.2.1, hValT.2.2.2.2,
      hOrdT.1, hOrdT.2.1, hOrdT.2.2.1, hOrdT.2.2.2, hNoJoinT,
      Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    apply and_status_viol_left _ (evalTemyizGate_ne_conf r inpT)
    have hPrim : dateLe inpT.filingDate
        (computeProceduralDeadline (addDays inpT.serviceDate 14) true) = false := hLateT
    simp [evalDeadlineBoundWith, hClsT, hValT.2.2.2.2, hRawT, hPrim, hLatestT, hSuspT, hCovT,
      Verdict.mkViol]

/-- 7550 sayili Kanun m. 20 (`Ek m. 1/2`): 4 Haziran 2025 oncesi karar tarihi, 4 Haziran 2025
    ve sonrasi dava acilis tarihi esasina gecer. -/
theorem threshold_regime_shift_june_4_2025_law7550 (thrJ thrF : Option Nat) (suitDate : SimpleDate) :
    thresholdRegimeForDate ⟨2025, 6, 3⟩ = .pre7550_judgmentDate ∧
    thresholdRegimeForDate ⟨2025, 6, 4⟩ = .post7550_filingDate ∧
    selectApplicableThreshold (thresholdRegimeForDate ⟨2025, 6, 3⟩) thrJ thrF = thrJ ∧
    selectApplicableThreshold (thresholdRegimeForDate ⟨2025, 6, 4⟩) thrJ thrF = thrF ∧
    thresholdAnchorDate ⟨2025, 6, 3⟩ suitDate = ⟨2025, 6, 3⟩ ∧
    thresholdAnchorDate ⟨2025, 6, 4⟩ suitDate = suitDate := by
  simp [thresholdRegimeForDate, dateLaw7550Effective, selectApplicableThreshold, thresholdAnchorDate,
    dateLe, toEpochDay, daysBeforeYear, daysBeforeMonth, leapYearsBefore, isLeapYear]

/-- 7550/20 md. parasal sinir etkisi: dogrudan `firstInstanceJudgmentDate` uzerinden bagli
    `thresholdRegimeForDate` 4 Haziran 2025 tarihli kararda dava acilis sinirini (`.sat`),
    3 Haziran 2025 tarihli kararda ise daha yuksek karar tarihi sinirini (`.viol`) uygular. -/
theorem istinaf_7550_filing_date_regime_saves_claim_under_higher_judgment_threshold
    (inp : IstinafAdmissibilityInput) (thrF thrJ : Nat)
    (hNoJoin : inp.isCrossAppealByJoinder = false)
    (hProp : inp.isPropertyDispute = true)
    (hNotMoral : inp.isMoralDamagesClaim = false)
    (hNotExpr : inp.isExpropriationPriceCase = false)
    (hThrF : inp.istinafThresholdAtFiling = some thrF)
    (hThrJ : inp.istinafThresholdAtJudgment = some thrJ)
    (hAboveFiling : effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount > thrF)
    (hLeJudgment : effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount ≤ thrJ) :
    (evalIstinafMonetaryGate { inp with firstInstanceJudgmentDate := ⟨2025, 6, 4⟩ }).status = .sat ∧
    (evalIstinafMonetaryGate { inp with firstInstanceJudgmentDate := ⟨2025, 6, 3⟩ }).status = .viol := by
  have hNotGtJ : ¬ (effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount > thrJ) :=
    Nat.not_lt.mpr hLeJudgment
  have hRegPost : thresholdRegimeForDate ⟨2025, 6, 4⟩ = .post7550_filingDate := by decide
  have hRegPre  : thresholdRegimeForDate ⟨2025, 6, 3⟩ = .pre7550_judgmentDate := by decide
  constructor
  · simp [evalIstinafMonetaryGate, hRegPost, selectApplicableThreshold, hNoJoin, hProp, hNotMoral,
      hNotExpr, hThrF, hAboveFiling, Verdict.mkSat]
  · simp [evalIstinafMonetaryGate, hRegPre, selectApplicableThreshold, hNoJoin, hProp, hNotMoral,
      hNotExpr, hThrJ, hNotGtJ, Verdict.mkViol]

/-- B5 gerileme teoremi: gerekli parasal sinir `none` iken 1 TL tutarindaki malvarligi davasi
    hem istinafta hem temyizde `.undet` doner; ASLA varsayilan 0 siniriyla sahte `.sat` uretmez. -/
theorem missing_threshold_one_try_claim_never_sat :
    let ist : IstinafAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 2, 10⟩,
      serviceDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 10⟩,
      rejectedPortionAmount := 1
    }
    let tem : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 2, 10⟩,
      bamJudgmentDate := ⟨2026, 9, 1⟩,
      serviceDate := ⟨2026, 9, 2⟩,
      filingDate := ⟨2026, 9, 10⟩,
      rejectedPortionAmount := 1
    }
    (evalIstinafAdmissibility ist).status = .undet ∧
    (evalTemyizAdmissibility r_orthodox tem).status = .undet := by
  decide

/-- HMK m. 341/2: manevi tazminat davalarinda parasal kesinlik siniri istinaf yolunu hicbir
    tutar altinda kapatamaz (katilma disi bagimsiz basvuruda). -/
theorem moral_damages_never_barred_by_istinaf_threshold_m341_2
    (inp : IstinafAdmissibilityInput)
    (hNoJoin : inp.isCrossAppealByJoinder = false)
    (hMoral : inp.isMoralDamagesClaim = true) :
    (evalIstinafMonetaryGate inp).status = .sat := by
  simp [evalIstinafMonetaryGate, hNoJoin, hMoral, Verdict.mkSat]

/-- HMK m. 341/3, m. 341/4 ve m. 362/2: kismi davada (`m. 341/3`) alacagin tamami, tam davada
    (`m. 341/4`) ise reddedilen/aleyhe hukmedilen kisim parasal sinira esas alinir. -/
theorem partial_suit_checks_full_claim_amount_m341_3_m341_4_m362_2 (fullAmt rejAmt : Nat) :
    effectiveMonetaryBase true fullAmt rejAmt = fullAmt ∧
    effectiveMonetaryBase false fullAmt rejAmt = rejAmt := by
  simp [effectiveMonetaryBase]

/-- HMK m. 341/2: manevi tazminat olmayan malvarligi davasinda esas tutar uygulanacak istinaf
    parasal sinirini asmiyorsa (`<= thr`) istinaf parasal kapisi `.viol` doner. -/
theorem istinaf_below_or_equal_threshold_barred
    (inp : IstinafAdmissibilityInput) (thr : Nat)
    (hNoJoin : inp.isCrossAppealByJoinder = false)
    (hProp : inp.isPropertyDispute = true)
    (hNotMoral : inp.isMoralDamagesClaim = false)
    (hNotExpr : inp.isExpropriationPriceCase = false)
    (hThr : selectApplicableThreshold (thresholdRegimeForDate inp.firstInstanceJudgmentDate)
      inp.istinafThresholdAtJudgment inp.istinafThresholdAtFiling = some thr)
    (hLe : effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount ≤ thr) :
    (evalIstinafMonetaryGate inp).status = .viol := by
  have hNotGt : ¬ (effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount > thr) :=
    Nat.not_lt.mpr hLe
  simp [evalIstinafMonetaryGate, hNoJoin, hProp, hNotMoral, hNotExpr, hThr, hNotGt, Verdict.mkViol]

/-- HMK m. 348 ve m. 366: parasal sinirin altinda kalan taraf karsi tarafin asil basvurusu
    uzerine katilma yoluyla istinaf/temyiz yoluna basvurabilir (`.sat`); ancak asil basvurudan
    feragat edilir veya esasa girilmeden reddedilirse katilma yoluyla basvuru duser (`.viol`). -/
theorem cross_appeal_by_joinder_m348_m366_opens_and_lapses_with_main_appeal
    (r : CivilProcedureReading) (inpI : IstinafAdmissibilityInput) (inpT : TemyizAdmissibilityInput)
    (hCatT : inpT.category = .ordinaryPropertyOrMerits) :
    (evalIstinafMonetaryGate { inpI with
      isCrossAppealByJoinder := true, opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := false }).status = .sat ∧
    (evalIstinafMonetaryGate { inpI with
      isCrossAppealByJoinder := true, opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := true }).status = .viol ∧
    (evalTemyizSubjectAndMonetaryGate r { inpT with
      isCrossAppealByJoinder := true, opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := false }).status = .sat ∧
    (evalTemyizSubjectAndMonetaryGate r { inpT with
      isCrossAppealByJoinder := true, opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := true }).status = .viol := by
  simp [evalIstinafMonetaryGate, evalTemyizSubjectAndMonetaryGate, hCatT, Verdict.mkSat, Verdict.mkViol]

/-- M1 gerileme teoremi (`HMK m. 347-348, m. 366`): katilma yoluyla istinaf/temyizde 2 haftalik
    sure hukmun tebliginden (`02.03.2026`) degil, karsi tarafin istinaf/temyiz dilekcesinin
    tebliginden (`24.03.2026`) baslar:
    - `26.03.2026` tarihinde yapilan katilma basvurusu hem istinafta hem temyizde `.sat` verir
      (bagimsiz basvuru `16.03.2026` tarihinde doldugundan `.viol` verir).
    - Katilma yolunda karsi dilekce teblig tarihi `none` ise `.undet` doner.
    - Karsi dilekce tebliginden itibaren 2 hafta asilirsa (`08.04.2026`) katilma da `.viol` olur. -/
theorem cross_appeal_joinder_m347_m348_m366_deadline_runs_from_counterparty_petition_service
    (r : CivilProcedureReading) :
    let istJoin : IstinafAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 3, 2⟩,
      serviceDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 26⟩,
      isCrossAppealByJoinder := true,
      counterpartyAppealPetitionServiceDate := some ⟨2026, 3, 24⟩,
      opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := false,
      rejectedPortionAmount := 10000,
      istinafThresholdAtFiling := some 40000
    }
    let istMissingDate : IstinafAdmissibilityInput := {
      istJoin with counterpartyAppealPetitionServiceDate := none
    }
    let istIndependentLate : IstinafAdmissibilityInput := {
      istJoin with isCrossAppealByJoinder := false, rejectedPortionAmount := 100000
    }
    let istJoinLate : IstinafAdmissibilityInput := {
      istJoin with filingDate := ⟨2026, 4, 8⟩
    }
    let temJoin : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 11, 10⟩,
      bamJudgmentDate := ⟨2026, 3, 2⟩,
      serviceDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 26⟩,
      category := .ordinaryPropertyOrMerits,
      isCrossAppealByJoinder := true,
      counterpartyAppealPetitionServiceDate := some ⟨2026, 3, 24⟩,
      opponentMainAppealExists := true,
      mainAppealWithdrawnOrProcedurallyRejected := false,
      rejectedPortionAmount := 100000,
      temyizThresholdAtFiling := some 500000
    }
    let temMissingDate : TemyizAdmissibilityInput := {
      temJoin with counterpartyAppealPetitionServiceDate := none
    }
    let temJoinLate : TemyizAdmissibilityInput := {
      temJoin with filingDate := ⟨2026, 4, 8⟩
    }
    (evalIstinafAdmissibility istJoin).status = .sat ∧
    (evalTemyizAdmissibility r temJoin).status = .sat ∧
    (evalIstinafAdmissibility istMissingDate).status = .undet ∧
    (evalTemyizAdmissibility r temMissingDate).status = .undet ∧
    (evalIstinafAdmissibility istIndependentLate).status = .viol ∧
    (evalIstinafAdmissibility istJoinLate).status = .viol ∧
    (evalTemyizAdmissibility r temJoinLate).status = .viol := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- M2 gerileme teoremi (`HMK m. 103/1-b, c & m. 103/4`): soybagina iliskin nufus kaydi
    duzeltme davasinda (`paternityRelatedCivilRegistryM362_1_d_exempt`) is sinifi
    belirtilmese de adli tatil uzamasi kendiliginden dislanir:
    - `21.07.2026` tebliginde 2 haftalik sure `04.08.2026` tarihinde dolar; `01.09.2026`
      tarihli temyiz `.viol` olur, `04.08.2026` tarihli temyiz `.sat` olur.
    - Ayni tarihlerde adli tatile tabi olagan malvarligi temyizi `07.09.2026` tarihine
      uzadigindan `01.09.2026` tarihinde `.sat` olur. -/
theorem paternity_civil_registry_temyiz_m103_1_b_c_excludes_judicial_recess_by_default
    (r : CivilProcedureReading) :
    let paternityLate : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 1, 10⟩,
      bamJudgmentDate := ⟨2026, 7, 15⟩,
      serviceDate := ⟨2026, 7, 21⟩,
      filingDate := ⟨2026, 9, 1⟩,
      category := .paternityRelatedCivilRegistryM362_1_d_exempt
    }
    let paternityTimely : TemyizAdmissibilityInput := {
      paternityLate with filingDate := ⟨2026, 8, 4⟩
    }
    let ordinaryRecessExtended : TemyizAdmissibilityInput := {
      paternityLate with
        category := .ordinaryPropertyOrMerits,
        recessClass := .notListedInM103,
        rejectedPortionAmount := 600000,
        temyizThresholdAtFiling := some 500000
    }
    (evalTemyizAdmissibility r paternityLate).status = .viol ∧
    (evalTemyizAdmissibility r paternityTimely).status = .sat ∧
    (evalTemyizAdmissibility r ordinaryRecessExtended).status = .sat := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- HMK m. 104 okuma farki ve m. 103 is sinifi: 10.07.2026 tebliginde 7 Eylul'e kadar
    `.sat`; 8 Eylul (HGK sayimi) `.undet`; 9 Eylul `.viol`. Is sinifi bilinmiyorsa uzamasiz son
    gunden sonrasi `.undet`; isci davasinda (m. 103/1-ç) 24 Temmuz'dan sonrasi `.viol`. -/
theorem istinaf_recess_reading_and_case_class_witness :
    let base : IstinafAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 7, 1⟩,
      serviceDate := ⟨2026, 7, 10⟩,
      filingDate := ⟨2026, 9, 7⟩,
      recessClass := .notListedInM103,
      isPropertyDispute := false }
    (evalIstinafAdmissibility base).status = .sat ∧
    (evalIstinafAdmissibility { base with filingDate := ⟨2026, 9, 8⟩ }).status = .undet ∧
    (evalIstinafAdmissibility { base with filingDate := ⟨2026, 9, 9⟩ }).status = .viol ∧
    (evalIstinafAdmissibility { base with recessClass := .unknown }).status = .undet ∧
    (evalIstinafAdmissibility { base with recessClass := .employeeClaim }).status = .viol ∧
    (evalIstinafAdmissibility { base with
      recessClass := .employeeClaim, filingDate := ⟨2026, 7, 24⟩ }).status = .sat := by
  decide

/-- Kamulastirma bedeli davalari (AYM E.2021/34, K.2022/21; E.2025/124, K.2025/203): 15.04.2022
    sonrasi karar istinafta, 20.10.2026 ve sonrasi BAM karari temyizde parasal sinira takilmaz;
    ara donemde temyiz okumaya duyarlidir. -/
theorem expropriation_price_cases_monetary_limits (r : CivilProcedureReading) :
    let ist : IstinafAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2026, 2, 10⟩,
      serviceDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 10⟩,
      isExpropriationPriceCase := true,
      rejectedPortionAmount := 100,
      istinafThresholdAtFiling := some 44000 }
    let tem (bam serv fil : SimpleDate) : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 6, 10⟩,
      bamJudgmentDate := bam,
      serviceDate := serv,
      filingDate := fil,
      isExpropriationPriceCase := true,
      rejectedPortionAmount := 100,
      temyizThresholdAtFiling := some 500000 }
    (evalIstinafAdmissibility ist).status = .sat ∧
    (evalTemyizAdmissibility r (tem ⟨2026, 11, 2⟩ ⟨2026, 11, 3⟩ ⟨2026, 11, 10⟩)).status = .sat ∧
    (evalTemyizAdmissibility r (tem ⟨2026, 9, 2⟩ ⟨2026, 9, 3⟩ ⟨2026, 9, 10⟩)).status = .undet ∧
    (evalTemyizSubjectAndMonetaryGate r
      { tem ⟨2021, 9, 2⟩ ⟨2021, 9, 3⟩ ⟨2021, 9, 10⟩ with
        suitFilingDate := ⟨2020, 1, 10⟩, firstInstanceJudgmentDate := ⟨2021, 1, 10⟩,
        temyizThresholdAtJudgment := some 58800 }).status = .viol := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- HMK m. 362/1-b, c, ch, d, e, f, g: sulh hukuk (istisna disi), yargi cevresi ici gorev/yetki,
    cekismesiz yargi, soybagi disi nufus kaydi duzeltme, hakim engeli nakil, gecici hukuki
    koruma ve `m. 353/1-a` kararlari temyize kapalidir (`.viol`); buna karsilik soybagina iliskin
    nufus kaydi duzeltme davalari (`m. 362/1-d` istisnasi) temyize aciktir (`.sat`). -/
theorem temyiz_categorical_bars_m362_1_b_to_g_and_paternity_exemption
    (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) :
    (inp.category.isCategoricallyBarred = true →
      (evalTemyizSubjectAndMonetaryGate r inp).status = .viol) ∧
    (evalTemyizSubjectAndMonetaryGate r { inp with
      category := .paternityRelatedCivilRegistryM362_1_d_exempt,
      isCrossAppealByJoinder := false }).status = .sat ∧
    (evalTemyizSubjectAndMonetaryGate r { inp with
      category := .civilRegistryNonPaternityM362_1_d }).status = .viol ∧
    (evalTemyizSubjectAndMonetaryGate r { inp with
      category := .peaceCivilCourtNonExemptM362_1_b }).status = .viol ∧
    (evalTemyizSubjectAndMonetaryGate r { inp with
      category := .judgeImpedimentTransferM362_1_e }).status = .viol := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hCat
    cases hc : inp.category <;>
      simp [TemyizCategory.isCategoricallyBarred, hc] at hCat
    all_goals simp [evalTemyizSubjectAndMonetaryGate, hc, Verdict.mkViol]
  · simp [evalTemyizSubjectAndMonetaryGate, Verdict.mkSat]
  · simp [evalTemyizSubjectAndMonetaryGate, Verdict.mkViol]
  · simp [evalTemyizSubjectAndMonetaryGate, Verdict.mkViol]
  · simp [evalTemyizSubjectAndMonetaryGate, Verdict.mkViol]

/-- B1 gerileme teoremi (`7589/25` yururluk `2026-07-31` & `AYM K.2026/48` `2026-05-21`):
    - Mart 2026 BAM karari (`2026-03-02`) `m. 362/3` istisnasindan ASLA yararlanamaz (`.viol`).
    - 21 Mayis 2026 - 30 Temmuz 2026 ara donemindeki (`2026-06-15`) BAM yeni esas karari
      `m. 362/3` yerine `aym_k2026_48_interim_gap` ile `.undet` doner.
    - 31 Temmuz 2026 ve sonrasi (`2026-09-01`) BAM yeni esas karari `m. 362/3` ile temyizi acar (`.sat`). -/
theorem temyiz_m362_3_effective_date_2026_07_31_and_aym_k2026_48_interim_gap (r : CivilProcedureReading) :
    let makeCase (bamD servD filD : SimpleDate) : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 11, 10⟩,
      bamJudgmentDate := bamD,
      serviceDate := servD,
      filingDate := filD,
      category := .ordinaryPropertyOrMerits,
      rejectedPortionAmount := 200000,
      temyizThresholdAtFiling := some 500000,
      istinafThresholdAtFiling := some 40000,
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 200000,
        deltaFromFirstInstance := 100000,
        onlyLitigationCostsOrAttorneyFees := false
      }
    }
    (evalTemyizAdmissibility r (makeCase ⟨2026, 3, 2⟩ ⟨2026, 3, 3⟩ ⟨2026, 3, 10⟩)).status = .viol ∧
    (evalTemyizAdmissibility r (makeCase ⟨2026, 6, 15⟩ ⟨2026, 6, 16⟩ ⟨2026, 6, 22⟩)).status = .undet ∧
    (evalTemyizAdmissibility r (makeCase ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩ ⟨2026, 9, 10⟩)).status = .sat := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- 2026 tarihli 7589/25 md. (`HMK m. 362/3`, yururluk `2026-07-31`): BAM `2026-07-31` veya
    sonrasinda istinafi kabul edip yeni esas karari verdiginde, yeni karardaki tutar istinaf
    sinirinin ustunde, ilk derece karariyla fark istinaf sinirinin ustunde ve karar yalniz
    yargilama giderine iliskin degilse TUM 16 okumada (temyiz sinirina esitlik dahil) temyiz
    yolu acilir (`.sat`). -/
theorem temyiz_m362_3_law7589_opens_post_effective_date_when_strictly_below_temyiz
    (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) (temyizThr istinafThr : Nat)
    (hCat : inp.category = .ordinaryPropertyOrMerits)
    (hNoJoin : inp.isCrossAppealByJoinder = false)
    (hNotExpr : inp.isExpropriationPriceCase = false)
    (hVal : isValidSimpleDate inp.suitFilingDate = true ∧
            isValidSimpleDate inp.firstInstanceJudgmentDate = true ∧
            isValidSimpleDate inp.bamJudgmentDate = true)
    (hPost : dateLe law7589M25EffectiveDate inp.bamJudgmentDate = true)
    (hTThr : selectApplicableThreshold (thresholdRegimeForDate inp.bamJudgmentDate)
      inp.temyizThresholdAtJudgment inp.temyizThresholdAtFiling = some temyizThr)
    (hIThr : selectApplicableThreshold (thresholdRegimeForDate inp.bamJudgmentDate)
      inp.istinafThresholdAtJudgment inp.istinafThresholdAtFiling = some istinafThr)
    (hNew : inp.bamNewMerits.bamAcceptedAndRenderedNewMerits = true)
    (hAboveIst : inp.bamNewMerits.newJudgmentDisputedAmount > istinafThr)
    (hDelta : inp.bamNewMerits.deltaFromFirstInstance > istinafThr)
    (hNotCosts : inp.bamNewMerits.onlyLitigationCostsOrAttorneyFees = false) :
    (evalTemyizSubjectAndMonetaryGate r inp).status = .sat := by
  have hReg : m362_3RegimeForBamDate inp.bamJudgmentDate = .postLaw7589M25Effective := by
    simp [m362_3RegimeForBamDate, hPost]
  have hNotLeD : ¬ (inp.bamNewMerits.deltaFromFirstInstance ≤ istinafThr) := Nat.not_le.mpr hDelta
  have hQ : qualifiesUnderM362_3 r istinafThr temyizThr inp.bamNewMerits = true := by
    unfold qualifiesUnderM362_3 m362_3GeneralOpeningMet m362_3BarredByClauseA m362_3BarredByClauseB
    simp [hNew, hAboveIst, hNotLeD, hNotCosts]
  unfold evalTemyizSubjectAndMonetaryGate
  simp only [hCat, hNoJoin, hVal.1, hVal.2.1, hVal.2.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hTThr, hNotExpr, Bool.false_and]
  split
  · simp [Verdict.mkSat]
  · simp [hNew, hReg, hIThr, hQ, Verdict.mkSat]

/-- 7589/25 md. (`HMK m. 362/3`): yeni karardaki tutar temyiz sinirinin kesin altindayken
    (`< temyizThr`), BAM karari ile ilk derece karari arasindaki fark istinaf sinirini asmiyorsa
    (`<= istinafThr`) veya yeni karar yalniz yargilama giderine iliskinse ve genel temyiz siniri
    asilmiyorsa (`<= temyizThr`), TUM 16 okumada `(a)` veya `(b)` bendi temyizi kapatir (`.viol`). -/
theorem temyiz_m362_3_law7589_blocked_when_delta_le_or_costs_only
    (r : CivilProcedureReading) (inp : TemyizAdmissibilityInput) (temyizThr istinafThr : Nat)
    (hCat : inp.category = .ordinaryPropertyOrMerits)
    (hNoJoin : inp.isCrossAppealByJoinder = false)
    (hNotExpr : inp.isExpropriationPriceCase = false)
    (hVal : isValidSimpleDate inp.suitFilingDate = true ∧
            isValidSimpleDate inp.firstInstanceJudgmentDate = true ∧
            isValidSimpleDate inp.bamJudgmentDate = true)
    (hPost : dateLe law7589M25EffectiveDate inp.bamJudgmentDate = true)
    (hTThr : selectApplicableThreshold (thresholdRegimeForDate inp.bamJudgmentDate)
      inp.temyizThresholdAtJudgment inp.temyizThresholdAtFiling = some temyizThr)
    (hIThr : selectApplicableThreshold (thresholdRegimeForDate inp.bamJudgmentDate)
      inp.istinafThresholdAtJudgment inp.istinafThresholdAtFiling = some istinafThr)
    (hBelowTemyiz : effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount ≤ temyizThr)
    (hUnderTem : inp.bamNewMerits.newJudgmentDisputedAmount < temyizThr)
    (hBar : inp.bamNewMerits.deltaFromFirstInstance ≤ istinafThr ∨
            inp.bamNewMerits.onlyLitigationCostsOrAttorneyFees = true) :
    (evalTemyizSubjectAndMonetaryGate r inp).status = .viol := by
  have hNotGt : ¬ (effectiveMonetaryBase inp.isPartialSuit inp.fullClaimAmount inp.rejectedPortionAmount > temyizThr) :=
    Nat.not_lt.mpr hBelowTemyiz
  have hLeTem : inp.bamNewMerits.newJudgmentDisputedAmount ≤ temyizThr := Nat.le_of_lt hUnderTem
  have hUnder : m362_3UnderTemyizForClosingClauses r temyizThr inp.bamNewMerits = true := by
    unfold m362_3UnderTemyizForClosingClauses
    cases r.m362_3IncludesEqualToTemyizThreshold <;> simp [hUnderTem, hLeTem]
  have hReg : m362_3RegimeForBamDate inp.bamJudgmentDate = .postLaw7589M25Effective := by
    simp [m362_3RegimeForBamDate, hPost]
  have hQ : qualifiesUnderM362_3 r istinafThr temyizThr inp.bamNewMerits = false := by
    unfold qualifiesUnderM362_3 m362_3BarredByClauseA m362_3BarredByClauseB
    rcases hBar with hDelta | hCosts
    · simp [hUnder, hDelta]
    · simp [hUnder, hCosts]
  unfold evalTemyizSubjectAndMonetaryGate
  simp only [hCat, hNoJoin, hVal.1, hVal.2.1, hVal.2.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hTThr, hNotGt, hNotExpr, Bool.false_and]
  split
  · simp [Verdict.mkViol]
  · simp only [hReg, hIThr, hQ, Bool.false_eq_true, ↓reduceIte]
    split
    · simp [Verdict.mkViol]
    · split
      · simp [Verdict.mkViol]
      · simp [Verdict.mkViol]

/-- M3 gerileme teoremi (`HMK m. 362/1-a` "bu tutar dahil" `<=` vs `7589/25` `m. 362/3` ilk cumle
    genel acilma ve `(a)`/`(b)` kapatma bentlerindeki "temyiz sinirinin altinda kalan" kaydi):
    - `m. 362/1-a` kapsaminda `tutar == temyizSiniri` (500.000 TL) yeni esas karari yoksa kesindir (`.viol`).
    - `m. 362/3` ilk cumlesi (genel acilma) tam esitlikte (`500.000 TL > 40.000 TL`) ve fark istinaf
      sinirini astiginda (`100.000 TL`) her iki okumada da temyizi acar (`.sat`).
    - `(a)` bendi (kararlar arasi fark `1 TL <= 40.000 TL`) ve `(b)` bendi (yalniz yargilama gideri)
      icin "temyiz sinirinin altinda kalan" kaydi tam esitlikte (`500.000 TL == 500.000 TL`)
      lafzi okumada (`m362_3IncludesEqualToTemyizThreshold = false`) kapatma bendini devreye sokmaz
      (`.sat`), amacsal okumada (`m362_3IncludesEqualToTemyizThreshold = true`) ise kapatir (`.viol`). -/
theorem temyiz_m362_1_a_vs_m362_3_exact_equality_boundary :
    let noNewMerits : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 11, 10⟩,
      bamJudgmentDate := ⟨2026, 9, 1⟩,
      serviceDate := ⟨2026, 9, 2⟩,
      filingDate := ⟨2026, 9, 10⟩,
      rejectedPortionAmount := 500000,
      temyizThresholdAtFiling := some 500000,
      istinafThresholdAtFiling := some 40000
    }
    let atEqualLargeDelta : TemyizAdmissibilityInput := {
      noNewMerits with
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 500000,
        deltaFromFirstInstance := 100000,
        onlyLitigationCostsOrAttorneyFees := false
      }
    }
    let atEqualOneTryDelta : TemyizAdmissibilityInput := {
      noNewMerits with
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 500000,
        deltaFromFirstInstance := 1,
        onlyLitigationCostsOrAttorneyFees := false
      }
    }
    let atEqualCostsOnly : TemyizAdmissibilityInput := {
      noNewMerits with
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 500000,
        deltaFromFirstInstance := 100000,
        onlyLitigationCostsOrAttorneyFees := true
      }
    }
    let rLit  : CivilProcedureReading := { r_orthodox with m362_3IncludesEqualToTemyizThreshold := false }
    let rPurp : CivilProcedureReading := { r_orthodox with m362_3IncludesEqualToTemyizThreshold := true }
    (evalTemyizAdmissibility rLit noNewMerits).status = .viol ∧
    (evalTemyizAdmissibility rPurp noNewMerits).status = .viol ∧
    (evalTemyizAdmissibility rLit atEqualLargeDelta).status = .sat ∧
    (evalTemyizAdmissibility rPurp atEqualLargeDelta).status = .sat ∧
    (evalTemyizAdmissibility rLit atEqualOneTryDelta).status = .sat ∧
    (evalTemyizAdmissibility rPurp atEqualOneTryDelta).status = .viol ∧
    (evalTemyizAdmissibility rLit atEqualCostsOnly).status = .sat ∧
    (evalTemyizAdmissibility rPurp atEqualCostsOnly).status = .viol := by
  decide

/-- Aleyhe bozma yasagi (`PremiseKind.institutional`): yalniz tek taraf kanun yoluna basvurmus,
    karsi basvuru yok ve kamu duzeni soz konusu degilse (`.no`), tek basvuranin esas hukmunun
    aleyhine agirlastirilmasi TUM 16 okumada `.viol` uretir. -/
theorem reformatio_in_peius_viol_for_sole_appellant_no_public_order
    (r : CivilProcedureReading) (inp : ReformatioInPeiusInput)
    (hSole : inp.onlyOnePartyAppealed = true)
    (hNoCross : inp.crossAppeal = false)
    (hNoPub : inp.publicOrderImplicated = .no)
    (hWorse : inp.worsensSoleAppellantJudgment = true)
    (hCore : inp.ancillaryCostsOnly = false) :
    (evalReformatioInPeius r inp).status = .viol := by
  simp [evalReformatioInPeius, hSole, hNoCross, hNoPub, hWorse, hCore, Verdict.mkViol]

/-- Kamu duzeni (`publicOrderImplicated = .yes`) aleyhe bozma yasagini yener (`.sat`). -/
theorem reformatio_in_peius_defeated_by_public_order
    (r : CivilProcedureReading) (inp : ReformatioInPeiusInput)
    (hPub : inp.publicOrderImplicated = .yes) :
    (evalReformatioInPeius r inp).status = .sat := by
  unfold evalReformatioInPeius
  split
  · simp [Verdict.mkSat]
  · split
    · simp [Verdict.mkSat]
    · split
      · simp [Verdict.mkSat]
      · simp [hPub, Verdict.mkSat]

/-- Her iki tarafin da kanun yoluna basvurmasi (`crossAppeal = true` veya `onlyOnePartyAppealed = false`)
    aleyhe bozma yasagini yener (`.sat`). -/
theorem reformatio_in_peius_defeated_by_cross_appeal
    (r : CivilProcedureReading) (inp : ReformatioInPeiusInput)
    (hBoth : inp.crossAppeal = true ∨ inp.onlyOnePartyAppealed = false) :
    (evalReformatioInPeius r inp).status = .sat := by
  unfold evalReformatioInPeius
  split
  · simp [Verdict.mkSat]
  · rcases hBoth with hc | ho
    · simp [hc, Verdict.mkSat]
    · simp [ho, Verdict.mkSat]

/-- Kamu duzeni olgusu `.unknown` kaldiginda tek basvuran aleyhine esas agirlastirmasi
    sahte `.sat` veya sahte `.viol` uretmez, TUM 16 okumada `.undet` kalir. -/
theorem reformatio_in_peius_unknown_public_order_preserves_undet
    (r : CivilProcedureReading) (inp : ReformatioInPeiusInput)
    (hSole : inp.onlyOnePartyAppealed = true)
    (hNoCross : inp.crossAppeal = false)
    (hUnk : inp.publicOrderImplicated = .unknown)
    (hWorse : inp.worsensSoleAppellantJudgment = true)
    (hCore : inp.ancillaryCostsOnly = false) :
    (evalReformatioInPeius r inp).status = .undet := by
  simp [evalReformatioInPeius, hSole, hNoCross, hUnk, hWorse, hCore, Verdict.mkUndet]

/-! ### 9. Resmi teoremler - Grup D: Ihtiyati tedbir (`6100 HMK m. 341/1-b, 389, 390, 391, 394, 397`;
    `6325 HUAK m. 18/A-16`) -/

/-- Varsayilan bos ihtiyati tedbir girdisi her iki kosul `.unknown` oldugundan `.undet` uretir. -/
theorem interim_grant_defaults_preserve_undet :
    (evalInterimInjunctionGrant {}).status = .undet := by
  decide

/-- HMK m. 389/1 ve m. 390/3: ihtiyati tedbir yalnizca hem yaklasik ispat hem tehlike kosulu
    birlikte `.yes` oldugunda `.sat` verir. -/
theorem interim_grant_requires_both_approx_proof_and_danger (inp : InterimInjunctionGrantInput) :
    (evalInterimInjunctionGrant inp).status = .sat ↔
      inp.approxProofOfMerits = .yes ∧ inp.dangerOfHarmOrImpossibility = .yes := by
  unfold evalInterimInjunctionGrant
  cases inp.approxProofOfMerits <;> cases inp.dangerOfHarmOrImpossibility <;>
    simp [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- Yaklasik ispat veya tehlike kosulundan herhangi biri `.unknown` ise ihtiyati tedbir asla `.sat` olamaz. -/
theorem interim_grant_unknown_prong_never_sat (inp : InterimInjunctionGrantInput)
    (hUnk : inp.approxProofOfMerits = .unknown ∨ inp.dangerOfHarmOrImpossibility = .unknown) :
    (evalInterimInjunctionGrant inp).status ≠ .sat := by
  intro hSat
  have ⟨h1, h2⟩ := (interim_grant_requires_both_approx_proof_and_danger inp).mp hSat
  rcases hUnk with hu | hu <;> simp_all

/-- Yaklasik ispat veya tehlike kosulundan biri `.no` ise ihtiyati tedbir istemi `.viol` olur. -/
theorem interim_grant_negative_prong_is_viol (inp : InterimInjunctionGrantInput)
    (hNo : inp.approxProofOfMerits = .no ∨ inp.dangerOfHarmOrImpossibility = .no) :
    (evalInterimInjunctionGrant inp).status = .viol := by
  unfold evalInterimInjunctionGrant
  rcases hNo with h1 | h2
  · cases inp.dangerOfHarmOrImpossibility <;>
      simp [h1, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases inp.approxProofOfMerits <;>
      simp [h2, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- B2 gerileme teoremi (`6325 HUAK m. 18/A-16` + `HMK m. 397/1`):
    `2026-03-02` uygulama talebinden sonra `2026-03-03..2026-03-16` arasi zorunlu arabuluculuk
    2 haftalik sureyi durdurur; `2026-03-17` tarihinde acilan esas dava ve ibraz edilen evrak
    (memur belgesi `.yes`) SURESINDEDIR (`.measureRemainsActive`, `.sat`), kendiliginden kalkmaz! -/
theorem m397_huak_m18A_16_mediation_suspension_keeps_measure_active :
    let inp : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 20⟩,
      mediationStartDate := some ⟨2026, 3, 3⟩,
      mediationFinalMinutesDate := some ⟨2026, 3, 16⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 17⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 3, 17⟩,
      receiptObtainedFromOfficer := .yes
    }
    (evalM397ComplementaryAction inp).status = .measureRemainsActive ∧
    (evalM397ComplementaryAction inp).verdict.status = .sat := by
  decide

/-- B2-R gerileme teoremi (`6325 HUAK m. 18/A-16` + `HMK m. 93` + `HMK m. 397/1`):
    Tatil nedeniyle uzayan son gunde baslayan arabuluculukta kalan sure / durma ham son gun
    (`01.05.2026` 1 Mayis resmi tatili) yerine tatil sonrasi uzayan son gun (`04.05.2026`)
    uzerinden hesaplanir:
    - `17.04.2026` uygulama talebi -> `04.05.2026` arabuluculuk basvurusu -> `05.05.2026` son tutanak
      -> `05.05.2026` dava + evrak ibrazi + memur belgesi `.measureRemainsActive` (`.sat`) olur!
    - Ayni arabuluculukta `06.05.2026` tarihine sarkan dava `.automaticallyLapsed` (`.viol`) olur.
    - Son tutanak hafta sonuna rastlarsa (`09.05.2026` Cumartesi), takip eden ilk is gununde
      (`11.05.2026` Pazartesi) yapilan tamamlayici islem `.measureRemainsActive` (`.sat`) olur. -/
theorem m397_huak_m18A_16_mediation_during_holiday_extended_last_day_keeps_measure_active :
    let timelyOnFinalMinutes : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 4, 17⟩,
      evalDate := ⟨2026, 5, 5⟩,
      mediationStartDate := some ⟨2026, 5, 4⟩,
      mediationFinalMinutesDate := some ⟨2026, 5, 5⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 5, 5⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 5, 5⟩,
      receiptObtainedFromOfficer := .yes
    }
    let lateNextDay : PreSuitMeasureComplementaryInput := {
      timelyOnFinalMinutes with
        evalDate := ⟨2026, 5, 6⟩,
        mainLawsuitFilingDate := some ⟨2026, 5, 6⟩,
        proofSubmissionDate := some ⟨2026, 5, 6⟩
    }
    let weekendMinutesMondayFiling : PreSuitMeasureComplementaryInput := {
      timelyOnFinalMinutes with
        evalDate := ⟨2026, 5, 11⟩,
        mediationFinalMinutesDate := some ⟨2026, 5, 9⟩,
        mainLawsuitFilingDate := some ⟨2026, 5, 11⟩,
        proofSubmissionDate := some ⟨2026, 5, 11⟩
    }
    (evalM397ComplementaryAction timelyOnFinalMinutes).status = .measureRemainsActive ∧
    (evalM397ComplementaryAction timelyOnFinalMinutes).verdict.status = .sat ∧
    (evalM397ComplementaryAction lateNextDay).status = .automaticallyLapsed ∧
    (evalM397ComplementaryAction lateNextDay).verdict.status = .viol ∧
    (evalM397ComplementaryAction weekendMinutesMondayFiling).status = .measureRemainsActive ∧
    (evalM397ComplementaryAction weekendMinutesMondayFiling).verdict.status = .sat := by
  decide

/-- M7 gerileme teoremi (`HMK m. 397/1`): `mainLawsuitFiled = false` iken dahi verilen tum
    `Option SimpleDate` alanlarinin takvim gecerliligi (`2026-02-30` gibi) ve celiskili islem
    bilgileri (`mainLawsuitFiled = false` iken `proofSubmittedToExecutingOfficer = true`,
    `mainLawsuitFilingDate = some ...`, veya `proofSubmittedToExecutingOfficer = false` iken
    `receiptObtainedFromOfficer = .yes`) kesin `.automaticallyLapsed` sonucundan ONCE reddedilerek
    `.undeterminedDatesOrCalendar` (`.undet`) uretir. -/
theorem m397_missing_action_branch_validates_optional_dates_and_contradictory_flags :
    let invalidProofDate : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false,
      proofSubmissionDate := some ⟨2026, 2, 30⟩
    }
    let invalidSuitDate : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := false,
      mainLawsuitFilingDate := some ⟨2026, 2, 30⟩,
      proofSubmittedToExecutingOfficer := false
    }
    let proofWithoutSuit : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := true
    }
    let suitDateWhenNotFiled : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := false,
      mainLawsuitFilingDate := some ⟨2026, 3, 10⟩,
      proofSubmittedToExecutingOfficer := false
    }
    let receiptWithoutProof : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 10⟩,
      proofSubmittedToExecutingOfficer := false,
      receiptObtainedFromOfficer := .yes
    }
    (evalM397ComplementaryAction invalidProofDate).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction invalidProofDate).verdict.status = .undet ∧
    (evalM397ComplementaryAction invalidSuitDate).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction invalidSuitDate).verdict.status = .undet ∧
    (evalM397ComplementaryAction proofWithoutSuit).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction proofWithoutSuit).verdict.status = .undet ∧
    (evalM397ComplementaryAction suitDateWhenNotFiled).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction suitDateWhenNotFiled).verdict.status = .undet ∧
    (evalM397ComplementaryAction receiptWithoutProof).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction receiptWithoutProof).verdict.status = .undet := by
  decide

/-- M13 gerileme teoremi (`HMK m. 397/1`):
    - `evalDate` henuz 2 haftalik pencere icindeyken dava acilmamissa tedbir dusmus sayilmaz;
      `.pendingWithinComplementaryWindow` (`.undet`) doner.
    - 2036 yili (2020-2035 dini tatil takvimi disi) veya gecersiz tarih (`0000-01-01`) asla
      sahte `.automaticallyLapsed` uretmez, `.undeterminedDatesOrCalendar` (`.undet`) doner.
    - Memurdan belge/makbuz alindigi belirsizken (`.unknown`) sahte `.sat` uretilmez (`.undet`). -/
theorem m397_pending_window_out_of_calendar_and_unknown_receipt_never_spurious :
    let pending : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 10⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false
    }
    let year2036 : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2036, 3, 2⟩,
      evalDate := ⟨2036, 3, 25⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false
    }
    let badDate : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨0, 1, 1⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false
    }
    let unknownReceipt : PreSuitMeasureComplementaryInput := {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 20⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 10⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 3, 10⟩,
      receiptObtainedFromOfficer := .unknown
    }
    (evalM397ComplementaryAction pending).status = .pendingWithinComplementaryWindow ∧
    (evalM397ComplementaryAction pending).verdict.status = .undet ∧
    (evalM397ComplementaryAction year2036).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction year2036).verdict.status = .undet ∧
    (evalM397ComplementaryAction badDate).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction badDate).verdict.status = .undet ∧
    (evalM397ComplementaryAction unknownReceipt).verdict.status = .undet := by
  decide

/-- HMK m. 397/1: dogrulanmis 2020-2035 takvimi icinde 2 haftalik sure dolduktan sonra tutarli
    girdide esas dava acilmamis veya evrak memura ibraz edilmemisse tedbir kendiliginden kalkar
    (`.automaticallyLapsed`, `.viol`). -/
theorem m397_pre_suit_expired_window_missing_act_automatically_lapses
    (inp : PreSuitMeasureComplementaryInput)
    (hPre : inp.isPreSuitMeasure = true)
    (hValExec : isValidSimpleDate inp.executionRequestDate = true)
    (hValEval : isValidSimpleDate inp.evalDate = true)
    (hOrd : dateLe inp.executionRequestDate inp.evalDate = true)
    (hCons : m397OptionalFieldsConsistent inp = true)
    (hNoMed : inp.mediationStartDate = none ∧ inp.mediationFinalMinutesDate = none)
    (hMissing : inp.mainLawsuitFiled = false ∨ inp.proofSubmittedToExecutingOfficer = false)
    (hPast : dateLe inp.evalDate (m397ComplementaryDeadline inp.executionRequestDate 0) = false)
    (hEve : dateLe inp.evalDate
      (latestReadingBusinessDay (addDays inp.executionRequestDate 14)) = false)
    (hCov : proceduralDeadlineCalendarVerified (addDays inp.executionRequestDate 14) false = true) :
    (evalM397ComplementaryAction inp).status = .automaticallyLapsed ∧
    (evalM397ComplementaryAction inp).verdict.status = .viol := by
  have hPast' : dateLe inp.evalDate (nextBusinessDay (addDays inp.executionRequestDate 14)) = false := by
    simpa [m397ComplementaryDeadline, computeProceduralDeadline, applyRecessExtension] using hPast
  have hNotBoth : (inp.mainLawsuitFiled && inp.proofSubmittedToExecutingOfficer) = false := by
    rcases hMissing with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold evalM397ComplementaryAction
  simp only [hPre, hValExec, hValEval, hOrd, hCons, hNoMed.1, hNoMed.2,
    computeM397MediationSuspension, hNotBoth, hPast', hEve, hCov, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [Verdict.mkViol]

/-- HMK m. 397/1: 2 haftalik sure icinde (tatil uzamasi dahil) hem esas dava acilmis, hem evrak
    memura ibraz edilmis, hem de memurdan belge/makbuz alinmissa (`.yes`) tedbir yururlukte kalir. -/
theorem m397_pre_suit_timely_action_with_receipt_remains_active
    (inp : PreSuitMeasureComplementaryInput) (suitDate proofDate : SimpleDate)
    (hPre : inp.isPreSuitMeasure = true)
    (hValExec : isValidSimpleDate inp.executionRequestDate = true)
    (hValEval : isValidSimpleDate inp.evalDate = true)
    (hOrdEval : dateLe inp.executionRequestDate inp.evalDate = true)
    (hNoMed : inp.mediationStartDate = none ∧ inp.mediationFinalMinutesDate = none)
    (hSuit : inp.mainLawsuitFiled = true)
    (hProof : inp.proofSubmittedToExecutingOfficer = true)
    (hSuitD : inp.mainLawsuitFilingDate = some suitDate)
    (hProofD : inp.proofSubmissionDate = some proofDate)
    (hValSP : isValidSimpleDate suitDate = true ∧ isValidSimpleDate proofDate = true)
    (hOrd : dateLe inp.executionRequestDate suitDate = true ∧
            dateLe suitDate proofDate = true ∧
            dateLe proofDate inp.evalDate = true)
    (hOrdEP : dateLe inp.executionRequestDate proofDate = true)
    (hOrdSE : dateLe suitDate inp.evalDate = true)
    (hTimelyS : dateLe suitDate (m397ComplementaryDeadline inp.executionRequestDate 0) = true)
    (hTimelyP : dateLe proofDate (m397ComplementaryDeadline inp.executionRequestDate 0) = true)
    (hRec : inp.receiptObtainedFromOfficer = .yes) :
    (evalM397ComplementaryAction inp).status = .measureRemainsActive ∧
    (evalM397ComplementaryAction inp).verdict.status = .sat := by
  have hS' : dateLe suitDate (nextBusinessDay (addDays inp.executionRequestDate 14)) = true := by
    simpa [m397ComplementaryDeadline, computeProceduralDeadline, applyRecessExtension] using hTimelyS
  have hP' : dateLe proofDate (nextBusinessDay (addDays inp.executionRequestDate 14)) = true := by
    simpa [m397ComplementaryDeadline, computeProceduralDeadline, applyRecessExtension] using hTimelyP
  have hCons : m397OptionalFieldsConsistent inp = true := by
    simp [m397OptionalFieldsConsistent, hSuit, hProof, hSuitD, hProofD,
      hValSP.1, hValSP.2, hOrd.1, hOrd.2.1, hOrd.2.2, hOrdEP, hOrdSE]
  simp [evalM397ComplementaryAction, computeM397MediationSuspension, hPre, hValExec, hValEval,
    hOrdEval, hCons, hNoMed.1, hNoMed.2, hSuit, hProof, hSuitD, hProofD, hS', hP', hRec,
    Verdict.mkSat]

/-- M14 teoremi (`HMK m. 341/1-b`, `m. 391/3`, `m. 394/1-5`, `m. 362/1-f`):
    - Dinlenmeden verilen tedbirde dogrudan istinaf kapali (`.viol`), once `m. 394` itiraz aciktir (`.sat`).
    - Ret, dinlenerek kabul ve itiraz uzerine verilen kararlarda istinaf aciktir (`.sat`).
    - Temyiz yolu tum konumlarda kesin olarak kapalidir (`.viol`). -/
theorem interim_measure_appeal_postures_m341_1_b_m391_3_m394_m362_1_f (p : InjunctionDecisionPosture) :
    (evalInterimMeasureAppeal .denied .istinafM341_1_b).status = .sat ∧
    (evalInterimMeasureAppeal .grantedInterPartes .istinafM341_1_b).status = .sat ∧
    (evalInterimMeasureAppeal .grantedExParteBeforeObjection .objectionM394).status = .sat ∧
    (evalInterimMeasureAppeal .grantedExParteBeforeObjection .istinafM341_1_b).status = .viol ∧
    (evalInterimMeasureAppeal .rulingOnExParteObjection .istinafM341_1_b).status = .sat ∧
    (evalInterimMeasureAppeal p .temyizM362_1_f).status = .viol := by
  cases p <;> decide

/-- M5 gerileme teoremi (`HMK m. 394/1-3`):
    - Yuz yuze (`grantedInterPartes`) verilen tedbirde karsi taraf (`opposingParty`) `m. 394`
      itirazi yapamaz (`.viol`), ancak tedbirin uygulanmasi sebebiyle menfaati acikca ihlal
      edilen ucuncu kisi (`thirdPartyWithDirectInterestViolation`) `HMK m. 394/3` uyarinca
      itiraz edebilir (`.sat`).
    - `evalInterimMeasureObjectionM394` ucuncu kisi itirazinda 1 haftalik (adli tatile tabi
      olmayan) sureyi ve menfaatin acikca ihlali kosulunu (`.yes -> .sat`, `.no -> .viol`,
      `.unknown -> .undet`) birlikte denetler. -/
theorem interim_measure_third_party_objection_m394_3_open_even_on_inter_partes_grant :
    let thirdPartyBase : InterimMeasureObjectionM394Input := {
      posture := .grantedInterPartes,
      challengerKind := .thirdPartyWithDirectInterestViolation,
      triggerDate := ⟨2026, 3, 2⟩,
      objectionDate := ⟨2026, 3, 9⟩,
      directInterestViolation := .yes
    }
    let thirdPartyNoViolation : InterimMeasureObjectionM394Input := {
      thirdPartyBase with directInterestViolation := .no
    }
    let thirdPartyUnknownViolation : InterimMeasureObjectionM394Input := {
      thirdPartyBase with directInterestViolation := .unknown
    }
    let thirdPartyLate : InterimMeasureObjectionM394Input := {
      thirdPartyBase with objectionDate := ⟨2026, 3, 10⟩
    }
    let opposingInterPartes : InterimMeasureObjectionM394Input := {
      thirdPartyBase with challengerKind := .opposingParty
    }
    (evalInterimMeasureAppeal .grantedInterPartes .objectionM394 .opposingParty).status = .viol ∧
    (evalInterimMeasureAppeal .grantedInterPartes .objectionM394 .thirdPartyWithDirectInterestViolation).status = .sat ∧
    (evalInterimMeasureAppeal .grantedExParteBeforeObjection .objectionM394 .thirdPartyWithDirectInterestViolation).status = .sat ∧
    (evalInterimMeasureAppeal .denied .objectionM394 .thirdPartyWithDirectInterestViolation).status = .viol ∧
    (evalInterimMeasureObjectionM394 thirdPartyBase).status = .sat ∧
    (evalInterimMeasureObjectionM394 thirdPartyNoViolation).status = .viol ∧
    (evalInterimMeasureObjectionM394 thirdPartyUnknownViolation).status = .undet ∧
    (evalInterimMeasureObjectionM394 thirdPartyLate).status = .viol ∧
    (evalInterimMeasureObjectionM394 opposingInterPartes).status = .viol := by
  decide

/-! ### 10. Resmi teoremler - Grup E: Hakem karari iptali (`6100 HMK m. 439` vs `4686 MTK m. 15`) -/

/-- B3 gerileme teoremi (`HMK m. 439/4`): ic tahkimde salt teminat gosterilmesi mahkeme karari
    olmadan icrayi ASLA durdurmaz (`enforcementStayed = false`). -/
theorem domestic_security_alone_never_stays_without_court_order
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hDom : inp.regime = .domesticHmkM439)
    (hNoOrder : inp.courtOrderedStay = false) :
    (evalArbitrationAnnulment r { inp with sufficientSecurityPosted := .yes }).enforcementStayed = .no := by
  simp [evalArbitrationAnnulment, ArbitrationRegime.autoStaysEnforcement, hDom, hNoOrder]

/-- Ic tahkim (`HMK m. 439/4`) ile milletlerarasi tahkim (`MTK m. 15/A`) icra durma farki:
    - MTK'da suresinde ve feragatsiz iptal davasi icrayi kendiliginden durdurur
      (`autoStaysEnforcement = true`, `enforcementStayed = .yes`).
    - HMK ic tahkimde kendiliginden durdurmaz; `enforcementStayed = .yes` YALNIZCA taraf talebi
      + yeterli teminat (`.yes`) + mahkeme karari birlikte gerceklestiginde olusur. -/
theorem arbitration_regime_enforcement_stay_contrast
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hNoWaiver : inp.waiverScope = .none)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (arbitrationFinalDeadline .internationalMtkM15 inp.notifyDate) = true) :
    (evalArbitrationAnnulment r { inp with regime := .internationalMtkM15 }).autoStaysEnforcement = true ∧
    (evalArbitrationAnnulment r { inp with regime := .internationalMtkM15 }).enforcementStayed = .yes ∧
    (evalArbitrationAnnulment r { inp with regime := .domesticHmkM439 }).autoStaysEnforcement = false ∧
    ((evalArbitrationAnnulment r { inp with regime := .domesticHmkM439 }).enforcementStayed = .yes ↔
      inp.stayRequestedByParty = true ∧ inp.sufficientSecurityPosted = .yes ∧ inp.courtOrderedStay = true) := by
  have hOrd' := hOrd
  unfold isValidOrderedDates at hOrd'
  simp only [Bool.and_eq_true] at hOrd'
  have hRaw := isValidSimpleDate_arbitrationRawDeadline .internationalMtkM15 inp.notifyDate hOrd'.1.1
  have hTimely' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline .internationalMtkM15 inp.notifyDate) false) = true := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hTimely
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalArbitrationAnnulment, ArbitrationRegime.autoStaysEnforcement]
  · have h1 : ((WaiverValidityStatus.notApplicableOrInvalid == .validFullWaiver) = false) := by decide
    have h2 : ((WaiverValidityStatus.notApplicableOrInvalid == .undeterminedForm) = false) := by decide
    simp [evalArbitrationAnnulment, evalDeadlineBound, evalDeadlineBoundWith,
      evalAnnulmentWaiverStatus, ArbitrationRegime.autoStaysEnforcement, hNoWaiver, hOrd,
      hOrd'.1.2, hRaw, hTimely', h1, h2, Verdict.mkSat]
  · simp [evalArbitrationAnnulment, ArbitrationRegime.autoStaysEnforcement]
  · cases hReq : inp.stayRequestedByParty <;> cases hSec : inp.sufficientSecurityPosted <;>
      cases hOrdC : inp.courtOrderedStay <;>
      simp [evalArbitrationAnnulment, ArbitrationRegime.autoStaysEnforcement, *]

/-- MTK m. 15/A: gecerli tam feragat veya 30 gunun asilmasi halinde dinlenebilir iptal davasi
    bulunmadigindan icra durmus sayilmaz; feragat sekli belirsizse `.unknown`. -/
theorem mtk_no_automatic_stay_without_admissible_action :
    let base : ArbitrationAnnulmentInput := {
      regime := .internationalMtkM15,
      notifyDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 10⟩,
      waivingPartiesDomicileOutsideTurkey := true }
    (evalArbitrationAnnulment r_orthodox base).enforcementStayed = .yes ∧
    (evalArbitrationAnnulment r_orthodox { base with
      waiverScope := .full, waiverInArbitrationAgreementOrPostWritten := .yes }).enforcementStayed = .no ∧
    (evalArbitrationAnnulment r_orthodox { base with filingDate := ⟨2026, 5, 4⟩ }).enforcementStayed = .no ∧
    (evalArbitrationAnnulment r_orthodox { base with waiverScope := .full }).enforcementStayed =
      .unknown := by
  decide

/-- 6100 HMK m. 439 (`PremiseKind.institutional`): ic tahkimde iptal davasindan onceden feragat
    kapsam, yerlesim yeri ve yazili sekilden bagimsiz olarak hicbir kosulda gecerli degildir. -/
theorem domestic_hmk_m439_pre_waiver_never_valid
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hDom : inp.regime = .domesticHmkM439) :
    (evalArbitrationAnnulment r inp).waiverStatus = .notApplicableOrInvalid ∧
    (evalArbitrationAnnulment r inp).waiverIsValid = false := by
  simp [evalArbitrationAnnulment, evalAnnulmentWaiverStatus, hDom]

/-- 6100 HMK m. 439 ic tahkimde gecersiz feragat kaydi bulunsa dahi suresinde ve kanuni nedene
    dayali iptal davasi engellenmez (`.sat`). -/
theorem domestic_hmk_m439_purported_waiver_does_not_bar_timely_annulment
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hDom : inp.regime = .domesticHmkM439)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (arbitrationFinalDeadline .domesticHmkM439 inp.notifyDate) = true)
    (hPlea : inp.pleadedStatutoryGround = true) :
    (evalArbitrationAnnulment r inp).verdict.status = .sat := by
  unfold isValidOrderedDates at hOrd
  simp only [Bool.and_eq_true] at hOrd
  have hRaw := isValidSimpleDate_arbitrationRawDeadline .domesticHmkM439 inp.notifyDate hOrd.1.1
  have hTimely' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline .domesticHmkM439 inp.notifyDate) false) = true := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hTimely
  unfold evalArbitrationAnnulment
  simp only [hDom, evalAnnulmentWaiverStatus, hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hOrd.2]
  apply and_status_sat_of_both
  · simp [evalDeadlineBound, evalDeadlineBoundWith, hOrd.1.2, hRaw, hTimely', Verdict.mkSat]
  · simp [evalArbitrationGrounds, hPlea, Verdict.mkSat]

/-- M15 teoremi (`4686 MTK m. 15/A f. 5`):
    - Tam feragat yalniz Turkiye disi yerlesim yeri VE tahkim anlasmasi / sonradan yazili sekil
      (`.yes`) birlikte varsa gecerlidir (`.viol`); sekil `.unknown` ise `.undet` korunur.
    - Kismi feragatta (`partialSpecificGrounds`) feragat kapsami disindaki nedenler (`.no`)
      incelenebilir kalir (`.sat`), feragat kapsamindaki nedenler (`.yes`) ise reddedilir (`.viol`). -/
theorem international_mtk_m15_full_and_partial_waiver_with_written_form
    (r : CivilProcedureReading) :
    let base : ArbitrationAnnulmentInput := {
      regime := .internationalMtkM15,
      notifyDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 20⟩,
      waivingPartiesDomicileOutsideTurkey := true,
      pleadedStatutoryGround := true,
      nonArbitrableSubject := .no,
      publicOrderViolation := .no
    }
    let fullWritten : ArbitrationAnnulmentInput := {
      base with waiverScope := .full, waiverInArbitrationAgreementOrPostWritten := .yes
    }
    let fullUnknownForm : ArbitrationAnnulmentInput := {
      base with waiverScope := .full, waiverInArbitrationAgreementOrPostWritten := .unknown
    }
    let partialNonWaived : ArbitrationAnnulmentInput := {
      base with
        waiverScope := .partialSpecificGrounds,
        waiverInArbitrationAgreementOrPostWritten := .yes,
        pleadedGroundCoveredByPartialWaiver := .no
    }
    let partialWaived : ArbitrationAnnulmentInput := {
      base with
        waiverScope := .partialSpecificGrounds,
        waiverInArbitrationAgreementOrPostWritten := .yes,
        pleadedGroundCoveredByPartialWaiver := .yes
    }
    (evalArbitrationAnnulment r fullWritten).verdict.status = .viol ∧
    (evalArbitrationAnnulment r fullUnknownForm).verdict.status = .undet ∧
    (evalArbitrationAnnulment r partialNonWaived).verdict.status = .sat ∧
    (evalArbitrationAnnulment r partialWaived).verdict.status = .viol := by
  cases r with
  | mk b c p eq => cases b <;> cases c <;> cases p <;> cases eq <;> decide

/-- M16 teoremi (`HMK m. 439` / `MTK m. 15`):
    - Salt esastan inceleme talebi (`meritsErrorOnly = true`, `pleadedStatutoryGround = false`)
      `evalMeritsReviewRequest` uzerinden DAIMA `.viol` doner.
    - Resen iptal nedenlerinin her ikisi de `.no` ise tam iptal davasi TUM 16 okumada `.viol` verir.
    - Resen iptal nedenlerinden biri `.unknown` ise `meritsErrorOnly = true` olsa dahi tam iptal
      davasi sonucu erken `.viol` yerine `.undet` olarak korunur. -/
theorem arbitration_merits_review_banned_and_unknown_ex_officio_preserves_undet
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hNoWaiver : evalAnnulmentWaiverStatus inp.regime inp.waiverScope
      inp.waivingPartiesDomicileOutsideTurkey inp.waiverInArbitrationAgreementOrPostWritten = .notApplicableOrInvalid)
    (hTimely : dateLe inp.filingDate (arbitrationFinalDeadline inp.regime inp.notifyDate) = true)
    (hMeritsOnly : inp.meritsErrorOnly = true)
    (hNoPlea : inp.pleadedStatutoryGround = false) :
    (evalMeritsReviewRequest inp).status = .viol ∧
    (inp.nonArbitrableSubject = .no → inp.publicOrderViolation = .no →
      (evalArbitrationAnnulment r inp).verdict.status = .viol) ∧
    (inp.nonArbitrableSubject ≠ .yes → inp.publicOrderViolation ≠ .yes →
      (inp.nonArbitrableSubject = .unknown ∨ inp.publicOrderViolation = .unknown) →
      (evalArbitrationAnnulment r inp).verdict.status = .undet) := by
  unfold isValidOrderedDates at hOrd
  simp only [Bool.and_eq_true] at hOrd
  have hRaw := isValidSimpleDate_arbitrationRawDeadline inp.regime inp.notifyDate hOrd.1.1
  have hTimely' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline inp.regime inp.notifyDate) false) = true := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hTimely
  refine ⟨?_, ?_, ?_⟩
  · simp [evalMeritsReviewRequest, hMeritsOnly, hNoPlea, Verdict.mkViol]
  · intro hNoNA hNoPub
    unfold evalArbitrationAnnulment
    simp only [hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hOrd.2, hNoWaiver]
    apply and_status_viol_right (evalDeadlineBound_ne_conf _ _ _ _ _ _)
    simp [evalArbitrationGrounds, hNoPlea, hNoNA, hNoPub, hMeritsOnly, Verdict.mkViol]
  · intro hNotNA hNotPub hUnk
    have hB1 : (inp.nonArbitrableSubject == .yes) = false := beq_false_of_ne hNotNA
    have hB2 : (inp.publicOrderViolation == .yes) = false := beq_false_of_ne hNotPub
    unfold evalArbitrationAnnulment
    simp only [hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hOrd.2, hNoWaiver]
    apply and_status_undet_of_sat_left
    · simp [evalDeadlineBound, evalDeadlineBoundWith, hOrd.1.2, hRaw, hTimely', Verdict.mkSat]
    · unfold evalArbitrationGrounds
      simp only [hNoPlea, hB1, hB2, hMeritsOnly, Bool.false_and, Bool.and_false, Bool.or_self,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hUnk with hU1 | hU2
      · simp [hU1, Verdict.mkUndet]
      · cases hNA : inp.nonArbitrableSubject <;> simp [hU2, Verdict.mkUndet]

/-- Resen gozetilen neden 1 (`HMK m. 439/2-g` / `MTK m. 15/A-2-a`): tahkime elverissizlik
    tarafca ileri surulmese dahi suresinde ve tam feragatsiz davada iptal (`.sat`) dogurur. -/
theorem arbitration_ex_officio_non_arbitrable_annuls_without_party_plea
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hNoWaiver : evalAnnulmentWaiverStatus inp.regime inp.waiverScope
      inp.waivingPartiesDomicileOutsideTurkey inp.waiverInArbitrationAgreementOrPostWritten = .notApplicableOrInvalid)
    (hTimely : dateLe inp.filingDate (arbitrationFinalDeadline inp.regime inp.notifyDate) = true)
    (hNonArb : inp.nonArbitrableSubject = .yes) :
    (evalArbitrationAnnulment r inp).verdict.status = .sat := by
  unfold isValidOrderedDates at hOrd
  simp only [Bool.and_eq_true] at hOrd
  have hRaw := isValidSimpleDate_arbitrationRawDeadline inp.regime inp.notifyDate hOrd.1.1
  have hTimely' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline inp.regime inp.notifyDate) false) = true := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hTimely
  unfold evalArbitrationAnnulment
  simp only [hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd.2, hNoWaiver]
  apply and_status_sat_of_both
  · simp [evalDeadlineBound, evalDeadlineBoundWith, hOrd.1.2, hRaw, hTimely', Verdict.mkSat]
  · unfold evalArbitrationGrounds
    dsimp only
    split
    · simp [Verdict.mkSat]
    · simp [hNonArb, Verdict.mkSat]

/-- Resen gozetilen neden 2 (`HMK m. 439/2-gh` / `MTK m. 15/A-2-b`): kamu duzenine aykirilik
    tarafca ileri surulmese dahi suresinde ve tam feragatsiz davada iptal (`.sat`) dogurur. -/
theorem arbitration_ex_officio_public_order_annuls_without_party_plea
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hNoWaiver : evalAnnulmentWaiverStatus inp.regime inp.waiverScope
      inp.waivingPartiesDomicileOutsideTurkey inp.waiverInArbitrationAgreementOrPostWritten = .notApplicableOrInvalid)
    (hTimely : dateLe inp.filingDate (arbitrationFinalDeadline inp.regime inp.notifyDate) = true)
    (hPub : inp.publicOrderViolation = .yes) :
    (evalArbitrationAnnulment r inp).verdict.status = .sat := by
  unfold isValidOrderedDates at hOrd
  simp only [Bool.and_eq_true] at hOrd
  have hRaw := isValidSimpleDate_arbitrationRawDeadline inp.regime inp.notifyDate hOrd.1.1
  have hTimely' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline inp.regime inp.notifyDate) false) = true := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hTimely
  unfold evalArbitrationAnnulment
  simp only [hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd.2, hNoWaiver]
  apply and_status_sat_of_both
  · simp [evalDeadlineBound, evalDeadlineBoundWith, hOrd.1.2, hRaw, hTimely', Verdict.mkSat]
  · unfold evalArbitrationGrounds
    dsimp only
    split
    · simp [Verdict.mkSat]
    · simp [hPub, Verdict.mkSat]

/-- Gecersiz takvim tarihi veya tebligden once acilan hakem karari iptal davasi `.undet` doner. -/
theorem arbitration_invalid_or_inverted_dates_undet
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hBad : isValidOrderedDates inp.notifyDate inp.filingDate = false) :
    (evalArbitrationAnnulment r inp).verdict.status = .undet := by
  unfold isValidOrderedDates at hBad
  unfold evalArbitrationAnnulment
  cases hv : (isValidSimpleDate inp.notifyDate && isValidSimpleDate inp.filingDate)
  · simp [Verdict.mkUndet]
  · simp [hv] at hBad
    simp [hBad, Verdict.mkUndet]

/-- 2020-2035 dini tatil takvimi disindaki sure asiminda hakem karari iptal davasinda sahte `.viol`
    yerine `.undet` uretilir. -/
theorem arbitration_out_of_calendar_coverage_no_spurious_viol
    (r : CivilProcedureReading) (inp : ArbitrationAnnulmentInput)
    (hOrd : isValidOrderedDates inp.notifyDate inp.filingDate = true)
    (hNoWaiver : evalAnnulmentWaiverStatus inp.regime inp.waiverScope
      inp.waivingPartiesDomicileOutsideTurkey inp.waiverInArbitrationAgreementOrPostWritten = .notApplicableOrInvalid)
    (hPlea : inp.pleadedStatutoryGround = true)
    (hPast : dateLe inp.filingDate (arbitrationFinalDeadline inp.regime inp.notifyDate) = false)
    (hOut : proceduralDeadlineCalendarVerified (arbitrationRawDeadline inp.regime inp.notifyDate) false = false) :
    (evalArbitrationAnnulment r inp).verdict.status = .undet := by
  unfold isValidOrderedDates at hOrd
  simp only [Bool.and_eq_true] at hOrd
  have hRaw := isValidSimpleDate_arbitrationRawDeadline inp.regime inp.notifyDate hOrd.1.1
  have hPast' : dateLe inp.filingDate
      (computeProceduralDeadline (arbitrationRawDeadline inp.regime inp.notifyDate) false) = false := by
    simpa [arbitrationFinalDeadline, computeProceduralDeadline, applyRecessExtension] using hPast
  unfold evalArbitrationAnnulment
  simp only [hOrd.1.1, hOrd.1.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd.2, hNoWaiver]
  apply and_status_undet_of_sat_right
  · unfold evalDeadlineBound evalDeadlineBoundWith
    repeat' split
    all_goals simp_all [Verdict.mkUndet, computeProceduralDeadline, applyRecessExtension,
      hmkLatestReadingDeadline]
  · simp [evalArbitrationGrounds, hPlea, Verdict.mkSat]

/-- Ic tahkim 1 ay (`HMK m. 439/4`) ile milletlerarasi tahkim 30 gun (`MTK m. 15/A`) sure farkinin
    her iki yondeki somut kaniti:
    - 31 gunluk Mart ayinda (`2026-03-01` teblig): `2026-04-01` ic tahkimde suresinde (`.sat`),
      MTK'da sure asimi (`.viol`).
    - 28 gunluk Subat ayinda (`2026-02-01` teblig): `2026-03-03` ic tahkimde sure asimi (`.viol`),
      MTK'da suresinde (`.sat`). -/
theorem arbitration_deadline_divergence_domestic_one_month_vs_mtk_30_days :
    let marchDom : ArbitrationAnnulmentInput := {
      regime := .domesticHmkM439, notifyDate := ⟨2026, 3, 1⟩, filingDate := ⟨2026, 4, 1⟩,
      pleadedStatutoryGround := true
    }
    let marchMtk : ArbitrationAnnulmentInput := { marchDom with regime := .internationalMtkM15 }
    let febDom : ArbitrationAnnulmentInput := {
      regime := .domesticHmkM439, notifyDate := ⟨2026, 2, 1⟩, filingDate := ⟨2026, 3, 3⟩,
      pleadedStatutoryGround := true
    }
    let febMtk : ArbitrationAnnulmentInput := { febDom with regime := .internationalMtkM15 }
    (evalArbitrationAnnulment r_orthodox marchDom).verdict.status = .sat ∧
    (evalArbitrationAnnulment r_orthodox marchMtk).verdict.status = .viol ∧
    (evalArbitrationAnnulment r_orthodox febDom).verdict.status = .viol ∧
    (evalArbitrationAnnulment r_orthodox febMtk).verdict.status = .sat := by
  decide

/-! ### 11. Resmi teoremler - Grup F: 4 yorum koordinati duyarlilik taniklari -/

/-- Duyarlilik tanigi 1 (`broadFactNucleusResJudicata`): sinirda kalan kismi ortusen vakialarda
    dar yorum esasa gecirirken genis yorum `m. 303` kesin hukumle usulden ret verir. -/
theorem sensitivity_witness_broad_fact_nucleus_res_judicata :
    let inp : ActionConditionsInput := {
      priorProceeding := .priorFinalJudgment,
      tripleIdentity := {
        partyIdentity := .sameOriginalParties,
        sameOperativePartAndClaimResult := true,
        claimActuallyAdjudicatedM303_2 := .yes,
        causeOfAction := .borderlineOverlappingFacts
      }
    }
    let rFalse : CivilProcedureReading := { r_orthodox with broadFactNucleusResJudicata := false }
    let rTrue  : CivilProcedureReading := { r_orthodox with broadFactNucleusResJudicata := true }
    (evalActionConditions rFalse inp).disposition = .proceedToMerits ∧
    (evalActionConditions rTrue inp).disposition = .dismissNonCurableResJudicata := by
  decide

/-- Duyarlilik tanigi 2 (`extendReformatioBanToProceduralCosts`): yalniz yargilama gideri / vekalet
    ucretine iliskin aleyhe degisiklikte bu koordinat `.sat` ile `.viol` arasinda ayrisir. -/
theorem sensitivity_witness_reformatio_ancillary_costs :
    let inp : ReformatioInPeiusInput := {
      onlyOnePartyAppealed := true,
      crossAppeal := false,
      publicOrderImplicated := .no,
      worsensSoleAppellantJudgment := true,
      ancillaryCostsOnly := true
    }
    let rFalse : CivilProcedureReading := { r_orthodox with extendReformatioBanToProceduralCosts := false }
    let rTrue  : CivilProcedureReading := { r_orthodox with extendReformatioBanToProceduralCosts := true }
    (evalReformatioInPeius rFalse inp).status = .sat ∧
    (evalReformatioInPeius rTrue inp).status = .viol := by
  decide

/-- Duyarlilik tanigi 3 (`strictPublicOrderAnnulmentScope`): hakem kararinda sinirda kalan kamu
    duzeni tartismasinda dar yorum iptal vermezken (`.viol`) genis yorum iptal (`.sat`) verir. -/
theorem sensitivity_witness_strict_arbitration_public_order :
    let inp : ArbitrationAnnulmentInput := {
      regime := .domesticHmkM439,
      notifyDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 20⟩,
      pleadedStatutoryGround := false,
      nonArbitrableSubject := .no,
      publicOrderViolation := .no,
      borderlinePublicOrderAnomaly := true,
      meritsErrorOnly := false
    }
    let rFalse : CivilProcedureReading := { r_orthodox with strictPublicOrderAnnulmentScope := false }
    let rTrue  : CivilProcedureReading := { r_orthodox with strictPublicOrderAnnulmentScope := true }
    (evalArbitrationAnnulment rFalse inp).verdict.status = .viol ∧
    (evalArbitrationAnnulment rTrue inp).verdict.status = .sat := by
  decide

/-- Duyarlilik tanigi 4 (`m362_3IncludesEqualToTemyizThreshold`): `7589/25` yururlugu sonrasi
    BAM yeni esas kararinda uyusmazlik tutari tam temyiz sinirina esitken (`500.000 TL`) ve
    kararlar arasi fark istinaf sinirini asmazken (`1 TL <= 40.000 TL`), `(a)` kapatma bendinin
    lafzi okumasi (`false`) temyizi acik birakir (`.sat`), amacsal okumasi (`true`) kapatir (`.viol`). -/
theorem sensitivity_witness_m362_3_equal_temyiz_threshold :
    let inp : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 11, 10⟩,
      bamJudgmentDate := ⟨2026, 9, 1⟩,
      serviceDate := ⟨2026, 9, 2⟩,
      filingDate := ⟨2026, 9, 10⟩,
      rejectedPortionAmount := 500000,
      temyizThresholdAtFiling := some 500000,
      istinafThresholdAtFiling := some 40000,
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 500000,
        deltaFromFirstInstance := 1,
        onlyLitigationCostsOrAttorneyFees := false
      }
    }
    let rFalse : CivilProcedureReading := { r_orthodox with m362_3IncludesEqualToTemyizThreshold := false }
    let rTrue  : CivilProcedureReading := { r_orthodox with m362_3IncludesEqualToTemyizThreshold := true }
    (evalTemyizAdmissibility rFalse inp).status = .sat ∧
    (evalTemyizAdmissibility rTrue inp).status = .viol := by
  decide

/-! ### 12. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC38): uclu aynilikli onceki kesin hukumde usulden ret (`.viol`) ve
    dava oncesi tedbirde sure dolduktan sonra esas dava acilmadiginda kendiliginden kalkma (`.viol`). -/
example :
    (evalActionConditions r_orthodox {
      priorProceeding := .priorFinalJudgment,
      tripleIdentity := {
        partyIdentity := .sameOriginalParties,
        sameOperativePartAndClaimResult := true,
        claimActuallyAdjudicatedM303_2 := .yes,
        causeOfAction := .identicalMaterialFacts
      }
    }).verdict.status = .viol ∧
    (evalM397ComplementaryAction {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 2⟩,
      evalDate := ⟨2026, 3, 20⟩,
      mainLawsuitFiled := false,
      proofSubmittedToExecutingOfficer := false
    }).verdict.status = .viol := by
  decide

/-- Pozitif ikiz (NC39): salt esastan hata iddiasi (`revision au fond`) ile hakem karari iptali
    `.viol` verir ve tek basvuran aleyhine kamu duzeni disi agirlastirma `.viol` verir. -/
example :
    (evalArbitrationAnnulment r_orthodox {
      regime := .domesticHmkM439,
      notifyDate := ⟨2026, 3, 2⟩,
      filingDate := ⟨2026, 3, 20⟩,
      meritsErrorOnly := true,
      nonArbitrableSubject := .no,
      publicOrderViolation := .no
    }).verdict.status = .viol ∧
    (evalReformatioInPeius r_orthodox {
      onlyOnePartyAppealed := true,
      crossAppeal := false,
      publicOrderImplicated := .no,
      worsensSoleAppellantJudgment := true
    }).status = .viol := by
  decide

/-- Duman kontrolu: `m. 397/1` 2 haftalik tamamlayici islem (`2026-03-06` + 14 gun =
    `2026-03-20` Ramazan Bayrami 1. gunu -> `2026-03-23` Pazartesi) yururlukte kalir; ham son
    gun yarim gun arefeye (`2026-03-19`) rastlarsa varsayilan okumada sure uzamaz. -/
example :
    (evalM397ComplementaryAction {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 6⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 23⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 3, 23⟩,
      receiptObtainedFromOfficer := .yes
    }).status = .measureRemainsActive ∧
    (evalM397ComplementaryAction {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 5⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 23⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 3, 23⟩,
      receiptObtainedFromOfficer := .yes
    }).status = .undeterminedDatesOrCalendar ∧
    (evalM397ComplementaryAction {
      isPreSuitMeasure := true,
      executionRequestDate := ⟨2026, 3, 5⟩,
      evalDate := ⟨2026, 3, 25⟩,
      mainLawsuitFiled := true,
      mainLawsuitFilingDate := some ⟨2026, 3, 24⟩,
      proofSubmittedToExecutingOfficer := true,
      proofSubmissionDate := some ⟨2026, 3, 24⟩,
      receiptObtainedFromOfficer := .yes
    }).status = .automaticallyLapsed := by
  decide

/-- Duman kontrolu: 7589/25 `m. 362/3` yururluk (`2026-07-31`) sonrasi BAM yeni esas karari
    (`2026-09-01`, genel temyiz sinirinin altinda ancak fark istinaf sinirinin ustunde)
    temyizi acar; yalniz yargilama gideri ise kapali kalir. -/
example :
    let base : TemyizAdmissibilityInput := {
      suitFilingDate := ⟨2025, 1, 10⟩,
      firstInstanceJudgmentDate := ⟨2025, 11, 10⟩,
      bamJudgmentDate := ⟨2026, 9, 1⟩,
      serviceDate := ⟨2026, 9, 2⟩,
      filingDate := ⟨2026, 9, 10⟩,
      category := .ordinaryPropertyOrMerits,
      rejectedPortionAmount := 200000,
      temyizThresholdAtFiling := some 500000,
      istinafThresholdAtFiling := some 40000,
      bamNewMerits := {
        bamAcceptedAndRenderedNewMerits := true,
        newJudgmentDisputedAmount := 200000,
        deltaFromFirstInstance := 100000,
        onlyLitigationCostsOrAttorneyFees := false
      }
    }
    let costsOnly : TemyizAdmissibilityInput := {
      base with bamNewMerits := { base.bamNewMerits with onlyLitigationCostsOrAttorneyFees := true }
    }
    (evalTemyizAdmissibility r_orthodox base).status = .sat ∧
    (evalTemyizAdmissibility r_orthodox costsOnly).status = .viol := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalDeadlineBound ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ false "exp" "cov").status = .sat ∧
    (evalDeadlineBound ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ false "exp" "cov").status = .undet ∧
    (evalDeadlineBound ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ false "exp" "cov").status = .viol ∧
    (evalDeadlineBound ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ false "exp" "cov").status = .undet := by
  decide

end TrLaw.Reasoning.CivilProcedureRemediesDefeasible

/-
  TrLaw/Reasoning/ExecutionEnforcementDefeasible.lean
  2004 sayili Icra ve Iflas Kanunu (IIK m. 16, m. 19, m. 62, m. 65, m. 66,
  m. 67, m. 68, m. 68/a, m. 69, m. 72, m. 82, m. 83/a) uzerinde bozulabilir
  (defeasible) icra hukuku muhakeme cekirdegi (Lean 4, sifir acik kanit,
  sifir Mathlib, yalniz standart cekirdek aksiyomlari).

  Dort ana alt sistem:
    1. Icra dairesi islemlerine karsi sikayet (`IIK m. 16 & m. 19`):
       - 7 gunluk genel sikayet suresi (`m. 19/1` ilk gun haric, `m. 19/2` 7499/1
         hafta/ay/yil hesabi, `m. 19/3` 2429 tatil uzamasi, `m. 19/4` tatil saati
         bitimi ve 2020-2035 dini tatil takvimi kapsami guvencesi);
       - suresiz sikayet sebepleri (`m. 16/2` bir hakkin yerine getirilmemesi,
         sebepsiz suruncemede birakma ve ictihadi `PremiseKind.institutional`
         kamu duzenine aykirilik);
       - `m. 16/1` genel mahkemeye birakilan husus engeli ve giriste zorunlu
         takvim gecerliligi / kronoloji kapisi.
    2. Genel haciz yoluyla takipte odeme emrine itiraz ve gecikmis itiraz
       (`IIK m. 62, m. 65, m. 66`):
       - yalniz gecerli tarihli resmi odeme emri tebligi ile baslayan 7 gunluk sure;
       - basvuru mercii ve `ExecutionReading.courtFiledObjectionMode` koordinati;
       - kismi itirazda hem cihet hem miktar belirtme yuku (`m. 62/4`) ve kismi durma
         (`m. 66/1`, alacaklinin talebi uzerine devam);
       - imzaya ayrica ve acikca itiraz yuku (`m. 62/5`), ham beyanin gecerli takip
         hukuku etkisinden ayrilmasi;
       - gecikmis itirazda basvuru esasi degerlendirmesi (`m. 65/1-2`: kusursuz mani,
         3 gunluk sure, delil, itiraz sebebi/mustenidati, durusma harc ve masraflari)
         ile verilmis mahkeme kararinin durdurma/haczi koruma etkisinin (`m. 65/3-5`)
         ayrilmasi.
    3. Itirazin hukumden dusurulmesi, menfi tespit ve istirdat
       (`IIK m. 67, m. 68, m. 68/a, m. 69, m. 72`):
       - 1 yillik `m. 67` itirazin iptali (genel alacak davasi sakli `m. 67/5`)
         ve asgari %20 icra inkar tazminati (`m. 67/2-3` veli/vasi/mirasci kotuniyet);
       - 6 aylik `m. 68` kesin kaldirma (`m. 68/1` kayitsiz sartsiz borc ikrari icerme
         sarti) vs. `m. 68/a` gecici kaldirma (imza inkarinda kesin kaldirma yasagi,
         maddi anlamda kesin hukum yoklugu) ve 7 gunluk + %15 teminatli `m. 69/2`
         borctan kurtulma davasi;
       - `m. 72/2` vs. `m. 72/3` ihtiyati tedbir siniri (takipten sonra takibi
         durdurma yasagi, yalniz icra veznesindeki paranin odenmemesi + %15 teminat),
         `m. 72/5` borclu lehine hukumde derhal durma vs. kesinlesmeyle eski hale iade,
         ve 1 yillik `m. 72/7` istirdat davasi.
    4. Haczedilmezlik, haline munasip ev ve onceden feragat yasagi
       (`IIK m. 82 & m. 83/a`):
       - mesken niteligi (`m. 82/1-12`) ile kiymet fazlaligi (`m. 82/3`) olgularinin
         acik dokulu ayrimi, fiili ikamet sarti bulunmamasi, haciz sonrasi insa ve
         satis bedeli istisnasi (`m. 82/2`), yuksek kiymetli evde zorunlu kismi koruma;
       - hacizden once yapilan haczedilmezlikten feragat anlasmalarinin tum
         okumalarda kesin gecersizligi (`m. 83/a`).
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.ExecutionEnforcementDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-! ### 0. Ortak takvim gecerliligi ve `2004 IIK m. 19` sure motoru -/

/-- Takvim tarihi gecerliligi (`1970 <= year` ve `TextReader.isValidCalendarDate`):
    ortak takvim motoru `daysBeforeYear` 1970 ve oncesini 0'a sabitlediginden
    1970 oncesi tarihler belirsiz (`.undet`) olarak ayrilir. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1970 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- `2004 IIK m. 19/1` uyarinca gun cinsinden surenin ham son gunu
    (ilk gun hesaba katilmaz; baslangic tarihine dogrudan `days` eklenir). -/
def iikRawDayDeadline (startDate : SimpleDate) (days : Nat) : SimpleDate :=
  addDays startDate days

/-- `2004 IIK m. 19/2` (7499 sayili Kanun m. 1 degisikligi) uyarinca hafta cinsinden
    surenin ham son gunu: baslangic gunune son hafta icinde karsilik gelen gun
    (`7 * weeks` gun sonra). -/
def iikRawWeekDeadline (startDate : SimpleDate) (weeks : Nat) : SimpleDate :=
  addDays startDate (7 * weeks)

/-- `2004 IIK m. 19/2` uyarinca ay veya yil cinsinden surenin ham son gunu
    (son ayda karsilik gelen gun yoksa ayin son gunu: `Hmk6100.addMonthsClamped`). -/
def iikRawMonthDeadline (startDate : SimpleDate) (months : Nat) : SimpleDate :=
  addMonthsClamped startDate months

/-- `2004 IIK m. 19/3` uyarinca tatil uzamasi uygulanmis nihai son gun
    (not: `m. 19/4` uyarinca sure bu son gunun tatil saatinde biter). -/
def iikEffectiveDeadline (rawDeadline : SimpleDate) : SimpleDate :=
  nextBusinessDay rawDeadline

/-- Yalniz baslangic tarihi ve ham son gun gecerli takvim tarihleriyse ve
    `startDate <= rawDeadline` ise `m. 19/3` nihai son gununu uretir; aksi halde `none`. -/
def iikEffectiveDeadlineOpt (startDate rawDeadline : SimpleDate) : Option SimpleDate :=
  if isValidSimpleDate startDate && isValidSimpleDate rawDeadline && dateLe startDate rawDeadline then
    some (iikEffectiveDeadline rawDeadline)
  else
    none

/-- Baslangic, basvuru ve ham son gun tarihlerinin tamami gecerli ve kronolojik olarak
    tutarli (`startDate <= filingDate` ve `startDate <= rawDeadline`) ise `m. 19/3`
    nihai son gununu uretir; gecersiz basvuru tarihinde `none` doner. -/
def iikEffectiveDeadlineForPair (startDate filingDate rawDeadline : SimpleDate) : Option SimpleDate :=
  if isValidSimpleDate startDate && isValidSimpleDate filingDate && isValidSimpleDate rawDeadline
      && dateLe startDate filingDate && dateLe startDate rawDeadline then
    some (iikEffectiveDeadline rawDeadline)
  else
    none

/-- `2004 IIK m. 19/3` tekil sure siniri degerlendiricisi (sure son gunun tatil
    saatinde biter, `m. 19/4`):
    - `filingDate <= nextBusinessDay rawDeadline` ise sure korunmustur (`.sat`).
    - Asildiginda, dini tatil takvimi 2020-2035 kapsamindaysa (`verified2020_2035`)
      hak dusumu kesin `.viol` olur; kapsam disindaysa (`outOfReligiousCalendarRange`)
      bilinmeyen dini bayram uzamasini yok sayarak sahte `.viol` uretmez, `.undet` doner. -/
def evalIikDeadlineBound (filingDate rawDeadline : SimpleDate) (expiredCode : String) : Verdict :=
  if !(isValidSimpleDate filingDate && isValidSimpleDate rawDeadline) then
    Verdict.mkUndet (.missingFact "iik2004_m19_invalid_calendar_date")
  else if dateLe filingDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe filingDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact "iik2004_m19_religious_holiday_calendar_out_of_coverage")

/-- Uc tarihli temel sure kapisi: `startDate`, `filingDate` ve `rawDeadline` takvim
    gecerliligi, kronolojik sira (`startDate <= filingDate`) ve `m. 19/3` takvim
    kapsami guvencesi. -/
def evalIikDatedBound (startDate filingDate rawDeadline : SimpleDate)
    (invalidDateCode chronologyCode expiredCode : String) : Verdict :=
  if !(isValidSimpleDate startDate && isValidSimpleDate filingDate && isValidSimpleDate rawDeadline) then
    Verdict.mkUndet (.missingFact invalidDateCode)
  else if !(dateLe startDate filingDate && dateLe startDate rawDeadline) then
    Verdict.mkUndet (.missingFact chronologyCode)
  else
    evalIikDeadlineBound filingDate rawDeadline expiredCode

/-! ### 1. Parametrik yorum uzayi (`ExecutionReading`) -/

/-- `2004 IIK m. 62/1` kapsaminda icra dairesi yerine icra mahkemesine yapilan
    odeme emri itirazinin hukuki etkisi uzerindeki ictihadi okuma koordinati. -/
inductive CourtFiledObjectionMode where
  /-- Guncel yerlesik Yargitay uygulamasi: icra mahkemesine yapilan odeme emri
      itirazi gecersizdir ve icra takibini durdurmaz. -/
  | strictCurrentYargitay
  /-- Eski/esnek yonlendirme okumasi: icra mahkemesine verilen dilekce gecerli
      itiraz sayilarak takibi durdurur. -/
  | legacyForwarding
  deriving DecidableEq, Repr

/-- Icra hukuku yorum uzayi kaydi. Acik emredici kanun hukumleri (`m. 16/2`,
    `m. 62/4`, `m. 62/5`, `m. 65`, `m. 66/1`, `m. 68`, `m. 72/3`, `m. 83/a`)
    hicbir okuma tarafindan degistirilemez. -/
structure ExecutionReading where
  courtFiledObjectionMode : CourtFiledObjectionMode := .strictCurrentYargitay
  deriving DecidableEq, Repr

/-- Guncel Yargitay uygulamasi okumasi. -/
def r_currentYargitay : ExecutionReading := ⟨.strictCurrentYargitay⟩

/-- Eski/esnek yonlendirme okumasi. -/
def r_legacyForwarding : ExecutionReading := ⟨.legacyForwarding⟩

/-- Tum okumalarin deterministik listesi. -/
def allExecutionReadings : List ExecutionReading :=
  [r_currentYargitay, r_legacyForwarding]

/-! ### 2. Alt Sistem 1: Icra dairesi islemlerine karsi sikayet (`2004 IIK m. 16 & m. 19`) -/

/-- `2004 IIK m. 16` sikayet sebepleri. -/
inductive ComplaintGround where
  /-- `m. 16/1`: kanuna aykirilik (7 gunluk sure). -/
  | illegality
  /-- `m. 16/1`: hadiseye uygun olmama (7 gunluk sure). -/
  | inappropriateness
  /-- `m. 16/2`: bir hakkin yerine getirilmemesi (suresiz sikayet). -/
  | nonPerformanceOfRight
  /-- `m. 16/2`: bir hakkin sebepsiz suruncemede birakilmasi (suresiz sikayet). -/
  | unjustifiedDelay
  /-- Ictihadi `PremiseKind.institutional` kural: kamu duzenine aykirilik (suresiz sikayet). -/
  | publicOrderViolation
  deriving DecidableEq, Repr

/-- Her sikayet sebebinin normatif kokeni (`PremiseKind`): kamu duzenine aykirilik
    yerlesik yargi ictihadina dayanan kurumsal onculdur (`institutional`); diger
    dort sebep dogrudan `m. 16` metninde yer alir (`textual`). -/
def ComplaintGround.premiseKind : ComplaintGround → PremiseKind
  | .illegality            => .textual
  | .inappropriateness     => .textual
  | .nonPerformanceOfRight => .textual
  | .unjustifiedDelay      => .textual
  | .publicOrderViolation  => .institutional

/-- Sikayet sebebi suresiz sikayete mi tabidir (`m. 16/2` + kamu duzenine aykirilik)? -/
def ComplaintGround.isUnlimitedTime : ComplaintGround → Bool
  | .illegality            => false
  | .inappropriateness     => false
  | .nonPerformanceOfRight => true
  | .unjustifiedDelay      => true
  | .publicOrderViolation  => true

/-- `2004 IIK m. 16` sikayet basvurusu girdisi. -/
structure EnforcementComplaintInput where
  ground              : ComplaintGround
  /-- `m. 16/1` acilis cumlesi: kanunun hallini genel mahkemeye biraktigi hususlar
      sikayet yoluyla icra mahkemesinde cozulemez. -/
  courtReservedMatter : Bool := false
  /-- Isleme muttali olunan (ogrenme) tarihi (`m. 16/1`). -/
  learningDate        : SimpleDate
  /-- Sikayetin icra mahkemesine yapildigi tarih. -/
  filingDate          : SimpleDate
  deriving DecidableEq, Repr

/-- `2004 IIK m. 16` sikayet degerlendirme sonucu. -/
structure ComplaintOutcome where
  ground            : ComplaintGround
  premiseKind       : PremiseKind
  isUnlimitedTime   : Bool
  effectiveDeadline : Option SimpleDate
  verdict           : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 16 & m. 19` sikayet degerlendiricisi:
    - En basta takvim gecerliligi ve kronolojik sira (`learningDate <= filingDate`)
      denetlenir; suresiz sikayet veya kamu duzeni sebebi dahil hicbir dalda gecersiz
      ya da ters tarihle `.sat` uretilemez (`.undet`, `effectiveDeadline = none`).
    - Genel mahkemeye birakilan husus (`courtReservedMatter = true`) her halde `.viol`.
    - Suresiz sikayet sebepleri (`nonPerformanceOfRight`, `unjustifiedDelay`,
      `publicOrderViolation`) gecerli ve sirali tarihlerde gecen gun sayisindan
      bagimsiz olarak asla sureye takilmaz.
    - Genel sebepler (`illegality`, `inappropriateness`) ogrenme tarihinden itibaren
      `m. 19/1` & `m. 19/3` kuraliyla 7 gunluk sureye ve 2020-2035 takvim kapsami
      guvencesine tabidir. -/
def evalEnforcementComplaint (inp : EnforcementComplaintInput) : ComplaintOutcome :=
  let unlimited := inp.ground.isUnlimitedTime
  if !(isValidSimpleDate inp.learningDate && isValidSimpleDate inp.filingDate) then
    { ground := inp.ground
      premiseKind := inp.ground.premiseKind
      isUnlimitedTime := unlimited
      effectiveDeadline := none
      verdict := Verdict.mkUndet (.missingFact "iik2004_m16_invalid_calendar_date") }
  else if !dateLe inp.learningDate inp.filingDate then
    { ground := inp.ground
      premiseKind := inp.ground.premiseKind
      isUnlimitedTime := unlimited
      effectiveDeadline := none
      verdict := Verdict.mkUndet (.missingFact "iik2004_m16_filing_before_learning") }
  else
    let vScope :=
      if inp.courtReservedMatter then
        Verdict.mkViol "iik2004_m16_1_court_reserved_matter"
      else
        Verdict.mkSat
    let raw := iikRawDayDeadline inp.learningDate 7
    let effDeadline : Option SimpleDate :=
      if unlimited then
        none
      else
        iikEffectiveDeadlineOpt inp.learningDate raw
    let vTime :=
      if unlimited then
        Verdict.mkSat
      else
        evalIikDatedBound inp.learningDate inp.filingDate raw
          "iik2004_m16_1_invalid_calendar_date"
          "iik2004_m16_1_filing_before_learning"
          "iik2004_m16_1_seven_day_deadline_expired"
    { ground := inp.ground
      premiseKind := inp.ground.premiseKind
      isUnlimitedTime := unlimited
      effectiveDeadline := effDeadline
      verdict := Verdict.and vScope vTime }

/-! ### 3. Alt Sistem 2: Odeme emrine itiraz ve gecikmis itiraz (`2004 IIK m. 62, m. 65, m. 66`) -/

/-- Odeme emrinin borcluya bildirim durumu (`2004 IIK m. 62/1`):
    7 gunluk itiraz suresi YALNIZCA gecerli tarihli usulune uygun resmi odeme emri
    tebligi ile baslar; haciz tutanagi veya haricen ogrenme bu sureyi baslatmaz. -/
inductive PaymentOrderNoticeStatus where
  | formalService (serviceDate : SimpleDate)
  | informalLearningOnly (learnedDate : SimpleDate)
  | notYetServed
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62/1` uyarinca 7 gunluk itiraz suresi islemeye baslamis mi?
    Teblig tarihi gecersiz bir takvim tarihine isaret ediyorsa sure baslamis sayilmaz. -/
def PaymentOrderNoticeStatus.clockStarted : PaymentOrderNoticeStatus → Bool
  | .formalService serviceDate => isValidSimpleDate serviceDate
  | .informalLearningOnly _    => false
  | .notYetServed              => false

/-- `2004 IIK m. 62/1` odeme emrine itiraz mercii. -/
inductive ObjectionFilingForum where
  /-- Takibin yapildigi icra dairesi (`m. 62/1` c. 1, gecerli). -/
  | trackingEnforcementOffice
  /-- Baska yer icra dairesi (`m. 62/1` c. 2, masrafla yetkili daireye gonderilir, gecerli). -/
  | otherEnforcementOffice
  /-- Icra mahkemesi (`ExecutionReading.courtFiledObjectionMode` koordinatina tabi). -/
  | enforcementCourt
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62/4` kismi itiraz zorunlu unsurlari: borclu itiraz ettigi borc
    kisminin hem miktarini (`amountSpecified`) hem de cihetini (`scopeCihetSpecified`)
    acikca gostermek zorundadir; ikisinden biri dahi eksikse itiraz edilmemis sayilir. -/
structure PartialObjectionSpec where
  amountSpecified     : Bool
  scopeCihetSpecified : Bool
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62/4 & m. 66/1` itiraz kapsami (tam vs. kismi itiraz). -/
inductive ObjectionScope where
  | fullDebt
  | partialDebt (spec : PartialObjectionSpec)
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62/5` senet altindaki imzanin takip hukuku bakimindan hukuki durumu.
    Ham imza inkar beyani (`expressSignatureDenialStated`) tek basina yeterli degildir;
    itirazin suresinde ve gecerli (`.sat`) olmasi gerekir. -/
inductive SignatureAdmissionStatus where
  | notApplicableNoPrivateDoc
  | deniedExpresslyAndSeparately
  | deemedAdmittedForExecutionM62_5
  | ineffectiveDueToInvalidObjection
  | undeterminedDueToPendingObjectionVerdict
  deriving DecidableEq, Repr

/-- `2004 IIK m. 66/1` itirazin icra takibine etkisi:
    suresinde ve gecerli itiraz takibi durdurur; gecersiz/gec itirazda takip durmaz
    ve `m. 66/1` c. 2 uyarinca alacaklinin talebi uzerine devam eder. -/
inductive ExecutionStayEffect where
  | stayedEntirely
  | stayedOnlyForContestedPart
  | notStayedTrackingContinuesUponCreditorRequest
  | stayUndetermined
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62 & m. 66` genel haciz yoluyla takipte odeme emrine itiraz girdisi. -/
structure PaymentOrderObjectionInput where
  noticeStatus                 : PaymentOrderNoticeStatus
  filingDate                   : SimpleDate
  forum                        : ObjectionFilingForum := .trackingEnforcementOffice
  scope                        : ObjectionScope := .fullDebt
  /-- Takip adi bir senede mi dayanmaktadir (`m. 62/5`)? -/
  basedOnPrivateDocument       : Bool := false
  /-- Borclu dilekcesinde imzayi ayrica ve acikca inkar ettigini beyan etti mi (`m. 62/5`)?
      Not: bu ham beyan, yalniz itiraz gecerli ve suresinde (`.sat`) ise aktif imza
      inkari sonucu dogurur. -/
  expressSignatureDenialStated : Bool := false
  deriving DecidableEq, Repr

/-- `2004 IIK m. 62 & m. 66` odeme emrine itiraz sonucu. -/
structure PaymentOrderObjectionOutcome where
  clockStarted             : Bool
  effectiveDeadline        : Option SimpleDate
  stayEffect               : ExecutionStayEffect
  rawSignatureDenialStated : Bool
  signatureStatus          : SignatureAdmissionStatus
  verdict                  : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 62/1` merci denetimi (`ExecutionReading.courtFiledObjectionMode` bagli). -/
def evalObjectionForum (r : ExecutionReading) (forum : ObjectionFilingForum) : Verdict :=
  match forum with
  | .trackingEnforcementOffice => Verdict.mkSat
  | .otherEnforcementOffice    => Verdict.mkSat
  | .enforcementCourt =>
      match r.courtFiledObjectionMode with
      | .strictCurrentYargitay =>
          Verdict.mkViol "iik2004_m62_1_objection_to_enforcement_court_invalid"
      | .legacyForwarding =>
          Verdict.mkSat

/-- `2004 IIK m. 62/4` kismi itiraz cihet ve miktar acikligi denetimi:
    hem `amountSpecified` hem `scopeCihetSpecified` birlikte `true` olmadikca kismi
    itiraz edilmemis sayilir (`.viol`). -/
def evalObjectionScope : ObjectionScope → Verdict
  | .fullDebt => Verdict.mkSat
  | .partialDebt spec =>
      if spec.amountSpecified && spec.scopeCihetSpecified then
        Verdict.mkSat
      else if !spec.amountSpecified && !spec.scopeCihetSpecified then
        Verdict.mkViol "iik2004_m62_4_partial_objection_amount_and_cihet_unspecified_deemed_not_made"
      else if !spec.amountSpecified then
        Verdict.mkViol "iik2004_m62_4_partial_objection_amount_unspecified_deemed_not_made"
      else
        Verdict.mkViol "iik2004_m62_4_partial_objection_cihet_unspecified_deemed_not_made"

/-- `2004 IIK m. 62/5` imza durumu tespiti:
    - Takip adi senede dayanmiyorsa `.notApplicableNoPrivateDoc`.
    - Itiraz gecerli ve suresinde (`.sat`) ise acik beyan `.deniedExpresslyAndSeparately`,
      yoksa `.deemedAdmittedForExecutionM62_5` sonucunu dogurur.
    - Itiraz gecersiz/gec (`.viol` veya `.conf`) ise imza inkar beyani aktif takip hukuku
      etkisi dogurmaz (`.ineffectiveDueToInvalidObjection`).
    - Itiraz hukmu belirsiz (`.undet`) ise `.undeterminedDueToPendingObjectionVerdict`. -/
def evalObjectionSignatureStatus (basedOnPrivateDoc expressDenialStated : Bool)
    (objectionStatus : StatusTag) : SignatureAdmissionStatus :=
  if !basedOnPrivateDoc then
    .notApplicableNoPrivateDoc
  else
    match objectionStatus with
    | .sat =>
        if expressDenialStated then
          .deniedExpresslyAndSeparately
        else
          .deemedAdmittedForExecutionM62_5
    | .viol | .conf =>
        .ineffectiveDueToInvalidObjection
    | .undet =>
        .undeterminedDueToPendingObjectionVerdict

/-- Odeme emrine itiraz girdisi icin en ust seviye tarih gecerliligi ve kronoloji kapisi.
    Gecersiz veya ters tarihlerde ilgili hata kodunu `some` olarak dondurur; gecerli ve
    sirali tarihlerde `none` dondurur. -/
def checkPaymentOrderDates (notice : PaymentOrderNoticeStatus) (filingDate : SimpleDate) :
    Option String :=
  if !isValidSimpleDate filingDate then
    some "iik2004_m62_1_invalid_calendar_date"
  else
    match notice with
    | .formalService serviceDate =>
        if !isValidSimpleDate serviceDate then
          some "iik2004_m62_1_invalid_calendar_date"
        else if !dateLe serviceDate filingDate then
          some "iik2004_m62_1_filing_before_service"
        else
          none
    | .informalLearningOnly learnedDate =>
        if !isValidSimpleDate learnedDate then
          some "iik2004_m62_1_invalid_calendar_date"
        else if !dateLe learnedDate filingDate then
          some "iik2004_m62_1_filing_before_informal_learning"
        else
          none
    | .notYetServed =>
        none

/-- `2004 IIK m. 62 & m. 66` odeme emrine itiraz degerlendiricisi.
    En basta `checkPaymentOrderDates` calisir; gecersiz veya ters tarihli hicbir girdi
    (`notYetServed` ve `informalLearningOnly` dahil) `.sat` veya `.stayedEntirely`
    uretemez, sureyi baslatmaz ve son gun hesaplamaz. -/
def evalPaymentOrderObjection (r : ExecutionReading) (inp : PaymentOrderObjectionInput) :
    PaymentOrderObjectionOutcome :=
  match checkPaymentOrderDates inp.noticeStatus inp.filingDate with
  | some errCode =>
      { clockStarted := false
        effectiveDeadline := none
        stayEffect := .stayUndetermined
        rawSignatureDenialStated := inp.expressSignatureDenialStated
        signatureStatus :=
          evalObjectionSignatureStatus inp.basedOnPrivateDocument inp.expressSignatureDenialStated .undet
        verdict := Verdict.mkUndet (.missingFact errCode) }
  | none =>
      let vForum := evalObjectionForum r inp.forum
      let vScope := evalObjectionScope inp.scope
      let clockOn := inp.noticeStatus.clockStarted
      let effDeadline : Option SimpleDate :=
        match inp.noticeStatus with
        | .formalService serviceDate =>
            iikEffectiveDeadlineOpt serviceDate (iikRawDayDeadline serviceDate 7)
        | .informalLearningOnly _ => none
        | .notYetServed           => none
      let vTime :=
        match inp.noticeStatus with
        | .formalService serviceDate =>
            evalIikDatedBound serviceDate inp.filingDate (iikRawDayDeadline serviceDate 7)
              "iik2004_m62_1_invalid_calendar_date"
              "iik2004_m62_1_filing_before_service"
              "iik2004_m62_1_seven_day_objection_deadline_expired"
        | .informalLearningOnly _ => Verdict.mkSat
        | .notYetServed           => Verdict.mkSat
      let v := Verdict.andAll [vForum, vScope, vTime]
      let stay :=
        match v.status with
        | .sat =>
            match inp.scope with
            | .fullDebt      => .stayedEntirely
            | .partialDebt _ => .stayedOnlyForContestedPart
        | .viol  => .notStayedTrackingContinuesUponCreditorRequest
        | .undet => .stayUndetermined
        | .conf  => .notStayedTrackingContinuesUponCreditorRequest
      { clockStarted := clockOn
        effectiveDeadline := effDeadline
        stayEffect := stay
        rawSignatureDenialStated := inp.expressSignatureDenialStated
        signatureStatus :=
          evalObjectionSignatureStatus inp.basedOnPrivateDocument inp.expressSignatureDenialStated v.status
        verdict := v }

/-- Icra memuru gec veya gecersiz bir itiraz uzerine hukuka aykiri olarak takibi
    durdurursa, alacaklinin `m. 16/2` kapsaminda suresiz sikayet (`nonPerformanceOfRight`)
    yolu acilir. -/
def creditorComplaintForUnlawfulStay (outcome : PaymentOrderObjectionOutcome)
    (officerStayedAnyway : Bool) : Option ComplaintGround :=
  if officerStayedAnyway && outcome.stayEffect == .notStayedTrackingContinuesUponCreditorRequest then
    some .nonPerformanceOfRight
  else
    none

/-- `2004 IIK m. 65/2` gecikmis itiraz basvuru mercii (yalniz icra mahkemesi yetkilidir). -/
inductive BelatedObjectionForum where
  | enforcementCourt
  | enforcementOffice
  deriving DecidableEq, Repr

/-- `2004 IIK m. 65/1-2` gecikmis itiraz basvuru esasi (basvuran duzeyi) girdisi. -/
structure BelatedObjectionApplicationInputM65 where
  forum                          : BelatedObjectionForum := .enforcementCourt
  /-- `m. 65/1`: borclunun kusuru olmaksizin bir mani sebebiyle suresinde itiraz
      edememesi (yargisal takdir / acik doku, varsayilan `.unknown`). -/
  faultlessImpediment            : TriBool := .unknown
  /-- `m. 65/2`: maninin kalktigi tarih. -/
  impedimentCessationDate        : SimpleDate
  /-- `m. 65/2`: gecikmis itirazin verildigi tarih. -/
  filingDate                     : SimpleDate
  /-- `m. 65/1`: paraya cevirme (satis) muamelesi tamamlandi mi? -/
  saleCompleted                  : Bool := false
  /-- `m. 65/2`: mazereti gosteren deliller basvuruya eklendi mi? -/
  excuseEvidenceAttached         : TriBool := .unknown
  /-- `m. 65/2`: itiraz sebepleri ve mustenidati (dayanaklari) bildirildi mi? -/
  objectionReasonsAndBasesStated : TriBool := .unknown
  /-- `m. 65/2`: durusmaya iliskin harc ve masraflar odendi mi? -/
  hearingFeeAndExpensesPaid      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 65/1-2` gecikmis itiraz basvuru esasi degerlendirme sonucu. -/
structure BelatedObjectionApplicationOutcomeM65 where
  effectiveDeadline : Option SimpleDate
  verdict           : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 65/1-2` basvuran duzeyi gecikmis itiraz esasi degerlendiricisi:
    - Gecersiz veya ters tarihlerde `effectiveDeadline = none` ve `.undet` doner.
    - Yetkili merci (`enforcementCourt`), satis tamamlanmamis olma (`m. 65/1`),
      3 gunluk sure (`m. 65/2`), kusursuz mani (`m. 65/1`) ve `m. 65/2` kapsamindaki
      uc zorunlu unsurun (`excuseEvidenceAttached`, `objectionReasonsAndBasesStated`,
      `hearingFeeAndExpensesPaid`) tamami `.yes` olmadan `.sat` uretmez. -/
def evalBelatedObjectionApplicationM65 (inp : BelatedObjectionApplicationInputM65) :
    BelatedObjectionApplicationOutcomeM65 :=
  if !(isValidSimpleDate inp.impedimentCessationDate && isValidSimpleDate inp.filingDate) then
    { effectiveDeadline := none
      verdict := Verdict.mkUndet (.missingFact "iik2004_m65_2_invalid_calendar_date") }
  else if !dateLe inp.impedimentCessationDate inp.filingDate then
    { effectiveDeadline := none
      verdict := Verdict.mkUndet (.missingFact "iik2004_m65_2_filing_before_impediment_cessation") }
  else
    let raw := iikRawDayDeadline inp.impedimentCessationDate 3
    let vForum :=
      match inp.forum with
      | .enforcementCourt  => Verdict.mkSat
      | .enforcementOffice => Verdict.mkViol "iik2004_m65_2_must_file_at_enforcement_court"
    let vSale :=
      if inp.saleCompleted then
        Verdict.mkViol "iik2004_m65_1_sale_already_completed"
      else
        Verdict.mkSat
    let vTime :=
      evalIikDatedBound inp.impedimentCessationDate inp.filingDate raw
        "iik2004_m65_2_invalid_calendar_date"
        "iik2004_m65_2_filing_before_impediment_cessation"
        "iik2004_m65_2_three_day_deadline_expired"
    let vExcuse :=
      match inp.faultlessImpediment with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m65_1_no_faultless_impediment"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m65_1_kusursuz_mani_takdiri"))
    let vEvidence :=
      match inp.excuseEvidenceAttached with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m65_2_excuse_evidence_not_attached"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_excuse_evidence_unknown")
    let vReasons :=
      match inp.objectionReasonsAndBasesStated with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m65_2_objection_reasons_and_bases_not_stated"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_objection_reasons_and_bases_unknown")
    let vFee :=
      match inp.hearingFeeAndExpensesPaid with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m65_2_hearing_fee_and_expenses_not_paid"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_hearing_fee_and_expenses_unknown")
    { effectiveDeadline := iikEffectiveDeadlineOpt inp.impedimentCessationDate raw
      verdict := Verdict.andAll [vForum, vSale, vTime, vExcuse, vEvidence, vReasons, vFee] }

/-- `2004 IIK m. 65/3-5` verilmis icra mahkemesi karari ve onceki haciz bilgisi. -/
structure BelatedObjectionCourtOrderM65 where
  /-- `m. 65/3`: icra mahkemesi takibin gecici olarak durdurulmasina karar verdi mi? -/
  courtInterimStayGranted    : Bool := false
  /-- `m. 65/4`: icra mahkemesi mazeretin kabulune karar verdi mi? -/
  courtAcceptedExcuse        : Bool := false
  /-- `m. 65/5`: kabul kararindan once borclunun mallarina haciz konulmus muydu? -/
  priorSeizureExists         : Bool := false
  /-- `m. 65/5`: mazeretin kabulu kararinin tefhim veya teblig tarihi. -/
  excuseAcceptanceNoticeDate : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- `2004 IIK m. 65/3-5` verilmis icra mahkemesi kararinin takip hukuku sonucu. -/
structure BelatedObjectionCourtOrderOutcomeM65 where
  /-- `m. 65/3-4`: mahkeme gecici durdurma vermisse veya mazereti kabul etmisse,
      basvuru oncesindeki takdir durumundan bagimsiz olarak takip durur. -/
  executionStayed                         : Bool
  /-- `m. 65/5`: onceki haciz varsa ve mazeret kabul edilmisse, haczin dusmemesi icin
      alacaklinin 7 gun icinde `m. 68` kaldirma veya `m. 67` iptal yoluna basvurmasi gerekir. -/
  seizurePreservationRequiredM65_5        : Bool
  /-- `m. 65/5`: gecerli tefhim/teblig tarihi varsa 7 gunluk haczi koruma son gunu. -/
  seizurePreservationDeadlineM65_5        : Option SimpleDate
  /-- `m. 65/5` 7 gunluk suresi yalniz onceki haczi ayakta tutmak icindir; alacaklinin
      `m. 67` (1 yil) ve `m. 68` (6 ay) hak dusurucu surelerini ortadan kaldirmaz. -/
  preservesM67OneYearAndM68SixMonthLimits : Bool
  deriving DecidableEq

/-- `2004 IIK m. 65/3-5` verilmis mahkeme karari etkisinin degerlendiricisi:
    `courtAcceptedExcuse = true` oldugunda `m. 65/4` uyarinca `executionStayed = true`
    kosulsuz olarak olusur; onceki haciz varsa `m. 65/5` 7 gunluk haczi koruma suresi
    ayrica hesaplanir ve `m. 67` / `m. 68` surelerinin sakli kaldigi kayda gecirilir. -/
def evalBelatedObjectionCourtOrderEffectM65 (ord : BelatedObjectionCourtOrderM65) :
    BelatedObjectionCourtOrderOutcomeM65 :=
  let stayed := ord.courtAcceptedExcuse || ord.courtInterimStayGranted
  let needsPreservation := ord.courtAcceptedExcuse && ord.priorSeizureExists
  let preservationDeadline : Option SimpleDate :=
    if needsPreservation then
      match ord.excuseAcceptanceNoticeDate with
      | some d => iikEffectiveDeadlineOpt d (iikRawDayDeadline d 7)
      | none   => none
    else
      none
  { executionStayed := stayed
    seizurePreservationRequiredM65_5 := needsPreservation
    seizurePreservationDeadlineM65_5 := preservationDeadline
    preservesM67OneYearAndM68SixMonthLimits := true }

/-- `2004 IIK m. 65` tam gecikmis itiraz girdisi (basvuru esasi + mahkeme karari katmani). -/
structure BelatedObjectionInputM65 where
  forum                          : BelatedObjectionForum := .enforcementCourt
  faultlessImpediment            : TriBool := .unknown
  impedimentCessationDate        : SimpleDate
  filingDate                     : SimpleDate
  saleCompleted                  : Bool := false
  excuseEvidenceAttached         : TriBool := .unknown
  objectionReasonsAndBasesStated : TriBool := .unknown
  hearingFeeAndExpensesPaid      : TriBool := .unknown
  courtInterimStayGranted        : Bool := false
  courtAcceptedExcuse            : Bool := false
  priorSeizureExists             : Bool := false
  excuseAcceptanceNoticeDate     : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- `2004 IIK m. 65` tam gecikmis itiraz sonucu. -/
structure BelatedObjectionOutcomeM65 where
  effectiveDeadline                       : Option SimpleDate
  /-- Verilmis icra mahkemesi karari (`m. 65/3-4`) uyarinca takibin durup durmadigi. -/
  executionStayed                         : Bool
  seizurePreservationRequiredM65_5        : Bool
  seizurePreservationDeadlineM65_5        : Option SimpleDate
  preservesM67OneYearAndM68SixMonthLimits : Bool
  /-- Basvuran duzeyindeki esasa iliskin `m. 65/1-2` degerlendirme hukmu. -/
  verdict                                 : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 65` gecikmis itiraz birlesik degerlendiricisi:
    basvuran duzeyi esasi (`evalBelatedObjectionApplicationM65`) ile verilmis
    icra mahkemesi karari etkisini (`evalBelatedObjectionCourtOrderEffectM65`)
    birbirine karistirmadan ayri ayri hesaplar. -/
def evalBelatedObjectionM65 (inp : BelatedObjectionInputM65) : BelatedObjectionOutcomeM65 :=
  let appRes := evalBelatedObjectionApplicationM65 {
    forum := inp.forum
    faultlessImpediment := inp.faultlessImpediment
    impedimentCessationDate := inp.impedimentCessationDate
    filingDate := inp.filingDate
    saleCompleted := inp.saleCompleted
    excuseEvidenceAttached := inp.excuseEvidenceAttached
    objectionReasonsAndBasesStated := inp.objectionReasonsAndBasesStated
    hearingFeeAndExpensesPaid := inp.hearingFeeAndExpensesPaid
  }
  let validatedAcceptanceNoticeDate : Option SimpleDate :=
    match inp.excuseAcceptanceNoticeDate with
    | some d =>
        if isValidSimpleDate inp.filingDate && isValidSimpleDate d && dateLe inp.filingDate d then
          some d
        else
          none
    | none => none
  let ordRes := evalBelatedObjectionCourtOrderEffectM65 {
    courtInterimStayGranted := inp.courtInterimStayGranted
    courtAcceptedExcuse := inp.courtAcceptedExcuse
    priorSeizureExists := inp.priorSeizureExists
    excuseAcceptanceNoticeDate := validatedAcceptanceNoticeDate
  }
  { effectiveDeadline := appRes.effectiveDeadline
    executionStayed := ordRes.executionStayed
    seizurePreservationRequiredM65_5 := ordRes.seizurePreservationRequiredM65_5
    seizurePreservationDeadlineM65_5 := ordRes.seizurePreservationDeadlineM65_5
    preservesM67OneYearAndM68SixMonthLimits := ordRes.preservesM67OneYearAndM68SixMonthLimits
    verdict := appRes.verdict }

/-! ### 4. Alt Sistem 3: Itirazin iptali, kaldirilmasi, menfi tespit ve istirdat
         (`2004 IIK m. 67, m. 68, m. 68/a, m. 69, m. 72`) -/

/-- `2004 IIK m. 67` itirazin iptali davasi ve icra inkar tazminati girdisi. -/
structure AnnulmentOfObjectionInputM67 where
  /-- Itirazin alacakliya teblig edildigi tarih (`m. 67/1`: 1 yillik sure baslangici). -/
  objectionServiceDate     : SimpleDate
  /-- Itirazin iptali davasinin acildigi tarih. -/
  filingDate               : SimpleDate
  /-- Itirazin haksizligi saptandi mi (`m. 67/2`)? -/
  objectionFoundUnjust     : TriBool := .unknown
  /-- Alacakli icra inkar tazminati talep etti mi (`m. 67/2`)? -/
  indemnityRequested       : Bool := false
  /-- Alacak likit (belirli veya belirlenebilir) mi (`m. 67/2`)? -/
  claimIsLiquid            : TriBool := .unknown
  /-- Itiraz eden veli, vasi veya mirasci mi (`m. 67/3`)? -/
  objectorIsGuardianOrHeir : Bool := false
  /-- Veli, vasi veya mirasci itirazinda kotuniyet ispatlandi mi (`m. 67/3`)? -/
  objectorBadFaith         : TriBool := .unknown
  /-- Hukmedilecek veya talep edilen icra inkar tazminati orani (`m. 67/2`: en az %20). -/
  proposedIndemnityPct     : Nat := 20
  deriving DecidableEq, Repr

/-- `2004 IIK m. 67` itirazin iptali sonucu. -/
structure AnnulmentOfObjectionOutcomeM67 where
  effectiveDeadline        : Option SimpleDate
  actionTimelinessVerdict  : Verdict
  /-- `m. 67/5`: 1 yillik hak dusurucu sure gecse dahi alacaklinin genel hukumlere
      gore alacak davasi acma hakki saklidir. -/
  generalDebtSuitPreserved : Bool
  indemnityVerdict         : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 67` itirazin iptali ve `m. 67/2-3` icra inkar tazminati degerlendiricisi. -/
def evalAnnulmentOfObjectionM67 (inp : AnnulmentOfObjectionInputM67) :
    AnnulmentOfObjectionOutcomeM67 :=
  let raw := iikRawMonthDeadline inp.objectionServiceDate 12
  let vAction :=
    evalIikDatedBound inp.objectionServiceDate inp.filingDate raw
      "iik2004_m67_1_invalid_calendar_date"
      "iik2004_m67_1_filing_before_objection_service"
      "iik2004_m67_1_one_year_deadline_expired"
  let vReq :=
    if inp.indemnityRequested then
      Verdict.mkSat
    else
      Verdict.mkViol "iik2004_m67_2_indemnity_not_requested"
  let vUnjust :=
    match inp.objectionFoundUnjust with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iik2004_m67_2_objection_not_unjust"
    | .unknown => Verdict.mkUndet (.missingFact "iik2004_m67_2_unjustness_unknown")
  let vLiquid :=
    match inp.claimIsLiquid with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iik2004_m67_2_claim_not_liquid"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m67_2_alacak_likitligi_takdiri"))
  let vRate :=
    if inp.proposedIndemnityPct ≥ 20 then
      Verdict.mkSat
    else
      Verdict.mkViol "iik2004_m67_2_indemnity_below_20_pct_floor"
  let vBadFaith :=
    if !inp.objectorIsGuardianOrHeir then
      Verdict.mkSat
    else
      match inp.objectorBadFaith with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iik2004_m67_3_guardian_or_heir_bad_faith_not_proven"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m67_3_guardian_or_heir_bad_faith_unknown")
  { effectiveDeadline := iikEffectiveDeadlineForPair inp.objectionServiceDate inp.filingDate raw
    actionTimelinessVerdict := vAction
    generalDebtSuitPreserved := true
    indemnityVerdict := Verdict.andAll [vAction, vReq, vUnjust, vLiquid, vRate, vBadFaith] }

/-- `2004 IIK m. 68/1` ve `m. 68/a` belge niteligi (`HGK E. 2017/730, K. 2019/466`
    ayrimiyla ozel kanunla `m. 68/1` sayilan resmi belgeler ile belirli para borcunu
    kayitsiz sartsiz gosteren genel resmi belgeler ayrilir). -/
inductive M68DocumentKind where
  /-- Imzasi ikrar edilmis adi senet (`m. 68/1`: ayrica borc ikrari icermesi sarttir). -/
  | admittedSignaturePrivateDoc
  /-- Imzasi noterlikce onayli senet (`m. 68/1`: ayrica borc ikrari icermesi sarttir). -/
  | notarizedDebtAcknowledgment
  /-- Ozel kanun hukmuyle dogrudan `IIK m. 68/1` belgesi niteligi taninmis resmi belge
      (`HGK E. 2017/730, K. 2019/466`: ozel kanuni dayanakla dogrudan yeterlidir). -/
  | officialDocumentStatutorilyQualified
  /-- Resmi daire veya yetkili makamlarin usulune gore verdikleri makbuz veya belge
      (`m. 68/1`, `HGK E. 2017/730, K. 2019/466`: belirli bir para borcunun kayitsiz
      sartsiz odenmesi gerektigini gostermelidir). -/
  | officialReceiptOrDocument
  /-- Imzasi borcluca acikca inkar edilmis adi senet (yalniz `m. 68/a` konusu olabilir). -/
  | deniedSignaturePrivateDoc
  /-- `m. 68/1` kapsamindaki nitelikli belgelerden olmayan belge. -/
  | nonQualifyingDocument
  deriving DecidableEq, Repr

/-- Itirazin kaldirilmasi istem turu (`m. 68` kesin vs. `m. 68/a` gecici). -/
inductive RemovalRequestKind where
  | definitiveM68
  | provisionalM68a
  deriving DecidableEq, Repr

/-- `2004 IIK m. 68` / `m. 68/a` itirazin kaldirilmasi girdisi. -/
structure ObjectionRemovalInput where
  requestKind                             : RemovalRequestKind
  documentKind                            : M68DocumentKind
  /-- Adi senede dayali takipte borclu imzayi ayrica ve acikca inkar etti mi (`m. 62/5`)? -/
  expressSignatureDenial                  : Bool := false
  /-- `m. 68/1`: belge kayitsiz sartsiz borc ikrari (`borc ikrarini iceren senet`)
      iceriyor mu? Varsayilan `.unknown` (kanitlanmadan `.sat` uretilmez). -/
  containsUnconditionalDebtAcknowledgment : TriBool := .unknown
  /-- Itirazin alacakliya teblig edildigi tarih (`m. 68/1`, `m. 68/a`: 6 aylik sure). -/
  objectionServiceDate                    : SimpleDate
  /-- Icra mahkemesine basvuru tarihi. -/
  filingDate                              : SimpleDate
  deriving DecidableEq, Repr

/-- `2004 IIK m. 68` / `m. 68/a` itirazin kaldirilmasi sonucu. -/
structure ObjectionRemovalOutcome where
  effectiveDeadline          : Option SimpleDate
  /-- Ne `m. 68` kesin kaldirma ne de `m. 68/a` gecici kaldirma karari maddi hukuk
      bakimindan kesin hukum (res judicata) teskil etmez. -/
  createsMaterialResJudicata : Bool
  verdict                    : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 68/1` borc ikrari icerigi denetimi. -/
def evalDebtAcknowledgmentContentM68 (ack : TriBool) : Verdict :=
  match ack with
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iik2004_m68_1_document_lacks_unconditional_debt_acknowledgment"
  | .unknown => Verdict.mkUndet (.missingFact "iik2004_m68_1_debt_acknowledgment_content_unknown")

/-- `2004 IIK m. 68` ve `m. 68/a` belge, imza inkari ve borc ikrari icerigi kapisi. -/
def evalRemovalDocumentGate (req : RemovalRequestKind) (doc : M68DocumentKind)
    (expressSigDenial : Bool) (debtAck : TriBool) : Verdict :=
  let signatureDeniedOnPrivateDoc :=
    (doc == .deniedSignaturePrivateDoc) ||
    (doc == .admittedSignaturePrivateDoc && expressSigDenial)
  match req with
  | .definitiveM68 =>
      if signatureDeniedOnPrivateDoc then
        Verdict.mkViol "iik2004_m68_definitive_removal_forbidden_on_denied_signature_use_m68a"
      else
        match doc with
        | .admittedSignaturePrivateDoc          => evalDebtAcknowledgmentContentM68 debtAck
        | .notarizedDebtAcknowledgment          => evalDebtAcknowledgmentContentM68 debtAck
        | .officialDocumentStatutorilyQualified => Verdict.mkSat
        | .officialReceiptOrDocument            => evalDebtAcknowledgmentContentM68 debtAck
        | .deniedSignaturePrivateDoc            =>
            Verdict.mkViol "iik2004_m68_definitive_removal_forbidden_on_denied_signature_use_m68a"
        | .nonQualifyingDocument                =>
            Verdict.mkViol "iik2004_m68_1_non_qualifying_document"
  | .provisionalM68a =>
      if signatureDeniedOnPrivateDoc then
        evalDebtAcknowledgmentContentM68 debtAck
      else
        match doc with
        | .nonQualifyingDocument =>
            Verdict.mkViol "iik2004_m68a_non_qualifying_document"
        | _ =>
            Verdict.mkViol "iik2004_m68a_requires_denied_signature_private_doc_use_m68"

/-- `2004 IIK m. 68 & m. 68/a` itirazin kaldirilmasi degerlendiricisi. -/
def evalObjectionRemoval (inp : ObjectionRemovalInput) : ObjectionRemovalOutcome :=
  let raw := iikRawMonthDeadline inp.objectionServiceDate 6
  let vTime :=
    evalIikDatedBound inp.objectionServiceDate inp.filingDate raw
      "iik2004_m68_invalid_calendar_date"
      "iik2004_m68_filing_before_objection_service"
      "iik2004_m68_six_month_deadline_expired"
  let vDoc :=
    evalRemovalDocumentGate inp.requestKind inp.documentKind
      inp.expressSignatureDenial inp.containsUnconditionalDebtAcknowledgment
  { effectiveDeadline := iikEffectiveDeadlineForPair inp.objectionServiceDate inp.filingDate raw
    createsMaterialResJudicata := false
    verdict := Verdict.and vTime vDoc }

/-- `2004 IIK m. 69/2` gecici kaldirma sonrasi borctan kurtulma davasi girdisi.
    Guvenli varsayilan: ilk durusmaya kadar teminat yatirilip yatirilmadigi belirtilmemisse
    `none` olarak kalir ve asla `.sat` uretmez (`.undet`). -/
structure ReleaseFromDebtSuitInputM69 where
  /-- Gecici kaldirma kararinin tefhim veya teblig tarihi (`m. 69/2`: 7 gunluk sure). -/
  provisionalRemovalNoticeDate       : SimpleDate
  /-- Borctan kurtulma davasinin acildigi tarih. -/
  filingDate                         : SimpleDate
  /-- Ilk durusma gunune kadar yatirilan teminat orani (`m. 69/2`: en az %15).
      `none` -> olgu bilinmiyor (`.undet`); `some p` -> `p >= 15` ise `.sat`, aksi `.viol`. -/
  securityPctDepositedByFirstHearing : Option Nat := none
  deriving DecidableEq, Repr

/-- `2004 IIK m. 69/2` borctan kurtulma davasi sonucu. -/
structure ReleaseFromDebtSuitOutcomeM69 where
  effectiveDeadline          : Option SimpleDate
  dismissedForSecurityOrTime : Bool
  verdict                    : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 69/2` borctan kurtulma davasi degerlendiricisi. -/
def evalReleaseFromDebtSuitM69 (inp : ReleaseFromDebtSuitInputM69) :
    ReleaseFromDebtSuitOutcomeM69 :=
  let raw := iikRawDayDeadline inp.provisionalRemovalNoticeDate 7
  let vTime :=
    evalIikDatedBound inp.provisionalRemovalNoticeDate inp.filingDate raw
      "iik2004_m69_2_invalid_calendar_date"
      "iik2004_m69_2_filing_before_notice"
      "iik2004_m69_2_seven_day_deadline_expired"
  let vSec :=
    match inp.securityPctDepositedByFirstHearing with
    | none =>
        Verdict.mkUndet (.missingFact "iik2004_m69_2_security_deposit_status_unknown")
    | some p =>
        if p ≥ 15 then
          Verdict.mkSat
        else
          Verdict.mkViol "iik2004_m69_2_security_15_pct_missing_suit_dismissed"
  let v := Verdict.and vTime vSec
  { effectiveDeadline := iikEffectiveDeadlineForPair inp.provisionalRemovalNoticeDate inp.filingDate raw
    dismissedForSecurityOrTime := v.status == .viol
    verdict := v }

/-- `2004 IIK m. 72/2-3` menfi tespit davasinin acilma zamani. -/
inductive NegativeDeclaratoryTiming where
  /-- Takipten ONCE acilan menfi tespit davasi (`m. 72/2`). -/
  | beforeTracking
  /-- Takipten SONRA acilan menfi tespit davasi (`m. 72/3`). -/
  | afterTracking
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/2-3` kapsaminda talep edilen ihtiyati tedbir turu. -/
inductive NegativeDeclaratoryInjunctionKind where
  /-- Icra takibinin durdurulmasi tedbiri (`m. 72/2`, takipten sonra KESIN YASAK). -/
  | stayTracking
  /-- Icra veznesindeki paranin alacakliya odenmemesi tedbiri (`m. 72/3`). -/
  | blockCashierDisbursementToCreditor
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/2-3` menfi tespit davasinda ihtiyati tedbir girdisi.
    Guvenli varsayilan: `securityPctOffered := none` (bilinmeden `.sat` uretilmez). -/
structure NegativeDeclaratoryInjunctionInputM72 where
  timing             : NegativeDeclaratoryTiming
  requestedMeasure   : NegativeDeclaratoryInjunctionKind
  /-- Teklif/depo edilen teminat orani (`m. 72/2` ve `m. 72/3`: en az %15). -/
  securityPctOffered : Option Nat := none
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/2-3` menfi tespit ihtiyati tedbir degerlendiricisi:
    - Takipten once (`m. 72/2`): %15+ teminatla takibin durdurulmasi tedbiri verilebilir.
    - Takipten sonra (`m. 72/3`): takibin durdurulmasina KESINLIKLE karar verilemez (`.viol`);
      yalnizca icra veznesindeki paranin alacakliya odenmemesi yonunde %15+ teminatli
      ihtiyati tedbir verilebilir.
    - Teminat orani belirtilmemisse (`none`), kapsam uygunsa `.undet` doner. -/
def evalNegativeDeclaratoryInjunctionM72 (inp : NegativeDeclaratoryInjunctionInputM72) : Verdict :=
  let vScope :=
    match inp.timing, inp.requestedMeasure with
    | .beforeTracking, .stayTracking =>
        Verdict.mkSat
    | .beforeTracking, .blockCashierDisbursementToCreditor =>
        Verdict.mkViol "iik2004_m72_2_no_enforcement_cashier_before_tracking"
    | .afterTracking, .stayTracking =>
        Verdict.mkViol "iik2004_m72_3_cannot_stay_tracking_after_tracking_started"
    | .afterTracking, .blockCashierDisbursementToCreditor =>
        Verdict.mkSat
  let vSec :=
    match inp.securityPctOffered with
    | none =>
        Verdict.mkUndet (.missingFact "iik2004_m72_security_pct_unknown")
    | some p =>
        if p ≥ 15 then
          Verdict.mkSat
        else
          Verdict.mkViol "iik2004_m72_security_below_15_pct_floor"
  Verdict.and vScope vSec

/-- `2004 IIK m. 72/5` menfi tespit davasinda borclu lehine hukum verilmesinin takibe etkisi girdisi:
    - Borclu lehine hukum verilmekle takip DERHAL durur (`m. 72/5` c. 1).
    - Icranin kismen veya tamamen eski hale iadesi ise ilamin KESINLESMESINE baglidir (`m. 72/5` c. 2). -/
structure NegativeDeclaratoryDebtorJudgmentInputM72_5 where
  judgmentForDebtorRendered : TriBool := .unknown
  judgmentFinalized         : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/5` icra etkisi siniflandirmasi. -/
inductive M72_5EnforcementEffect where
  | trackingStayedImmediatelyRestitutionAwaitsFinalization
  | trackingStayedAndRestoredToPriorState
  | trackingStayedImmediatelyFinalizationUnknown
  | noDebtorJudgmentEffect
  | undeterminedJudgmentStatus
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/5` menfi tespit borclu lehine hukum sonucu. -/
structure NegativeDeclaratoryDebtorJudgmentOutcomeM72_5 where
  effect                    : M72_5EnforcementEffect
  trackingStayedImmediately : Bool
  restoredToPriorState      : Bool
  verdict                   : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 72/5` borclu lehine hukum degerlendiricisi. -/
def evalNegativeDeclaratoryDebtorJudgmentM72_5
    (inp : NegativeDeclaratoryDebtorJudgmentInputM72_5) :
    NegativeDeclaratoryDebtorJudgmentOutcomeM72_5 :=
  match inp.judgmentForDebtorRendered with
  | .no =>
      { effect := .noDebtorJudgmentEffect
        trackingStayedImmediately := false
        restoredToPriorState := false
        verdict := Verdict.mkViol "iik2004_m72_5_no_judgment_for_debtor" }
  | .unknown =>
      { effect := .undeterminedJudgmentStatus
        trackingStayedImmediately := false
        restoredToPriorState := false
        verdict := Verdict.mkUndet (.missingFact "iik2004_m72_5_debtor_judgment_unknown") }
  | .yes =>
      match inp.judgmentFinalized with
      | .yes =>
          { effect := .trackingStayedAndRestoredToPriorState
            trackingStayedImmediately := true
            restoredToPriorState := true
            verdict := Verdict.mkSat }
      | .no =>
          { effect := .trackingStayedImmediatelyRestitutionAwaitsFinalization
            trackingStayedImmediately := true
            restoredToPriorState := false
            verdict := Verdict.mkSat }
      | .unknown =>
          { effect := .trackingStayedImmediatelyFinalizationUnknown
            trackingStayedImmediately := true
            restoredToPriorState := false
            verdict := Verdict.mkUndet (.missingFact "iik2004_m72_5_finalization_status_unknown") }

/-- `2004 IIK m. 72/7` istirdat (geri alma) davasi girdisi.
    Guvenli varsayilanlar: hem cebri icra tehdidi hem borclu olunmadigi olgusu `.unknown`. -/
structure RestitutionSuitInputM72 where
  /-- Borclu olunmayan paranin cebri icra tehdidi altinda tam olarak odendigi tarih. -/
  fullPaymentDate              : SimpleDate
  /-- Istirdat davasinin acildigi tarih (`m. 72/7`: 1 yillik hak dusurucu sure). -/
  filingDate                   : SimpleDate
  /-- Odeme cebri icra tehdidi altinda yapildi mi (`m. 72/7`)? -/
  paidUnderEnforcementCoercion : TriBool := .unknown
  /-- Borcun gercekte mevcut olmadigi olgusu (`m. 72/7`). -/
  debtDidNotExist              : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 72/7` istirdat davasi sonucu. -/
structure RestitutionSuitOutcomeM72 where
  effectiveDeadline : Option SimpleDate
  verdict           : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 72/7` istirdat davasi degerlendiricisi. -/
def evalRestitutionSuitM72 (inp : RestitutionSuitInputM72) : RestitutionSuitOutcomeM72 :=
  let raw := iikRawMonthDeadline inp.fullPaymentDate 12
  let vTime :=
    evalIikDatedBound inp.fullPaymentDate inp.filingDate raw
      "iik2004_m72_7_invalid_calendar_date"
      "iik2004_m72_7_filing_before_payment"
      "iik2004_m72_7_one_year_forfeiture_expired"
  let vCoercion :=
    match inp.paidUnderEnforcementCoercion with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iik2004_m72_7_not_paid_under_enforcement_coercion"
    | .unknown => Verdict.mkUndet (.missingFact "iik2004_m72_7_enforcement_coercion_unknown")
  let vNotOwed :=
    match inp.debtDidNotExist with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iik2004_m72_7_debt_existed"
    | .unknown => Verdict.mkUndet (.missingFact "iik2004_m72_7_non_indebtedness_unknown")
  { effectiveDeadline := iikEffectiveDeadlineForPair inp.fullPaymentDate inp.filingDate raw
    verdict := Verdict.andAll [vTime, vCoercion, vNotOwed] }

/-! ### 5. Alt Sistem 4: Haczedilmezlik, haline munasip ev ve onceden feragat yasagi
         (`2004 IIK m. 82 & m. 83/a`) -/

/-- Konutun fiili kullanim bicimi (`2004 IIK m. 82/1-12`):
    borclunun evde bizzat oturmasi sart degildir; kiraya verilmis veya ailece
    kullanilan konut da haline munasip ev korumasindan yararlanir. -/
inductive HomeOccupancyMode where
  | debtorResiding
  | rentedOutByDebtor
  | familyOccupied
  deriving DecidableEq, Repr

/-- `2004 IIK m. 82/1-12`, `m. 82/2` ve `m. 82/3` haline munasip ev haczedilmezlik sonucu. -/
inductive HomesteadSeizabilityDisposition where
  /-- Tam haczedilmezlik korumasi (`m. 82/1-12`). -/
  | fullyExemptNonSeizable
  /-- Kismi koruma (`m. 82/3`): kiymeti fazla olan ev satilir, haline munasip
      bir ev alabilecegi bedel borcluya birakilir, artani alacakliya odenir. -/
  | partialProtectionSellAndReturnModestSum
  /-- Haczedilebilir (istisna veya mesken niteliginin yoklugu). -/
  | seizable (reasonCode : String)
  /-- Acik doku (`qualifiesAsDebtorsHome = .unknown` veya `valueExceedsModestHomeNeed = .unknown`). -/
  | undeterminedOpenTexture
  deriving DecidableEq, Repr

/-- `2004 IIK m. 82/1-12, 2, 3` haline munasip ev haczedilmezlik girdisi.
    `qualifiesAsDebtorsHome` ile `valueExceedsModestHomeNeed` bilincli olarak ayrilmistir
    ve her ikisi de guvenli varsayilan olarak `.unknown` tasir: yuksek kiymetli mesken
    asla tam haczedilebilir olarak cokertilmez, `m. 82/3` kismi korumasina gider. -/
structure ModestHomeExemptionInputM82 where
  /-- Tasinmaz borclunun `m. 82/1-12` kapsamindaki meskeni (evi) niteligini tasiyor mu? -/
  qualifiesAsDebtorsHome     : TriBool := .unknown
  /-- `m. 82/3`: evin kiymeti borclunun haline munasip ev ihtiyacini asiyor mu? -/
  valueExceedsModestHomeNeed : TriBool := .unknown
  /-- Konutun fiili kullanim bicimi (koruma bakimindan ayrim yaratmaz). -/
  occupancy                  : HomeOccupancyMode := .debtorResiding
  /-- Bos arsa haczedildikten SONRA uzerine insa edilen yapi korunmaz. -/
  builtAfterSeizure          : Bool := false
  /-- `m. 82/2` istisnasi: borc bu evin satis bedelinden dogmussa ev haczedilebilir. -/
  debtIsPurchasePriceOfAsset : Bool := false
  deriving DecidableEq, Repr

/-- `2004 IIK m. 82` haline munasip ev degerlendirme sonucu. -/
structure ModestHomeExemptionOutcomeM82 where
  disposition : HomesteadSeizabilityDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 82/1-12, 2, 3` haline munasip ev haczedilmezlik degerlendiricisi. -/
def evalModestHomeExemptionM82 (inp : ModestHomeExemptionInputM82) :
    ModestHomeExemptionOutcomeM82 :=
  if inp.builtAfterSeizure then
    { disposition := .seizable "iik2004_m82_1_12_built_on_land_after_seizure_not_protected"
      verdict := Verdict.mkViol "iik2004_m82_1_12_built_on_land_after_seizure_not_protected" }
  else if inp.debtIsPurchasePriceOfAsset then
    { disposition := .seizable "iik2004_m82_2_purchase_price_debt_exception_seizable"
      verdict := Verdict.mkViol "iik2004_m82_2_purchase_price_debt_exception_seizable" }
  else
    match inp.qualifiesAsDebtorsHome with
    | .no =>
        { disposition := .seizable "iik2004_m82_1_12_not_debtors_home"
          verdict := Verdict.mkViol "iik2004_m82_1_12_not_debtors_home" }
    | .unknown =>
        { disposition := .undeterminedOpenTexture
          verdict := Verdict.mkUndet (.openTexture (.custom "iik2004_m82_1_12_mesken_niteligi_takdiri")) }
    | .yes =>
        match inp.valueExceedsModestHomeNeed with
        | .yes =>
            { disposition := .partialProtectionSellAndReturnModestSum
              verdict := Verdict.mkSat }
        | .no =>
            { disposition := .fullyExemptNonSeizable
              verdict := Verdict.mkSat }
        | .unknown =>
            { disposition := .undeterminedOpenTexture
              verdict := Verdict.mkUndet (.openTexture (.custom "iik2004_m82_3_haline_munasip_kiymet_takdiri")) }

/-- `2004 IIK m. 83/a` kapsamindaki haczedilmezlik kategorisi (`m. 82` veya `m. 83`). -/
inductive ExemptAssetCategory where
  | m82FullExemption (isModestHome : Bool := false)
  | m83PartialExemption
  deriving DecidableEq, Repr

/-- Haczedilmezlikten feragat/muvafakat zamani (`2004 IIK m. 83/a`). -/
inductive WaiverTimingM83a where
  /-- Hacizden ONCE yapilan feragat anlasmasi (`m. 83/a`: kesin gecersiz). -/
  | beforeSeizure
  /-- Haciz sirasinda veya hacizden SONRA borclunun muvafakati. -/
  | atOrAfterSeizure
  deriving DecidableEq, Repr

/-- `2004 IIK m. 83/a` haczedilmezlikten feragat girdisi.
    Guvenli varsayilan: `explicitPostSeizureConsent := .unknown` (asla varsayilan `true`/`.yes` olmaz). -/
structure ExemptionWaiverInputM83a where
  assetCategory              : ExemptAssetCategory
  timing                     : WaiverTimingM83a
  explicitPostSeizureConsent : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `2004 IIK m. 83/a` feragat gecerliligi karari. -/
inductive WaiverValidityDisposition where
  | absolutelyVoidM83a
  | validPostSeizureWaiver
  | invalidNoConsent
  | undeterminedConsent
  deriving DecidableEq, Repr

/-- `2004 IIK m. 83/a` feragat degerlendirme sonucu. -/
structure ExemptionWaiverOutcomeM83a where
  disposition : WaiverValidityDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- `2004 IIK m. 83/a` onceden feragat yasagi degerlendiricisi:
    `m. 82` ve `m. 83` kapsamindaki mallarin haczedilebilecegine dair hacizden ONCE
    yapilan her turlu anlasma tum okumalarda kesin olarak gecersizdir (`.viol`). -/
def evalExemptionWaiverM83a (_r : ExecutionReading) (inp : ExemptionWaiverInputM83a) :
    ExemptionWaiverOutcomeM83a :=
  match inp.timing with
  | .beforeSeizure =>
      { disposition := .absolutelyVoidM83a
        verdict := Verdict.mkViol "iik2004_m83a_prior_waiver_before_seizure_absolutely_void" }
  | .atOrAfterSeizure =>
      match inp.explicitPostSeizureConsent with
      | .yes =>
          { disposition := .validPostSeizureWaiver
            verdict := Verdict.mkSat }
      | .no =>
          { disposition := .invalidNoConsent
            verdict := Verdict.mkViol "iik2004_m83a_post_seizure_waiver_lacks_consent" }
      | .unknown =>
          { disposition := .undeterminedConsent
            verdict := Verdict.mkUndet (.missingFact "iik2004_m83a_post_seizure_consent_unknown") }

/-! ### Yardimci (private) cebir ve takvim koruma lemmalari -/

private theorem daysInMonth_ge_one (y m : Nat) : 1 ≤ daysInMonth y m := by
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => simp [daysInMonth]
  | 4 | 6 | 9 | 11 => simp [daysInMonth]
  | 2 => cases h : isLeapYear y <;> simp [daysInMonth, h]
  | 0 | _ + 13 => simp [daysInMonth]

private theorem isValidSimpleDate_nextDay (d : SimpleDate) (h : isValidSimpleDate d = true) :
    isValidSimpleDate (nextDay d) = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨⟨hM1, hM12⟩, hD1⟩, hDmax⟩⟩
  unfold nextDay
  dsimp only
  by_cases hlt : d.day < daysInMonth d.year d.month
  · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · by_cases hltM : d.month < 12
    · have hdim := daysInMonth_ge_one d.year (d.month + 1)
      simp only [hlt, hltM, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · have hdim := daysInMonth_ge_one (d.year + 1) 1
      simp only [hlt, hltM, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      omega

private theorem isValidSimpleDate_addDays (d : SimpleDate) (n : Nat)
    (h : isValidSimpleDate d = true) :
    isValidSimpleDate (addDays d n) = true := by
  induction n generalizing d with
  | zero => exact h
  | succ k ih => exact ih (nextDay d) (isValidSimpleDate_nextDay d h)

private theorem isValidSimpleDate_iikRawDayDeadline (d : SimpleDate) (n : Nat)
    (h : isValidSimpleDate d = true) :
    isValidSimpleDate (iikRawDayDeadline d n) = true :=
  isValidSimpleDate_addDays d n h

private theorem isValidSimpleDate_iikRawMonthDeadline (d : SimpleDate) (months : Nat)
    (h : isValidSimpleDate d = true) :
    isValidSimpleDate (iikRawMonthDeadline d months) = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨⟨_, _⟩, _⟩, _⟩⟩
  unfold iikRawMonthDeadline addMonthsClamped
  dsimp only
  have hMod : ((d.month - 1 + months) % 12) < 12 := Nat.mod_lt _ (by omega)
  have hDim := daysInMonth_ge_one (d.year + (d.month - 1 + months) / 12) ((d.month - 1 + months) % 12 + 1)
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩⟩
  · split
    · exact hDim
    · split
      · omega
      · rename_i hne
        simp only [beq_iff_eq] at hne
        omega
  · split
    · exact Nat.le_refl _
    · rename_i hnotgt
      split
      · exact hDim
      · omega

private theorem leapYearsBefore_succ (n : Nat) :
    leapYearsBefore n ≤ leapYearsBefore (n + 1) := by
  unfold leapYearsBefore
  cases n with
  | zero => decide
  | succ k =>
      dsimp only
      have h1 : k / 100 ≤ k / 4 := by omega
      have h2 : (k + 1) / 100 ≤ (k + 1) / 4 := by omega
      have h3 : (k + 1) / 100 - k / 100 ≤ (k + 1) / 4 - k / 4 := by omega
      omega

private theorem leapYearsBefore_mono {a b : Nat} (h : a ≤ b) :
    leapYearsBefore a ≤ leapYearsBefore b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (leapYearsBefore_succ _)

private theorem daysBeforeYear_step_ge (y1 y2 : Nat) (h1970 : 1970 ≤ y1) (hlt : y1 < y2) :
    daysBeforeYear y1 + 365 ≤ daysBeforeYear y2 := by
  unfold daysBeforeYear
  have h1 : leapYearsBefore 1970 ≤ leapYearsBefore y1 := leapYearsBefore_mono h1970
  have h2 : leapYearsBefore y1 ≤ leapYearsBefore y2 := leapYearsBefore_mono (Nat.le_of_lt hlt)
  split <;> split <;> omega

private theorem daysBeforeMonth_add_daysInMonth_le (y m : Nat) (hm1 : 1 ≤ m) (hm11 : m < 12) :
    daysBeforeMonth y m + daysInMonth y m ≤ daysBeforeMonth y (m + 1) := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hl : isLeapYear y <;> simp [daysBeforeMonth, daysInMonth, hl]

private theorem daysBeforeMonth_mono (y m1 m2 : Nat) (h1 : 1 ≤ m1) (hle : m1 ≤ m2) (h2 : m2 ≤ 12) :
    daysBeforeMonth y m1 ≤ daysBeforeMonth y m2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k hk ih =>
      have hk1 : 1 ≤ k := Nat.le_trans h1 hk
      have hk11 : k < 12 := Nat.lt_of_succ_le h2
      have hk12 : k ≤ 12 := Nat.le_of_lt hk11
      have hstep := daysBeforeMonth_add_daysInMonth_le y k hk1 hk11
      exact Nat.le_trans (ih hk12) (Nat.le_trans (Nat.le_add_right _ _) hstep)

private theorem daysBeforeMonth_plus_day_le_365 (y m day : Nat)
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) (hd : day ≤ daysInMonth y m) :
    daysBeforeMonth y m + (day - 1) ≤ 365 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
            m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hl : isLeapYear y <;> simp [daysBeforeMonth, daysInMonth, hl] at hd ⊢ <;> omega

private theorem toEpochDay_le_nextDay (d : SimpleDate) (h : isValidSimpleDate d = true) :
    toEpochDay d ≤ toEpochDay (nextDay d) := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨⟨hM1, hM12⟩, hD1⟩, hDmax⟩⟩
  unfold nextDay toEpochDay
  dsimp only
  by_cases hlt : d.day < daysInMonth d.year d.month
  · simp only [hlt, ↓reduceIte]
    omega
  · by_cases hltM : d.month < 12
    · simp only [hlt, hltM, ↓reduceIte]
      have hstep := daysBeforeMonth_add_daysInMonth_le d.year d.month hM1 hltM
      omega
    · simp only [hlt, hltM, ↓reduceIte]
      have hstepY := daysBeforeYear_step_ge d.year (d.year + 1) hY (by omega)
      have hbd := daysBeforeMonth_plus_day_le_365 d.year d.month d.day hM1 hM12 hDmax
      have hJan : daysBeforeMonth (d.year + 1) 1 = 0 := rfl
      rw [hJan]
      omega

private theorem toEpochDay_le_addDays (d : SimpleDate) (n : Nat) (h : isValidSimpleDate d = true) :
    toEpochDay d ≤ toEpochDay (addDays d n) := by
  induction n generalizing d with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      exact Nat.le_trans (toEpochDay_le_nextDay d h) (ih (nextDay d) (isValidSimpleDate_nextDay d h))

private theorem dateLe_iikRawDayDeadline (d : SimpleDate) (n : Nat) (h : isValidSimpleDate d = true) :
    dateLe d (iikRawDayDeadline d n) = true := by
  unfold dateLe iikRawDayDeadline
  exact decide_eq_true (toEpochDay_le_addDays d n h)

private theorem dateLe_iikRawMonthDeadline (d : SimpleDate) (months : Nat)
    (h : isValidSimpleDate d = true) :
    dateLe d (iikRawMonthDeadline d months) = true := by
  unfold isValidSimpleDate TrLaw.TextReader.isValidCalendarDate at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hY, ⟨⟨⟨hM1, hM12⟩, hD1⟩, hDmax⟩⟩
  unfold dateLe iikRawMonthDeadline addMonthsClamped toEpochDay
  dsimp only
  refine decide_eq_true ?_
  by_cases hYgt : d.year < d.year + (d.month - 1 + months) / 12
  · have hstepY := daysBeforeYear_step_ge d.year (d.year + (d.month - 1 + months) / 12) hY hYgt
    have hbd := daysBeforeMonth_plus_day_le_365 d.year d.month d.day hM1 hM12 hDmax
    omega
  · have hDiv0 : (d.month - 1 + months) / 12 = 0 := by omega
    have hModLt : d.month - 1 + months < 12 := by omega
    have hModEq : (d.month - 1 + months) % 12 = d.month - 1 + months := Nat.mod_eq_of_lt hModLt
    simp only [hDiv0, Nat.add_zero, hModEq]
    by_cases hMgt : d.month < d.month - 1 + months + 1
    · have hstep1 := daysBeforeMonth_add_daysInMonth_le d.year d.month hM1 (by omega)
      have hstep2 := daysBeforeMonth_mono d.year (d.month + 1) (d.month - 1 + months + 1)
        (by omega) (by omega) (by omega)
      omega
    · have hM0 : months = 0 := by omega
      have hMeq : d.month - 1 + months + 1 = d.month := by omega
      rw [hMeq]
      have hNotGt : ¬ (d.day > daysInMonth d.year d.month) := by omega
      have hNe0 : (d.day == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simp only [hNotGt, ↓reduceIte, hNe0]
      exact Nat.le_refl _

private theorem status_and_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_viol_of_left {a b : Verdict}
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_viol_of_right {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases hsa : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_right_undet_ne_sat {a b : Verdict}
    (hb : b.status = .undet) :
    (Verdict.and a b).status ≠ .sat := by
  cases hsa : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_left_ne_sat {a b : Verdict}
    (ha : a.status ≠ .sat) :
    (Verdict.and a b).status ≠ .sat := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem evalIikDeadlineBound_ne_conf (f r : SimpleDate) (code : String) :
    (evalIikDeadlineBound f r code).status ≠ .conf := by
  unfold evalIikDeadlineBound
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

private theorem evalIikDatedBound_ne_conf (s f r : SimpleDate) (c1 c2 c3 : String) :
    (evalIikDatedBound s f r c1 c2 c3).status ≠ .conf := by
  unfold evalIikDatedBound
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · exact evalIikDeadlineBound_ne_conf f r c3

private theorem evalObjectionForum_ne_conf (r : ExecutionReading) (forum : ObjectionFilingForum) :
    (evalObjectionForum r forum).status ≠ .conf := by
  unfold evalObjectionForum
  cases forum with
  | trackingEnforcementOffice => simp [Verdict.mkSat]
  | otherEnforcementOffice => simp [Verdict.mkSat]
  | enforcementCourt =>
      cases r.courtFiledObjectionMode <;> simp [Verdict.mkViol, Verdict.mkSat]

private theorem evalObjectionScope_ne_conf (scope : ObjectionScope) :
    (evalObjectionScope scope).status ≠ .conf := by
  cases scope with
  | fullDebt => simp [evalObjectionScope, Verdict.mkSat]
  | partialDebt spec =>
      cases h1 : spec.amountSpecified <;> cases h2 : spec.scopeCihetSpecified <;>
        simp [evalObjectionScope, h1, h2, Verdict.mkSat, Verdict.mkViol]

private theorem evalDebtAcknowledgmentContentM68_ne_conf (ack : TriBool) :
    (evalDebtAcknowledgmentContentM68 ack).status ≠ .conf := by
  cases ack <;> simp [evalDebtAcknowledgmentContentM68, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalRemovalDocumentGate_ne_conf (req : RemovalRequestKind)
    (doc : M68DocumentKind) (sig : Bool) (ack : TriBool) :
    (evalRemovalDocumentGate req doc sig ack).status ≠ .conf := by
  cases req <;> cases doc <;> cases sig <;> cases ack <;>
    simp [evalRemovalDocumentGate, evalDebtAcknowledgmentContentM68,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem objection_stay_of_viol (r : ExecutionReading) (inp : PaymentOrderObjectionInput)
    (hDates : checkPaymentOrderDates inp.noticeStatus inp.filingDate = none)
    (hv : (evalPaymentOrderObjection r inp).verdict.status = .viol) :
    (evalPaymentOrderObjection r inp).stayEffect = .notStayedTrackingContinuesUponCreditorRequest := by
  unfold evalPaymentOrderObjection at hv ⊢
  rw [hDates] at hv ⊢
  dsimp only at hv ⊢
  rw [hv]

private theorem release_dismissed_of_viol (inp : ReleaseFromDebtSuitInputM69)
    (hv : (evalReleaseFromDebtSuitM69 inp).verdict.status = .viol) :
    (evalReleaseFromDebtSuitM69 inp).dismissedForSecurityOrTime = true := by
  unfold evalReleaseFromDebtSuitM69 at hv ⊢
  dsimp only at hv ⊢
  rw [hv]
  rfl

private theorem m65_app_pieces_ne_conf (inp : BelatedObjectionApplicationInputM65) :
    (match inp.forum with
      | .enforcementCourt => Verdict.mkSat
      | .enforcementOffice => Verdict.mkViol "iik2004_m65_2_must_file_at_enforcement_court").status ≠ .conf ∧
    (if inp.saleCompleted then Verdict.mkViol "iik2004_m65_1_sale_already_completed" else Verdict.mkSat).status ≠ .conf ∧
    (evalIikDatedBound inp.impedimentCessationDate inp.filingDate
      (iikRawDayDeadline inp.impedimentCessationDate 3)
      "iik2004_m65_2_invalid_calendar_date"
      "iik2004_m65_2_filing_before_impediment_cessation"
      "iik2004_m65_2_three_day_deadline_expired").status ≠ .conf ∧
    (match inp.faultlessImpediment with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_1_no_faultless_impediment"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m65_1_kusursuz_mani_takdiri"))).status ≠ .conf ∧
    (match inp.excuseEvidenceAttached with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_excuse_evidence_not_attached"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_excuse_evidence_unknown")).status ≠ .conf ∧
    (match inp.objectionReasonsAndBasesStated with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_objection_reasons_and_bases_not_stated"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_objection_reasons_and_bases_unknown")).status ≠ .conf ∧
    (match inp.hearingFeeAndExpensesPaid with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_hearing_fee_and_expenses_not_paid"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_hearing_fee_and_expenses_unknown")).status ≠ .conf := by
  refine ⟨?_, ?_, evalIikDatedBound_ne_conf _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · cases inp.forum <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.saleCompleted <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.faultlessImpediment <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.excuseEvidenceAttached <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.objectionReasonsAndBasesStated <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.hearingFeeAndExpensesPaid <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-! ### 6. Makine-Kanitli Evrensel ve Hedefli Teoremler (Sifir Acik Kanit) -/

/-! #### 6.A. Ortak `m. 19` sure, hafta/gun aritmetigi ve takvim kapsami teoremleri -/

/-- `isValidSimpleDate` yili 0 olan sozde tarihleri ve 29 Subat 2026'yi reddeder. -/
theorem isValidSimpleDate_rejects_year_zero_and_feb29_2026 :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    isValidSimpleDate ⟨2026, 2, 29⟩ = false ∧
    isValidSimpleDate ⟨2026, 4, 1⟩ = true := by
  decide

/-- Gecerli takvim tarihlerinde (`1970 <= year`) `filingDate <= nextBusinessDay rawDeadline`
    oldugunda sure kesinlikle korunmustur (`.sat`). -/
theorem iik_deadline_bound_sat_when_le_next_business_day
    (filingDate rawDeadline : SimpleDate) (code : String)
    (hValidF : isValidSimpleDate filingDate = true)
    (hValidR : isValidSimpleDate rawDeadline = true)
    (hLe : dateLe filingDate (nextBusinessDay rawDeadline) = true) :
    (evalIikDeadlineBound filingDate rawDeadline code).status = .sat := by
  simp [evalIikDeadlineBound, hValidF, hValidR, hLe, Verdict.mkSat]

/-- Gecerli takvim tarihlerinde son gun asilmis ve 2020-2035 dini tatil takvimi
    dogrulanmissa hak dusumu kesin `.viol` olur. -/
theorem iik_deadline_bound_viol_when_after_and_verified
    (filingDate rawDeadline : SimpleDate) (code : String)
    (hValidF : isValidSimpleDate filingDate = true)
    (hValidR : isValidSimpleDate rawDeadline = true)
    (hAfter : dateLe filingDate (nextBusinessDay rawDeadline) = false)
    (hEve : dateLe filingDate (latestReadingBusinessDay rawDeadline) = false)
    (hCov : nextBusinessDayCalendarStatus rawDeadline = .verified2020_2035) :
    (evalIikDeadlineBound filingDate rawDeadline code).status = .viol := by
  simp [evalIikDeadlineBound, hValidF, hValidR, hAfter, hEve, hCov, Verdict.mkViol]

/-- Gecerli takvim tarihlerinde 2020-2035 dini tatil takvimi kapsami disindaki sure
    asimlarinda sahte `.viol` degil, `.undet` uretilir. -/
theorem iik_deadline_bound_undet_when_out_of_calendar_range
    (filingDate rawDeadline : SimpleDate) (code : String)
    (hValidF : isValidSimpleDate filingDate = true)
    (hValidR : isValidSimpleDate rawDeadline = true)
    (hAfter : dateLe filingDate (nextBusinessDay rawDeadline) = false)
    (hOut : nextBusinessDayCalendarStatus rawDeadline = .outOfReligiousCalendarRange) :
    (evalIikDeadlineBound filingDate rawDeadline code).status = .undet := by
  cases hEve : dateLe filingDate
      (latestReadingBusinessDay rawDeadline) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalIikDeadlineBound, hValidF, hValidR, hAfter, hOut, Verdict.mkUndet]

/-- Gecersiz veya 1970 oncesi tarihte `evalIikDeadlineBound` dogrudan cagrildiginda dahi
    asla `.sat` veya `.viol` uretmez (`.undet`). -/
theorem iik_deadline_bound_invalid_or_pre1970_always_undet
    (f r : SimpleDate) (code : String)
    (hBad : isValidSimpleDate f = false ∨ isValidSimpleDate r = false) :
    (evalIikDeadlineBound f r code).status = .undet := by
  rcases hBad with hf | hr
  · simp [evalIikDeadlineBound, hf, Verdict.mkUndet]
  · cases isValidSimpleDate f <;> simp [evalIikDeadlineBound, hr, Verdict.mkUndet]

/-- Regresyon (B3 alt islev): `evalIikDeadlineBound` 1969 tarihli girdiyle dogrudan
    cagrildiginda sahte `.sat` yerine `.undet` doner. -/
theorem iik_deadline_bound_pre1970_direct_regression :
    (evalIikDeadlineBound ⟨1969, 4, 2⟩ ⟨1969, 4, 8⟩ "late").status = .undet ∧
    (evalIikDeadlineBound ⟨1970, 4, 2⟩ ⟨1969, 4, 8⟩ "late").status = .undet := by
  decide

/-- Gecersiz baslangic, basvuru veya ham son gun tarihinde `evalIikDatedBound` asla
    `.sat` veya `.viol` uretmez (`.undet`). -/
theorem iik_dated_bound_invalid_date_undet
    (s f r : SimpleDate) (c1 c2 c3 : String)
    (hBad : isValidSimpleDate s = false ∨ isValidSimpleDate f = false ∨ isValidSimpleDate r = false) :
    (evalIikDatedBound s f r c1 c2 c3).status = .undet := by
  rcases hBad with hs | hf | hr
  · simp [evalIikDatedBound, hs, Verdict.mkUndet]
  · cases isValidSimpleDate s <;> simp [evalIikDatedBound, hf, Verdict.mkUndet]
  · cases isValidSimpleDate s <;> cases isValidSimpleDate f <;>
      simp [evalIikDatedBound, hr, Verdict.mkUndet]

/-- Regresyon (M7): `evalIikDatedBound` dogrudan `rawDeadline := 2026-02-29` ile cagrildiginda
    `.undet` doner ve asla `.sat` uretmez. -/
theorem iik_dated_bound_feb29_raw_deadline_undet_never_sat :
    let res := evalIikDatedBound ⟨2026, 2, 20⟩ ⟨2026, 2, 25⟩ ⟨2026, 2, 29⟩
      "inv" "ord" "exp"
    res.status = .undet ∧ res.status ≠ .sat := by
  decide

/-- Kronolojik olarak baslangictan onceki basvuru tarihinde `evalIikDatedBound` `.undet` doner. -/
theorem iik_dated_bound_chronology_violation_undet
    (s f r : SimpleDate) (c1 c2 c3 : String)
    (hOrd : dateLe s f = false) :
    (evalIikDatedBound s f r c1 c2 c3).status = .undet := by
  cases hs : isValidSimpleDate s <;> cases hf : isValidSimpleDate f <;>
    cases hr : isValidSimpleDate r <;>
    simp [evalIikDatedBound, hs, hf, hr, hOrd, Verdict.mkUndet]

/-- `m. 19/2` (7499/1): 1 haftalik sure her tarih icin 7 gunluk sureyle ozdestir. -/
theorem iik_raw_week_deadline_one_week_eq_seven_days (d : SimpleDate) :
    iikRawWeekDeadline d 1 = iikRawDayDeadline d 7 := by
  simp [iikRawWeekDeadline, iikRawDayDeadline]

/-- `m. 19/2` (7499/1): somut takvim dogrulamasi, hafta bazli sureler tam olarak 7*k gun
    ilerler ve ayni haftanin gunune denk gelir (ay ve artik yil gecisleri dahil). -/
theorem iik_raw_week_deadline_concrete_calendar_same_weekday :
    iikRawWeekDeadline ⟨2026, 4, 1⟩ 1 = ⟨2026, 4, 8⟩ ∧
    dayOfWeek (iikRawWeekDeadline ⟨2026, 4, 1⟩ 1) = dayOfWeek ⟨2026, 4, 1⟩ ∧
    iikRawWeekDeadline ⟨2026, 4, 1⟩ 2 = ⟨2026, 4, 15⟩ ∧
    dayOfWeek (iikRawWeekDeadline ⟨2026, 4, 1⟩ 2) = dayOfWeek ⟨2026, 4, 1⟩ ∧
    iikRawWeekDeadline ⟨2026, 1, 28⟩ 1 = ⟨2026, 2, 4⟩ ∧
    dayOfWeek (iikRawWeekDeadline ⟨2026, 1, 28⟩ 1) = dayOfWeek ⟨2026, 1, 28⟩ ∧
    iikRawWeekDeadline ⟨2024, 2, 25⟩ 1 = ⟨2024, 3, 3⟩ ∧
    dayOfWeek (iikRawWeekDeadline ⟨2024, 2, 25⟩ 1) = dayOfWeek ⟨2024, 2, 25⟩ := by
  decide

/-- `m. 19/1`: 3 gunluk ve 7 gunluk surelerin somut takvim ilerlemesi dogrulamasi
    (normal gunler, ay sonu, artik olmayan Subat, artik Subat ve yil gecisi). -/
theorem iik_raw_day_deadline_concrete_calendar_advancement :
    iikRawDayDeadline ⟨2026, 4, 1⟩ 7 = ⟨2026, 4, 8⟩ ∧
    iikRawDayDeadline ⟨2026, 4, 28⟩ 7 = ⟨2026, 5, 5⟩ ∧
    iikRawDayDeadline ⟨2026, 2, 25⟩ 7 = ⟨2026, 3, 4⟩ ∧
    iikRawDayDeadline ⟨2024, 2, 25⟩ 7 = ⟨2024, 3, 3⟩ ∧
    iikRawDayDeadline ⟨2026, 4, 1⟩ 3 = ⟨2026, 4, 4⟩ ∧
    iikRawDayDeadline ⟨2026, 12, 30⟩ 3 = ⟨2027, 1, 2⟩ := by
  decide

/-! #### 6.B. Alt Sistem 1: Sikayet (`2004 IIK m. 16 & m. 19`) teoremleri -/

/-- Kamu duzenine aykirilik sikayet sebebi ictihadi kurumsal onculdur (`PremiseKind.institutional`). -/
theorem m16_public_order_complaint_premise_is_institutional :
    ComplaintGround.publicOrderViolation.premiseKind = .institutional := rfl

/-- Kanun metnindeki dort sikayet sebebi metinsel onculdur (`PremiseKind.textual`). -/
theorem m16_statutory_grounds_premise_are_textual :
    ComplaintGround.illegality.premiseKind = .textual ∧
    ComplaintGround.inappropriateness.premiseKind = .textual ∧
    ComplaintGround.nonPerformanceOfRight.premiseKind = .textual ∧
    ComplaintGround.unjustifiedDelay.premiseKind = .textual := by
  decide

/-- Evrensel tarih guvencesi (B3): `m. 16` sikayetinde sebep suresiz veya kamu duzeni olsa
    dahi gecersiz ya da ters tarihler HER HALDE `.undet` doner ve son gun uretmez. -/
theorem m16_invalid_or_inverted_dates_always_undet (inp : EnforcementComplaintInput)
    (hBad : isValidSimpleDate inp.learningDate = false ∨
            isValidSimpleDate inp.filingDate = false ∨
            dateLe inp.learningDate inp.filingDate = false) :
    (evalEnforcementComplaint inp).verdict.status = .undet ∧
    (evalEnforcementComplaint inp).effectiveDeadline = none := by
  unfold evalEnforcementComplaint
  rcases hBad with hl | hf | ho
  · simp [hl, Verdict.mkUndet]
  · cases isValidSimpleDate inp.learningDate <;> simp [hf, Verdict.mkUndet]
  · cases isValidSimpleDate inp.learningDate <;> cases isValidSimpleDate inp.filingDate <;>
      simp [ho, Verdict.mkUndet]

/-- Regresyon (B3): suresiz kamu duzeni sikayetinde dahi `2026-02-29` veya ogrenmeden once
    basvuru `.undet` doner, asla `.sat` uretmez. -/
theorem m16_unlimited_public_order_feb29_or_inverted_never_sat :
    let badFeb29 := evalEnforcementComplaint {
      ground := .publicOrderViolation,
      courtReservedMatter := false,
      learningDate := ⟨2026, 2, 29⟩,
      filingDate := ⟨2026, 4, 1⟩
    }
    let badInverted := evalEnforcementComplaint {
      ground := .publicOrderViolation,
      courtReservedMatter := false,
      learningDate := ⟨2026, 4, 10⟩,
      filingDate := ⟨2026, 4, 1⟩
    }
    let badYearZero := evalEnforcementComplaint {
      ground := .nonPerformanceOfRight,
      courtReservedMatter := false,
      learningDate := ⟨0, 1, 1⟩,
      filingDate := ⟨2026, 4, 1⟩
    }
    badFeb29.verdict.status = .undet ∧ badFeb29.verdict.status ≠ .sat ∧
    badInverted.verdict.status = .undet ∧ badInverted.verdict.status ≠ .sat ∧
    badYearZero.verdict.status = .undet ∧ badYearZero.verdict.status ≠ .sat := by
  decide

/-- Suresiz sikayet sebepleri (`m. 16/2` ve kamu duzenine aykirilik), gecerli ve sirali
    tarihlerle genel mahkemeye birakilan husus engeli olmadikca gecen sure ne olursa
    olsun asla sureye takilmaz (`.sat`). -/
theorem m16_unlimited_grounds_never_time_barred (inp : EnforcementComplaintInput)
    (hValidL : isValidSimpleDate inp.learningDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.learningDate inp.filingDate = true)
    (hUnlim : inp.ground.isUnlimitedTime = true)
    (hScope : inp.courtReservedMatter = false) :
    (evalEnforcementComplaint inp).verdict.status = .sat ∧
    (evalEnforcementComplaint inp).effectiveDeadline = none := by
  simp [evalEnforcementComplaint, hValidL, hValidF, hOrd, hUnlim, hScope,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 16/2`: bir hakkin yerine getirilmemesi sebebi gecerli ve sirali tarihlerde suresizdir. -/
theorem m16_non_performance_of_right_unlimited (l f : SimpleDate)
    (hValidL : isValidSimpleDate l = true)
    (hValidF : isValidSimpleDate f = true)
    (hOrd : dateLe l f = true) :
    (evalEnforcementComplaint {
      ground := .nonPerformanceOfRight,
      courtReservedMatter := false,
      learningDate := l,
      filingDate := f
    }).verdict.status = .sat := by
  exact (m16_unlimited_grounds_never_time_barred _ hValidL hValidF hOrd rfl rfl).1

/-- `m. 16/2`: sebepsiz suruncemede birakma sebebi gecerli ve sirali tarihlerde suresizdir. -/
theorem m16_unjustified_delay_unlimited (l f : SimpleDate)
    (hValidL : isValidSimpleDate l = true)
    (hValidF : isValidSimpleDate f = true)
    (hOrd : dateLe l f = true) :
    (evalEnforcementComplaint {
      ground := .unjustifiedDelay,
      courtReservedMatter := false,
      learningDate := l,
      filingDate := f
    }).verdict.status = .sat := by
  exact (m16_unlimited_grounds_never_time_barred _ hValidL hValidF hOrd rfl rfl).1

/-- Kamu duzenine aykirilik sebebi gecerli ve sirali tarihlerde suresizdir ve kurumsal oncul tasir. -/
theorem m16_public_order_violation_unlimited (l f : SimpleDate)
    (hValidL : isValidSimpleDate l = true)
    (hValidF : isValidSimpleDate f = true)
    (hOrd : dateLe l f = true) :
    let res := evalEnforcementComplaint {
      ground := .publicOrderViolation,
      courtReservedMatter := false,
      learningDate := l,
      filingDate := f
    }
    res.verdict.status = .sat ∧ res.premiseKind = .institutional := by
  refine ⟨(m16_unlimited_grounds_never_time_barred _ hValidL hValidF hOrd rfl rfl).1, ?_⟩
  simp [evalEnforcementComplaint, hValidL, hValidF, hOrd, ComplaintGround.premiseKind]

/-- `m. 16/1` acilis cumlesi: gecerli ve sirali tarihlerde kanunun hallini genel mahkemeye
    biraktigi hususlar suresiz sebep ileri surulse dahi sikayet yoluyla cozulemez (`.viol`). -/
theorem m16_court_reserved_matter_always_viol (inp : EnforcementComplaintInput)
    (hValidL : isValidSimpleDate inp.learningDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.learningDate inp.filingDate = true)
    (hRes : inp.courtReservedMatter = true) :
    (evalEnforcementComplaint inp).verdict.status = .viol := by
  unfold evalEnforcementComplaint
  simp only [hValidL, hValidF, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd, hRes]
  apply status_and_viol_of_left rfl
  cases inp.ground.isUnlimitedTime
  · exact evalIikDatedBound_ne_conf _ _ _ _ _ _
  · simp [Verdict.mkSat]

/-- Genel 7 gunluk sikayet sebeplerinde suresinde yapilan basvuru `.sat` doner. -/
theorem m16_standard_ground_timely_sat (inp : EnforcementComplaintInput)
    (hStd : inp.ground.isUnlimitedTime = false)
    (hScope : inp.courtReservedMatter = false)
    (hValidL : isValidSimpleDate inp.learningDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.learningDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.learningDate 7)) = true) :
    (evalEnforcementComplaint inp).verdict.status = .sat := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.learningDate 7 hValidL
  have hRawOrd := dateLe_iikRawDayDeadline inp.learningDate 7 hValidL
  simp [evalEnforcementComplaint, hStd, hScope, evalIikDatedBound,
    hValidL, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hTimely,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- Genel 7 gunluk sikayet sebeplerinde 2020-2035 kapsaminda sure asimi kesin `.viol` doner. -/
theorem m16_standard_ground_late_verified_viol (inp : EnforcementComplaintInput)
    (hStd : inp.ground.isUnlimitedTime = false)
    (hScope : inp.courtReservedMatter = false)
    (hValidL : isValidSimpleDate inp.learningDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.learningDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.learningDate 7)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawDayDeadline inp.learningDate 7)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawDayDeadline inp.learningDate 7) = .verified2020_2035) :
    (evalEnforcementComplaint inp).verdict.status = .viol := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.learningDate 7 hValidL
  have hRawOrd := dateLe_iikRawDayDeadline inp.learningDate 7 hValidL
  simp [evalEnforcementComplaint, hStd, hScope, evalIikDatedBound,
    hValidL, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hLate, hEve, hCov,
    Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- Genel 7 gunluk sikayette 2020-2035 dini tatil tablosu disinda kalan sure asiminda
    sahte `.viol` uretilmez, `.undet` korunur. -/
theorem m16_standard_ground_out_of_coverage_never_false_viol (inp : EnforcementComplaintInput)
    (hStd : inp.ground.isUnlimitedTime = false)
    (hScope : inp.courtReservedMatter = false)
    (hValidL : isValidSimpleDate inp.learningDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.learningDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.learningDate 7)) = false)
    (hOut : nextBusinessDayCalendarStatus (iikRawDayDeadline inp.learningDate 7) = .outOfReligiousCalendarRange) :
    (evalEnforcementComplaint inp).verdict.status = .undet := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.learningDate 7 hValidL
  have hRawOrd := dateLe_iikRawDayDeadline inp.learningDate 7 hValidL
  cases hEve : dateLe inp.filingDate
      (latestReadingBusinessDay (iikRawDayDeadline inp.learningDate 7)) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalEnforcementComplaint, hStd, hScope, evalIikDatedBound,
      hValidL, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hLate, hOut,
      Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-! #### 6.C. Alt Sistem 2: Odeme emrine itiraz ve gecikmis itiraz (`m. 62, 65, 66`) teoremleri -/

/-- Evrensel tarih guvencesi (B3): `checkPaymentOrderDates` hata verdiginde (gecersiz
    veya ters tarih), `notYetServed` ve `informalLearningOnly` dahil hicbir dalda `.sat`
    veya `.stayedEntirely` uretilmez; `clockStarted = false` ve `effectiveDeadline = none`. -/
theorem m62_invalid_or_inverted_dates_always_undet_never_stayed
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput) (errCode : String)
    (hBad : checkPaymentOrderDates inp.noticeStatus inp.filingDate = some errCode) :
    let res := evalPaymentOrderObjection r inp
    res.verdict.status = .undet ∧
    res.stayEffect = .stayUndetermined ∧
    res.clockStarted = false ∧
    res.effectiveDeadline = none := by
  simp [evalPaymentOrderObjection, hBad, Verdict.mkUndet]

/-- Regresyon (B3 + Minor #2): `notYetServed`, `informalLearningOnly` ve `formalService`
    dallarinda `2026-02-29` veya ters tarihle asla `.sat` / `.stayedEntirely` uretilmez ve
    gecersiz teblig tarihinde `clockStarted = false`, `effectiveDeadline = none` olur. -/
theorem m62_feb29_and_inverted_dates_regression_never_sat_or_stayed :
    let rNotServed := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .notYetServed,
      filingDate := ⟨2026, 2, 29⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }
    let rInformalBadDate := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .informalLearningOnly ⟨2026, 2, 29⟩,
      filingDate := ⟨2026, 4, 1⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }
    let rInformalInverted := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .informalLearningOnly ⟨2026, 4, 10⟩,
      filingDate := ⟨2026, 4, 1⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }
    let rFormalBadService := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .formalService ⟨2026, 2, 29⟩,
      filingDate := ⟨2026, 3, 2⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }
    rNotServed.verdict.status = .undet ∧ rNotServed.stayEffect = .stayUndetermined ∧
    rInformalBadDate.verdict.status = .undet ∧ rInformalBadDate.stayEffect = .stayUndetermined ∧
    rInformalInverted.verdict.status = .undet ∧ rInformalInverted.stayEffect = .stayUndetermined ∧
    rFormalBadService.verdict.status = .undet ∧ rFormalBadService.stayEffect = .stayUndetermined ∧
    rFormalBadService.clockStarted = false ∧ rFormalBadService.effectiveDeadline = none ∧
    PaymentOrderNoticeStatus.clockStarted (.formalService ⟨2026, 2, 29⟩) = false := by
  decide

/-- `m. 62/1`: haciz tutanagi veya haricen ogrenme 7 gunluk itiraz suresini baslatmaz;
    gecerli ve sirali tarihlerle yetkili mercide yapilan tam borc itirazi sureye takilmaz. -/
theorem m62_informal_learning_never_starts_clock
    (r : ExecutionReading) (learned filing : SimpleDate) (based sig : Bool)
    (hValidL : isValidSimpleDate learned = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe learned filing = true) :
    let res := evalPaymentOrderObjection r {
      noticeStatus := .informalLearningOnly learned,
      filingDate := filing,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt,
      basedOnPrivateDocument := based,
      expressSignatureDenialStated := sig
    }
    res.clockStarted = false ∧
    res.effectiveDeadline = none ∧
    res.verdict.status = .sat ∧
    res.stayEffect = .stayedEntirely := by
  simp [evalPaymentOrderObjection, checkPaymentOrderDates, hValidL, hValidF, hOrd,
    evalObjectionForum, evalObjectionScope, PaymentOrderNoticeStatus.clockStarted,
    Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- Henuz resmi tebligat yapilmadiginda 7 gunluk itiraz suresi baslamamistir. -/
theorem m62_not_yet_served_never_starts_clock (r : ExecutionReading)
    (inp : PaymentOrderObjectionInput) (h : inp.noticeStatus = .notYetServed) :
    (evalPaymentOrderObjection r inp).clockStarted = false ∧
    (evalPaymentOrderObjection r inp).effectiveDeadline = none := by
  unfold evalPaymentOrderObjection
  cases hc : checkPaymentOrderDates inp.noticeStatus inp.filingDate with
  | some err => simp
  | none => simp [h, PaymentOrderNoticeStatus.clockStarted]

/-- `m. 62/1` c. 1: takibin yapildigi icra dairesine itiraz tum okumalarda gecerlidir. -/
theorem m62_tracking_office_valid_all_readings (r : ExecutionReading) :
    evalObjectionForum r .trackingEnforcementOffice = Verdict.mkSat := rfl

/-- `m. 62/1` c. 2: baska yer icra dairesine yapilan itiraz tum okumalarda gecerlidir. -/
theorem m62_other_enforcement_office_valid_all_readings (r : ExecutionReading) :
    evalObjectionForum r .otherEnforcementOffice = Verdict.mkSat := rfl

/-- Guncel Yargitay okumasinda (`r_currentYargitay`) gecerli ve sirali tarihlerle icra
    mahkemesine yapilan odeme emri itirazi gecersizdir (`.viol`) ve icra takibini durdurmaz. -/
theorem m62_court_filed_objection_strict_yargitay_invalid_no_stay
    (inp : PaymentOrderObjectionInput)
    (hDates : checkPaymentOrderDates inp.noticeStatus inp.filingDate = none)
    (hForum : inp.forum = .enforcementCourt) :
    (evalPaymentOrderObjection r_currentYargitay inp).verdict.status = .viol ∧
    (evalPaymentOrderObjection r_currentYargitay inp).stayEffect =
      .notStayedTrackingContinuesUponCreditorRequest := by
  have hv : (evalPaymentOrderObjection r_currentYargitay inp).verdict.status = .viol := by
    unfold evalPaymentOrderObjection
    rw [hDates]
    simp only [hForum, evalObjectionForum, r_currentYargitay, Verdict.andAll, List.foldl]
    have hScope := evalObjectionScope_ne_conf inp.scope
    have hTime : (match inp.noticeStatus with
      | .formalService serviceDate =>
          evalIikDatedBound serviceDate inp.filingDate (iikRawDayDeadline serviceDate 7)
            "iik2004_m62_1_invalid_calendar_date"
            "iik2004_m62_1_filing_before_service"
            "iik2004_m62_1_seven_day_objection_deadline_expired"
      | .informalLearningOnly _ => Verdict.mkSat
      | .notYetServed => Verdict.mkSat).status ≠ .conf := by
      cases inp.noticeStatus
      · exact evalIikDatedBound_ne_conf _ _ _ _ _ _
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    have h1 := status_and_viol_of_left
      (a := Verdict.mkViol "iik2004_m62_1_objection_to_enforcement_court_invalid")
      (b := evalObjectionScope inp.scope) rfl hScope
    exact status_and_viol_of_left h1 hTime
  exact ⟨hv, objection_stay_of_viol _ inp hDates hv⟩

/-- Duyarlilik tanigi (`ExecutionReading.courtFiledObjectionMode`): suresinde ve tam borca
    iliskin olarak icra mahkemesine verilen ayni dilekce, `r_currentYargitay` okumasinda
    `.viol` / durmama, `r_legacyForwarding` okumasinda `.sat` / tam durma uretir. -/
theorem m62_court_filed_objection_sensitivity_witness :
    let inp : PaymentOrderObjectionInput := {
      noticeStatus := .formalService ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 6⟩,
      forum := .enforcementCourt,
      scope := .fullDebt
    }
    let resStrict := evalPaymentOrderObjection r_currentYargitay inp
    let resLegacy := evalPaymentOrderObjection r_legacyForwarding inp
    resStrict.verdict.status = .viol ∧
    resStrict.stayEffect = .notStayedTrackingContinuesUponCreditorRequest ∧
    resLegacy.verdict.status = .sat ∧
    resLegacy.stayEffect = .stayedEntirely := by
  decide

/-- `m. 62/4` (B1): kismi itirazda yalniz miktar (`amountSpecified = false`) eksikse
    (cihet belirtilmis olsa dahi) itiraz edilmemis sayilir; `.viol` ve takip durmaz. -/
theorem m62_4_partial_objection_missing_amount_alone_deemed_not_made
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput) (cihet : Bool)
    (hDates : checkPaymentOrderDates inp.noticeStatus inp.filingDate = none)
    (hScope : inp.scope = .partialDebt { amountSpecified := false, scopeCihetSpecified := cihet }) :
    (evalPaymentOrderObjection r inp).verdict.status = .viol ∧
    (evalPaymentOrderObjection r inp).stayEffect =
      .notStayedTrackingContinuesUponCreditorRequest := by
  have hv : (evalPaymentOrderObjection r inp).verdict.status = .viol := by
    unfold evalPaymentOrderObjection
    rw [hDates]
    simp only [hScope, Verdict.andAll, List.foldl]
    have hForum := evalObjectionForum_ne_conf r inp.forum
    have hScopeViol : (evalObjectionScope
        (.partialDebt { amountSpecified := false, scopeCihetSpecified := cihet })).status = .viol := by
      cases cihet <;> simp [evalObjectionScope, Verdict.mkViol]
    have hTime : (match inp.noticeStatus with
      | .formalService serviceDate =>
          evalIikDatedBound serviceDate inp.filingDate (iikRawDayDeadline serviceDate 7)
            "iik2004_m62_1_invalid_calendar_date"
            "iik2004_m62_1_filing_before_service"
            "iik2004_m62_1_seven_day_objection_deadline_expired"
      | .informalLearningOnly _ => Verdict.mkSat
      | .notYetServed => Verdict.mkSat).status ≠ .conf := by
      cases inp.noticeStatus
      · exact evalIikDatedBound_ne_conf _ _ _ _ _ _
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    have h1 := status_and_viol_of_right hForum hScopeViol
    exact status_and_viol_of_left h1 hTime
  exact ⟨hv, objection_stay_of_viol _ inp hDates hv⟩

/-- `m. 62/4` (B1): kismi itirazda yalniz cihet (`scopeCihetSpecified = false`) eksikse
    (miktar belirtilmis olsa dahi) itiraz edilmemis sayilir; `.viol` ve takip durmaz. -/
theorem m62_4_partial_objection_missing_cihet_alone_deemed_not_made
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput) (amount : Bool)
    (hDates : checkPaymentOrderDates inp.noticeStatus inp.filingDate = none)
    (hScope : inp.scope = .partialDebt { amountSpecified := amount, scopeCihetSpecified := false }) :
    (evalPaymentOrderObjection r inp).verdict.status = .viol ∧
    (evalPaymentOrderObjection r inp).stayEffect =
      .notStayedTrackingContinuesUponCreditorRequest := by
  have hv : (evalPaymentOrderObjection r inp).verdict.status = .viol := by
    unfold evalPaymentOrderObjection
    rw [hDates]
    simp only [hScope, Verdict.andAll, List.foldl]
    have hForum := evalObjectionForum_ne_conf r inp.forum
    have hScopeViol : (evalObjectionScope
        (.partialDebt { amountSpecified := amount, scopeCihetSpecified := false })).status = .viol := by
      cases amount <;> simp [evalObjectionScope, Verdict.mkViol]
    have hTime : (match inp.noticeStatus with
      | .formalService serviceDate =>
          evalIikDatedBound serviceDate inp.filingDate (iikRawDayDeadline serviceDate 7)
            "iik2004_m62_1_invalid_calendar_date"
            "iik2004_m62_1_filing_before_service"
            "iik2004_m62_1_seven_day_objection_deadline_expired"
      | .informalLearningOnly _ => Verdict.mkSat
      | .notYetServed => Verdict.mkSat).status ≠ .conf := by
      cases inp.noticeStatus
      · exact evalIikDatedBound_ne_conf _ _ _ _ _ _
      · simp [Verdict.mkSat]
      · simp [Verdict.mkSat]
    have h1 := status_and_viol_of_right hForum hScopeViol
    exact status_and_viol_of_left h1 hTime
  exact ⟨hv, objection_stay_of_viol _ inp hDates hv⟩

/-- `m. 62/4 & m. 66/1` (B1): hem miktari hem ciheti acikca gosterilen suresinde kismi
    itiraz takibi yalnizca itiraz edilen kisim icin durdurur (`stayedOnlyForContestedPart`). -/
theorem m62_4_m66_1_partial_objection_specified_stays_only_contested
    (r : ExecutionReading) (service filing : SimpleDate)
    (hValidS : isValidSimpleDate service = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe service filing = true)
    (hTimely : dateLe filing (nextBusinessDay (iikRawDayDeadline service 7)) = true) :
    let res := evalPaymentOrderObjection r {
      noticeStatus := .formalService service,
      filingDate := filing,
      forum := .trackingEnforcementOffice,
      scope := .partialDebt { amountSpecified := true, scopeCihetSpecified := true }
    }
    res.verdict.status = .sat ∧ res.stayEffect = .stayedOnlyForContestedPart := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline service 7 hValidS
  have hRawOrd := dateLe_iikRawDayDeadline service 7 hValidS
  simp [evalPaymentOrderObjection, checkPaymentOrderDates, evalObjectionForum, evalObjectionScope,
    evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hTimely,
    Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 62/5`: adi senede dayali takipte gecerli/suresinde (`.sat`) bir itirazda imza
    ayrica ve acikca inkar edilmedikce takip hukuku bakimindan ikrar edilmis sayilir. -/
theorem m62_5_private_doc_without_express_denial_signature_admitted
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput)
    (hSat : (evalPaymentOrderObjection r inp).verdict.status = .sat)
    (hDoc : inp.basedOnPrivateDocument = true)
    (hNoDenial : inp.expressSignatureDenialStated = false) :
    (evalPaymentOrderObjection r inp).signatureStatus = .deemedAdmittedForExecutionM62_5 := by
  unfold evalPaymentOrderObjection at hSat ⊢
  cases hc : checkPaymentOrderDates inp.noticeStatus inp.filingDate with
  | some err =>
      rw [hc] at hSat
      simp [Verdict.mkUndet] at hSat
  | none =>
      rw [hc] at hSat
      dsimp only at hSat ⊢
      simp [evalObjectionSignatureStatus, hDoc, hNoDenial, hSat]

/-- `m. 62/5`: adi senede dayali takipte gecerli/suresinde (`.sat`) bir itirazda imza
    ayrica ve acikca inkar edildiginde aktif imza inkari kayda gecer. -/
theorem m62_5_private_doc_with_express_denial_signature_denied
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput)
    (hSat : (evalPaymentOrderObjection r inp).verdict.status = .sat)
    (hDoc : inp.basedOnPrivateDocument = true)
    (hDenial : inp.expressSignatureDenialStated = true) :
    (evalPaymentOrderObjection r inp).signatureStatus = .deniedExpresslyAndSeparately := by
  unfold evalPaymentOrderObjection at hSat ⊢
  cases hc : checkPaymentOrderDates inp.noticeStatus inp.filingDate with
  | some err =>
      rw [hc] at hSat
      simp [Verdict.mkUndet] at hSat
  | none =>
      rw [hc] at hSat
      dsimp only at hSat ⊢
      simp [evalObjectionSignatureStatus, hDoc, hDenial, hSat]

/-- Evrensel guvence (M3): gecersiz veya belirsiz (`verdict.status ≠ .sat`) bir itirazda
    imza inkar beyani yapilmis olsa dahi asla aktif `.deniedExpresslyAndSeparately` sonucu dogmaz. -/
theorem m62_5_invalid_or_undetermined_objection_never_active_signature_denial
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput)
    (hNotSat : (evalPaymentOrderObjection r inp).verdict.status ≠ .sat) :
    (evalPaymentOrderObjection r inp).signatureStatus ≠ .deniedExpresslyAndSeparately := by
  unfold evalPaymentOrderObjection at hNotSat ⊢
  cases hc : checkPaymentOrderDates inp.noticeStatus inp.filingDate with
  | some err =>
      cases inp.basedOnPrivateDocument <;> simp [evalObjectionSignatureStatus]
  | none =>
      rw [hc] at hNotSat
      dsimp only at hNotSat ⊢
      cases inp.basedOnPrivateDocument
      · simp [evalObjectionSignatureStatus]
      · cases hst : (Verdict.andAll _).status
        · exact absurd hst hNotSat
        · simp [evalObjectionSignatureStatus]
        · simp [evalObjectionSignatureStatus]
        · simp [evalObjectionSignatureStatus]

/-- Regresyon (M3): 2026-04-01 teblig -> 2026-04-10 gec itirazda imza acikca inkar
    edilmis olsa dahi (`rawSignatureDenialStated = true`), itiraz gecersiz oldugundan
    `signatureStatus = .ineffectiveDueToInvalidObjection` doner (asla `.deniedExpresslyAndSeparately`). -/
theorem m62_5_late_objection_april1_to_april10_signature_denial_ineffective :
    let res := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .formalService ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 10⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt,
      basedOnPrivateDocument := true,
      expressSignatureDenialStated := true
    }
    res.verdict.status = .viol ∧
    res.stayEffect = .notStayedTrackingContinuesUponCreditorRequest ∧
    res.rawSignatureDenialStated = true ∧
    res.signatureStatus = .ineffectiveDueToInvalidObjection ∧
    res.signatureStatus ≠ .deniedExpresslyAndSeparately := by
  decide

/-- `m. 66/1`: 2020-2035 kapsaminda 7 gunluk sure gectikten sonra yapilan itiraz tum
    okumalarda gecersizdir (`.viol`) ve takibi ASLA durdurmaz (takip alacaklinin
    talebi uzerine devam eder). -/
theorem m66_1_late_objection_never_stays_all_readings
    (r : ExecutionReading) (inp : PaymentOrderObjectionInput) (service : SimpleDate)
    (hNotice : inp.noticeStatus = .formalService service)
    (hValidS : isValidSimpleDate service = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe service inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline service 7)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawDayDeadline service 7)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawDayDeadline service 7) = .verified2020_2035) :
    (evalPaymentOrderObjection r inp).verdict.status = .viol ∧
    (evalPaymentOrderObjection r inp).stayEffect =
      .notStayedTrackingContinuesUponCreditorRequest := by
  have hDates : checkPaymentOrderDates inp.noticeStatus inp.filingDate = none := by
    simp [checkPaymentOrderDates, hNotice, hValidS, hValidF, hOrd]
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline service 7 hValidS
  have hRawOrd := dateLe_iikRawDayDeadline service 7 hValidS
  have hv : (evalPaymentOrderObjection r inp).verdict.status = .viol := by
    unfold evalPaymentOrderObjection
    rw [hDates]
    simp only [hNotice, Verdict.andAll, List.foldl]
    have h12 : (Verdict.and (evalObjectionForum r inp.forum) (evalObjectionScope inp.scope)).status ≠ .conf :=
      status_and_ne_conf (evalObjectionForum_ne_conf r inp.forum) (evalObjectionScope_ne_conf inp.scope)
    have hTimeViol : (evalIikDatedBound service inp.filingDate (iikRawDayDeadline service 7)
        "iik2004_m62_1_invalid_calendar_date"
        "iik2004_m62_1_filing_before_service"
        "iik2004_m62_1_seven_day_objection_deadline_expired").status = .viol := by
      simp [evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
        evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
    exact status_and_viol_of_right h12 hTimeViol
  exact ⟨hv, objection_stay_of_viol _ inp hDates hv⟩

/-- Icra memuru gec/gecersiz itiraz uzerine hukuka aykiri olarak takibi durdurursa,
    alacakli icin `m. 16/2` suresiz sikayet (`nonPerformanceOfRight`) hakki dogar. -/
theorem m66_1_unlawful_officer_stay_triggers_m16_2_unlimited_complaint
    (out : PaymentOrderObjectionOutcome)
    (hNoStay : out.stayEffect = .notStayedTrackingContinuesUponCreditorRequest) :
    creditorComplaintForUnlawfulStay out true = some .nonPerformanceOfRight ∧
    ComplaintGround.nonPerformanceOfRight.isUnlimitedTime = true := by
  simp [creditorComplaintForUnlawfulStay, hNoStay, ComplaintGround.isUnlimitedTime]

/-- `m. 65/4` (B2): icra mahkemesi mazeretin kabulune karar verdiginde (`courtAcceptedExcuse = true`),
    basvuru oncesindeki `faultlessImpediment` veya `courtInterimStayGranted` degerinden
    tamamen bagimsiz olarak takip kosulsuz durur (`executionStayed = true`). -/
theorem m65_4_court_accepted_excuse_unconditionally_stays
    (inp : BelatedObjectionInputM65)
    (hAccepted : inp.courtAcceptedExcuse = true) :
    (evalBelatedObjectionM65 inp).executionStayed = true := by
  simp [evalBelatedObjectionM65, evalBelatedObjectionCourtOrderEffectM65, hAccepted]

/-- Regresyon (B2 karsi-ornegi): `faultlessImpediment := .unknown`, `courtAcceptedExcuse := true`,
    `courtInterimStayGranted := false` durumunda basvuru duzeyi esasi `.undet` kalirken,
    verilmis mahkeme karari geregi `executionStayed = true` olur. -/
theorem m65_4_unknown_impediment_court_accepted_stays_without_interim :
    let res := evalBelatedObjectionM65 {
      forum := .enforcementCourt,
      faultlessImpediment := .unknown,
      impedimentCessationDate := ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 3⟩,
      saleCompleted := false,
      excuseEvidenceAttached := .yes,
      objectionReasonsAndBasesStated := .yes,
      hearingFeeAndExpensesPaid := .yes,
      courtInterimStayGranted := false,
      courtAcceptedExcuse := true
    }
    res.verdict.status = .undet ∧ res.executionStayed = true := by
  decide

/-- `m. 65/5` (B2): mazeretin kabulunden once haciz konulmus ve kabul kararinin tefhim/teblig
    tarihi gecerliyse, alacakli icin 7 gunluk haczi koruma suresi kayda gecer; ancak bu
    sure `m. 67` (1 yil) ve `m. 68` (6 ay) surelerini ortadan kaldirmaz. -/
theorem m65_5_prior_seizure_sets_seven_day_preservation_deadline :
    let res := evalBelatedObjectionM65 {
      forum := .enforcementCourt,
      faultlessImpediment := .unknown,
      impedimentCessationDate := ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 3⟩,
      courtAcceptedExcuse := true,
      priorSeizureExists := true,
      excuseAcceptanceNoticeDate := some ⟨2026, 4, 6⟩
    }
    res.executionStayed = true ∧
    res.seizurePreservationRequiredM65_5 = true ∧
    res.seizurePreservationDeadlineM65_5 = some ⟨2026, 4, 13⟩ ∧
    res.preservesM67OneYearAndM68SixMonthLimits = true := by
  decide

/-- `m. 65/3-4`: gecikmis itiraz basvurusu tek basina (mahkemenin gecici durdurma veya
    mazereti kabul karari olmadan) takibi ASLA durdurmaz. -/
theorem m65_belated_objection_filing_alone_never_stays (inp : BelatedObjectionInputM65)
    (hNoInterim : inp.courtInterimStayGranted = false)
    (hNoAccept : inp.courtAcceptedExcuse = false) :
    (evalBelatedObjectionM65 inp).executionStayed = false := by
  simp [evalBelatedObjectionM65, evalBelatedObjectionCourtOrderEffectM65, hNoInterim, hNoAccept]

/-- `m. 65/2`: gecerli ve sirali tarihlerle icra dairesine yapilan gecikmis itiraz basvurusu
    kesin gecersizdir (`.viol`). -/
theorem m65_belated_objection_at_enforcement_office_application_viol
    (inp : BelatedObjectionApplicationInputM65)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hForum : inp.forum = .enforcementOffice) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .viol := by
  unfold evalBelatedObjectionApplicationM65
  simp only [hValidC, hValidF, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd, hForum, Verdict.andAll, List.foldl]
  rcases m65_app_pieces_ne_conf inp with ⟨_, hSale, hTime, hExc, hEv, hReas, hFee⟩
  have h1 := status_and_viol_of_left
    (a := Verdict.mkViol "iik2004_m65_2_must_file_at_enforcement_court") rfl hSale
  have h2 := status_and_viol_of_left h1 hTime
  have h3 := status_and_viol_of_left h2 hExc
  have h4 := status_and_viol_of_left h3 hEv
  have h5 := status_and_viol_of_left h4 hReas
  exact status_and_viol_of_left h5 hFee

/-- `m. 65/1`: gecerli ve sirali tarihlerle paraya cevirme tamamlandiktan sonra yapilan
    gecikmis itiraz basvurusu kesin gecersizdir (`.viol`). -/
theorem m65_belated_objection_after_sale_completed_application_viol
    (inp : BelatedObjectionApplicationInputM65)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hSale : inp.saleCompleted = true) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .viol := by
  unfold evalBelatedObjectionApplicationM65
  simp only [hValidC, hValidF, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd, hSale, Verdict.andAll, List.foldl]
  rcases m65_app_pieces_ne_conf inp with ⟨hForum, _, hTime, hExc, hEv, hReas, hFee⟩
  have h1 := status_and_viol_of_right hForum
    (b := Verdict.mkViol "iik2004_m65_1_sale_already_completed") rfl
  have h2 := status_and_viol_of_left h1 hTime
  have h3 := status_and_viol_of_left h2 hExc
  have h4 := status_and_viol_of_left h3 hEv
  have h5 := status_and_viol_of_left h4 hReas
  exact status_and_viol_of_left h5 hFee

/-- `m. 65/2` (M2): gecikmis itirazda mazeret delili, itiraz sebepleri/mustenidati veya
    durusma harc-masraflarindan herhangi biri `.no` ise basvuru `.viol` ile reddedilir. -/
theorem m65_2_missing_mandatory_element_viol
    (inp : BelatedObjectionApplicationInputM65)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hMiss : inp.excuseEvidenceAttached = .no ∨
             inp.objectionReasonsAndBasesStated = .no ∨
             inp.hearingFeeAndExpensesPaid = .no) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .viol := by
  unfold evalBelatedObjectionApplicationM65
  simp only [hValidC, hValidF, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd, Verdict.andAll, List.foldl]
  rcases m65_app_pieces_ne_conf inp with ⟨hForum, hSale, hTime, hExc, hEv, hReas, hFee⟩
  have h1 := status_and_ne_conf hForum hSale
  have h2 := status_and_ne_conf h1 hTime
  have h3 := status_and_ne_conf h2 hExc
  rcases hMiss with hE | hR | hF
  · have hEvViol : (match inp.excuseEvidenceAttached with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_excuse_evidence_not_attached"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_excuse_evidence_unknown")).status = .viol := by
      simp [hE, Verdict.mkViol]
    have h4 := status_and_viol_of_right h3 hEvViol
    have h5 := status_and_viol_of_left h4 hReas
    exact status_and_viol_of_left h5 hFee
  · have h4 := status_and_ne_conf h3 hEv
    have hReasViol : (match inp.objectionReasonsAndBasesStated with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_objection_reasons_and_bases_not_stated"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_objection_reasons_and_bases_unknown")).status = .viol := by
      simp [hR, Verdict.mkViol]
    have h5 := status_and_viol_of_right h4 hReasViol
    exact status_and_viol_of_left h5 hFee
  · have h4 := status_and_ne_conf h3 hEv
    have h5 := status_and_ne_conf h4 hReas
    have hFeeViol : (match inp.hearingFeeAndExpensesPaid with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m65_2_hearing_fee_and_expenses_not_paid"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m65_2_hearing_fee_and_expenses_unknown")).status = .viol := by
      simp [hF, Verdict.mkViol]
    exact status_and_viol_of_right h5 hFeeViol

/-- `m. 65/2` (M2): zorunlu uc unsurdan herhangi biri `.unknown` iken basvuru asla `.sat` olmaz. -/
theorem m65_2_unknown_mandatory_element_never_sat
    (inp : BelatedObjectionApplicationInputM65)
    (hUnk : inp.excuseEvidenceAttached = .unknown ∨
            inp.objectionReasonsAndBasesStated = .unknown ∨
            inp.hearingFeeAndExpensesPaid = .unknown) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status ≠ .sat := by
  unfold evalBelatedObjectionApplicationM65
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · simp only [Verdict.andAll, List.foldl]
      rcases hUnk with hE | hR | hF
      · exact status_and_left_ne_sat (status_and_left_ne_sat
          (status_and_right_undet_ne_sat (by simp [hE, Verdict.mkUndet])))
      · exact status_and_left_ne_sat
          (status_and_right_undet_ne_sat (by simp [hR, Verdict.mkUndet]))
      · exact status_and_right_undet_ne_sat (by simp [hF, Verdict.mkUndet])

/-- `m. 65/1-2`: tum zorunlu unsurlar `.yes` ve 3 gunluk sure icindeyken basvuru `.sat` doner. -/
theorem m65_2_all_mandatory_elements_yes_timely_sat
    (inp : BelatedObjectionApplicationInputM65)
    (hForum : inp.forum = .enforcementCourt)
    (hSale : inp.saleCompleted = false)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.impedimentCessationDate 3)) = true)
    (hExc : inp.faultlessImpediment = .yes)
    (hEv : inp.excuseEvidenceAttached = .yes)
    (hReas : inp.objectionReasonsAndBasesStated = .yes)
    (hFee : inp.hearingFeeAndExpensesPaid = .yes) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .sat := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  have hRawOrd := dateLe_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  simp [evalBelatedObjectionApplicationM65, hForum, hSale, evalIikDatedBound,
    hValidC, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hTimely,
    hExc, hEv, hReas, hFee, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 65/1`: kusursuz mani unsuru `.unknown` kaldiginda (diger sartlar tamken) acik doku `.undet` korunur. -/
theorem m65_belated_objection_unknown_impediment_preserves_undet
    (inp : BelatedObjectionApplicationInputM65)
    (hForum : inp.forum = .enforcementCourt)
    (hSale : inp.saleCompleted = false)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.impedimentCessationDate 3)) = true)
    (hUnk : inp.faultlessImpediment = .unknown)
    (hEv : inp.excuseEvidenceAttached = .yes)
    (hReas : inp.objectionReasonsAndBasesStated = .yes)
    (hFee : inp.hearingFeeAndExpensesPaid = .yes) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .undet := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  have hRawOrd := dateLe_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  simp [evalBelatedObjectionApplicationM65, hForum, hSale, evalIikDatedBound,
    hValidC, hValidF, hValidRaw, hOrd, hRawOrd, evalIikDeadlineBound, hTimely,
    hUnk, hEv, hReas, hFee, Verdict.andAll, Verdict.and,
    Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 65/2`: maninin kalkmasindan itibaren 3 gunluk sure 2020-2035 kapsaminda asildiginda
    gecikmis itiraz basvurusu `.viol` ile reddedilir. -/
theorem m65_belated_objection_three_day_late_verified_viol
    (inp : BelatedObjectionApplicationInputM65)
    (hValidC : isValidSimpleDate inp.impedimentCessationDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.impedimentCessationDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.impedimentCessationDate 3)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawDayDeadline inp.impedimentCessationDate 3)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawDayDeadline inp.impedimentCessationDate 3) = .verified2020_2035) :
    (evalBelatedObjectionApplicationM65 inp).verdict.status = .viol := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  have hRawOrd := dateLe_iikRawDayDeadline inp.impedimentCessationDate 3 hValidC
  unfold evalBelatedObjectionApplicationM65
  simp only [hValidC, hValidF, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hOrd, Verdict.andAll, List.foldl]
  rcases m65_app_pieces_ne_conf inp with ⟨hForum, hSale, _, hExc, hEv, hReas, hFee⟩
  have hTimeViol : (evalIikDatedBound inp.impedimentCessationDate inp.filingDate
      (iikRawDayDeadline inp.impedimentCessationDate 3)
      "iik2004_m65_2_invalid_calendar_date"
      "iik2004_m65_2_filing_before_impediment_cessation"
      "iik2004_m65_2_three_day_deadline_expired").status = .viol := by
    simp [evalIikDatedBound, hValidC, hValidF, hValidRaw, hOrd, hRawOrd,
      evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
  have h12 := status_and_ne_conf hForum hSale
  have h3 := status_and_viol_of_right h12 hTimeViol
  have h4 := status_and_viol_of_left h3 hExc
  have h5 := status_and_viol_of_left h4 hEv
  have h6 := status_and_viol_of_left h5 hReas
  exact status_and_viol_of_left h6 hFee

/-! #### 6.D. Alt Sistem 3: `m. 67`, `m. 68`, `m. 68/a`, `m. 69`, `m. 72` teoremleri -/

private theorem m67_indemnity_pieces_ne_conf (inp : AnnulmentOfObjectionInputM67) :
    (if inp.indemnityRequested then Verdict.mkSat else Verdict.mkViol "iik2004_m67_2_indemnity_not_requested").status ≠ .conf ∧
    (match inp.objectionFoundUnjust with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m67_2_objection_not_unjust"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m67_2_unjustness_unknown")).status ≠ .conf ∧
    (match inp.claimIsLiquid with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m67_2_claim_not_liquid"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m67_2_alacak_likitligi_takdiri"))).status ≠ .conf ∧
    (if inp.proposedIndemnityPct ≥ 20 then Verdict.mkSat else Verdict.mkViol "iik2004_m67_2_indemnity_below_20_pct_floor").status ≠ .conf ∧
    (if !inp.objectorIsGuardianOrHeir then Verdict.mkSat
      else match inp.objectorBadFaith with
        | .yes => Verdict.mkSat
        | .no => Verdict.mkViol "iik2004_m67_3_guardian_or_heir_bad_faith_not_proven"
        | .unknown => Verdict.mkUndet (.missingFact "iik2004_m67_3_guardian_or_heir_bad_faith_unknown")).status ≠ .conf := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases inp.indemnityRequested <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.objectionFoundUnjust <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.claimIsLiquid <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · by_cases h : inp.proposedIndemnityPct ≥ 20 <;> simp [h, Verdict.mkSat, Verdict.mkViol]
  · cases inp.objectorIsGuardianOrHeir
    · simp [Verdict.mkSat]
    · cases inp.objectorBadFaith <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- `m. 67/1 & m. 67/5`: 1 yillik surenin 2020-2035 kapsaminda asilmasi itirazin iptali
    davasini ve icra inkar tazminatini engeller (`.viol`), ancak genel alacak davasi hakki
    her halde sakli kalir (`generalDebtSuitPreserved = true`). -/
theorem m67_late_annulment_bars_m67_preserves_general_suit
    (inp : AnnulmentOfObjectionInputM67)
    (hValidS : isValidSimpleDate inp.objectionServiceDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.objectionServiceDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawMonthDeadline inp.objectionServiceDate 12)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawMonthDeadline inp.objectionServiceDate 12)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawMonthDeadline inp.objectionServiceDate 12) = .verified2020_2035) :
    let res := evalAnnulmentOfObjectionM67 inp
    res.actionTimelinessVerdict.status = .viol ∧
    res.indemnityVerdict.status = .viol ∧
    res.generalDebtSuitPreserved = true := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline inp.objectionServiceDate 12 hValidS
  have hRawOrd := dateLe_iikRawMonthDeadline inp.objectionServiceDate 12 hValidS
  have hAct : (evalIikDatedBound inp.objectionServiceDate inp.filingDate
      (iikRawMonthDeadline inp.objectionServiceDate 12)
      "iik2004_m67_1_invalid_calendar_date"
      "iik2004_m67_1_filing_before_objection_service"
      "iik2004_m67_1_one_year_deadline_expired").status = .viol := by
    simp [evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
      evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
  rcases m67_indemnity_pieces_ne_conf inp with ⟨hReq, hUnj, hLiq, hRate, hBad⟩
  refine ⟨hAct, ?_, rfl⟩
  unfold evalAnnulmentOfObjectionM67
  simp only [Verdict.andAll, List.foldl]
  have h1 := status_and_viol_of_left hAct hReq
  have h2 := status_and_viol_of_left h1 hUnj
  have h3 := status_and_viol_of_left h2 hLiq
  have h4 := status_and_viol_of_left h3 hRate
  exact status_and_viol_of_left h4 hBad

/-- `m. 67/2`: %20 taban oraninin altindaki icra inkar tazminati hukmu `.viol` doner. -/
theorem m67_2_indemnity_below_20_pct_viol (inp : AnnulmentOfObjectionInputM67)
    (hLow : inp.proposedIndemnityPct < 20) :
    (evalAnnulmentOfObjectionM67 inp).indemnityVerdict.status = .viol := by
  unfold evalAnnulmentOfObjectionM67
  simp only [Verdict.andAll, List.foldl]
  have hNotGe : ¬ inp.proposedIndemnityPct ≥ 20 := Nat.not_le.mpr hLow
  have hAct := evalIikDatedBound_ne_conf inp.objectionServiceDate inp.filingDate
    (iikRawMonthDeadline inp.objectionServiceDate 12)
    "iik2004_m67_1_invalid_calendar_date"
    "iik2004_m67_1_filing_before_objection_service"
    "iik2004_m67_1_one_year_deadline_expired"
  rcases m67_indemnity_pieces_ne_conf inp with ⟨hReq, hUnj, hLiq, _, hBad⟩
  have h1 := status_and_ne_conf hAct hReq
  have h2 := status_and_ne_conf h1 hUnj
  have h3 := status_and_ne_conf h2 hLiq
  have hRateViol : (if inp.proposedIndemnityPct ≥ 20 then Verdict.mkSat
      else Verdict.mkViol "iik2004_m67_2_indemnity_below_20_pct_floor").status = .viol := by
    simp [hNotGe, Verdict.mkViol]
  have h4 := status_and_viol_of_right h3 hRateViol
  exact status_and_viol_of_left h4 hBad

/-- `m. 67/2`: alacagin likit olup olmadigi belirsizken (`.unknown`) icra inkar tazminati
    acik dokusu `.undet` korunur. -/
theorem m67_2_indemnity_unknown_liquidity_undet (inp : AnnulmentOfObjectionInputM67)
    (hValidS : isValidSimpleDate inp.objectionServiceDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.objectionServiceDate inp.filingDate = true)
    (hTimely : dateLe inp.filingDate (nextBusinessDay (iikRawMonthDeadline inp.objectionServiceDate 12)) = true)
    (hReq : inp.indemnityRequested = true)
    (hUnj : inp.objectionFoundUnjust = .yes)
    (hLiq : inp.claimIsLiquid = .unknown)
    (hRate : inp.proposedIndemnityPct ≥ 20)
    (hNotG : inp.objectorIsGuardianOrHeir = false) :
    (evalAnnulmentOfObjectionM67 inp).indemnityVerdict.status = .undet := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline inp.objectionServiceDate 12 hValidS
  have hRawOrd := dateLe_iikRawMonthDeadline inp.objectionServiceDate 12 hValidS
  simp [evalAnnulmentOfObjectionM67, evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
    evalIikDeadlineBound, hTimely, hReq, hUnj, hLiq, hRate, hNotG,
    Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 67/3`: itiraz eden veli, vasi veya mirasci ise kotuniyet ispatlanmadikca
    (`.no`) icra inkar tazminatina hukmedilemez (`.viol`). -/
theorem m67_3_guardian_or_heir_requires_bad_faith (inp : AnnulmentOfObjectionInputM67)
    (hGuard : inp.objectorIsGuardianOrHeir = true)
    (hNoBad : inp.objectorBadFaith = .no) :
    (evalAnnulmentOfObjectionM67 inp).indemnityVerdict.status = .viol := by
  unfold evalAnnulmentOfObjectionM67
  simp only [Verdict.andAll, List.foldl]
  have hAct := evalIikDatedBound_ne_conf inp.objectionServiceDate inp.filingDate
    (iikRawMonthDeadline inp.objectionServiceDate 12)
    "iik2004_m67_1_invalid_calendar_date"
    "iik2004_m67_1_filing_before_objection_service"
    "iik2004_m67_1_one_year_deadline_expired"
  rcases m67_indemnity_pieces_ne_conf inp with ⟨hReq, hUnj, hLiq, hRate, _⟩
  have h1 := status_and_ne_conf hAct hReq
  have h2 := status_and_ne_conf h1 hUnj
  have h3 := status_and_ne_conf h2 hLiq
  have h4 := status_and_ne_conf h3 hRate
  have hBadViol : (if !inp.objectorIsGuardianOrHeir then Verdict.mkSat
      else match inp.objectorBadFaith with
        | .yes => Verdict.mkSat
        | .no => Verdict.mkViol "iik2004_m67_3_guardian_or_heir_bad_faith_not_proven"
        | .unknown => Verdict.mkUndet (.missingFact "iik2004_m67_3_guardian_or_heir_bad_faith_unknown")).status = .viol := by
    simp [hGuard, hNoBad, Verdict.mkViol]
  exact status_and_viol_of_right h4 hBadViol

/-- `m. 67/3`: veli, vasi veya mirasci itirazinda kotuniyet belirsizken (`.unknown`)
    tazminat hukmu asla `.sat` olamaz. -/
theorem m67_3_guardian_or_heir_unknown_bad_faith_never_sat (inp : AnnulmentOfObjectionInputM67)
    (hGuard : inp.objectorIsGuardianOrHeir = true)
    (hUnk : inp.objectorBadFaith = .unknown) :
    (evalAnnulmentOfObjectionM67 inp).indemnityVerdict.status ≠ .sat := by
  unfold evalAnnulmentOfObjectionM67
  simp only [Verdict.andAll, List.foldl]
  apply status_and_right_undet_ne_sat
  simp [hGuard, hUnk, Verdict.mkUndet]

/-- `m. 68`: adi senetteki imza acikca inkar edildiginde `m. 68` kesin kaldirma yolu
    KESINLIKLE yasaktir (`.viol`); alacakli `m. 68/a` gecici kaldirma yoluna basvurmalidir. -/
theorem m68_definitive_removal_forbidden_on_denied_signature (inp : ObjectionRemovalInput)
    (hReq : inp.requestKind = .definitiveM68)
    (hDenied : inp.documentKind = .deniedSignaturePrivateDoc ∨
      (inp.documentKind = .admittedSignaturePrivateDoc ∧ inp.expressSignatureDenial = true)) :
    (evalObjectionRemoval inp).verdict.status = .viol := by
  unfold evalObjectionRemoval
  have hTime := evalIikDatedBound_ne_conf inp.objectionServiceDate inp.filingDate
    (iikRawMonthDeadline inp.objectionServiceDate 6)
    "iik2004_m68_invalid_calendar_date"
    "iik2004_m68_filing_before_objection_service"
    "iik2004_m68_six_month_deadline_expired"
  have hDocViol : (evalRemovalDocumentGate inp.requestKind inp.documentKind
      inp.expressSignatureDenial inp.containsUnconditionalDebtAcknowledgment).status = .viol := by
    rcases hDenied with hd | ⟨ha, hs⟩
    · simp [evalRemovalDocumentGate, hReq, hd, Verdict.mkViol]
    · simp [evalRemovalDocumentGate, hReq, ha, hs, Verdict.mkViol]
  exact status_and_viol_of_right hTime hDocViol

/-- `m. 68/1` (M4): imzasi ikrar edilmis adi senet kayitsiz sartsiz borc ikrari icermiyorsa
    (`.no`) kesin kaldirma istemi `.viol` ile reddedilir. -/
theorem m68_1_admitted_signature_without_debt_acknowledgment_viol (inp : ObjectionRemovalInput)
    (hReq : inp.requestKind = .definitiveM68)
    (hDoc : inp.documentKind = .admittedSignaturePrivateDoc)
    (hNoAck : inp.containsUnconditionalDebtAcknowledgment = .no) :
    (evalObjectionRemoval inp).verdict.status = .viol := by
  unfold evalObjectionRemoval
  have hTime := evalIikDatedBound_ne_conf inp.objectionServiceDate inp.filingDate
    (iikRawMonthDeadline inp.objectionServiceDate 6)
    "iik2004_m68_invalid_calendar_date"
    "iik2004_m68_filing_before_objection_service"
    "iik2004_m68_six_month_deadline_expired"
  have hDocViol : (evalRemovalDocumentGate inp.requestKind inp.documentKind
      inp.expressSignatureDenial inp.containsUnconditionalDebtAcknowledgment).status = .viol := by
    cases inp.expressSignatureDenial <;>
      simp [evalRemovalDocumentGate, evalDebtAcknowledgmentContentM68, hReq, hDoc, hNoAck, Verdict.mkViol]
  exact status_and_viol_of_right hTime hDocViol

/-- `m. 68/1` (M4): imzasi ikrar edilmis adi senette borc ikrari icerigi `.unknown` iken
    (varsayilan), suresinde basvuruda dahi asla `.sat` uretilmez (`.undet`). -/
theorem m68_1_admitted_signature_unknown_debt_acknowledgment_undet
    (service filing : SimpleDate)
    (hValidS : isValidSimpleDate service = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe service filing = true)
    (hTimely : dateLe filing (nextBusinessDay (iikRawMonthDeadline service 6)) = true) :
    (evalObjectionRemoval {
      requestKind := .definitiveM68,
      documentKind := .admittedSignaturePrivateDoc,
      expressSignatureDenial := false,
      objectionServiceDate := service,
      filingDate := filing
    }).verdict.status = .undet := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline service 6 hValidS
  have hRawOrd := dateLe_iikRawMonthDeadline service 6 hValidS
  simp [evalObjectionRemoval, evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
    evalIikDeadlineBound, hTimely, evalRemovalDocumentGate, evalDebtAcknowledgmentContentM68,
    Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 68` & `m. 68/a`: 6 aylik hak dusurucu sure 2020-2035 kapsaminda asildiginda
    itirazin kaldirilmasi istemi `.viol` ile reddedilir. -/
theorem m68_m68a_six_month_late_verified_viol (inp : ObjectionRemovalInput)
    (hValidS : isValidSimpleDate inp.objectionServiceDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.objectionServiceDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawMonthDeadline inp.objectionServiceDate 6)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawMonthDeadline inp.objectionServiceDate 6)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawMonthDeadline inp.objectionServiceDate 6) = .verified2020_2035) :
    (evalObjectionRemoval inp).verdict.status = .viol := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline inp.objectionServiceDate 6 hValidS
  have hRawOrd := dateLe_iikRawMonthDeadline inp.objectionServiceDate 6 hValidS
  unfold evalObjectionRemoval
  have hTimeViol : (evalIikDatedBound inp.objectionServiceDate inp.filingDate
      (iikRawMonthDeadline inp.objectionServiceDate 6)
      "iik2004_m68_invalid_calendar_date"
      "iik2004_m68_filing_before_objection_service"
      "iik2004_m68_six_month_deadline_expired").status = .viol := by
    simp [evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
      evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
  exact status_and_viol_of_left hTimeViol
    (evalRemovalDocumentGate_ne_conf inp.requestKind inp.documentKind
      inp.expressSignatureDenial inp.containsUnconditionalDebtAcknowledgment)

/-- Ne `m. 68` kesin kaldirma ne de `m. 68/a` gecici kaldirma karari maddi anlamda
    kesin hukum olusturur (`createsMaterialResJudicata = false`). -/
theorem m68_m68a_never_creates_material_res_judicata (inp : ObjectionRemovalInput) :
    (evalObjectionRemoval inp).createsMaterialResJudicata = false := rfl

/-- Borc ikrari iceren ve imzasi inkar edilmis adi senet icin 6 aylik sure icinde yapilan
    `m. 68/a` gecici kaldirma istemi `.sat` doner ve maddi kesin hukum olusturmaz. -/
theorem m68a_provisional_removal_valid_on_denied_signature_within_6m
    (service filing : SimpleDate)
    (hValidS : isValidSimpleDate service = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe service filing = true)
    (hTimely : dateLe filing (nextBusinessDay (iikRawMonthDeadline service 6)) = true) :
    let res := evalObjectionRemoval {
      requestKind := .provisionalM68a,
      documentKind := .deniedSignaturePrivateDoc,
      expressSignatureDenial := true,
      containsUnconditionalDebtAcknowledgment := .yes,
      objectionServiceDate := service,
      filingDate := filing
    }
    res.verdict.status = .sat ∧ res.createsMaterialResJudicata = false := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline service 6 hValidS
  have hRawOrd := dateLe_iikRawMonthDeadline service 6 hValidS
  simp [evalObjectionRemoval, evalIikDatedBound, hValidS, hValidF, hValidRaw, hOrd, hRawOrd,
    evalIikDeadlineBound, hTimely, evalRemovalDocumentGate, evalDebtAcknowledgmentContentM68,
    Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 69/2` (M5): teminat bilgisi verilmediginde (`none` varsayilani) borctan kurtulma
    davasi asla `.sat` uretmez; suresinde davada `.undet` doner. -/
theorem m69_2_release_suit_unknown_security_default_undet
    (notice filing : SimpleDate)
    (hValidN : isValidSimpleDate notice = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe notice filing = true)
    (hTimely : dateLe filing (nextBusinessDay (iikRawDayDeadline notice 7)) = true) :
    let res := evalReleaseFromDebtSuitM69 {
      provisionalRemovalNoticeDate := notice,
      filingDate := filing
    }
    res.verdict.status = .undet ∧ res.dismissedForSecurityOrTime = false := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline notice 7 hValidN
  have hRawOrd := dateLe_iikRawDayDeadline notice 7 hValidN
  simp [evalReleaseFromDebtSuitM69, evalIikDatedBound, hValidN, hValidF, hValidRaw, hOrd, hRawOrd,
    evalIikDeadlineBound, hTimely, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 69/2`: borctan kurtulma davasinda ilk durusmaya kadar %15'in altinda teminat
    yatirilirsa (`some p`, `p < 15`) dava reddedilir (`.viol`, `dismissedForSecurityOrTime = true`). -/
theorem m69_2_release_suit_below_15_pct_security_dismissed (inp : ReleaseFromDebtSuitInputM69)
    (p : Nat) (hDep : inp.securityPctDepositedByFirstHearing = some p) (hLow : p < 15) :
    (evalReleaseFromDebtSuitM69 inp).verdict.status = .viol ∧
    (evalReleaseFromDebtSuitM69 inp).dismissedForSecurityOrTime = true := by
  have hv : (evalReleaseFromDebtSuitM69 inp).verdict.status = .viol := by
    unfold evalReleaseFromDebtSuitM69
    have hTime := evalIikDatedBound_ne_conf inp.provisionalRemovalNoticeDate inp.filingDate
      (iikRawDayDeadline inp.provisionalRemovalNoticeDate 7)
      "iik2004_m69_2_invalid_calendar_date"
      "iik2004_m69_2_filing_before_notice"
      "iik2004_m69_2_seven_day_deadline_expired"
    have hNotGe : ¬ p ≥ 15 := Nat.not_le.mpr hLow
    have hSecViol : (match inp.securityPctDepositedByFirstHearing with
        | none => Verdict.mkUndet (.missingFact "iik2004_m69_2_security_deposit_status_unknown")
        | some p => if p ≥ 15 then Verdict.mkSat
            else Verdict.mkViol "iik2004_m69_2_security_15_pct_missing_suit_dismissed").status = .viol := by
      simp [hDep, hNotGe, Verdict.mkViol]
    exact status_and_viol_of_right hTime hSecViol
  exact ⟨hv, release_dismissed_of_viol inp hv⟩

/-- `m. 69/2`: 7 gunluk borctan kurtulma davasi suresi 2020-2035 kapsaminda asilirsa
    dava reddedilir (`.viol`, `dismissedForSecurityOrTime = true`). -/
theorem m69_2_release_suit_late_7_days_verified_dismissed (inp : ReleaseFromDebtSuitInputM69)
    (hValidN : isValidSimpleDate inp.provisionalRemovalNoticeDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.provisionalRemovalNoticeDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawDayDeadline inp.provisionalRemovalNoticeDate 7)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawDayDeadline inp.provisionalRemovalNoticeDate 7)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawDayDeadline inp.provisionalRemovalNoticeDate 7) = .verified2020_2035) :
    (evalReleaseFromDebtSuitM69 inp).verdict.status = .viol ∧
    (evalReleaseFromDebtSuitM69 inp).dismissedForSecurityOrTime = true := by
  have hValidRaw := isValidSimpleDate_iikRawDayDeadline inp.provisionalRemovalNoticeDate 7 hValidN
  have hRawOrd := dateLe_iikRawDayDeadline inp.provisionalRemovalNoticeDate 7 hValidN
  have hv : (evalReleaseFromDebtSuitM69 inp).verdict.status = .viol := by
    unfold evalReleaseFromDebtSuitM69
    have hTimeViol : (evalIikDatedBound inp.provisionalRemovalNoticeDate inp.filingDate
        (iikRawDayDeadline inp.provisionalRemovalNoticeDate 7)
        "iik2004_m69_2_invalid_calendar_date"
        "iik2004_m69_2_filing_before_notice"
        "iik2004_m69_2_seven_day_deadline_expired").status = .viol := by
      simp [evalIikDatedBound, hValidN, hValidF, hValidRaw, hOrd, hRawOrd,
        evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
    have hSec : (match inp.securityPctDepositedByFirstHearing with
        | none => Verdict.mkUndet (.missingFact "iik2004_m69_2_security_deposit_status_unknown")
        | some p => if p ≥ 15 then Verdict.mkSat
            else Verdict.mkViol "iik2004_m69_2_security_15_pct_missing_suit_dismissed").status ≠ .conf := by
      cases inp.securityPctDepositedByFirstHearing with
      | none => simp [Verdict.mkUndet]
      | some p => by_cases h : p ≥ 15 <;> simp [h, Verdict.mkSat, Verdict.mkViol]
    exact status_and_viol_of_left hTimeViol hSec
  exact ⟨hv, release_dismissed_of_viol inp hv⟩

/-- `m. 72/3`: icra takibinden SONRA acilan menfi tespit davasinda teminat orani ne olursa
    olsun (`none` veya `some p`) takibin durdurulmasi yonunde ihtiyati tedbir verilemez (`.viol`). -/
theorem m72_3_after_tracking_cannot_stay_tracking (securityPctOffered : Option Nat) :
    (evalNegativeDeclaratoryInjunctionM72 {
      timing := .afterTracking,
      requestedMeasure := .stayTracking,
      securityPctOffered := securityPctOffered
    }).status = .viol := by
  unfold evalNegativeDeclaratoryInjunctionM72
  cases securityPctOffered with
  | none => simp [Verdict.and, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  | some p =>
      by_cases h : p ≥ 15 <;>
        simp [h, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- `m. 72/3`: takipten sonra acilan menfi tespit davasinda %15 ve uzeri teminatla icra
    veznesindeki paranin alacakliya odenmemesi tedbiri verilebilir (`.sat`). -/
theorem m72_3_after_tracking_can_block_cashier_with_15_pct (securityPct : Nat)
    (hSec : securityPct ≥ 15) :
    (evalNegativeDeclaratoryInjunctionM72 {
      timing := .afterTracking,
      requestedMeasure := .blockCashierDisbursementToCreditor,
      securityPctOffered := some securityPct
    }).status = .sat := by
  simp [evalNegativeDeclaratoryInjunctionM72, hSec, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 72/2`: takipten once acilan menfi tespit davasinda %15 ve uzeri teminatla
    takibin durdurulmasi tedbiri verilebilir (`.sat`). -/
theorem m72_2_before_tracking_can_stay_with_15_pct (securityPct : Nat)
    (hSec : securityPct ≥ 15) :
    (evalNegativeDeclaratoryInjunctionM72 {
      timing := .beforeTracking,
      requestedMeasure := .stayTracking,
      securityPctOffered := some securityPct
    }).status = .sat := by
  simp [evalNegativeDeclaratoryInjunctionM72, hSec, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 72/2-3` (M5): teminat orani belirtilmediginde (`none` varsayilani) uygun tedbir
    turu dahi asla `.sat` uretmez (`.undet`). -/
theorem m72_injunction_unknown_security_default_undet :
    (evalNegativeDeclaratoryInjunctionM72 {
      timing := .beforeTracking,
      requestedMeasure := .stayTracking
    }).status = .undet ∧
    (evalNegativeDeclaratoryInjunctionM72 {
      timing := .afterTracking,
      requestedMeasure := .blockCashierDisbursementToCreditor
    }).status = .undet := by
  decide

/-- `m. 72/2-3`: %15 taban teminatin altinda hicbir menfi tespit ihtiyati tedbiri
    verilemez (`.viol`). -/
theorem m72_injunction_below_15_pct_always_viol
    (timing : NegativeDeclaratoryTiming)
    (measure : NegativeDeclaratoryInjunctionKind)
    (securityPct : Nat) (hLow : securityPct < 15) :
    (evalNegativeDeclaratoryInjunctionM72 ⟨timing, measure, some securityPct⟩).status = .viol := by
  have hNotGe : ¬ securityPct ≥ 15 := Nat.not_le.mpr hLow
  cases timing <;> cases measure <;>
    simp [evalNegativeDeclaratoryInjunctionM72, hNotGe, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- `m. 72/5` (M5): menfi tespit davasinda borclu lehine hukum verilmesi, ilam henuz
    kesinlesmemis olsa dahi takibi DERHAL durdurur; ancak eski hale iade kesinlesme
    olmadan gerceklesmez. -/
theorem m72_5_debtor_judgment_stays_immediately_restitution_requires_finalization :
    let unfinalized := evalNegativeDeclaratoryDebtorJudgmentM72_5 {
      judgmentForDebtorRendered := .yes,
      judgmentFinalized := .no
    }
    let finalized := evalNegativeDeclaratoryDebtorJudgmentM72_5 {
      judgmentForDebtorRendered := .yes,
      judgmentFinalized := .yes
    }
    let unknownFin := evalNegativeDeclaratoryDebtorJudgmentM72_5 {
      judgmentForDebtorRendered := .yes,
      judgmentFinalized := .unknown
    }
    unfinalized.trackingStayedImmediately = true ∧
    unfinalized.restoredToPriorState = false ∧
    unfinalized.effect = .trackingStayedImmediatelyRestitutionAwaitsFinalization ∧
    finalized.trackingStayedImmediately = true ∧
    finalized.restoredToPriorState = true ∧
    finalized.effect = .trackingStayedAndRestoredToPriorState ∧
    unknownFin.trackingStayedImmediately = true ∧
    unknownFin.restoredToPriorState = false ∧
    unknownFin.verdict.status = .undet := by
  decide

/-- `m. 72/5` evrensel kural: icranin eski hale iadesi (`restoredToPriorState = true`)
    YALNIZCA hem borclu lehine hukum hem de kesinlesme `.yes` oldugunda dogar. -/
theorem m72_5_restitution_requires_both_debtor_judgment_and_finalization
    (inp : NegativeDeclaratoryDebtorJudgmentInputM72_5)
    (hRestored : (evalNegativeDeclaratoryDebtorJudgmentM72_5 inp).restoredToPriorState = true) :
    inp.judgmentForDebtorRendered = .yes ∧ inp.judgmentFinalized = .yes := by
  cases hJ : inp.judgmentForDebtorRendered <;> cases hF : inp.judgmentFinalized <;>
    simp [evalNegativeDeclaratoryDebtorJudgmentM72_5, hJ, hF] at hRestored ⊢

/-- `m. 72/7` (M5): istirdat davasinda cebri icra tehdidi ve borcsuzluk varsayilan `.unknown`
    iken suresinde davada dahi `.undet` doner (asla `.sat` uretmez). -/
theorem m72_7_restitution_defaults_unknown_undet
    (paid filing : SimpleDate)
    (hValidP : isValidSimpleDate paid = true)
    (hValidF : isValidSimpleDate filing = true)
    (hOrd : dateLe paid filing = true)
    (hTimely : dateLe filing (nextBusinessDay (iikRawMonthDeadline paid 12)) = true) :
    (evalRestitutionSuitM72 {
      fullPaymentDate := paid,
      filingDate := filing
    }).verdict.status = .undet := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline paid 12 hValidP
  have hRawOrd := dateLe_iikRawMonthDeadline paid 12 hValidP
  simp [evalRestitutionSuitM72, evalIikDatedBound, hValidP, hValidF, hValidRaw, hOrd, hRawOrd,
    evalIikDeadlineBound, hTimely, Verdict.andAll, Verdict.and,
    Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 72/7`: istirdat davasinin 1 yillik hak dusurucu suresi 2020-2035 kapsaminda
    asildiginda dava `.viol` ile reddedilir. -/
theorem m72_7_restitution_late_1_year_verified_viol (inp : RestitutionSuitInputM72)
    (hValidP : isValidSimpleDate inp.fullPaymentDate = true)
    (hValidF : isValidSimpleDate inp.filingDate = true)
    (hOrd : dateLe inp.fullPaymentDate inp.filingDate = true)
    (hLate : dateLe inp.filingDate (nextBusinessDay (iikRawMonthDeadline inp.fullPaymentDate 12)) = false)
    (hEve : dateLe inp.filingDate (latestReadingBusinessDay (iikRawMonthDeadline inp.fullPaymentDate 12)) = false)
    (hCov : nextBusinessDayCalendarStatus (iikRawMonthDeadline inp.fullPaymentDate 12) = .verified2020_2035) :
    (evalRestitutionSuitM72 inp).verdict.status = .viol := by
  have hValidRaw := isValidSimpleDate_iikRawMonthDeadline inp.fullPaymentDate 12 hValidP
  have hRawOrd := dateLe_iikRawMonthDeadline inp.fullPaymentDate 12 hValidP
  unfold evalRestitutionSuitM72
  simp only [Verdict.andAll, List.foldl]
  have hTimeViol : (evalIikDatedBound inp.fullPaymentDate inp.filingDate
      (iikRawMonthDeadline inp.fullPaymentDate 12)
      "iik2004_m72_7_invalid_calendar_date"
      "iik2004_m72_7_filing_before_payment"
      "iik2004_m72_7_one_year_forfeiture_expired").status = .viol := by
    simp [evalIikDatedBound, hValidP, hValidF, hValidRaw, hOrd, hRawOrd,
      evalIikDeadlineBound, hLate, hEve, hCov, Verdict.mkViol]
  have hCoer : (match inp.paidUnderEnforcementCoercion with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m72_7_not_paid_under_enforcement_coercion"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m72_7_enforcement_coercion_unknown")).status ≠ .conf := by
    cases inp.paidUnderEnforcementCoercion <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hNotOwed : (match inp.debtDidNotExist with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m72_7_debt_existed"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m72_7_non_indebtedness_unknown")).status ≠ .conf := by
    cases inp.debtDidNotExist <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have h1 := status_and_viol_of_left hTimeViol hCoer
  exact status_and_viol_of_left h1 hNotOwed

/-- `m. 72/7`: cebri icra tehdidi altinda yapilmayan odemede (`.no`) istirdat davasi
    kosulu olusmaz (`.viol`). -/
theorem m72_7_restitution_without_coercion_viol (inp : RestitutionSuitInputM72)
    (hNoCoer : inp.paidUnderEnforcementCoercion = .no) :
    (evalRestitutionSuitM72 inp).verdict.status = .viol := by
  unfold evalRestitutionSuitM72
  simp only [hNoCoer, Verdict.andAll, List.foldl]
  have hTime := evalIikDatedBound_ne_conf inp.fullPaymentDate inp.filingDate
    (iikRawMonthDeadline inp.fullPaymentDate 12)
    "iik2004_m72_7_invalid_calendar_date"
    "iik2004_m72_7_filing_before_payment"
    "iik2004_m72_7_one_year_forfeiture_expired"
  have hNotOwed : (match inp.debtDidNotExist with
      | .yes => Verdict.mkSat
      | .no => Verdict.mkViol "iik2004_m72_7_debt_existed"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m72_7_non_indebtedness_unknown")).status ≠ .conf := by
    cases inp.debtDidNotExist <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have h1 := status_and_viol_of_right hTime
    (b := Verdict.mkViol "iik2004_m72_7_not_paid_under_enforcement_coercion") rfl
  exact status_and_viol_of_left h1 hNotOwed

/-! #### 6.E. Alt Sistem 4: Haczedilmezlik, haline munasip ev ve `m. 83/a` feragat yasagi teoremleri -/

/-- `m. 82/1-12` (M6): mesken niteligi `.unknown` iken (haciz sonrasi insa ve satis
    bedeli istisnasi yoksa) acik doku `.undet` olarak korunur. -/
theorem m82_modest_home_unknown_home_preserves_open_texture_undet
    (inp : ModestHomeExemptionInputM82)
    (hNotAfter : inp.builtAfterSeizure = false)
    (hNotPrice : inp.debtIsPurchasePriceOfAsset = false)
    (hUnk : inp.qualifiesAsDebtorsHome = .unknown) :
    (evalModestHomeExemptionM82 inp).disposition = .undeterminedOpenTexture ∧
    (evalModestHomeExemptionM82 inp).verdict.status = .undet := by
  simp [evalModestHomeExemptionM82, hNotAfter, hNotPrice, hUnk, Verdict.mkUndet]

/-- `m. 82/3` (M5 + M6): mesken niteligi `.yes` olsa dahi kiymet fazlaligi olgusu `.unknown`
    (varsayilan) kaldiginda tam haczedilmezlik varsayilmaz, `.undet` acik dokusu korunur. -/
theorem m82_3_unknown_value_excess_preserves_open_texture_undet
    (inp : ModestHomeExemptionInputM82)
    (hNotAfter : inp.builtAfterSeizure = false)
    (hNotPrice : inp.debtIsPurchasePriceOfAsset = false)
    (hHome : inp.qualifiesAsDebtorsHome = .yes)
    (hValUnk : inp.valueExceedsModestHomeNeed = .unknown) :
    (evalModestHomeExemptionM82 inp).disposition = .undeterminedOpenTexture ∧
    (evalModestHomeExemptionM82 inp).verdict.status = .undet := by
  simp [evalModestHomeExemptionM82, hNotAfter, hNotPrice, hHome, hValUnk, Verdict.mkUndet]

/-- `m. 82/1-12`: borclunun evde bizzat oturmasi, kiraya vermesi veya ailesinin oturmasi
    haline munasip ev haczedilmezlik korumasini degistirmez. -/
theorem m82_occupancy_irrelevant_to_modest_home_protection
    (inp : ModestHomeExemptionInputM82) (occ1 occ2 : HomeOccupancyMode) :
    evalModestHomeExemptionM82 { inp with occupancy := occ1 } =
    evalModestHomeExemptionM82 { inp with occupancy := occ2 } := by
  unfold evalModestHomeExemptionM82
  rfl

/-- Kiraya verilmis veya ailece kullanilan haline munasip ev (istisna ve kiymet fazlaligi
    yoksa) tam haczedilmezlik korumasindan yararlanir. -/
theorem m82_rented_or_family_occupied_modest_home_exempt (occ : HomeOccupancyMode) :
    let res := evalModestHomeExemptionM82 {
      qualifiesAsDebtorsHome := .yes,
      valueExceedsModestHomeNeed := .no,
      occupancy := occ,
      builtAfterSeizure := false,
      debtIsPurchasePriceOfAsset := false
    }
    res.disposition = .fullyExemptNonSeizable ∧ res.verdict.status = .sat := by
  cases occ <;> decide

/-- Bos arsa haczedildikten sonra uzerine insa edilen ev `m. 82/1-12` korumasindan
    yararlanmaz; haczedilebilir (`.viol`). -/
theorem m82_built_after_seizure_always_seizable (inp : ModestHomeExemptionInputM82)
    (hBuilt : inp.builtAfterSeizure = true) :
    (evalModestHomeExemptionM82 inp).disposition =
      .seizable "iik2004_m82_1_12_built_on_land_after_seizure_not_protected" ∧
    (evalModestHomeExemptionM82 inp).verdict.status = .viol := by
  simp [evalModestHomeExemptionM82, hBuilt, Verdict.mkViol]

/-- `m. 82/2` istisnasi: borc evin satis bedelinden dogmussa haline munasip ev dahi
    haczedilebilir (`.viol`). -/
theorem m82_2_purchase_price_debt_exception_seizable (inp : ModestHomeExemptionInputM82)
    (hNotAfter : inp.builtAfterSeizure = false)
    (hPrice : inp.debtIsPurchasePriceOfAsset = true) :
    (evalModestHomeExemptionM82 inp).disposition =
      .seizable "iik2004_m82_2_purchase_price_debt_exception_seizable" ∧
    (evalModestHomeExemptionM82 inp).verdict.status = .viol := by
  simp [evalModestHomeExemptionM82, hNotAfter, hPrice, Verdict.mkViol]

/-- `m. 82/3` (M6): borclunun evi (`qualifiesAsDebtorsHome = .yes`) yuksek kiymetliyse
    (`valueExceedsModestHomeNeed = .yes`) ve haciz sonrasi insa / satis bedeli istisnasi
    yoksa, HER HALDE `partialProtectionSellAndReturnModestSum` doner (asla tam haczedilebilir
    olarak cokertilmez). -/
theorem m82_3_excess_value_home_partial_protection (inp : ModestHomeExemptionInputM82)
    (hNotAfter : inp.builtAfterSeizure = false)
    (hNotPrice : inp.debtIsPurchasePriceOfAsset = false)
    (hHome : inp.qualifiesAsDebtorsHome = .yes)
    (hExcess : inp.valueExceedsModestHomeNeed = .yes) :
    (evalModestHomeExemptionM82 inp).disposition = .partialProtectionSellAndReturnModestSum ∧
    (evalModestHomeExemptionM82 inp).verdict.status = .sat := by
  simp [evalModestHomeExemptionM82, hNotAfter, hNotPrice, hHome, hExcess, Verdict.mkSat]

/-- `m. 83/a`: `m. 82` veya `m. 83` kapsamindaki mallarin haczedilebilecegine dair
    hacizden ONCE yapilan her turlu feragat anlasmasi TUM okumalarda kesin gecersizdir (`.viol`). -/
theorem m83a_prior_waiver_absolutely_void_all_readings
    (r : ExecutionReading) (cat : ExemptAssetCategory) (consent : TriBool) :
    let res := evalExemptionWaiverM83a r {
      assetCategory := cat,
      timing := .beforeSeizure,
      explicitPostSeizureConsent := consent
    }
    res.disposition = .absolutelyVoidM83a ∧ res.verdict.status = .viol := by
  simp [evalExemptionWaiverM83a, Verdict.mkViol]

/-- `m. 83/a` (M5): haciz sirasinda veya sonrasinda acik muvafakat belirtilmemisse
    (varsayilan `.unknown`) asla `.sat` uretilmez (`.undet`). -/
theorem m83a_post_seizure_default_consent_unknown_undet
    (r : ExecutionReading) (cat : ExemptAssetCategory) :
    let res := evalExemptionWaiverM83a r {
      assetCategory := cat,
      timing := .atOrAfterSeizure
    }
    res.disposition = .undeterminedConsent ∧ res.verdict.status = .undet := by
  simp [evalExemptionWaiverM83a, Verdict.mkUndet]

/-- Haciz sirasinda veya sonrasinda verilen acik muvafakat `m. 83/a` yasagi disindadir
    ve tum okumalarda gecerlidir (`.sat`). -/
theorem m83a_post_seizure_express_waiver_valid_all_readings
    (r : ExecutionReading) (cat : ExemptAssetCategory) :
    let res := evalExemptionWaiverM83a r {
      assetCategory := cat,
      timing := .atOrAfterSeizure,
      explicitPostSeizureConsent := .yes
    }
    res.disposition = .validPostSeizureWaiver ∧ res.verdict.status = .sat := by
  simp [evalExemptionWaiverM83a, Verdict.mkSat]

/-- `allExecutionReadings` uzerinde tam tarama: haline munasip evden haciz oncesi feragat
    tum okumalarda `.viol` uretir. -/
theorem m83a_all_readings_exhaustive_prior_waiver_void :
    allExecutionReadings.all (fun r =>
      let res := evalExemptionWaiverM83a r {
        assetCategory := .m82FullExemption true,
        timing := .beforeSeizure,
        explicitPostSeizureConsent := .yes
      }
      res.verdict.status == .viol && res.disposition == .absolutelyVoidM83a) = true := by
  decide

/-! ### 7. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC36): 2026-04-01 tebligli odeme emrine 2026-04-10 tarihinde yapilan
    gec itiraz `.viol` uretir ve takibi durdurmaz (`notStayedTrackingContinuesUponCreditorRequest`). -/
example :
    let res := evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .formalService ⟨2026, 4, 1⟩,
      filingDate := ⟨2026, 4, 10⟩,
      forum := .trackingEnforcementOffice,
      scope := .fullDebt
    }
    res.verdict.status = .viol ∧
    res.stayEffect = .notStayedTrackingContinuesUponCreditorRequest := by
  decide

/-- Pozitif ikiz (NC37): haline munasip ev uzerinde hacizden once yapilan feragat
    anlasmasi `m. 83/a` uyarinca kesin gecersizdir (`.viol` ve `absolutelyVoidM83a`). -/
example :
    let res := evalExemptionWaiverM83a r_currentYargitay {
      assetCategory := .m82FullExemption true,
      timing := .beforeSeizure,
      explicitPostSeizureConsent := .yes
    }
    res.verdict.status = .viol ∧ res.disposition = .absolutelyVoidM83a := by
  decide

/-- `m. 19/3` 2026 Ramazan Bayrami uzamasi: 2026-03-13 + 7 gun = 2026-03-20 (Bayram 1. gunu) ->
    2026-03-23 Pazartesi son gun; 23 Mart basvurusu `.sat`, 24 Mart basvurusu `.viol`. -/
example :
    let timely := evalEnforcementComplaint {
      ground := .illegality,
      learningDate := ⟨2026, 3, 13⟩,
      filingDate := ⟨2026, 3, 23⟩
    }
    let late := evalEnforcementComplaint {
      ground := .illegality,
      learningDate := ⟨2026, 3, 13⟩,
      filingDate := ⟨2026, 3, 24⟩
    }
    timely.effectiveDeadline = some ⟨2026, 3, 23⟩ ∧
    timely.verdict.status = .sat ∧
    late.verdict.status = .viol := by
  decide

/-- `m. 19/2` ay sonu kirpmasi ve `m. 19/3` hafta sonu uzamasi: 2026-08-31 + 6 ay =
    2027-02-28 (Pazar) -> 2027-03-01 Pazartesi son gun (`m. 68` kesin kaldirma). -/
example :
    let res := evalObjectionRemoval {
      requestKind := .definitiveM68,
      documentKind := .notarizedDebtAcknowledgment,
      containsUnconditionalDebtAcknowledgment := .yes,
      objectionServiceDate := ⟨2026, 8, 31⟩,
      filingDate := ⟨2027, 3, 1⟩
    }
    res.effectiveDeadline = some ⟨2027, 3, 1⟩ ∧
    res.verdict.status = .sat ∧
    res.createsMaterialResJudicata = false := by
  decide

/-- `m. 16/2` suresiz sikayet duman kontrolu: 3 yil sonra yapilan kamu duzeni sikayeti `.sat`. -/
example :
    (evalEnforcementComplaint {
      ground := .publicOrderViolation,
      learningDate := ⟨2026, 1, 10⟩,
      filingDate := ⟨2029, 1, 10⟩
    }).verdict.status = .sat := by
  decide

/-- 2020-2035 dini tatil takvimi disi sinir testi (2036): sure asimi sahte `.viol` yerine `.undet`. -/
example :
    (evalEnforcementComplaint {
      ground := .illegality,
      learningDate := ⟨2036, 4, 1⟩,
      filingDate := ⟨2036, 4, 20⟩
    }).verdict.status = .undet := by
  decide

/-- Regresyon (B3): 1970 oncesi tarihler ortak `daysBeforeYear` alt siniri disinda
    kaldigindan suresiz sikayet, kamu duzeni sikayeti ve teblig edilmemis odeme emri
    dahil hicbir dalda `.sat` uretmez; `.undet` doner. -/
theorem pre1970_dates_always_undet_across_iik_subsystems :
    (evalEnforcementComplaint {
      ground := .nonPerformanceOfRight,
      learningDate := ⟨1969, 4, 1⟩,
      filingDate := ⟨1969, 4, 2⟩
    }).verdict.status = .undet ∧
    (evalEnforcementComplaint {
      ground := .publicOrderViolation,
      learningDate := ⟨1970, 1, 1⟩,
      filingDate := ⟨1969, 12, 31⟩
    }).verdict.status = .undet ∧
    (evalPaymentOrderObjection r_currentYargitay {
      noticeStatus := .notYetServed,
      filingDate := ⟨1969, 4, 2⟩
    }).verdict.status = .undet := by
  decide

/-- Regresyon (Y1): `m. 65/5` kapsaminda mazeret kabul kararinin tefhim/teblig tarihi
    gecikmis itiraz basvuru tarihinden once ise (`2026-04-01 < 2026-04-10`) haczi koruma
    son gunu hesaplanmaz (`seizurePreservationDeadlineM65_5 = none`). -/
theorem m65_5_acceptance_notice_before_filing_clears_seizure_deadline :
    (evalBelatedObjectionM65 {
      faultlessImpediment := .yes,
      impedimentCessationDate := ⟨2026, 4, 8⟩,
      filingDate := ⟨2026, 4, 10⟩,
      excuseEvidenceAttached := .yes,
      objectionReasonsAndBasesStated := .yes,
      hearingFeeAndExpensesPaid := .yes,
      courtAcceptedExcuse := true,
      priorSeizureExists := true,
      excuseAcceptanceNoticeDate := some ⟨2026, 4, 1⟩
    }).seizurePreservationDeadlineM65_5 = none := by
  decide

/-- Regresyon (Y2): `evalIikDatedBound` icinde ham son gun baslangic tarihinden once
    (`2026-04-05 < 2026-04-06`) verilirse kesin `.viol` veya `.sat` yerine `.undet` doner. -/
theorem iik_dated_bound_inverted_raw_deadline_returns_undet :
    (evalIikDatedBound ⟨2026, 4, 6⟩ ⟨2026, 4, 6⟩ ⟨2026, 4, 5⟩
      "inv" "chron" "exp").status = .undet := by
  decide

/-- Regresyon (Y3): `m. 68/1` kapsaminda kanunla nitelik kazanan resmi belge
    (`officialDocumentStatutorilyQualified`, orn. `HGK 2017/730 E., 2019/466 K.`)
    ayri borc ikrari alani `.unknown` iken dahi suresinde kesin kaldirma icin `.sat` doner. -/
theorem m68_1_statutorily_qualified_official_doc_sat_without_separate_debt_ack :
    (evalObjectionRemoval {
      requestKind := .definitiveM68,
      documentKind := .officialDocumentStatutorilyQualified,
      containsUnconditionalDebtAcknowledgment := .unknown,
      objectionServiceDate := ⟨2026, 3, 1⟩,
      filingDate := ⟨2026, 4, 1⟩
    }).verdict.status = .sat := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalIikDeadlineBound ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp").status = .sat ∧
    (evalIikDeadlineBound ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp").status = .undet ∧
    (evalIikDeadlineBound ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp").status = .viol ∧
    (evalIikDeadlineBound ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp").status = .undet := by
  decide

end TrLaw.Reasoning.ExecutionEnforcementDefeasible

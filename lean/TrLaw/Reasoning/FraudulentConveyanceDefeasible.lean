/-
  TrLaw/Reasoning/FraudulentConveyanceDefeasible.lean
  2004 sayili Icra ve Iflas Kanunu (IIK m. 277, m. 278 [24/12/2025 - 7571/2 md.,
  yururluk 25/12/2025 - 7571/39 md.], m. 279, m. 280 [mulga 2. fikra: 4949/103 md.],
  m. 283 ve m. 284) uzerinde tasarrufun iptali davasi, davaci sifati, takvim-dogrulanmis
  5 yillik hak dusurucu sure, 1 yillik geriye donuk supheli donem, curutulebilir karineler,
  bozucu savunmalar, acik doku siniri, tapu kaydinin tashihine mahal olmadan haciz-satis
  yetkisi, ucuncu kisinin davacinin alacagiyla sinirli nakdi tazminat ust siniri, iyi
  niyetli bagislanan korumasi ve 8-okumali parametrik yorum modeli (Lean 4, sifir Mathlib,
  yalniz standart cekirdek aksiyomlari).

  Zamanlararasi yururluk kapsami (`m. 278`):
    - 24/12/2025 tarihli ve 7571 sayili Kanun'un 2. maddesi ile yeniden duzenlenen
      `2004 IIK m. 278` metni, 7571 s.K. m. 39 uyarinca 25/12/2025 tarihinde yururluge
      girmistir. Bu moduldeki yeni `m. 278` modellemesi (1 yillik geriye donuk donem,
      eski es, ortak konut, uc ayri bentte curutulebilirlik) 25/12/2025 ve sonrasi
      uygulanma kapsamina iliskindir; onceki 2 yillik donem ve AYM iptal sureci ayri
      zamanlararasi kapsamdir.

  Kapsam disi birakilan hukumler:
    - `2004 IIK m. 281` (basit yargilama usulu, ihtiyati haciz ve ozellikle m. 281/3
      uyarinca davalilardan herhangi birinin davacinin alacagini odemesi sebebiyle davanin
      reddi) bu modul kapsami disindadir.
    - `2004 IIK m. 282` (davali sifati, kotu niyetli sonraki ucuncu sahislara karsi dava
      ve iyi niyetli ucuncu sahislarin haklarinin ihlal edilmemesi) bu modul kapsami
      disindadir.

  Alt sistemler:
    1. Davaci sifati (m. 277) ve 5 yillik hak dusurucu sure (m. 284)
    2. Ivazsiz tasarruflar ve 24/12/2025 - 7571/2 degisikligi (m. 278, yururluk 25/12/2025)
    3. Acizden dolayi butlan (m. 279) ve zarar verme kasti (m. 280/1, 3, son)
    4. Iadenin sumulu, tapu tashihi yasagi ve nakdi tazminat tavani (m. 283)
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.Codes.Hmk6100
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.FraudulentConveyanceDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-! ### 0. Takvim ve ortak yardimcilar -/

/-- 7571 sayili Kanun'un 2. maddesi ile yeniden duzenlenen `2004 IIK m. 278` metninin
    7571 s.K. m. 39 uyarinca yururluk tarihi (`25/12/2025`). -/
def m278Law7571EffectiveDate : SimpleDate := ⟨2025, 12, 25⟩

/-- Takvim tarihi gecerliligi: `TextReader.isValidCalendarDate` denetimine ek olarak
    ortak `Tatiller2429.daysBeforeYear` motorunun 1970 ve oncesindeki yillari 0'a
    indirgemesi nedeniyle `1970 ≤ d.year` alt sinirini zorunlu kilar. Boylece yil `0000`
    ve 1970 oncesi tarihlerde sahte kronoloji veya sahte sure karari uretilmez, tum
    alt sistemler `.undet` doner. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1970 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Uc degerli olguyu `Verdict` degerine donusturen yardimci (`missingFact` ile). -/
def triToMissingFactVerdict (missingCode violCode : String) : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol violCode
  | .unknown => Verdict.mkUndet (.missingFact missingCode)

/-- Uc degerli olguyu acik doku (`openTexture`) siniriyla `Verdict` degerine donusturur. -/
def triToOpenTextureVerdict (openLabel violCode : String) : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol violCode
  | .unknown => Verdict.mkUndet (.openTexture (.custom openLabel))

/-- Geriye donuk 1 yillik (12 ay) supheli donem denetimi (`m. 278/1` ve `m. 279/1`):
    tasarruf tarihi referans tarihten (haciz, aciz belgesi veya iflasin acilmasi) once
    veya ayni gun olmali (`dateLe dispositionDate referenceDate`, yani `≤`) ve referans
    tarih tasarruftan en fazla 12 ay sonra gelmelidir
    (`dateLe referenceDate (addMonthsClamped dispositionDate 12)`).

    Ayni gun tasarrufu gerekcesi (`≤` vs `<`): `SimpleDate` gun duzeyinde calistigi ve
    saat/dakika kaydi tasimadigi icin, ayni gun icinde haciz/aciz belgesi duzenlenmesinden
    veya iflasin acilmasindan hemen once yapilan tasarruflari sahte bicimde kapsam disinda
    birakmamak amaciyla ayni gun (`dispositionDate = referenceDate`) dahil edilmistir (`≤`).
    Ayni gun icinde referans islemden sonra gerceklesen tasarruflarin saat bazli ayrimi
    yargisal olgu tespitine birakilmistir. -/
def withinOneYearLookback (dispositionDate referenceDate : SimpleDate) : Bool :=
  dateLe dispositionDate referenceDate &&
    dateLe referenceDate (addMonthsClamped dispositionDate 12)

/-- 2004 IIK m. 284 (ve m. 280/1 c. 2) uyarinca tasarruf tarihinden itibaren
    ham 5 yillik (60 ay) sure siniri. -/
def rawFiveYearDeadline (dispositionDate : SimpleDate) : SimpleDate :=
  addMonthsClamped dispositionDate 60

/-- 2004 IIK m. 284 + m. 19/4 tatil uzamali 5 yillik hak dusurucu surenin son gunu. -/
def m284FiveYearDeadline (dispositionDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (rawFiveYearDeadline dispositionDate)

/-- Takvim-dogrulanmis sure siniri degerlendiricisi (`m. 284` ve `m. 280/1 c. 2`):
    - `eventDate ≤ nextBusinessDay rawDeadline` ise sure korunmustur (`.sat`).
    - Sure asildiginda `nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035`
      ise kesin `.viol`, aksi halde 2020-2035 dini tatil takvimi disinda sahte hak dusumu
      uretmemek icin `.undet` doner. -/
def evalVerifiedDeadlineBound (eventDate rawDeadline : SimpleDate)
    (expiredCode outOfCoverageCode : String) : Verdict :=
  if dateLe eventDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe eventDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact outOfCoverageCode)

/-! ### 1. Parametrik yorum uzayi (`2^3 = 8` okuma) -/

/-- Tasarrufun iptali hukukunda uc ortogonal ictihat/doktrin yorum koordinati (`2^3 = 8`).
    Acik kanun hukumleri (`m. 277` aciz vesikasi/iflas idaresi zorunlulugu, `m. 284` 5 yillik
    hak dusurucu sure, `m. 278/1` ve `m. 279/1` 1 yillik geriye donuk donem, `m. 278/2-a,b,c`
    7571/2 curutulebilirlik, `m. 279/son` bilmeme ispati, `m. 283/1` tapu tashihi yasagi ve
    `m. 283/2` davaci alacagi tavani) hicbir okuma tarafindan zayiflatilamaz. -/
structure ConveyanceReading where
  /-- Yargitay uygulamasi (`true`): dava acildiktan sonra yargilama sirasinda sunulan
      gecici/kesin aciz vesikasi `m. 277` dava sartini tamamlar. Dar metinsel okuma (`false`):
      aciz vesikasi dava acildigi anda mevcut olmalidir. -/
  allowTrialCureOfInsolvencyCert  : Bool
  /-- Yargitay uygulamasi (`true`): borclu ile organik bagi veya yakin ticari iliskisi sabit
      ucuncu kiside `m. 280/3` (kanonik metinde 2. fikra 4949/103 ile mulgadir) bilme/acik
      emare karinesi uygulanir. Dar metinsel okuma (`false`): karine yalniz `m. 280/3` sayili
      es, usul/furuu, 3. derece dahil kan/sihri hisim, evlat edinen ve evlatlik ile sinirlidir. -/
  extendM280_3ToOrganicTie        : Bool
  /-- Yargitay yerlesik uygulamasi (`true`): davacinin alacaginin iptali istenen tasarruftan
      once dogmus olmasi on kosulu aranir. Dar metinsel okuma (`false`): bu kronolojik
      on kosul ayrica dava sarti olarak aranmaz. -/
  requireDebtPriorToDisposition   : Bool
  deriving DecidableEq, Repr

/-- Yargitay yerlesik uygulamasi okumasi. -/
def r_orthodox : ConveyanceReading := ⟨true, true, true⟩

/-- Dar lafzi/metinsel okuma. -/
def r_strictTextual : ConveyanceReading := ⟨false, false, false⟩

/-- Tum 8 okumanin deterministik listesi. -/
def allConveyanceReadings : List ConveyanceReading :=
  [false, true].flatMap fun c1 =>
    [false, true].flatMap fun c2 =>
      [false, true].map fun c3 =>
        ⟨c1, c2, c3⟩

/-! ### 2. Alt Sistem 1: Davaci sifati (`2004 IIK m. 277`) ve 5 yillik hak dusurucu sure (`m. 284`) -/

/-- 2004 IIK m. 277 davaci sifati girdisi. Tum sonuc-belirleyici `TriBool` alanlari `.unknown`
    varsayilan degerine sahiptir. -/
structure StandingInputM277 where
  /-- m. 277/1-1: Dava tarihinde gecici veya kesin aciz vesikasi (m. 105 uyarinca aciz vesikasi
      hukmundeki haciz tutanagi dahil) mevcut mu? -/
  hasInsolvencyCertAtFiling         : TriBool := .unknown
  /-- Yargitay uygulamasi: dava sirasinda sonradan alinip sunulan aciz vesikasi mevcut mu? -/
  hasInsolvencyCertCuredDuringTrial : TriBool := .unknown
  /-- m. 277/1-2: Iflas idaresi veya m. 245 ile m. 255/3 hallerinde yetkili alacakli sifati. -/
  hasBankruptcyStanding             : TriBool := .unknown
  /-- Yargitay uygulamasi: davaci alacagi iptali istenen tasarruftan once dogmus mu? -/
  debtOriginatedBeforeDisposition   : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 2004 IIK m. 277 davaci sifati degerlendiricisi. -/
def evalStandingM277 (r : ConveyanceReading) (s : StandingInputM277) : Verdict :=
  let vCertAtFiling :=
    triToMissingFactVerdict
      "iik2004_m277_cert_at_filing_unknown"
      "iik2004_m277_no_cert_at_filing"
      s.hasInsolvencyCertAtFiling
  let vCert : Verdict :=
    if r.allowTrialCureOfInsolvencyCert then
      let vCure :=
        triToMissingFactVerdict
          "iik2004_m277_cert_trial_cure_unknown"
          "iik2004_m277_no_cert_trial_cure"
          s.hasInsolvencyCertCuredDuringTrial
      Verdict.or vCertAtFiling vCure
    else
      vCertAtFiling
  let vBankruptcy :=
    triToMissingFactVerdict
      "iik2004_m277_bankruptcy_standing_unknown"
      "iik2004_m277_no_bankruptcy_standing"
      s.hasBankruptcyStanding
  let vStatutoryStanding := Verdict.or vCert vBankruptcy
  let vPriorDebt : Verdict :=
    if r.requireDebtPriorToDisposition then
      triToMissingFactVerdict
        "iik2004_m277_prior_debt_unknown"
        "iik2004_m277_debt_originated_after_disposition"
        s.debtOriginatedBeforeDisposition
    else
      Verdict.mkSat
  Verdict.and vStatutoryStanding vPriorDebt

/-- 2004 IIK m. 284 bes yillik hak dusurucu sure girdisi. -/
structure ForfeitureInputM284 where
  /-- Iptali istenen tasarrufun vukuu tarihi (m. 284). -/
  dispositionDate   : SimpleDate
  /-- Tasarrufun iptali davasinin acilma tarihi. -/
  lawsuitFilingDate : SimpleDate
  deriving DecidableEq, Repr

/-- 2004 IIK m. 284 bes yillik hak dusurucu sure degerlendiricisi:
    - Takvim gecerliligi (`isValidSimpleDate`, 1970 alt siniri dahil) ve kronolojik sira
      (`dispositionDate ≤ lawsuitFilingDate`) denetlenir.
    - 5 yillik sure (`addMonthsClamped dispositionDate 60`) `nextBusinessDay` ile
      is gunune uzar; sure asiminda `.viol` yalniz 2020-2035 takvim dogrulamasi altinda uretilir. -/
def evalForfeitureM284 (inp : ForfeitureInputM284) : Verdict :=
  if !(isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.lawsuitFilingDate) then
    Verdict.mkUndet (.missingFact "iik2004_m284_invalid_calendar_date")
  else if !dateLe inp.dispositionDate inp.lawsuitFilingDate then
    Verdict.mkUndet (.missingFact "iik2004_m284_filing_before_disposition")
  else
    evalVerifiedDeadlineBound
      inp.lawsuitFilingDate
      (rawFiveYearDeadline inp.dispositionDate)
      "iik2004_m284_five_year_forfeiture_expired"
      "iik2004_m284_religious_holiday_calendar_out_of_coverage"

/-! ### 3. Alt Sistem 2: Ivazsiz tasarruflar ve 24/12/2025 - 7571/2 degisikligi (`2004 IIK m. 278`)
    Yururluk: 25/12/2025 (`7571 s.K. m. 39`). -/

/-- 2004 IIK m. 278/2-a (24/12/2025 - 7571/2 md., yururluk 25/12/2025) kapsamindaki
    yakin iliski kategorileri. -/
inductive CloseRelationCategoryM278 where
  | none
  | ascendantOrDescendant
  | bloodRelativeUpTo3rdDegree
  | spouse
  | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree
  | adopterOrAdoptee
  | sharedHouseholdResident
  deriving DecidableEq, Repr

/-- 2004 IIK m. 278 kapsamindaki tasarruf niteligi. -/
inductive GratuitousDispositionKindM278 where
  | pureGratuitousOrDonation
  | closeRelationTransfer
  | grosslyInadequatePriceContract
  | lifeAnnuityUsufructOrCare
  | ordinaryOnerousThirdParty
  deriving DecidableEq, Repr

/-- 2004 IIK m. 278 (24/12/2025 - 7571/2 md., yururluk 25/12/2025) degerlendirme girdisi.
    Eksik olgular maddi olgu varsayilmaz: `kind` ve `closeRelation` alanlari `Option`
    (varsayilan `none`), tum `TriBool` alanlari `.unknown` varsayilan degerindedir.
    7571/2 metnindeki uc ayri ispat olcutu (`2-a`, `2-b`, `2-c`) birbirinden ayri
    alanlarla modellenmistir. -/
structure GratuitousInputM278 where
  /-- Iptali istenen tasarrufun tarihi (7571/2 metni 25/12/2025 ve sonrasi icin gecerlidir). -/
  dispositionDate               : SimpleDate
  /-- 1 yillik geriye donuk donemin referans tarihi (gecici veya kesin aciz belgesi,
      aciz belgesi niteligindeki haciz tutanagi veya iflasin acilmasi). -/
  referenceInsolvencyDate       : SimpleDate
  /-- m. 278 kapsamindaki tasarruf kategorisi (`none` eksik olgu olarak `.undet` doner). -/
  kind                          : Option GratuitousDispositionKindM278 := none
  /-- m. 278/2-a yakin iliski turu (`closeRelationTransfer` halinde; `none` eksik olgu
      olarak `.undet`, `some .none` yakin iliski yoklugu olarak `.viol` doner). -/
  closeRelation                 : Option CloseRelationCategoryM278 := none
  /-- m. 278/1 istisnasi: alisilmis hediye mi? (Acik doku, varsayilan `.unknown`). -/
  isCustomaryGift               : TriBool := .unknown
  /-- m. 278/2-a (7571/2 md.) ispat olcutu: tasarrufun gercek degerine uygun olarak ivazli
      oldugu ispatlandi mi? (Acik doku, varsayilan `.unknown`). -/
  realValueConsiderationProven  : TriBool := .unknown
  /-- m. 278/2-b: sozlesmenin yapildigi sirada borclunun kendi verdigi seyin gercek degerine
      gore ivaz olarak pek asagi bir fiyat kabul edip etmedigi (Acik doku, varsayilan `.unknown`). -/
  grosslyInadequatePrice        : TriBool := .unknown
  /-- m. 278/2-b (7571/2 md.) ispat olcutu: pek asagi fiyat karinesinin aksi ispatlandi mi?
      (Acik doku, varsayilan `.unknown`). -/
  grossUndervaluationRebutted   : TriBool := .unknown
  /-- m. 278/2-c (7571/2 md.) ispat olcutu: omur boyu gelir, intifa veya olunceye kadar bakma
      sozlesmesinde uygun bir karsiligin saglandigi ispatlandi mi? (Acik doku, varsayilan `.unknown`). -/
  adequateConsiderationProvided : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 2004 IIK m. 278/2-a bozulabilir uygulanabilirlik koprusu (`applyDefeasible` ile):
    - Gecersiz/ters tarih veya eksik `kind`/`closeRelation` halinde `.undetermined` doner.
    - Hem `m. 278/1` alisilmis hediye istisnasi (`isCustomaryGift = .yes`) hem de `m. 278/2-a`
      gercek degere uygun ivaz ispati (`realValueConsiderationProven = .yes`) kurali
      `.defeatedByException` durumuna cevirir; ana degerlendirici `evalGratuitousM278` ile
      birebir tutarlidir. -/
def m278_2aDefeasibleApplicability (inp : GratuitousInputM278) : RuleApplicability :=
  if !(isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) then
    .undetermined (.missingFact "iik2004_m278_invalid_calendar_date") []
  else if !dateLe inp.dispositionDate inp.referenceInsolvencyDate then
    .undetermined (.missingFact "iik2004_m278_disposition_after_reference_date") []
  else if !withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate then
    .inapplicablePrereq "iik2004_m278_1_outside_one_year_lookback"
  else
    match inp.kind with
    | none =>
        .undetermined (.missingFact "iik2004_m278_disposition_kind_unknown") []
    | some k =>
        if k != .closeRelationTransfer then
          .inapplicablePrereq "iik2004_m278_2a_not_close_relation_transfer"
        else
          match inp.closeRelation with
          | none =>
              .undetermined (.missingFact "iik2004_m278_2a_close_relation_unknown") []
          | some .none =>
              .inapplicablePrereq "iik2004_m278_2a_no_qualifying_close_relation"
          | some _ =>
              let excGift : RuleApplicability :=
                match inp.isCustomaryGift with
                | .yes     => .applicable
                | .no      => .inapplicablePrereq "iik2004_m278_1_not_customary_gift"
                | .unknown => .undetermined (.openTexture (.custom "iik2004_m278_1_alisilmis_hediye")) []
              let excRealValue : RuleApplicability :=
                match inp.realValueConsiderationProven with
                | .yes     => .applicable
                | .no      => .inapplicablePrereq "iik2004_m278_2a_no_real_value_consideration_proof"
                | .unknown => .undetermined (.openTexture (.custom "iik2004_m278_2a_gercek_degere_uygun_ivaz")) []
              let afterGift :=
                applyDefeasible .applicable excGift "iik2004_m278_1_customary_gift_exempt"
              applyDefeasible afterGift excRealValue "iik2004_m278_2a_rebutted_by_real_value_consideration"

/-- 2004 IIK m. 278 ivazsiz tasarruflarin iptali degerlendiricisi
    (24/12/2025 - 7571/2 md., yururluk 25/12/2025). -/
def evalGratuitousM278 (inp : GratuitousInputM278) : Verdict :=
  if !(isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) then
    Verdict.mkUndet (.missingFact "iik2004_m278_invalid_calendar_date")
  else if !dateLe inp.dispositionDate inp.referenceInsolvencyDate then
    Verdict.mkUndet (.missingFact "iik2004_m278_disposition_after_reference_date")
  else if !withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate then
    Verdict.mkViol "iik2004_m278_1_outside_one_year_lookback"
  else
    match inp.kind with
    | none =>
        Verdict.mkUndet (.missingFact "iik2004_m278_disposition_kind_unknown")
    | some .ordinaryOnerousThirdParty =>
        Verdict.mkViol "iik2004_m278_not_gratuitous_category"
    | some .pureGratuitousOrDonation =>
        match inp.isCustomaryGift with
        | .yes     => Verdict.mkViol "iik2004_m278_1_customary_gift_exempt"
        | .no      => Verdict.mkSat
        | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m278_1_alisilmis_hediye"))
    | some .closeRelationTransfer =>
        match inp.closeRelation with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m278_2a_close_relation_unknown")
        | some .none =>
            Verdict.mkViol "iik2004_m278_2a_no_qualifying_close_relation"
        | some _ =>
            match inp.isCustomaryGift, inp.realValueConsiderationProven with
            | .yes, _ =>
                Verdict.mkViol "iik2004_m278_1_customary_gift_exempt"
            | _, .yes =>
                Verdict.mkViol "iik2004_m278_2a_rebutted_by_real_value_consideration"
            | .no, .no =>
                Verdict.mkSat
            | .unknown, .no =>
                Verdict.mkUndet (.openTexture (.custom "iik2004_m278_1_alisilmis_hediye"))
            | .no, .unknown =>
                Verdict.mkUndet (.openTexture (.custom "iik2004_m278_2a_gercek_degere_uygun_ivaz"))
            | .unknown, .unknown =>
                Verdict.mkUndet
                  (.openTexture (.custom "iik2004_m278_1_alisilmis_hediye"))
                  [.openTexture (.custom "iik2004_m278_2a_gercek_degere_uygun_ivaz")]
    | some .grosslyInadequatePriceContract =>
        match inp.grosslyInadequatePrice, inp.grossUndervaluationRebutted with
        | .no, _         => Verdict.mkViol "iik2004_m278_2b_price_not_grossly_inadequate"
        | _, .yes        => Verdict.mkViol "iik2004_m278_2b_gross_undervaluation_presumption_rebutted"
        | .yes, .no      => Verdict.mkSat
        | .unknown, _    => Verdict.mkUndet (.openTexture (.custom "iik2004_m278_2b_pek_asagi_fiyat"))
        | .yes, .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m278_2b_aksi_ispat"))
    | some .lifeAnnuityUsufructOrCare =>
        match inp.adequateConsiderationProvided with
        | .yes     => Verdict.mkViol "iik2004_m278_2c_rebutted_by_adequate_consideration"
        | .no      => Verdict.mkSat
        | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m278_2c_uygun_karsilik_saglanmasi"))

/-! ### 4. Alt Sistem 3: Acizden dolayi butlan (`2004 IIK m. 279`) ve zarar verme kasti (`m. 280`) -/

/-- 2004 IIK m. 279/1 bent 1-4 sayili aciz donemi tasarruflari.
    4. bent yalniz kisisel haklarin kuvvetlendirilmesi icin tapuya verilen serhleri
    (`personalRightStrengtheningAnnotation`) kapsar; her turlu tapu serhini icermez. -/
inductive InsolvencyDispositionKindM279 where
  /-- m. 279/1-1..4 sayili tasarruflardan degil. -/
  | notEnumerated
  /-- m. 279/1-1: borclu tarafindan mevcut bir borcu temin icin yapilan rehinler. -/
  | pledgeForExistingDebt
  /-- m. 279/1-2: para veya mutat odeme vasitalarindan gayri bir suretle yapilan odemeler. -/
  | unusualPaymentMeans
  /-- m. 279/1-3: vadesi gelmemis borc icin yapilan odemeler. -/
  | paymentOfUnmaturedDebt
  /-- m. 279/1-4 (3494/54 md.): kisisel haklarin kuvvetlendirilmesi icin tapuya verilen serhler. -/
  | personalRightStrengtheningAnnotation
  deriving DecidableEq, Repr

/-- 2004 IIK m. 279 acizden dolayi butlan degerlendirme girdisi.
    Eksik olgular maddi olgu varsayilmaz: `kind` alani `Option` (varsayilan `none`),
    tum `TriBool` alanlari `.unknown` varsayilan degerindedir. -/
structure InsolvencyInputM279 where
  /-- Iptali istenen tasarrufun tarihi. -/
  dispositionDate                  : SimpleDate
  /-- 1 yillik geriye donuk donemin referans tarihi (haciz, mal bulunmamasi sebebiyle aciz
      veya iflasin acilmasi). -/
  referenceInsolvencyDate          : SimpleDate
  /-- m. 279/1: kanundaki "borcunu odemeyen borclu" kosulu (haciz, mal bulunmamasi sebebiyle
      aciz belgesi veya iflasla saptanan borc odememe hali; tasarruf aninda teknik borca
      batiklik ile karistirilmaz). -/
  nonPayingDebtor                  : TriBool := .unknown
  /-- m. 279/1-1..4 tasarruf turu (`none` eksik olgu olarak `.undet`, `some .notEnumerated`
      sayili tasarruf olmamasi sebebiyle `.viol` doner). -/
  kind                             : Option InsolvencyDispositionKindM279 := none
  /-- m. 279/1-1 istisnasi: borclu teminat gostermeyi evvelce taahhut etmis mi? -/
  priorSecurityUndertaking         : TriBool := .unknown
  /-- m. 279/son bozucu savunma: bu tasarruflardan istifade eden kimse borclunun hal ve
      vaziyetini bilmedigini ispatladi mi? (`.yes` -> iptal davasi dinlenmez `.viol`,
      `.unknown` -> `.undet`). -/
  beneficiaryProvedLackOfKnowledge : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 2004 IIK m. 279/1-1 ve m. 279/son bozulabilir uygulanabilirlik koprusu (`applyDefeasible` ile):
    - Onceki teminat taahhudu (`priorSecurityUndertaking = .yes`) veya lehdarin bilmeme ispati
      (`beneficiaryProvedLackOfKnowledge = .yes`), `nonPayingDebtor = .unknown` olsa dahi
      istisnanin ustunlugu nedeniyle kurali `.defeatedByException` yapar ve ana degerlendirici
      `evalInsolvencyM279` ile tum girdilerde birebir tutarlidir. -/
def m279DefeasibleApplicability (inp : InsolvencyInputM279) : RuleApplicability :=
  if !(isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) then
    .undetermined (.missingFact "iik2004_m279_invalid_calendar_date") []
  else if !dateLe inp.dispositionDate inp.referenceInsolvencyDate then
    .undetermined (.missingFact "iik2004_m279_disposition_after_reference_date") []
  else if !withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate then
    .inapplicablePrereq "iik2004_m279_1_outside_one_year_lookback"
  else if inp.kind == some .notEnumerated then
    .inapplicablePrereq "iik2004_m279_1_no_enumerated_disposition"
  else if inp.nonPayingDebtor == .no then
    .inapplicablePrereq "iik2004_m279_1_debtor_not_non_paying"
  else
    let basePrereq : RuleApplicability :=
      match inp.kind, inp.nonPayingDebtor with
      | none, _ =>
          .undetermined (.missingFact "iik2004_m279_1_disposition_kind_unknown") []
      | some _, .unknown =>
          .undetermined (.missingFact "iik2004_m279_1_non_paying_debtor_unknown") []
      | some _, .yes =>
          .applicable
      | some _, .no =>
          .inapplicablePrereq "iik2004_m279_1_debtor_not_non_paying"
    let afterPriorSecurity : RuleApplicability :=
      if inp.kind == some .pledgeForExistingDebt then
        let excPrior : RuleApplicability :=
          match inp.priorSecurityUndertaking with
          | .yes     => .applicable
          | .no      => .inapplicablePrereq "iik2004_m279_1_1_no_prior_security_undertaking"
          | .unknown => .undetermined (.missingFact "iik2004_m279_1_1_prior_security_undertaking_unknown") []
        applyDefeasible basePrereq excPrior "iik2004_m279_1_1_prior_security_undertaking_exempt"
      else
        basePrereq
    let excLack : RuleApplicability :=
      match inp.beneficiaryProvedLackOfKnowledge with
      | .yes     => .applicable
      | .no      => .inapplicablePrereq "iik2004_m279_son_lack_of_knowledge_not_proven"
      | .unknown => .undetermined (.openTexture (.custom "iik2004_m279_son_bilmeme_ispati")) []
    applyDefeasible afterPriorSecurity excLack "iik2004_m279_son_beneficiary_proved_lack_of_knowledge"

/-- 2004 IIK m. 279 acizden dolayi butlan degerlendiricisi. -/
def evalInsolvencyM279 (inp : InsolvencyInputM279) : Verdict :=
  if !(isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) then
    Verdict.mkUndet (.missingFact "iik2004_m279_invalid_calendar_date")
  else if !dateLe inp.dispositionDate inp.referenceInsolvencyDate then
    Verdict.mkUndet (.missingFact "iik2004_m279_disposition_after_reference_date")
  else if !withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate then
    Verdict.mkViol "iik2004_m279_1_outside_one_year_lookback"
  else
    let vKind : Verdict :=
      match inp.kind with
      | none =>
          Verdict.mkUndet (.missingFact "iik2004_m279_1_disposition_kind_unknown")
      | some .notEnumerated =>
          Verdict.mkViol "iik2004_m279_1_no_enumerated_disposition"
      | some .pledgeForExistingDebt =>
          match inp.priorSecurityUndertaking with
          | .yes     => Verdict.mkViol "iik2004_m279_1_1_prior_security_undertaking_exempt"
          | .no      => Verdict.mkSat
          | .unknown => Verdict.mkUndet (.missingFact "iik2004_m279_1_1_prior_security_undertaking_unknown")
      | some .unusualPaymentMeans
      | some .paymentOfUnmaturedDebt
      | some .personalRightStrengtheningAnnotation =>
          Verdict.mkSat
    let vNonPaying :=
      triToMissingFactVerdict
        "iik2004_m279_1_non_paying_debtor_unknown"
        "iik2004_m279_1_debtor_not_non_paying"
        inp.nonPayingDebtor
    let vDefeater : Verdict :=
      match inp.beneficiaryProvedLackOfKnowledge with
      | .yes     => Verdict.mkViol "iik2004_m279_son_beneficiary_proved_lack_of_knowledge"
      | .no      => Verdict.mkSat
      | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m279_son_bilmeme_ispati"))
    Verdict.andAll [vKind, vNonPaying, vDefeater]

/-- 2004 IIK m. 280 zarar verme kastindan dolayi iptal degerlendirme girdisi.
    Kanonik metinde `m. 280/2` 17/7/2003 tarihli ve 4949/103 md. ile mulgadir; bu nedenle
    yakin hisim/es karinesi `m. 280/3`, ticari isletme/emtia devri ve bir kismini iktisapla
    isyerini sonradan isgal karinesi `m. 280/son` (kanonik 4. fikra) olarak atiflanir.
    Tum sonuc-belirleyici `TriBool` alanlari `.unknown` varsayilan degerindedir. -/
structure IntentToHarmInputM280 where
  /-- Iptali istenen islemin gerceklestigi tarih. -/
  dispositionDate                                      : SimpleDate
  /-- m. 280/1: borclunun malvarligi borclarina yetmiyor mu? -/
  assetsInsufficient                                   : TriBool := .unknown
  /-- m. 280/1: borclunun alacaklilarina zarar verme kasti var mi? -/
  debtorIntentToHarm                                   : TriBool := .unknown
  /-- m. 280/1: islemin diger tarafi borclunun mali durumunu ve zarar verme kastini biliyor
      muydu veya bilinmesini gerektiren acik emareler mevcut muydu? -/
  thirdPartyKnewOrClearSigns                           : TriBool := .unknown
  /-- m. 280/1 c. 2: borclu aleyhine haciz veya iflas yoluyla takip yapildi mi? -/
  trackingInitiated                                    : TriBool := .unknown
  /-- m. 280/1 c. 2: haciz veya iflas yoluyla takibin baslatildigi tarih (islemin gerceklestigi
      tarihten itibaren 5 yil icinde olmalidir). -/
  trackingInitiationDate                               : Option SimpleDate := none
  /-- m. 280/3 (mulga 2. fikra sonrasi): ucuncu sahis borclunun esi, usul/furuu, 3. derece
      dahil kan/sihri hismi, evlat edineni veya evlatligi mi? -/
  m280_3CloseRelative                                  : Bool := false
  /-- Yargitay uygulamasi (`extendM280_3ToOrganicTie`): borclu ile organik bag / yakin
      ticari iliski mevcut mu? -/
  isOrganicTieOrCloseAssociate                         : Bool := false
  /-- m. 280/3 curutme (m. 279/son atfi): ucuncu sahis borclunun durumunu bilmedigini
      ispatladi mi? -/
  m280_3PresumptionRebutted                            : TriBool := .unknown
  /-- m. 280/son (kanonik 4. fikra, mulga 2. fikra nedeniyle): ticari isletmenin veya
      isyerindeki mevcut ticari emtianin tamamini veya muhim bir kismini devir veya satin
      alma hali mevcut mu? -/
  isCommercialEnterpriseOrSubstantialInventoryTransfer : Bool := false
  /-- m. 280/son (kanonik 4. fikra): isyerindeki mevcut ticari emtianin bir kismini iktisapla
      beraber isyerini sonradan isgal etme hali mevcut mu? -/
  acquiredPortionOfInventoryAndOccupiedPremises        : Bool := false
  /-- m. 280/son c. 2 curutme (yol 1): devir, satis veya terk tarihinden en az 3 ay evvel
      iptal davasini acan alacakliya keyfiyetin yazili olarak bildirilmesi. -/
  prior3MonthWrittenNoticeToCreditor                   : TriBool := .unknown
  /-- m. 280/son c. 2 curutme (yol 2 - olagan ilan): devir, satis veya terk tarihinden en az
      3 ay evvel ticari isletmenin bulundugu yerde gorulebilir levhalari asmakla beraber
      Ticaret Sicili Gazetesiyle ilan olunmasi. -/
  prior3MonthRegistryAndVisibleSign                    : TriBool := .unknown
  /-- m. 280/son c. 2 curutme (yol 3 - alternatif ilan on sarti): gorulebilir levha ve Ticaret
      Sicili Gazetesi ile olagan ilan yonteminin mumkun olmamasi ("bu mumkun olmadigi takdirde"). -/
  ordinaryPublicationImpossible                        : TriBool := .unknown
  /-- m. 280/son c. 2 curutme (yol 3 - alternatif ilan araci): olagan ilan mumkun olmadiginda
      butun alacaklilarin ittilaini temin edecek sekilde munasip vasitalarla en az 3 ay evvel
      ilan olunmasi. -/
  prior3MonthAppropriateMeansNoticeToAllCreditors      : TriBool := .unknown
  deriving DecidableEq, Repr

/-- 2004 IIK m. 280/1 c. 2 bes yillik takip baslatma sarti degerlendiricisi. -/
def evalM280FiveYearTracking (inp : IntentToHarmInputM280) : Verdict :=
  if !isValidSimpleDate inp.dispositionDate then
    Verdict.mkUndet (.missingFact "iik2004_m280_invalid_disposition_date")
  else
    match inp.trackingInitiated with
    | .no      => Verdict.mkViol "iik2004_m280_1_no_seizure_or_bankruptcy_tracking"
    | .unknown => Verdict.mkUndet (.missingFact "iik2004_m280_1_tracking_status_unknown")
    | .yes     =>
        match inp.trackingInitiationDate with
        | none =>
            Verdict.mkUndet (.missingFact "iik2004_m280_1_tracking_date_unknown")
        | some tDate =>
            if !isValidSimpleDate tDate then
              Verdict.mkUndet (.missingFact "iik2004_m280_1_invalid_tracking_date")
            else if !dateLe inp.dispositionDate tDate then
              Verdict.mkUndet (.missingFact "iik2004_m280_1_tracking_before_disposition")
            else
              evalVerifiedDeadlineBound
                tDate
                (rawFiveYearDeadline inp.dispositionDate)
                "iik2004_m280_1_five_year_tracking_window_expired"
                "iik2004_m280_1_religious_holiday_calendar_out_of_coverage"

/-- 2004 IIK m. 280/1 ve m. 280/3 (mulga 2. fikra sonrasi) ucuncu kisinin bilme veya
    acik emare unsuru. -/
def evalM280KnowledgeElement (r : ConveyanceReading) (inp : IntentToHarmInputM280) : Verdict :=
  let m280_3Active : Bool :=
    inp.m280_3CloseRelative ||
      (r.extendM280_3ToOrganicTie && inp.isOrganicTieOrCloseAssociate)
  if m280_3Active then
    match inp.thirdPartyKnewOrClearSigns with
    | .yes => Verdict.mkSat
    | _    =>
        match inp.m280_3PresumptionRebutted with
        | .no      => Verdict.mkSat
        | .yes     => Verdict.mkViol "iik2004_m280_3_presumption_rebutted"
        | .unknown => Verdict.mkUndet (.openTexture (.custom "iik2004_m280_3_karine_curutme_ispati"))
  else
    triToOpenTextureVerdict
      "iik2004_m280_1_ucuncu_kisi_bilme_acik_emare"
      "iik2004_m280_1_third_party_no_knowledge_or_clear_signs"
      inp.thirdPartyKnewOrClearSigns

/-- 2004 IIK m. 280/son (kanonik 4. fikra, mulga 2. fikra nedeniyle) ticari isletme, muhim
    emtia devri veya emtianin bir kismini iktisapla beraber isyerini sonradan isgal karinesi:
    - 3 ay onceden yazili bildirim (yol 1),
    - Ticaret Sicili Gazetesi + gorulebilir levha (yol 2), veya
    - olagan ilanin mumkun olmamasi (`ordinaryPublicationImpossible = .yes`) VE butun
      alacaklilarin ittilaini temin edecek munasip vasitalarla ilan
      (`prior3MonthAppropriateMeansNoticeToAllCreditors = .yes`) (yol 3)
    ispatlanirsa karine curutulur (`.viol`). -/
def evalM280CommercialPresumption (inp : IntentToHarmInputM280) : Verdict :=
  let triggered : Bool :=
    inp.isCommercialEnterpriseOrSubstantialInventoryTransfer ||
      inp.acquiredPortionOfInventoryAndOccupiedPremises
  if !triggered then
    Verdict.mkViol "iik2004_m280_son_not_commercial_enterprise_or_premises_transfer"
  else
    let altPathProven : Bool :=
      inp.ordinaryPublicationImpossible == .yes &&
        inp.prior3MonthAppropriateMeansNoticeToAllCreditors == .yes
    let altPathEliminated : Bool :=
      inp.ordinaryPublicationImpossible == .no ||
        inp.prior3MonthAppropriateMeansNoticeToAllCreditors == .no
    if inp.prior3MonthWrittenNoticeToCreditor == .yes ||
        inp.prior3MonthRegistryAndVisibleSign == .yes ||
        altPathProven then
      Verdict.mkViol "iik2004_m280_son_rebutted_by_3month_notice_or_publication"
    else if inp.prior3MonthWrittenNoticeToCreditor == .no &&
        inp.prior3MonthRegistryAndVisibleSign == .no &&
        altPathEliminated then
      Verdict.mkSat
    else
      Verdict.mkUndet (.missingFact "iik2004_m280_son_rebuttal_notice_or_publication_unknown")

/-- 2004 IIK m. 280 zarar verme kastindan dolayi iptal degerlendiricisi
    (`m. 280/1`, mulga `m. 280/2`, `m. 280/3` ve `m. 280/son`). -/
def evalIntentToHarmM280 (r : ConveyanceReading) (inp : IntentToHarmInputM280) : Verdict :=
  if !isValidSimpleDate inp.dispositionDate then
    Verdict.mkUndet (.missingFact "iik2004_m280_invalid_disposition_date")
  else
    let vAssets :=
      triToMissingFactVerdict
        "iik2004_m280_1_assets_insufficiency_unknown"
        "iik2004_m280_1_assets_sufficient"
        inp.assetsInsufficient
    let vTracking := evalM280FiveYearTracking inp
    let vIntent :=
      triToOpenTextureVerdict
        "iik2004_m280_1_borclu_zarar_verme_kasti"
        "iik2004_m280_1_no_debtor_intent_to_harm"
        inp.debtorIntentToHarm
    let vDirectPath := Verdict.and vIntent (evalM280KnowledgeElement r inp)
    let vIntentAndKnowledge := Verdict.or vDirectPath (evalM280CommercialPresumption inp)
    Verdict.andAll [vAssets, vTracking, vIntentAndKnowledge]

/-! ### 5. Alt Sistem 4: Iadenin sumulu ve ucuncu kisinin nakdi tazminat siniri (`2004 IIK m. 283`) -/

/-- 2004 IIK m. 283/1 ve m. 283/2 uyarinca talep edilen veya kurulan hukum sekli. -/
inductive RestitutionReliefModeM283 where
  /-- m. 283/1: tasinmaz kaydinin tashihine mahal olmadan alacakliya haciz ve satis yetkisi. -/
  | seizureAndSaleWithoutTitleChange
  /-- m. 283/1'e aykiri: tapu iptali ve borclu adina tescil / kaydin tashihi talebi. -/
  | requiresTitleCancellationAndTransferToDebtor
  /-- m. 283/2: ucuncu kisinin mali elden cikarmasi halinde nakden tazmin (bedele donusme). -/
  | cashCompensationForDisposedAsset
  deriving DecidableEq, Repr

/-- 2004 IIK m. 283/2: ucuncu kisinin nakdi tazminat ust siniri (`min(elCikarmaDegeri, alacak)`).
    Ucuncu kisinin sorumlulugu davacinin alacagindan asla fazla olamaz. -/
def m283_2CashCompensationCap (assetValueAtDisposal plaintiffClaimAmount : Nat) : Nat :=
  Nat.min assetValueAtDisposal plaintiffClaimAmount

/-- 2004 IIK m. 283/son: iyi niyetli bagislananin sorumluluk ust siniri
    (`min(davaZamanindaElindeKalan, alacak)`). -/
def m283_sonGoodFaithDoneeCap (remainingHandValue plaintiffClaimAmount : Nat) : Nat :=
  Nat.min remainingHandValue plaintiffClaimAmount

/-- 2004 IIK m. 283 iade ve nakdi tazminat siniri girdisi.
    Eksik girdiler maddi olgu veya sifir tutar sayilmaz: `reliefMode` ve tum parasal
    tutarlar `Option` (varsayilan `none`), tum `TriBool` alanlari `.unknown` degerindedir.
    Bilinmeyen tutar (`none`) ile sifir tutar (`some 0`) acikca ayrilir. -/
structure RestitutionInputM283 where
  /-- Talep edilen veya hukmedilen infaz/iade sekli (`none` -> `.undet`). -/
  reliefMode              : Option RestitutionReliefModeM283 := none
  /-- m. 283/2: ucuncu kisi dava konusu mali elden cikardi mi? -/
  thirdPartyDisposedAsset : TriBool := .unknown
  /-- m. 283/son: ucuncu kisi iyi niyetli bagislanan sifatinda mi? -/
  isGoodFaithDonee        : TriBool := .unknown
  /-- Davacinin takip konusu alacagi (kurus; `none` = bilinmeyen, `some 0` = sifir). -/
  plaintiffClaimAmount    : Option Nat := none
  /-- Mal elden cikarildigi tarihteki degeri (kurus; `none` = bilinmeyen, `some 0` = sifir). -/
  assetValueAtDisposal    : Option Nat := none
  /-- Iyi niyetli bagislananin dava zamaninda elinde kalan miktar (m. 283/son, kurus;
      `none` = bilinmeyen, `some 0` = sifir). -/
  remainingHandValue      : Option Nat := none
  /-- Talep edilen veya hukmedilen nakdi tazminat / iade tutari (kurus;
      `none` = bilinmeyen, `some 0` = sifir). -/
  proposedCompensation    : Option Nat := none
  deriving DecidableEq, Repr

/-- 2004 IIK m. 283 iadenin sumulu ve tazminat tavani degerlendiricisi:
    - `m. 283/1`: tapu kaydinin tashihini (iptal ve borclu adina tescil) aramak daima `.viol`.
    - `m. 283/2`: elden cikarilan malda nakdi tazminat `min(assetValueAtDisposal, plaintiffClaimAmount)`
      ile sinirlidir; davacinin alacagini veya malin elden cikarma degerini asan tutar daima `.viol`.
      Gerekli parasal tutarlardan herhangi biri `none` iken asla `.sat` donmez, `.undet` doner.
    - `m. 283/son`: iyi niyetli bagislanan yalniz dava zamaninda elinde kalan miktarla
      (`remainingHandValue`) sinirli olarak sorumludur. -/
def evalRestitutionM283 (inp : RestitutionInputM283) : Verdict :=
  match inp.reliefMode with
  | none =>
      Verdict.mkUndet (.missingFact "iik2004_m283_relief_mode_unknown")
  | some .requiresTitleCancellationAndTransferToDebtor =>
      Verdict.mkViol "iik2004_m283_1_title_rectification_prohibited"
  | some .seizureAndSaleWithoutTitleChange =>
      match inp.thirdPartyDisposedAsset with
      | .yes     => Verdict.mkViol "iik2004_m283_2_asset_disposed_must_convert_to_cash"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m283_disposal_status_unknown")
      | .no      =>
          match inp.isGoodFaithDonee with
          | .no => Verdict.mkSat
          | .unknown =>
              Verdict.mkUndet (.openTexture (.custom "iik2004_m283_son_iyi_niyetli_bagislanan"))
          | .yes =>
              match inp.proposedCompensation, inp.remainingHandValue, inp.plaintiffClaimAmount with
              | none, _, _ =>
                  Verdict.mkUndet (.missingFact "iik2004_m283_son_proposed_amount_unknown")
              | _, none, _ =>
                  Verdict.mkUndet (.missingFact "iik2004_m283_son_remaining_hand_value_unknown")
              | _, _, none =>
                  Verdict.mkUndet (.missingFact "iik2004_m283_plaintiff_claim_amount_unknown")
              | some prop, some hand, some claim =>
                  let vHand : Verdict :=
                    if prop ≤ hand then Verdict.mkSat
                    else Verdict.mkViol "iik2004_m283_son_exceeds_good_faith_donee_remaining_hand"
                  let vClaim : Verdict :=
                    if prop ≤ claim then Verdict.mkSat
                    else Verdict.mkViol "iik2004_m283_2_compensation_exceeds_plaintiff_claim"
                  Verdict.and vHand vClaim
  | some .cashCompensationForDisposedAsset =>
      match inp.thirdPartyDisposedAsset with
      | .no      => Verdict.mkViol "iik2004_m283_2_cash_requires_third_party_disposal"
      | .unknown => Verdict.mkUndet (.missingFact "iik2004_m283_2_disposal_status_unknown")
      | .yes     =>
          match inp.proposedCompensation, inp.plaintiffClaimAmount, inp.assetValueAtDisposal with
          | none, _, _ =>
              Verdict.mkUndet (.missingFact "iik2004_m283_2_proposed_compensation_unknown")
          | _, none, _ =>
              Verdict.mkUndet (.missingFact "iik2004_m283_2_plaintiff_claim_amount_unknown")
          | _, _, none =>
              Verdict.mkUndet (.missingFact "iik2004_m283_2_asset_value_at_disposal_unknown")
          | some prop, some claim, some assetVal =>
              match inp.isGoodFaithDonee with
              | .unknown =>
                  Verdict.mkUndet (.openTexture (.custom "iik2004_m283_son_iyi_niyetli_bagislanan"))
              | .no =>
                  let vClaim : Verdict :=
                    if prop > claim then
                      Verdict.mkViol "iik2004_m283_2_compensation_exceeds_plaintiff_claim"
                    else
                      Verdict.mkSat
                  let vAsset : Verdict :=
                    if prop > assetVal then
                      Verdict.mkViol "iik2004_m283_2_compensation_exceeds_asset_value"
                    else
                      Verdict.mkSat
                  Verdict.andAll [vClaim, vAsset, Verdict.mkSat]
              | .yes =>
                  match inp.remainingHandValue with
                  | none =>
                      Verdict.mkUndet (.missingFact "iik2004_m283_son_remaining_hand_value_unknown")
                  | some hand =>
                      let vClaim : Verdict :=
                        if prop > claim then
                          Verdict.mkViol "iik2004_m283_2_compensation_exceeds_plaintiff_claim"
                        else
                          Verdict.mkSat
                      let vAsset : Verdict :=
                        if prop > assetVal then
                          Verdict.mkViol "iik2004_m283_2_compensation_exceeds_asset_value"
                        else
                          Verdict.mkSat
                      let vDonee : Verdict :=
                        if prop > hand then
                          Verdict.mkViol "iik2004_m283_son_exceeds_remaining_hand_value"
                        else
                          Verdict.mkSat
                      Verdict.andAll [vClaim, vAsset, vDonee]

/-! ### 6. Butunlesik tasarrufun iptali degerlendiricisi (`m. 277-284`) -/

/-- Davada dayanilan maddi iptal sebebi (`m. 278`, `m. 279`, `m. 280` veya alternatif birlesim). -/
inductive AnnulmentGroundSelection where
  | gratuitousM278 (inp : GratuitousInputM278)
  | insolvencyM279 (inp : InsolvencyInputM279)
  | intentToHarmM280 (inp : IntentToHarmInputM280)
  | alternativeAny
      (m278 : Option GratuitousInputM278 := none)
      (m279 : Option InsolvencyInputM279 := none)
      (m280 : Option IntentToHarmInputM280 := none)
  deriving DecidableEq, Repr

/-- Butunlesik davada secilen tum maddi iptal dayanaklarinin, `m. 284` hak dusurucu sure
    hesabindaki tasarruf tarihiyle (`expectedDate`) ayni olup olmadigini denetler.
    Ayni davada farkli tasarruf tarihleri verilerek 5 yillik hak dusurucu surenin
    asilmasini engeller. -/
def groundMatchesDispositionDate (expectedDate : SimpleDate) : AnnulmentGroundSelection → Bool
  | .gratuitousM278 inp   => inp.dispositionDate == expectedDate
  | .insolvencyM279 inp   => inp.dispositionDate == expectedDate
  | .intentToHarmM280 inp => inp.dispositionDate == expectedDate
  | .alternativeAny o278 o279 o280 =>
      (match o278 with | none => true | some g => g.dispositionDate == expectedDate) &&
      (match o279 with | none => true | some i => i.dispositionDate == expectedDate) &&
      (match o280 with | none => true | some h => h.dispositionDate == expectedDate)

/-- Maddi iptal sebebi degerlendiricisi: `m. 278`, `m. 279` ve `m. 280` birbirine alternatif
    dayanaklardir (`Verdict.orAll`). -/
def evalAnnulmentGround (r : ConveyanceReading) : AnnulmentGroundSelection → Verdict
  | .gratuitousM278 inp   => evalGratuitousM278 inp
  | .insolvencyM279 inp   => evalInsolvencyM279 inp
  | .intentToHarmM280 inp => evalIntentToHarmM280 r inp
  | .alternativeAny o278 o279 o280 =>
      let vs : List Verdict :=
        (o278.map evalGratuitousM278).toList ++
        (o279.map evalInsolvencyM279).toList ++
        (o280.map (evalIntentToHarmM280 r)).toList
      Verdict.orAll "iik2004_no_annulment_ground_supplied" vs

/-- Tam tasarrufun iptali davasi dosyasi (`m. 277`, `m. 284`, `m. 278-280`, `m. 283`). -/
structure FraudulentConveyanceCase where
  standing    : StandingInputM277 := {}
  forfeiture  : ForfeitureInputM284
  ground      : AnnulmentGroundSelection
  restitution : RestitutionInputM283 := {}
  deriving DecidableEq, Repr

/-- Dort alt sistemin ayri sonuclarini ve kumulatif genel hukmu tasiyan sonuc kaydi. -/
structure FraudulentConveyanceResult where
  standingVerdict    : Verdict
  forfeitureVerdict  : Verdict
  groundVerdict      : Verdict
  restitutionVerdict : Verdict
  overallVerdict     : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 277, 278, 279, 280, 283 ve 284 butunlesik tasarrufun iptali degerlendiricisi:
    - Once `forfeiture.dispositionDate` ile secilen tum maddi iptal dayanaklarindaki
      `dispositionDate` alanlarinin esitligini (`groundMatchesDispositionDate`) zorunlu kilar;
      tutarsiz tarihlerde asla `.sat` donmez, kesin `.undet` doner.
    - Ardindan davaci sifati (`m. 277`), 5 yillik hak dusurucu sure (`m. 284`), en az bir
      maddi iptal sebebi (`m. 278`/`m. 279`/`m. 280`) ve hukuka uygun iade/tazminat
      kapsamini (`m. 283`) kumulatif olarak (`Verdict.andAll`) denetler.
    - Kapsam notu: `2004 IIK m. 281` (ozellikle m. 281/3 davalilardan herhangi birinin
      davacinin alacagini odemesi sebebiyle davanin reddi ile basit yargilama/ihtiyati
      haciz hukumleri) ve `2004 IIK m. 282` (davali sifati ve iyi niyetli ucuncu sahislarin
      haklarinin korunmasi) bu modul kapsami disindadir. -/
def evalFraudulentConveyance (r : ConveyanceReading) (c : FraudulentConveyanceCase) :
    FraudulentConveyanceResult :=
  let vStand := evalStandingM277 r c.standing
  let vForf  := evalForfeitureM284 c.forfeiture
  let vGrd   := evalAnnulmentGround r c.ground
  let vRest  := evalRestitutionM283 c.restitution
  let vOverall :=
    if groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground then
      Verdict.andAll [vStand, vForf, vGrd, vRest]
    else
      Verdict.mkUndet (.missingFact "iik2004_case_inconsistent_disposition_dates")
  { standingVerdict    := vStand
    forfeitureVerdict  := vForf
    groundVerdict      := vGrd
    restitutionVerdict := vRest
    overallVerdict     := vOverall }

/-! ### 7. Referans tanik vakalari (NC44 ve NC45 pozitif ikizleri icin) -/

/-- NC44 tanigi (`7571/2` yururluk tarihi 25/12/2025 sonrasi):
    tasarruf `2026-01-10`, aciz belgesi `2027-06-15` (1 yillik `m. 278/1` geriye donuk
    donemin disinda, cunku 12 aylik sinir `2027-01-10`!) ama dava `2028-02-10` (5 yillik
    `m. 284` hak dusurucu suresi icinde!). `m. 284` suresinin icinde kalmak, `m. 278/1`
    1 yillik donem sartini asla ikame etmez: `forfeitureVerdict = .sat`, ancak
    `groundVerdict = .viol` ve `overallVerdict = .viol`. -/
def witnessM278OutsideOneYearWithinM284FiveYear : FraudulentConveyanceCase :=
  { standing :=
      { hasInsolvencyCertAtFiling := .yes
        debtOriginatedBeforeDisposition := .yes }
    forfeiture :=
      { dispositionDate := ⟨2026, 1, 10⟩
        lawsuitFilingDate := ⟨2028, 2, 10⟩ }
    ground := .gratuitousM278
      { dispositionDate := ⟨2026, 1, 10⟩
        referenceInsolvencyDate := ⟨2027, 6, 15⟩
        kind := some .pureGratuitousOrDonation
        isCustomaryGift := .no }
    restitution :=
      { reliefMode := some .seizureAndSaleWithoutTitleChange
        thirdPartyDisposedAsset := .no
        isGoodFaithDonee := .no } }

/-- NC45 tanigi 1 (`m. 283/2`): ucuncu kisi 2.000.000 TL degerindeki mali elden cikarmistir,
    ancak davacinin alacagi 500.000 TL'dir. 1.500.000 TL nakdi tazminat malin degerinden dusuk
    olsa bile davacinin alacagini astigi icin `m. 283/2` uyarinca `.viol` doner. -/
def witnessM283CashExceedsClaim : RestitutionInputM283 :=
  { reliefMode := some .cashCompensationForDisposedAsset
    thirdPartyDisposedAsset := .yes
    isGoodFaithDonee := .no
    plaintiffClaimAmount := some 50000000
    assetValueAtDisposal := some 200000000
    proposedCompensation := some 150000000 }

/-- NC45 tanigi 2 (`m. 283/1`): tapu kaydinin iptali ve borclu adina tescil (kaydin tashihi)
    talebi `m. 283/1` uyarinca daima `.viol` doner. -/
def witnessM283RequiresTitleChange : RestitutionInputM283 :=
  { reliefMode := some .requiresTitleCancellationAndTransferToDebtor
    thirdPartyDisposedAsset := .no
    isGoodFaithDonee := .no
    plaintiffClaimAmount := some 50000000
    assetValueAtDisposal := some 200000000 }

/-! ### 8. Ic yardimci catismasizlik lemmalari -/

private theorem statusAnd_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    statusAnd a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [statusAnd]

private theorem statusOr_ne_conf {a b : StatusTag} (ha : a ≠ .conf) (hb : b ≠ .conf) :
    statusOr a b ≠ .conf := by
  cases a <;> cases b <;> simp_all [statusOr]

private theorem statusAnd_viol_left {a b : StatusTag} (ha : a = .viol) (hb : b ≠ .conf) :
    statusAnd a b = .viol := by
  cases b <;> simp_all [statusAnd]

private theorem statusAnd_viol_right {a b : StatusTag} (ha : a ≠ .conf) (hb : b = .viol) :
    statusAnd a b = .viol := by
  cases a <;> simp_all [statusAnd]

private theorem verdict_and_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf :=
  statusAnd_ne_conf ha hb

private theorem verdict_or_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.or a b).status ≠ .conf :=
  statusOr_ne_conf ha hb

private theorem triToMissingFactVerdict_ne_conf (m v : String) (t : TriBool) :
    (triToMissingFactVerdict m v t).status ≠ .conf := by
  cases t <;> simp [triToMissingFactVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem triToOpenTextureVerdict_ne_conf (m v : String) (t : TriBool) :
    (triToOpenTextureVerdict m v t).status ≠ .conf := by
  cases t <;> simp [triToOpenTextureVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalVerifiedDeadlineBound_ne_conf (e r : SimpleDate) (c1 c2 : String) :
    (evalVerifiedDeadlineBound e r c1 c2).status ≠ .conf := by
  unfold evalVerifiedDeadlineBound
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

private theorem evalStandingM277_ne_conf (r : ConveyanceReading) (s : StandingInputM277) :
    (evalStandingM277 r s).status ≠ .conf := by
  unfold evalStandingM277
  apply verdict_and_ne_conf
  · apply verdict_or_ne_conf
    · split
      · exact verdict_or_ne_conf (triToMissingFactVerdict_ne_conf _ _ _) (triToMissingFactVerdict_ne_conf _ _ _)
      · exact triToMissingFactVerdict_ne_conf _ _ _
    · exact triToMissingFactVerdict_ne_conf _ _ _
  · split
    · exact triToMissingFactVerdict_ne_conf _ _ _
    · simp [Verdict.mkSat]

private theorem evalForfeitureM284_ne_conf (inp : ForfeitureInputM284) :
    (evalForfeitureM284 inp).status ≠ .conf := by
  unfold evalForfeitureM284
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · exact evalVerifiedDeadlineBound_ne_conf _ _ _ _

private theorem evalGratuitousM278_ne_conf (inp : GratuitousInputM278) :
    (evalGratuitousM278 inp).status ≠ .conf := by
  unfold evalGratuitousM278
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkViol]
      · cases inp.kind with
        | none => simp [Verdict.mkUndet]
        | some k =>
            cases k with
            | ordinaryOnerousThirdParty => simp [Verdict.mkViol]
            | pureGratuitousOrDonation =>
                cases inp.isCustomaryGift <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
            | closeRelationTransfer =>
                cases inp.closeRelation with
                | none => simp [Verdict.mkUndet]
                | some rel =>
                    cases rel with
                    | none => simp [Verdict.mkViol]
                    | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
                    | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
                        cases inp.isCustomaryGift <;> cases inp.realValueConsiderationProven <;>
                          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
            | grosslyInadequatePriceContract =>
                cases inp.grosslyInadequatePrice <;> cases inp.grossUndervaluationRebutted <;>
                  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
            | lifeAnnuityUsufructOrCare =>
                cases inp.adequateConsiderationProvided <;>
                  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalInsolvencyM279_ne_conf (inp : InsolvencyInputM279) :
    (evalInsolvencyM279 inp).status ≠ .conf := by
  unfold evalInsolvencyM279
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkViol]
      · simp only [Verdict.andAll, List.foldl]
        apply verdict_and_ne_conf
        · apply verdict_and_ne_conf
          · cases inp.kind with
            | none => simp [Verdict.mkUndet]
            | some k =>
                cases k with
                | notEnumerated => simp [Verdict.mkViol]
                | pledgeForExistingDebt =>
                    cases inp.priorSecurityUndertaking <;>
                      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
                | unusualPaymentMeans => simp [Verdict.mkSat]
                | paymentOfUnmaturedDebt => simp [Verdict.mkSat]
                | personalRightStrengtheningAnnotation => simp [Verdict.mkSat]
          · exact triToMissingFactVerdict_ne_conf _ _ _
        · cases inp.beneficiaryProvedLackOfKnowledge <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalM280FiveYearTracking_ne_conf (inp : IntentToHarmInputM280) :
    (evalM280FiveYearTracking inp).status ≠ .conf := by
  unfold evalM280FiveYearTracking
  by_cases h0 : (!isValidSimpleDate inp.dispositionDate) = true
  · simp [h0, Verdict.mkUndet]
  · simp only [h0]
    cases inp.trackingInitiated with
    | no => simp [Verdict.mkViol]
    | unknown => simp [Verdict.mkUndet]
    | yes =>
        cases inp.trackingInitiationDate with
        | none => simp [Verdict.mkUndet]
        | some tDate =>
            by_cases h1 : (!isValidSimpleDate tDate) = true
            · simp [h1, Verdict.mkUndet]
            · by_cases h2 : (!dateLe inp.dispositionDate tDate) = true
              · simp [h1, h2, Verdict.mkUndet]
              · simp only [h1, h2]
                exact evalVerifiedDeadlineBound_ne_conf _ _ _ _

private theorem evalM280KnowledgeElement_ne_conf (r : ConveyanceReading) (inp : IntentToHarmInputM280) :
    (evalM280KnowledgeElement r inp).status ≠ .conf := by
  unfold evalM280KnowledgeElement
  by_cases hm : (inp.m280_3CloseRelative || (r.extendM280_3ToOrganicTie && inp.isOrganicTieOrCloseAssociate)) = true
  · simp only [hm, ite_true]
    cases inp.thirdPartyKnewOrClearSigns with
    | yes => simp [Verdict.mkSat]
    | no => cases inp.m280_3PresumptionRebutted <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    | unknown => cases inp.m280_3PresumptionRebutted <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · simp only [hm]
    exact triToOpenTextureVerdict_ne_conf _ _ _

private theorem evalM280CommercialPresumption_ne_conf (inp : IntentToHarmInputM280) :
    (evalM280CommercialPresumption inp).status ≠ .conf := by
  unfold evalM280CommercialPresumption
  dsimp only
  split
  · simp [Verdict.mkViol]
  · split
    · simp [Verdict.mkViol]
    · split
      · simp [Verdict.mkSat]
      · simp [Verdict.mkUndet]

private theorem evalIntentToHarmM280_ne_conf (r : ConveyanceReading) (inp : IntentToHarmInputM280) :
    (evalIntentToHarmM280 r inp).status ≠ .conf := by
  unfold evalIntentToHarmM280
  split
  · simp [Verdict.mkUndet]
  · simp only [Verdict.andAll, List.foldl]
    apply verdict_and_ne_conf
    · apply verdict_and_ne_conf
      · exact triToMissingFactVerdict_ne_conf _ _ _
      · exact evalM280FiveYearTracking_ne_conf inp
    · apply verdict_or_ne_conf
      · exact verdict_and_ne_conf (triToOpenTextureVerdict_ne_conf _ _ _) (evalM280KnowledgeElement_ne_conf r inp)
      · exact evalM280CommercialPresumption_ne_conf inp

private theorem foldl_or_ne_conf (acc : Verdict) (vs : List Verdict)
    (hacc : acc.status ≠ .conf) (hvs : ∀ v ∈ vs, v.status ≠ .conf) :
    (vs.foldl Verdict.or acc).status ≠ .conf := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      simp only [List.foldl]
      apply ih
      · exact verdict_or_ne_conf hacc (hvs x (by simp))
      · intro v hv
        exact hvs v (by simp [hv])

private theorem evalAnnulmentGround_ne_conf (r : ConveyanceReading) (g : AnnulmentGroundSelection) :
    (evalAnnulmentGround r g).status ≠ .conf := by
  cases g with
  | gratuitousM278 inp => exact evalGratuitousM278_ne_conf inp
  | insolvencyM279 inp => exact evalInsolvencyM279_ne_conf inp
  | intentToHarmM280 inp => exact evalIntentToHarmM280_ne_conf r inp
  | alternativeAny o278 o279 o280 =>
      have hall :
          ∀ v ∈ (o278.map evalGratuitousM278).toList ++
            (o279.map evalInsolvencyM279).toList ++
            (o280.map (evalIntentToHarmM280 r)).toList,
            v.status ≠ .conf := by
        intro v hv
        cases o278 with
        | none =>
            cases o279 with
            | none =>
                cases o280 with
                | none => simp at hv
                | some x =>
                    simp at hv
                    rw [hv]
                    exact evalIntentToHarmM280_ne_conf r x
            | some y =>
                cases o280 with
                | none =>
                    simp at hv
                    rw [hv]
                    exact evalInsolvencyM279_ne_conf y
                | some x =>
                    simp at hv
                    rcases hv with rfl | rfl
                    · exact evalInsolvencyM279_ne_conf y
                    · exact evalIntentToHarmM280_ne_conf r x
        | some z =>
            cases o279 with
            | none =>
                cases o280 with
                | none =>
                    simp at hv
                    rw [hv]
                    exact evalGratuitousM278_ne_conf z
                | some x =>
                    simp at hv
                    rcases hv with rfl | rfl
                    · exact evalGratuitousM278_ne_conf z
                    · exact evalIntentToHarmM280_ne_conf r x
            | some y =>
                cases o280 with
                | none =>
                    simp at hv
                    rcases hv with rfl | rfl
                    · exact evalGratuitousM278_ne_conf z
                    · exact evalInsolvencyM279_ne_conf y
                | some x =>
                    simp at hv
                    rcases hv with rfl | rfl | rfl
                    · exact evalGratuitousM278_ne_conf z
                    · exact evalInsolvencyM279_ne_conf y
                    · exact evalIntentToHarmM280_ne_conf r x
      simp only [evalAnnulmentGround]
      generalize hlist :
        (o278.map evalGratuitousM278).toList ++
        (o279.map evalInsolvencyM279).toList ++
        (o280.map (evalIntentToHarmM280 r)).toList = vs
      rw [hlist] at hall
      cases vs with
      | nil => simp [Verdict.orAll, Verdict.mkViol]
      | cons hd tl =>
          simp only [Verdict.orAll]
          exact foldl_or_ne_conf hd tl (hall hd (by simp)) (fun v hv => hall v (by simp [hv]))

private theorem evalRestitutionM283_ne_conf (inp : RestitutionInputM283) :
    (evalRestitutionM283 inp).status ≠ .conf := by
  unfold evalRestitutionM283
  cases inp.reliefMode with
  | none => simp [Verdict.mkUndet]
  | some m =>
      cases m with
      | requiresTitleCancellationAndTransferToDebtor => simp [Verdict.mkViol]
      | seizureAndSaleWithoutTitleChange =>
          cases inp.thirdPartyDisposedAsset with
          | yes => simp [Verdict.mkViol]
          | unknown => simp [Verdict.mkUndet]
          | no =>
              cases inp.isGoodFaithDonee with
              | no => simp [Verdict.mkSat]
              | unknown => simp [Verdict.mkUndet]
              | yes =>
                  cases inp.proposedCompensation with
                  | none => simp [Verdict.mkUndet]
                  | some prop =>
                      cases inp.remainingHandValue with
                      | none => simp [Verdict.mkUndet]
                      | some hand =>
                          cases inp.plaintiffClaimAmount with
                          | none => simp [Verdict.mkUndet]
                          | some claim =>
                              apply verdict_and_ne_conf
                              · by_cases h : prop ≤ hand <;> simp [h, Verdict.mkSat, Verdict.mkViol]
                              · by_cases h : prop ≤ claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
      | cashCompensationForDisposedAsset =>
          cases inp.thirdPartyDisposedAsset with
          | no => simp [Verdict.mkViol]
          | unknown => simp [Verdict.mkUndet]
          | yes =>
              cases inp.proposedCompensation with
              | none => simp [Verdict.mkUndet]
              | some prop =>
                  cases inp.plaintiffClaimAmount with
                  | none => simp [Verdict.mkUndet]
                  | some claim =>
                      cases inp.assetValueAtDisposal with
                      | none => simp [Verdict.mkUndet]
                      | some assetVal =>
                          cases inp.isGoodFaithDonee with
                          | unknown => simp [Verdict.mkUndet]
                          | no =>
                              simp only [Verdict.andAll, List.foldl]
                              apply verdict_and_ne_conf
                              · apply verdict_and_ne_conf
                                · by_cases h : prop > claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
                                · by_cases h : prop > assetVal <;> simp [h, Verdict.mkSat, Verdict.mkViol]
                              · simp [Verdict.mkSat]
                          | yes =>
                              cases inp.remainingHandValue with
                              | none => simp [Verdict.mkUndet]
                              | some hand =>
                                  simp only [Verdict.andAll, List.foldl]
                                  apply verdict_and_ne_conf
                                  · apply verdict_and_ne_conf
                                    · by_cases h : prop > claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
                                    · by_cases h : prop > assetVal <;> simp [h, Verdict.mkSat, Verdict.mkViol]
                                  · by_cases h : prop > hand <;> simp [h, Verdict.mkSat, Verdict.mkViol]

/-! ### 9. Evrensel ve hedefli kamu teoremleri -/

/-! #### 9.1 Parametrik yorum uzayi ve takvim guvenligi -/

/-- Parametrik yorum uzayi tam olarak `2^3 = 8` okumadan olusur. -/
theorem allConveyanceReadings_length : allConveyanceReadings.length = 8 := by
  decide

/-- Her `ConveyanceReading` degeri `allConveyanceReadings` listesinde yer alir. -/
theorem allConveyanceReadings_complete (r : ConveyanceReading) :
    r ∈ allConveyanceReadings := by
  rcases r with ⟨c1, c2, c3⟩
  cases c1 <;> cases c2 <;> cases c3 <;> decide

/-- 1970 oncesi her tarih (`d.year < 1970`, yil `0000` dahil) `isValidSimpleDate`
    tarafindan reddedilir (`false`). -/
theorem isValidSimpleDate_false_before_1970 (d : SimpleDate) (h : d.year < 1970) :
    isValidSimpleDate d = false := by
  have hnot : ¬ (1970 ≤ d.year) := Nat.not_le.mpr h
  simp [isValidSimpleDate, hnot]

/-- B2 regresyon teoremi: gecersiz yil (`0000-01-05`) ve 1970 oncesi ciftler
    (`1969-01-05 / 1960-01-05`, `1950-01-05 / 1969-01-05`) dort tarih-tasiyan alt
    sistemin tamaminda (`m. 284`, `m. 278`, `m. 279`, `m. 280`) kesin `.undet` doner. -/
theorem b2_pre1970_and_year_zero_counterexamples_all_subsystems_undet :
    let d0000 : SimpleDate := ⟨0, 1, 5⟩
    let d1950 : SimpleDate := ⟨1950, 1, 5⟩
    let d1960 : SimpleDate := ⟨1960, 1, 5⟩
    let d1969 : SimpleDate := ⟨1969, 1, 5⟩
    let d2026 : SimpleDate := ⟨2026, 1, 5⟩
    let mk278 (disp ref : SimpleDate) : GratuitousInputM278 :=
      { dispositionDate := disp
        referenceInsolvencyDate := ref
        kind := some .pureGratuitousOrDonation
        isCustomaryGift := .no }
    let mk279 (disp ref : SimpleDate) : InsolvencyInputM279 :=
      { dispositionDate := disp
        referenceInsolvencyDate := ref
        nonPayingDebtor := .yes
        kind := some .unusualPaymentMeans
        beneficiaryProvedLackOfKnowledge := .no }
    let mk280 (disp track : SimpleDate) : IntentToHarmInputM280 :=
      { dispositionDate := disp
        assetsInsufficient := .yes
        debtorIntentToHarm := .yes
        thirdPartyKnewOrClearSigns := .yes
        trackingInitiated := .yes
        trackingInitiationDate := some track }
    -- Alt sistem 1: m. 284
    (evalForfeitureM284 ⟨d0000, d2026⟩).status = .undet ∧
    (evalForfeitureM284 ⟨d1969, d1960⟩).status = .undet ∧
    (evalForfeitureM284 ⟨d1950, d1969⟩).status = .undet ∧
    -- Alt sistem 2: m. 278
    (evalGratuitousM278 (mk278 d0000 d2026)).status = .undet ∧
    (evalGratuitousM278 (mk278 d1969 d1960)).status = .undet ∧
    (evalGratuitousM278 (mk278 d1950 d1969)).status = .undet ∧
    -- Alt sistem 3a: m. 279
    (evalInsolvencyM279 (mk279 d0000 d2026)).status = .undet ∧
    (evalInsolvencyM279 (mk279 d1969 d1960)).status = .undet ∧
    (evalInsolvencyM279 (mk279 d1950 d1969)).status = .undet ∧
    -- Alt sistem 3b: m. 280
    (evalIntentToHarmM280 r_orthodox (mk280 d0000 d2026)).status = .undet ∧
    (evalIntentToHarmM280 r_orthodox (mk280 d1969 d1960)).status = .undet ∧
    (evalIntentToHarmM280 r_orthodox (mk280 d1950 d1969)).status = .undet ∧
    (evalIntentToHarmM280 r_orthodox (mk280 d2026 d1969)).status = .undet := by
  decide

/-- Kronolojik sira ters ise (`dateLe disp ref = false`) 1 yillik geriye donuk donem `false` olur. -/
theorem withinOneYearLookback_false_when_inverted (disp ref : SimpleDate)
    (h : dateLe disp ref = false) :
    withinOneYearLookback disp ref = false := by
  simp [withinOneYearLookback, h]

/-- Referans tarih 12 aylik ust siniri astiysa 1 yillik geriye donuk donem `false` olur. -/
theorem withinOneYearLookback_false_when_exceeds_12_months (disp ref : SimpleDate)
    (h : dateLe ref (addMonthsClamped disp 12) = false) :
    withinOneYearLookback disp ref = false := by
  simp [withinOneYearLookback, h]

/-- `rawFiveYearDeadline` sonucu her zaman gecerli ay (1..12) ve gun sinirlari icindedir. -/
theorem rawFiveYearDeadline_valid_date (d : SimpleDate) :
    let res := rawFiveYearDeadline d
    1 ≤ res.month ∧ res.month ≤ 12 ∧ 1 ≤ res.day ∧ res.day ≤ daysInMonth res.year res.month :=
  addMonthsClamped_valid_date d 60

/-- 2020-2035 dini tatil takvimi kapsami disinda sure asiminda sahte `.viol` uretilmez, `.undet` doner. -/
theorem evalVerifiedDeadlineBound_out_of_coverage_never_viol (ev raw : SimpleDate)
    (c1 c2 : String)
    (hLate : dateLe ev (nextBusinessDay raw) = false)
    (hOut : nextBusinessDayCalendarStatus raw ≠ .verified2020_2035) :
    (evalVerifiedDeadlineBound ev raw c1 c2).status = .undet := by
  have hbeq : (nextBusinessDayCalendarStatus raw == .verified2020_2035) = false :=
    beq_false_of_ne hOut
  cases hEve : dateLe ev
      (latestReadingBusinessDay raw) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalVerifiedDeadlineBound, hLate, hbeq, Verdict.mkUndet]

/-! #### 9.2 Alt Sistem 1: Davaci sifati (`m. 277`) ve 5 yillik hak dusurucu sure (`m. 284`) -/

/-- Varsayilan (`.unknown`) davaci sifati girdisi tum 8 okumada `.undet` doner, asla `.sat` olmaz. -/
theorem standing_m277_defaults_undet (r : ConveyanceReading) :
    (evalStandingM277 r {}).status = .undet := by
  rcases r with ⟨c1, c2, c3⟩
  cases c1 <;> cases c2 <;> cases c3 <;> decide

/-- Hem aciz vesikasi (dava aninda ve yargilamada) hem iflas idaresi sifati yoksa,
    tum 8 okumada davaci sifati `.viol` olur (`2004 IIK m. 277`). -/
theorem standing_m277_missing_cert_and_bankruptcy_always_viol (r : ConveyanceReading)
    (s : StandingInputM277)
    (hFiling : s.hasInsolvencyCertAtFiling = .no)
    (hCure : s.hasInsolvencyCertCuredDuringTrial = .no)
    (hBankr : s.hasBankruptcyStanding = .no) :
    (evalStandingM277 r s).status = .viol := by
  unfold evalStandingM277
  have hprior :
      (if r.requireDebtPriorToDisposition then
        triToMissingFactVerdict "iik2004_m277_prior_debt_unknown"
          "iik2004_m277_debt_originated_after_disposition" s.debtOriginatedBeforeDisposition
      else Verdict.mkSat).status ≠ .conf := by
    split
    · exact triToMissingFactVerdict_ne_conf _ _ _
    · simp [Verdict.mkSat]
  apply statusAnd_viol_left _ hprior
  cases r.allowTrialCureOfInsolvencyCert <;>
    simp [hFiling, hCure, hBankr, triToMissingFactVerdict, Verdict.or, Verdict.mkViol, statusOr]

/-- Dava tarihinde aciz vesikasi ve tasarruftan once dogmus alacak varken tum 8 okumada
    davaci sifati `.sat` olur (`2004 IIK m. 277/1-1`). -/
theorem standing_m277_cert_at_filing_with_prior_debt_sat (r : ConveyanceReading)
    (s : StandingInputM277)
    (hCert : s.hasInsolvencyCertAtFiling = .yes)
    (hPrior : s.debtOriginatedBeforeDisposition = .yes) :
    (evalStandingM277 r s).status = .sat := by
  unfold evalStandingM277
  cases r.allowTrialCureOfInsolvencyCert <;> cases r.requireDebtPriorToDisposition <;>
    cases s.hasInsolvencyCertCuredDuringTrial <;> cases s.hasBankruptcyStanding <;>
    simp [hCert, hPrior, triToMissingFactVerdict, Verdict.or, Verdict.and,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr, statusAnd]

/-- Iflas idaresi / m. 245-255 yetkili alacakli sifati ve onceki alacak varken tum 8 okumada
    davaci sifati `.sat` olur (`2004 IIK m. 277/1-2`). -/
theorem standing_m277_bankruptcy_admin_with_prior_debt_sat (r : ConveyanceReading)
    (s : StandingInputM277)
    (hBankr : s.hasBankruptcyStanding = .yes)
    (hPrior : s.debtOriginatedBeforeDisposition = .yes) :
    (evalStandingM277 r s).status = .sat := by
  unfold evalStandingM277
  cases r.allowTrialCureOfInsolvencyCert <;> cases r.requireDebtPriorToDisposition <;>
    cases s.hasInsolvencyCertAtFiling <;> cases s.hasInsolvencyCertCuredDuringTrial <;>
    simp [hBankr, hPrior, triToMissingFactVerdict, Verdict.or, Verdict.and,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusOr, statusAnd]

/-- Yargilama sirasinda aciz vesikasi sunulmasi koordinatinda `r_orthodox` (`.sat`) ile
    `r_strictTextual` (`.viol`) arasindaki gercek yorum ayrimi. -/
theorem standing_m277_trial_cure_reading_split :
    let s : StandingInputM277 :=
      { hasInsolvencyCertAtFiling := .no
        hasInsolvencyCertCuredDuringTrial := .yes
        hasBankruptcyStanding := .no
        debtOriginatedBeforeDisposition := .yes }
    (evalStandingM277 r_orthodox s).status = .sat ∧
    (evalStandingM277 r_strictTextual s).status = .viol := by
  decide

/-- Yerlesik Yargitay okumasinda borc tasarruftan sonra dogmussa davaci sifati `.viol` olur. -/
theorem standing_m277_debt_after_disposition_viol_orthodox (s : StandingInputM277)
    (hAfter : s.debtOriginatedBeforeDisposition = .no) :
    (evalStandingM277 r_orthodox s).status = .viol := by
  unfold evalStandingM277 r_orthodox
  have hLeft :
      (Verdict.or
        (Verdict.or
          (triToMissingFactVerdict "iik2004_m277_cert_at_filing_unknown"
            "iik2004_m277_no_cert_at_filing" s.hasInsolvencyCertAtFiling)
          (triToMissingFactVerdict "iik2004_m277_cert_trial_cure_unknown"
            "iik2004_m277_no_cert_trial_cure" s.hasInsolvencyCertCuredDuringTrial))
        (triToMissingFactVerdict "iik2004_m277_bankruptcy_standing_unknown"
          "iik2004_m277_no_bankruptcy_standing" s.hasBankruptcyStanding)).status ≠ .conf :=
    verdict_or_ne_conf
      (verdict_or_ne_conf (triToMissingFactVerdict_ne_conf _ _ _) (triToMissingFactVerdict_ne_conf _ _ _))
      (triToMissingFactVerdict_ne_conf _ _ _)
  simp only [ite_true]
  exact statusAnd_viol_right hLeft (by simp [hAfter, triToMissingFactVerdict, Verdict.mkViol])

/-- `m. 284` hak dusurucu suresinde gecersiz takvim tarihi (1970 oncesi dahil) `.undet` doner. -/
theorem forfeiture_m284_invalid_date_undet (inp : ForfeitureInputM284)
    (hInv : isValidSimpleDate inp.dispositionDate = false ∨ isValidSimpleDate inp.lawsuitFilingDate = false) :
    (evalForfeitureM284 inp).status = .undet := by
  rcases hInv with h1 | h2
  · simp [evalForfeitureM284, h1, Verdict.mkUndet]
  · simp [evalForfeitureM284, h2, Verdict.mkUndet]

/-- `m. 284` hak dusurucu suresinde dava tarihi tasarruftan onceyse `.undet` doner. -/
theorem forfeiture_m284_filing_before_disposition_undet (inp : ForfeitureInputM284)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.lawsuitFilingDate = true)
    (hOrd : dateLe inp.dispositionDate inp.lawsuitFilingDate = false) :
    (evalForfeitureM284 inp).status = .undet := by
  simp [evalForfeitureM284, hv1, hv2, hOrd, Verdict.mkUndet]

/-- `m. 284` 5 yillik hak dusurucu sure (tatil uzamasi dahil) icinde acilan dava `.sat` olur. -/
theorem forfeiture_m284_timely_within_five_years_sat (inp : ForfeitureInputM284)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.lawsuitFilingDate = true)
    (hOrd : dateLe inp.dispositionDate inp.lawsuitFilingDate = true)
    (hTimely : dateLe inp.lawsuitFilingDate (m284FiveYearDeadline inp.dispositionDate) = true) :
    (evalForfeitureM284 inp).status = .sat := by
  unfold m284FiveYearDeadline at hTimely
  simp [evalForfeitureM284, hv1, hv2, hOrd, evalVerifiedDeadlineBound, hTimely, Verdict.mkSat]

/-- `m. 284` 5 yillik hak dusurucu sure asilmis ve 2020-2035 takvimi dogrulanmissa sonuc `.viol` olur. -/
theorem forfeiture_m284_expired_verified_calendar_viol (inp : ForfeitureInputM284)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.lawsuitFilingDate = true)
    (hOrd : dateLe inp.dispositionDate inp.lawsuitFilingDate = true)
    (hLate : dateLe inp.lawsuitFilingDate (m284FiveYearDeadline inp.dispositionDate) = false)
    (hEve : dateLe inp.lawsuitFilingDate (latestReadingBusinessDay (rawFiveYearDeadline inp.dispositionDate)) = false)
    (hCal : nextBusinessDayCalendarStatus (rawFiveYearDeadline inp.dispositionDate) = .verified2020_2035) :
    (evalForfeitureM284 inp).status = .viol := by
  unfold m284FiveYearDeadline at hLate
  simp [evalForfeitureM284, hv1, hv2, hOrd, evalVerifiedDeadlineBound, hLate, hEve, hCal, Verdict.mkViol]

/-- `m. 284` 5 yillik sure asilsa dahi 2020-2035 takvim kapsami disinda sahte `.viol` uretilmez. -/
theorem forfeiture_m284_expired_out_of_coverage_undet (inp : ForfeitureInputM284)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.lawsuitFilingDate = true)
    (hOrd : dateLe inp.dispositionDate inp.lawsuitFilingDate = true)
    (hLate : dateLe inp.lawsuitFilingDate (m284FiveYearDeadline inp.dispositionDate) = false)
    (hOut : nextBusinessDayCalendarStatus (rawFiveYearDeadline inp.dispositionDate) ≠ .verified2020_2035) :
    (evalForfeitureM284 inp).status = .undet := by
  unfold m284FiveYearDeadline at hLate
  simp only [evalForfeitureM284, hv1, hv2, hOrd, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
  exact evalVerifiedDeadlineBound_out_of_coverage_never_viol _ _ _ _ hLate hOut

/-- `m. 284` tatil uzamasi sinamasi: `2021-05-01` tasarrufunun 5 yillik son gunu `2026-05-01`
    (1 Mayis Cuma + hafta sonu) oldugundan `2026-05-04` Pazartesi gunune uzar; `2026-05-04`
    `.sat`, `2026-05-05` `.viol` olur. -/
theorem forfeiture_m284_holiday_rollover_preserves_timeliness :
    m284FiveYearDeadline ⟨2021, 5, 1⟩ = ⟨2026, 5, 4⟩ ∧
    (evalForfeitureM284 ⟨⟨2021, 5, 1⟩, ⟨2026, 5, 4⟩⟩).status = .sat ∧
    (evalForfeitureM284 ⟨⟨2021, 5, 1⟩, ⟨2026, 5, 5⟩⟩).status = .viol := by
  decide

/-! #### 9.3 Alt Sistem 2: Ivazsiz tasarruflar ve 7571/2 degisikligi (`m. 278`) -/

/-- `m. 278` varsayilan (`kind = none`) girdisi asla maddi olgu varsaymaz, `.undet` doner. -/
theorem m278_defaults_undet :
    (evalGratuitousM278
      { dispositionDate := ⟨2026, 2, 1⟩
        referenceInsolvencyDate := ⟨2026, 6, 1⟩ }).status = .undet := by
  decide

/-- `m. 278` degerlendirmesinde gecersiz takvim tarihi `.undet` doner. -/
theorem m278_invalid_date_undet (inp : GratuitousInputM278)
    (hInv : isValidSimpleDate inp.dispositionDate = false ∨
            isValidSimpleDate inp.referenceInsolvencyDate = false) :
    (evalGratuitousM278 inp).status = .undet := by
  rcases hInv with h1 | h2
  · simp [evalGratuitousM278, h1, Verdict.mkUndet]
  · simp [evalGratuitousM278, h2, Verdict.mkUndet]

/-- `m. 278` degerlendirmesinde tasarruf referans aciz/haciz tarihinden sonraysa `.undet` doner. -/
theorem m278_disposition_after_reference_undet (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = false) :
    (evalGratuitousM278 inp).status = .undet := by
  simp [evalGratuitousM278, hv1, hv2, hOrd, Verdict.mkUndet]

/-- `2004 IIK m. 278/1` (7571/2 md.): 1 yillik geriye donuk donem disindaki tasarruflarda
    tasarruf turu ne olursa olsun `m. 278` iptal sebebi daima `.viol` doner. -/
theorem m278_outside_one_year_lookback_always_viol (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hOut : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = false) :
    (evalGratuitousM278 inp).status = .viol := by
  simp [evalGratuitousM278, hv1, hv2, hOrd, hOut, Verdict.mkViol]

/-- `m. 278/1`: alisilmis hediye (`isCustomaryGift = .yes`) istisna kapsamindadir, iptal `.viol` olur. -/
theorem m278_1_customary_gift_exempt_viol (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .pureGratuitousOrDonation)
    (hGift : inp.isCustomaryGift = .yes) :
    (evalGratuitousM278 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hGift, Verdict.mkViol]

/-- `m. 278/1`: alisilmis hediye olmayan ve 1 yil icindeki bagislama `.sat` olur. -/
theorem m278_1_non_customary_donation_sat (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .pureGratuitousOrDonation)
    (hGift : inp.isCustomaryGift = .no) :
    (evalGratuitousM278 inp).status = .sat := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hGift, Verdict.mkSat]

/-- `m. 278/1` acik doku korumasi: `isCustomaryGift = .unknown` iken bagislama `.undet` kalir. -/
theorem m278_1_customary_gift_unknown_open_texture_undet (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .pureGratuitousOrDonation)
    (hGift : inp.isCustomaryGift = .unknown) :
    (evalGratuitousM278 inp).status = .undet := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hGift, Verdict.mkUndet]

/-- `m. 278/2-a`: yakin iliski kategorisi `some .none` ise `closeRelationTransfer` `.viol` olur. -/
theorem m278_2a_no_close_relation_viol (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some .none) :
    (evalGratuitousM278 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, Verdict.mkViol]

/-- `m. 278/2-a` M1 korumasi: yakin iliski tasarrufunda `isCustomaryGift = .unknown` ve
    `realValueConsiderationProven = .no` iken asla `.sat` donmez, `.undet` doner. -/
theorem m278_2a_customary_gift_unknown_never_sat_undet (inp : GratuitousInputM278)
    (rel : CloseRelationCategoryM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some rel)
    (hRelNe : rel ≠ .none)
    (hGiftUnk : inp.isCustomaryGift = .unknown)
    (hNoReal : inp.realValueConsiderationProven = .no) :
    (evalGratuitousM278 inp).status = .undet := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases rel with
  | none => exact absurd rfl hRelNe
  | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
      simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hGiftUnk, hNoReal, Verdict.mkUndet]

/-- `m. 278/2-a` M1 tutarliligi: `isCustomaryGift = .yes` iken hem ana degerlendirici
    `evalGratuitousM278` `.viol` doner hem de `m278_2aDefeasibleApplicability`
    `.defeatedByException` doner. -/
theorem m278_2a_customary_gift_defeats_both_evaluators (inp : GratuitousInputM278)
    (rel : CloseRelationCategoryM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some rel)
    (hRelNe : rel ≠ .none)
    (hGift : inp.isCustomaryGift = .yes) :
    (evalGratuitousM278 inp).status = .viol ∧
    m278_2aDefeasibleApplicability inp =
      .defeatedByException "iik2004_m278_1_customary_gift_exempt" := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases rel with
  | none => exact absurd rfl hRelNe
  | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
      constructor
      · simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hGift, Verdict.mkViol]
      · simp [m278_2aDefeasibleApplicability, hv1, hv2, hOrd, hWin, hKind, hRel, hGift, applyDefeasible]

/-- `2004 IIK m. 278/2-a` (24/12/2025 - 7571/2 md.): gercek degerine uygun olarak ivazli oldugu
    ispatlandiginda (`realValueConsiderationProven = .yes`), yakin iliski kategorisi ne olursa
    olsun (`closeRelation = some rel`) iptal karinesi curutulur (`.viol`). -/
theorem m278_2a_real_value_consideration_rebuts_all_close_relations_viol (inp : GratuitousInputM278)
    (rel : CloseRelationCategoryM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some rel)
    (hReal : inp.realValueConsiderationProven = .yes) :
    (evalGratuitousM278 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases rel with
  | none =>
      simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, Verdict.mkViol]
  | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
      cases hGift : inp.isCustomaryGift <;>
        simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hReal, hGift, Verdict.mkViol]

/-- `2004 IIK m. 278/2-a` (7571/2 md., yururluk 25/12/2025): ortak konutta yasayan kisiye
    (`sharedHouseholdResident`) 1 yil icinde yapilan, alisilmis hediye olmayan
    (`isCustomaryGift = .no`) ve gercek degere uygun ivazi ispatlanamayan
    (`realValueConsiderationProven = .no`) tasarruf iptale tabidir (`.sat`). -/
theorem m278_2a_shared_household_7571_2_voidable_when_unrebutted (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some .sharedHouseholdResident)
    (hNotGift : inp.isCustomaryGift = .no)
    (hNoReal : inp.realValueConsiderationProven = .no) :
    (evalGratuitousM278 inp).status = .sat := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hNotGift, hNoReal, Verdict.mkSat]

/-- `2004 IIK m. 278/2-a` (7571/2 md., yururluk 25/12/2025): evlilik birligi son 1 yil icinde
    sona ermis eski ese (`formerSpouseWithinOneYear`) yapilan, alisilmis hediye olmayan
    (`isCustomaryGift = .no`) ve gercek degere uygun ivazi ispatlanamayan tasarruf `.sat` olur. -/
theorem m278_2a_former_spouse_within_one_year_7571_2_voidable (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some .formerSpouseWithinOneYear)
    (hNotGift : inp.isCustomaryGift = .no)
    (hNoReal : inp.realValueConsiderationProven = .no) :
    (evalGratuitousM278 inp).status = .sat := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hNotGift, hNoReal, Verdict.mkSat]

/-- `m. 278/2-a` acik doku korumasi: `isCustomaryGift = .no` ve
    `realValueConsiderationProven = .unknown` iken sonuc `.undet` olur. -/
theorem m278_2a_real_value_consideration_unknown_open_texture_undet (inp : GratuitousInputM278)
    (rel : CloseRelationCategoryM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some rel)
    (hRelNe : rel ≠ .none)
    (hNotGift : inp.isCustomaryGift = .no)
    (hUnk : inp.realValueConsiderationProven = .unknown) :
    (evalGratuitousM278 inp).status = .undet := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases rel with
  | none => exact absurd rfl hRelNe
  | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
      simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hRel, hNotGift, hUnk, Verdict.mkUndet]

/-- `m. 278/2-b` pek asagi fiyat sozlesmesi: `grosslyInadequatePrice = .yes` ve
    karinenin aksi ispatlanmamissa (`grossUndervaluationRebutted = .no`) `.sat` olur. -/
theorem m278_2b_grossly_inadequate_price_sat (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .grosslyInadequatePriceContract)
    (hGross : inp.grosslyInadequatePrice = .yes)
    (hNoReb : inp.grossUndervaluationRebutted = .no) :
    (evalGratuitousM278 inp).status = .sat := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hGross, hNoReb, Verdict.mkSat]

/-- `m. 278/2-b` pek asagi fiyat karinesinin aksinin ispati (`grossUndervaluationRebutted = .yes`)
    karineyi curutur (`.viol`). -/
theorem m278_2b_gross_undervaluation_rebutted_viol (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .grosslyInadequatePriceContract)
    (hReb : inp.grossUndervaluationRebutted = .yes) :
    (evalGratuitousM278 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases hgp : inp.grosslyInadequatePrice <;>
    simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hReb, hgp, Verdict.mkViol]

/-- `m. 278/2-b` pek asagi fiyat acik doku: `grosslyInadequatePrice = .unknown` ve
    `grossUndervaluationRebutted = .no` iken sonuc `.undet` kalir. -/
theorem m278_2b_grossly_inadequate_unknown_undet (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .grosslyInadequatePriceContract)
    (hGross : inp.grosslyInadequatePrice = .unknown)
    (hNoReb : inp.grossUndervaluationRebutted = .no) :
    (evalGratuitousM278 inp).status = .undet := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hGross, hNoReb, Verdict.mkUndet]

/-- `m. 278/2-c` omur boyu gelir, intifa veya olunceye kadar bakma sozlesmesinde
    uygun bir karsiligin saglandigi ispatlanirsa (`adequateConsiderationProvided = .yes`)
    `.viol`, ispatlanamazsa (`.no`) `.sat` olur. -/
theorem m278_2c_life_annuity_rebutted_by_adequate_consideration (inp : GratuitousInputM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .lifeAnnuityUsufructOrCare)
    (hAdeq : inp.adequateConsiderationProvided = .yes) :
    (evalGratuitousM278 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalGratuitousM278, hv1, hv2, hOrd, hWin, hKind, hAdeq, Verdict.mkViol]

/-- `m. 278/2-a` bozulabilirlik koprusu: gecerli 1 yillik yakin iliski tasarrufunda
    alisilmis hediye olmayan (`isCustomaryGift = .no`) bir islemde gercek degere uygun
    ivaz ispati (`realValueConsiderationProven = .yes`) kurali `.defeatedByException` yapar. -/
theorem m278_2a_defeasible_real_value_consideration_defeats_applicable (inp : GratuitousInputM278)
    (rel : CloseRelationCategoryM278)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .closeRelationTransfer)
    (hRel : inp.closeRelation = some rel)
    (hRelNe : rel ≠ .none)
    (hNotGift : inp.isCustomaryGift = .no)
    (hReal : inp.realValueConsiderationProven = .yes) :
    m278_2aDefeasibleApplicability inp =
      .defeatedByException "iik2004_m278_2a_rebutted_by_real_value_consideration" := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  cases rel with
  | none => exact absurd rfl hRelNe
  | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
  | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
      simp [m278_2aDefeasibleApplicability, hv1, hv2, hOrd, hWin, hKind, hRel, hNotGift, hReal, applyDefeasible]

/-- `m. 278/2-a` tam uyum teoremi: `kind = some .closeRelationTransfer` olan her girdide
    `m278_2aDefeasibleApplicability` ile `evalGratuitousM278` birbirine tam denktir
    (`.applicable ↔ .sat`, `.undetermined ↔ .undet`, `.inapplicablePrereq/.defeatedByException ↔ .viol`). -/
theorem m278_2a_applicability_aligned_with_eval (inp : GratuitousInputM278)
    (hKind : inp.kind = some .closeRelationTransfer) :
    (m278_2aDefeasibleApplicability inp = .applicable ↔ (evalGratuitousM278 inp).status = .sat) ∧
    ((∃ h t, m278_2aDefeasibleApplicability inp = .undetermined h t) ↔
      (evalGratuitousM278 inp).status = .undet) := by
  unfold m278_2aDefeasibleApplicability evalGratuitousM278
  by_cases h1 : (isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) = true
  · by_cases h2 : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true
    · by_cases h3 : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true
      · simp only [h1, h2, h3, hKind, Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false]
        cases inp.closeRelation with
        | none => simp [Verdict.mkUndet]
        | some rel =>
            cases rel with
            | none => simp [Verdict.mkViol]
            | ascendantOrDescendant | bloodRelativeUpTo3rdDegree | spouse | formerSpouseWithinOneYear
            | inLawUpTo3rdDegree | adopterOrAdoptee | sharedHouseholdResident =>
                cases inp.isCustomaryGift <;> cases inp.realValueConsiderationProven <;>
                  simp [applyDefeasible, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · simp [h1, h2, h3, Verdict.mkViol]
    · simp [h1, h2, Verdict.mkUndet]
  · simp [h1, Verdict.mkUndet]

/-! #### 9.4 Alt Sistem 3: Acizden dolayi butlan (`m. 279`) ve zarar verme kasti (`m. 280`) -/

/-- `m. 279` varsayilan (`kind = none`) girdisi asla maddi olgu varsaymaz, `.undet` doner. -/
theorem m279_defaults_undet :
    (evalInsolvencyM279
      { dispositionDate := ⟨2026, 2, 1⟩
        referenceInsolvencyDate := ⟨2026, 6, 1⟩ }).status = .undet := by
  decide

/-- `m. 279` degerlendirmesinde gecersiz takvim tarihi `.undet` doner. -/
theorem m279_invalid_date_undet (inp : InsolvencyInputM279)
    (hInv : isValidSimpleDate inp.dispositionDate = false ∨
            isValidSimpleDate inp.referenceInsolvencyDate = false) :
    (evalInsolvencyM279 inp).status = .undet := by
  rcases hInv with h1 | h2
  · simp [evalInsolvencyM279, h1, Verdict.mkUndet]
  · simp [evalInsolvencyM279, h2, Verdict.mkUndet]

/-- `2004 IIK m. 279/1`: 1 yillik geriye donuk donem disindaki tasarruflarda `m. 279` `.viol` doner. -/
theorem m279_outside_one_year_lookback_viol (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hOut : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = false) :
    (evalInsolvencyM279 inp).status = .viol := by
  simp [evalInsolvencyM279, hv1, hv2, hOrd, hOut, Verdict.mkViol]

/-- `2004 IIK m. 279/1-1`: borclu daha once teminat gostermeyi taahhut etmisse
    (`priorSecurityUndertaking = .yes`) mevcut borca rehin iptal edilemez (`.viol`). -/
theorem m279_1_1_prior_security_undertaking_exempt_viol (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .pledgeForExistingDebt)
    (hPrior : inp.priorSecurityUndertaking = .yes) :
    (evalInsolvencyM279 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp only [evalInsolvencyM279, hv1, hv2, hOrd, hWin, hKind, hPrior,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left
  · apply statusAnd_viol_left
    · simp [Verdict.mkViol]
    · exact triToMissingFactVerdict_ne_conf _ _ _
  · cases inp.beneficiaryProvedLackOfKnowledge <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- `m. 279/1-1` M3 tutarliligi: onceki teminat taahhudu (`priorSecurityUndertaking = .yes`)
    ve borclunun durumu belirsiz (`nonPayingDebtor = .unknown`) iken hem ana degerlendirici
    `evalInsolvencyM279` `.viol` doner hem de `m279DefeasibleApplicability` istisnanin
    ustunlugu nedeniyle `.defeatedByException` doner. -/
theorem m279_1_1_prior_security_undertaking_consistent_when_debtor_unknown (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .pledgeForExistingDebt)
    (hPrior : inp.priorSecurityUndertaking = .yes)
    (hUnkDebtor : inp.nonPayingDebtor = .unknown) :
    (evalInsolvencyM279 inp).status = .viol ∧
    m279DefeasibleApplicability inp =
      .defeatedByException "iik2004_m279_1_1_prior_security_undertaking_exempt" := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  constructor
  · exact m279_1_1_prior_security_undertaking_exempt_viol inp hv1 hv2 hWin hKind hPrior
  · simp [m279DefeasibleApplicability, hv1, hv2, hOrd, hWin, hKind, hPrior, hUnkDebtor, applyDefeasible]

/-- `2004 IIK m. 279/son` bozucu savunma: lehine tasarruf yapilan kisi borclunun hal ve vaziyetini
    bilmedigini ispatladiginda (`beneficiaryProvedLackOfKnowledge = .yes`), tasarruf turu ne olursa
    olsun iptal davasi `.viol` olur. -/
theorem m279_son_lack_of_knowledge_defeats_all_kinds_viol (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hDef : inp.beneficiaryProvedLackOfKnowledge = .yes) :
    (evalInsolvencyM279 inp).status = .viol := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp only [evalInsolvencyM279, hv1, hv2, hOrd, hWin, hDef,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right
  · apply verdict_and_ne_conf
    · cases inp.kind with
      | none => simp [Verdict.mkUndet]
      | some k =>
          cases k with
          | notEnumerated => simp [Verdict.mkViol]
          | pledgeForExistingDebt =>
              cases inp.priorSecurityUndertaking <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
          | unusualPaymentMeans => simp [Verdict.mkSat]
          | paymentOfUnmaturedDebt => simp [Verdict.mkSat]
          | personalRightStrengtheningAnnotation => simp [Verdict.mkSat]
    · exact triToMissingFactVerdict_ne_conf _ _ _
  · simp [Verdict.mkViol]

/-- `2004 IIK m. 279/son` acik doku korumasi: `beneficiaryProvedLackOfKnowledge = .unknown`
    iken diger sartlar tam olsa bile sonuc `.undet` kalir. -/
theorem m279_son_unknown_lack_of_knowledge_undet (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .unusualPaymentMeans)
    (hNonPay : inp.nonPayingDebtor = .yes)
    (hUnk : inp.beneficiaryProvedLackOfKnowledge = .unknown) :
    (evalInsolvencyM279 inp).status = .undet := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [evalInsolvencyM279, hv1, hv2, hOrd, hWin, hKind, hNonPay, hUnk,
    triToMissingFactVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- `m. 279/1-2, 3, 4` olagan disi odeme, vadesi gelmemis borc odemesi ve kisisel haklarin
    kuvvetlendirilmesi icin tapuya verilen serh: 1 yil icinde, borcunu odemeyen borclu ve
    bilmeme savunmasi ispatlanmamissa `.sat` olur. -/
theorem m279_enumerated_dispositions_unrebutted_sat (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .unusualPaymentMeans ∨
             inp.kind = some .paymentOfUnmaturedDebt ∨
             inp.kind = some .personalRightStrengtheningAnnotation)
    (hNonPay : inp.nonPayingDebtor = .yes)
    (hNoDef : inp.beneficiaryProvedLackOfKnowledge = .no) :
    (evalInsolvencyM279 inp).status = .sat := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  rcases hKind with hk | hk | hk <;>
    simp [evalInsolvencyM279, hv1, hv2, hOrd, hWin, hk, hNonPay, hNoDef,
      triToMissingFactVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 279/son` bozulabilir uygulanabilirlik koprusu: lehdarin bilmedigini ispatlamasi
    (`beneficiaryProvedLackOfKnowledge = .yes`) uygulanabilir kurali `.defeatedByException` yapar. -/
theorem m279_defeasible_lack_of_knowledge_defeats_applicable (inp : InsolvencyInputM279)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate inp.referenceInsolvencyDate = true)
    (hWin : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true)
    (hKind : inp.kind = some .paymentOfUnmaturedDebt)
    (hNonPay : inp.nonPayingDebtor = .yes)
    (hDef : inp.beneficiaryProvedLackOfKnowledge = .yes) :
    m279DefeasibleApplicability inp =
      .defeatedByException "iik2004_m279_son_beneficiary_proved_lack_of_knowledge" := by
  have hOrd : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true := by
    simp [withinOneYearLookback] at hWin; exact hWin.1
  simp [m279DefeasibleApplicability, hv1, hv2, hOrd, hWin, hKind, hNonPay, hDef, applyDefeasible]

/-- `m. 279` tam uyum teoremi: her `InsolvencyInputM279` girdisinde
    `m279DefeasibleApplicability` ile `evalInsolvencyM279` birbirine tam denktir. -/
theorem m279_applicability_aligned_with_eval (inp : InsolvencyInputM279) :
    (m279DefeasibleApplicability inp = .applicable ↔ (evalInsolvencyM279 inp).status = .sat) ∧
    ((∃ h t, m279DefeasibleApplicability inp = .undetermined h t) ↔
      (evalInsolvencyM279 inp).status = .undet) := by
  unfold m279DefeasibleApplicability evalInsolvencyM279
  by_cases h1 : (isValidSimpleDate inp.dispositionDate && isValidSimpleDate inp.referenceInsolvencyDate) = true
  · by_cases h2 : dateLe inp.dispositionDate inp.referenceInsolvencyDate = true
    · by_cases h3 : withinOneYearLookback inp.dispositionDate inp.referenceInsolvencyDate = true
      · simp only [h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_false]
        cases inp.kind with
        | none =>
            cases inp.nonPayingDebtor <;> cases inp.beneficiaryProvedLackOfKnowledge <;>
              simp [applyDefeasible, triToMissingFactVerdict, Verdict.andAll, Verdict.and,
                Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
        | some k =>
            cases k with
            | notEnumerated =>
                cases inp.nonPayingDebtor <;> cases inp.beneficiaryProvedLackOfKnowledge <;>
                  simp [triToMissingFactVerdict, Verdict.andAll, Verdict.and,
                    Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
            | pledgeForExistingDebt =>
                cases inp.nonPayingDebtor <;> cases inp.priorSecurityUndertaking <;>
                  cases inp.beneficiaryProvedLackOfKnowledge <;>
                  simp [applyDefeasible, triToMissingFactVerdict, Verdict.andAll, Verdict.and,
                    Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
            | unusualPaymentMeans | paymentOfUnmaturedDebt | personalRightStrengtheningAnnotation =>
                cases inp.nonPayingDebtor <;> cases inp.beneficiaryProvedLackOfKnowledge <;>
                  simp [applyDefeasible, triToMissingFactVerdict, Verdict.andAll, Verdict.and,
                    Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
      · simp [h1, h2, h3, Verdict.mkViol]
    · simp [h1, h2, Verdict.mkUndet]
  · simp [h1, Verdict.mkUndet]

/-- `m. 280` degerlendirmesinde gecersiz tasarruf tarihi `.undet` doner. -/
theorem m280_invalid_disposition_date_undet (r : ConveyanceReading) (inp : IntentToHarmInputM280)
    (hInv : isValidSimpleDate inp.dispositionDate = false) :
    (evalIntentToHarmM280 r inp).status = .undet := by
  simp [evalIntentToHarmM280, hInv, Verdict.mkUndet]

/-- `2004 IIK m. 280/1`: borclunun malvarligi borclarina yetiyorsa (`assetsInsufficient = .no`),
    karine ve okuma ne olursa olsun `m. 280` iptal sebebi `.viol` olur. -/
theorem m280_assets_sufficient_always_viol (r : ConveyanceReading) (inp : IntentToHarmInputM280)
    (hv : isValidSimpleDate inp.dispositionDate = true)
    (hSuff : inp.assetsInsufficient = .no) :
    (evalIntentToHarmM280 r inp).status = .viol := by
  unfold evalIntentToHarmM280
  simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left
  · apply statusAnd_viol_left
    · simp [hSuff, triToMissingFactVerdict, Verdict.mkViol]
    · exact evalM280FiveYearTracking_ne_conf inp
  · exact verdict_or_ne_conf
      (verdict_and_ne_conf (triToOpenTextureVerdict_ne_conf _ _ _) (evalM280KnowledgeElement_ne_conf r inp))
      (evalM280CommercialPresumption_ne_conf inp)

/-- `2004 IIK m. 280/1 c. 2`: haciz veya iflas yoluyla takip yapilmamissa (`trackingInitiated = .no`),
    `m. 280` iptal sebebi tum okumalarda `.viol` olur. -/
theorem m280_no_tracking_initiated_always_viol (r : ConveyanceReading) (inp : IntentToHarmInputM280)
    (hv : isValidSimpleDate inp.dispositionDate = true)
    (hNoTrack : inp.trackingInitiated = .no) :
    (evalIntentToHarmM280 r inp).status = .viol := by
  have hTrackViol : (evalM280FiveYearTracking inp).status = .viol := by
    simp [evalM280FiveYearTracking, hv, hNoTrack, Verdict.mkViol]
  unfold evalIntentToHarmM280
  simp only [hv, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left
  · exact statusAnd_viol_right (triToMissingFactVerdict_ne_conf _ _ _) hTrackViol
  · exact verdict_or_ne_conf
      (verdict_and_ne_conf (triToOpenTextureVerdict_ne_conf _ _ _) (evalM280KnowledgeElement_ne_conf r inp))
      (evalM280CommercialPresumption_ne_conf inp)

/-- `2004 IIK m. 280/1 c. 2`: tasarruftan itibaren 5 yil gectikten sonra baslatilan takip
    (2020-2035 takvimi dogrulanmissa) `m. 280` takip sartini `.viol` yapar. -/
theorem m280_tracking_exceeds_five_years_verified_viol (inp : IntentToHarmInputM280)
    (tDate : SimpleDate)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate tDate = true)
    (hOrd : dateLe inp.dispositionDate tDate = true)
    (hInit : inp.trackingInitiated = .yes)
    (hDate : inp.trackingInitiationDate = some tDate)
    (hLate : dateLe tDate (m284FiveYearDeadline inp.dispositionDate) = false)
    (hEve : dateLe tDate (latestReadingBusinessDay (rawFiveYearDeadline inp.dispositionDate)) = false)
    (hCal : nextBusinessDayCalendarStatus (rawFiveYearDeadline inp.dispositionDate) = .verified2020_2035) :
    (evalM280FiveYearTracking inp).status = .viol := by
  unfold m284FiveYearDeadline at hLate
  simp [evalM280FiveYearTracking, hv1, hv2, hOrd, hInit, hDate, evalVerifiedDeadlineBound, hLate, hEve, hCal, Verdict.mkViol]

/-- `2004 IIK m. 280/3` (mulga 2. fikra sonrasi): yakin hisim/es karinesi curutulemediginde
    (`m280_3PresumptionRebutted = .no`), malvarligi yetersiz, borclu kasti sabit ve 5 yil icinde
    takip baslatilmissa tum 8 okumada `.sat` olur. -/
theorem m280_3_close_relative_presumption_sat_all_readings (r : ConveyanceReading)
    (inp : IntentToHarmInputM280) (tDate : SimpleDate)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate tDate = true)
    (hOrd : dateLe inp.dispositionDate tDate = true)
    (hTimely : dateLe tDate (m284FiveYearDeadline inp.dispositionDate) = true)
    (hAssets : inp.assetsInsufficient = .yes)
    (hIntent : inp.debtorIntentToHarm = .yes)
    (hInit : inp.trackingInitiated = .yes)
    (hDate : inp.trackingInitiationDate = some tDate)
    (hRel : inp.m280_3CloseRelative = true)
    (hNotReb : inp.m280_3PresumptionRebutted = .no) :
    (evalIntentToHarmM280 r inp).status = .sat := by
  have hTrackSat : (evalM280FiveYearTracking inp).status = .sat := by
    unfold m284FiveYearDeadline at hTimely
    simp [evalM280FiveYearTracking, hv1, hv2, hOrd, hInit, hDate, evalVerifiedDeadlineBound, hTimely, Verdict.mkSat]
  have hKnowSat : (evalM280KnowledgeElement r inp).status = .sat := by
    unfold evalM280KnowledgeElement
    simp only [hRel, Bool.true_or, ite_true, hNotReb]
    cases inp.thirdPartyKnewOrClearSigns <;> simp [Verdict.mkSat]
  have hCommNeConf : (evalM280CommercialPresumption inp).status ≠ .conf :=
    evalM280CommercialPresumption_ne_conf inp
  unfold evalIntentToHarmM280
  simp only [hv1, hAssets, hIntent, Bool.not_true, Bool.false_eq_true, ite_false,
    Verdict.andAll, List.foldl, triToMissingFactVerdict, triToOpenTextureVerdict,
    Verdict.and, Verdict.or, Verdict.mkSat, hTrackSat, hKnowSat, statusAnd]
  cases hc : (evalM280CommercialPresumption inp).status with
  | conf => exact absurd hc hCommNeConf
  | sat | viol | undet => simp [statusOr]

/-- `2004 IIK m. 280/3` (mulga 2. fikra sonrasi): yakin hisim/es bilmedigini ispatlayarak
    karineyi curuturse (`m280_3PresumptionRebutted = .yes`), dogrudan bilme de yoksa ve
    ticari isletme/emtia devri veya isyeri isgali yoksa `m. 280` `.viol` olur. -/
theorem m280_3_close_relative_presumption_rebutted_viol (r : ConveyanceReading)
    (inp : IntentToHarmInputM280)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hRel : inp.m280_3CloseRelative = true)
    (hNoDirect : inp.thirdPartyKnewOrClearSigns = .no)
    (hReb : inp.m280_3PresumptionRebutted = .yes)
    (hNotComm : inp.isCommercialEnterpriseOrSubstantialInventoryTransfer = false)
    (hNotOcc : inp.acquiredPortionOfInventoryAndOccupiedPremises = false) :
    (evalIntentToHarmM280 r inp).status = .viol := by
  have hKnowViol : (evalM280KnowledgeElement r inp).status = .viol := by
    simp [evalM280KnowledgeElement, hRel, hNoDirect, hReb, Verdict.mkViol]
  have hCommViol : (evalM280CommercialPresumption inp).status = .viol := by
    simp [evalM280CommercialPresumption, hNotComm, hNotOcc, Verdict.mkViol]
  unfold evalIntentToHarmM280
  simp only [hv1, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right
  · exact verdict_and_ne_conf (triToMissingFactVerdict_ne_conf _ _ _) (evalM280FiveYearTracking_ne_conf inp)
  · have hDirectViol :
        (Verdict.and
          (triToOpenTextureVerdict "iik2004_m280_1_borclu_zarar_verme_kasti"
            "iik2004_m280_1_no_debtor_intent_to_harm" inp.debtorIntentToHarm)
          (evalM280KnowledgeElement r inp)).status = .viol :=
      statusAnd_viol_right (triToOpenTextureVerdict_ne_conf _ _ _) hKnowViol
    simp [Verdict.or, hDirectViol, hCommViol, statusOr]

/-- `2004 IIK m. 280/son` (kanonik 4. fikra): ticari isletme/muhim emtia devri veya
    emtianin bir kismini iktisapla isyerini sonradan isgal halinde uc curutme yolunun
    tumu elenmisse, borclu kasti ve ucuncu kisi bilgisi `.unknown` kalsa dahi `m. 280` `.sat` olur. -/
theorem m280_son_commercial_or_premises_presumption_sat (r : ConveyanceReading)
    (inp : IntentToHarmInputM280) (tDate : SimpleDate)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hv2 : isValidSimpleDate tDate = true)
    (hOrd : dateLe inp.dispositionDate tDate = true)
    (hTimely : dateLe tDate (m284FiveYearDeadline inp.dispositionDate) = true)
    (hAssets : inp.assetsInsufficient = .yes)
    (hInit : inp.trackingInitiated = .yes)
    (hDate : inp.trackingInitiationDate = some tDate)
    (hTrig : inp.isCommercialEnterpriseOrSubstantialInventoryTransfer = true ∨
             inp.acquiredPortionOfInventoryAndOccupiedPremises = true)
    (hNoNotice : inp.prior3MonthWrittenNoticeToCreditor = .no)
    (hNoGazette : inp.prior3MonthRegistryAndVisibleSign = .no)
    (hAltElim : inp.ordinaryPublicationImpossible = .no ∨
                inp.prior3MonthAppropriateMeansNoticeToAllCreditors = .no) :
    (evalIntentToHarmM280 r inp).status = .sat := by
  have hTrackSat : (evalM280FiveYearTracking inp).status = .sat := by
    unfold m284FiveYearDeadline at hTimely
    simp [evalM280FiveYearTracking, hv1, hv2, hOrd, hInit, hDate, evalVerifiedDeadlineBound, hTimely, Verdict.mkSat]
  have hCommSat : (evalM280CommercialPresumption inp).status = .sat := by
    rcases hTrig with ht | ht <;> rcases hAltElim with ha | ha <;>
      simp [evalM280CommercialPresumption, ht, hNoNotice, hNoGazette, ha, Verdict.mkSat]
  have hDirNeConf :
      (Verdict.and
        (triToOpenTextureVerdict "iik2004_m280_1_borclu_zarar_verme_kasti"
          "iik2004_m280_1_no_debtor_intent_to_harm" inp.debtorIntentToHarm)
        (evalM280KnowledgeElement r inp)).status ≠ .conf :=
    verdict_and_ne_conf (triToOpenTextureVerdict_ne_conf _ _ _) (evalM280KnowledgeElement_ne_conf r inp)
  unfold evalIntentToHarmM280
  simp only [hv1, hAssets, Bool.not_true, Bool.false_eq_true, ite_false,
    Verdict.andAll, List.foldl, triToMissingFactVerdict, Verdict.and, Verdict.or,
    Verdict.mkSat, hTrackSat, hCommSat]
  cases hd :
      statusAnd (triToOpenTextureVerdict "iik2004_m280_1_borclu_zarar_verme_kasti"
        "iik2004_m280_1_no_debtor_intent_to_harm" inp.debtorIntentToHarm).status
        (evalM280KnowledgeElement r inp).status with
  | conf => exact absurd hd hDirNeConf
  | sat | viol | undet => simp [statusOr, statusAnd]

/-- `2004 IIK m. 280/son c. 2`: 3 ay onceden yazili bildirim, Ticaret Sicili Gazetesi +
    gorulebilir levha ilani VEYA olagan ilanin mumkun olmamasi + butun alacaklilarin ittilaini
    temin edecek munasip vasitalarla ilan ispatlanirsa karine curutulur; dogrudan borclu
    kasti da yoksa `m. 280` `.viol` olur. -/
theorem m280_son_rebutted_by_notice_gazette_or_alternative_publication_viol (r : ConveyanceReading)
    (inp : IntentToHarmInputM280)
    (hv1 : isValidSimpleDate inp.dispositionDate = true)
    (hTrig : inp.isCommercialEnterpriseOrSubstantialInventoryTransfer = true ∨
             inp.acquiredPortionOfInventoryAndOccupiedPremises = true)
    (hReb : inp.prior3MonthWrittenNoticeToCreditor = .yes ∨
            inp.prior3MonthRegistryAndVisibleSign = .yes ∨
            (inp.ordinaryPublicationImpossible = .yes ∧
             inp.prior3MonthAppropriateMeansNoticeToAllCreditors = .yes))
    (hNoIntent : inp.debtorIntentToHarm = .no) :
    (evalIntentToHarmM280 r inp).status = .viol := by
  have hCommViol : (evalM280CommercialPresumption inp).status = .viol := by
    rcases hTrig with ht | ht
    · rcases hReb with h1 | h2 | ⟨h3a, h3b⟩
      · simp [evalM280CommercialPresumption, ht, h1, Verdict.mkViol]
      · simp [evalM280CommercialPresumption, ht, h2, Verdict.mkViol]
      · simp [evalM280CommercialPresumption, ht, h3a, h3b, Verdict.mkViol]
    · rcases hReb with h1 | h2 | ⟨h3a, h3b⟩
      · simp [evalM280CommercialPresumption, ht, h1, Verdict.mkViol]
      · simp [evalM280CommercialPresumption, ht, h2, Verdict.mkViol]
      · simp [evalM280CommercialPresumption, ht, h3a, h3b, Verdict.mkViol]
  unfold evalIntentToHarmM280
  simp only [hv1, hNoIntent, Bool.not_true, Bool.false_eq_true, ite_false, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right
  · exact verdict_and_ne_conf (triToMissingFactVerdict_ne_conf _ _ _) (evalM280FiveYearTracking_ne_conf inp)
  · have hDirViol :
        (Verdict.and
          (triToOpenTextureVerdict "iik2004_m280_1_borclu_zarar_verme_kasti"
            "iik2004_m280_1_no_debtor_intent_to_harm" .no)
          (evalM280KnowledgeElement r inp)).status = .viol :=
      statusAnd_viol_left (by simp [triToOpenTextureVerdict, Verdict.mkViol])
        (evalM280KnowledgeElement_ne_conf r inp)
    simp [Verdict.or, hDirViol, hCommViol, statusOr]

/-- `2004 IIK m. 280/son c. 2` alternatif ilan siniri: olagan ilan mumkun oldugu halde
    (`ordinaryPublicationImpossible = .no`) yalniz alternatif araclarla ilan yapilmasi
    (`prior3MonthAppropriateMeansNoticeToAllCreditors = .yes`) karineyi curutmez (`.sat`);
    olagan ilanin mumkun olup olmadigi belirsizse (`.unknown`) `.undet` doner. -/
theorem m280_son_alternative_publication_requires_impossibility :
    let base : IntentToHarmInputM280 :=
      { dispositionDate := ⟨2026, 2, 10⟩
        acquiredPortionOfInventoryAndOccupiedPremises := true
        prior3MonthWrittenNoticeToCreditor := .no
        prior3MonthRegistryAndVisibleSign := .no
        prior3MonthAppropriateMeansNoticeToAllCreditors := .yes }
    (evalM280CommercialPresumption { base with ordinaryPublicationImpossible := .no }).status = .sat ∧
    (evalM280CommercialPresumption { base with ordinaryPublicationImpossible := .unknown }).status = .undet ∧
    (evalM280CommercialPresumption { base with ordinaryPublicationImpossible := .yes }).status = .viol := by
  decide

/-- `m. 280/3` organik bag / yakin ticari iliski koordinatinda `r_orthodox` (`.sat`) ile
    `r_strictTextual` (`.viol`) arasindaki yorum ayrimi. -/
theorem m280_3_organic_tie_reading_split :
    let inp : IntentToHarmInputM280 :=
      { dispositionDate := ⟨2024, 3, 10⟩
        assetsInsufficient := .yes
        debtorIntentToHarm := .yes
        thirdPartyKnewOrClearSigns := .no
        trackingInitiated := .yes
        trackingInitiationDate := some ⟨2025, 4, 15⟩
        m280_3CloseRelative := false
        isOrganicTieOrCloseAssociate := true
        m280_3PresumptionRebutted := .no }
    (evalIntentToHarmM280 r_orthodox inp).status = .sat ∧
    (evalIntentToHarmM280 r_strictTextual inp).status = .viol := by
  decide

/-! #### 9.5 Alt Sistem 4: Iadenin sumulu ve nakdi tazminat ust siniri (`m. 283`) -/

/-- `m. 283/2` nakdi tazminat tavani malin elden cikarma degerini asla asmaz. -/
theorem m283_2_cap_le_asset_value (v c : Nat) :
    m283_2CashCompensationCap v c ≤ v :=
  Nat.min_le_left v c

/-- `m. 283/2` nakdi tazminat tavani davacinin alacagini asla asmaz. -/
theorem m283_2_cap_le_plaintiff_claim (v c : Nat) :
    m283_2CashCompensationCap v c ≤ c :=
  Nat.min_le_right v c

/-- `m. 283/son` iyi niyetli bagislanan tavani dava zamaninda elinde kalan miktari asla asmaz. -/
theorem m283_son_cap_le_remaining_hand (h c : Nat) :
    m283_sonGoodFaithDoneeCap h c ≤ h :=
  Nat.min_le_left h c

/-- `m. 283/son` iyi niyetli bagislanan tavani davacinin alacagini asla asmaz. -/
theorem m283_son_cap_le_plaintiff_claim (h c : Nat) :
    m283_sonGoodFaithDoneeCap h c ≤ c :=
  Nat.min_le_right h c

/-- `2004 IIK m. 283/1`: tapu kaydinin tashihini (iptal ve borclu adina tescil) arayan
    talep veya hukum diger tum alanlardan bagimsiz olarak daima `.viol` olur. -/
theorem m283_1_title_rectification_always_viol (inp : RestitutionInputM283)
    (hMode : inp.reliefMode = some .requiresTitleCancellationAndTransferToDebtor) :
    (evalRestitutionM283 inp).status = .viol := by
  simp [evalRestitutionM283, hMode, Verdict.mkViol]

/-- `2004 IIK m. 283/1`: mal ucuncu kiside duruyorsa (elden cikarilmamissa) ve iyi niyetli
    bagislanan sinirlamasi yoksa kaydin tashihine mahal olmadan haciz-satis yetkisi `.sat` olur. -/
theorem m283_1_seizure_without_title_change_sat (inp : RestitutionInputM283)
    (hMode : inp.reliefMode = some .seizureAndSaleWithoutTitleChange)
    (hNotDisp : inp.thirdPartyDisposedAsset = .no)
    (hNotGF : inp.isGoodFaithDonee = .no) :
    (evalRestitutionM283 inp).status = .sat := by
  simp [evalRestitutionM283, hMode, hNotDisp, hNotGF, Verdict.mkSat]

/-- `2004 IIK m. 283/2`: ucuncu kisi mali elden cikarmissa ve gerekli parasal tutarlarin
    tamami verilmis iken davacinin alacagini asan (`prop > claim`) nakdi tazminat tutari
    daima `.viol` olur. -/
theorem m283_2_cash_exceeding_plaintiff_claim_always_viol (inp : RestitutionInputM283)
    (prop claim assetVal : Nat)
    (hMode : inp.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : inp.thirdPartyDisposedAsset = .yes)
    (hProp : inp.proposedCompensation = some prop)
    (hClaim : inp.plaintiffClaimAmount = some claim)
    (hAsset : inp.assetValueAtDisposal = some assetVal)
    (hDonee : inp.isGoodFaithDonee = .no ∨ ∃ hand, inp.isGoodFaithDonee = .yes ∧ inp.remainingHandValue = some hand)
    (hExceed : prop > claim) :
    (evalRestitutionM283 inp).status = .viol := by
  rcases hDonee with hNo | ⟨hand, hYes, hHand⟩
  · unfold evalRestitutionM283
    simp only [hMode, hDisp, hProp, hClaim, hAsset, hNo, hExceed, ite_true, Verdict.andAll, List.foldl]
    apply statusAnd_viol_left
    · apply statusAnd_viol_left
      · simp [Verdict.mkViol]
      · by_cases h : prop > assetVal <;> simp [h, Verdict.mkSat, Verdict.mkViol]
    · simp [Verdict.mkSat]
  · unfold evalRestitutionM283
    simp only [hMode, hDisp, hProp, hClaim, hAsset, hYes, hHand, hExceed, ite_true, Verdict.andAll, List.foldl]
    apply statusAnd_viol_left
    · apply statusAnd_viol_left
      · simp [Verdict.mkViol]
      · by_cases h : prop > assetVal <;> simp [h, Verdict.mkSat, Verdict.mkViol]
    · by_cases h : prop > hand <;> simp [h, Verdict.mkSat, Verdict.mkViol]

/-- `2004 IIK m. 283/2`: gerekli parasal tutarlarin tamami verilmis iken malin elden
    cikarma degerini asan (`prop > assetVal`) nakdi tazminat tutari daima `.viol` olur. -/
theorem m283_2_cash_exceeding_asset_value_always_viol (inp : RestitutionInputM283)
    (prop claim assetVal : Nat)
    (hMode : inp.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : inp.thirdPartyDisposedAsset = .yes)
    (hProp : inp.proposedCompensation = some prop)
    (hClaim : inp.plaintiffClaimAmount = some claim)
    (hAsset : inp.assetValueAtDisposal = some assetVal)
    (hDonee : inp.isGoodFaithDonee = .no ∨ ∃ hand, inp.isGoodFaithDonee = .yes ∧ inp.remainingHandValue = some hand)
    (hExceed : prop > assetVal) :
    (evalRestitutionM283 inp).status = .viol := by
  rcases hDonee with hNo | ⟨hand, hYes, hHand⟩
  · unfold evalRestitutionM283
    simp only [hMode, hDisp, hProp, hClaim, hAsset, hNo, hExceed, ite_true, Verdict.andAll, List.foldl]
    apply statusAnd_viol_left
    · apply statusAnd_viol_right
      · by_cases h : prop > claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
      · simp [Verdict.mkViol]
    · simp [Verdict.mkSat]
  · unfold evalRestitutionM283
    simp only [hMode, hDisp, hProp, hClaim, hAsset, hYes, hHand, hExceed, ite_true, Verdict.andAll, List.foldl]
    apply statusAnd_viol_left
    · apply statusAnd_viol_right
      · by_cases h : prop > claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
      · simp [Verdict.mkViol]
    · by_cases h : prop > hand <;> simp [h, Verdict.mkSat, Verdict.mkViol]

/-- `2004 IIK m. 283/2`: `prop ≤ min(assetVal, claim)` kosulu saglaniyorsa (iyi niyetli
    bagislanan degilse) nakdi tazminat `.sat` olur. -/
theorem m283_2_cash_within_min_cap_sat (inp : RestitutionInputM283)
    (prop assetVal claim : Nat)
    (hMode : inp.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : inp.thirdPartyDisposedAsset = .yes)
    (hNotGF : inp.isGoodFaithDonee = .no)
    (hProp : inp.proposedCompensation = some prop)
    (hAsset : inp.assetValueAtDisposal = some assetVal)
    (hClaim : inp.plaintiffClaimAmount = some claim)
    (hCap : prop ≤ m283_2CashCompensationCap assetVal claim) :
    (evalRestitutionM283 inp).status = .sat := by
  have hLeAsset : prop ≤ assetVal := Nat.le_trans hCap (m283_2_cap_le_asset_value _ _)
  have hLeClaim : prop ≤ claim := Nat.le_trans hCap (m283_2_cap_le_plaintiff_claim _ _)
  have hNotGtClaim : ¬ prop > claim := Nat.not_lt.mpr hLeClaim
  have hNotGtAsset : ¬ prop > assetVal := Nat.not_lt.mpr hLeAsset
  simp [evalRestitutionM283, hMode, hDisp, hNotGF, hProp, hAsset, hClaim,
    hNotGtClaim, hNotGtAsset, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `2004 IIK m. 283/son`: gerekli parasal tutarlarin tamami verilmis iken iyi niyetli
    bagislanandan dava zamaninda elinde kalan miktari (`hand`) asan nakdi tazminat
    istenmesi daima `.viol` olur. -/
theorem m283_son_good_faith_donee_exceeding_remaining_hand_always_viol (inp : RestitutionInputM283)
    (prop claim assetVal hand : Nat)
    (hMode : inp.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : inp.thirdPartyDisposedAsset = .yes)
    (hGF : inp.isGoodFaithDonee = .yes)
    (hProp : inp.proposedCompensation = some prop)
    (hClaim : inp.plaintiffClaimAmount = some claim)
    (hAsset : inp.assetValueAtDisposal = some assetVal)
    (hHand : inp.remainingHandValue = some hand)
    (hExceed : prop > hand) :
    (evalRestitutionM283 inp).status = .viol := by
  unfold evalRestitutionM283
  simp only [hMode, hDisp, hGF, hProp, hClaim, hAsset, hHand, hExceed, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right
  · apply verdict_and_ne_conf
    · by_cases h : prop > claim <;> simp [h, Verdict.mkSat, Verdict.mkViol]
    · by_cases h : prop > assetVal <;> simp [h, Verdict.mkSat, Verdict.mkViol]
  · simp [Verdict.mkViol]

/-- Regresyon (M5): `m. 283` nakdi tazminat ve iyi niyetli bagislanan haciz-satis yollarinda
    gerekli parasal tutarlardan herhangi biri `none` birakildiginda, bilinen diger ust sinir
    asilmis olsa dahi kesin `.viol` veya `.sat` yerine `.undet` doner. -/
theorem m283_missing_monetary_amount_always_undet_never_viol_or_sat :
    (evalRestitutionM283 {
      reliefMode := some .cashCompensationForDisposedAsset,
      thirdPartyDisposedAsset := .yes,
      isGoodFaithDonee := .no,
      proposedCompensation := some 100,
      plaintiffClaimAmount := some 90,
      assetValueAtDisposal := none
    }).status = .undet ∧
    (evalRestitutionM283 {
      reliefMode := some .cashCompensationForDisposedAsset,
      thirdPartyDisposedAsset := .yes,
      isGoodFaithDonee := .no,
      proposedCompensation := some 100,
      plaintiffClaimAmount := none,
      assetValueAtDisposal := some 90
    }).status = .undet ∧
    (evalRestitutionM283 {
      reliefMode := some .cashCompensationForDisposedAsset,
      thirdPartyDisposedAsset := .yes,
      isGoodFaithDonee := .yes,
      proposedCompensation := some 100,
      plaintiffClaimAmount := some 90,
      assetValueAtDisposal := some 110,
      remainingHandValue := none
    }).status = .undet ∧
    (evalRestitutionM283 {
      reliefMode := some .seizureAndSaleWithoutTitleChange,
      thirdPartyDisposedAsset := .no,
      isGoodFaithDonee := .yes,
      proposedCompensation := some 100,
      plaintiffClaimAmount := none,
      remainingHandValue := some 80
    }).status = .undet := by
  decide

/-- `2004 IIK m. 283/son`: iyi niyetli bagislananin sorumlulugu elinde kalan miktar,
    malin elden cikarma degeri ve davaci alacagi sinirlari icindeyse `.sat` olur. -/
theorem m283_son_good_faith_donee_within_bounds_sat (inp : RestitutionInputM283)
    (prop hand claim assetVal : Nat)
    (hMode : inp.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : inp.thirdPartyDisposedAsset = .yes)
    (hGF : inp.isGoodFaithDonee = .yes)
    (hProp : inp.proposedCompensation = some prop)
    (hHand : inp.remainingHandValue = some hand)
    (hClaim : inp.plaintiffClaimAmount = some claim)
    (hAsset : inp.assetValueAtDisposal = some assetVal)
    (hLeHand : prop ≤ hand)
    (hLeClaim : prop ≤ claim)
    (hLeAsset : prop ≤ assetVal) :
    (evalRestitutionM283 inp).status = .sat := by
  have h1 : ¬ prop > claim := Nat.not_lt.mpr hLeClaim
  have h2 : ¬ prop > assetVal := Nat.not_lt.mpr hLeAsset
  have h3 : ¬ prop > hand := Nat.not_lt.mpr hLeHand
  simp [evalRestitutionM283, hMode, hDisp, hGF, hProp, hHand, hClaim, hAsset,
    h1, h2, h3, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `m. 283` varsayilan girdisi (`none` ve `.unknown` olgularla) asla `.sat` olmaz, `.undet` doner. -/
theorem m283_defaults_undet :
    (evalRestitutionM283 {}).status = .undet := by
  decide

/-- `m. 283` M5 korumasi: nakdi tazminat yolunda tutarlar bos birakildiginda (`none`) asla
    `.sat` donmez, `.undet` doner; acikca `some 0` verilmesi ile `none` birbirinden ayrilir. -/
theorem m283_cash_missing_amounts_vs_zero_distinguished :
    let missingAll : RestitutionInputM283 :=
      { reliefMode := some .cashCompensationForDisposedAsset
        thirdPartyDisposedAsset := .yes
        isGoodFaithDonee := .no }
    let missingClaim : RestitutionInputM283 :=
      { missingAll with
        assetValueAtDisposal := some 100000
        proposedCompensation := some 50000 }
    let missingAsset : RestitutionInputM283 :=
      { missingAll with
        plaintiffClaimAmount := some 100000
        proposedCompensation := some 50000 }
    let explicitZeros : RestitutionInputM283 :=
      { missingAll with
        plaintiffClaimAmount := some 0
        assetValueAtDisposal := some 0
        proposedCompensation := some 0 }
    (evalRestitutionM283 missingAll).status = .undet ∧
    (evalRestitutionM283 missingClaim).status = .undet ∧
    (evalRestitutionM283 missingAsset).status = .undet ∧
    (evalRestitutionM283 explicitZeros).status = .sat := by
  decide

/-! #### 9.6 Alt sistemler arasi butunlesik teoremler (`m. 277-284`) -/

/-- B1 evrensel guvencesi: ayni davada `forfeiture.dispositionDate` ile maddi iptal
    dayanaklarindaki tasarruf tarihleri tutarsizsa (`groundMatchesDispositionDate = false`)
    genel hukum tum 8 okumada kesin `.undet` olur, asla `.sat` olmaz. -/
theorem overall_mismatched_disposition_date_always_undet (r : ConveyanceReading)
    (c : FraudulentConveyanceCase)
    (hMismatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = false) :
    (evalFraudulentConveyance r c).overallVerdict.status = .undet ∧
    (evalFraudulentConveyance r c).overallVerdict.status ≠ .sat := by
  simp [evalFraudulentConveyance, hMismatch, Verdict.mkUndet]

/-- B1 regresyon teoremi (`05.01.2026` vs `05.01.2030` karsi ornegi):
    ayni davada `forfeiture.dispositionDate` ile `m. 278`/`m. 280` `dispositionDate`
    alanlarinin farkli verilerek 5 yillik hak dusurucu surenin asilmasi engellenir; her
    iki yonde ve `alternativeAny` icinde genel hukum `.undet` doner ve asla `.sat` olmaz. -/
theorem overall_b1_different_disposition_dates_2026_vs_2030_never_sat :
    let d2026 : SimpleDate := ⟨2026, 1, 5⟩
    let d2030 : SimpleDate := ⟨2030, 1, 5⟩
    let cBypassForfeiture : FraudulentConveyanceCase :=
      { standing :=
          { hasInsolvencyCertAtFiling := .yes
            debtOriginatedBeforeDisposition := .yes }
        forfeiture :=
          { dispositionDate := d2030
            lawsuitFilingDate := ⟨2031, 6, 1⟩ }
        ground := .gratuitousM278
          { dispositionDate := d2026
            referenceInsolvencyDate := ⟨2026, 6, 1⟩
            kind := some .pureGratuitousOrDonation
            isCustomaryGift := .no }
        restitution :=
          { reliefMode := some .seizureAndSaleWithoutTitleChange
            thirdPartyDisposedAsset := .no
            isGoodFaithDonee := .no } }
    let cBypassLookback : FraudulentConveyanceCase :=
      { cBypassForfeiture with
        forfeiture :=
          { dispositionDate := d2026
            lawsuitFilingDate := ⟨2030, 6, 1⟩ }
        ground := .gratuitousM278
          { dispositionDate := d2030
            referenceInsolvencyDate := ⟨2030, 6, 1⟩
            kind := some .pureGratuitousOrDonation
            isCustomaryGift := .no } }
    let cAltMismatch : FraudulentConveyanceCase :=
      { cBypassForfeiture with
        forfeiture :=
          { dispositionDate := d2026
            lawsuitFilingDate := ⟨2030, 6, 1⟩ }
        ground := .alternativeAny
          (m278 := some
            { dispositionDate := d2026
              referenceInsolvencyDate := ⟨2026, 6, 1⟩
              kind := some .pureGratuitousOrDonation
              isCustomaryGift := .no })
          (m280 := some
            { dispositionDate := d2030
              assetsInsufficient := .yes
              debtorIntentToHarm := .yes
              thirdPartyKnewOrClearSigns := .yes
              trackingInitiated := .yes
              trackingInitiationDate := some ⟨2030, 6, 1⟩ }) }
    (evalFraudulentConveyance r_orthodox cBypassForfeiture).overallVerdict.status = .undet ∧
    (evalFraudulentConveyance r_orthodox cBypassForfeiture).overallVerdict.status ≠ .sat ∧
    (evalFraudulentConveyance r_orthodox cBypassLookback).overallVerdict.status = .undet ∧
    (evalFraudulentConveyance r_orthodox cBypassLookback).overallVerdict.status ≠ .sat ∧
    (evalFraudulentConveyance r_orthodox cAltMismatch).overallVerdict.status = .undet ∧
    (evalFraudulentConveyance r_orthodox cAltMismatch).overallVerdict.status ≠ .sat := by
  decide

/-- `m. 278/1` (1 yillik geriye donuk donem) ile `m. 284` (5 yillik hak dusurucu sure) asla
    birbirine karistirilamaz: `m. 284` suresi korunmus olsa dahi (ayni tasarruf tarihinde)
    `m. 278` 1 yillik donemin disinda kalan bir tasarrufta genel hukum tum 8 okumada `.viol` olur. -/
theorem overall_m278_one_year_vs_m284_five_year_not_conflated (r : ConveyanceReading)
    (c : FraudulentConveyanceCase) (g : GratuitousInputM278)
    (hGrd : c.ground = .gratuitousM278 g)
    (hSameDate : g.dispositionDate = c.forfeiture.dispositionDate)
    (hv1 : isValidSimpleDate g.dispositionDate = true)
    (hv2 : isValidSimpleDate g.referenceInsolvencyDate = true)
    (hOrd : dateLe g.dispositionDate g.referenceInsolvencyDate = true)
    (hOut : withinOneYearLookback g.dispositionDate g.referenceInsolvencyDate = false) :
    (evalFraudulentConveyance r c).overallVerdict.status = .viol := by
  have hMatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = true := by
    simp [hGrd, groundMatchesDispositionDate, hSameDate]
  have hgViol : (evalAnnulmentGround r c.ground).status = .viol := by
    rw [hGrd]
    exact m278_outside_one_year_lookback_always_viol g hv1 hv2 hOrd hOut
  unfold evalFraudulentConveyance
  simp only [hMatch, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left _ (evalRestitutionM283_ne_conf c.restitution)
  apply statusAnd_viol_right _ hgViol
  exact verdict_and_ne_conf (evalStandingM277_ne_conf r c.standing) (evalForfeitureM284_ne_conf c.forfeiture)

/-- Ters yon (`m. 284` ustunlugu): tasarruf tarihleri tutarliyken dava `m. 284` 5 yillik hak
    dusurucu suresi (takvim-dogrulanmis) gectikten sonra acilmissa genel hukum tum 8 okumada
    `.viol` olur. -/
theorem overall_m284_five_year_forfeiture_bars_all_readings (r : ConveyanceReading)
    (c : FraudulentConveyanceCase)
    (hMatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = true)
    (hv1 : isValidSimpleDate c.forfeiture.dispositionDate = true)
    (hv2 : isValidSimpleDate c.forfeiture.lawsuitFilingDate = true)
    (hOrd : dateLe c.forfeiture.dispositionDate c.forfeiture.lawsuitFilingDate = true)
    (hLate : dateLe c.forfeiture.lawsuitFilingDate (m284FiveYearDeadline c.forfeiture.dispositionDate) = false)
    (hEve : dateLe c.forfeiture.lawsuitFilingDate
      (latestReadingBusinessDay (rawFiveYearDeadline c.forfeiture.dispositionDate)) = false)
    (hCal : nextBusinessDayCalendarStatus (rawFiveYearDeadline c.forfeiture.dispositionDate) = .verified2020_2035) :
    (evalFraudulentConveyance r c).overallVerdict.status = .viol := by
  have hfViol : (evalForfeitureM284 c.forfeiture).status = .viol :=
    forfeiture_m284_expired_verified_calendar_viol c.forfeiture hv1 hv2 hOrd hLate hEve hCal
  unfold evalFraudulentConveyance
  simp only [hMatch, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left _ (evalRestitutionM283_ne_conf c.restitution)
  apply statusAnd_viol_left _ (evalAnnulmentGround_ne_conf r c.ground)
  exact statusAnd_viol_right (evalStandingM277_ne_conf r c.standing) hfViol

/-- `m. 283/1` tapu kaydinin tashihi (iptal ve borclu adina tescil) istendiginde (tasarruf
    tarihleri tutarliyken) diger tum sartlar tam olsa dahi genel hukum tum 8 okumada `.viol` olur. -/
theorem overall_title_change_request_always_viol (r : ConveyanceReading)
    (c : FraudulentConveyanceCase)
    (hMatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = true)
    (hMode : c.restitution.reliefMode = some .requiresTitleCancellationAndTransferToDebtor) :
    (evalFraudulentConveyance r c).overallVerdict.status = .viol := by
  have hrViol : (evalRestitutionM283 c.restitution).status = .viol :=
    m283_1_title_rectification_always_viol c.restitution hMode
  unfold evalFraudulentConveyance
  simp only [hMatch, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right _ hrViol
  exact verdict_and_ne_conf
    (verdict_and_ne_conf (evalStandingM277_ne_conf r c.standing) (evalForfeitureM284_ne_conf c.forfeiture))
    (evalAnnulmentGround_ne_conf r c.ground)

/-- `m. 283/2` gerekli parasal tutarlarin tamami verilmis iken davaci alacagini asan nakdi
    tazminat talebinde (tasarruf tarihleri tutarliyken) genel hukum tum 8 okumada `.viol` olur. -/
theorem overall_cash_compensation_exceeding_claim_always_viol (r : ConveyanceReading)
    (c : FraudulentConveyanceCase) (prop claim assetVal : Nat)
    (hMatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = true)
    (hMode : c.restitution.reliefMode = some .cashCompensationForDisposedAsset)
    (hDisp : c.restitution.thirdPartyDisposedAsset = .yes)
    (hProp : c.restitution.proposedCompensation = some prop)
    (hClaim : c.restitution.plaintiffClaimAmount = some claim)
    (hAsset : c.restitution.assetValueAtDisposal = some assetVal)
    (hDonee : c.restitution.isGoodFaithDonee = .no ∨
      ∃ hand, c.restitution.isGoodFaithDonee = .yes ∧ c.restitution.remainingHandValue = some hand)
    (hExceed : prop > claim) :
    (evalFraudulentConveyance r c).overallVerdict.status = .viol := by
  have hrViol : (evalRestitutionM283 c.restitution).status = .viol :=
    m283_2_cash_exceeding_plaintiff_claim_always_viol c.restitution prop claim assetVal
      hMode hDisp hProp hClaim hAsset hDonee hExceed
  unfold evalFraudulentConveyance
  simp only [hMatch, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_right _ hrViol
  exact verdict_and_ne_conf
    (verdict_and_ne_conf (evalStandingM277_ne_conf r c.standing) (evalForfeitureM284_ne_conf c.forfeiture))
    (evalAnnulmentGround_ne_conf r c.ground)

/-- Aciz vesikasi ve iflas idaresi sifati yoksa (`m. 277`, tasarruf tarihleri tutarliyken)
    genel hukum tum 8 okumada `.viol` olur. -/
theorem overall_missing_standing_always_viol (r : ConveyanceReading)
    (c : FraudulentConveyanceCase)
    (hMatch : groundMatchesDispositionDate c.forfeiture.dispositionDate c.ground = true)
    (hFiling : c.standing.hasInsolvencyCertAtFiling = .no)
    (hCure : c.standing.hasInsolvencyCertCuredDuringTrial = .no)
    (hBankr : c.standing.hasBankruptcyStanding = .no) :
    (evalFraudulentConveyance r c).overallVerdict.status = .viol := by
  have hsViol : (evalStandingM277 r c.standing).status = .viol :=
    standing_m277_missing_cert_and_bankruptcy_always_viol r c.standing hFiling hCure hBankr
  unfold evalFraudulentConveyance
  simp only [hMatch, ite_true, Verdict.andAll, List.foldl]
  apply statusAnd_viol_left _ (evalRestitutionM283_ne_conf c.restitution)
  apply statusAnd_viol_left _ (evalAnnulmentGround_ne_conf r c.ground)
  exact statusAnd_viol_left hsViol (evalForfeitureM284_ne_conf c.forfeiture)

/-- Alternatif dayanaklar (`alternativeAny`, 25/12/2025 sonrasi tasarruf): tasarruf `m. 278/1`
    1 yillik donemi disinda kalsa bile, 5 yillik takip suresi icinde `m. 280` zarar verme kasti
    sartlari tamamsa genel hukum `.sat` olur. -/
theorem overall_alternative_grounds_m280_succeeds_when_m278_outside_one_year :
    let c : FraudulentConveyanceCase :=
      { standing :=
          { hasInsolvencyCertAtFiling := .yes
            debtOriginatedBeforeDisposition := .yes }
        forfeiture :=
          { dispositionDate := ⟨2026, 1, 10⟩
            lawsuitFilingDate := ⟨2028, 2, 10⟩ }
        ground := .alternativeAny
          (m278 := some
            { dispositionDate := ⟨2026, 1, 10⟩
              referenceInsolvencyDate := ⟨2027, 6, 15⟩
              kind := some .pureGratuitousOrDonation
              isCustomaryGift := .no })
          (m280 := some
            { dispositionDate := ⟨2026, 1, 10⟩
              assetsInsufficient := .yes
              debtorIntentToHarm := .yes
              thirdPartyKnewOrClearSigns := .yes
              trackingInitiated := .yes
              trackingInitiationDate := some ⟨2027, 6, 15⟩ })
        restitution :=
          { reliefMode := some .seizureAndSaleWithoutTitleChange
            thirdPartyDisposedAsset := .no
            isGoodFaithDonee := .no } }
    (evalFraudulentConveyance r_orthodox c).overallVerdict.status = .sat := by
  decide

/-! ### 10. Derleme-zamani `example` pozitif ikiz ve regresyon kontrolleri -/

/-- Pozitif ikiz (NC44, 25/12/2025 sonrasi): `m. 284` 5 yillik hak dusurucu suresi icinde
    (`.sat`) olmasina karsin `m. 278/1` 1 yillik geriye donuk donem disinda kalan tasarrufta
    `groundVerdict = .viol` ve `overallVerdict = .viol` doner. -/
example :
    let res := evalFraudulentConveyance r_orthodox witnessM278OutsideOneYearWithinM284FiveYear
    res.forfeitureVerdict.status = .sat ∧
    res.groundVerdict.status = .viol ∧
    res.overallVerdict.status = .viol := by
  decide

/-- Pozitif ikiz (NC45-1): `m. 283/2` davaci alacagini asan nakdi tazminat `.viol`,
    `min(assetValueAtDisposal, plaintiffClaimAmount)` sinirinda kalan tutar `.sat` doner. -/
example :
    (evalRestitutionM283 witnessM283CashExceedsClaim).status = .viol ∧
    (evalRestitutionM283 { witnessM283CashExceedsClaim with proposedCompensation := some 50000000 }).status = .sat := by
  decide

/-- Pozitif ikiz (NC45-2): `m. 283/1` tapu tashihi talebi `.viol`, kaydin tashihine mahal olmadan
    haciz ve satis yetkisi `.sat` doner. -/
example :
    (evalRestitutionM283 witnessM283RequiresTitleChange).status = .viol ∧
    (evalRestitutionM283 { witnessM283RequiresTitleChange with reliefMode := some .seizureAndSaleWithoutTitleChange }).status = .sat := by
  decide

/-- `m. 278/2-a` (24/12/2025 - 7571/2 md., yururluk 25/12/2025) ortak konutta yasayan kisiye
    2026 tarihli tasarruf: `isCustomaryGift = .unknown` iken `.undet`, `isCustomaryGift = .no`
    ve ivaz belirsizse `.undet`, ivaz ispatlanamazsa `.sat`, gercek degere uygun ivaz veya
    alisilmis hediye ispatlanirsa `.viol` doner. -/
example :
    let base : GratuitousInputM278 :=
      { dispositionDate := ⟨2026, 1, 10⟩
        referenceInsolvencyDate := ⟨2026, 6, 15⟩
        kind := some .closeRelationTransfer
        closeRelation := some .sharedHouseholdResident }
    (evalGratuitousM278 { base with realValueConsiderationProven := .no }).status = .undet ∧
    (evalGratuitousM278 { base with isCustomaryGift := .no }).status = .undet ∧
    (evalGratuitousM278 { base with isCustomaryGift := .no, realValueConsiderationProven := .no }).status = .sat ∧
    (evalGratuitousM278 { base with isCustomaryGift := .no, realValueConsiderationProven := .yes }).status = .viol ∧
    (evalGratuitousM278 { base with isCustomaryGift := .yes, realValueConsiderationProven := .no }).status = .viol := by
  decide

/-- `m. 283/son` iyi niyetli bagislanan korumasi: dava zamaninda elinde kalan 120.000 TL'yi asan
    200.000 TL istem `.viol`, 120.000 TL istem `.sat`, belirsiz elinde kalan miktar `.undet` doner. -/
example :
    let base : RestitutionInputM283 :=
      { reliefMode := some .cashCompensationForDisposedAsset
        thirdPartyDisposedAsset := .yes
        isGoodFaithDonee := .yes
        plaintiffClaimAmount := some 50000000
        assetValueAtDisposal := some 30000000
        remainingHandValue := some 12000000
        proposedCompensation := some 20000000 }
    (evalRestitutionM283 base).status = .viol ∧
    (evalRestitutionM283 { base with proposedCompensation := some 12000000 }).status = .sat ∧
    (evalRestitutionM283 { base with remainingHandValue := none, proposedCompensation := some 12000000 }).status = .undet := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalVerifiedDeadlineBound ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .sat ∧
    (evalVerifiedDeadlineBound ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .undet ∧
    (evalVerifiedDeadlineBound ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp" "cov").status = .viol ∧
    (evalVerifiedDeadlineBound ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp" "cov").status = .undet := by
  decide

end TrLaw.Reasoning.FraudulentConveyanceDefeasible

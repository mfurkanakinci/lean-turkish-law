/-
  TrLaw/Reasoning/ContractsObligationsDefeasible.lean
  6098 sayili Turk Borclar Kanunu (TBK m. 20, 21, 22, 25, 27, 28, 92, 115, 138),
  6502 sayili Tuketicinin Korunmasi Hakkinda Kanun (TKHK m. 5) ve
  6102 sayili Turk Ticaret Kanunu (TTK m. 18/2) uzerinde sozlesme hukmu gecerliligi,
  sorumsuzluk anlasmalari, genel islem kosullari (GIK), tuketici haksiz sartlari,
  kismi hukumsuzluk, asiri yararlanma ve asiri ifa guclugu modeli
  (Lean 4, sifir acik kanit, yalniz standart cekirdek aksiyomlari, 0 Mathlib).

  Katmanli mimari:
    - Katman 1 (Emredici kesin hukumsuzluk): TBK m. 27/1 & TBK m. 115/1-3
    - Katman 2 (Standart sart / GIK & Tuketici ozel kanunu): TBK m. 20-25 & 6502 TKHK m. 5
      * 6502 TKHK m. 5/1 tekil sozlesme tuketici sarti (`preparedForMultipleContracts = false`)
        TBK m. 20/1'in "cok sayida benzer sozlesme" onkosulundan bagimsizdir.
      * GIK yolunda icerik denetimi yalniz TBK m. 21 yururluk denetimi gectikten sonra calisir;
        yazilmamis sayilma (m. 21) ile kesin hukumsuzluk (m. 25 / 6502 m. 5) birbiriyle karistirilmaz.
      * TTK m. 18/2 basiretli tacir okumasi TBK m. 25 icerik denetimini asla kaldirmaz; yalniz
        olagan ticari standart kosullarda TBK m. 21/1 acik bildirim yukune iliskin doktrin ayrimini tasir.
    - Kismi hukumsuzluk ayrimi: TBK m. 22 (yalniz m. 21 yazilmamis sayilma), TBK m. 25 doktrin
      ayrimi (m. 22 kiyasi vs. m. 27/2), 6502 TKHK m. 5/2 ve TBK m. 27/2
    - Katman 3 (Acik doku sinirli uyarlama & somut takvimli oransizlik): TBK m. 138 & TBK m. 28
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.ContractsObligationsDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Temporal
open TrLaw.Reasoning.Verdict

/-- Takvim tarihi gecerliligi (`TextReader.isValidCalendarDate` saricisi). -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-! ### 1. Parametrik yorum uzayi (`2^4 = 16` okuma) -/

/-- Sozlesme ve borclar hukukunda 4 ortogonal yorum koordinati (`2^4 = 16` okuma). -/
structure ContractReading where
  /-- TBK m. 21/1 acik bildirim yuku tacirler arasindaki olagan ticari/sektor standart kosullarinda
      da siki bicimde uygulanir mi (`true`: lafzi/siki okuma)? `false` (TTK m. 18/2 basiretli tacir
      okumasi) yalniz `isRoutineCommercialStandardTerm = true` olan olagan ticari standart sartlarda
      m. 21/1 acik bildirim yukunu yumusatir; olagan olmayan aleyhe GIK, m. 21/1 ogrenme imkani ve
      kabul kosullari, m. 21/2 sasirtici kosul yasagi ve TBK m. 25 icerik denetimi ile m. 27/m. 115
      emredici hukumleri tum okumalarda eksiksiz yururlukte kalir. -/
  merchantStrictIncorporationM21 : Bool
  /-- Tuketici sozlesmelerinde 6502 TKHK m. 5 (ozel kanun: m. 5/1 tekil sozlesmede dahi muzakere
      edilmemis sart denetimi, m. 5/3 muzakere ispat yuku duzenleyende, m. 5/4 tuketici lehine
      yorum, m. 5/6 kurulus kosullari ve bagli sozlesmeler, m. 5/7 yalniz acik asli edim/bedel
      dengesi siniri ve m. 5/2 kesin hukumsuzluk) genel TBK m. 20-25 onune gecer mi? -/
  consumer6502LexSpecialis       : Bool
  /-- TBK m. 115/2 hizmet sozlesmesinden kaynaklanan her turlu borca iliskin sorumsuzluk
      yasagi metin lafzina gore her iki tarafin borcuna mi uygulanir (`true`), yoksa yalniz
      isverenin sorumsuzluguna (zayif taraf korumasina) mi ozgulenir (`false`)? -/
  serviceContractM115_2Strict    : Bool
  /-- TBK m. 25 / 6502 m. 5 durustluk ve dengesizlik olcutu `.unknown` kaldiginda
      acik doku (`OpenTextureReason.custom "tbk25_tkhk5_durustluk_dengesizlik"`) olarak
      `.undet` korunur mu (`true`: kabul edilen okuma; `false`: karsi-okuma)? -/
  gikContentControlOpenTexture   : Bool
  deriving DecidableEq, Repr

/-- Ana akim lafzi + acik doku koruyucu okuma. -/
def r_mainstream : ContractReading := ⟨true, true, true, true⟩

/-- TTK m. 18/2 basiretli tacir okumasi: yalniz olagan ticari standart sartlarda m. 21/1 acik
    bildirim yuku yumusatilir; m. 21/2 sasirtici kosul, TBK m. 25 icerik denetimi, m. 27 ve
    m. 115 eksiksiz korunur. -/
def r_prudentMerchant : ContractReading := ⟨false, true, true, true⟩

/-- TBK m. 115/2 icin isci-koruyucu amacsal okuma. -/
def r_employeeProtectiveM115 : ContractReading := ⟨true, true, false, true⟩

/-- Tum 16 okumanin deterministik listesi. -/
def allContractReadings : List ContractReading :=
  [false, true].flatMap fun m =>
    [false, true].flatMap fun c =>
      [false, true].flatMap fun s =>
        [false, true].map fun o =>
          ⟨m, c, s, o⟩

/-- Kabul edilen yorum alt kumesi: 6502 ozel kanun onceligi ve TBK m. 25 / 6502 m. 5 acik doku
    korunumu zorunludur (`r_mainstream`, `r_prudentMerchant` ve `r_employeeProtectiveM115` dahildir). -/
def isAdmissibleContractReading (r : ContractReading) : Bool :=
  r.consumer6502LexSpecialis && r.gikContentControlOpenTexture

/-! ### 2. Alan veri tipleri -/

/-- Karsi tarafin sozlesmedeki sifati (6502 TKHK / 6102 TTK m. 18 / genel TBK ayrimi). -/
inductive CounterpartyRole where
  | consumer
  | merchant
  | nonMerchantCivil
  deriving DecidableEq, Repr

/-- TBK m. 115 kapsaminda sorumsuzluk anlasmasinin konu edindigi kusur derecesi. -/
inductive FaultScope where
  | intent
  | grossNegligence
  | slightNegligence
  deriving DecidableEq, Repr

/-- TBK m. 27/1 mutlak kesin hukumsuzluk nedenleri girdisi. -/
structure MandatoryNullityInput where
  contraryToMandatoryLaw   : TriBool := .no
  contraryToMorality       : TriBool := .no
  contraryToPublicOrder    : TriBool := .no
  contraryToPersonalRights : TriBool := .no
  subjectMatterImpossible  : TriBool := .no
  deriving DecidableEq, Repr

/-- TBK m. 115/1-3 onceden yapilan sorumsuzluk anlasmasi girdisi. -/
structure NonLiabilityClauseInput where
  /-- TBK m. 115 yalniz onceden yapilan sorumsuzluk anlasmalarini hukumsuz kilar. -/
  isPriorAgreement                  : Bool := false
  faultScope                        : FaultScope := .slightNegligence
  /-- TBK m. 115/2: alacakli ile hizmet sozlesmesinden kaynaklanan borc mu? -/
  isServiceContractDebt             : Bool := false
  /-- Hizmet sozlesmesinde sorumsuzluktan yararlanan borclu isveren mi? -/
  debtorIsEmployerInServiceContract : Bool := false
  /-- TBK m. 115/3: kanun veya yetkili makamlar tarafindan verilen izinle yurutulebilen
      uzmanlik gerektiren hizmet, meslek veya sanat mi? -/
  isLicensedSpecialistService       : Bool := false
  deriving DecidableEq, Repr

/-- TBK m. 20-25 ve 6502 TKHK m. 5 standart sart / genel islem kosulu / tuketici haksiz sarti girdisi. -/
structure StandardTermInput where
  /-- TBK m. 20/1: ileride cok sayida benzer sozlesmede kullanmak amaciyla onceden,
      tek basina hazirlanarak karsi tarafa sunulmus mu?
      (Not: 6502 TKHK m. 5/1 tuketici haksiz sart denetimi icin bu onkosul aranmaz.) -/
  preparedForMultipleContracts                  : Bool := false
  /-- Kosul gercekten munferiden muzakere edildi mi?
      (6502 m. 5/3 uyarinca tuketici sozlesmesinde ispat yuku duzenleyendedir.) -/
  individuallyNegotiated                        : TriBool := .no
  /-- TBK m. 20/3: "her birinin tartisilarak kabul edildigine iliskin kayit" (tek basina etkisiz). -/
  hasBoilerplateNegotiationRecital              : Bool := false
  /-- TBK m. 20/1-2: ekte yer almasi, yazi turu/sekli veya metinlerin ozdes olmamasi (etkisiz). -/
  inAnnexOrNonIdenticalText                     : Bool := false
  /-- TBK m. 20/4 & 6502 m. 5/5: kanun veya yetkili makam izniyle yurutulen hizmet (kapsam icinde). -/
  drafterIsLicensedProvider                     : Bool := false
  /-- TTK m. 18/2 doktrin ayrimi alani: ticari teamule uygun olagan sektor standart kosulu mu?
      (`false` ise basiretli tacir okumasinda dahi m. 21/1 acik bildirim yuku gevsetilmez.) -/
  isRoutineCommercialStandardTerm               : Bool := false
  /-- TBK m. 21/1: karsi tarafin menfaatine aykiri kosul mu? -/
  adverseToCounterparty                         : TriBool := .no
  /-- TBK m. 21/1 kosul 1: sozlesme yapilirken varligi hakkinda acikca bilgi verildi mi? -/
  explicitlyDisclosedAtFormation                : TriBool := .yes
  /-- TBK m. 21/1 kosul 2: icerigini ogrenme imkani saglandi mi? -/
  opportunityToLearnContent                     : TriBool := .yes
  /-- TBK m. 21/1 kosul 3: karsi taraf bu kosullari kabul etti mi? -/
  counterpartyAccepted                          : TriBool := .yes
  /-- TBK m. 21/2: sozlesmenin niteligine ve isin ozelligine yabanci sasirtici kosul mu? -/
  foreignToContractNatureAndWork                : TriBool := .no
  /-- TBK m. 25 / 6502 m. 5/1 & m. 5/6: durustluk kuralina aykiri aleyhe / dengesizlik yaratan
      icerik mi? 6502 m. 5/6 uyarinca bu takdirde mal/hizmetin niteligi, sozlesmenin kurulusundaki
      kosullar, diger sozlesme sartlari ve acikca bagli baska sozlesmelerin hukumleri birlikte
      dikkate alinir. -/
  contentUnfairContraryToGoodFaith              : TriBool := .no
  /-- 6502 m. 5/6: sozlesmenin kurulusundaki kosullar ve acikca bagli diger sozlesmeler
      haksizlik degerlendirmesinde gercekten incelendi mi? (`false` iken tuketici sarti `.sat`
      sayilamaz, acik doku `.undet` korunur.) -/
  formationCircumstancesAndLinkedContractsAssessed : Bool := true
  /-- 6502 m. 5/7: asli edim yukumluluklerine veya piyasa degeri/bedele iliskin madde mi? -/
  isCorePerformanceOrPriceTerm                  : Bool := false
  /-- 6502 m. 5/7: yapilan haksizlik denetimi dogrudan asli edimler arasi dengeye veya
      piyasa degeri ile sozlesmedeki fiyat arasi dengeye mi yonelik? (`false` ise asli edim
      maddesi icindeki yan/tali haksiz kayitlar m. 5/7 muafiyetinden yararlanamaz.) -/
  assessmentTargetsCorePriceBalance             : Bool := false
  /-- 6502 m. 5/4 & m. 5/7: tuketicinin anlayabilecegi acik ve anlasilir bir dille kaleme alindi mi? -/
  draftedClearlyAndUnderstandably               : TriBool := .yes
  /-- TBK m. 24: duzenleyene tek yanli olarak karsi taraf aleyhine sozlesme hukmunu
      degistirme veya yeni duzenleme getirme yetkisi veriyor mu? -/
  grantsUnilateralChangeAgainstCounterparty     : Bool := false
  /-- 6502 m. 5/4: sozlesmede yer alan hukum birden fazla anlama geliyor veya belirsiz mi?
      (`true` ise tuketici lehine yorum kurali devreye girer ve m. 5/7 aciklik kosulu saglanmaz.) -/
  termTextAmbiguous                             : Bool := false
  deriving DecidableEq, Repr

/-- Tek bir sozlesme hukmunun birlesik denetim vakasi. -/
structure ContractClauseCase where
  counterpartyRole : CounterpartyRole
  nullityM27       : MandatoryNullityInput := {}
  nonLiabilityM115 : NonLiabilityClauseInput := {}
  standardTerm     : StandardTermInput := {}
  deriving DecidableEq, Repr

/-! ### 3. Katman 1: Emredici kesin hukumsuzluk (TBK m. 27/1 & TBK m. 115) -/

/-- TBK m. 27/1 kesin hukumsuzluk denetimi: emredici hukum, ahlak, kamu duzeni, kisilik haklari
    veya imkansiz konu -> `.viol` (`"tbk6098_m27_1_absolute_nullity"`). Ahlak, kamu duzeni ve
    kisilik haklari `.unknown` iken acik doku nedeniyle `.undet` korunur. -/
def evalMandatoryNullityM27_1 (inp : MandatoryNullityInput) : Verdict :=
  let vMandatory : Verdict :=
    match inp.contraryToMandatoryLaw with
    | .yes     => Verdict.mkViol "tbk6098_m27_1_absolute_nullity"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m27_1_mandatory_law_unknown")
  let vMorality : Verdict :=
    match inp.contraryToMorality with
    | .yes     => Verdict.mkViol "tbk6098_m27_1_absolute_nullity"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk27_1_ahlak_kamu_duzeni_kisilik"))
  let vPublicOrder : Verdict :=
    match inp.contraryToPublicOrder with
    | .yes     => Verdict.mkViol "tbk6098_m27_1_absolute_nullity"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk27_1_ahlak_kamu_duzeni_kisilik"))
  let vPersonalRights : Verdict :=
    match inp.contraryToPersonalRights with
    | .yes     => Verdict.mkViol "tbk6098_m27_1_absolute_nullity"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk27_1_ahlak_kamu_duzeni_kisilik"))
  let vImpossible : Verdict :=
    match inp.subjectMatterImpossible with
    | .yes     => Verdict.mkViol "tbk6098_m27_1_absolute_nullity"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m27_1_impossibility_unknown")
  Verdict.andAll [vMandatory, vMorality, vPublicOrder, vPersonalRights, vImpossible]

/-- TBK m. 115/1-3 sorumsuzluk anlasmasi denetimi:
    - m. 115/1: kast veya agir kusurdan sorumsuzluk onceden kararlastirilmissa kesin hukumsuz.
    - m. 115/2: hizmet sozlesmesinden kaynaklanan borc icin onceden sorumsuzluk anlasmasi.
    - m. 115/3: kanun veya yetkili makamlar tarafindan verilen izinle yurutulebilen uzmanlik
      gerektiren hizmet, meslek veya sanatta yalniz hafif kusur (`faultScope = .slightNegligence`)
      icin onceden sorumsuzluk anlasmasi m. 115/3 koduyla kesin hukumsuzdur; kast veya agir
      kusur halinde m. 115/1 uygulanir ve m. 115/3 hafif kusur kodu ayrica uretilmez. -/
def evalNonLiabilityM115 (r : ContractReading) (inp : NonLiabilityClauseInput) : Verdict :=
  if !inp.isPriorAgreement then
    Verdict.mkSat
  else
    let v115_1 : Verdict :=
      match inp.faultScope with
      | .intent | .grossNegligence =>
          Verdict.mkViol "tbk6098_m115_1_gross_negligence_or_intent_void"
      | .slightNegligence =>
          Verdict.mkSat
    let v115_2 : Verdict :=
      if inp.isServiceContractDebt &&
          (inp.debtorIsEmployerInServiceContract || r.serviceContractM115_2Strict) then
        Verdict.mkViol "tbk6098_m115_2_service_contract_debt_void"
      else
        Verdict.mkSat
    let v115_3 : Verdict :=
      if inp.faultScope == .slightNegligence && inp.isLicensedSpecialistService then
        Verdict.mkViol "tbk6098_m115_3_licensed_specialist_slight_negligence_void"
      else
        Verdict.mkSat
    Verdict.andAll [v115_1, v115_2, v115_3]

/-! ### 4. Katman 2: Genel islem kosullari (TBK m. 20-25) & Tuketici ozel kanunu (6502 m. 5) -/

/-- Katman 2 kapsam siniflandirmasi:
    - `notSubject`: Katman 2 denetimine tabi degil.
    - `gikTrack`: TBK m. 20/1 GIK yolu -> once TBK m. 21 yururluk/sasirtici kosul denetimi;
      yalniz yururluk gectikten sonra icerik denetimi (tuketici icin 6502 m. 5, digerleri icin TBK m. 25).
    - `consumerNonGikM5Track`: 6502 TKHK m. 5/1 tekil sozlesme tuketici yolu
      (`preparedForMultipleContracts = false` olsa dahi munferit muzakeresi ispatlanmamis tuketici
      sarti dogrudan 6502 m. 5 icerik denetimine girer; TBK m. 21 uygulanmaz).
    - `negotiationUnknown`: TBK m. 20 kapsaminda munferit muzakere olgusu belirsiz. -/
inductive Tier2Regime where
  | notSubject
  | gikTrack
  | consumerNonGikM5Track
  | negotiationUnknown
  deriving DecidableEq, Repr

/-- TBK m. 20/1-4 ve 6502 TKHK m. 5/1, 5/3, 5/5 uyarinca Katman 2 yol secimi.
    - TBK m. 20/3: matbu "her biri tartisilarak kabul edildi" kaydi nitelendirmeyi degistirmez.
    - TBK m. 20/1-2: ekte yer alma veya metinlerin ozdes olmamasi nitelendirmeyi degistirmez.
    - TBK m. 20/4 & 6502 m. 5/5: izinle yurutulen hizmetlerde de aynen uygulanir.
    - 6502 m. 5/3: standart sozlesmede (`preparedForMultipleContracts = true`) muzakere
      edilmedigi karinesi ve hazirlayana dusen ispat yuku `.unknown` halini `.gikTrack`'e tasir.
    - 6502 m. 5/1: tekil sozlesmede (`preparedForMultipleContracts = false`) muzakere
      edilmedigi sabit olan (`.no`) tuketici sarti dogrudan `.consumerNonGikM5Track`'e gider;
      muzakere olgusu belirsizse (`.unknown`) standart sart karinesi genisletilmez ve
      `.negotiationUnknown` (`.undet`) doner. -/
def classifyTier2Regime (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : Tier2Regime :=
  if s.preparedForMultipleContracts then
    match s.individuallyNegotiated with
    | .yes => .notSubject
    | .no  => .gikTrack
    | .unknown =>
        if role == .consumer && r.consumer6502LexSpecialis then .gikTrack
        else .negotiationUnknown
  else
    if role == .consumer && r.consumer6502LexSpecialis then
      match s.individuallyNegotiated with
      | .yes     => .notSubject
      | .no      => .consumerNonGikM5Track
      | .unknown => .negotiationUnknown
    else
      .notSubject

/-- 6502 TKHK m. 5/4 yorum kurali ciktisi (tuketici lehine yorum). -/
inductive ConsumerInterpretationRule where
  | ordinaryInterpretation
  | consumerFavorableContraProferentemM5_4
  | interpretationUndeterminedM5_4
  deriving DecidableEq, Repr

/-- 6502 TKHK m. 5/4: tuketici sozlesmesinde yer alan bir hukmun acik ve anlasilir olmamasi
    (`draftedClearlyAndUnderstandably = .no`) veya birden fazla anlama gelmesi
    (`termTextAmbiguous = true`) halinde bu hukum tuketici lehine yorumlanir;
    aciklik/anlasilirlik olgusu `.unknown` ise yorum kurali `.interpretationUndeterminedM5_4` kalir. -/
def evalConsumerInterpretationM5_4 (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : ConsumerInterpretationRule :=
  if role == .consumer && r.consumer6502LexSpecialis then
    if s.termTextAmbiguous || s.draftedClearlyAndUnderstandably == .no then
      .consumerFavorableContraProferentemM5_4
    else if s.draftedClearlyAndUnderstandably == .unknown then
      .interpretationUndeterminedM5_4
    else
      .ordinaryInterpretation
  else
    .ordinaryInterpretation

/-- TBK m. 21/1 (yururluk denetimi) ve m. 21/2 (sasirtici kosul) denetimi.
    `r.merchantStrictIncorporationM21 = false` (TTK m. 18/2 basiretli tacir okumasi) yalniz
    tacirler arasindaki olagan ticari standart sartlarda (`isRoutineCommercialStandardTerm = true`)
    m. 21/1 acik bildirim yukunu yumusatir; ogrenme imkani, kabul, olagan olmayan aleyhe GIK ve
    m. 21/2 sasirtici kosul yasagi her okumada siki bicimde uygulanir. -/
def evalGikIncorporationM21 (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : Verdict :=
  let vSurprise : Verdict :=
    match s.foreignToContractNatureAndWork with
    | .yes     => Verdict.mkViol "tbk6098_m21_2_surprise_term_not_written"
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk21_2_sasirtici_kosul_nitelik"))
  let vAdverse : Verdict :=
    match s.adverseToCounterparty with
    | .no => Verdict.mkSat
    | .unknown =>
        Verdict.mkUndet (.missingFact "tbk6098_m21_1_adverse_interest_unknown")
    | .yes =>
        let vInfo : Verdict :=
          if role == .merchant && !r.merchantStrictIncorporationM21 &&
              s.isRoutineCommercialStandardTerm then
            Verdict.mkSat
          else
            match s.explicitlyDisclosedAtFormation with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
            | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")
        let vOpp : Verdict :=
          match s.opportunityToLearnContent with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
          | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")
        let vAcc : Verdict :=
          match s.counterpartyAccepted with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
          | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")
        Verdict.andAll [vInfo, vOpp, vAcc]
  Verdict.and vSurprise vAdverse

/-- TBK m. 25 ve 6502 TKHK m. 5/1, 5/4, 5/6, 5/7 icerik denetimi.
    - Tuketici (6502 ozel kanun onceligi):
      * m. 5/7 muafiyeti `evalConsumerInterpretationM5_4` ile baglantilidir: yalniz
        `isCorePerformanceOrPriceTerm && assessmentTargetsCorePriceBalance` VE
        `evalConsumerInterpretationM5_4 r role s == .ordinaryInterpretation` halinde uygulanir.
      * m. 5/6 uyarinca kurulus kosullari ve bagli sozlesmeler degerlendirilmeden
        (`formationCircumstancesAndLinkedContractsAssessed = false`) haksizlik takdiri
        tamamlanmis sayilmaz; ne `.sat` ne de kesin `.viol` uretilir, m. 5/6 acik doku
        kaydiyla `.undet` korunur.
    - Tacir ve tacir olmayan diger kisiler:
      * TBK m. 25 icerik denetimi tacirler dahil tum okumalarda yururluktedir; TTK m. 18/2
        TBK m. 25'i kaldirmaz ve `.unknown` haksizlik takdirini `.sat` yapmaz. -/
def evalGikContentControl (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : Verdict :=
  let evalConsumerUnfair : Verdict :=
    if !s.formationCircumstancesAndLinkedContractsAssessed then
      match s.contentUnfairContraryToGoodFaith with
      | .unknown =>
          if r.gikContentControlOpenTexture then
            Verdict.mkUndet
              (.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme"))
              [.openTexture (.custom "tbk25_tkhk5_durustluk_dengesizlik")]
          else
            Verdict.mkUndet (.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme"))
      | _ =>
          Verdict.mkUndet (.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme"))
    else
      match s.contentUnfairContraryToGoodFaith with
      | .yes => Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void"
      | .no  => Verdict.mkSat
      | .unknown =>
          if r.gikContentControlOpenTexture then
            Verdict.mkUndet (.openTexture (.custom "tbk25_tkhk5_durustluk_dengesizlik"))
          else
            Verdict.mkSat
  let evalTbkM25Unfair : Verdict :=
    match s.contentUnfairContraryToGoodFaith with
    | .yes => Verdict.mkViol "tbk6098_m25_gik_content_control_void"
    | .no  => Verdict.mkSat
    | .unknown =>
        if r.gikContentControlOpenTexture then
          Verdict.mkUndet (.openTexture (.custom "tbk25_tkhk5_durustluk_dengesizlik"))
        else
          Verdict.mkSat
  if role == .consumer && r.consumer6502LexSpecialis then
    if s.isCorePerformanceOrPriceTerm && s.assessmentTargetsCorePriceBalance then
      match evalConsumerInterpretationM5_4 r role s with
      | .ordinaryInterpretation => Verdict.mkSat
      | .consumerFavorableContraProferentemM5_4 => evalConsumerUnfair
      | .interpretationUndeterminedM5_4 =>
          match s.contentUnfairContraryToGoodFaith with
          | .no =>
              if s.formationCircumstancesAndLinkedContractsAssessed then
                Verdict.mkSat
              else
                Verdict.mkUndet (.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme"))
          | _ =>
              if s.formationCircumstancesAndLinkedContractsAssessed then
                Verdict.mkUndet (.openTexture (.custom "tkhk6502_m5_4_7_acik_anlasilir_dil"))
              else
                Verdict.mkUndet
                  (.openTexture (.custom "tkhk6502_m5_4_7_acik_anlasilir_dil"))
                  [.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme")]
    else
      evalConsumerUnfair
  else
    evalTbkM25Unfair

/-- Katman 2 birlesik standart sart / tuketici haksiz sarti degerlendiricisi:
    - GIK yolunda (`gikTrack`) icerik denetimi yalniz TBK m. 21 yururluk denetimi `.sat`
      verdiginde calisir; m. 21 ihlali ("yazilmamis sayilma") halinde sozlesmeye hic girmemis
      hukum icin ayrica TBK m. 25 / 6502 m. 5 kesin hukumsuzluk kodu uretilmez.
    - Tekil sozlesme tuketici yolunda (`consumerNonGikM5Track`) 6502 m. 5 icerik denetimi
      dogrudan calisir. -/
def evalStandardTermTier2 (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : Verdict :=
  if s.grantsUnilateralChangeAgainstCounterparty && classifyTier2Regime r role s == .gikTrack then
    -- TBK m. 24: kayit yazilmamis sayilir
    Verdict.mkViol "tbk6098_m24_unilateral_change_not_written"
  else
  match classifyTier2Regime r role s with
  | .notSubject => Verdict.mkSat
  | .gikTrack =>
      let vInc := evalGikIncorporationM21 r role s
      match vInc.status with
      | .sat => evalGikContentControl r role s
      | _    => vInc
  | .consumerNonGikM5Track =>
      evalGikContentControl r role s
  | .negotiationUnknown =>
      Verdict.mkUndet (.missingFact "tbk6098_m20_tkhk5_individual_negotiation_unknown")

/-- TBK m. 23: genel islem kosulu acik ve anlasilir degilse veya birden cok anlama geliyorsa
    duzenleyen aleyhine, karsi taraf lehine yorumlanir (tacirler dahil). -/
def evalGikInterpretationM23 (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) : Bool :=
  classifyTier2Regime r role s == .gikTrack &&
    (s.termTextAmbiguous || s.draftedClearlyAndUnderstandably == .no)

/-- Katman 1 (TBK m. 27/1 & m. 115) ve Katman 2 (TBK m. 20-25 & 6502 m. 5) birlesik
    sozlesme hukmu gecerlilik degerlendiricisi. -/
def evalContractClause (r : ContractReading) (c : ContractClauseCase) : Verdict :=
  Verdict.andAll [
    evalMandatoryNullityM27_1 c.nullityM27,
    evalNonLiabilityM115 r c.nonLiabilityM115,
    evalStandardTermTier2 r c.counterpartyRole c.standardTerm
  ]

/-- Katman 1 + Katman 2 birlesik degerlendirme ve 6502 TKHK m. 5/4 yorum kurali ciktisi. -/
structure ContractClauseAssessment where
  verdict                : Verdict
  consumerInterpretation : ConsumerInterpretationRule
  /-- TBK m. 23 duzenleyen aleyhine yorum kurali devrede mi? -/
  contraProferentemM23   : Bool := false
  deriving DecidableEq

/-- Katman 1 (TBK m. 27/1 & m. 115), Katman 2 (TBK m. 20-25 & 6502 m. 5) ve 6502 m. 5/4
    yorum kuralini birlikte donduren birlesik degerlendirici. -/
def evalContractClauseAssessment (r : ContractReading) (c : ContractClauseCase) :
    ContractClauseAssessment :=
  { verdict := evalContractClause r c
    consumerInterpretation := evalConsumerInterpretationM5_4 r c.counterpartyRole c.standardTerm
    contraProferentemM23 := evalGikInterpretationM23 r c.counterpartyRole c.standardTerm }

/-! ### 5. Kismi hukumsuzluk rejimi (TBK m. 22, TBK m. 25 doktrini, 6502 m. 5/2 vs. TBK m. 27/2) -/

/-- Gecersiz veya yazilmamis sayilan hukmun dayandigi kanuni rejim. -/
inductive ClauseInvaliditySource where
  /-- Genel kesin hukumsuzluk (TBK m. 27/1, m. 115) -> kalan sozlesme TBK m. 27/2'ye tabidir. -/
  | generalNullityM27
  /-- GIK yururluk denetimi (TBK m. 21 yazilmamis sayilma) -> TBK m. 22 dogrudan uygulanir. -/
  | gikNotWrittenM21
  /-- GIK icerik denetimi (TBK m. 25 kesin hukumsuzluk): TBK m. 22 lafzen yalniz m. 21
      yazilmamis sayilma halini anar; m. 25 yaptirimi kesin hukumsuzluktur ve kalan sozlesmenin
      akibeti doktrinde TBK m. 22 kiyasi ile TBK m. 27/2 arasinda acikca parametrelenir. -/
  | gikContentInvalidityM25
  /-- Tuketici haksiz sarti kesin hukumsuzlugu (6502 TKHK m. 5/2) -> duzenleyen itirazi yasak. -/
  | consumerUnfairTermM5_2
  deriving DecidableEq, Repr

/-- TBK m. 25 kesin hukumsuzlugu sonrasinda kalan sozlesmenin akibetine iliskin doktrin secimi. -/
inductive M25SurvivalDoctrine where
  /-- Baskin koruyucu doktrin: TBK m. 22 kiyasen uygulanir, kalan sozlesme her halde ayakta kalir. -/
  | analogyToM22
  /-- Metinsel genel hukum gorusu: TBK m. 22 yalniz m. 21'e ozgudur, m. 25 icin TBK m. 27/2 uygulanir. -/
  | fallbackToM27_2
  deriving DecidableEq, Repr

/-- Kalan sozlesmenin gecerliligi icin kismi hukumsuzluk girdisi. -/
structure PartialInvalidityInput where
  source                          : ClauseInvaliditySource
  /-- TBK m. 27/2: hukumsuz kisimlar olmaksizin sozlesmenin yapilmayacagi acikca anlasiliyor mu? -/
  wouldNotConcludeWithoutVoidPart : TriBool
  /-- TBK m. 22 / 6502 m. 5/2: duzenleyen bu kosullar olmasaydi sozlesmeyi yapmayacagini
      ileri suruyor mu? (m. 22 ve m. 5/2 bu itirazi kesin olarak reddeder.) -/
  drafterClaimsWouldNotConclude   : TriBool
  /-- Yalniz `gikContentInvalidityM25` icin: TBK m. 22 kiyasi mi, TBK m. 27/2 mi uygulanir? -/
  m25SurvivalDoctrine             : M25SurvivalDoctrine := .analogyToM22
  deriving DecidableEq, Repr

/-- Kalan sozlesmenin akibeti:
    - `.sat`: kalan sozlesme gecerliligini korur.
    - `.viol`: sozlesmenin tamami kesin olarak hukumsuz olur (`tbk6098_m27_2_entire_contract_void`).
    - `.undet`: varsayilan iradenin acikca anlasilip anlasilmadigi belirsiz. -/
def evalRemainderContractValidity (inp : PartialInvalidityInput) : Verdict :=
  let evalM27_2 : Verdict :=
    match inp.wouldNotConcludeWithoutVoidPart with
    | .no      => Verdict.mkSat
    | .yes     => Verdict.mkViol "tbk6098_m27_2_entire_contract_void"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk27_2_varsayilan_irade_acikca_anlasilma"))
  match inp.source with
  | .gikNotWrittenM21       => Verdict.mkSat
  | .consumerUnfairTermM5_2 => Verdict.mkSat
  | .gikContentInvalidityM25 =>
      match inp.m25SurvivalDoctrine with
      | .analogyToM22    => Verdict.mkSat
      | .fallbackToM27_2 => evalM27_2
  | .generalNullityM27 => evalM27_2

/-! ### 6. Katman 3: Asiri ifa guclugu (TBK m. 138) ve somut takvimli asiri yararlanma (TBK m. 28) -/

/-- TBK m. 138/1 dorduncu kosul: borclunun ifa ve ihtirazi kayit durumu. -/
inductive HardshipPerformanceState where
  | notYetPerformed
  | performedWithReservation
  | performedWithoutReservation
  | unknown
  deriving DecidableEq, Repr

/-- TBK m. 138 asiri ifa guclugu girdisi (4 kumulatif kosul + m. 138/1-2 yan ozellikler). -/
structure HardshipInputM138 where
  /-- Kosul 1: sozlesme yapilirken ongorulmeyen ve ongorulmesi de beklenmeyen olaganustu durum. -/
  unforeseeableExtraordinaryEvent       : TriBool
  /-- Kosul 2: borcludan kaynaklanmayan bir sebeple ortaya cikma. -/
  notCausedByDebtor                     : TriBool
  /-- Kosul 3: mevcut olgulari ifayi durustluk kurallarina aykiri dusurecek derecede degistirme. -/
  excessivelyOnerousContraryToGoodFaith : TriBool
  /-- Kosul 4: borcun henuz ifa edilmemis veya haklar sakli tutularak ifa edilmis olmasi. -/
  performanceState                      : HardshipPerformanceState
  /-- TBK m. 138/2: yabanci para borclari da m. 138 kapsamindadir. -/
  isForeignCurrencyDebt                 : Bool := false
  /-- TBK m. 138/1 son cumle: surekli edimli sozlesmede donme yerine fesih hakki kullanilir. -/
  isContinuousPerformance               : Bool := false
  deriving DecidableEq, Repr

/-- TBK m. 138/1: uyarlama mumkun olmadiginda kullanilacak ikincil hak. -/
inductive HardshipFallbackRemedy where
  | rescissionDonme
  | terminationFesih
  deriving DecidableEq, Repr

/-- Surekli edimli sozlesmelerde kural olarak donme yerine fesih hakki kullanilir (TBK m. 138/1). -/
def hardshipFallbackRemedy (inp : HardshipInputM138) : HardshipFallbackRemedy :=
  if inp.isContinuousPerformance then .terminationFesih else .rescissionDonme

/-- TBK m. 138 asiri ifa guclugu uyarlama degerlendiricisi:
    - Ihtirazi kayitsiz ifa veya borclunun kendi sebebi -> kesin `.viol`.
    - Ongorulemezlik veya durustluk olcutu `.unknown` -> acik doku `.undet`. -/
def evalHardshipM138 (inp : HardshipInputM138) : Verdict :=
  let vProng4 : Verdict :=
    match inp.performanceState with
    | .notYetPerformed          => Verdict.mkSat
    | .performedWithReservation => Verdict.mkSat
    | .performedWithoutReservation =>
        Verdict.mkViol "tbk6098_m138_performed_without_reservation"
    | .unknown =>
        Verdict.mkUndet (.missingFact "tbk6098_m138_performance_reservation_unknown")
  let vProng2 : Verdict :=
    match inp.notCausedByDebtor with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tbk6098_m138_caused_by_debtor"
    | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m138_debtor_causation_unknown")
  let vProng1 : Verdict :=
    match inp.unforeseeableExtraordinaryEvent with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tbk6098_m138_foreseeable_or_ordinary"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk138_ongorulemez_olaganustu_durum"))
  let vProng3 : Verdict :=
    match inp.excessivelyOnerousContraryToGoodFaith with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "tbk6098_m138_not_contrary_to_good_faith"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk138_durustluk_asiri_ifa_guclugu"))
  Verdict.andAll [vProng4, vProng2, vProng1, vProng3]

/-- TBK m. 92/1-3 uyarinca `yrs` takvim yili ekleme
    (son ayda karsilik gelen gun yoksa ayin son gunu: 29 Subat -> artik olmayan yilda 28 Subat). -/
def addCalendarYears (d : SimpleDate) (yrs : Nat) : SimpleDate :=
  let ny := d.year + yrs
  let md := daysInMonth ny d.month
  ⟨ny, d.month, Nat.min d.day md⟩

/-- TBK m. 28/1-2 yararlanma sebebi:
    - `thoughtlessnessOrInexperience`: 1 yillik hak dusurucu sure ogrenme tarihinden baslar.
    - `distress`: 1 yillik hak dusurucu sure zor durumun ortadan kalktigi tarihten baslar. -/
inductive ExploitationCause where
  | thoughtlessnessOrInexperience
  | distress
  deriving DecidableEq, Repr

/-- TBK m. 28 asiri yararlanma (gabin) girdisi:
    kesin hukumsuzluk (m. 27) degil, somut takvim tarihleriyle (`SimpleDate` + `addCalendarYears`)
    hesaplanan 1 yillik (sebepe bagli) ve her halde sozlesme kurulusundan 5 yillik hak dusurucu
    sureye tabi secimlik iptal / oransizligin giderilmesi hakki. -/
structure ExcessiveExploitationInputM28 where
  /-- m. 28/1: karsilikli edimler arasinda acik oransizlik. -/
  obviousDisproportion                           : TriBool
  /-- m. 28/1: zor durum, dusuncesizlik veya deneyimsizlikten yararlanma unsuru. -/
  exploitedDistressThoughtlessnessOrInexperience : TriBool
  /-- m. 28/2: 1 yillik surenin baslangic tetikleyicisini belirleyen yararlanma sebebi. -/
  cause                                          : ExploitationCause
  /-- m. 28/2: sozlesmenin kuruldugu tarih (her halde 5 yillik ust sinir baslangici). -/
  contractFormationDate                          : SimpleDate
  /-- m. 28/2: dusuncesizlik veya deneyimsizligin ogrenildigi tarih (`thoughtlessnessOrInexperience`). -/
  learningDate                                   : Option SimpleDate := none
  /-- m. 28/2: zor durumun ortadan kalktigi tarih (`distress`). -/
  distressEndedDate                              : Option SimpleDate := none
  /-- m. 28/2: hakkin kullanildigi (bildirim/talep) tarih. -/
  claimDate                                      : SimpleDate
  deriving DecidableEq, Repr

/-- TBK m. 28/2 uyarinca 1 yillik surenin baslangic tarihini yararlanma sebebine gore secer. -/
def m28OneYearTriggerDate (inp : ExcessiveExploitationInputM28) : Option SimpleDate :=
  match inp.cause with
  | .thoughtlessnessOrInexperience => inp.learningDate
  | .distress                      => inp.distressEndedDate

/-- TBK m. 28/2 + TBK m. 93 (tatil uzamasi) uyarinca 1 yillik hak dusurucu surenin son gunu.
    Cumartesi burada da tatil sayilir; TBK m. 93 "kanunlarda tatil olarak kabul edilen gun"
    dedigi ve 2429 m. 3/A hafta tatilini Pazar olarak belirledigi icin Cumartesinin
    tasimadigi okuma mumkundur ve ayrica degerlendirilmelidir. -/
def m28OneYearDeadline (inp : ExcessiveExploitationInputM28) : Option SimpleDate :=
  (m28OneYearTriggerDate inp).map (fun d => nextBusinessDay (addCalendarYears d 1))

/-- TBK m. 28/2 + TBK m. 93 (tatil uzamasi) uyarinca her halde 5 yillik hak dusurucu surenin son gunu. -/
def m28FiveYearDeadline (inp : ExcessiveExploitationInputM28) : SimpleDate :=
  nextBusinessDay (addCalendarYears inp.contractFormationDate 5)

/-- TBK m. 28/2 + TBK m. 93 tekil sure siniri degerlendiricisi:
    - `claimDate ≤ nextBusinessDay rawDeadline` ise sure kesinlikle korunmustur (`.sat`).
    - Asildiginda, dini tatil takvimi 2020-2035 kapsamindaysa (`verified2020_2035`) hak dusumu
      kesin `.viol` olur; kapsam disindaysa (`outOfReligiousCalendarRange`, orn. 2019 veya 2036+)
      bilinmeyen dini bayram uzamasini yok sayarak sahte `.viol` uretmez, `.undet` doner. -/
def evalM28DeadlineBound (claimDate rawDeadline : SimpleDate) (expiredCode : String) : Verdict :=
  if dateLe claimDate (nextBusinessDay rawDeadline) then
    Verdict.mkSat
  else if dateLe claimDate (latestReadingBusinessDay rawDeadline) then
    Verdict.mkHalfDayEveUndet
  else if nextBusinessDayCalendarStatus rawDeadline == .verified2020_2035 then
    Verdict.mkViol expiredCode
  else
    Verdict.mkUndet (.missingFact "tbk6098_m28_2_religious_holiday_calendar_out_of_coverage")

/-- TBK m. 28 asiri yararlanma istemi degerlendiricisi:
    - Takvim gecerliligi (`isValidSimpleDate`) ve kronolojik sira
      (`contractFormationDate ≤ trigger ≤ claimDate`) denetlenir; gecersiz veya celiskili
      tarihlerde sahte `.sat` veya sahte hak dusumu `.viol` uretilmez.
    - 1 yillik ve 5 yillik hak dusurucu surelerde TBK m. 93 uyarinca son gun tatil/hafta
      sonuna rastlarsa takip eden ilk is gunune uzar (`nextBusinessDay`); 2020-2035 dini
      tatil takvimi kapsami disindaki sinir asimlarinda sahte `.viol` yerine `.undet` doner. -/
def evalExcessiveExploitationM28 (inp : ExcessiveExploitationInputM28) : Verdict :=
  if !(isValidSimpleDate inp.contractFormationDate && isValidSimpleDate inp.claimDate) then
    Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_calendar_date")
  else if !dateLe inp.contractFormationDate inp.claimDate then
    Verdict.mkUndet (.missingFact "tbk6098_m28_2_claim_before_contract_formation")
  else if !dateLe ⟨2012, 7, 1⟩ inp.contractFormationDate then
    -- 6101 s.K. m. 1: 01.07.2012 oncesi sozlesme eski kanuna tabidir
    Verdict.mkUndet (.missingFact "tbk6101_pre_2012_old_law")
  else
    let v1y : Verdict :=
      match m28OneYearTriggerDate inp with
      | none =>
          Verdict.mkUndet (.missingFact "tbk6098_m28_2_one_year_trigger_date_unknown")
      | some trigger =>
          if !isValidSimpleDate trigger then
            Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_trigger_date")
          else if !(dateLe inp.contractFormationDate trigger && dateLe trigger inp.claimDate) then
            Verdict.mkUndet (.missingFact "tbk6098_m28_2_inconsistent_trigger_chronology")
          else
            evalM28DeadlineBound inp.claimDate (addCalendarYears trigger 1)
              "tbk6098_m28_2_one_year_forfeiture_expired"
    let v5y : Verdict :=
      evalM28DeadlineBound inp.claimDate (addCalendarYears inp.contractFormationDate 5)
        "tbk6098_m28_2_five_year_forfeiture_expired"
    let vDisp : Verdict :=
      match inp.obviousDisproportion with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "tbk6098_m28_1_no_obvious_disproportion"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk28_acik_oransizlik"))
    let vExpl : Verdict :=
      match inp.exploitedDistressThoughtlessnessOrInexperience with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "tbk6098_m28_1_no_exploitation"
      | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk28_yararlanma_unsuru"))
    Verdict.andAll [v1y, v5y, vDisp, vExpl]

/-- TBK m. 23-24 ve 6101 gecis taniklari. -/
theorem tbk_gik_m23_m24_and_transition_witnesses :
    (evalStandardTermTier2 r_mainstream .merchant
      { preparedForMultipleContracts := true, individuallyNegotiated := .no,
        grantsUnilateralChangeAgainstCounterparty := true }).status = .viol ∧
    evalGikInterpretationM23 r_mainstream .merchant
      { preparedForMultipleContracts := true, individuallyNegotiated := .no, termTextAmbiguous := true } = true ∧
    (evalExcessiveExploitationM28
      { contractFormationDate := ⟨2011, 3, 1⟩, claimDate := ⟨2011, 9, 1⟩, cause := .distress,
        distressEndedDate := some ⟨2011, 6, 1⟩, obviousDisproportion := .yes,
        exploitedDistressThoughtlessnessOrInexperience := .yes }).status = .undet := by
  decide

/-! ### 7. Referans tanik vakalari (duyarlilik ve negatif kontrol ikizleri icin) -/

/-- NC24 ikizi: tacirler arasinda munferiden muzakere edilmis onceden agir kusur sorumsuzluk kaydi. -/
def witnessMerchantGrossNegligenceWaiver : ContractClauseCase :=
  { counterpartyRole := .merchant
    nonLiabilityM115 :=
      { isPriorAgreement := true
        faultScope := .grossNegligence }
    standardTerm :=
      { preparedForMultipleContracts := false
        individuallyNegotiated := .yes } }

/-- NC25 ikizi: tacirler arasinda matbu muzakere kaydi icerse, icerigi ogrenme imkani
    saglanmis ve karsi tarafca kabul edilmis olsa dahi sozlesme yapilirken acikca
    bildirilmemis (olagan sektor teamulu olmayan) aleyhe standart sart (TBK m. 20/3 + m. 21/1).
    Yalniz `explicitlyDisclosedAtFormation` alani `.yes` yapildiginda m. 21/1 asamasini gecer. -/
def witnessUnnotifiedAdverseGik : ContractClauseCase :=
  { counterpartyRole := .merchant
    standardTerm :=
      { preparedForMultipleContracts := true
        individuallyNegotiated := .no
        hasBoilerplateNegotiationRecital := true
        isRoutineCommercialStandardTerm := false
        adverseToCounterparty := .yes
        explicitlyDisclosedAtFormation := .no
        opportunityToLearnContent := .yes
        counterpartyAccepted := .yes
        foreignToContractNatureAndWork := .no
        contentUnfairContraryToGoodFaith := .no } }

/-- Duyarlilik tanigi 1 (`merchantStrictIncorporationM21`): tacirler arasinda icerigi ogrenme
    imkani saglanmis ve kabul edilmis, icerigi hakkaniyete uygun fakat acikca bildirilmemis
    olagan ticari standart sart (TBK m. 21/1 siki okuma vs. TTK m. 18/2 basiretli tacir). -/
def witnessMerchantRoutineCommercialGik : ContractClauseCase :=
  { counterpartyRole := .merchant
    standardTerm :=
      { preparedForMultipleContracts := true
        individuallyNegotiated := .no
        isRoutineCommercialStandardTerm := true
        adverseToCounterparty := .yes
        explicitlyDisclosedAtFormation := .no
        opportunityToLearnContent := .yes
        counterpartyAccepted := .yes
        foreignToContractNatureAndWork := .no
        contentUnfairContraryToGoodFaith := .no } }

/-- Duyarlilik tanigi 2 (`consumer6502LexSpecialis`): tuketici sozlesmesinde munferit muzakere
    durumu belirsiz (`.unknown`), yururluk asamasini gecmis fakat icerigi haksiz standart sart
    (6502 m. 5/3 ispat yuku). -/
def witnessConsumerBurdenOfProof : ContractClauseCase :=
  { counterpartyRole := .consumer
    standardTerm :=
      { preparedForMultipleContracts := true
        individuallyNegotiated := .unknown
        adverseToCounterparty := .yes
        explicitlyDisclosedAtFormation := .yes
        opportunityToLearnContent := .yes
        counterpartyAccepted := .yes
        foreignToContractNatureAndWork := .no
        contentUnfairContraryToGoodFaith := .yes } }

/-- 6502 TKHK m. 5/1 tekil sozlesme tanigi: yalniz tek bir tuketici sozlesmesi icin hazirlanmis
    (`preparedForMultipleContracts = false`), munferiden muzakere edilmemis haksiz sart. -/
def witnessConsumerSingleContractUnfair : ContractClauseCase :=
  { counterpartyRole := .consumer
    standardTerm :=
      { preparedForMultipleContracts := false
        individuallyNegotiated := .no
        contentUnfairContraryToGoodFaith := .yes } }

/-- Duyarlilik tanigi 3 (`serviceContractM115_2Strict`): hizmet sozlesmesinde iscinin hafif
    kusurundan sorumsuzluguna iliskin onceden yapilan anlasma (TBK m. 115/2 lafzi vs. amacsal). -/
def witnessEmployeeSlightNegligenceWaiver : ContractClauseCase :=
  { counterpartyRole := .nonMerchantCivil
    nonLiabilityM115 :=
      { isPriorAgreement := true
        faultScope := .slightNegligence
        isServiceContractDebt := true
        debtorIsEmployerInServiceContract := false
        isLicensedSpecialistService := false } }

/-- Duyarlilik tanigi 4 (`gikContentControlOpenTexture`): m. 21'e uygun eklenmis fakat
    durustluk / dengesizlik takdiri `.unknown` olan standart sart. -/
def witnessGikOpenTexture : ContractClauseCase :=
  { counterpartyRole := .merchant
    standardTerm :=
      { preparedForMultipleContracts := true
        individuallyNegotiated := .no
        adverseToCounterparty := .yes
        explicitlyDisclosedAtFormation := .yes
        opportunityToLearnContent := .yes
        counterpartyAccepted := .yes
        foreignToContractNatureAndWork := .no
        contentUnfairContraryToGoodFaith := .unknown } }

/-! ### 8. Ozel yardimci kanit lemalari (Verdict.and uzerinde catismasizlik ve yayilim) -/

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

private theorem and_ne_sat_right {a b : Verdict}
    (hb : b.status ≠ .sat) :
    (Verdict.and a b).status ≠ .sat := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem evalMandatoryNullityM27_1_ne_conf (inp : MandatoryNullityInput) :
    (evalMandatoryNullityM27_1 inp).status ≠ .conf := by
  unfold evalMandatoryNullityM27_1
  cases inp.contraryToMandatoryLaw <;> cases inp.contraryToMorality <;>
    cases inp.contraryToPublicOrder <;> cases inp.contraryToPersonalRights <;>
    cases inp.subjectMatterImpossible <;> decide

private theorem evalNonLiabilityM115_ne_conf (r : ContractReading) (inp : NonLiabilityClauseInput) :
    (evalNonLiabilityM115 r inp).status ≠ .conf := by
  unfold evalNonLiabilityM115
  cases inp.isPriorAgreement <;> cases inp.faultScope <;>
    cases inp.isServiceContractDebt <;> cases inp.debtorIsEmployerInServiceContract <;>
    cases r.serviceContractM115_2Strict <;> cases inp.isLicensedSpecialistService <;> decide

private theorem evalGikIncorporationM21_ne_conf (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) :
    (evalGikIncorporationM21 r role s).status ≠ .conf := by
  unfold evalGikIncorporationM21
  have hSurp :
      (match s.foreignToContractNatureAndWork with
       | .yes     => Verdict.mkViol "tbk6098_m21_2_surprise_term_not_written"
       | .no      => Verdict.mkSat
       | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk21_2_sasirtici_kosul_nitelik"))).status ≠ .conf := by
    cases s.foreignToContractNatureAndWork <;> decide
  have hAdv :
      (match s.adverseToCounterparty with
       | .no => Verdict.mkSat
       | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_adverse_interest_unknown")
       | .yes =>
           let vInfo : Verdict :=
             if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                 s.isRoutineCommercialStandardTerm then
               Verdict.mkSat
             else
               match s.explicitlyDisclosedAtFormation with
               | .yes     => Verdict.mkSat
               | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")
           let vOpp : Verdict :=
             match s.opportunityToLearnContent with
             | .yes     => Verdict.mkSat
             | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
             | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")
           let vAcc : Verdict :=
             match s.counterpartyAccepted with
             | .yes     => Verdict.mkSat
             | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
             | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")
           Verdict.andAll [vInfo, vOpp, vAcc]).status ≠ .conf := by
    cases s.adverseToCounterparty
    · simp only [Verdict.andAll, List.foldl]
      have hInfo :
          (if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
              s.isRoutineCommercialStandardTerm then
            Verdict.mkSat
          else
            match s.explicitlyDisclosedAtFormation with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
            | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")).status ≠ .conf := by
        split
        · simp [Verdict.mkSat]
        · cases s.explicitlyDisclosedAtFormation <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      have hOpp :
          (match s.opportunityToLearnContent with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).status ≠ .conf := by
        cases s.opportunityToLearnContent <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      have hAcc :
          (match s.counterpartyAccepted with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).status ≠ .conf := by
        cases s.counterpartyAccepted <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      exact and_status_ne_conf (and_status_ne_conf hInfo hOpp) hAcc
    · simp [Verdict.mkSat]
    · simp [Verdict.mkUndet]
  exact and_status_ne_conf hSurp hAdv

private theorem evalGikContentControl_ne_conf (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) :
    (evalGikContentControl r role s).status ≠ .conf := by
  unfold evalGikContentControl
  dsimp only
  split
  · split
    · cases evalConsumerInterpretationM5_4 r role s
      · simp [Verdict.mkSat]
      · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          cases s.contentUnfairContraryToGoodFaith <;>
          cases r.gikContentControlOpenTexture <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases s.contentUnfairContraryToGoodFaith <;>
          cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          simp [Verdict.mkSat, Verdict.mkUndet]
    · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
        cases s.contentUnfairContraryToGoodFaith <;>
        cases r.gikContentControlOpenTexture <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases s.contentUnfairContraryToGoodFaith <;>
      cases r.gikContentControlOpenTexture <;>
      simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalStandardTermTier2_ne_conf (r : ContractReading) (role : CounterpartyRole)
    (s : StandardTermInput) :
    (evalStandardTermTier2 r role s).status ≠ .conf := by
  unfold evalStandardTermTier2
  split
  · simp [Verdict.mkViol]
  cases classifyTier2Regime r role s
  · simp [Verdict.mkSat]
  · dsimp only
    have hinc := evalGikIncorporationM21_ne_conf r role s
    cases hst : (evalGikIncorporationM21 r role s).status
    · exact evalGikContentControl_ne_conf r role s
    · simp [hst]
    · simp [hst]
    · exact absurd hst hinc
  · exact evalGikContentControl_ne_conf r role s
  · simp [Verdict.mkUndet]

/-! ### 9. Evrensel teoremler ve okuma-uzayi degismezleri -/

/-- Okuma uzayi eksiksizdir: her `ContractReading` degeri `allContractReadings` icindedir
    ve toplam 16 okuma bulunur. -/
theorem contract_reading_space_complete (r : ContractReading) :
    r ∈ allContractReadings ∧ allContractReadings.length = 16 := by
  rcases r with ⟨m, c, s, o⟩
  cases m <;> cases c <;> cases s <;> cases o <;> decide

/-- Sozlesme hukmu degerlendiricisi hicbir girdide ve okumada `.conf` uretmez. -/
theorem evalContractClause_never_conf (r : ContractReading) (c : ContractClauseCase) :
    (evalContractClause r c).status ≠ .conf := by
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_status_ne_conf
    (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
      (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
    (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)

/-- TBK m. 138 degerlendiricisi hicbir girdide `.conf` uretmez. -/
theorem evalHardshipM138_never_conf (inp : HardshipInputM138) :
    (evalHardshipM138 inp).status ≠ .conf := by
  unfold evalHardshipM138
  cases inp.performanceState <;> cases inp.notCausedByDebtor <;>
    cases inp.unforeseeableExtraordinaryEvent <;>
    cases inp.excessivelyOnerousContraryToGoodFaith <;> decide

private theorem evalM28DeadlineBound_ne_conf (claimDate rawDeadline : SimpleDate) (code : String) :
    (evalM28DeadlineBound claimDate rawDeadline code).status ≠ .conf := by
  unfold evalM28DeadlineBound
  repeat' split
  all_goals simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, Verdict.mkHalfDayEveUndet]

/-- TBK m. 28 degerlendiricisi hicbir girdide `.conf` uretmez. -/
theorem evalExcessiveExploitationM28_never_conf (inp : ExcessiveExploitationInputM28) :
    (evalExcessiveExploitationM28 inp).status ≠ .conf := by
  unfold evalExcessiveExploitationM28
  split
  · simp [Verdict.mkUndet]
  · split
    · simp [Verdict.mkUndet]
    split
    · simp [Verdict.mkUndet]
    · have h1 :
          (match m28OneYearTriggerDate inp with
           | none => Verdict.mkUndet (.missingFact "tbk6098_m28_2_one_year_trigger_date_unknown")
           | some trigger =>
               if !isValidSimpleDate trigger then
                 Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_trigger_date")
               else if !(dateLe inp.contractFormationDate trigger && dateLe trigger inp.claimDate) then
                 Verdict.mkUndet (.missingFact "tbk6098_m28_2_inconsistent_trigger_chronology")
               else
                 evalM28DeadlineBound inp.claimDate (addCalendarYears trigger 1)
                   "tbk6098_m28_2_one_year_forfeiture_expired").status ≠ .conf := by
        cases m28OneYearTriggerDate inp
        · simp [Verdict.mkUndet]
        · dsimp only
          split
          · simp [Verdict.mkUndet]
          · split
            · simp [Verdict.mkUndet]
            · exact evalM28DeadlineBound_ne_conf _ _ _
      have h5 :
          (evalM28DeadlineBound inp.claimDate (addCalendarYears inp.contractFormationDate 5)
            "tbk6098_m28_2_five_year_forfeiture_expired").status ≠ .conf :=
        evalM28DeadlineBound_ne_conf _ _ _
      have hd :
          (match inp.obviousDisproportion with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m28_1_no_obvious_disproportion"
           | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk28_acik_oransizlik"))).status ≠ .conf := by
        cases inp.obviousDisproportion <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      have he :
          (match inp.exploitedDistressThoughtlessnessOrInexperience with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m28_1_no_exploitation"
           | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk28_yararlanma_unsuru"))).status ≠ .conf := by
        cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      simp only [Verdict.andAll, List.foldl]
      exact and_status_ne_conf (and_status_ne_conf (and_status_ne_conf h1 h5) hd) he

/-! #### Katman 1 teoremleri: TBK m. 27/1 & TBK m. 115 -/

/-- TBK m. 27/1: kanunun emredici hukmune aykiri sozlesme her okumada ve her taraf sifatinda
    kesin olarak hukumsuzdur (`.viol`). -/
theorem tbk_m27_1_mandatory_law_always_viol (r : ContractReading) (c : ContractClauseCase)
    (h : c.nullityM27.contraryToMandatoryLaw = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m27_1_absolute_nullity" ∈ (evalContractClause r c).violations := by
  have hm27 : (evalMandatoryNullityM27_1 c.nullityM27).status = .viol ∧
      "tbk6098_m27_1_absolute_nullity" ∈ (evalMandatoryNullityM27_1 c.nullityM27).violations := by
    unfold evalMandatoryNullityM27_1
    rw [h]
    cases c.nullityM27.contraryToMorality <;> cases c.nullityM27.contraryToPublicOrder <;>
      cases c.nullityM27.contraryToPersonalRights <;>
      cases c.nullityM27.subjectMatterImpossible <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_left hm27.1 (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm27.2]

/-- TBK m. 27/1: konusu imkansiz olan sozlesme her okumada kesin olarak hukumsuzdur. -/
theorem tbk_m27_1_impossible_subject_always_viol (r : ContractReading) (c : ContractClauseCase)
    (h : c.nullityM27.subjectMatterImpossible = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m27_1_absolute_nullity" ∈ (evalContractClause r c).violations := by
  have hm27 : (evalMandatoryNullityM27_1 c.nullityM27).status = .viol ∧
      "tbk6098_m27_1_absolute_nullity" ∈ (evalMandatoryNullityM27_1 c.nullityM27).violations := by
    unfold evalMandatoryNullityM27_1
    rw [h]
    cases c.nullityM27.contraryToMandatoryLaw <;> cases c.nullityM27.contraryToMorality <;>
      cases c.nullityM27.contraryToPublicOrder <;>
      cases c.nullityM27.contraryToPersonalRights <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_left hm27.1 (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm27.2]

/-- TBK m. 27/1: ahlaka, kamu duzenine veya kisilik haklarina aykiri sozlesme her okumada `.viol` olur. -/
theorem tbk_m27_1_morality_public_order_or_personality_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (h : c.nullityM27.contraryToMorality = .yes ∨
         c.nullityM27.contraryToPublicOrder = .yes ∨
         c.nullityM27.contraryToPersonalRights = .yes) :
    (evalContractClause r c).status = .viol := by
  have hm27 : (evalMandatoryNullityM27_1 c.nullityM27).status = .viol := by
    unfold evalMandatoryNullityM27_1
    rcases h with hm | hp | hr
    · rw [hm]
      cases c.nullityM27.contraryToMandatoryLaw <;> cases c.nullityM27.contraryToPublicOrder <;>
        cases c.nullityM27.contraryToPersonalRights <;>
        cases c.nullityM27.subjectMatterImpossible <;> decide
    · rw [hp]
      cases c.nullityM27.contraryToMandatoryLaw <;> cases c.nullityM27.contraryToMorality <;>
        cases c.nullityM27.contraryToPersonalRights <;>
        cases c.nullityM27.subjectMatterImpossible <;> decide
    · rw [hr]
      cases c.nullityM27.contraryToMandatoryLaw <;> cases c.nullityM27.contraryToMorality <;>
        cases c.nullityM27.contraryToPublicOrder <;>
        cases c.nullityM27.subjectMatterImpossible <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_viol_left
    (and_viol_left hm27 (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
    (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)

/-- TBK m. 27/1 acik doku korunumu: diger kesin hukumsuzluk nedenleri olumsuzken ahlak veya kamu
    duzeni degerlendirmesi `.unknown` ise sonuc `.undet` kalir ve acik doku gerekcesini tasir. -/
theorem tbk_m27_1_unknown_morality_or_public_order_stays_undet (inp : MandatoryNullityInput)
    (hMand : inp.contraryToMandatoryLaw = .no)
    (hImp : inp.subjectMatterImpossible = .no)
    (hPers : inp.contraryToPersonalRights ≠ .yes)
    (hUnk : (inp.contraryToMorality = .unknown ∧ inp.contraryToPublicOrder ≠ .yes) ∨
            (inp.contraryToPublicOrder = .unknown ∧ inp.contraryToMorality ≠ .yes)) :
    (evalMandatoryNullityM27_1 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk27_1_ahlak_kamu_duzeni_kisilik") ∈
      (evalMandatoryNullityM27_1 inp).uncertain := by
  unfold evalMandatoryNullityM27_1
  rw [hMand, hImp]
  rcases hUnk with ⟨hm, hp⟩ | ⟨hp, hm⟩
  · rw [hm]
    cases hp' : inp.contraryToPublicOrder <;> cases hr' : inp.contraryToPersonalRights <;>
      simp_all <;> decide
  · rw [hp]
    cases hm' : inp.contraryToMorality <;> cases hr' : inp.contraryToPersonalRights <;>
      simp_all <;> decide

/-- TBK m. 115/1: borclunun kast veya agir kusurundan sorumlu olmayacagina iliskin onceden yapilan
    anlasma, tacir sifati veya munferit muzakere ne olursa olsun tum okumalarda kesin hukumsuzdur. -/
theorem tbk_m115_1_intent_or_gross_negligence_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hPrior : c.nonLiabilityM115.isPriorAgreement = true)
    (hFault : c.nonLiabilityM115.faultScope = .intent ∨
              c.nonLiabilityM115.faultScope = .grossNegligence) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m115_1_gross_negligence_or_intent_void" ∈ (evalContractClause r c).violations := by
  have hm115 : (evalNonLiabilityM115 r c.nonLiabilityM115).status = .viol ∧
      "tbk6098_m115_1_gross_negligence_or_intent_void" ∈
        (evalNonLiabilityM115 r c.nonLiabilityM115).violations := by
    unfold evalNonLiabilityM115
    rw [hPrior]
    rcases hFault with hf | hf <;> rw [hf] <;>
      cases c.nonLiabilityM115.isServiceContractDebt <;>
      cases c.nonLiabilityM115.debtorIsEmployerInServiceContract <;>
      cases r.serviceContractM115_2Strict <;>
      cases c.nonLiabilityM115.isLicensedSpecialistService <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_right (evalMandatoryNullityM27_1_ne_conf c.nullityM27) hm115.1)
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm115.2]

/-- TBK m. 115/2 cekirdek degismezi: hizmet sozlesmesinde isverenin borcu icin onceden yapilan
    her turlu sorumsuzluk anlasmasi (hafif kusur dahil) tum 16 okumada kesin hukumsuzdur. -/
theorem tbk_m115_2_employer_service_contract_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hPrior : c.nonLiabilityM115.isPriorAgreement = true)
    (hSvc : c.nonLiabilityM115.isServiceContractDebt = true)
    (hEmp : c.nonLiabilityM115.debtorIsEmployerInServiceContract = true) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m115_2_service_contract_debt_void" ∈ (evalContractClause r c).violations := by
  have hm115 : (evalNonLiabilityM115 r c.nonLiabilityM115).status = .viol ∧
      "tbk6098_m115_2_service_contract_debt_void" ∈
        (evalNonLiabilityM115 r c.nonLiabilityM115).violations := by
    unfold evalNonLiabilityM115
    rw [hPrior, hSvc, hEmp]
    cases c.nonLiabilityM115.faultScope <;>
      cases r.serviceContractM115_2Strict <;>
      cases c.nonLiabilityM115.isLicensedSpecialistService <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_right (evalMandatoryNullityM27_1_ne_conf c.nullityM27) hm115.1)
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm115.2]

/-- TBK m. 115/2 lafzi okuma degismezi: `serviceContractM115_2Strict = true` iken hizmet
    sozlesmesinden dogan herhangi bir borca iliskin onceden sorumsuzluk anlasmasi kesin hukumsuzdur. -/
theorem tbk_m115_2_strict_reading_all_service_debts_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hStrict : r.serviceContractM115_2Strict = true)
    (hPrior : c.nonLiabilityM115.isPriorAgreement = true)
    (hSvc : c.nonLiabilityM115.isServiceContractDebt = true) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m115_2_service_contract_debt_void" ∈ (evalContractClause r c).violations := by
  have hm115 : (evalNonLiabilityM115 r c.nonLiabilityM115).status = .viol ∧
      "tbk6098_m115_2_service_contract_debt_void" ∈
        (evalNonLiabilityM115 r c.nonLiabilityM115).violations := by
    unfold evalNonLiabilityM115
    rw [hPrior, hSvc, hStrict]
    cases c.nonLiabilityM115.faultScope <;>
      cases c.nonLiabilityM115.debtorIsEmployerInServiceContract <;>
      cases c.nonLiabilityM115.isLicensedSpecialistService <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_right (evalMandatoryNullityM27_1_ne_conf c.nullityM27) hm115.1)
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm115.2]

/-- TBK m. 115/3: kanun veya yetkili makamlar tarafindan verilen izinle yurutulebilen uzmanlik
    gerektiren hizmet, meslek veya sanatta hafif kusur (`faultScope = .slightNegligence`) icin
    onceden sorumsuzluk anlasmasi her okumada m. 115/3 koduyla kesin hukumsuzdur. -/
theorem tbk_m115_3_licensed_specialist_slight_negligence_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hPrior : c.nonLiabilityM115.isPriorAgreement = true)
    (hFault : c.nonLiabilityM115.faultScope = .slightNegligence)
    (hLic : c.nonLiabilityM115.isLicensedSpecialistService = true) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m115_3_licensed_specialist_slight_negligence_void" ∈ (evalContractClause r c).violations := by
  have hm115 : (evalNonLiabilityM115 r c.nonLiabilityM115).status = .viol ∧
      "tbk6098_m115_3_licensed_specialist_slight_negligence_void" ∈
        (evalNonLiabilityM115 r c.nonLiabilityM115).violations := by
    unfold evalNonLiabilityM115
    rw [hPrior, hFault, hLic]
    cases c.nonLiabilityM115.isServiceContractDebt <;>
      cases c.nonLiabilityM115.debtorIsEmployerInServiceContract <;>
      cases r.serviceContractM115_2Strict <;> decide
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_left
      (and_viol_right (evalMandatoryNullityM27_1_ne_conf c.nullityM27) hm115.1)
      (evalStandardTermTier2_ne_conf r c.counterpartyRole c.standardTerm)
  · simp [Verdict.and, hm115.2]

/-- TBK m. 115/1 ve m. 115/3 ayrimi: kast veya agir kusur halinde izinli uzmanlik hizmeti olsa dahi
    yalniz m. 115/1 uygulanir; m. 115/3 hafif kusur ihlal kodu uretilmez. -/
theorem tbk_m115_3_not_emitted_for_intent_or_gross_negligence
    (r : ContractReading) (inp : NonLiabilityClauseInput)
    (hFault : inp.faultScope = .intent ∨ inp.faultScope = .grossNegligence) :
    "tbk6098_m115_3_licensed_specialist_slight_negligence_void" ∉
      (evalNonLiabilityM115 r inp).violations := by
  unfold evalNonLiabilityM115
  rcases hFault with hf | hf <;> rw [hf] <;>
    cases inp.isPriorAgreement <;>
    cases inp.isServiceContractDebt <;>
    cases inp.debtorIsEmployerInServiceContract <;>
    cases r.serviceContractM115_2Strict <;>
    cases inp.isLicensedSpecialistService <;> decide

/-- TBK m. 115 yalniz onceden yapilan sorumsuzluk anlasmalarini kapsamina alir;
    sonradan yapilan ibra/feragat m. 115 asamasini gecersizlik uretmeden gecer. -/
theorem tbk_m115_non_prior_agreement_passes_m115 (r : ContractReading)
    (inp : NonLiabilityClauseInput) (h : inp.isPriorAgreement = false) :
    evalNonLiabilityM115 r inp = Verdict.mkSat := by
  simp [evalNonLiabilityM115, h]

/-! #### Katman 2 teoremleri: TBK m. 20-25 & 6502 TKHK m. 5 -/

/-- TBK m. 20/3: sozlesmeye veya ayri sozlesmeye konulan "her birinin tartisilarak kabul edildigi"
    yonundeki matbu kayit tek basina Katman 2 siniflandirmasini ve sonucunu hicbir okumada degistirmez. -/
theorem tbk_m20_3_boilerplate_recital_does_not_defeat_gik
    (r : ContractReading) (role : CounterpartyRole) (s : StandardTermInput) (b : Bool) :
    classifyTier2Regime r role { s with hasBoilerplateNegotiationRecital := b } =
      classifyTier2Regime r role s ∧
    evalStandardTermTier2 r role { s with hasBoilerplateNegotiationRecital := b } =
      evalStandardTermTier2 r role s := by
  constructor <;> rfl

/-- TBK m. 20/1-2: kosulun ekte yer almasi veya benzer sozlesmelerin metinlerinin ozdes olmamasi
    GIK ve tuketici haksiz sart denetiminin sonucunu degistirmez. -/
theorem tbk_m20_1_2_annex_or_non_identical_irrelevant
    (r : ContractReading) (role : CounterpartyRole) (s : StandardTermInput) (b : Bool) :
    evalStandardTermTier2 r role { s with inAnnexOrNonIdenticalText := b } =
      evalStandardTermTier2 r role s := rfl

/-- TBK m. 20/4 & 6502 m. 5/5: hizmetlerini kanun veya yetkili makam izniyle yuruten kisi ve
    kuruluslar GIK ve haksiz sart denetiminden muaf degildir. -/
theorem tbk_m20_4_tkhk_m5_5_licensed_provider_not_exempt
    (r : ContractReading) (role : CounterpartyRole) (s : StandardTermInput) (b : Bool) :
    evalStandardTermTier2 r role { s with drafterIsLicensedProvider := b } =
      evalStandardTermTier2 r role s := rfl

/-- TBK m. 21/1: karsi tarafin menfaatine aykiri standart sart sozlesme yapilirken acikca
    bildirilmemisse, basiretli tacir kapsamindaki olagan ticari standart sart istisnasi disinda
    her zaman `.viol` (yazilmamis) olur. -/
theorem tbk_m21_1_unnotified_adverse_gik_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .no)
    (hAdv : c.standardTerm.adverseToCounterparty = .yes)
    (hDisc : c.standardTerm.explicitlyDisclosedAtFormation = .no)
    (hNotRelaxed : c.counterpartyRole ≠ .merchant ∨
                   r.merchantStrictIncorporationM21 = true ∨
                   c.standardTerm.isRoutineCommercialStandardTerm = false) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m21_1_unnotified_gik_not_written" ∈ (evalContractClause r c).violations := by
  have hRelaxFalse :
      (c.counterpartyRole == .merchant && !r.merchantStrictIncorporationM21 &&
        c.standardTerm.isRoutineCommercialStandardTerm) = false := by
    rcases hNotRelaxed with hnm | hst | hnr
    · cases hrole : c.counterpartyRole <;> simp_all
    · simp [hst]
    · simp [hnr]
  have hm21 : (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).status = .viol ∧
      "tbk6098_m21_1_unnotified_gik_not_written" ∈
        (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).violations := by
    unfold evalGikIncorporationM21
    rw [hAdv, hDisc, hRelaxFalse]
    cases c.standardTerm.foreignToContractNatureAndWork <;>
      cases c.standardTerm.opportunityToLearnContent <;>
      cases c.standardTerm.counterpartyAccepted <;> decide
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .viol ∧
      "tbk6098_m21_1_unnotified_gik_not_written" ∈
        (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).violations := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [classifyTier2Regime, hPre, hNeg, ↓reduceIte]
    rw [hm21.1]
    exact hm21
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_right
      (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
        (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      ht2.1
  · simp [Verdict.and, ht2.2]

/-- TBK m. 21/1: icerigi ogrenme imkani saglanmamis veya karsi tarafca kabul edilmemis
    aleyhe standart sart, tacir sifati ve okuma secimi ne olursa olsun her okumada `.viol` olur. -/
theorem tbk_m21_1_missing_opportunity_or_acceptance_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .no)
    (hAdv : c.standardTerm.adverseToCounterparty = .yes)
    (hFail : c.standardTerm.opportunityToLearnContent = .no ∨
             c.standardTerm.counterpartyAccepted = .no) :
    (evalContractClause r c).status = .viol := by
  have hm21 : (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).status = .viol := by
    unfold evalGikIncorporationM21
    rw [hAdv]
    have hSurpNe :
        (match c.standardTerm.foreignToContractNatureAndWork with
         | .yes     => Verdict.mkViol "tbk6098_m21_2_surprise_term_not_written"
         | .no      => Verdict.mkSat
         | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk21_2_sasirtici_kosul_nitelik"))).status ≠ .conf := by
      cases c.standardTerm.foreignToContractNatureAndWork <;> decide
    have hInfoNe :
        (if c.counterpartyRole == .merchant && !r.merchantStrictIncorporationM21 &&
            c.standardTerm.isRoutineCommercialStandardTerm then
          Verdict.mkSat
        else
          match c.standardTerm.explicitlyDisclosedAtFormation with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
          | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")).status ≠ .conf := by
      split
      · decide
      · cases c.standardTerm.explicitlyDisclosedAtFormation <;> decide
    have hOppNe :
        (match c.standardTerm.opportunityToLearnContent with
         | .yes     => Verdict.mkSat
         | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
         | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).status ≠ .conf := by
      cases c.standardTerm.opportunityToLearnContent <;> decide
    have hAccNe :
        (match c.standardTerm.counterpartyAccepted with
         | .yes     => Verdict.mkSat
         | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
         | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).status ≠ .conf := by
      cases c.standardTerm.counterpartyAccepted <;> decide
    apply and_viol_right hSurpNe
    simp only [Verdict.andAll, List.foldl]
    rcases hFail with ho | ha
    · have hOppViol :
          (match c.standardTerm.opportunityToLearnContent with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).status = .viol := by
        rw [ho]; decide
      exact and_viol_left (and_viol_right hInfoNe hOppViol) hAccNe
    · have hAccViol :
          (match c.standardTerm.counterpartyAccepted with
           | .yes     => Verdict.mkSat
           | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).status = .viol := by
        rw [ha]; decide
      exact and_viol_right (and_status_ne_conf hInfoNe hOppNe) hAccViol
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .viol := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [classifyTier2Regime, hPre, hNeg, ↓reduceIte]
    rw [hm21]
    exact hm21
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_viol_right
    (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
      (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
    ht2

/-- TBK m. 21/2: sozlesmenin niteligine ve isin ozelligine yabanci sasirtici standart sart,
    tacirler arasinda ve acikca bildirilip kabul edilmis olsa dahi tum 16 okumada yazilmamis sayilir. -/
theorem tbk_m21_2_surprise_term_always_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .no)
    (hSurp : c.standardTerm.foreignToContractNatureAndWork = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m21_2_surprise_term_not_written" ∈ (evalContractClause r c).violations := by
  have hm21 : (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).status = .viol ∧
      "tbk6098_m21_2_surprise_term_not_written" ∈
        (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).violations := by
    unfold evalGikIncorporationM21
    rw [hSurp]
    have hAdvNe :
        (match c.standardTerm.adverseToCounterparty with
         | .no => Verdict.mkSat
         | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_adverse_interest_unknown")
         | .yes =>
             let vInfo : Verdict :=
               if c.counterpartyRole == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                   c.standardTerm.isRoutineCommercialStandardTerm then
                 Verdict.mkSat
               else
                 match c.standardTerm.explicitlyDisclosedAtFormation with
                 | .yes     => Verdict.mkSat
                 | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")
             let vOpp : Verdict :=
               match c.standardTerm.opportunityToLearnContent with
               | .yes     => Verdict.mkSat
               | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")
             let vAcc : Verdict :=
               match c.standardTerm.counterpartyAccepted with
               | .yes     => Verdict.mkSat
               | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")
             Verdict.andAll [vInfo, vOpp, vAcc]).status ≠ .conf := by
      cases c.standardTerm.adverseToCounterparty
      · simp only [Verdict.andAll, List.foldl]
        have hInfo :
            (if c.counterpartyRole == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                c.standardTerm.isRoutineCommercialStandardTerm then
              Verdict.mkSat
            else
              match c.standardTerm.explicitlyDisclosedAtFormation with
              | .yes     => Verdict.mkSat
              | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
              | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")).status ≠ .conf := by
          split
          · simp [Verdict.mkSat]
          · cases c.standardTerm.explicitlyDisclosedAtFormation <;>
              simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        have hOpp :
            (match c.standardTerm.opportunityToLearnContent with
             | .yes     => Verdict.mkSat
             | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
             | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).status ≠ .conf := by
          cases c.standardTerm.opportunityToLearnContent <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        have hAcc :
            (match c.standardTerm.counterpartyAccepted with
             | .yes     => Verdict.mkSat
             | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
             | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).status ≠ .conf := by
          cases c.standardTerm.counterpartyAccepted <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        exact and_status_ne_conf (and_status_ne_conf hInfo hOpp) hAcc
      · simp [Verdict.mkSat]
      · simp [Verdict.mkUndet]
    constructor
    · exact and_viol_left rfl hAdvNe
    · simp [Verdict.and, Verdict.mkViol]
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .viol ∧
      "tbk6098_m21_2_surprise_term_not_written" ∈
        (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).violations := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [classifyTier2Regime, hPre, hNeg, ↓reduceIte]
    rw [hm21.1]
    exact hm21
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  constructor
  · exact and_viol_right
      (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
        (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      ht2.1
  · simp [Verdict.and, ht2.2]

/-- TBK m. 21 ile icerik denetimi (TBK m. 25 / 6502 m. 5) kesin ayrimi:
    bir GIK sarti TBK m. 21 yururluk/sasirtici kosul denetiminden gecemeyip yazilmamis sayildiginda,
    sozlesmeye hic dahil olmamis bu hukum icin ayrica 6502 m. 5 veya TBK m. 25 icerik-gecersizligi
    kodu uretilmez. -/
theorem tbk_m21_incorporation_failure_suppresses_content_invalidity
    (r : ContractReading) (role : CounterpartyRole) (s : StandardTermInput)
    (hPre : s.preparedForMultipleContracts = true)
    (hFail : (evalGikIncorporationM21 r role s).status = .viol) :
    "tkhk6502_m5_unfair_consumer_term_void" ∉ (evalStandardTermTier2 r role s).violations ∧
    "tbk6098_m25_gik_content_control_void" ∉ (evalStandardTermTier2 r role s).violations := by
  have hIncNoContent :
      "tkhk6502_m5_unfair_consumer_term_void" ∉ (evalGikIncorporationM21 r role s).violations ∧
      "tbk6098_m25_gik_content_control_void" ∉ (evalGikIncorporationM21 r role s).violations := by
    unfold evalGikIncorporationM21
    have hSurp :
        "tkhk6502_m5_unfair_consumer_term_void" ∉
          (match s.foreignToContractNatureAndWork with
           | .yes     => Verdict.mkViol "tbk6098_m21_2_surprise_term_not_written"
           | .no      => Verdict.mkSat
           | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk21_2_sasirtici_kosul_nitelik"))).violations ∧
        "tbk6098_m25_gik_content_control_void" ∉
          (match s.foreignToContractNatureAndWork with
           | .yes     => Verdict.mkViol "tbk6098_m21_2_surprise_term_not_written"
           | .no      => Verdict.mkSat
           | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk21_2_sasirtici_kosul_nitelik"))).violations := by
      cases s.foreignToContractNatureAndWork <;> decide
    have hAdv :
        "tkhk6502_m5_unfair_consumer_term_void" ∉
          (match s.adverseToCounterparty with
           | .no => Verdict.mkSat
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_adverse_interest_unknown")
           | .yes =>
               let vInfo : Verdict :=
                 if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                     s.isRoutineCommercialStandardTerm then
                   Verdict.mkSat
                 else
                   match s.explicitlyDisclosedAtFormation with
                   | .yes     => Verdict.mkSat
                   | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
                   | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")
               let vOpp : Verdict :=
                 match s.opportunityToLearnContent with
                 | .yes     => Verdict.mkSat
                 | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")
               let vAcc : Verdict :=
                 match s.counterpartyAccepted with
                 | .yes     => Verdict.mkSat
                 | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")
               Verdict.andAll [vInfo, vOpp, vAcc]).violations ∧
        "tbk6098_m25_gik_content_control_void" ∉
          (match s.adverseToCounterparty with
           | .no => Verdict.mkSat
           | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_adverse_interest_unknown")
           | .yes =>
               let vInfo : Verdict :=
                 if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                     s.isRoutineCommercialStandardTerm then
                   Verdict.mkSat
                 else
                   match s.explicitlyDisclosedAtFormation with
                   | .yes     => Verdict.mkSat
                   | .no      => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
                   | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")
               let vOpp : Verdict :=
                 match s.opportunityToLearnContent with
                 | .yes     => Verdict.mkSat
                 | .no      => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")
               let vAcc : Verdict :=
                 match s.counterpartyAccepted with
                 | .yes     => Verdict.mkSat
                 | .no      => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")
               Verdict.andAll [vInfo, vOpp, vAcc]).violations := by
      cases s.adverseToCounterparty
      · simp only [Verdict.andAll, List.foldl, Verdict.and, List.mem_append, not_or]
        have hI :
            ("tkhk6502_m5_unfair_consumer_term_void" ∉
              (if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                  s.isRoutineCommercialStandardTerm then Verdict.mkSat
               else match s.explicitlyDisclosedAtFormation with
                 | .yes => Verdict.mkSat
                 | .no => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")).violations) ∧
            ("tbk6098_m25_gik_content_control_void" ∉
              (if role == CounterpartyRole.merchant && !r.merchantStrictIncorporationM21 &&
                  s.isRoutineCommercialStandardTerm then Verdict.mkSat
               else match s.explicitlyDisclosedAtFormation with
                 | .yes => Verdict.mkSat
                 | .no => Verdict.mkViol "tbk6098_m21_1_unnotified_gik_not_written"
                 | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_disclosure_unknown")).violations) := by
          split
          · simp [Verdict.mkSat]
          · cases s.explicitlyDisclosedAtFormation <;>
              simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        have hO :
            ("tkhk6502_m5_unfair_consumer_term_void" ∉
              (match s.opportunityToLearnContent with
               | .yes => Verdict.mkSat
               | .no => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).violations) ∧
            ("tbk6098_m25_gik_content_control_void" ∉
              (match s.opportunityToLearnContent with
               | .yes => Verdict.mkSat
               | .no => Verdict.mkViol "tbk6098_m21_1_no_opportunity_to_learn_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_opportunity_unknown")).violations) := by
          cases s.opportunityToLearnContent <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        have hA :
            ("tkhk6502_m5_unfair_consumer_term_void" ∉
              (match s.counterpartyAccepted with
               | .yes => Verdict.mkSat
               | .no => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).violations) ∧
            ("tbk6098_m25_gik_content_control_void" ∉
              (match s.counterpartyAccepted with
               | .yes => Verdict.mkSat
               | .no => Verdict.mkViol "tbk6098_m21_1_unaccepted_gik_not_written"
               | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m21_1_acceptance_unknown")).violations) := by
          cases s.counterpartyAccepted <;>
            simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
        exact ⟨⟨⟨hI.1, hO.1⟩, hA.1⟩, ⟨⟨hI.2, hO.2⟩, hA.2⟩⟩
      · simp [Verdict.mkSat]
      · simp [Verdict.mkUndet]
    simp only [Verdict.and, List.mem_append, not_or]
    exact ⟨⟨hSurp.1, hAdv.1⟩, ⟨hSurp.2, hAdv.2⟩⟩
  unfold evalStandardTermTier2
  split
  · simp [Verdict.mkViol]
  cases hreg : classifyTier2Regime r role s
  · simp [Verdict.mkSat]
  · dsimp only
    rw [hFail]
    exact hIncNoContent
  · simp only [classifyTier2Regime, hPre, ↓reduceIte] at hreg
    cases hneg : s.individuallyNegotiated
    · rw [hneg] at hreg; cases hreg
    · rw [hneg] at hreg; cases hreg
    · rw [hneg] at hreg
      dsimp only at hreg
      split at hreg <;> cases hreg
  · simp [Verdict.mkUndet]

/-- 6502 TKHK m. 5/1 (tekil sozlesme tuketici haksiz sarti):
    yalniz tek sozlesme icin hazirlanmis (`preparedForMultipleContracts = false`), tuketiciyle
    muzakere edilmedigi sabit (`individuallyNegotiated = .no`) ve kurulus kosullari/bagli
    sozlesmeler incelenmis haksiz sart, tum kabul edilen okumalarda `.viol` uretir. -/
theorem tkhk_m5_1_single_contract_non_negotiated_unfair_consumer_term_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hAdm : isAdmissibleContractReading r = true)
    (hRole : c.counterpartyRole = .consumer)
    (hSingle : c.standardTerm.preparedForMultipleContracts = false)
    (hNotNeg : c.standardTerm.individuallyNegotiated = .no)
    (hAssessed : c.standardTerm.formationCircumstancesAndLinkedContractsAssessed = true)
    (hNotShield : c.standardTerm.isCorePerformanceOrPriceTerm = false ∨
                  c.standardTerm.assessmentTargetsCorePriceBalance = false ∨
                  c.standardTerm.termTextAmbiguous = true ∨
                  c.standardTerm.draftedClearlyAndUnderstandably = .no)
    (hUnfair : c.standardTerm.contentUnfairContraryToGoodFaith = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tkhk6502_m5_unfair_consumer_term_void" ∈ (evalContractClause r c).violations := by
  have hLex : r.consumer6502LexSpecialis = true := by
    unfold isAdmissibleContractReading at hAdm
    exact (Bool.and_eq_true _ _ |>.mp hAdm).1
  have hcc : evalGikContentControl r .consumer c.standardTerm =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
    unfold evalGikContentControl
    rcases hNotShield with h1 | h2 | h3 | h4
    · simp [hLex, h1, hAssessed, hUnfair]
    · simp [hLex, h2, hAssessed, hUnfair]
    · simp [evalConsumerInterpretationM5_4, hLex, h3, hAssessed, hUnfair]
    · simp [evalConsumerInterpretationM5_4, hLex, h4, hAssessed, hUnfair]
  have ht2 : evalStandardTermTier2 r c.counterpartyRole c.standardTerm =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hRole]
    simp [classifyTier2Regime, hSingle, hLex, hNotNeg, hcc]
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  rw [ht2]
  constructor
  · exact and_viol_right
      (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
        (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      rfl
  · simp [Verdict.and, Verdict.mkViol]

/-- 6502 TKHK m. 5/3 siniri (tekil sozlesmede belirsiz muzakere):
    standart sozlesme olmayan (`preparedForMultipleContracts = false`) bir tuketici sozlesmesinde
    munferit muzakere olgusu `.unknown` ise m. 5/3 standart sart ispat yuku karinesi otomatik
    olarak uygulanmaz; Katman 2 `.undet` kalir ve kesin hukumsuzluk veya `.sat` uretilmez. -/
theorem tkhk_m5_3_single_contract_unknown_negotiation_stays_undet
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hRole : c.counterpartyRole = .consumer)
    (hSingle : c.standardTerm.preparedForMultipleContracts = false)
    (hNegUnk : c.standardTerm.individuallyNegotiated = .unknown)
    (hLex : r.consumer6502LexSpecialis = true) :
    (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .undet ∧
    (evalContractClause r c).status ≠ .sat := by
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .undet := by
    rw [hRole]
    simp [evalStandardTermTier2, hNoUni, classifyTier2Regime, hSingle, hNegUnk, hLex, Verdict.mkUndet]
  refine ⟨ht2, ?_⟩
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_ne_sat_right (by rw [ht2]; decide)

/-- 6502 TKHK m. 5/1 (tekil sozlesme acik doku korunumu):
    yalniz tek sozlesme icin hazirlanmis, munferit muzakeresi yapilmamis veya belirsiz bir tuketici
    sartinda haksizlik takdiri `.unknown` iken tum kabul edilen okumalarda Katman 2 `.undet` doner
    ve birlesik karar asla `.sat` olmaz. -/
theorem tkhk_m5_1_single_contract_non_negotiated_unknown_unfairness_never_sat
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hAdm : isAdmissibleContractReading r = true)
    (hRole : c.counterpartyRole = .consumer)
    (hSingle : c.standardTerm.preparedForMultipleContracts = false)
    (hNotNeg : c.standardTerm.individuallyNegotiated ≠ .yes)
    (hNotShield : c.standardTerm.isCorePerformanceOrPriceTerm = false ∨
                  c.standardTerm.assessmentTargetsCorePriceBalance = false ∨
                  c.standardTerm.termTextAmbiguous = true ∨
                  c.standardTerm.draftedClearlyAndUnderstandably = .no)
    (hUnk : c.standardTerm.contentUnfairContraryToGoodFaith = .unknown) :
    (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .undet ∧
    (evalContractClause r c).status ≠ .sat := by
  have hLex : r.consumer6502LexSpecialis = true :=
    (Bool.and_eq_true _ _ |>.mp hAdm).1
  have hOpen : r.gikContentControlOpenTexture = true :=
    (Bool.and_eq_true _ _ |>.mp hAdm).2
  have hcc : (evalGikContentControl r .consumer c.standardTerm).status = .undet := by
    unfold evalGikContentControl
    rcases hNotShield with h1 | h2 | h3 | h4
    · cases c.standardTerm.formationCircumstancesAndLinkedContractsAssessed <;>
        simp [hLex, h1, hUnk, hOpen, Verdict.mkUndet]
    · cases c.standardTerm.formationCircumstancesAndLinkedContractsAssessed <;>
        simp [hLex, h2, hUnk, hOpen, Verdict.mkUndet]
    · cases c.standardTerm.formationCircumstancesAndLinkedContractsAssessed <;>
        simp [evalConsumerInterpretationM5_4, hLex, h3, hUnk, hOpen, Verdict.mkUndet]
    · cases c.standardTerm.formationCircumstancesAndLinkedContractsAssessed <;>
        simp [evalConsumerInterpretationM5_4, hLex, h4, hUnk, hOpen, Verdict.mkUndet]
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status = .undet := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hRole]
    cases hneg : c.standardTerm.individuallyNegotiated
    · exact absurd hneg hNotNeg
    · simp [classifyTier2Regime, hSingle, hLex, hneg, hcc]
    · simp [classifyTier2Regime, hSingle, hLex, hneg, Verdict.mkUndet]
  refine ⟨ht2, ?_⟩
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_ne_sat_right (by rw [ht2]; decide)

/-- 6502 TKHK m. 5/1-3 (GIK yolunda ispat yuku): ozel kanun onceligi altinda tuketici
    sozlesmesindeki standart sartin munferiden muzakere edildigi ispatlanamamissa (`.unknown`),
    TBK m. 21 yururluk asamasini gecmis ve m. 5/6 incelemesi tamamlanmis haksiz sart kesin
    hukumsuzdur (`.viol`). -/
theorem tkhk_m5_3_consumer_unknown_negotiation_unfair_term_viol
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hLex : r.consumer6502LexSpecialis = true)
    (hRole : c.counterpartyRole = .consumer)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .unknown)
    (hIncSat : (evalGikIncorporationM21 r .consumer c.standardTerm).status = .sat)
    (hNotCore : c.standardTerm.isCorePerformanceOrPriceTerm = false)
    (hAssessed : c.standardTerm.formationCircumstancesAndLinkedContractsAssessed = true)
    (hUnfair : c.standardTerm.contentUnfairContraryToGoodFaith = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tkhk6502_m5_unfair_consumer_term_void" ∈ (evalContractClause r c).violations := by
  have hcc : evalGikContentControl r .consumer c.standardTerm =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
    simp [evalGikContentControl, hLex, hNotCore, hAssessed, hUnfair]
  have ht2 : evalStandardTermTier2 r c.counterpartyRole c.standardTerm =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hRole]
    simp only [classifyTier2Regime, hPre, hNeg, hLex, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hIncSat]
    exact hcc
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  rw [ht2]
  constructor
  · exact and_viol_right
      (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
        (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      rfl
  · simp [Verdict.and, Verdict.mkViol]

/-- 6502 TKHK m. 5/7 daraltilmis muafiyet: yalniz asli edim/bedel maddesinde, dogrudan asli edim
    veya piyasa degeri/bedel dengesine yonelik degerlendirmede, belirsiz olmayan ve acik-anlasilir
    dille yazilmis sartlar icerik denetimi disindadir. -/
theorem tkhk_m5_7_transparent_core_price_balance_shielded
    (r : ContractReading) (s : StandardTermInput)
    (hLex : r.consumer6502LexSpecialis = true)
    (hCore : s.isCorePerformanceOrPriceTerm = true)
    (hBal : s.assessmentTargetsCorePriceBalance = true)
    (hNoAmb : s.termTextAmbiguous = false)
    (hClear : s.draftedClearlyAndUnderstandably = .yes) :
    evalGikContentControl r .consumer s = Verdict.mkSat := by
  simp [evalGikContentControl, evalConsumerInterpretationM5_4, hLex, hCore, hBal, hNoAmb, hClear]

/-- 6502 TKHK m. 5/7 siniri: asli edim veya bedel maddesi icinde yer alsa dahi degerlendirme
    asli edim/fiyat dengesine degil yan/tali bir haksiz kayda yonelikse (`assessmentTargetsCorePriceBalance = false`)
    ve m. 5/6 incelemesi tamamlanmissa, acik ve anlasilir dil m. 5/7 muafiyeti saglamaz; haksiz sart `.viol` olur. -/
theorem tkhk_m5_7_does_not_shield_collateral_unfair_term_in_core_clause
    (r : ContractReading) (s : StandardTermInput)
    (hLex : r.consumer6502LexSpecialis = true)
    (hCore : s.isCorePerformanceOrPriceTerm = true)
    (hNotBal : s.assessmentTargetsCorePriceBalance = false)
    (_hClear : s.draftedClearlyAndUnderstandably = .yes)
    (hAssessed : s.formationCircumstancesAndLinkedContractsAssessed = true)
    (hUnfair : s.contentUnfairContraryToGoodFaith = .yes) :
    evalGikContentControl r .consumer s =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
  simp [evalGikContentControl, hLex, hCore, hNotBal, hAssessed, hUnfair]

/-- 6502 TKHK m. 5/4 (tuketici lehine yorum ve belirsiz aciklik):
    belirsiz/cok anlamli veya acik olmayan hukum tuketici lehine yorumlanir;
    aciklik/anlasilirlik olgusu `.unknown` (ve metin cok anlamli degil) ise yorum kurali
    `.interpretationUndeterminedM5_4` olur ve birlesik degerlendirmede (`evalContractClauseAssessment`)
    dogrudan tasinir. -/
theorem tkhk_m5_4_ambiguous_or_unclear_consumer_favorable_interpretation
    (r : ContractReading) (s : StandardTermInput)
    (hLex : r.consumer6502LexSpecialis = true)
    (hAmb : s.termTextAmbiguous = true ∨ s.draftedClearlyAndUnderstandably = .no) :
    evalConsumerInterpretationM5_4 r .consumer s =
      .consumerFavorableContraProferentemM5_4 := by
  unfold evalConsumerInterpretationM5_4
  rcases hAmb with ha | hc
  · simp [hLex, ha]
  · simp [hLex, hc]

theorem tkhk_m5_4_unknown_clarity_is_undetermined_and_wired_in_assessment
    (r : ContractReading) (c : ContractClauseCase)
    (hLex : r.consumer6502LexSpecialis = true)
    (hRole : c.counterpartyRole = .consumer)
    (hNoAmb : c.standardTerm.termTextAmbiguous = false)
    (hUnkClear : c.standardTerm.draftedClearlyAndUnderstandably = .unknown) :
    (evalContractClauseAssessment r c).consumerInterpretation = .interpretationUndeterminedM5_4 := by
  simp [evalContractClauseAssessment, evalConsumerInterpretationM5_4, hLex, hRole, hNoAmb, hUnkClear]

/-- 6502 TKHK m. 5/4 ve m. 5/7 etkilesimi: birden fazla anlama gelen (`termTextAmbiguous = true`)
    bir asli edim/bedel kaydi (m. 5/6 incelemesi tamamlanmissa) m. 5/7 aciklik muafiyetinden
    yararlanamaz. -/
theorem tkhk_m5_4_ambiguous_core_clause_not_shielded_by_m5_7
    (r : ContractReading) (s : StandardTermInput)
    (hLex : r.consumer6502LexSpecialis = true)
    (hAmb : s.termTextAmbiguous = true)
    (hAssessed : s.formationCircumstancesAndLinkedContractsAssessed = true)
    (hUnfair : s.contentUnfairContraryToGoodFaith = .yes) :
    evalGikContentControl r .consumer s =
      Verdict.mkViol "tkhk6502_m5_unfair_consumer_term_void" := by
  simp [evalGikContentControl, evalConsumerInterpretationM5_4, hLex, hAmb, hAssessed, hUnfair]

/-- 6502 TKHK m. 5/6 acik doku korunumu: kurulus kosullari ve bagli sozlesmeler incelenmeden
    (`formationCircumstancesAndLinkedContractsAssessed = false`) m. 5/7 disindaki tuketici sarti
    ne `.sat` ne de erken `.viol` uretir; `contentUnfairContraryToGoodFaith` `.yes`, `.no` veya
    `.unknown` olsa dahi sonuc daima `.undet` kalir ve m. 5/6 acik doku kaydini korur. -/
theorem tkhk_m5_6_unassessed_formation_or_linked_contracts_preserves_undet
    (r : ContractReading) (s : StandardTermInput)
    (hAdm : isAdmissibleContractReading r = true)
    (hNotShield : s.isCorePerformanceOrPriceTerm = false ∨
                  s.assessmentTargetsCorePriceBalance = false ∨
                  s.termTextAmbiguous = true ∨
                  s.draftedClearlyAndUnderstandably = .no)
    (hUnassessed : s.formationCircumstancesAndLinkedContractsAssessed = false) :
    (evalGikContentControl r .consumer s).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tkhk6502_m5_6_kurulus_kosullari_bagli_sozlesme") ∈
      (evalGikContentControl r .consumer s).uncertain := by
  have hLex : r.consumer6502LexSpecialis = true := (Bool.and_eq_true _ _ |>.mp hAdm).1
  have hOpen : r.gikContentControlOpenTexture = true := (Bool.and_eq_true _ _ |>.mp hAdm).2
  unfold evalGikContentControl
  rcases hNotShield with h1 | h2 | h3 | h4
  · cases s.contentUnfairContraryToGoodFaith <;>
      simp [hLex, h1, hUnassessed, hOpen, Verdict.mkUndet]
  · cases s.contentUnfairContraryToGoodFaith <;>
      simp [hLex, h2, hUnassessed, hOpen, Verdict.mkUndet]
  · cases s.contentUnfairContraryToGoodFaith <;>
      simp [evalConsumerInterpretationM5_4, hLex, h3, hUnassessed, hOpen, Verdict.mkUndet]
  · cases s.contentUnfairContraryToGoodFaith <;>
      simp [evalConsumerInterpretationM5_4, hLex, h4, hUnassessed, hOpen, Verdict.mkUndet]

/-- TBK m. 25 tacir degismezi (TTK m. 18/2 siniri):
    TTK m. 18/2 basiretli tacir okumasi (`r_prudentMerchant` dahil tum 16 okuma) TBK m. 25
    icerik denetimini asla kaldirmaz; m. 21'i gecen haksiz ticari GIK her okumada `.viol` olur. -/
theorem tbk_m25_merchant_content_control_never_abolished
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hRole : c.counterpartyRole = .merchant)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .no)
    (hIncSat : (evalGikIncorporationM21 r .merchant c.standardTerm).status = .sat)
    (hUnfair : c.standardTerm.contentUnfairContraryToGoodFaith = .yes) :
    (evalContractClause r c).status = .viol ∧
    "tbk6098_m25_gik_content_control_void" ∈ (evalContractClause r c).violations := by
  have hcc : evalGikContentControl r .merchant c.standardTerm =
      Verdict.mkViol "tbk6098_m25_gik_content_control_void" := by
    simp [evalGikContentControl, hUnfair]
  have ht2 : evalStandardTermTier2 r c.counterpartyRole c.standardTerm =
      Verdict.mkViol "tbk6098_m25_gik_content_control_void" := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hRole]
    simp only [classifyTier2Regime, hPre, hNeg, ↓reduceIte]
    rw [hIncSat]
    exact hcc
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  rw [ht2]
  constructor
  · exact and_viol_right
      (and_status_ne_conf (evalMandatoryNullityM27_1_ne_conf c.nullityM27)
        (evalNonLiabilityM115_ne_conf r c.nonLiabilityM115))
      rfl
  · simp [Verdict.and, Verdict.mkViol]

/-- TBK m. 25 acik doku evrensel guvencesi:
    tum kabul edilen okumalarda (`isAdmissibleContractReading r = true`, `r_prudentMerchant` dahil),
    tuketici disindaki (tacir veya tacir olmayan sivil) bir GIK sartinda durustluk/dengesizlik
    takdiri `.unknown` iken ne Katman 2 ne de birlesik `evalContractClause` sonucu asla `.sat` donmez. -/
theorem tbk_m25_unknown_unfairness_never_sat_any_admissible_reading
    (r : ContractReading) (c : ContractClauseCase)
    (hNoUni : c.standardTerm.grantsUnilateralChangeAgainstCounterparty = false)
    (hAdm : isAdmissibleContractReading r = true)
    (hNonConsumer : c.counterpartyRole ≠ .consumer)
    (hPre : c.standardTerm.preparedForMultipleContracts = true)
    (hNeg : c.standardTerm.individuallyNegotiated = .no)
    (hUnk : c.standardTerm.contentUnfairContraryToGoodFaith = .unknown) :
    (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status ≠ .sat ∧
    (evalContractClause r c).status ≠ .sat := by
  have hOpen : r.gikContentControlOpenTexture = true :=
    (Bool.and_eq_true _ _ |>.mp hAdm).2
  have hcc : (evalGikContentControl r c.counterpartyRole c.standardTerm).status = .undet := by
    unfold evalGikContentControl
    cases hrole : c.counterpartyRole
    · exact absurd hrole hNonConsumer
    · simp [hUnk, hOpen, Verdict.mkUndet]
    · simp [hUnk, hOpen, Verdict.mkUndet]
  have ht2 : (evalStandardTermTier2 r c.counterpartyRole c.standardTerm).status ≠ .sat := by
    unfold evalStandardTermTier2
    simp only [hNoUni, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    simp only [classifyTier2Regime, hPre, hNeg, ↓reduceIte]
    cases hst : (evalGikIncorporationM21 r c.counterpartyRole c.standardTerm).status
    · rw [hcc]; decide
    · simp [hst]
    · simp [hst]
    · simp [hst]
  refine ⟨ht2, ?_⟩
  simp only [evalContractClause, Verdict.andAll, List.foldl]
  exact and_ne_sat_right ht2

/-- Acik doku korunumu (TBK m. 25 / 6502 m. 5): `gikContentControlOpenTexture = true` iken
    durustluk ve dengesizlik takdiri `.unknown` olan bir standart sartin (m. 5/7 muafiyeti disinda)
    icerik denetimi tum taraf sifatlarinda (tacir dahil) `.undet` kalir ve
    `tbk25_tkhk5_durustluk_dengesizlik` gerekcesini tasir. -/
theorem tbk_m25_tkhk_m5_unknown_unfairness_preserves_open_texture
    (r : ContractReading) (role : CounterpartyRole) (s : StandardTermInput)
    (hOpen : r.gikContentControlOpenTexture = true)
    (hCore : role ≠ .consumer ∨ r.consumer6502LexSpecialis = false ∨
             s.isCorePerformanceOrPriceTerm = false ∨
             s.assessmentTargetsCorePriceBalance = false ∨
             s.termTextAmbiguous = true ∨
             s.draftedClearlyAndUnderstandably = .no)
    (hUnk : s.contentUnfairContraryToGoodFaith = .unknown) :
    (evalGikContentControl r role s).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk25_tkhk5_durustluk_dengesizlik") ∈
      (evalGikContentControl r role s).uncertain := by
  unfold evalGikContentControl
  cases role
  · cases hLex : r.consumer6502LexSpecialis
    · simp [hUnk, hOpen, Verdict.mkUndet]
    · rcases hCore with hc | hc | hc | hc | hc | hc
      · exact absurd rfl hc
      · rw [hLex] at hc; exact nomatch hc
      · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          simp [hUnk, hOpen, hc, Verdict.mkUndet]
      · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          simp [hUnk, hOpen, hc, Verdict.mkUndet]
      · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          simp [evalConsumerInterpretationM5_4, hLex, hUnk, hOpen, hc, Verdict.mkUndet]
      · cases s.formationCircumstancesAndLinkedContractsAssessed <;>
          simp [evalConsumerInterpretationM5_4, hLex, hUnk, hOpen, hc, Verdict.mkUndet]
  · simp [hUnk, hOpen, Verdict.mkUndet]
  · simp [hUnk, hOpen, Verdict.mkUndet]

/-! #### Kismi hukumsuzluk teoremleri: TBK m. 22, TBK m. 25 doktrini, 6502 m. 5/2 vs. TBK m. 27/2 -/

/-- TBK m. 22: yalniz TBK m. 21 uyarinca yazilmamis sayilan GIK disindaki hukumler her durumda
    gecerliligini korur; duzenleyenin bu kosullar olmasaydi sozlesmeyi yapmayacagi iddiasi dinlenmez. -/
theorem tbk_m22_remainder_always_valid (w d : TriBool) (doc : M25SurvivalDoctrine) :
    evalRemainderContractValidity ⟨.gikNotWrittenM21, w, d, doc⟩ = Verdict.mkSat := rfl

/-- 6502 TKHK m. 5/2: haksiz sart disindaki tuketici sozlesmesi hukumleri her durumda ayakta kalir. -/
theorem tkhk_m5_2_remainder_always_valid (w d : TriBool) (doc : M25SurvivalDoctrine) :
    evalRemainderContractValidity ⟨.consumerUnfairTermM5_2, w, d, doc⟩ = Verdict.mkSat := rfl

/-- TBK m. 25 kesin hukumsuzlugu kismi gecersizlik doktrin ayrimi:
    - `analogyToM22`: TBK m. 22 kiyasiyla kalan sozlesme her halde `.sat` kalir.
    - `fallbackToM27_2`: TBK m. 27/2 uygulanir; varsayilan irade `.yes` ise tum sozlesme `.viol`,
      `.unknown` ise `.undet` olur. -/
theorem tbk_m25_survival_doctrine_split (drafterClaim : TriBool) :
    (evalRemainderContractValidity ⟨.gikContentInvalidityM25, .yes, drafterClaim, .analogyToM22⟩).status = .sat ∧
    (evalRemainderContractValidity ⟨.gikContentInvalidityM25, .yes, drafterClaim, .fallbackToM27_2⟩).status = .viol ∧
    "tbk6098_m27_2_entire_contract_void" ∈
      (evalRemainderContractValidity ⟨.gikContentInvalidityM25, .yes, drafterClaim, .fallbackToM27_2⟩).violations ∧
    (evalRemainderContractValidity ⟨.gikContentInvalidityM25, .unknown, drafterClaim, .fallbackToM27_2⟩).status = .undet := by
  simp [evalRemainderContractValidity, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- TBK m. 22 ile TBK m. 27/2 karsitligi: hukumsuz kisim olmadan sozlesmenin yapilmayacagi
    acikca anlasildiginda (ve duzenleyen bunu ileri surdugunde dahi) TBK m. 22 kalan sozlesmeyi
    `.sat` tutarken, TBK m. 27/2 sozlesmenin tamamini kesin hukumsuz (`.viol`) kilar. -/
theorem tbk_m22_vs_m27_2_contrast (drafterClaim : TriBool) (doc : M25SurvivalDoctrine) :
    (evalRemainderContractValidity ⟨.gikNotWrittenM21, .yes, drafterClaim, doc⟩).status = .sat ∧
    (evalRemainderContractValidity ⟨.generalNullityM27, .yes, drafterClaim, doc⟩).status = .viol ∧
    "tbk6098_m27_2_entire_contract_void" ∈
      (evalRemainderContractValidity ⟨.generalNullityM27, .yes, drafterClaim, doc⟩).violations := by
  simp [evalRemainderContractValidity, Verdict.mkSat, Verdict.mkViol]

/-- TBK m. 27/2 uclu ayrimi: `.no` kalan sozlesmeyi korur (`.sat`), `.yes` tamami gecersiz
    kilar (`.viol`), `.unknown` ise acik doku nedeniyle `.undet` kalir. -/
theorem tbk_m27_2_partial_invalidity_trichotomy (drafterClaim : TriBool) (doc : M25SurvivalDoctrine) :
    (evalRemainderContractValidity ⟨.generalNullityM27, .no, drafterClaim, doc⟩).status = .sat ∧
    (evalRemainderContractValidity ⟨.generalNullityM27, .yes, drafterClaim, doc⟩).status = .viol ∧
    (evalRemainderContractValidity ⟨.generalNullityM27, .unknown, drafterClaim, doc⟩).status = .undet := by
  simp [evalRemainderContractValidity, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-! #### Katman 3 teoremleri: TBK m. 138 asiri ifa guclugu & TBK m. 28 somut takvimli asiri yararlanma -/

/-- TBK m. 138/1 ihtirazi kayit engeli: haklarini sakli tutmaksizin borcunu ifa etmis olan
    borclunun uyarlama istemi, diger kosullar ne olursa olsun kesin olarak `.viol` olur. -/
theorem tbk_m138_unconditional_performance_blocks_adaptation (inp : HardshipInputM138)
    (h : inp.performanceState = .performedWithoutReservation) :
    (evalHardshipM138 inp).status = .viol ∧
    "tbk6098_m138_performed_without_reservation" ∈ (evalHardshipM138 inp).violations := by
  unfold evalHardshipM138
  rw [h]
  cases inp.notCausedByDebtor <;> cases inp.unforeseeableExtraordinaryEvent <;>
    cases inp.excessivelyOnerousContraryToGoodFaith <;> decide

/-- TBK m. 138/1 kusur/sebep engeli: olaganustu durum borclunun kendisinden kaynaklanan bir
    sebeple ortaya cikmissa uyarlama istemi her durumda kesin olarak `.viol` olur. -/
theorem tbk_m138_debtor_caused_blocks_adaptation (inp : HardshipInputM138)
    (h : inp.notCausedByDebtor = .no) :
    (evalHardshipM138 inp).status = .viol ∧
    "tbk6098_m138_caused_by_debtor" ∈ (evalHardshipM138 inp).violations := by
  unfold evalHardshipM138
  rw [h]
  cases inp.performanceState <;> cases inp.unforeseeableExtraordinaryEvent <;>
    cases inp.excessivelyOnerousContraryToGoodFaith <;> decide

/-- TBK m. 138/1 acik doku korunumu: kesin kanuni engeller asildiginda (ifa edilmemis veya
    ihtirazi kayitla ifa edilmis ve borcludan kaynaklanmayan sebep), ongorulemezlik veya
    durustluk kuralina aykiri asiri guclesme `.unknown` kalmissa sonuc acikca `.undet` olur. -/
theorem tbk_m138_open_texture_unforeseeability_or_good_faith (inp : HardshipInputM138)
    (hPerf : inp.performanceState = .notYetPerformed ∨
             inp.performanceState = .performedWithReservation)
    (hNoFault : inp.notCausedByDebtor = .yes)
    (hOpen : (inp.unforeseeableExtraordinaryEvent = .unknown ∧
              inp.excessivelyOnerousContraryToGoodFaith ≠ .no) ∨
             (inp.excessivelyOnerousContraryToGoodFaith = .unknown ∧
              inp.unforeseeableExtraordinaryEvent ≠ .no)) :
    (evalHardshipM138 inp).status = .undet := by
  unfold evalHardshipM138
  rw [hNoFault]
  rcases hPerf with hp | hp <;> rw [hp] <;>
    (rcases hOpen with ⟨hu, hg⟩ | ⟨hg, hu⟩
     · rw [hu]; cases hg' : inp.excessivelyOnerousContraryToGoodFaith <;> simp_all <;> decide
     · rw [hg]; cases hu' : inp.unforeseeableExtraordinaryEvent <;> simp_all <;> decide)

/-- TBK m. 138/2: yabanci para borcu olmasi m. 138 uyarlama degerlendirmesini engellemez
    ve sonucu degistirmez. -/
theorem tbk_m138_2_foreign_currency_invariance (inp : HardshipInputM138) (fc : Bool) :
    evalHardshipM138 { inp with isForeignCurrencyDebt := fc } = evalHardshipM138 inp := rfl

/-- TBK m. 28/2 tetikleyici ayrimi: dusuncesizlik veya deneyimsizlikte 1 yillik sure ogrenme
    tarihinden (`learningDate`), zor durumda kalmada ise zor durumun ortadan kalktigi tarihten
    (`distressEndedDate`) baslar. -/
theorem tbk_m28_2_cause_selects_trigger_date (inp : ExcessiveExploitationInputM28) :
    m28OneYearTriggerDate { inp with cause := .thoughtlessnessOrInexperience } = inp.learningDate ∧
    m28OneYearTriggerDate { inp with cause := .distress } = inp.distressEndedDate := by
  constructor <;> rfl

/-- TBK m. 28/2 + TBK m. 93 somut 1 yillik hak dusurucu sure engeli: gecerli, kronolojik olarak
    tutarli tarihlerde ve 2020-2035 dini tatil takvimi kapsaminda (`verified2020_2035`),
    tatil-uzamali 1 takvim yili gecmisse asiri yararlanma istemi kesin olarak `.viol` doner. -/
theorem tbk_m28_2_one_year_expired_bars_remedy
    (inp : ExcessiveExploitationInputM28)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.contractFormationDate = true) (trigger : SimpleDate)
    (hValidForm : isValidSimpleDate inp.contractFormationDate = true)
    (hValidClaim : isValidSimpleDate inp.claimDate = true)
    (hOrdForm : dateLe inp.contractFormationDate inp.claimDate = true)
    (hTrig : m28OneYearTriggerDate inp = some trigger)
    (hValidTrig : isValidSimpleDate trigger = true)
    (hOrdTrig : dateLe inp.contractFormationDate trigger = true ∧ dateLe trigger inp.claimDate = true)
    (hCov : nextBusinessDayCalendarStatus (addCalendarYears trigger 1) = .verified2020_2035)
    (hExp : dateLe inp.claimDate (nextBusinessDay (addCalendarYears trigger 1)) = false)
    (hEve : dateLe inp.claimDate (latestReadingBusinessDay (addCalendarYears trigger 1)) = false) :
    (evalExcessiveExploitationM28 inp).status = .viol ∧
    "tbk6098_m28_2_one_year_forfeiture_expired" ∈
      (evalExcessiveExploitationM28 inp).violations := by
  unfold evalExcessiveExploitationM28
  simp only [hPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [hValidForm, hValidClaim, hOrdForm, hTrig, hValidTrig, hOrdTrig.1, hOrdTrig.2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hv1 : evalM28DeadlineBound inp.claimDate (addCalendarYears trigger 1)
      "tbk6098_m28_2_one_year_forfeiture_expired" =
      Verdict.mkViol "tbk6098_m28_2_one_year_forfeiture_expired" := by
    simp [evalM28DeadlineBound, hExp, hEve, hCov]
  rw [hv1]
  have h5ne := evalM28DeadlineBound_ne_conf inp.claimDate
    (addCalendarYears inp.contractFormationDate 5) "tbk6098_m28_2_five_year_forfeiture_expired"
  cases h5 : (evalM28DeadlineBound inp.claimDate (addCalendarYears inp.contractFormationDate 5)
      "tbk6098_m28_2_five_year_forfeiture_expired").status
  · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
      simp [Verdict.andAll, Verdict.and, h5, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
      simp [Verdict.andAll, Verdict.and, h5, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
      simp [Verdict.andAll, Verdict.and, h5, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · exact absurd h5 h5ne

/-- TBK m. 28/2 + TBK m. 93 somut 5 yillik hak dusurucu sure ust siniri: gecerli/sirali
    tarihlerde ve 2020-2035 dini tatil takvimi kapsaminda (`verified2020_2035`) tatil-uzamali
    5 takvim yili gecmisse, 1 yillik tetikleyici tarih bilinmese dahi istem kesin `.viol` doner. -/
theorem tbk_m28_2_five_year_expired_bars_remedy
    (inp : ExcessiveExploitationInputM28)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.contractFormationDate = true)
    (hValidForm : isValidSimpleDate inp.contractFormationDate = true)
    (hValidClaim : isValidSimpleDate inp.claimDate = true)
    (hOrdForm : dateLe inp.contractFormationDate inp.claimDate = true)
    (hCov : nextBusinessDayCalendarStatus (addCalendarYears inp.contractFormationDate 5) = .verified2020_2035)
    (hExp : dateLe inp.claimDate (m28FiveYearDeadline inp) = false)
    (hEve : dateLe inp.claimDate (latestReadingBusinessDay (addCalendarYears inp.contractFormationDate 5)) = false) :
    (evalExcessiveExploitationM28 inp).status = .viol ∧
    "tbk6098_m28_2_five_year_forfeiture_expired" ∈
      (evalExcessiveExploitationM28 inp).violations := by
  unfold evalExcessiveExploitationM28
  simp only [hPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [hValidForm, hValidClaim, hOrdForm, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hv5 : evalM28DeadlineBound inp.claimDate (addCalendarYears inp.contractFormationDate 5)
      "tbk6098_m28_2_five_year_forfeiture_expired" =
      Verdict.mkViol "tbk6098_m28_2_five_year_forfeiture_expired" := by
    unfold m28FiveYearDeadline at hExp
    simp [evalM28DeadlineBound, hExp, hEve, hCov]
  rw [hv5]
  cases htr : m28OneYearTriggerDate inp
  · cases inp.obviousDisproportion <;>
      cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
      simp [Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  · rename_i trigger
    dsimp only
    have h1ne :
        (if !isValidSimpleDate trigger then
          Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_trigger_date")
         else if !(dateLe inp.contractFormationDate trigger && dateLe trigger inp.claimDate) then
          Verdict.mkUndet (.missingFact "tbk6098_m28_2_inconsistent_trigger_chronology")
         else evalM28DeadlineBound inp.claimDate (addCalendarYears trigger 1)
          "tbk6098_m28_2_one_year_forfeiture_expired").status ≠ .conf := by
      split
      · simp [Verdict.mkUndet]
      · split
        · simp [Verdict.mkUndet]
        · exact evalM28DeadlineBound_ne_conf _ _ _
    simp only [Verdict.andAll, List.foldl, Verdict.and]
    cases h1s :
        (if !isValidSimpleDate trigger then
          Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_trigger_date")
         else if !(dateLe inp.contractFormationDate trigger && dateLe trigger inp.claimDate) then
          Verdict.mkUndet (.missingFact "tbk6098_m28_2_inconsistent_trigger_chronology")
         else evalM28DeadlineBound inp.claimDate (addCalendarYears trigger 1)
          "tbk6098_m28_2_one_year_forfeiture_expired").status
    · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
    · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
    · cases inp.obviousDisproportion <;> cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
    · exact absurd h1s h1ne

/-- TBK m. 28/2 + 2429 dini tatil takvimi kapsam siniri: ham son gun 2020-2035 dini tatil
    takvimi disindaysa (`outOfReligiousCalendarRange`), asim halinde sahte hak dusumu `.viol`
    uretilmez; `evalM28DeadlineBound` `.undet` ve kapsam-disi kaydi doner. -/
theorem tbk_m28_2_out_of_religious_calendar_range_no_false_forfeiture
    (claimDate rawDeadline : SimpleDate) (code : String)
    (hOut : nextBusinessDayCalendarStatus rawDeadline = .outOfReligiousCalendarRange)
    (hAfter : dateLe claimDate (nextBusinessDay rawDeadline) = false) :
    (evalM28DeadlineBound claimDate rawDeadline code).status = .undet ∧
    (evalM28DeadlineBound claimDate rawDeadline code).violations = [] := by
  cases hEve : dateLe claimDate
      (latestReadingBusinessDay rawDeadline) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, Verdict.mkUndet, evalM28DeadlineBound, hAfter, hOut, Verdict.mkUndet]

/-- TBK m. 28/2 tarih gecerliligi ve kronolojik tutarlilik guvencesi:
    gecersiz takvim tarihi (`isValidSimpleDate = false`), kurulus oncesi talep
    (`claimDate < contractFormationDate`) veya celiskili tetikleyici sirasi
    (`trigger < formation` veya `claimDate < trigger`) hicbir durumda `.sat` uretmez. -/
theorem tbk_m28_2_invalid_or_inconsistent_dates_never_sat
    (inp : ExcessiveExploitationInputM28)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.contractFormationDate = true)
    (hBad : isValidSimpleDate inp.contractFormationDate = false ∨
            isValidSimpleDate inp.claimDate = false ∨
            dateLe inp.contractFormationDate inp.claimDate = false ∨
            (∃ t, m28OneYearTriggerDate inp = some t ∧
              (isValidSimpleDate t = false ∨
               dateLe inp.contractFormationDate t = false ∨
               dateLe t inp.claimDate = false))) :
    (evalExcessiveExploitationM28 inp).status ≠ .sat := by
  unfold evalExcessiveExploitationM28
  simp only [hPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hBad with hvf | hvc | hof | ⟨t, htr, hbt⟩
  · simp [hvf, Verdict.mkUndet]
  · simp [hvc, Verdict.mkUndet]
  · cases isValidSimpleDate inp.contractFormationDate <;>
      cases isValidSimpleDate inp.claimDate <;>
      simp [hof, Verdict.mkUndet]
  · cases hv : (isValidSimpleDate inp.contractFormationDate && isValidSimpleDate inp.claimDate)
    · simp [Verdict.mkUndet]
    · cases ho : dateLe inp.contractFormationDate inp.claimDate
      · simp [Verdict.mkUndet]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, htr]
        have hv1 :
            (if !isValidSimpleDate t then
              Verdict.mkUndet (.missingFact "tbk6098_m28_2_invalid_trigger_date")
             else if !(dateLe inp.contractFormationDate t && dateLe t inp.claimDate) then
              Verdict.mkUndet (.missingFact "tbk6098_m28_2_inconsistent_trigger_chronology")
             else evalM28DeadlineBound inp.claimDate (addCalendarYears t 1)
              "tbk6098_m28_2_one_year_forfeiture_expired").status = .undet := by
          rcases hbt with h1 | h2 | h3
          · simp [h1, Verdict.mkUndet]
          · cases isValidSimpleDate t <;> simp [h2, Verdict.mkUndet]
          · cases isValidSimpleDate t <;> simp [h3, Verdict.mkUndet]
        simp only [Verdict.andAll, List.foldl, Verdict.and]
        rw [hv1]
        cases (evalM28DeadlineBound inp.claimDate (addCalendarYears inp.contractFormationDate 5)
            "tbk6098_m28_2_five_year_forfeiture_expired").status <;>
          cases inp.obviousDisproportion <;>
          cases inp.exploitedDistressThoughtlessnessOrInexperience <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- TBK m. 28/1-2 acik doku korunumu: gecerli ve sirali tarihlerde hem 1 yillik hem 5 yillik
    tatil-uzamali takvim sinirlari icindeyken acik oransizlik `.unknown` kalmissa (ve yararlanma
    unsuru `.no` degilse) sonuc `.undet` korunur. -/
theorem tbk_m28_unknown_disproportion_stays_undet
    (inp : ExcessiveExploitationInputM28)
    (hPost : dateLe ⟨2012, 7, 1⟩ inp.contractFormationDate = true) (trigger : SimpleDate)
    (hValidForm : isValidSimpleDate inp.contractFormationDate = true)
    (hValidClaim : isValidSimpleDate inp.claimDate = true)
    (hOrdForm : dateLe inp.contractFormationDate inp.claimDate = true)
    (hTrig : m28OneYearTriggerDate inp = some trigger)
    (hValidTrig : isValidSimpleDate trigger = true)
    (hOrdTrig : dateLe inp.contractFormationDate trigger = true ∧ dateLe trigger inp.claimDate = true)
    (h1 : dateLe inp.claimDate (nextBusinessDay (addCalendarYears trigger 1)) = true)
    (h5 : dateLe inp.claimDate (m28FiveYearDeadline inp) = true)
    (hDisp : inp.obviousDisproportion = .unknown)
    (hExpl : inp.exploitedDistressThoughtlessnessOrInexperience ≠ .no) :
    (evalExcessiveExploitationM28 inp).status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk28_acik_oransizlik") ∈
      (evalExcessiveExploitationM28 inp).uncertain := by
  unfold evalExcessiveExploitationM28
  simp only [hPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold m28FiveYearDeadline at h5
  simp only [hValidForm, hValidClaim, hOrdForm, hTrig, hValidTrig, hOrdTrig.1, hOrdTrig.2,
    evalM28DeadlineBound, h1, h5, hDisp, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases he : inp.exploitedDistressThoughtlessnessOrInexperience
  · simp [Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · exact absurd he hExpl
  · simp [Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-! #### 4 ortogonal yorum koordinati icin duyarlilik taniklari ve 16-okuma degismezi -/

/-- Duyarlilik tanigi 1 (`merchantStrictIncorporationM21`): tacirler arasinda icerigi ogrenme
    imkani saglanmis ve kabul edilmis, icerigi hakkaniyete uygun fakat acikca bildirilmemis
    olagan ticari standart sartta siki okuma `.viol`, TTK m. 18/2 basiretli tacir okumasi `.sat` uretir. -/
theorem sensitivity_merchantStrictIncorporationM21 :
    (evalContractClause ⟨true,  true, true, true⟩ witnessMerchantRoutineCommercialGik).status = .viol ∧
    (evalContractClause ⟨false, true, true, true⟩ witnessMerchantRoutineCommercialGik).status = .sat := by
  decide

/-- Duyarlilik tanigi 2 (`consumer6502LexSpecialis`): tuketici sozlesmesinde munferit muzakere
    olgu durumu `.unknown` iken 6502 m. 5/3 ispat yuku sonucu `.viol` / `.undet` cevirir. -/
theorem sensitivity_consumer6502LexSpecialis :
    (evalContractClause ⟨true, true,  true, true⟩ witnessConsumerBurdenOfProof).status = .viol ∧
    (evalContractClause ⟨true, false, true, true⟩ witnessConsumerBurdenOfProof).status = .undet := by
  decide

/-- Duyarlilik tanigi 3 (`serviceContractM115_2Strict`): hizmet sozlesmesinde isci lehine hafif
    kusur sorumsuzlugu kaydinda lafzi okuma `.viol`, amacsal okuma `.sat` uretir. -/
theorem sensitivity_serviceContractM115_2Strict :
    (evalContractClause ⟨true, true, true,  true⟩ witnessEmployeeSlightNegligenceWaiver).status = .viol ∧
    (evalContractClause ⟨true, true, false, true⟩ witnessEmployeeSlightNegligenceWaiver).status = .sat := by
  decide

/-- Duyarlilik tanigi 4 (`gikContentControlOpenTexture`): m. 25 / m. 5 durustluk takdiri `.unknown`
    iken acik doku koruyucu okuma `.undet`, karsi-okuma `.sat` uretir. -/
theorem sensitivity_gikContentControlOpenTexture :
    (evalContractClause ⟨true, true, true, true⟩  witnessGikOpenTexture).status = .undet ∧
    (evalContractClause ⟨true, true, true, false⟩ witnessGikOpenTexture).status = .sat := by
  decide

/-- NC25 yalitim dogrulamasi: `witnessUnnotifiedAdverseGik` tum 16 okumada yalniz acik bildirim
    eksikligi nedeniyle `.viol` olur; yalniz `explicitlyDisclosedAtFormation := .yes` yapildiginda
    tum 16 okumada `.sat` doner. -/
theorem witness_nc25_isolated_to_explicit_disclosure :
    ∀ r ∈ allContractReadings,
      (evalContractClause r witnessUnnotifiedAdverseGik).status = .viol ∧
      (evalContractClause r
        { witnessUnnotifiedAdverseGik with
          standardTerm := { witnessUnnotifiedAdverseGik.standardTerm with
            explicitlyDisclosedAtFormation := .yes } }).status = .sat := by
  intro r _
  rcases r with ⟨m, c, s, o⟩
  cases m <;> cases c <;> cases s <;> cases o <;> decide

/-- 16 okumanin tamaminda evrensel degismez: agir kusur sorumsuzlugu (TBK m. 115/1) ve
    olagan sektor teamulu olmayan bildirilmemis aleyhe GIK (TBK m. 21/1) tacirler arasinda dahi
    her okumada `.viol` olur. -/
theorem all_16_readings_reject_gross_negligence_and_unnotified_gik :
    ∀ r ∈ allContractReadings,
      (evalContractClause r witnessMerchantGrossNegligenceWaiver).status = .viol ∧
      (evalContractClause r witnessUnnotifiedAdverseGik).status = .viol := by
  intro r _
  rcases r with ⟨m, c, s, o⟩
  cases m <;> cases c <;> cases s <;> cases o <;> decide

/-- Tum kabul edilen okumalarda (`isAdmissibleContractReading = true`, `r_prudentMerchant` dahil)
    tacirler arasi TBK m. 25 acik doku tanigi `.undet` kalir ve `tbk25_tkhk5_durustluk_dengesizlik`
    gerekcesini korur; tekil sozlesme tuketici haksiz sarti ise `.viol` olur. -/
theorem all_admissible_readings_preserve_gik_open_texture :
    ∀ r ∈ allContractReadings, isAdmissibleContractReading r = true →
      (evalContractClause r witnessGikOpenTexture).status = .undet ∧
      UncertaintyItem.openTexture (.custom "tbk25_tkhk5_durustluk_dengesizlik") ∈
        (evalContractClause r witnessGikOpenTexture).uncertain ∧
      (evalContractClause r witnessConsumerSingleContractUnfair).status = .viol := by
  intro r _ hadm
  rcases r with ⟨m, c, s, o⟩
  cases m <;> cases c <;> cases s <;> cases o <;>
    simp [isAdmissibleContractReading] at hadm <;> decide

/-! ### 10. Derleme-zamani `example` regresyon ve pozitif ikiz kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC24): tacirler arasinda munferiden muzakere edilmis agir kusur sorumsuzlugu `.viol`. -/
example : (evalContractClause r_prudentMerchant witnessMerchantGrossNegligenceWaiver).status = .viol := by
  decide

/-- Pozitif ikiz (NC25): bildirilmemis aleyhe standart sart (matbu muzakere kaydina karsin) `.viol`. -/
example : (evalContractClause r_prudentMerchant witnessUnnotifiedAdverseGik).status = .viol := by
  decide

/-- TBK m. 115/3 ornegi: izinle yurutulen uzmanlik hizmetinde hafif kusur sorumsuzlugu `.viol`,
    agir kusurda ise yalniz m. 115/1 kodu uretilir. -/
example :
    let cSlight : ContractClauseCase :=
      { counterpartyRole := .merchant
        nonLiabilityM115 :=
          { isPriorAgreement := true
            faultScope := .slightNegligence
            isLicensedSpecialistService := true } }
    let cGross : ContractClauseCase :=
      { counterpartyRole := .merchant
        nonLiabilityM115 :=
          { isPriorAgreement := true
            faultScope := .grossNegligence
            isLicensedSpecialistService := true } }
    (evalContractClause r_prudentMerchant cSlight).status = .viol ∧
    "tbk6098_m115_3_licensed_specialist_slight_negligence_void" ∈
      (evalContractClause r_prudentMerchant cSlight).violations ∧
    "tbk6098_m115_3_licensed_specialist_slight_negligence_void" ∉
      (evalContractClause r_prudentMerchant cGross).violations := by
  decide

/-- TBK m. 28/2 + TBK m. 93 somut takvim sinirlari ve gecersiz/celiskili tarih regresyonu:
    - Artik yil (29 Subat 2024 + 1 yil = 28 Subat 2025): 28 Subat 2025 suresinde, 1 Mart 2025 gecmis.
    - TBK m. 93 tatil uzamasi: 23 Nisan 2024 ogrenme -> 23 Nisan 2025 resmi tatil -> 24 Nisan 2025 `.sat`, 25 Nisan 2025 `.viol`.
    - TBK m. 93 hafta sonu uzamasi (5 yil): 10 Mayis 2020 + 5 yil = 10 Mayis 2025 (Cumartesi) -> 12 Mayis 2025 (Pazartesi) `.sat`, 13 Mayis 2025 `.viol`.
    - Kurulus oncesi talep, ogrenme oncesi talep, gecersiz tarih (30 Subat) ve kurulus oncesi ogrenme asla `.sat` olmaz. -/
example :
    let leapBase : ExcessiveExploitationInputM28 :=
      { obviousDisproportion := .yes
        exploitedDistressThoughtlessnessOrInexperience := .yes
        cause := .thoughtlessnessOrInexperience
        contractFormationDate := ⟨2024, 1, 10⟩
        learningDate := some ⟨2024, 2, 29⟩
        claimDate := ⟨2025, 2, 28⟩ }
    let leapLate : ExcessiveExploitationInputM28 := { leapBase with claimDate := ⟨2025, 3, 1⟩ }
    let holidayBase : ExcessiveExploitationInputM28 :=
      { obviousDisproportion := .yes
        exploitedDistressThoughtlessnessOrInexperience := .yes
        cause := .thoughtlessnessOrInexperience
        contractFormationDate := ⟨2024, 4, 1⟩
        learningDate := some ⟨2024, 4, 23⟩
        claimDate := ⟨2025, 4, 24⟩ }
    let holidayLate : ExcessiveExploitationInputM28 := { holidayBase with claimDate := ⟨2025, 4, 25⟩ }
    let distressFiveYrWeekendOk : ExcessiveExploitationInputM28 :=
      { obviousDisproportion := .yes
        exploitedDistressThoughtlessnessOrInexperience := .yes
        cause := .distress
        contractFormationDate := ⟨2020, 5, 10⟩
        distressEndedDate := some ⟨2025, 4, 1⟩
        claimDate := ⟨2025, 5, 12⟩ }
    let distressFiveYrLate : ExcessiveExploitationInputM28 :=
      { distressFiveYrWeekendOk with claimDate := ⟨2025, 5, 13⟩ }
    let claimBeforeForm : ExcessiveExploitationInputM28 :=
      { leapBase with learningDate := some ⟨2024, 2, 1⟩, claimDate := ⟨2024, 1, 9⟩ }
    let claimBeforeLearn : ExcessiveExploitationInputM28 :=
      { leapBase with learningDate := some ⟨2024, 2, 1⟩, claimDate := ⟨2024, 1, 11⟩ }
    let invalidFeb30 : ExcessiveExploitationInputM28 :=
      { leapBase with learningDate := some ⟨2024, 2, 1⟩, claimDate := ⟨2024, 2, 30⟩ }
    let learnBeforeForm : ExcessiveExploitationInputM28 :=
      { leapBase with contractFormationDate := ⟨2024, 2, 1⟩, learningDate := some ⟨2024, 1, 10⟩, claimDate := ⟨2024, 3, 1⟩ }
    (evalExcessiveExploitationM28 leapBase).status = .sat ∧
    (evalExcessiveExploitationM28 leapLate).status = .viol ∧
    "tbk6098_m28_2_one_year_forfeiture_expired" ∈
      (evalExcessiveExploitationM28 leapLate).violations ∧
    (evalExcessiveExploitationM28 holidayBase).status = .sat ∧
    (evalExcessiveExploitationM28 holidayLate).status = .viol ∧
    (evalExcessiveExploitationM28 distressFiveYrWeekendOk).status = .sat ∧
    (evalExcessiveExploitationM28 distressFiveYrLate).status = .viol ∧
    "tbk6098_m28_2_five_year_forfeiture_expired" ∈
      (evalExcessiveExploitationM28 distressFiveYrLate).violations ∧
    (evalExcessiveExploitationM28 claimBeforeForm).status = .undet ∧
    (evalExcessiveExploitationM28 claimBeforeLearn).status = .undet ∧
    (evalExcessiveExploitationM28 invalidFeb30).status = .undet ∧
    (evalExcessiveExploitationM28 learnBeforeForm).status = .undet ∧
    -- 2020-2035 dini tatil takvimi kapsami disi (4 Haziran 2019 Ramazan Bayrami -> 7 Haziran 2019 talebi)
    (evalExcessiveExploitationM28 {
      obviousDisproportion := .yes
      exploitedDistressThoughtlessnessOrInexperience := .yes
      cause := .thoughtlessnessOrInexperience
      contractFormationDate := ⟨2018, 1, 10⟩
      learningDate := some ⟨2018, 6, 4⟩
      claimDate := ⟨2019, 6, 7⟩
    }).status = .undet ∧
    (evalExcessiveExploitationM28 {
      obviousDisproportion := .yes
      exploitedDistressThoughtlessnessOrInexperience := .yes
      cause := .thoughtlessnessOrInexperience
      contractFormationDate := ⟨2014, 6, 4⟩
      learningDate := some ⟨2019, 1, 10⟩
      claimDate := ⟨2019, 6, 7⟩
    }).status = .undet := by
  decide

/-- TBK m. 138/1 ornegi: tum 4 kosul saglandiginda `.sat`, surekli edimde fesih, ani edimde donme. -/
example :
    let hInst : HardshipInputM138 :=
      { unforeseeableExtraordinaryEvent := .yes
        notCausedByDebtor := .yes
        excessivelyOnerousContraryToGoodFaith := .yes
        performanceState := .performedWithReservation
        isForeignCurrencyDebt := true
        isContinuousPerformance := false }
    let hCont : HardshipInputM138 := { hInst with isContinuousPerformance := true }
    (evalHardshipM138 hInst).status = .sat ∧
    hardshipFallbackRemedy hInst = .rescissionDonme ∧
    hardshipFallbackRemedy hCont = .terminationFesih := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalM28DeadlineBound ⟨2026, 10, 28⟩ ⟨2026, 10, 28⟩ "exp").status = .sat ∧
    (evalM28DeadlineBound ⟨2026, 10, 30⟩ ⟨2026, 10, 28⟩ "exp").status = .undet ∧
    (evalM28DeadlineBound ⟨2026, 11, 2⟩ ⟨2026, 10, 28⟩ "exp").status = .viol ∧
    (evalM28DeadlineBound ⟨2026, 3, 23⟩ ⟨2026, 3, 19⟩ "exp").status = .undet := by
  decide

end TrLaw.Reasoning.ContractsObligationsDefeasible

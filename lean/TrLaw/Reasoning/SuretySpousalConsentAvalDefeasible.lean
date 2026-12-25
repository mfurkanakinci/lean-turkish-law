/-
  TrLaw/Reasoning/SuretySpousalConsentAvalDefeasible.lean
  6098 sayili Turk Borclar Kanunu (TBK m. 583/1-3, m. 584/1-3 [6455/77],
  m. 585/1-3, m. 590/1, m. 603), 4721 sayili Turk Medeni Kanunu (TMK m. 9-15),
  6102 sayili Turk Ticaret Kanunu (TTK m. 670, m. 700-702, m. 794/2),
  2797 sayili Yargitay Kanunu (m. 45/5) ve Yargitay IBBGK 20.4.2018, E. 2017/4,
  K. 2018/5 uzerinde nitelikli yazili sekil, el yazisi kosulu, es rizasi ve ticari
  muafiyetler, kisisel guvencelere genisletme, kambiyo senedinde aval ve adi kefalet /
  acigin kapatilmasi kefaletinde tartisma, rehin ve vade defileri modeli (Lean 4,
  sifir Mathlib, yalniz standart cekirdek aksiyomlari).

  Dort alt sistem:
    1. Nitelikli yazili sekil ve el yazisi unsurlari (6098 TBK m. 583/1-3):
       yazili sekil, azami miktar, takvim-gecerli kefalet tarihi ve bunlarin kefilin
       kendi el yazisiyla yazilmasi; muteselsil kefalette sifatin el yazisiyla
       belirtilmesi (eksikliginde muteselsil kefalet her okumada gecersiz, adi kefalete
       donusum koordinati parametrik ve bilgi-monoton); m. 583/2 c. 1 ozel yetki ve
       kefalet vaadi; m. 583/2 c. 2 sorumlulugun belirli miktarla sinirlandirilmasi
       anlasmasi (yazili sekil); m. 583/3 sorumlulugu artiran sonradan degisiklikler.
    2. Es rizasi, zamanlama ve kanuni ticari/kooperatif muafiyetleri (6098 TBK m. 584/1-3):
       evli gercek kisi, mahkeme ayrilik karari ve yasal ayri yasama hakki istisnalari;
       sozlesmenin kurulmasindan once veya en gec kurulma aninda yazili riza (ayni gunde
       dahi sonradan icazet gecersiz, zamanlama belirsizse `.undet`); m. 584/2 sorumlulugu
       agirlastirmayan degisiklik muafiyeti ve guvencede onemli azalma acik dokusu;
       m. 584/3 ticari isletme/sirket (baglanti sarti zorunlu), esnaf/sanatkar, 5570 ve
       kooperatif kredi muafiyetleri (medeni durum `.unknown` iken dahi kesin muafiyet `.sat`).
    3. Diger kisisel guvenceler vs. kambiyo senedinde aval (4721 TMK m. 9-15,
       6098 TBK m. 603, 6102 TTK m. 670, m. 700-702, m. 794/2, Yargitay IBBGK 20.4.2018
       E. 2017/4 K. 2018/5): gercek kisilerin baska ad altindaki kisisel guvencelerine
       (garanti sozlesmesi, borca katilma) m. 583/584/ehliyet uzatimi ve birlesik girdi
       tutarlilik/celiski denetimi; kambiyo senedinde avalin TTK m. 700 tam/kismi kapsam,
       m. 701 sekli (on yuzde muhatap/duzenleyen disi yalin imza m. 701/3, belirsiz veya
       bos lehtarin duzenleyen sayilmasi m. 701/4, senet tarihinden onceki avalde acik
       police/kronoloji incelemesi `.undet`), m. 702/1 aynen sorumluluk, m. 702/2 sekil
       disi gecersizliklerden bagimsizlik, m. 702/3 odeme sonrasi haklarin iktisabi,
       m. 794/2 cekte muhatabin aval yasagi ve 2797 m. 45/5 uyarinca baglayici IBBGK 2018/5
       altinda TBK m. 584 es rizasina tabi olmamasi.
    4. Adi kefalet ve acigin kapatilmasi kefaletinde tartisma, rehin ve vade defileri
       (6098 TBK m. 585/1-3 & m. 590/1): olagan adi kefalette dort istisna ve rehin defi;
       acigin kapatilmasi kefaletinde (m. 585/3) kesin aciz belgesi, Turkiye'de takibin
       imkansizligi ve konkordatonun kesinlesmesi ile sozlesmesel oncelik kaydi; iflas
       halinde dahi belirlenen vadeden once kefile takip yasagi (m. 590/1).
-/

import TrLaw.TextReader
import TrLaw.Temporal
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible

open TrLaw.Iyuk
open TrLaw.Reasoning.Verdict

/-! ### 0. Takvim dogrulama, sozluksel kronoloji ve uc degerli mantik yardimcilari -/

/-- Takvim tarihi gecerliligi: sifir yili reddedilir (`1 ≤ d.year`) ve Miladi ay/gun
    sinirlari `TextReader.isValidCalendarDate` ile denetlenir. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Opsiyonel tarih icin takvim gecerliligi. -/
def optDateValid : Option SimpleDate → Bool
  | none   => true
  | some d => isValidSimpleDate d

/-- Saf sozluksel tarih siralamasi (`(a.year, a.month, a.day) ≤ (b.year, b.month, b.day)`).
    1970 oncesi tarihlerde `toEpochDay` tabanli sifira sikistirma hatasina dusmez. -/
def lexDateLe (a b : SimpleDate) : Bool :=
  a.year < b.year ||
  (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day ≤ b.day)))

/-- Saf sozluksel kesin kucukluk (`(a.year, a.month, a.day) < (b.year, b.month, b.day)`). -/
def lexDateLt (a b : SimpleDate) : Bool :=
  a.year < b.year ||
  (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day < b.day)))

/-- Bos veya yalniz bosluk karakterlerinden olusan dizgi denetimi. -/
def isBlankLabel (s : String) : Bool :=
  s.toList.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Uc degerli mantik baglaci (Kleene `and`). -/
def triAnd : TriBool → TriBool → TriBool
  | .no, _        => .no
  | _, .no        => .no
  | .yes, .yes    => .yes
  | _, _          => .unknown

/-- Uc degerli mantik ayrimi (Kleene `or`). -/
def triOr : TriBool → TriBool → TriBool
  | .yes, _       => .yes
  | _, .yes       => .yes
  | .no, .no      => .no
  | _, _          => .unknown

/-- Uc degerli olguyu `Verdict` degerine ceviren yardimci. -/
def triToVerdict (missingCode violCode : String) : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol violCode
  | .unknown => Verdict.mkUndet (.missingFact missingCode)

/-! ### 1. Parametrik yorum uzayi (`2^4 = 16` okuma) ve kurumsal baglayicilik (`2797 m. 45/5`) -/

/-- Parametrik yorum uzayindaki dort ortogonal koordinatin adlandirilmis kokeni. -/
inductive ReadingCoordinate where
  | r1_avalSubjectToTbkM584SpousalConsent
  | r2_missingJointHandwritingConvertsToSimple
  | r3_tbkM603ExtendsToNaturalPersonGuarantee
  | r4_m584_2SecurityReductionOpenTexture
  deriving DecidableEq, Repr

/-- Her yorum koordinatinin normatif kokeni (`PremiseKind`):
    - R1 (`aval` ve `TBK m. 584` iliskisi): `2797 sayili Yargitay Kanunu m. 45/5`
      uyarinca baglayici `Yargitay IBBGK 20.4.2018, E. 2017/4, K. 2018/5` kararindan
      kaynaklanan kurumsal (`PremiseKind.institutional`) oncul.
    - R2 (muteselsil sifatta el yazisi eksikliginde adi kefalete donusum): `TBK m. 583/1`
      ile `TBK m. 27/2` kismi hukumsuzluk / tahvil iliskisine dair yorumsal oncul.
    - R3 (`TBK m. 603` kisisel guvence uzatimi): dogrudan kanun lafzindan kaynaklanan
      metinsel oncul.
    - R4 (`TBK m. 584/2` guvencelerin onemli olcude azalmasi): acik dokulu normatif
      standart oldugundan yorumsal oncul. -/
def coordinatePremiseKind : ReadingCoordinate → PremiseKind
  | .r1_avalSubjectToTbkM584SpousalConsent     => .institutional
  | .r2_missingJointHandwritingConvertsToSimple => .interpretive
  | .r3_tbkM603ExtendsToNaturalPersonGuarantee => .textual
  | .r4_m584_2SecurityReductionOpenTexture     => .interpretive

/-- Baglayici icthadi birlestirme karari kurumsal oncul kaydi. -/
structure BindingPrecedentPremise where
  court                 : String
  decisionDate          : SimpleDate
  esNo                  : String
  kararNo               : String
  statutoryBindingBasis : String
  premiseKind           : PremiseKind
  deriving DecidableEq, Repr

/-- Yargitay IBBGK 20.4.2018, E. 2017/4, K. 2018/5 (2797 m. 45/5 uyarinca baglayici). -/
def bindingIbbgk2018Premise : BindingPrecedentPremise :=
  { court                 := "Yargitay_IBBGK"
    decisionDate          := ⟨2018, 4, 20⟩
    esNo                  := "2017/4"
    kararNo               := "2018/5"
    statutoryBindingBasis := "2797_m45_5"
    premiseKind           := .institutional }

/-- Kefalet, es rizasi ve aval alaninda 4 ortogonal yorum koordinati (`2^4 = 16` okuma). -/
structure SuretyAvalReading where
  /-- R1 (`PremiseKind.institutional`, `2797 m. 45/5` & `Yargitay IBBGK 20.4.2018 E.2017/4 K.2018/5`):
      `false`: baglayici pozitif hukuk (avalde TBK m. 584 es rizasi aranmaz).
      `true`: 2018 oncesi tarihsel doktrin karsi-okumasi (kabul edilmez). -/
  avalSubjectToTbkM584SpousalConsent     : Bool
  /-- R2 (`PremiseKind.interpretive`, `TBK m. 583/1` & `TBK m. 27/2`):
      Diger tum `m. 583/1` yazili ve el yazisi unsurlari tam olan muteselsil kefalette
      yalniz muteselsil sifatin el yazisi eksikse:
      `false`: siki sekil okumasi (tum kefalet gecersiz).
      `true`: tahvil / kismi gecerlilik okumasi (muteselsil kefalet gecersiz kalir,
      fakat adi kefalet ayakta kalir; taban unsurlar belirsizse `.undet` korunur). -/
  missingJointHandwritingConvertsToSimple : Bool
  /-- R3 (`PremiseKind.textual`, `6098 TBK m. 603`):
      `true`: kanun lafzi geregi gercek kisilerin baska ad altindaki kisisel guvencelerine
      (garanti sozlesmesi, borca katilma) m. 583/584/ehliyet uygulanir.
      `false`: m. 603'u yok sayan kabul edilmez karsi-okuma. -/
  tbkM603ExtendsToNaturalPersonGuarantee : Bool
  /-- R4 (`PremiseKind.interpretive`, `6098 TBK m. 584/2`):
      `true`: "guvencelerin onemli olcude azalmasi" `.unknown` kaldiginda acik doku
      (`OpenTextureReason.custom "tbk584_2_guvence_onemli_azalma"`) korunur.
      `false`: acik dokuyu kapatan kabul edilmez karsi-okuma. -/
  m584_2SecurityReductionOpenTexture     : Bool
  deriving DecidableEq, Repr

/-- Baglayici pozitif hukuk ana okumasi (`Yargitay IBBGK 2018/5`, siki m. 583/1, m. 603 aktif,
    m. 584/2 acik doku korunur). -/
def r_bindingIbbgk2018 : SuretyAvalReading := ⟨false, false, true, true⟩

/-- Baglayici pozitif hukuk + muteselsil el yazisi eksikliginde adi kefalete donusum okumasi. -/
def r_bindingIbbgk2018_simpleConversion : SuretyAvalReading := ⟨false, true, true, true⟩

/-- 2018 oncesi tarihsel doktrin okumasi (TBK m. 603'un avale de es rizasi getirdigini
    savunan, IBBGK 2018/5 + 2797 m. 45/5 ile gecersiz kilinmis kabul edilmez okuma). -/
def r_pre2018DoctrinalExtension : SuretyAvalReading := ⟨true, false, true, true⟩

/-- Tum 16 okumanin deterministik listesi. -/
def allSuretyAvalReadings : List SuretyAvalReading :=
  [false, true].flatMap fun r1 =>
    [false, true].flatMap fun r2 =>
      [false, true].flatMap fun r3 =>
        [false, true].map fun r4 =>
          ⟨r1, r2, r3, r4⟩

/-- Pozitif hukuk cercevesinde kabul edilen okumalar:
    `2797 m. 45/5` baglayici IBBGK 2018/5 (`avalSubjectToTbkM584SpousalConsent = false`),
    `TBK m. 603` metni ve `TBK m. 584/2` acik doku korunumu zorunludur. -/
def isAdmissibleReading (r : SuretyAvalReading) : Bool :=
  (!r.avalSubjectToTbkM584SpousalConsent) &&
  r.tbkM603ExtendsToNaturalPersonGuarantee &&
  r.m584_2SecurityReductionOpenTexture

/-- Yalniz aval ekseni uzerinde `2797 m. 45/5` baglayici kabul edilebilirlik yuklemi. -/
def isAdmissibleAvalAxis (r : SuretyAvalReading) : Bool :=
  !r.avalSubjectToTbkM584SpousalConsent

/-! ### 2. Alt Sistem 1: Nitelikli yazili sekil ve el yazisi kosullari (`6098 TBK m. 583/1-3`) -/

/-- 6098 TBK m. 583 kapsamindaki hukuki islem turu. -/
inductive SuretyActKind where
  /-- m. 583/1: Kefalet sozlesmesi. -/
  | suretyContract
  /-- m. 583/2 c. 1: Kendi adina kefil olma konusunda ozel yetki verilmesi. -/
  | specialPowerOfAttorneyToActAsSurety
  /-- m. 583/2 c. 1: Diger tarafa veya ucuncu kisiye kefil olma vaadi. -/
  | promiseToBecomeSurety
  /-- m. 583/2 c. 2: Kefilin sorumlulugunu borcun belirli bir miktariyla sinirlandirma anlasmasi. -/
  | limitLiabilityToFixedAmount
  /-- m. 583/3: Kefalet sozlesmesinde sonradan yapilan degisiklik. -/
  | subsequentAmendment
  deriving DecidableEq, Repr

/-- Kefalet turu (`adi kefalet`, `muteselsil kefalet`, `acigin kapatilmasi kefaleti`). -/
inductive SuretyType where
  | simpleSurety
  | jointSurety
  | lossGuarantee
  deriving DecidableEq, Repr

/-- 6098 TBK m. 583/1-3 sekil denetimi girdisi.
    Tum sonuc belirleyici `TriBool` olgu alanlari `.unknown` varsayilan degerindedir. -/
structure SuretyFormInputM583 where
  actKind                     : SuretyActKind := .suretyContract
  suretyType                  : SuretyType := .simpleSurety
  /-- m. 583/3: Sonradan degisiklik kefilin sorumlulugunu artiriyor mu? -/
  amendmentIncreasesLiability : TriBool := .unknown
  /-- m. 583/1 & m. 583/2 c. 2: Yazili sekil (kefilin imzasini tasiyan yazili belge). -/
  inWriting                   : TriBool := .unknown
  /-- m. 583/1: Sorumlu olunacak azami miktar sozlesmede belirtilmis mi? -/
  maxAmountStated             : TriBool := .unknown
  /-- m. 583/1: Kefalet tarihi sozlesmede belirtilmis mi? -/
  suretyDateStated            : TriBool := .unknown
  /-- Belirtilen kefalet (veya degisiklik) tarihi; takvim gecerliligi denetlenir. -/
  suretyDate                  : Option SimpleDate := none
  /-- m. 583/1: Azami miktar kefilin kendi el yazisiyla belirtilmis mi? -/
  maxAmountHandwritten        : TriBool := .unknown
  /-- m. 583/1: Kefalet tarihi kefilin kendi el yazisiyla belirtilmis mi? -/
  dateHandwritten             : TriBool := .unknown
  /-- m. 583/1: Muteselsil kefalette bu sifat/ifade kefilin kendi el yazisiyla yazilmis mi? -/
  jointCapacityHandwritten    : TriBool := .unknown
  /-- m. 583/3 kronoloji kontrolu icin ilk kefalet sozlesmesi tarihi (opsiyonel). -/
  originalContractDate        : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- TBK m. 583 sekil denetimi baglayicilik sonucu. -/
inductive EffectiveSuretyFormBinding where
  | validSimpleSurety
  | validLossGuaranteeSurety
  | validJointSurety
  | jointInvalidResidualSimpleSurety
  | validWrittenLiabilityLimitM583_2
  | exemptNonIncreasingAmendment
  | voidForm
  | undeterminedForm
  deriving DecidableEq, Repr

/-- TBK m. 583 sekil denetimi birlesik ciktisi:
    - `requestedTypeVerdict`: talep edilen kefalet niteligi (ozellikle muteselsil kefalet)
      icin sekil hukmu; muteselsil el yazisi eksikse tum 16 okumada `.viol`.
    - `contractSurvivalVerdict`: okumaya duyarli genel sozlesme gecerliligi;
      `missingJointHandwritingConvertsToSimple = true` iken `baseV` izlenir (taban `.sat`
      ise adi kefalet olarak `.sat`, taban `.undet` ise `.undet` kalir). -/
structure SuretyFormEvalResult where
  requestedTypeVerdict    : Verdict
  contractSurvivalVerdict : Verdict
  binding                 : EffectiveSuretyFormBinding
  deriving DecidableEq

/-- Taban `m. 583/1` unsurlari (yazili sekil, azami miktar + el yazisi, gecerli tarih + el yazisi). -/
def evalBaseFormElementsM583 (inp : SuretyFormInputM583) : Verdict :=
  let vWriting :=
    triToVerdict "tbk6098_m583_1_writing_unknown" "tbk6098_m583_1_not_in_writing" inp.inWriting
  let vMaxStated :=
    triToVerdict "tbk6098_m583_1_max_amount_stated_unknown" "tbk6098_m583_1_max_amount_not_stated"
      inp.maxAmountStated
  let vMaxHw :=
    triToVerdict "tbk6098_m583_1_max_amount_handwritten_unknown" "tbk6098_m583_1_max_amount_not_handwritten"
      inp.maxAmountHandwritten
  let vDateStated :=
    match inp.suretyDateStated with
    | .yes =>
        match inp.suretyDate with
        | some d =>
            if isValidSimpleDate d then Verdict.mkSat
            else Verdict.mkViol "tbk6098_m583_invalid_calendar_date"
        | none => Verdict.mkUndet (.missingFact "tbk6098_m583_1_surety_date_value_missing")
    | .no      => Verdict.mkViol "tbk6098_m583_1_date_not_stated"
    | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m583_1_date_stated_unknown")
  let vDateHw :=
    triToVerdict "tbk6098_m583_1_date_handwritten_unknown" "tbk6098_m583_1_date_not_handwritten"
      inp.dateHandwritten
  Verdict.andAll [vWriting, vMaxStated, vMaxHw, vDateStated, vDateHw]

/-- Nitelikli `m. 583/1` sekil kosulunun uygulanmasi (adi, acigin kapatilmasi ve muteselsil). -/
def evalQualifiedFormM583 (r : SuretyAvalReading) (inp : SuretyFormInputM583) :
    SuretyFormEvalResult :=
  let baseV := evalBaseFormElementsM583 inp
  match inp.suretyType with
  | .simpleSurety =>
      let b : EffectiveSuretyFormBinding :=
        match baseV.status with
        | .sat   => .validSimpleSurety
        | .viol  => .voidForm
        | .undet => .undeterminedForm
        | .conf  => .voidForm
      ⟨baseV, baseV, b⟩
  | .lossGuarantee =>
      let b : EffectiveSuretyFormBinding :=
        match baseV.status with
        | .sat   => .validLossGuaranteeSurety
        | .viol  => .voidForm
        | .undet => .undeterminedForm
        | .conf  => .voidForm
      ⟨baseV, baseV, b⟩
  | .jointSurety =>
      let vJointHw :=
        triToVerdict "tbk6098_m583_1_joint_capacity_handwritten_unknown"
          "tbk6098_m583_1_joint_capacity_not_handwritten"
          inp.jointCapacityHandwritten
      let reqV := Verdict.and baseV vJointHw
      -- M3: Donusum okumasinda adi kefaletin ayakta kalmasi yalniz `baseV` sonucuna baglidir;
      -- `dateHandwritten = .unknown` iken `jointCapacityHandwritten = .no` sozlesmeyi `.viol` yapmaz, `.undet` birakir.
      let survV : Verdict :=
        if r.missingJointHandwritingConvertsToSimple then baseV else reqV
      let b : EffectiveSuretyFormBinding :=
        match baseV.status, inp.jointCapacityHandwritten with
        | .sat, .yes => .validJointSurety
        | .sat, .no  =>
            if r.missingJointHandwritingConvertsToSimple then
              .jointInvalidResidualSimpleSurety
            else
              .voidForm
        | .sat, .unknown => .undeterminedForm
        | _, _ =>
            match survV.status with
            | .sat   => .validJointSurety
            | .viol  => .voidForm
            | .undet => .undeterminedForm
            | .conf  => .voidForm
      ⟨reqV, survV, b⟩

/-- 6098 TBK m. 583/1-3 nitelikli yazili sekil ve el yazisi degerlendiricisi. -/
def evalSuretyFormM583 (r : SuretyAvalReading) (inp : SuretyFormInputM583) : SuretyFormEvalResult :=
  if !(optDateValid inp.suretyDate && optDateValid inp.originalContractDate) then
    let v := Verdict.mkViol "tbk6098_m583_invalid_calendar_date"
    ⟨v, v, .voidForm⟩
  else
    let chronoOk : Bool :=
      match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true
    if !chronoOk then
      let v := Verdict.mkViol "tbk6098_m583_3_amendment_predates_original"
      ⟨v, v, .voidForm⟩
    else
      match inp.actKind with
      | .suretyContract | .specialPowerOfAttorneyToActAsSurety | .promiseToBecomeSurety =>
          evalQualifiedFormM583 r inp
      | .limitLiabilityToFixedAmount =>
          -- M1: TBK m. 583/2 c. 2 (sorumlulugu belirli miktarla sinirlandirma anlasmasi)
          -- en azindan yazili sekil sartina tabidir.
          let vW :=
            triToVerdict "tbk6098_m583_2_limit_writing_unknown"
              "tbk6098_m583_2_limit_not_in_writing" inp.inWriting
          let b : EffectiveSuretyFormBinding :=
            match vW.status with
            | .sat   => .validWrittenLiabilityLimitM583_2
            | .viol  => .voidForm
            | .undet => .undeterminedForm
            | .conf  => .voidForm
          ⟨vW, vW, b⟩
      | .subsequentAmendment =>
          match inp.amendmentIncreasesLiability with
          | .no =>
              ⟨Verdict.mkSat, Verdict.mkSat, .exemptNonIncreasingAmendment⟩
          | .yes =>
              evalQualifiedFormM583 r inp
          | .unknown =>
              -- m3: Degisiklik butun nitelikli sekil kosullarini zaten sagliyorsa,
              -- sorumluluk artisi `.unknown` olsa dahi her iki olasilikta sekil `.sat` olur.
              let qualRes := evalQualifiedFormM583 r inp
              let unkV := Verdict.mkUndet (.missingFact "tbk6098_m583_3_liability_increase_unknown")
              if qualRes.requestedTypeVerdict.status == .sat then
                ⟨Verdict.mkSat, Verdict.mkSat, qualRes.binding⟩
              else if qualRes.contractSurvivalVerdict.status == .sat then
                ⟨unkV, Verdict.mkSat, .undeterminedForm⟩
              else
                ⟨unkV, unkV, .undeterminedForm⟩

/-! ### 3. Alt Sistem 2: Es rizasi, zamanlama ve ticari/kooperatif muafiyetleri (`6098 TBK m. 584/1-3`) -/

/-- Kefilin hukuki kisilik turu (gercek kisi vs. tuzel kisi). -/
inductive GuarantorKind where
  | naturalPerson
  | legalEntity
  deriving DecidableEq, Repr

/-- B2 (`TBK m. 584/1`): Es rizasi ile sozlesme ayni takvim gununde verildiginde
    gun ici oncelik/eszamanlilik bilgisi. Varsayilan `.unknown` (otomatik eszamanli sayilmaz). -/
inductive SameDayTiming where
  | beforeOrSimultaneous
  | afterFormation
  | unknown
  deriving DecidableEq, Repr

/-- 6098 TBK m. 584/1-3 es rizasi ve muafiyetler girdisi.
    Tum sonuc belirleyici `TriBool` olgu alanlari `.unknown`, tarihler `none` ve ayni gun
    zamanlamasi `.unknown` varsayilan degerindedir. -/
structure SpousalConsentInputM584 where
  guarantorKind                           : GuarantorKind := .naturalPerson
  /-- M2: Sozlesmenin (veya degisikligin) kurulma tarihi (`none` varsayilan). -/
  formationDate                           : Option SimpleDate := none
  /-- m. 584/1: Gercek kisi kefil evli mi? -/
  isMarried                               : TriBool := .unknown
  /-- m. 584/1: Mahkemece verilmis ayrilik karari var mi? -/
  hasCourtSeparationDecree                : TriBool := .unknown
  /-- m. 584/1: Yasal olarak ayri yasama hakki dogmus mu? -/
  hasLegalRightToLiveSeparately           : TriBool := .unknown
  /-- m. 584/1: Diger esin yazili rizasi mevcut mu? -/
  spousalConsentWritten                   : TriBool := .unknown
  /-- m. 584/1: Yazili es rizasinin verildigi tarih. -/
  spousalConsentDate                      : Option SimpleDate := none
  /-- B2 (`m. 584/1`): Ayni takvim gununde riza kurulus anindan once/eszamanli mi, yoksa sonra mi? -/
  sameDayConsentTiming                    : SameDayTiming := .unknown
  /-- m. 584/2: Kefalet sozlesmesinde sonradan yapilan bir degisiklik mi? -/
  isSubsequentAmendment                   : Bool := false
  /-- m. 584/2 tetikleyici 1: Kefilin sorumlu olacagi azami miktar artiyor mu? -/
  amendmentIncreasesMaxAmount             : TriBool := .unknown
  /-- m. 584/2 tetikleyici 2: Adi kefalet muteselsil kefalete donusuyor mu? -/
  amendmentConvertsSimpleToJoint          : TriBool := .unknown
  /-- m. 584/2 tetikleyici 3: Kefil yararina olan guvenceler onemli olcude azaliyor mu? (acik doku) -/
  amendmentSignificantlyReducesSecurities : TriBool := .unknown
  /-- m. 584/3 (6455/77): Ticaret siciline kayitli ticari isletme sahibi mi? -/
  isRegisteredCommercialEnterpriseOwner   : TriBool := .unknown
  /-- m. 584/3 (6455/77): Ticaret sirketinin ortagi veya yoneticisi mi? -/
  isCommercialCompanyShareholderOrManager : TriBool := .unknown
  /-- m. 584/3 (6455/77) KRITIK BAGLANTI: Kefalet isletme veya sirketle ilgili olarak mi veriliyor? -/
  suretyRelatesToEnterpriseOrCompany      : TriBool := .unknown
  /-- m. 584/3 (6455/77): Esnaf ve sanatkarlar siciline kayitli esnaf veya sanatkar mi? -/
  isRegisteredArtisanOrTradesperson       : TriBool := .unknown
  /-- m. 584/3 (6455/77): Kefalet mesleki faaliyetleri ile ilgili olarak mi veriliyor? -/
  suretyRelatesToProfessionalActivity     : TriBool := .unknown
  /-- m. 584/3 (6455/77): 5570 sayili Kanun kapsaminda faiz destekli kamu bankasi kredisi mi? -/
  isLaw5570InterestSupportedPublicBankLoan : TriBool := .unknown
  /-- m. 584/3 (6455/77): Tarim kredi / tarim satis / esnaf kredi kefalet kooperatifi veya
      kamu kurum/kuruluslarinca kooperatif ortaklarina kullandirilan kredi mi? -/
  isCooperativeMemberCreditLoan           : TriBool := .unknown
  deriving DecidableEq, Repr

/-- TBK m. 584 degerlendirme sonucu kategorisi. -/
inductive SpousalConsentOutcome where
  | exemptLegalEntity
  | exemptUnmarried
  | exemptSeparationOrSeparateLiving
  | exemptAmendmentM584_2
  | exemptCommercialOrCoopM584_3
  | validWithTimelyWrittenConsent
  | invalidRetroactiveConsent
  | invalidMissingConsent
  | invalidDate
  | undeterminedConsentOrExemption
  deriving DecidableEq, Repr

structure SpousalConsentEvalResult where
  verdict : Verdict
  outcome : SpousalConsentOutcome
  deriving DecidableEq

/-- `m. 584/2` tetikleyici degerlendirmesi. -/
def evalM584_2TriggeredTri (r : SuretyAvalReading) (inp : SpousalConsentInputM584) : TriBool :=
  if !inp.isSubsequentAmendment then
    .yes
  else
    let secRed : TriBool :=
      match inp.amendmentSignificantlyReducesSecurities with
      | .yes     => .yes
      | .no      => .no
      | .unknown => if r.m584_2SecurityReductionOpenTexture then .unknown else .no
    triOr (triOr inp.amendmentIncreasesMaxAmount inp.amendmentConvertsSimpleToJoint) secRed

/-- `m. 584/3` ticari, esnaf, 5570 ve kooperatif muafiyetlerinin uc degerli birlesimi.
    KRITIK: Ticari isletme sahibi veya sirket ortagi/yoneticisi olmak tek basina yetmez;
    `suretyRelatesToEnterpriseOrCompany = .yes` baglantisi sarttir. -/
def m584_3RawTri (inp : SpousalConsentInputM584) : TriBool :=
  let exCommercial :=
    triAnd
      (triOr inp.isRegisteredCommercialEnterpriseOwner inp.isCommercialCompanyShareholderOrManager)
      inp.suretyRelatesToEnterpriseOrCompany
  let exArtisan :=
    triAnd inp.isRegisteredArtisanOrTradesperson inp.suretyRelatesToProfessionalActivity
  triOr (triOr exCommercial exArtisan)
    (triOr inp.isLaw5570InterestSupportedPublicBankLoan inp.isCooperativeMemberCreditLoan)

/-- `m. 584/3` muafiyetleri 6455 sayili Kanunla eklendi ve 11.04.2013'te yururluge girdi;
    daha once kurulan kefalete uygulanmaz. Kurulus tarihi bilinmiyorsa iddia edilen muafiyet
    `.unknown` kalir. -/
def evalM584_3ExemptionTri (inp : SpousalConsentInputM584) : TriBool :=
  match inp.formationDate with
  | some fd => if lexDateLe ⟨2013, 4, 11⟩ fd then m584_3RawTri inp else .no
  | none => if m584_3RawTri inp == .no then .no else .unknown

/-- `m. 584/1` yazili es rizasi ve zamanlama denetimi (en gec sozlesmenin kurulma aninda).
    Ayni takvim gununde `sameDayConsentTiming` denetlenir (B2); `formationDate` veya
    `spousalConsentDate` eksikse `.undet` doner (M2). -/
def evalConsentSubmissionM584_1 (inp : SpousalConsentInputM584) : Verdict :=
  match inp.spousalConsentWritten with
  | .yes =>
      match inp.formationDate, inp.spousalConsentDate with
      | some fd, some cd =>
          if lexDateLt cd fd then
            Verdict.mkSat
          else if cd == fd then
            match inp.sameDayConsentTiming with
            | .beforeOrSimultaneous => Verdict.mkSat
            | .afterFormation       => Verdict.mkViol "tbk6098_m584_1_retroactive_spousal_consent_void"
            | .unknown              => Verdict.mkUndet (.missingFact "tbk6098_m584_1_same_day_consent_timing_unknown")
          else
            Verdict.mkViol "tbk6098_m584_1_retroactive_spousal_consent_void"
      | none, _ => Verdict.mkUndet (.missingFact "tbk6098_m584_1_formation_date_missing")
      | _, none => Verdict.mkUndet (.missingFact "tbk6098_m584_1_consent_date_missing")
  | .no      => Verdict.mkViol "tbk6098_m584_1_spousal_consent_missing"
  | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m584_1_spousal_consent_unknown")

/-- TBK yururlugunden (01.07.2012) once kurulan gercek kisi kefaleti mi? -/
def isPre2012NaturalSurety (inp : SpousalConsentInputM584) : Bool :=
  inp.guarantorKind == .naturalPerson &&
    match inp.formationDate with
    | some fd => isValidSimpleDate fd && !lexDateLe ⟨2012, 7, 1⟩ fd
    | none => false

/-- TBK m. 584 kurallarinin (kurulus tarihi kapsamindaki) uygulanmasi. -/
def evalSpousalConsentM584Core (r : SuretyAvalReading) (inp : SpousalConsentInputM584) :
    SpousalConsentEvalResult :=
  if !(optDateValid inp.formationDate && optDateValid inp.spousalConsentDate) then
    ⟨Verdict.mkViol "tbk6098_m584_invalid_calendar_date", .invalidDate⟩
  else
    match inp.guarantorKind with
    | .legalEntity =>
        ⟨Verdict.mkSat, .exemptLegalEntity⟩
    | .naturalPerson =>
        match inp.isMarried with
        | .no =>
            ⟨Verdict.mkSat, .exemptUnmarried⟩
        | .unknown =>
            -- M4: Medeni durum `.unknown` olsa dahi kesin muafiyet (ayrilik, agirlastirmayan
            -- degisiklik veya `m. 584/3` muafiyeti) ya da zamaninda yazili riza varsa her iki
            -- olasilikta (evli veya bekar) sonuc `.sat` olur.
            let sepExempt := triOr inp.hasCourtSeparationDecree inp.hasLegalRightToLiveSeparately
            let m584_2Triggered := evalM584_2TriggeredTri r inp
            let m584_3Exempt := evalM584_3ExemptionTri inp
            if sepExempt == .yes then
              ⟨Verdict.mkSat, .exemptSeparationOrSeparateLiving⟩
            else if inp.isSubsequentAmendment && m584_2Triggered == .no then
              ⟨Verdict.mkSat, .exemptAmendmentM584_2⟩
            else if m584_3Exempt == .yes then
              ⟨Verdict.mkSat, .exemptCommercialOrCoopM584_3⟩
            else
              let consentV := evalConsentSubmissionM584_1 inp
              if consentV.status == .sat then
                ⟨Verdict.mkSat, .validWithTimelyWrittenConsent⟩
              else
                ⟨Verdict.mkUndet (.missingFact "tbk6098_m584_1_marital_status_unknown"),
                  .undeterminedConsentOrExemption⟩
        | .yes =>
            let sepExempt := triOr inp.hasCourtSeparationDecree inp.hasLegalRightToLiveSeparately
            let m584_3Exempt := evalM584_3ExemptionTri inp
            let m584_2Triggered := evalM584_2TriggeredTri r inp
            if sepExempt == .yes then
              ⟨Verdict.mkSat, .exemptSeparationOrSeparateLiving⟩
            else if inp.isSubsequentAmendment && m584_2Triggered == .no then
              ⟨Verdict.mkSat, .exemptAmendmentM584_2⟩
            else if m584_3Exempt == .yes then
              ⟨Verdict.mkSat, .exemptCommercialOrCoopM584_3⟩
            else
              let consentV := evalConsentSubmissionM584_1 inp
              if consentV.status == .sat then
                ⟨Verdict.mkSat, .validWithTimelyWrittenConsent⟩
              else if inp.isSubsequentAmendment && m584_2Triggered == .unknown then
                if inp.amendmentIncreasesMaxAmount == .no &&
                   inp.amendmentConvertsSimpleToJoint == .no &&
                   inp.amendmentSignificantlyReducesSecurities == .unknown &&
                   r.m584_2SecurityReductionOpenTexture then
                  ⟨Verdict.mkUndet (.openTexture (.custom "tbk584_2_guvence_onemli_azalma")),
                    .undeterminedConsentOrExemption⟩
                else
                  ⟨Verdict.mkUndet (.missingFact "tbk6098_m584_2_amendment_effect_unknown"),
                    .undeterminedConsentOrExemption⟩
              else if sepExempt == .unknown then
                ⟨Verdict.mkUndet (.missingFact "tbk6098_m584_1_separation_status_unknown"),
                  .undeterminedConsentOrExemption⟩
              else if m584_3Exempt == .unknown then
                ⟨Verdict.mkUndet (.missingFact "tbk6098_m584_3_exemption_status_unknown"),
                  .undeterminedConsentOrExemption⟩
              else
                -- Tum muafiyetler kesin `.no`, degisiklik tetikleyicisi `.yes`
                match consentV.status with
                | .sat =>
                    ⟨consentV, .validWithTimelyWrittenConsent⟩
                | .viol =>
                    if inp.spousalConsentWritten == .no then
                      ⟨consentV, .invalidMissingConsent⟩
                    else
                      ⟨consentV, .invalidRetroactiveConsent⟩
                | _ =>
                    ⟨consentV, .undeterminedConsentOrExemption⟩

/-- 6098 TBK m. 584/1-3 es rizasi ve muafiyetler degerlendiricisi. 01.07.2012 oncesi kefalet
    eski kanuna tabidir (6101 s.K. m. 1); es rizasi kurali uygulanmaz, sonuc `.undet`. -/
def evalSpousalConsentM584 (r : SuretyAvalReading) (inp : SpousalConsentInputM584) :
    SpousalConsentEvalResult :=
  if isPre2012NaturalSurety inp then
    ⟨Verdict.mkUndet (.missingFact "tbk6101_pre_2012_old_law"), .undeterminedConsentOrExemption⟩
  else
    evalSpousalConsentM584Core r inp

theorem evalSpousalConsentM584_eq_core (r : SuretyAvalReading) (inp : SpousalConsentInputM584)
    (h : isPre2012NaturalSurety inp = false) :
    evalSpousalConsentM584 r inp = evalSpousalConsentM584Core r inp := by
  simp [evalSpousalConsentM584, h]

private theorem evalM584_3ExemptionTri_no_of_raw (inp : SpousalConsentInputM584)
    (h : m584_3RawTri inp = .no) : evalM584_3ExemptionTri inp = .no := by
  unfold evalM584_3ExemptionTri
  split
  · split <;> simp [h]
  · simp [h]

private theorem evalM584_3ExemptionTri_yes_of_raw (inp : SpousalConsentInputM584)
    (h : m584_3RawTri inp = .yes) (fd : SimpleDate) (hf : inp.formationDate = some fd)
    (hd : lexDateLe ⟨2013, 4, 11⟩ fd = true) : evalM584_3ExemptionTri inp = .yes := by
  simp [evalM584_3ExemptionTri, hf, hd, h]

/-! ### 4. Alt Sistem 3: `TBK m. 603` kisisel guvenceler vs. `TTK m. 700-702, 794/2` aval & `Yargitay IBBGK 2018/5` -/

/-- Kambiyo senedi turu (`TTK m. 700-702` police, `m. 778/3` bono, `m. 794/2` cek). -/
inductive NegotiableInstrumentKind where
  | billOfExchange
  | promissoryNote
  | cheque
  deriving DecidableEq, Repr

/-- Avalin yazildigi belge konumu (`6102 TTK m. 701/1-3`). Varsayilan `.unknown` (M2). -/
inductive AvalPlacement where
  | faceOfBill
  | backOfBill
  | allonge
  | separateDocument
  | unknown
  deriving DecidableEq, Repr

/-- `AvalPlacement` icin acik takma ad. -/
abbrev AvalLocation := AvalPlacement

/-- `TTK m. 700/1`: Tam veya kismi aval kapsami. -/
inductive AvalCoverageScope where
  | fullAmount
  | partialAmount (coveredAmount : Nat) (instrumentAmount : Nat)
  deriving DecidableEq, Repr

/-- Avalin kimin hesabina verildigine iliskin kayit (`6102 TTK m. 701/4`). -/
inductive AvalSpecifiedAccount where
  | specified (partyLabel : String)
  | unspecified
  deriving DecidableEq, Repr

/-- `TTK m. 701/4` uyarinca belirlenen aval lehtari (belirtilmemisse veya bossa duzenleyen). -/
inductive ResolvedAvalBeneficiary where
  | namedParty (partyLabel : String)
  | drawerByStatutoryDefault
  deriving DecidableEq, Repr

/-- `TTK m. 702/1`: Gecerli avalde avalistin sorumluluk kapsami (lehine aval verdigi kisiyle
    ayni sorumluluk ve tam/kismi bedel kapsami). -/
structure AvalLiabilityScopeM702_1 where
  boundLikeBeneficiary : ResolvedAvalBeneficiary
  coverage             : AvalCoverageScope
  deriving DecidableEq, Repr

/-- `TTK m. 702/3`: Avalistin bedeli odemesi halinde senetten dogan haklari iktisabi. -/
inductive AvalPostPaymentRightsM702_3 where
  | acquiresBillRightsAgainstBeneficiaryAndPriorObligors
      (beneficiary : ResolvedAvalBeneficiary) (coverage : AvalCoverageScope)
  | notYetPaid
  | noRightsInvalidAval
  | undetermined
  deriving DecidableEq, Repr

/-- 6102 TTK m. 700-702 & m. 794/2 kambiyo senedinde aval girdisi.
    Tum sonuc belirleyici `TriBool` olgu alanlari `.unknown`, tarihler `none` ve
    `placement` `.unknown` varsayilan degerindedir. -/
structure AvalInputTtkM700 where
  instrumentKind                  : NegotiableInstrumentKind := .billOfExchange
  placement                       : AvalPlacement := .unknown
  /-- TTK m. 700/1: Tam veya kismi aval kapsami. -/
  coverageScope                   : AvalCoverageScope := .fullAmount
  /-- TTK m. 701/2: Aval verenin imzasi mevcut mu? -/
  signedByAvalist                 : TriBool := .unknown
  /-- TTK m. 701/2: "aval icindir" veya esdeger ibare var mi? -/
  explicitAvalPhrase              : TriBool := .unknown
  /-- TTK m. 701/3: Imza sahibi muhatap veya duzenleyen mi? -/
  signerIsDraweeOrDrawer          : TriBool := .unknown
  /-- TTK m. 794/2: Aval veren kisi cekte muhatap mi? (Cekte muhatap aval veremez.) -/
  avalistIsDrawee                 : TriBool := .unknown
  /-- TTK m. 701/4: Kimin hesabina verildigi belirtilmis mi? -/
  specifiedAccount                : AvalSpecifiedAccount := .unspecified
  /-- TTK m. 702/2: Teminat altina alinan borcta sekil noksanligi var mi? -/
  underlyingFormalDefect          : TriBool := .unknown
  /-- TTK m. 702/2: Teminat altina alinan borcta sekil disi gecersizlik var mi?
      (Sekil noksanligi yoksa avalin gecerliligini etkilemez.) -/
  underlyingSubstantiveInvalidity : TriBool := .unknown
  /-- TTK m. 702/3: Aval veren kisi senet bedelini odedi mi? -/
  avalistPaidInstrument           : TriBool := .unknown
  /-- M2: Kambiyo senedinin duzenlenme tarihi (`none` varsayilan). -/
  instrumentIssueDate             : Option SimpleDate := none
  /-- Aval tarihi (varsa takvim gecerliligi ve acik police / kronoloji denetimi). -/
  avalDate                        : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- `TTK m. 701/4` (M5): Kimin hesabina verildigi belirtilmemisse veya bos/bosluk metin
    girilmisse aval kanun geregi duzenleyen icin verilmis sayilir. -/
def resolveAvalBeneficiaryM701_4 (inp : AvalInputTtkM700) : ResolvedAvalBeneficiary :=
  match inp.specifiedAccount with
  | .specified label =>
      if isBlankLabel label then .drawerByStatutoryDefault
      else .namedParty label
  | .unspecified => .drawerByStatutoryDefault

/-- Aval degerlendirme sonucu (`TTK m. 700, 701, 702/1-3, 794/2`). -/
structure AvalEvalResult where
  verdict             : Verdict
  beneficiary         : ResolvedAvalBeneficiary
  spousalCheckApplied : Bool
  liabilityScope      : Option AvalLiabilityScopeM702_1
  postPaymentRights   : AvalPostPaymentRightsM702_3
  deriving DecidableEq

/-- `6102 TTK m. 700-702` + `m. 794/2` + `Yargitay IBBGK 20.4.2018 E. 2017/4 K. 2018/5` aval degerlendiricisi.
    - Baglayici pozitif hukukta (`r.avalSubjectToTbkM584SpousalConsent = false`), `TBK m. 584`
      es rizasi avale uygulanmaz.
    - Tarihsel 2018 oncesi karsi-okumada (`true`), `TBK m. 584` es rizasi ayrica eklenir.
    - Aval tarihinin senet tarihinden once olmasi kanuni hukumsuzluk sebebi degildir
      (acik police / kronoloji incelemesi gerektirir -> `.undet`). -/
def evalAvalTtkM700_702 (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (spousal : SpousalConsentInputM584) : AvalEvalResult :=
  let ben := resolveAvalBeneficiaryM701_4 a
  let ttkVerdict : Verdict :=
    if a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no then
      Verdict.mkConf
        { ctx := ⟨"avalist", "ttk6102_m701_3_drawee_role", "aval"⟩
          normA := "ttk6102_avalist_is_drawee_yes"
          normB := "ttk6102_signer_is_drawee_or_drawer_no" }
    else if !(optDateValid a.instrumentIssueDate && optDateValid a.avalDate) then
      Verdict.mkViol "ttk6102_m701_invalid_calendar_date"
    else
      let vCoverage : Verdict :=
        match a.coverageScope with
        | .fullAmount => Verdict.mkSat
        | .partialAmount covered total =>
            if 0 < covered && covered ≤ total then Verdict.mkSat
            else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"
      let vChequeDrawee : Verdict :=
        match a.instrumentKind with
        | .billOfExchange | .promissoryNote => Verdict.mkSat
        | .cheque =>
            match a.avalistIsDrawee with
            | .yes => Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval"
            | .no  => Verdict.mkSat
            | .unknown =>
                if a.signerIsDraweeOrDrawer == .no then Verdict.mkSat
                else Verdict.mkUndet (.missingFact "ttk6102_m794_2_cheque_drawee_status_unknown")
      let vChrono : Verdict :=
        match a.instrumentIssueDate, a.avalDate with
        | none, _ =>
            Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
        | some _, none =>
            Verdict.mkSat
        | some id, some ad =>
            if lexDateLe id ad then Verdict.mkSat
            else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")
      let vSig :=
        triToVerdict "ttk6102_m701_2_aval_signature_unknown"
          "ttk6102_m701_2_aval_not_signed" a.signedByAvalist
      let vPlaceExpr : Verdict :=
        match a.placement with
        | .separateDocument =>
            Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge"
        | .unknown =>
            Verdict.mkUndet (.missingFact "ttk6102_m701_1_placement_unknown")
        | .faceOfBill =>
            let vPhrase :=
              triToVerdict "ttk6102_m701_2_phrase_unknown"
                "ttk6102_m701_2_no_explicit_phrase" a.explicitAvalPhrase
            let effectiveSignerIsDraweeOrDrawer : TriBool :=
              if a.avalistIsDrawee == .yes then .yes else a.signerIsDraweeOrDrawer
            let vFaceRule :=
              match effectiveSignerIsDraweeOrDrawer with
              | .no      => Verdict.mkSat
              | .yes     => Verdict.mkViol "ttk6102_m701_3_face_signer_is_drawee_or_drawer"
              | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_3_signer_role_unknown")
            Verdict.or vPhrase vFaceRule
        | .backOfBill | .allonge =>
            triToVerdict "ttk6102_m701_2_phrase_unknown"
              "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" a.explicitAvalPhrase
      let vFormalDefect : Verdict :=
        match a.underlyingFormalDefect with
        | .no      => Verdict.mkSat
        | .yes     => Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
        | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m702_2_formal_defect_unknown")
      Verdict.andAll [vCoverage, vChequeDrawee, vChrono, vSig, vPlaceExpr, vFormalDefect]
  let finalVerdict : Verdict :=
    if r.avalSubjectToTbkM584SpousalConsent then
      let consentRes := evalSpousalConsentM584 r { spousal with guarantorKind := gk }
      Verdict.and ttkVerdict consentRes.verdict
    else
      ttkVerdict
  let liabilityScope : Option AvalLiabilityScopeM702_1 :=
    if finalVerdict.status == .sat then some ⟨ben, a.coverageScope⟩ else none
  let postPaymentRights : AvalPostPaymentRightsM702_3 :=
    match finalVerdict.status with
    | .viol | .conf => .noRightsInvalidAval
    | .undet => .undetermined
    | .sat =>
        match a.avalistPaidInstrument with
        | .yes     => .acquiresBillRightsAgainstBeneficiaryAndPriorObligors ben a.coverageScope
        | .no      => .notYetPaid
        | .unknown => .undetermined
  ⟨finalVerdict, ben, r.avalSubjectToTbkM584SpousalConsent, liabilityScope, postPaymentRights⟩

/-- Kisisel guvence / teminat araci turu (`TBK m. 583-584`, `TBK m. 603`, `TTK m. 700-702`). -/
inductive PersonalSecurityInstrument where
  | suretyship
  | guaranteeContractM603
  | cumulativeDebtAssumptionM603
  | otherPersonalSecurityContractM603
  | negotiableAvalTtkM700
  deriving DecidableEq, Repr

/-- Birlesik kisisel guvence / kefalet / aval vakasi. -/
structure PersonalSecurityCase where
  instrument           : PersonalSecurityInstrument := .suretyship
  guarantorKind        : GuarantorKind := .naturalPerson
  /-- M6: 4721 TMK m. 9-15 (kefalet / TBK m. 603 kisisel guvence) ve 6102 TTK m. 670
      (kambiyo taahhudu / aval) uyarinca guvence verenin genel fiil ehliyeti. -/
  guarantorHasCapacity : TriBool := .unknown
  formM583             : SuretyFormInputM583 := {}
  spousalConsentM584   : SpousalConsentInputM584 := {}
  avalTtkM700          : AvalInputTtkM700 := {}
  deriving DecidableEq, Repr

/-- Birlesik denetim kapsam etiketi. -/
inductive PersonalSecurityScopeTag where
  | directSuretyshipTbkM583_584
  | extendedNaturalPersonSecurityTbkM603
  | outsideTbkM603Scope
  | negotiableAvalTtkM700_Ibbgk2018
  | negotiableAvalPre2018Doctrinal
  deriving DecidableEq, Repr

/-- Birlesik kisisel guvence denetimi ciktisi. -/
structure PersonalSecurityEvalResult where
  /-- Okumaya duyarli genel gecerlilik hukmu. -/
  verdict              : Verdict
  /-- Talep edilen kefalet niteligi (muteselsil kefalette her okumada el yazisi arayan) hukmu. -/
  requestedTypeVerdict : Verdict
  scopeTag             : PersonalSecurityScopeTag
  deriving DecidableEq

/-- B4: `formM583` ile `spousalConsentM584` alt girdileri arasindaki acik celiskileri tespit eder:
    1. Farkli kurulus tarihleri (`suretyDate` != `formationDate`).
    2. Ilk sozlesme / ozel yetki / vaat ile `isSubsequentAmendment = true` celiskisi
       (veya `subsequentAmendment` ile `isSubsequentAmendment = false` celiskisi).
    3. `amendmentIncreasesLiability = .no` iken azami miktar artisi veya adi->muteselsil
       donusum celiskisi (veya `limitLiabilityToFixedAmount` iken azami miktar artisi). -/
def detectSuretySpousalConflicts (f : SuretyFormInputM583) (s : SpousalConsentInputM584) :
    List NormativeCollision :=
  let cDate : List NormativeCollision :=
    match f.suretyDate, s.formationDate with
    | some d1, some d2 =>
        if d1 != d2 then
          [{ ctx   := ⟨"guarantor", "formation_date", "tbk583_tbk584_consistency"⟩
             normA := "tbk6098_m583_surety_date"
             normB := "tbk6098_m584_formation_date_mismatch" }]
        else []
    | _, _ => []
  let cAct : List NormativeCollision :=
    match f.actKind, s.isSubsequentAmendment with
    | .suretyContract, true
    | .specialPowerOfAttorneyToActAsSurety, true
    | .promiseToBecomeSurety, true =>
        [{ ctx   := ⟨"guarantor", "act_kind", "tbk583_tbk584_consistency"⟩
           normA := "tbk6098_m583_initial_act"
           normB := "tbk6098_m584_subsequent_amendment_mismatch" }]
    | .subsequentAmendment, false =>
        [{ ctx   := ⟨"guarantor", "act_kind", "tbk583_tbk584_consistency"⟩
           normA := "tbk6098_m583_3_subsequent_amendment"
           normB := "tbk6098_m584_not_subsequent_amendment_mismatch" }]
    | _, _ => []
  let cLiability : List NormativeCollision :=
    if f.actKind == .subsequentAmendment && f.amendmentIncreasesLiability == .no &&
       (s.amendmentIncreasesMaxAmount == .yes || s.amendmentConvertsSimpleToJoint == .yes) then
      [{ ctx   := ⟨"guarantor", "amendment_liability", "tbk583_tbk584_consistency"⟩
         normA := "tbk6098_m583_3_liability_not_increased"
         normB := "tbk6098_m584_2_aggravating_amendment_mismatch" }]
    else if f.actKind == .limitLiabilityToFixedAmount &&
            s.amendmentIncreasesMaxAmount == .yes then
      [{ ctx   := ⟨"guarantor", "liability_limit", "tbk583_tbk584_consistency"⟩
         normA := "tbk6098_m583_2_limit_liability_to_fixed_amount"
         normB := "tbk6098_m584_2_max_amount_increase_mismatch" }]
    else []
  cDate ++ cAct ++ cLiability

/-- B4: Tek kaynaktan eszamanlanan `SpousalConsentInputM584` girdisi (kisilik turu ve
    kurulus tarihi senkronize edilir). -/
def syncSpousalInput (c : PersonalSecurityCase) : SpousalConsentInputM584 :=
  let syncedFormationDate : Option SimpleDate :=
    match c.spousalConsentM584.formationDate, c.formM583.suretyDate with
    | some d, _    => some d
    | none, some d => some d
    | none, none   => none
  { c.spousalConsentM584 with
    guarantorKind := c.guarantorKind
    formationDate := syncedFormationDate }

/-- B4 & B5: Sonradan degisiklikte `m. 584/2` agirlastirici olgulari kesin `.yes` iken
    `m. 583/3` sorumluluk artisi `.unknown` kalmissa `.yes` olarak ve adi kefaletin
    muteselsil kefalete donusturulmesi (`amendmentConvertsSimpleToJoint = .yes`)
    bildirilmisse `suretyType` `.jointSurety` olarak senkronize edilir. -/
def syncFormInput (c : PersonalSecurityCase) : SuretyFormInputM583 :=
  let syncedInc : TriBool :=
    match c.formM583.amendmentIncreasesLiability with
    | .unknown =>
        if c.formM583.actKind == .subsequentAmendment &&
           (c.spousalConsentM584.amendmentIncreasesMaxAmount == .yes ||
            c.spousalConsentM584.amendmentConvertsSimpleToJoint == .yes) then .yes
        else .unknown
    | other => other
  let syncedType : SuretyType :=
    if c.formM583.actKind == .subsequentAmendment &&
       c.spousalConsentM584.amendmentConvertsSimpleToJoint == .yes then
      .jointSurety
    else
      c.formM583.suretyType
  { c.formM583 with
    suretyType := syncedType
    amendmentIncreasesLiability := syncedInc }

/-- `4721 TMK m. 9-15`, `6098 TBK m. 583-584`, `TBK m. 603` ve `6102 TTK m. 670, 700-702, 794/2` /
    `Yargitay IBBGK 2018/5` birlesik kisisel guvence denetimi. -/
def evalPersonalSecurity (r : SuretyAvalReading) (c : PersonalSecurityCase) :
    PersonalSecurityEvalResult :=
  let vCapGeneral :=
    triToVerdict "tmk4721_m9_15_capacity_unknown" "tmk4721_m9_15_lacks_guarantor_capacity"
      c.guarantorHasCapacity
  let vCapAval :=
    triToVerdict "ttk6102_m670_tmk4721_m9_15_aval_capacity_unknown"
      "ttk6102_m670_tmk4721_m9_15_lacks_aval_capacity"
      c.guarantorHasCapacity
  let syncSpousal := syncSpousalInput c
  let syncForm := syncFormInput c
  match c.instrument with
  | .suretyship =>
      match detectSuretySpousalConflicts c.formM583 c.spousalConsentM584 with
      | h :: t =>
          let vConf := Verdict.mkConf h t
          ⟨vConf, vConf, .directSuretyshipTbkM583_584⟩
      | [] =>
          let formRes := evalSuretyFormM583 r syncForm
          let consRes := evalSpousalConsentM584 r syncSpousal
          ⟨Verdict.andAll [vCapGeneral, formRes.contractSurvivalVerdict, consRes.verdict],
           Verdict.andAll [vCapGeneral, formRes.requestedTypeVerdict, consRes.verdict],
           .directSuretyshipTbkM583_584⟩
  | .guaranteeContractM603 | .cumulativeDebtAssumptionM603 | .otherPersonalSecurityContractM603 =>
      if c.guarantorKind == .naturalPerson && r.tbkM603ExtendsToNaturalPersonGuarantee then
        match detectSuretySpousalConflicts c.formM583 c.spousalConsentM584 with
        | h :: t =>
            let vConf := Verdict.mkConf h t
            ⟨vConf, vConf, .extendedNaturalPersonSecurityTbkM603⟩
        | [] =>
            let formRes := evalSuretyFormM583 r syncForm
            let consRes := evalSpousalConsentM584 r syncSpousal
            ⟨Verdict.andAll [vCapGeneral, formRes.contractSurvivalVerdict, consRes.verdict],
             Verdict.andAll [vCapGeneral, formRes.requestedTypeVerdict, consRes.verdict],
             .extendedNaturalPersonSecurityTbkM603⟩
      else
        ⟨vCapGeneral, vCapGeneral, .outsideTbkM603Scope⟩
  | .negotiableAvalTtkM700 =>
      let avalRes := evalAvalTtkM700_702 r c.guarantorKind c.avalTtkM700 syncSpousal
      let comb := Verdict.and vCapAval avalRes.verdict
      let tag : PersonalSecurityScopeTag :=
        if r.avalSubjectToTbkM584SpousalConsent then .negotiableAvalPre2018Doctrinal
        else .negotiableAvalTtkM700_Ibbgk2018
      ⟨comb, comb, tag⟩

/-- `evalPersonalSecurity` icin acik takma ad. -/
abbrev evalUnifiedGuarantee := evalPersonalSecurity

/-! ### 5. Alt Sistem 4: Adi kefalet, acigin kapatilmasi kefaleti ve vade defileri (`6098 TBK m. 585/1-3` & `m. 590/1`) -/

/-- 6098 TBK m. 585/1-3 ve m. 590/1 kefil aleyhine dogrudan takip girdisi.
    Tum sonuc belirleyici `TriBool` olgu alanlari `.unknown` ve tarihler `none` varsayilan degerindedir. -/
structure SimpleSuretyPursuitInputM585 where
  suretyType                                 : SuretyType := .simpleSurety
  /-- m. 585/1-1 & m. 585/3: Asil borclu aleyhine takip sonucunda kesin aciz belgesi alindi mi? -/
  definitiveInsolvencyCertificate            : TriBool := .unknown
  /-- m. 585/1-2 & m. 585/3: Borclu aleyhine Turkiye'de takibat imkansiz hale geldi mi? -/
  pursuitInTurkiyeImpossible                 : TriBool := .unknown
  /-- m. 585/1-2 (yalniz olagan adi kefalet; m. 585/3 icin tek basina YETERSIZ):
      Turkiye'de takibat onemli olcude guclesti mi? (Acik dokulu degerlendirme.) -/
  pursuitInTurkiyeSignificantlyDifficult     : TriBool := .unknown
  /-- m. 585/1-3 & m. 585/2 (yalniz olagan adi kefalet; m. 585/3 icin tek basina YETERSIZ):
      Borclunun iflasina karar verildi mi? -/
  principalDebtorBankrupt                    : TriBool := .unknown
  /-- m. 585/1-4 & m. 585/2 (yalniz olagan adi kefalet; m. 585/3 icin tek basina YETERSIZ):
      Borcluya konkordato mehli verildi mi? -/
  principalDebtorConcordatMoratorium         : TriBool := .unknown
  /-- B3 (`m. 585/3` acigin kapatilmasi kefaleti): Konkordato kesinlesmis mi? -/
  concordatConfirmed                         : TriBool := .unknown
  /-- B3 (`m. 585/3` son cumle): Sozlesmede, bu durumlarda dahi alacaklinin once asil
      borcluya basvurmak zorunda oldugu kararlastirilmis mi? -/
  contractRequiresPriorDebtorPursuit         : TriBool := .unknown
  /-- m. 585/2: Alacak kefaletten once veya kefalet sirasinda rehinle de guvence altina alinmis mi? -/
  claimSecuredByPriorOrContemporaneousPledge : TriBool := .unknown
  /-- m. 585/2: Rehin oncelikle paraya cevrildi mi? -/
  pledgeExhaustedFirst                       : TriBool := .unknown
  /-- M2: Kefil aleyhine dogrudan takip tarihi (`none` varsayilan). -/
  pursuitDate                                : Option SimpleDate := none
  /-- Asil borcun muacceliyet tarihi (iflasla erkene cekilmis olabilir). -/
  principalDebtDueDate                       : Option SimpleDate := none
  /-- M7 (`TBK m. 590/1`): Belirlenen sozlesmesel vade tarihi (iflas halinde dahi bu tarihten
      once kefile karsi takibat yapilamaz). -/
  agreedDueDate                              : Option SimpleDate := none
  /-- Kefalet sozlesmesinin kuruldugu tarih (m. 598/3 on yillik sure; verilmezse bu sure
      denetlenmez). -/
  formationDate                              : Option SimpleDate := none
  /-- Kefil gercek kisi mi, tuzel kisi mi (m. 598/3 yalniz gercek kisi)? -/
  guarantorKind                              : GuarantorKind := .naturalPerson
  /-- m. 598/5 uyarinca uzatilmis kefalet suresinin son gunu. -/
  extendedUntil                              : Option SimpleDate := none
  /-- 6502 m. 4/6: teminat tuketicinin edimine karsilik mi? (her ne isim altinda olursa
      olsun adi kefalet sayilir) -/
  guaranteesConsumerObligation               : Bool := false
  deriving DecidableEq, Repr

/-- TBK m. 585 & m. 590/1 kefalet takip sonucu kategorisi. -/
inductive SimpleSuretyPursuitOutcome where
  | outsideSimpleSuretyScope
  | directPursuitPermitted
  | barredBySubsidiarityDefenseM585_1
  | barredByLossGuaranteeDefenseM585_3
  | barredByPledgeDefenseM585_2
  | invalidDateOrPrematurePursuit
  | expiredTenYearsM598_3
  | undeterminedPursuitPrerequisites
  deriving DecidableEq, Repr

structure SimpleSuretyPursuitResult where
  verdict : Verdict
  outcome : SimpleSuretyPursuitOutcome
  deriving DecidableEq

/-- `TBK m. 585/2` rehnin paraya cevrilmesi defi degerlendirmesi (iflas veya konkordato mehli ile yenilir). -/
def evalPledgeDefenseM585_2 (inp : SimpleSuretyPursuitInputM585) : Verdict :=
  let bankOrConc := triOr inp.principalDebtorBankrupt inp.principalDebtorConcordatMoratorium
  if bankOrConc == .yes then
    Verdict.mkSat
  else if inp.claimSecuredByPriorOrContemporaneousPledge == .no then
    Verdict.mkSat
  else if inp.pledgeExhaustedFirst == .yes then
    Verdict.mkSat
  else if inp.claimSecuredByPriorOrContemporaneousPledge == .yes then
    if bankOrConc == .no then
      match inp.pledgeExhaustedFirst with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "tbk6098_m585_2_pledge_must_be_exhausted_first"
      | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_2_pledge_exhaustion_unknown")
    else
      Verdict.mkUndet (.missingFact "tbk6098_m585_2_bankruptcy_or_concordat_unknown")
  else
    Verdict.mkUndet (.missingFact "tbk6098_m585_2_pledge_existence_unknown")

/-- `TBK m. 590/1` & muacceliyet zamanlama denetimi (tum takvim tarihlerinin gecerli oldugu
    bilindikten sonra cagrilir). -/
def evalPursuitTimingM590_1 (inp : SimpleSuretyPursuitInputM585) : Verdict :=
  match inp.pursuitDate with
  | none =>
      Verdict.mkUndet (.missingFact "tbk6098_m585_pursuit_date_missing")
  | some pd =>
      let agreedCheck : Option Verdict :=
        match inp.agreedDueDate with
        | some agreedD =>
            if lexDateLe agreedD pd then none
            else some (Verdict.mkViol "tbk6098_m590_1_pursuit_before_agreed_due_date")
        | none => none
      match agreedCheck with
      | some v => v
      | none =>
          let dueCheck : Option Verdict :=
            match inp.principalDebtDueDate with
            | some dueD =>
                if lexDateLe dueD pd then none
                else some (Verdict.mkViol "tbk6098_m585_pursuit_before_debt_due")
            | none => none
          match dueCheck with
          | some v => v
          | none =>
              match inp.agreedDueDate with
              | some _ => Verdict.mkSat
              | none =>
                  if inp.principalDebtorBankrupt == .no && inp.principalDebtDueDate.isSome then
                    Verdict.mkSat
                  else if inp.principalDebtorBankrupt == .yes then
                    Verdict.mkUndet (.missingFact "tbk6098_m590_1_agreed_due_date_missing")
                  else
                    Verdict.mkUndet (.missingFact "tbk6098_m590_1_due_date_or_bankruptcy_unknown")

/-- 6502 m. 4/6 uyarinca uygulanacak kefalet turu. -/
def effectiveSuretyTypeM4_6 (inp : SimpleSuretyPursuitInputM585) : SuretyType :=
  if inp.guaranteesConsumerObligation then .simpleSurety else inp.suretyType

/-- m. 598/3: gercek kisinin kefaleti kurulustan on yil sonra (uzatma yoksa) sona erer. -/
def suretyTenYearStatusM598 (inp : SimpleSuretyPursuitInputM585) : Option Verdict :=
  match inp.guarantorKind, inp.formationDate, inp.pursuitDate with
  | .naturalPerson, some fd, some pd =>
      if !lexDateLe ⟨2012, 7, 1⟩ fd then
        some (Verdict.mkUndet (.missingFact "tbk6101_pre_2012_old_law"))
      else
        let endDate := inp.extendedUntil.getD ⟨fd.year + 10, fd.month, fd.day⟩
        if lexDateLe pd endDate then none
        else some (Verdict.mkViol "tbk6098_m598_3_ten_year_expiry")
  | _, _, _ => none

/-- 6098 TBK m. 585/1-3 & m. 590/1 adi kefalet, acigin kapatilmasi kefaleti, rehin defi ve
    belirlenen vade oncesi takip yasagi degerlendiricisi. -/
def evalSimpleSuretyDirectPursuitM585Core (inp : SimpleSuretyPursuitInputM585) :
    SimpleSuretyPursuitResult :=
  if !(optDateValid inp.pursuitDate && optDateValid inp.principalDebtDueDate && optDateValid inp.agreedDueDate) then
    ⟨Verdict.mkViol "tbk6098_m585_invalid_calendar_date", .invalidDateOrPrematurePursuit⟩
  else
    let vTiming := evalPursuitTimingM590_1 inp
    if vTiming.status == .viol then
      ⟨vTiming, .invalidDateOrPrematurePursuit⟩
    else
      match inp.suretyType with
      | .jointSurety =>
          if vTiming.status == .sat then
            -- m. 586 kosullari (gecikme ve sonucsuz ihtar veya aciz; rehin sirasi) burada
            -- denetlenmez
            ⟨Verdict.mkUndet (.missingFact "tbk6098_m586_prerequisites_not_assessed"),
              .outsideSimpleSuretyScope⟩
          else
            ⟨vTiming, .undeterminedPursuitPrerequisites⟩
      | .simpleSurety =>
          -- Prong 1: TBK m. 585/1 olagan adi kefalet dogrudan takip istisnalari (1..4)
          let v1 :=
            triToVerdict "tbk6098_m585_1_1_insolvency_cert_unknown"
              "tbk6098_m585_1_1_no_insolvency_cert" inp.definitiveInsolvencyCertificate
          let v2a :=
            triToVerdict "tbk6098_m585_1_2_turkiye_impossible_unknown"
              "tbk6098_m585_1_2_turkiye_not_impossible" inp.pursuitInTurkiyeImpossible
          let v2b :=
            match inp.pursuitInTurkiyeSignificantlyDifficult with
            | .yes     => Verdict.mkSat
            | .no      => Verdict.mkViol "tbk6098_m585_1_2_turkiye_not_difficult"
            | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk585_1_2_turkiye_takibat_onemli_guclesme"))
          let v3 :=
            triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown"
              "tbk6098_m585_1_3_not_bankrupt" inp.principalDebtorBankrupt
          let v4 :=
            triToVerdict "tbk6098_m585_1_4_concordat_unknown"
              "tbk6098_m585_1_4_no_concordat_moratorium" inp.principalDebtorConcordatMoratorium
          let vDirect :=
            Verdict.orAll "tbk6098_m585_1_must_pursue_principal_debtor_first" [v1, v2a, v2b, v3, v4]
          let vPledge := evalPledgeDefenseM585_2 inp
          let comb := Verdict.andAll [vTiming, vDirect, vPledge]
          let out : SimpleSuretyPursuitOutcome :=
            match vDirect.status, vPledge.status, vTiming.status with
            | .viol, _, _       => .barredBySubsidiarityDefenseM585_1
            | _, .viol, _       => .barredByPledgeDefenseM585_2
            | .sat, .sat, .sat  => .directPursuitPermitted
            | _, _, _           => .undeterminedPursuitPrerequisites
          ⟨comb, out⟩
      | .lossGuarantee =>
          -- B3: TBK m. 585/3 acigin kapatilmasi kefaleti.
          -- Yalniz (1) kesin aciz belgesi, (2) Turkiye'de takibin imkansizligi veya
          -- (3) konkordatonun kesinlesmesi yeterlidir; onemli guclesme, iflas ve
          -- konkordato mehli tek basina YETERSIZDIR.
          let vAciz :=
            triToVerdict "tbk6098_m585_3_insolvency_cert_unknown"
              "tbk6098_m585_3_no_insolvency_cert" inp.definitiveInsolvencyCertificate
          let vImp :=
            triToVerdict "tbk6098_m585_3_turkiye_impossible_unknown"
              "tbk6098_m585_3_turkiye_not_impossible" inp.pursuitInTurkiyeImpossible
          let vConcConf :=
            triToVerdict "tbk6098_m585_3_concordat_confirmed_unknown"
              "tbk6098_m585_3_concordat_not_confirmed" inp.concordatConfirmed
          let vLossGrounds :=
            Verdict.orAll "tbk6098_m585_3_loss_guarantee_prerequisites_not_met"
              [vAciz, vImp, vConcConf]
          let vContractClause : Verdict :=
            match inp.contractRequiresPriorDebtorPursuit with
            | .no      => Verdict.mkSat
            | .yes     => Verdict.mkViol "tbk6098_m585_3_contract_requires_prior_debtor_pursuit"
            | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_3_contract_clause_unknown")
          let vDirectLoss := Verdict.and vLossGrounds vContractClause
          let vPledge := evalPledgeDefenseM585_2 inp
          let comb := Verdict.andAll [vTiming, vDirectLoss, vPledge]
          let out : SimpleSuretyPursuitOutcome :=
            match vDirectLoss.status, vPledge.status, vTiming.status with
            | .viol, _, _       => .barredByLossGuaranteeDefenseM585_3
            | _, .viol, _       => .barredByPledgeDefenseM585_2
            | .sat, .sat, .sat  => .directPursuitPermitted
            | _, _, _           => .undeterminedPursuitPrerequisites
          ⟨comb, out⟩

/-- Takip degerlendirmesi: 6502 m. 4/6 (tuketici teminati adi kefalettir) ve TBK m. 598/3
    (gercek kisi kefaletinde on yil) uygulandiktan sonra m. 585 ve m. 590/1. -/
def evalSimpleSuretyDirectPursuitM585 (inp : SimpleSuretyPursuitInputM585) :
    SimpleSuretyPursuitResult :=
  if !(optDateValid inp.formationDate && optDateValid inp.extendedUntil) then
    ⟨Verdict.mkViol "tbk6098_m585_invalid_calendar_date", .invalidDateOrPrematurePursuit⟩
  else match suretyTenYearStatusM598 inp with
  | some v => ⟨v, .expiredTenYearsM598_3⟩
  | none =>
      evalSimpleSuretyDirectPursuitM585Core
        { inp with suretyType := effectiveSuretyTypeM4_6 inp }

/-- Kurulus tarihi, uzatma ve tuketici teminati girilmemis (yalin) takip girdisi. -/
def isPlainPursuit (inp : SimpleSuretyPursuitInputM585) : Bool :=
  inp.formationDate.isNone && inp.extendedUntil.isNone && !inp.guaranteesConsumerObligation

theorem evalSimpleSuretyDirectPursuitM585_eq_core (inp : SimpleSuretyPursuitInputM585)
    (h : isPlainPursuit inp = true) :
    evalSimpleSuretyDirectPursuitM585 inp = evalSimpleSuretyDirectPursuitM585Core inp := by
  unfold isPlainPursuit at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
    Bool.not_true] at h
  obtain ⟨⟨hf, he⟩, hc⟩ := h
  have hst : effectiveSuretyTypeM4_6 inp = inp.suretyType := by
    simp [effectiveSuretyTypeM4_6, hc]
  have hten : suretyTenYearStatusM598 inp = none := by
    unfold suretyTenYearStatusM598
    rw [hf]
    cases inp.guarantorKind <;> rfl
  unfold evalSimpleSuretyDirectPursuitM585
  rw [hten, hst, hf, he]
  rfl

/-- 6502 m. 4/6 ve TBK m. 598/3 taniklari. -/
theorem surety_consumer_and_ten_year_witnesses :
    (evalSimpleSuretyDirectPursuitM585
      { suretyType := .jointSurety, guaranteesConsumerObligation := true, pursuitDate := some ⟨2025, 3, 3⟩,
        agreedDueDate := some ⟨2025, 1, 6⟩, definitiveInsolvencyCertificate := .no,
        pursuitInTurkiyeImpossible := .no, pursuitInTurkiyeSignificantlyDifficult := .no,
        principalDebtorBankrupt := .no, principalDebtorConcordatMoratorium := .no }).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585
      { formationDate := some ⟨2013, 1, 10⟩, pursuitDate := some ⟨2024, 1, 10⟩,
        agreedDueDate := some ⟨2014, 1, 10⟩ }).outcome = .expiredTenYearsM598_3 ∧
    (evalSimpleSuretyDirectPursuitM585
      { formationDate := some ⟨2013, 1, 10⟩, pursuitDate := some ⟨2024, 1, 10⟩,
        agreedDueDate := some ⟨2014, 1, 10⟩ }).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585
      { suretyType := .jointSurety, pursuitDate := some ⟨2025, 3, 3⟩,
        agreedDueDate := some ⟨2025, 1, 6⟩ }).verdict.status = .undet := by
  decide

/-! ### 6. Kanonik senaryolar, duyarlilik taniklari ve negatif kontrol tabanlari -/

/-- Tum unsurlari tam gecerli adi kefalet tabani (2026-05-10, onceden yazili es rizali). -/
def witnessValidMarriedSimpleSurety : PersonalSecurityCase :=
  { instrument := .suretyship
    guarantorKind := .naturalPerson
    guarantorHasCapacity := .yes
    formM583 :=
      { actKind := .suretyContract
        suretyType := .simpleSurety
        inWriting := .yes
        maxAmountStated := .yes
        suretyDateStated := .yes
        suretyDate := some ⟨2026, 5, 10⟩
        maxAmountHandwritten := .yes
        dateHandwritten := .yes }
    spousalConsentM584 :=
      { guarantorKind := .naturalPerson
        formationDate := some ⟨2026, 5, 10⟩
        isMarried := .yes
        hasCourtSeparationDecree := .no
        hasLegalRightToLiveSeparately := .no
        spousalConsentWritten := .yes
        spousalConsentDate := some ⟨2026, 5, 9⟩
        isRegisteredCommercialEnterpriseOwner := .no
        isCommercialCompanyShareholderOrManager := .no
        suretyRelatesToEnterpriseOrCompany := .no
        isRegisteredArtisanOrTradesperson := .no
        suretyRelatesToProfessionalActivity := .no
        isLaw5570InterestSupportedPublicBankLoan := .no
        isCooperativeMemberCreditLoan := .no } }

/-- NC46 tanigi 1: Yalniz azami miktar kefilin el yazisiyla yazilmamis (`TBK m. 583/1`). -/
def witnessSuretyMissingHandwrittenMaxAmount : PersonalSecurityCase :=
  { witnessValidMarriedSimpleSurety with
    formM583 := { witnessValidMarriedSimpleSurety.formM583 with maxAmountHandwritten := .no } }

/-- NC46 tanigi 2: Evli gercek kiside muafiyet yokken yalniz es rizasi eksik (`TBK m. 584/1`). -/
def witnessSuretyMissingSpousalConsent : PersonalSecurityCase :=
  { witnessValidMarriedSimpleSurety with
    spousalConsentM584 :=
      { witnessValidMarriedSimpleSurety.spousalConsentM584 with
        spousalConsentWritten := .no
        spousalConsentDate := none } }

/-- NC47 tanigi & R1 duyarlilik tanigi: Evli gercek kisi tarafindan muafiyetsiz ve es rizasiz
    verilen, TTK m. 701/3 uyarinca on yuzde imzali gecerli kambiyo avali.
    Baglayici `r_bindingIbbgk2018` altinda `.sat`; 2018 oncesi `r_pre2018DoctrinalExtension`
    altinda `.viol`. -/
def witnessMarriedAvalWithoutSpousalConsent : PersonalSecurityCase :=
  { instrument := .negotiableAvalTtkM700
    guarantorKind := .naturalPerson
    guarantorHasCapacity := .yes
    spousalConsentM584 :=
      { witnessSuretyMissingSpousalConsent.spousalConsentM584 with
        formationDate := some ⟨2026, 5, 2⟩ }
    avalTtkM700 :=
      { instrumentKind := .billOfExchange
        placement := .faceOfBill
        coverageScope := .fullAmount
        signedByAvalist := .yes
        explicitAvalPhrase := .no
        signerIsDraweeOrDrawer := .no
        avalistIsDrawee := .no
        specifiedAccount := .unspecified
        underlyingFormalDefect := .no
        underlyingSubstantiveInvalidity := .no
        avalistPaidInstrument := .no
        instrumentIssueDate := some ⟨2026, 5, 1⟩
        avalDate := some ⟨2026, 5, 2⟩ } }

/-- R2 duyarlilik tanigi: Taban m. 583/1 unsurlari ve es rizasi tam, fakat muteselsil sifat
    el yazisiyla yazilmamis kefalet. -/
def witnessJointSuretyMissingJointHandwriting : PersonalSecurityCase :=
  { witnessValidMarriedSimpleSurety with
    formM583 :=
      { witnessValidMarriedSimpleSurety.formM583 with
        suretyType := .jointSurety
        jointCapacityHandwritten := .no } }

/-- m2: R3 duyarlilik tanigi: Gercek kisi tarafindan verilen, sekil ve el yazisi unsurlari tam
    fakat yalniz es rizasi eksik kisisel garanti sozlesmesi (`TBK m. 603`). -/
def witnessNaturalPersonGuaranteeMissingConsent : PersonalSecurityCase :=
  { witnessSuretyMissingSpousalConsent with
    instrument := .guaranteeContractM603 }

/-- R4 duyarlilik tanigi: Es rizasiz sonradan degisiklikte miktar artmiyor, muteselsile
    donusmuyor, ancak guvencelerin onemli olcude azalip azalmadigi `.unknown`. -/
def witnessAmendmentUnknownSecurityReduction : SpousalConsentInputM584 :=
  { witnessSuretyMissingSpousalConsent.spousalConsentM584 with
    isSubsequentAmendment := true
    amendmentIncreasesMaxAmount := .no
    amendmentConvertsSimpleToJoint := .no
    amendmentSignificantlyReducesSecurities := .unknown }

/-! ### 7. Yardimci cebirsel lemmalar -/

private theorem verdict_and_ne_conf (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_or_ne_conf (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.or a b).status ≠ .conf := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.or, statusOr]

private theorem verdict_and_status_viol_of_left (a b : Verdict)
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_status_viol_of_right (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases ha' : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_or_sat_of_left (a b : Verdict)
    (ha : a.status = .sat) (hb : b.status ≠ .conf) :
    (Verdict.or a b).status = .sat := by
  cases hb' : b.status <;> simp_all [Verdict.or, statusOr]

private theorem verdict_or_sat_of_right (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status = .sat) :
    (Verdict.or a b).status = .sat := by
  cases ha' : a.status <;> simp_all [Verdict.or, statusOr]

private theorem triToVerdict_ne_conf (m v : String) (t : TriBool) :
    (triToVerdict m v t).status ≠ .conf := by
  cases t <;> simp [triToVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem andAll_ne_conf : ∀ (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) → (Verdict.andAll vs).status ≠ .conf
  | [], _ => by simp [Verdict.andAll, Verdict.mkSat]
  | v :: vs, h => by
      have hfold : ∀ (acc : Verdict) (xs : List Verdict),
          acc.status ≠ .conf → (∀ x ∈ xs, x.status ≠ .conf) →
          (xs.foldl Verdict.and acc).status ≠ .conf := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro ha _; exact ha
        | cons x xs ih =>
            intro ha hxs
            simp only [List.foldl]
            apply ih
            · exact verdict_and_ne_conf acc x ha (hxs x (by simp))
            · intro y hy; exact hxs y (by simp [hy])
      simp only [Verdict.andAll]
      exact hfold v vs (h v (by simp)) (fun y hy => h y (by simp [hy]))

private theorem andAll_viol_of_mem : ∀ (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) → (∃ v ∈ vs, v.status = .viol) →
    (Verdict.andAll vs).status = .viol
  | [], _, ⟨v, hv, _⟩ => by simp at hv
  | v :: vs, hnc, ⟨w, hw, hwv⟩ => by
      have hfold_keep : ∀ (acc : Verdict) (xs : List Verdict),
          acc.status = .viol → (∀ x ∈ xs, x.status ≠ .conf) →
          (xs.foldl Verdict.and acc).status = .viol := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro ha _; exact ha
        | cons x xs ih =>
            intro ha hxs
            simp only [List.foldl]
            apply ih
            · exact verdict_and_status_viol_of_left acc x ha (hxs x (by simp))
            · intro y hy; exact hxs y (by simp [hy])
      have hfold_find : ∀ (acc : Verdict) (xs : List Verdict),
          acc.status ≠ .conf → (∀ x ∈ xs, x.status ≠ .conf) →
          (∃ x ∈ xs, x.status = .viol) →
          (xs.foldl Verdict.and acc).status = .viol := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro _ _ ⟨x, hx, _⟩; simp at hx
        | cons x xs ih =>
            intro ha hxs ⟨y, hy, hyv⟩
            simp only [List.foldl]
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hfold_keep (Verdict.and acc y) xs
                (verdict_and_status_viol_of_right acc y ha hyv)
                (fun z hz => hxs z (by simp [hz]))
            · exact ih (Verdict.and acc x)
                (verdict_and_ne_conf acc x ha (hxs x (by simp)))
                (fun z hz => hxs z (by simp [hz]))
                ⟨y, hy', hyv⟩
      simp only [Verdict.andAll]
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hfold_keep w vs hwv (fun z hz => hnc z (by simp [hz]))
      · exact hfold_find v vs (hnc v (by simp)) (fun z hz => hnc z (by simp [hz])) ⟨w, hw', hwv⟩

private theorem orAll_sat_of_mem : ∀ (fb : String) (vs : List Verdict),
    (∀ v ∈ vs, v.status ≠ .conf) → (∃ v ∈ vs, v.status = .sat) →
    (Verdict.orAll fb vs).status = .sat
  | _, [], _, ⟨v, hv, _⟩ => by simp at hv
  | fb, v :: vs, hnc, ⟨w, hw, hws⟩ => by
      have hfold_keep : ∀ (acc : Verdict) (xs : List Verdict),
          acc.status = .sat → (∀ x ∈ xs, x.status ≠ .conf) →
          (xs.foldl Verdict.or acc).status = .sat := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro ha _; exact ha
        | cons x xs ih =>
            intro ha hxs
            simp only [List.foldl]
            apply ih
            · exact verdict_or_sat_of_left acc x ha (hxs x (by simp))
            · intro y hy; exact hxs y (by simp [hy])
      have hfold_find : ∀ (acc : Verdict) (xs : List Verdict),
          acc.status ≠ .conf → (∀ x ∈ xs, x.status ≠ .conf) →
          (∃ x ∈ xs, x.status = .sat) →
          (xs.foldl Verdict.or acc).status = .sat := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro _ _ ⟨x, hx, _⟩; simp at hx
        | cons x xs ih =>
            intro ha hxs ⟨y, hy, hys⟩
            simp only [List.foldl]
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hfold_keep (Verdict.or acc y) xs
                (verdict_or_sat_of_right acc y ha hys)
                (fun z hz => hxs z (by simp [hz]))
            · exact ih (Verdict.or acc x)
                (verdict_or_ne_conf acc x ha (hxs x (by simp)))
                (fun z hz => hxs z (by simp [hz]))
                ⟨y, hy', hys⟩
      simp only [Verdict.orAll]
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hfold_keep w vs hws (fun z hz => hnc z (by simp [hz]))
      · exact hfold_find v vs (hnc v (by simp)) (fun z hz => hnc z (by simp [hz])) ⟨w, hw', hws⟩

private theorem base_date_stated_ne_conf (inp : SuretyFormInputM583) :
    (match inp.suretyDateStated with
     | .yes =>
         match inp.suretyDate with
         | some d => if isValidSimpleDate d then Verdict.mkSat
                     else Verdict.mkViol "tbk6098_m583_invalid_calendar_date"
         | none => Verdict.mkUndet (.missingFact "tbk6098_m583_1_surety_date_value_missing")
     | .no => Verdict.mkViol "tbk6098_m583_1_date_not_stated"
     | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m583_1_date_stated_unknown")).status ≠ .conf := by
  cases inp.suretyDateStated
  · cases inp.suretyDate with
    | none => simp [Verdict.mkUndet]
    | some d => cases hv : isValidSimpleDate d <;> simp [hv, Verdict.mkSat, Verdict.mkViol]
  · simp [Verdict.mkViol]
  · simp [Verdict.mkUndet]

private theorem evalBaseFormElementsM583_ne_conf (inp : SuretyFormInputM583) :
    (evalBaseFormElementsM583 inp).status ≠ .conf := by
  unfold evalBaseFormElementsM583
  apply andAll_ne_conf
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact triToVerdict_ne_conf _ _ _
  · exact triToVerdict_ne_conf _ _ _
  · exact triToVerdict_ne_conf _ _ _
  · exact base_date_stated_ne_conf inp
  · exact triToVerdict_ne_conf _ _ _

private theorem evalQualifiedFormM583_ne_conf (r : SuretyAvalReading) (inp : SuretyFormInputM583) :
    (evalQualifiedFormM583 r inp).requestedTypeVerdict.status ≠ .conf ∧
    (evalQualifiedFormM583 r inp).contractSurvivalVerdict.status ≠ .conf := by
  unfold evalQualifiedFormM583
  have hb := evalBaseFormElementsM583_ne_conf inp
  cases inp.suretyType
  · exact ⟨hb, hb⟩
  · have hj := triToVerdict_ne_conf "tbk6098_m583_1_joint_capacity_handwritten_unknown"
      "tbk6098_m583_1_joint_capacity_not_handwritten" inp.jointCapacityHandwritten
    have hreq := verdict_and_ne_conf _ _ hb hj
    cases r.missingJointHandwritingConvertsToSimple
    · exact ⟨hreq, hreq⟩
    · exact ⟨hreq, hb⟩
  · exact ⟨hb, hb⟩

private theorem evalSuretyFormM583_ne_conf (r : SuretyAvalReading) (inp : SuretyFormInputM583) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status ≠ .conf ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status ≠ .conf := by
  unfold evalSuretyFormM583
  cases hd : (optDateValid inp.suretyDate && optDateValid inp.originalContractDate)
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hc : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true)
    · simp [Verdict.mkViol]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases inp.actKind
      · exact evalQualifiedFormM583_ne_conf r inp
      · exact evalQualifiedFormM583_ne_conf r inp
      · exact evalQualifiedFormM583_ne_conf r inp
      · have hw := triToVerdict_ne_conf "tbk6098_m583_2_limit_writing_unknown"
          "tbk6098_m583_2_limit_not_in_writing" inp.inWriting
        exact ⟨hw, hw⟩
      · cases inp.amendmentIncreasesLiability
        · exact evalQualifiedFormM583_ne_conf r inp
        · simp [Verdict.mkSat]
        · dsimp only
          split
          · simp [Verdict.mkSat]
          · split
            · simp [Verdict.mkSat, Verdict.mkUndet]
            · simp [Verdict.mkUndet]

private theorem evalConsentSubmissionM584_1_ne_conf (inp : SpousalConsentInputM584) :
    (evalConsentSubmissionM584_1 inp).status ≠ .conf := by
  unfold evalConsentSubmissionM584_1
  cases inp.spousalConsentWritten
  · cases inp.formationDate with
    | none => simp [Verdict.mkUndet]
    | some fd =>
        cases inp.spousalConsentDate with
        | none => simp [Verdict.mkUndet]
        | some cd =>
            cases hlt : lexDateLt cd fd
            · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
              cases heq : (cd == fd)
              · simp [Verdict.mkViol]
              · simp only [↓reduceIte]
                cases inp.sameDayConsentTiming <;>
                  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
            · simp [hlt, Verdict.mkSat]
  · simp [Verdict.mkViol]
  · simp [Verdict.mkUndet]

private theorem evalSpousalConsentM584_ne_conf (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) :
    (evalSpousalConsentM584 r inp).verdict.status ≠ .conf := by
  unfold evalSpousalConsentM584
  split
  · simp [Verdict.mkUndet]
  unfold evalSpousalConsentM584Core
  cases hd : (optDateValid inp.formationDate && optDateValid inp.spousalConsentDate)
  · simp [Verdict.mkViol]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases inp.guarantorKind
    · cases inp.isMarried
      · dsimp only
        split
        · simp [Verdict.mkSat]
        · split
          · simp [Verdict.mkSat]
          · split
            · simp [Verdict.mkSat]
            · split
              · simp [Verdict.mkSat]
              · split
                · split <;> simp [Verdict.mkUndet]
                · split
                  · simp [Verdict.mkUndet]
                  · split
                    · simp [Verdict.mkUndet]
                    · have hc := evalConsentSubmissionM584_1_ne_conf inp
                      cases hs : (evalConsentSubmissionM584_1 inp).status
                      · simp [hs]
                      · dsimp only
                        by_cases hw : (inp.spousalConsentWritten == .no) = true <;> simp [hw, hs]
                      · simp [hs]
                      · exact absurd hs hc
      · simp [Verdict.mkSat]
      · dsimp only
        split
        · simp [Verdict.mkSat]
        · split
          · simp [Verdict.mkSat]
          · split
            · simp [Verdict.mkSat]
            · split <;> simp [Verdict.mkSat, Verdict.mkUndet]
    · simp [Verdict.mkSat]

private theorem evalAvalTtkM700_702_ne_conf (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : !(a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = true) :
    (evalAvalTtkM700_702 r gk a s).verdict.status ≠ .conf := by
  unfold evalAvalTtkM700_702
  dsimp only
  have hFalse : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false := by
    cases h : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) <;> simp_all
  simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
  have httk : (if !(optDateValid a.instrumentIssueDate && optDateValid a.avalDate) then
      Verdict.mkViol "ttk6102_m701_invalid_calendar_date"
    else
      Verdict.andAll [
        (match a.coverageScope with
         | .fullAmount => Verdict.mkSat
         | .partialAmount covered total =>
             if 0 < covered && covered ≤ total then Verdict.mkSat
             else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"),
        (match a.instrumentKind with
         | .billOfExchange | .promissoryNote => Verdict.mkSat
         | .cheque =>
             match a.avalistIsDrawee with
             | .yes => Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval"
             | .no  => Verdict.mkSat
             | .unknown =>
                 if a.signerIsDraweeOrDrawer == .no then Verdict.mkSat
                 else Verdict.mkUndet (.missingFact "ttk6102_m794_2_cheque_drawee_status_unknown")),
        (match a.instrumentIssueDate, a.avalDate with
         | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
         | some _, none => Verdict.mkSat
         | some id, some ad =>
             if lexDateLe id ad then Verdict.mkSat
             else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")),
        triToVerdict "ttk6102_m701_2_aval_signature_unknown"
          "ttk6102_m701_2_aval_not_signed" a.signedByAvalist,
        (match a.placement with
         | .separateDocument => Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge"
         | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_1_placement_unknown")
         | .faceOfBill =>
             Verdict.or
               (triToVerdict "ttk6102_m701_2_phrase_unknown"
                 "ttk6102_m701_2_no_explicit_phrase" a.explicitAvalPhrase)
               (match (if a.avalistIsDrawee == .yes then TriBool.yes else a.signerIsDraweeOrDrawer) with
                | .no      => Verdict.mkSat
                | .yes     => Verdict.mkViol "ttk6102_m701_3_face_signer_is_drawee_or_drawer"
                | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_3_signer_role_unknown"))
         | .backOfBill | .allonge =>
             triToVerdict "ttk6102_m701_2_phrase_unknown"
               "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" a.explicitAvalPhrase),
        (match a.underlyingFormalDefect with
         | .no      => Verdict.mkSat
         | .yes     => Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
         | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m702_2_formal_defect_unknown"))
      ]).status ≠ .conf := by
    cases hd : (optDateValid a.instrumentIssueDate && optDateValid a.avalDate)
    · simp [Verdict.mkViol]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply andAll_ne_conf
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · cases a.coverageScope with
        | fullAmount => simp [Verdict.mkSat]
        | partialAmount c t =>
            by_cases hb : (0 < c && c ≤ t) = true <;> simp [hb, Verdict.mkSat, Verdict.mkViol]
      · cases a.instrumentKind
        · simp [Verdict.mkSat]
        · simp [Verdict.mkSat]
        · cases a.avalistIsDrawee
          · simp [Verdict.mkViol]
          · simp [Verdict.mkSat]
          · by_cases hdd : (a.signerIsDraweeOrDrawer == .no) = true <;>
              simp [hdd, Verdict.mkSat, Verdict.mkUndet]
      · cases a.instrumentIssueDate with
        | none => simp [Verdict.mkUndet]
        | some id =>
            cases a.avalDate with
            | none => simp [Verdict.mkSat]
            | some ad =>
                by_cases hle : lexDateLe id ad = true <;>
                  simp [hle, Verdict.mkSat, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · cases hpl : a.placement
        · exact verdict_or_ne_conf _ _ (triToVerdict_ne_conf _ _ _)
            (by cases a.avalistIsDrawee <;> cases a.signerIsDraweeOrDrawer <;>
                  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet])
        · exact triToVerdict_ne_conf _ _ _
        · exact triToVerdict_ne_conf _ _ _
        · simp [Verdict.mkViol]
        · simp [Verdict.mkUndet]
      · cases a.underlyingFormalDefect <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  cases r.avalSubjectToTbkM584SpousalConsent
  · simpa using httk
  · exact verdict_and_ne_conf _ _ httk (evalSpousalConsentM584_ne_conf _ _)

/-! ### 8. Evrensel ve hedefli teoremler -/

/-! #### Grup A: Yorum uzayi, `PremiseKind` ve `2797 m. 45/5` kurumsal baglayicilik -/

/-- 1. Parametrik yorum uzayi tam `2^4 = 16` okumadan olusur. -/
theorem allReadings_length_16 : allSuretyAvalReadings.length = 16 := by
  decide

/-- 2. Aval / es rizasi koordinati kurumsal (`PremiseKind.institutional`) kokenlidir ve
    `Yargitay IBBGK 20.4.2018 E. 2017/4 K. 2018/5` kaydi gecerli takvim tarihine sahiptir. -/
theorem binding_ibbgk_2018_premise_is_institutional :
    coordinatePremiseKind .r1_avalSubjectToTbkM584SpousalConsent = .institutional ∧
    bindingIbbgk2018Premise.premiseKind = .institutional ∧
    bindingIbbgk2018Premise.statutoryBindingBasis = "2797_m45_5" ∧
    isValidSimpleDate bindingIbbgk2018Premise.decisionDate = true := by
  decide

/-- 3. Diger uc yorum koordinatinin normatif kokenleri (yorumsal, metinsel, yorumsal). -/
theorem coordinate_premise_kinds_match_sources :
    coordinatePremiseKind .r2_missingJointHandwritingConvertsToSimple = .interpretive ∧
    coordinatePremiseKind .r3_tbkM603ExtendsToNaturalPersonGuarantee = .textual ∧
    coordinatePremiseKind .r4_m584_2SecurityReductionOpenTexture = .interpretive := by
  decide

/-- 4. `r_bindingIbbgk2018` kabul edilen baglayici pozitif hukuk okumasidir. -/
theorem binding_ibbgk2018_is_admissible :
    isAdmissibleReading r_bindingIbbgk2018 = true ∧
    isAdmissibleAvalAxis r_bindingIbbgk2018 = true := by
  decide

/-- 5. `r_pre2018DoctrinalExtension` (2018 oncesi doktrin okumasi) `2797 m. 45/5` uyarinca
    kabul edilmezdir. -/
theorem pre2018_doctrinal_extension_is_inadmissible :
    isAdmissibleReading r_pre2018DoctrinalExtension = false ∧
    isAdmissibleAvalAxis r_pre2018DoctrinalExtension = false := by
  decide

/-- 6. Kabul edilen HER okuma `Yargitay IBBGK 2018/5` geregi avali TBK m. 584 disinda tutar. -/
theorem every_admissible_reading_follows_ibbgk2018_on_aval (r : SuretyAvalReading)
    (hAdm : isAdmissibleReading r = true) :
    r.avalSubjectToTbkM584SpousalConsent = false := by
  unfold isAdmissibleReading at hAdm
  cases h1 : r.avalSubjectToTbkM584SpousalConsent <;> simp_all

/-- 7. Kabul edilen HER okuma `TBK m. 603` kisisel guvence uzatimini ve `TBK m. 584/2`
    acik doku korunumunu uygular. -/
theorem every_admissible_reading_enforces_tbk_m603_and_open_texture (r : SuretyAvalReading)
    (hAdm : isAdmissibleReading r = true) :
    r.tbkM603ExtendsToNaturalPersonGuarantee = true ∧
    r.m584_2SecurityReductionOpenTexture = true := by
  rcases r with ⟨r1, r2, r3, r4⟩
  unfold isAdmissibleReading at hAdm
  cases r1 <;> cases r3 <;> cases r4 <;> simp_all

/-- 8. 16 okuma icinde yalniz 2 okuma kabul edilir (`r_bindingIbbgk2018` ve
    `r_bindingIbbgk2018_simpleConversion`), her ikisi de avalde ozdestir. -/
theorem admissible_readings_exact_list :
    allSuretyAvalReadings.filter isAdmissibleReading =
      [r_bindingIbbgk2018, r_bindingIbbgk2018_simpleConversion] := by
  decide

/-! #### Grup A2: B1 - Sifir yili reddi ve 1970 oncesi sozluksel kronoloji -/

/-- 9. B1: Sifir yili (`d.year = 0`) her ay ve gunde gecersizdir (`0000-01-01` dahil). -/
theorem isValidSimpleDate_rejects_year_zero (d : SimpleDate) (hz : d.year = 0) :
    isValidSimpleDate d = false := by
  simp [isValidSimpleDate, hz]

/-- 10. B1: Sifir yili somut ornegi ve 1970 oncesi `lexDateLe` siralamasi tam dogrudur. -/
theorem lexDateLe_pre1970_and_year_zero_exact :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    lexDateLe ⟨1969, 1, 1⟩ ⟨1968, 12, 31⟩ = false ∧
    lexDateLe ⟨1968, 12, 31⟩ ⟨1969, 1, 1⟩ = true ∧
    lexDateLt ⟨1968, 12, 31⟩ ⟨1969, 1, 1⟩ = true := by
  decide

/-- 11. B1: 1969 tarihli 4 alt sistem karsi ornegi (`1968-12-31` vs `1969-01-01`).
    `toEpochDay` kullanilsaydi dort test de yanlis `.sat` verecekti; `lexDateLe` ile:
    - m. 583/3 degisiklik ilk sozlesmeden once -> `.viol`,
    - m. 584/1 es rizasi kurulustan sonra -> `.viol`,
    - TTK m. 701 aval senet tarihinden once -> `.undet` (acik police incelemesi, `.sat` degil),
    - m. 585/590 takip vadeden once -> `.viol`. -/
theorem pre1970_four_subsystem_counterexamples :
    let amend1968 : SuretyFormInputM583 :=
      { witnessValidMarriedSimpleSurety.formM583 with
        actKind := .subsequentAmendment
        amendmentIncreasesLiability := .yes
        originalContractDate := some ⟨1969, 1, 1⟩
        suretyDate := some ⟨1968, 12, 31⟩ }
    let consent1969 : SpousalConsentInputM584 :=
      { witnessValidMarriedSimpleSurety.spousalConsentM584 with
        formationDate := some ⟨1968, 12, 31⟩
        spousalConsentDate := some ⟨1969, 1, 1⟩ }
    let aval1968 : AvalInputTtkM700 :=
      { witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 with
        instrumentIssueDate := some ⟨1969, 1, 1⟩
        avalDate := some ⟨1968, 12, 31⟩ }
    let pursuit1968 : SimpleSuretyPursuitInputM585 :=
      { suretyType := .simpleSurety
        definitiveInsolvencyCertificate := .yes
        claimSecuredByPriorOrContemporaneousPledge := .no
        pursuitDate := some ⟨1968, 12, 31⟩
        principalDebtDueDate := some ⟨1969, 1, 1⟩
        agreedDueDate := some ⟨1969, 1, 1⟩ }
    (evalSuretyFormM583 r_bindingIbbgk2018 amend1968).requestedTypeVerdict.status = .viol ∧
    (evalSpousalConsentM584Core r_bindingIbbgk2018 consent1969).verdict.status = .viol ∧
    (evalSpousalConsentM584Core r_bindingIbbgk2018 consent1969).outcome = .invalidRetroactiveConsent ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 consent1969).verdict.status = .undet ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson aval1968 {}).verdict.status = .undet ∧
    (evalSimpleSuretyDirectPursuitM585 pursuit1968).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 pursuit1968).outcome = .invalidDateOrPrematurePursuit := by
  decide

/-! #### Grup B: Alt Sistem 1 - Nitelikli yazili sekil ve el yazisi (`6098 TBK m. 583/1-3`) -/

/-- 12. Gecersiz takvim tarihi (`suretyDate` veya `originalContractDate`) tum okumalarda
    `.viol` uretir. -/
theorem m583_invalid_calendar_date_viol (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hInv : (optDateValid inp.suretyDate && optDateValid inp.originalContractDate) = false) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol ∧
    "tbk6098_m583_invalid_calendar_date" ∈ (evalSuretyFormM583 r inp).requestedTypeVerdict.violations := by
  simp [evalSuretyFormM583, hInv, Verdict.mkViol]

/-- 13. `TBK m. 583/3`: Degisiklik tarihi ilk sozlesme tarihinden onceyse kronoloji ihlali
    nedeniyle `.viol` uretilir. -/
theorem m583_3_amendment_predating_original_viol (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (origD amendD : SimpleDate)
    (hAct : inp.actKind = .subsequentAmendment)
    (hOrig : inp.originalContractDate = some origD)
    (hAmend : inp.suretyDate = some amendD)
    (hValid : isValidSimpleDate origD = true ∧ isValidSimpleDate amendD = true)
    (hOrder : lexDateLe origD amendD = false) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    "tbk6098_m583_3_amendment_predates_original" ∈ (evalSuretyFormM583 r inp).requestedTypeVerdict.violations := by
  simp [evalSuretyFormM583, hAct, hOrig, hAmend, optDateValid, hValid.1, hValid.2, hOrder, Verdict.mkViol]

/-- 14. `TBK m. 583/3`: Kefilin sorumlulugunu artirmayan sonradan degisiklik nitelikli
    kefalet sekline tabi degildir (`.sat`). -/
theorem m583_3_non_increasing_amendment_exempt (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hAct : inp.actKind = .subsequentAmendment)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.originalContractDate, inp.suretyDate with
               | some origD, some amendD => lexDateLe origD amendD = true
               | _, _ => True)
    (hNoInc : inp.amendmentIncreasesLiability = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .sat ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .sat ∧
    (evalSuretyFormM583 r inp).binding = .exemptNonIncreasingAmendment := by
  unfold evalSuretyFormM583
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAct]
  cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;>
    simp_all [Verdict.mkSat]

/-- 15. `TBK m. 583/3`: Sonradan degisikligin sorumlulugu artirip artirmadigi `.unknown`
    iken nitelikli sekil henuz tam saglanmamissa sonuc `.undet` kalir. -/
theorem m583_3_unknown_liability_increase_undet (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hAct : inp.actKind = .subsequentAmendment)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.originalContractDate, inp.suretyDate with
               | some origD, some amendD => lexDateLe origD amendD = true
               | _, _ => True)
    (hUnk : inp.amendmentIncreasesLiability = .unknown)
    (hNotSat : (evalQualifiedFormM583 r inp).requestedTypeVerdict.status ≠ .sat) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .undet ∧
    (evalSuretyFormM583 r inp).binding = .undeterminedForm := by
  have hch : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true) = true := by
    rw [hAct]
    cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;> simp_all
  unfold evalSuretyFormM583
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hch]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAct, hUnk]
  have hne : ((evalQualifiedFormM583 r inp).requestedTypeVerdict.status == .sat) = false := by
    cases hst : (evalQualifiedFormM583 r inp).requestedTypeVerdict.status <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [Verdict.mkUndet]

/-- 16. m3 (`TBK m. 583/3`): Degisiklik butun nitelikli sekil kosullarini zaten sagliyorsa,
    sorumluluk artisi `.unknown` olsa bile sekil bakimindan sonuc `.sat` olur. -/
theorem m583_3_unknown_liability_increase_sat_when_qualified_form_satisfied
    (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hAct : inp.actKind = .subsequentAmendment)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.originalContractDate, inp.suretyDate with
               | some origD, some amendD => lexDateLe origD amendD = true
               | _, _ => True)
    (hUnk : inp.amendmentIncreasesLiability = .unknown)
    (hQualSat : (evalQualifiedFormM583 r inp).requestedTypeVerdict.status = .sat) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .sat ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .sat := by
  have hch : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true) = true := by
    rw [hAct]
    cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;> simp_all
  unfold evalSuretyFormM583
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hch]
  simp [hAct, hUnk, hQualSat, Verdict.mkSat]

/-- 17. M1 (`TBK m. 583/2` c. 2): Sorumlulugun belirli miktarla sinirlandirilmasi anlasmasi
    yazili degilse (`.no`) `.viol`, yazililik belirsizse (`.unknown`) `.undet`, yaziliysa
    (`.yes`) el yazisi olmasa dahi `.sat` olur. -/
theorem m583_2_limit_liability_to_fixed_amount_requires_writing (r : SuretyAvalReading)
    (inp : SuretyFormInputM583)
    (hAct : inp.actKind = .limitLiabilityToFixedAmount)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.originalContractDate, inp.suretyDate with
               | some origD, some limD => lexDateLe origD limD = true
               | _, _ => True) :
    (inp.inWriting = .no →
      (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
      (evalSuretyFormM583 r inp).binding = .voidForm) ∧
    (inp.inWriting = .unknown →
      (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .undet ∧
      (evalSuretyFormM583 r inp).binding = .undeterminedForm) ∧
    (inp.inWriting = .yes →
      (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .sat ∧
      (evalSuretyFormM583 r inp).binding = .validWrittenLiabilityLimitM583_2) := by
  have hch : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true) = true := by
    rw [hAct]
    cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;> simp_all
  refine ⟨?_, ?_, ?_⟩
  · intro hNo
    unfold evalSuretyFormM583
    simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hch]
    simp [hAct, hNo, triToVerdict, Verdict.mkViol]
  · intro hUnk
    unfold evalSuretyFormM583
    simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hch]
    simp [hAct, hUnk, triToVerdict, Verdict.mkUndet]
  · intro hYes
    unfold evalSuretyFormM583
    simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hch]
    simp [hAct, hYes, triToVerdict, Verdict.mkSat]

/-- Yardimci: Nitelikli sekil gerektiren islemlerde taban `m. 583/1` unsuru `.viol` ise
    her iki hukum de `.viol` doner. -/
private theorem base_form_viol_implies_eval_both_viol (r : SuretyAvalReading)
    (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hBaseViol : (evalBaseFormElementsM583 inp).status = .viol) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).binding = .voidForm := by
  have hQual : (evalQualifiedFormM583 r inp).requestedTypeVerdict.status = .viol ∧
               (evalQualifiedFormM583 r inp).contractSurvivalVerdict.status = .viol ∧
               (evalQualifiedFormM583 r inp).binding = .voidForm := by
    unfold evalQualifiedFormM583
    cases inp.suretyType
    · simp [hBaseViol]
    · have hreq : (Verdict.and (evalBaseFormElementsM583 inp)
          (triToVerdict "tbk6098_m583_1_joint_capacity_handwritten_unknown"
            "tbk6098_m583_1_joint_capacity_not_handwritten"
            inp.jointCapacityHandwritten)).status = .viol :=
        verdict_and_status_viol_of_left _ _ hBaseViol (triToVerdict_ne_conf _ _ _)
      cases r.missingJointHandwritingConvertsToSimple <;> simp [hBaseViol, hreq]
    · simp [hBaseViol]
  have hch : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true) = true := by
    cases ha : inp.actKind <;> cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;>
      simp_all
  unfold evalSuretyFormM583
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch]
  rcases hQualAct with h | h | h | ⟨h1, h2⟩
  · simp [h, hQual]
  · simp [h, hQual]
  · simp [h, hQual]
  · simp [h1, h2, hQual]

private theorem base_form_mem_viol (inp : SuretyFormInputM583)
    (h : inp.inWriting = .no ∨ inp.maxAmountStated = .no ∨ inp.maxAmountHandwritten = .no ∨
         inp.suretyDateStated = .no ∨ inp.dateHandwritten = .no) :
    (evalBaseFormElementsM583 inp).status = .viol := by
  unfold evalBaseFormElementsM583
  apply andAll_viol_of_mem
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact triToVerdict_ne_conf _ _ _
    · exact triToVerdict_ne_conf _ _ _
    · exact triToVerdict_ne_conf _ _ _
    · exact base_date_stated_ne_conf inp
    · exact triToVerdict_ne_conf _ _ _
  · rcases h with h1 | h2 | h3 | h4 | h5
    · exact ⟨triToVerdict "tbk6098_m583_1_writing_unknown" "tbk6098_m583_1_not_in_writing" inp.inWriting,
        by simp, by simp [h1, triToVerdict, Verdict.mkViol]⟩
    · exact ⟨triToVerdict "tbk6098_m583_1_max_amount_stated_unknown" "tbk6098_m583_1_max_amount_not_stated" inp.maxAmountStated,
        by simp, by simp [h2, triToVerdict, Verdict.mkViol]⟩
    · exact ⟨triToVerdict "tbk6098_m583_1_max_amount_handwritten_unknown" "tbk6098_m583_1_max_amount_not_handwritten" inp.maxAmountHandwritten,
        by simp, by simp [h3, triToVerdict, Verdict.mkViol]⟩
    · exact ⟨(match inp.suretyDateStated with
        | .yes =>
            match inp.suretyDate with
            | some d => if isValidSimpleDate d then Verdict.mkSat
                        else Verdict.mkViol "tbk6098_m583_invalid_calendar_date"
            | none => Verdict.mkUndet (.missingFact "tbk6098_m583_1_surety_date_value_missing")
        | .no => Verdict.mkViol "tbk6098_m583_1_date_not_stated"
        | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m583_1_date_stated_unknown")),
        by simp, by simp [h4, Verdict.mkViol]⟩
    · exact ⟨triToVerdict "tbk6098_m583_1_date_handwritten_unknown" "tbk6098_m583_1_date_not_handwritten" inp.dateHandwritten,
        by simp, by simp [h5, triToVerdict, Verdict.mkViol]⟩

/-- 18. `TBK m. 583/1`: Yazili sekil yoksa kefalet tum 16 okumada kesin hukumsuzdur (`.viol`). -/
theorem m583_1_not_in_writing_always_void (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hNoW : inp.inWriting = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have h := base_form_viol_implies_eval_both_viol r inp hDates hChrono hQualAct
    (base_form_mem_viol inp (Or.inl hNoW))
  exact ⟨h.1, h.2.1⟩

/-- 19. `TBK m. 583/1`: Azami miktar belirtilmemisse kefalet tum 16 okumada `.viol` olur. -/
theorem m583_1_max_amount_not_stated_always_void (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hNoM : inp.maxAmountStated = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have h := base_form_viol_implies_eval_both_viol r inp hDates hChrono hQualAct
    (base_form_mem_viol inp (Or.inr (Or.inl hNoM)))
  exact ⟨h.1, h.2.1⟩

/-- 20. `TBK m. 583/1`: Azami miktar kefilin kendi el yazisiyla yazilmamissa kefalet
    tum 16 okumada `.viol` olur (donusum okumasi dahi kurtaramaz). -/
theorem m583_1_max_amount_not_handwritten_always_void (r : SuretyAvalReading)
    (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hNoHw : inp.maxAmountHandwritten = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have h := base_form_viol_implies_eval_both_viol r inp hDates hChrono hQualAct
    (base_form_mem_viol inp (Or.inr (Or.inr (Or.inl hNoHw))))
  exact ⟨h.1, h.2.1⟩

/-- 21. `TBK m. 583/1`: Kefalet tarihi belirtilmemisse kefalet tum 16 okumada `.viol` olur. -/
theorem m583_1_date_not_stated_always_void (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hNoD : inp.suretyDateStated = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have h := base_form_viol_implies_eval_both_viol r inp hDates hChrono hQualAct
    (base_form_mem_viol inp (Or.inr (Or.inr (Or.inr (Or.inl hNoD)))))
  exact ⟨h.1, h.2.1⟩

/-- 22. `TBK m. 583/1`: Kefalet tarihi kefilin kendi el yazisiyla yazilmamissa kefalet
    tum 16 okumada `.viol` olur. -/
theorem m583_1_date_not_handwritten_always_void (r : SuretyAvalReading) (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hNoDHw : inp.dateHandwritten = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have h := base_form_viol_implies_eval_both_viol r inp hDates hChrono hQualAct
    (base_form_mem_viol inp (Or.inr (Or.inr (Or.inr (Or.inr hNoDHw)))))
  exact ⟨h.1, h.2.1⟩

/-- 23. `TBK m. 583/1`: Muteselsil kefalette sifat el yazisiyla yazilmamissa muteselsil
    kefalet HICBIR okumada gecerli olmaz (`requestedTypeVerdict.status = .viol`). -/
theorem m583_1_joint_capacity_not_handwritten_never_valid_joint (r : SuretyAvalReading)
    (inp : SuretyFormInputM583)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.actKind, inp.originalContractDate, inp.suretyDate with
               | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
               | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
               | _, _, _ => True)
    (hQualAct : inp.actKind = .suretyContract ∨
                inp.actKind = .specialPowerOfAttorneyToActAsSurety ∨
                inp.actKind = .promiseToBecomeSurety ∨
                (inp.actKind = .subsequentAmendment ∧ inp.amendmentIncreasesLiability = .yes))
    (hJoint : inp.suretyType = .jointSurety)
    (hNoJointHw : inp.jointCapacityHandwritten = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol := by
  have hQual : (evalQualifiedFormM583 r inp).requestedTypeVerdict.status = .viol := by
    unfold evalQualifiedFormM583
    simp only [hJoint, hNoJointHw]
    exact verdict_and_status_viol_of_right _ _ (evalBaseFormElementsM583_ne_conf inp)
      (by simp [triToVerdict, Verdict.mkViol])
  have hch : (match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD
      | _, _, _ => true) = true := by
    cases ha : inp.actKind <;> cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;>
      simp_all
  unfold evalSuretyFormM583
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch]
  rcases hQualAct with h | h | h | ⟨h1, h2⟩
  · simp [h, hQual]
  · simp [h, hQual]
  · simp [h, hQual]
  · simp [h1, h2, hQual]

/-- 24. `TBK m. 583/1` + `TBK m. 27/2` koordinati: Taban sekil tamken yalniz muteselsil el yazisi
    eksikse siki okumada tum sozlesme `.viol`, donusum okumasinda muteselsil `.viol` fakat
    adi kefalet `.sat` (`jointInvalidResidualSimpleSurety`) olur. -/
theorem m583_1_joint_handwriting_strict_vs_conversion (inp : SuretyFormInputM583) (d : SimpleDate)
    (hAct : inp.actKind = .suretyContract)
    (hJoint : inp.suretyType = .jointSurety)
    (hOrig : optDateValid inp.originalContractDate = true)
    (hW : inp.inWriting = .yes) (hMS : inp.maxAmountStated = .yes)
    (hMH : inp.maxAmountHandwritten = .yes) (hDS : inp.suretyDateStated = .yes)
    (hDate : inp.suretyDate = some d) (hDateValid : isValidSimpleDate d = true)
    (hDH : inp.dateHandwritten = .yes) (hNoJH : inp.jointCapacityHandwritten = .no) :
    (evalSuretyFormM583 r_bindingIbbgk2018 inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r_bindingIbbgk2018 inp).contractSurvivalVerdict.status = .viol ∧
    (evalSuretyFormM583 r_bindingIbbgk2018 inp).binding = .voidForm ∧
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).contractSurvivalVerdict.status = .sat ∧
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).binding = .jointInvalidResidualSimpleSurety := by
  have hBase : (evalBaseFormElementsM583 inp).status = .sat := by
    simp [evalBaseFormElementsM583, hW, hMS, hMH, hDS, hDate, hDateValid, hDH,
      triToVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]
  have hSDateOk : optDateValid inp.suretyDate = true := by
    simp [hDate, optDateValid, hDateValid]
  simp [evalSuretyFormM583, evalQualifiedFormM583, hAct, hJoint, hSDateOk, hOrig,
    hBase, hNoJH, r_bindingIbbgk2018, r_bindingIbbgk2018_simpleConversion,
    triToVerdict, Verdict.and, Verdict.mkViol, statusAnd]

/-- 25. M3 (`TBK m. 583/1` + `m. 27/2`): Muteselsil sifat el yazisi `.no` ve tarih el yazisi
    `.unknown` (diger taban unsurlari `.yes`) iken donusum okumasinda `requestedTypeVerdict`
    `.viol`, ancak `contractSurvivalVerdict` `.undet` doner (tarih el yazisi `.yes` olsa adi
    kefalet ayakta kalabilecegi icin). -/
theorem m583_1_joint_conversion_with_unknown_date_handwriting_is_undet
    (inp : SuretyFormInputM583) (d : SimpleDate)
    (hAct : inp.actKind = .suretyContract)
    (hJoint : inp.suretyType = .jointSurety)
    (hOrig : optDateValid inp.originalContractDate = true)
    (hW : inp.inWriting = .yes) (hMS : inp.maxAmountStated = .yes)
    (hMH : inp.maxAmountHandwritten = .yes) (hDS : inp.suretyDateStated = .yes)
    (hDate : inp.suretyDate = some d) (hDateValid : isValidSimpleDate d = true)
    (hDHUnk : inp.dateHandwritten = .unknown)
    (hNoJH : inp.jointCapacityHandwritten = .no) :
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).contractSurvivalVerdict.status = .undet ∧
    (evalSuretyFormM583 r_bindingIbbgk2018_simpleConversion inp).binding = .undeterminedForm ∧
    (evalSuretyFormM583 r_bindingIbbgk2018 inp).contractSurvivalVerdict.status = .viol := by
  have hBase : (evalBaseFormElementsM583 inp).status = .undet := by
    simp [evalBaseFormElementsM583, hW, hMS, hMH, hDS, hDate, hDateValid, hDHUnk,
      triToVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  have hSDateOk : optDateValid inp.suretyDate = true := by
    simp [hDate, optDateValid, hDateValid]
  simp [evalSuretyFormM583, evalQualifiedFormM583, hAct, hJoint, hSDateOk, hOrig,
    hBase, hNoJH, r_bindingIbbgk2018, r_bindingIbbgk2018_simpleConversion,
    triToVerdict, Verdict.and, Verdict.mkViol, statusAnd]

/-- 26. `TBK m. 583/2` c. 1: Ozel kefil olma yetkisi ve kefil olma vaadi asil kefalet
    sozlesmesiyle birebir ayni sekil kosullarina tabidir. -/
theorem m583_2_special_poa_and_promise_same_form_as_surety (r : SuretyAvalReading)
    (inp : SuretyFormInputM583) :
    evalSuretyFormM583 r { inp with actKind := .specialPowerOfAttorneyToActAsSurety } =
      evalSuretyFormM583 r { inp with actKind := .suretyContract } ∧
    evalSuretyFormM583 r { inp with actKind := .promiseToBecomeSurety } =
      evalSuretyFormM583 r { inp with actKind := .suretyContract } := by
  constructor <;> rfl

/-- 27. `TBK m. 583/3`: Sorumlulugu artiran sonradan degisiklikte el yazisi eksikse `.viol`. -/
theorem m583_3_increasing_amendment_requires_handwritten_form (r : SuretyAvalReading)
    (inp : SuretyFormInputM583)
    (hAct : inp.actKind = .subsequentAmendment)
    (hInc : inp.amendmentIncreasesLiability = .yes)
    (hDates : optDateValid inp.suretyDate = true ∧ optDateValid inp.originalContractDate = true)
    (hChrono : match inp.originalContractDate, inp.suretyDate with
               | some origD, some amendD => lexDateLe origD amendD = true
               | _, _ => True)
    (hNoHw : inp.maxAmountHandwritten = .no) :
    (evalSuretyFormM583 r inp).requestedTypeVerdict.status = .viol ∧
    (evalSuretyFormM583 r inp).contractSurvivalVerdict.status = .viol := by
  have hCh3 : match inp.actKind, inp.originalContractDate, inp.suretyDate with
      | .subsequentAmendment, some origD, some amendD => lexDateLe origD amendD = true
      | .limitLiabilityToFixedAmount, some origD, some limD => lexDateLe origD limD = true
      | _, _, _ => True := by
    rw [hAct]
    cases ho : inp.originalContractDate <;> cases hs : inp.suretyDate <;> simp_all
  exact m583_1_max_amount_not_handwritten_always_void r inp hDates hCh3
    (Or.inr (Or.inr (Or.inr ⟨hAct, hInc⟩))) hNoHw

/-- 28. Varsayilan (bos) `SuretyFormInputM583` girdisi tum `TriBool` alanlari `.unknown`
    oldugu icin asla `.sat` uretmez, `.undet` doner. -/
theorem m583_default_input_is_undetermined_never_sat (r : SuretyAvalReading) :
    (evalSuretyFormM583 r {}).requestedTypeVerdict.status = .undet ∧
    (evalSuretyFormM583 r {}).contractSurvivalVerdict.status = .undet := by
  simp [evalSuretyFormM583, evalQualifiedFormM583, evalBaseFormElementsM583, optDateValid,
    triToVerdict, Verdict.andAll, Verdict.and, Verdict.mkUndet, statusAnd]

/-! #### Grup C: Alt Sistem 2 - Es rizasi ve kanuni muafiyetler (`6098 TBK m. 584/1-3`) -/

/-- 29. Gecersiz takvim tarihi (`formationDate` veya `spousalConsentDate`) `TBK m. 584`
    altinda `.viol` uretir. -/
theorem m584_invalid_calendar_date_viol (r : SuretyAvalReading) (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hInv : (optDateValid inp.formationDate && optDateValid inp.spousalConsentDate) = false) :
    (evalSpousalConsentM584 r inp).verdict.status = .viol ∧
    (evalSpousalConsentM584 r inp).outcome = .invalidDate := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, hInv, Verdict.mkViol]

/-- 30. `TBK m. 584/1`: Tuzel kisi kefiller es rizasina tabi degildir (`.sat`). -/
theorem m584_1_legal_entity_exempt (r : SuretyAvalReading) (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hLE : inp.guarantorKind = .legalEntity) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
    (evalSpousalConsentM584 r inp).outcome = .exemptLegalEntity := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, hDates.1, hDates.2, hLE, Verdict.mkSat]

/-- 31. `TBK m. 584/1`: Evli olmayan (bekar) gercek kisi kefil es rizasina tabi degildir. -/
theorem m584_1_unmarried_natural_person_exempt (r : SuretyAvalReading) (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hUnm : inp.isMarried = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
    (evalSpousalConsentM584 r inp).outcome = .exemptUnmarried := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, hDates.1, hDates.2, hNP, hUnm, Verdict.mkSat]

/-- 32. `TBK m. 584/1`: Mahkemece verilmis ayrilik karari varsa es rizasi aranmaz. -/
theorem m584_1_court_separation_decree_exempt (r : SuretyAvalReading) (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hSep : inp.hasCourtSeparationDecree = .yes) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
    (evalSpousalConsentM584 r inp).outcome = .exemptSeparationOrSeparateLiving := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, hDates.1, hDates.2, hNP, hMar, hSep, triOr, Verdict.mkSat]

/-- 33. `TBK m. 584/1`: Yasal olarak ayri yasama hakki dogmussa es rizasi aranmaz. -/
theorem m584_1_legal_right_separate_living_exempt (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hLive : inp.hasLegalRightToLiveSeparately = .yes) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
    (evalSpousalConsentM584 r inp).outcome = .exemptSeparationOrSeparateLiving := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hTri : triOr inp.hasCourtSeparationDecree .yes = .yes := by
    cases inp.hasCourtSeparationDecree <;> rfl
  simp [evalSpousalConsentM584Core, hDates.1, hDates.2, hNP, hMar, hLive, hTri, Verdict.mkSat]

/-- 34. `TBK m. 584/1`: Sozlesmenin kurulma gununden ONCE (`lexDateLt cd fd = true`)
    yazili es rizasi verilmisse sonuc daima `.sat`. -/
theorem m584_1_prior_written_consent_before_formation_sat (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false) (fd cd : SimpleDate)
    (hFDate : inp.formationDate = some fd)
    (hCDate : inp.spousalConsentDate = some cd)
    (hDates : isValidSimpleDate fd = true ∧ isValidSimpleDate cd = true)
    (hWritten : inp.spousalConsentWritten = .yes)
    (hPrior : lexDateLt cd fd = true) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hConsSat : (evalConsentSubmissionM584_1 inp).status = .sat := by
    simp [evalConsentSubmissionM584_1, hWritten, hFDate, hCDate, hPrior, Verdict.mkSat]
  unfold evalSpousalConsentM584Core
  simp only [hFDate, hCDate, optDateValid, hDates.1, hDates.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  cases inp.guarantorKind
  · cases inp.isMarried
    · dsimp only
      split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkSat]
        · split
          · simp [Verdict.mkSat]
          · simp [hConsSat, Verdict.mkSat]
    · simp [Verdict.mkSat]
    · dsimp only
      split
      · simp [Verdict.mkSat]
      · split
        · simp [Verdict.mkSat]
        · split
          · simp [Verdict.mkSat]
          · simp [hConsSat, Verdict.mkSat]
  · simp [Verdict.mkSat]

/-- 35. B2 (`TBK m. 584/1`): Ayni takvim gununde verilen yazili es rizasi (`cd = fd`):
    - `sameDayConsentTiming = .beforeOrSimultaneous` -> `.sat`,
    - `sameDayConsentTiming = .afterFormation` -> `.viol` (`invalidRetroactiveConsent`, sonradan icazet gecersiz),
    - `sameDayConsentTiming = .unknown` -> `.undet` (`tbk6098_m584_1_same_day_consent_timing_unknown`). -/
theorem m584_1_same_day_consent_timing_three_way (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false) (d : SimpleDate)
    (hFDate : inp.formationDate = some d)
    (hCDate : inp.spousalConsentDate = some d)
    (hValid : isValidSimpleDate d = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNotAmend : inp.isSubsequentAmendment = false)
    (hNoM584_3 : evalM584_3ExemptionTri inp = .no)
    (hWritten : inp.spousalConsentWritten = .yes) :
    (inp.sameDayConsentTiming = .beforeOrSimultaneous →
      (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
      (evalSpousalConsentM584 r inp).outcome = .validWithTimelyWrittenConsent) ∧
    (inp.sameDayConsentTiming = .afterFormation →
      (evalSpousalConsentM584 r inp).verdict.status = .viol ∧
      (evalSpousalConsentM584 r inp).outcome = .invalidRetroactiveConsent ∧
      "tbk6098_m584_1_retroactive_spousal_consent_void" ∈ (evalSpousalConsentM584 r inp).verdict.violations) ∧
    (inp.sameDayConsentTiming = .unknown →
      (evalSpousalConsentM584 r inp).verdict.status = .undet ∧
      (evalSpousalConsentM584 r inp).outcome = .undeterminedConsentOrExemption ∧
      UncertaintyItem.missingFact "tbk6098_m584_1_same_day_consent_timing_unknown" ∈
        (evalSpousalConsentM584 r inp).verdict.uncertain) := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hNotLt : lexDateLt d d = false := by
    simp [lexDateLt]
  refine ⟨?_, ?_, ?_⟩
  · intro hBef
    simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
      hFDate, hCDate, optDateValid, hValid, hNP, hMar, hNoSep.1, hNoSep.2, hNotAmend,
      hNoM584_3, hWritten, hNotLt, hBef, triOr, Verdict.mkSat]
  · intro hAft
    simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
      hFDate, hCDate, optDateValid, hValid, hNP, hMar, hNoSep.1, hNoSep.2, hNotAmend,
      hNoM584_3, hWritten, hNotLt, hAft, triOr, Verdict.mkViol]
  · intro hUnk
    simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
      hFDate, hCDate, optDateValid, hValid, hNP, hMar, hNoSep.1, hNoSep.2, hNotAmend,
      hNoM584_3, hWritten, hNotLt, hUnk, triOr, Verdict.mkUndet]

/-- 36. `TBK m. 584/1`: Sozlesme kurulduktan SONRA verilen geriye etkili yazili icazet
    (`lexDateLe cd fd = false`), muafiyet yoksa KESIN HUKUMSUZDUR (`.viol`). -/
theorem m584_1_retroactive_consent_after_formation_void (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false) (fd cd : SimpleDate)
    (hFDate : inp.formationDate = some fd)
    (hCDate : inp.spousalConsentDate = some cd)
    (hDates : isValidSimpleDate fd = true ∧ isValidSimpleDate cd = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNotAmend : inp.isSubsequentAmendment = false)
    (hNoM584_3 : evalM584_3ExemptionTri inp = .no)
    (hWritten : inp.spousalConsentWritten = .yes)
    (hLate : lexDateLe cd fd = false) :
    (evalSpousalConsentM584 r inp).verdict.status = .viol ∧
    (evalSpousalConsentM584 r inp).outcome = .invalidRetroactiveConsent ∧
    "tbk6098_m584_1_retroactive_spousal_consent_void" ∈ (evalSpousalConsentM584 r inp).verdict.violations := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hNotLt : lexDateLt cd fd = false := by
    unfold lexDateLe at hLate
    unfold lexDateLt
    rcases cd with ⟨cy, cm, cd'⟩
    rcases fd with ⟨fy, fm, fd'⟩
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hLate ⊢
    omega
  have hNeq : (cd == fd) = false := by
    unfold lexDateLe at hLate
    rcases cd with ⟨cy, cm, cd'⟩
    rcases fd with ⟨fy, fm, fd'⟩
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hLate
    cases h : ({ year := cy, month := cm, day := cd' : SimpleDate } ==
               { year := fy, month := fm, day := fd' : SimpleDate })
    · rfl
    · have heq := eq_of_beq h
      cases heq
      omega
  simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
    hFDate, hCDate, hDates.1, hDates.2, hNP, hMar, hNoSep.1, hNoSep.2, hNotAmend,
    hNoM584_3, hWritten, hNotLt, hNeq, optDateValid, triOr, Verdict.mkViol]

/-- 37. `TBK m. 584/1`: Muafiyeti olmayan evli gercek kiside yazili es rizasi hic yoksa `.viol`. -/
theorem m584_1_missing_consent_without_exemption_void (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNotAmend : inp.isSubsequentAmendment = false)
    (hNoM584_3 : evalM584_3ExemptionTri inp = .no)
    (hNoCons : inp.spousalConsentWritten = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .viol ∧
    (evalSpousalConsentM584 r inp).outcome = .invalidMissingConsent ∧
    "tbk6098_m584_1_spousal_consent_missing" ∈ (evalSpousalConsentM584 r inp).verdict.violations := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
    hDates.1, hDates.2, hNP, hMar, hNoSep.1, hNoSep.2, hNotAmend, hNoM584_3, hNoCons,
    triOr, Verdict.mkViol]

/-- 38. `TBK m. 584/2`: Azami miktari artirmayan, adi kefaleti muteselsile cevirmeyen ve
    guvenceleri onemli olcude azaltmayan degisiklikte es rizasi aranmaz (`.sat`). -/
theorem m584_2_non_aggravating_amendment_exempt (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hAmend : inp.isSubsequentAmendment = true)
    (hNoInc : inp.amendmentIncreasesMaxAmount = .no)
    (hNoConv : inp.amendmentConvertsSimpleToJoint = .no)
    (hNoRed : inp.amendmentSignificantlyReducesSecurities = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat ∧
    (evalSpousalConsentM584 r inp).outcome = .exemptAmendmentM584_2 := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, evalM584_2TriggeredTri, hDates.1, hDates.2, hNP, hMar,
    hNoSep.1, hNoSep.2, hAmend, hNoInc, hNoConv, hNoRed, triOr, Verdict.mkSat]

/-- 39. `TBK m. 584/2`: Uc agirlastirici degisiklik tetikleyicisinden herhangi biri `.yes` ise
    muafiyetsiz evli kefilde es rizasi olmadan degisiklik `.viol` olur. -/
theorem m584_2_aggravating_amendment_requires_consent (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNoM584_3 : evalM584_3ExemptionTri inp = .no)
    (hAmend : inp.isSubsequentAmendment = true)
    (hTrig : inp.amendmentIncreasesMaxAmount = .yes ∨
             inp.amendmentConvertsSimpleToJoint = .yes ∨
             inp.amendmentSignificantlyReducesSecurities = .yes)
    (hNoCons : inp.spousalConsentWritten = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .viol := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hM2 : evalM584_2TriggeredTri r inp = .yes := by
    unfold evalM584_2TriggeredTri
    simp only [hAmend, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hTrig with h1 | h2 | h3
    · simp [h1, triOr]
    · cases inp.amendmentIncreasesMaxAmount <;> simp [h2, triOr]
    · cases inp.amendmentIncreasesMaxAmount <;> cases inp.amendmentConvertsSimpleToJoint <;>
        simp [h3, triOr]
  simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, hDates.1, hDates.2,
    hNP, hMar, hNoSep.1, hNoSep.2, hAmend, hNoM584_3, hNoCons, hM2, triOr, Verdict.mkViol]

/-- 40. `TBK m. 584/2` acik doku korunumu: Guvencelerin onemli olcude azalmasi `.unknown`
    kaldikca kabul edilen okumalarda sonuc `.undet` ve acik doku gerekcelidir. -/
theorem m584_2_unknown_security_reduction_preserves_open_texture (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hOpen : r.m584_2SecurityReductionOpenTexture = true)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNoM584_3 : evalM584_3ExemptionTri inp = .no)
    (hAmend : inp.isSubsequentAmendment = true)
    (hNoInc : inp.amendmentIncreasesMaxAmount = .no)
    (hNoConv : inp.amendmentConvertsSimpleToJoint = .no)
    (hUnkRed : inp.amendmentSignificantlyReducesSecurities = .unknown)
    (hNoCons : inp.spousalConsentWritten = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .undet ∧
    UncertaintyItem.openTexture (.custom "tbk584_2_guvence_onemli_azalma") ∈
      (evalSpousalConsentM584 r inp).verdict.uncertain := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  simp [evalSpousalConsentM584Core, evalConsentSubmissionM584_1, evalM584_2TriggeredTri,
    hOpen, hDates.1, hDates.2, hNP, hMar, hNoSep.1, hNoSep.2, hNoM584_3, hAmend,
    hNoInc, hNoConv, hUnkRed, hNoCons, triOr, Verdict.mkViol, Verdict.mkUndet]

/-- 41. `TBK m. 584/3` KRITIK BAGLANTI TEOREMI: Ticaret sirketi ortagi veya yoneticisi olmak
    tek basina muafiyet DOGURMAZ. Kefalet kisisel/ilgisiz bir borc icin verilmisse
    (`suretyRelatesToEnterpriseOrCompany = .no`) ve diger muafiyetler yoksa es rizasi
    olmadan kefalet `.viol` (GECERSIZ) olur. -/
theorem m584_3_shareholder_for_unrelated_personal_debt_not_exempt (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hNoSep : inp.hasCourtSeparationDecree = .no ∧ inp.hasLegalRightToLiveSeparately = .no)
    (hNotAmend : inp.isSubsequentAmendment = false)
    (hShareholder : inp.isCommercialCompanyShareholderOrManager = .yes)
    (hUnrelated : inp.suretyRelatesToEnterpriseOrCompany = .no)
    (hNoArtisan : triAnd inp.isRegisteredArtisanOrTradesperson inp.suretyRelatesToProfessionalActivity = .no)
    (hNo5570 : inp.isLaw5570InterestSupportedPublicBankLoan = .no)
    (hNoCoop : inp.isCooperativeMemberCreditLoan = .no)
    (hNoCons : inp.spousalConsentWritten = .no) :
    (evalSpousalConsentM584 r inp).verdict.status = .viol ∧
    (evalSpousalConsentM584 r inp).outcome = .invalidMissingConsent := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hEx : evalM584_3ExemptionTri inp = .no := by
    apply evalM584_3ExemptionTri_no_of_raw
    unfold m584_3RawTri
    have hCom : triAnd (triOr inp.isRegisteredCommercialEnterpriseOwner .yes) .no = .no := by
      cases inp.isRegisteredCommercialEnterpriseOwner <;> rfl
    rw [hShareholder, hUnrelated, hCom, hNoArtisan, hNo5570, hNoCoop]
    rfl
  have h := m584_1_missing_consent_without_exemption_void r inp hNew hDates hNP hMar hNoSep hNotAmend hEx hNoCons
  rw [evalSpousalConsentM584_eq_core r inp hNew] at h
  exact ⟨h.1, h.2.1⟩

/-- 42. `TBK m. 584/3`: Ticari isletme sahibi veya ticaret sirketi ortagi/yoneticisinin
    isletme veya sirketle ilgili olarak verdigi kefalet es rizasindan muaftir (`.sat`). -/
theorem m584_3_owner_or_shareholder_company_related_exempt (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hRole : inp.isRegisteredCommercialEnterpriseOwner = .yes ∨
             inp.isCommercialCompanyShareholderOrManager = .yes)
    (hRel : inp.suretyRelatesToEnterpriseOrCompany = .yes)
    (fd : SimpleDate) (hFd : inp.formationDate = some fd) (h2013 : lexDateLe ⟨2013, 4, 11⟩ fd = true) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hEx : evalM584_3ExemptionTri inp = .yes := by
    refine evalM584_3ExemptionTri_yes_of_raw inp ?_ fd hFd h2013
    unfold m584_3RawTri
    rcases hRole with h1 | h2
    · simp [h1, hRel, triOr, triAnd]
    · cases inp.isRegisteredCommercialEnterpriseOwner <;> simp [h2, hRel, triOr, triAnd]
  unfold evalSpousalConsentM584Core
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNP, hMar, hEx]
  split
  · simp [Verdict.mkSat]
  · split <;> simp [Verdict.mkSat]

/-- 43. `TBK m. 584/3`: Esnaf/sanatkarin mesleki faaliyetiyle ilgili kefaleti, 5570 sayili
    Kanun faiz destekli kamu bankasi kredisi ve kooperatif ortagi kredisi kefaletleri muaftir. -/
theorem m584_3_artisan_law5570_and_coop_exemptions (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMar : inp.isMarried = .yes)
    (hExGround : (inp.isRegisteredArtisanOrTradesperson = .yes ∧
                  inp.suretyRelatesToProfessionalActivity = .yes) ∨
                 inp.isLaw5570InterestSupportedPublicBankLoan = .yes ∨
                 inp.isCooperativeMemberCreditLoan = .yes)
    (fd : SimpleDate) (hFd : inp.formationDate = some fd) (h2013 : lexDateLe ⟨2013, 4, 11⟩ fd = true) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  have hTriOrRight : ∀ x : TriBool, triOr x .yes = .yes := by intro x; cases x <;> rfl
  have hTriOrLeft  : ∀ x : TriBool, triOr .yes x = .yes := by intro x; cases x <;> rfl
  have hEx : evalM584_3ExemptionTri inp = .yes := by
    refine evalM584_3ExemptionTri_yes_of_raw inp ?_ fd hFd h2013
    unfold m584_3RawTri
    rcases hExGround with ⟨hA, hP⟩ | h5570 | hCoop
    · rw [hA, hP]; simp only [triAnd]; rw [hTriOrRight, hTriOrLeft]
    · rw [h5570, hTriOrLeft, hTriOrRight]
    · rw [hCoop, hTriOrRight, hTriOrRight]
  unfold evalSpousalConsentM584Core
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNP, hMar, hEx]
  split
  · simp [Verdict.mkSat]
  · split <;> simp [Verdict.mkSat]

/-- 44. M4 (`TBK m. 584/3`): Medeni durum `isMarried = .unknown` olsa dahi `m. 584/3`
    muafiyetlerinden biri (5570 kredisi, ticaret sicili/sirket, esnaf, kooperatif) kesin
    `.yes` ise, kisi evli olsa muaf, bekar olsa zaten riza gereksiz olacagindan sonuc `.sat` olur. -/
theorem m584_3_definite_exemption_sat_even_when_marital_status_unknown (r : SuretyAvalReading)
    (inp : SpousalConsentInputM584) (hNew : isPre2012NaturalSurety inp = false)
    (hDates : optDateValid inp.formationDate = true ∧ optDateValid inp.spousalConsentDate = true)
    (hNP : inp.guarantorKind = .naturalPerson)
    (hMarUnk : inp.isMarried = .unknown)
    (hEx : evalM584_3ExemptionTri inp = .yes) :
    (evalSpousalConsentM584 r inp).verdict.status = .sat := by
  rw [evalSpousalConsentM584_eq_core r inp hNew]
  unfold evalSpousalConsentM584Core
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hNP, hMarUnk, hEx]
  split
  · simp [Verdict.mkSat]
  · split <;> simp [Verdict.mkSat]

/-- 45. M2 (`TBK m. 584/1`): Varsayilan `formationDate = none` iken bos girdi asla `.sat`
    uretmez (`.undet`); ayrica yazili riza `.yes` ve riza tarihi bilinse bile kurulus tarihi
    `none` iken sahte `.sat` uretilmez (`.undet`). -/
theorem m584_default_and_missing_formation_date_never_sat (r : SuretyAvalReading)
    (cd : SimpleDate) (hValid : isValidSimpleDate cd = true) :
    (evalSpousalConsentM584 r {}).verdict.status = .undet ∧
    (evalSpousalConsentM584 r
      { isMarried := .yes
        hasCourtSeparationDecree := .no
        hasLegalRightToLiveSeparately := .no
        spousalConsentWritten := .yes
        spousalConsentDate := some cd
        formationDate := none }).verdict.status = .undet := by
  refine ⟨?_, ?_⟩
  · simp [evalSpousalConsentM584, isPre2012NaturalSurety, evalSpousalConsentM584Core, evalM584_2TriggeredTri, evalM584_3ExemptionTri, m584_3RawTri,
      evalConsentSubmissionM584_1, optDateValid, triOr, triAnd, Verdict.mkUndet]
  · simp [evalSpousalConsentM584, isPre2012NaturalSurety, evalSpousalConsentM584Core, evalM584_2TriggeredTri, evalM584_3ExemptionTri, m584_3RawTri,
      evalConsentSubmissionM584_1, optDateValid, hValid, triOr, triAnd, Verdict.mkUndet]

/-! #### Grup D: Alt Sistem 3 - `TBK m. 603` vs. `TTK m. 700-702, 794/2` aval & `Yargitay IBBGK 2018/5` -/

/-- 46. `TTK m. 701`: Gecersiz takvim tarihi (`instrumentIssueDate` veya `avalDate`) `.viol` uretir. -/
theorem ttk_m701_invalid_calendar_date_viol (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hInv : (optDateValid a.instrumentIssueDate && optDateValid a.avalDate) = false) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r gk a s).liabilityScope = none ∧
    (evalAvalTtkM700_702 r gk a s).postPaymentRights = .noRightsInvalidAval := by
  unfold evalAvalTtkM700_702
  simp only [hNoDraweeConf, Bool.false_eq_true, ↓reduceIte, hInv, Bool.not_false]
  cases r.avalSubjectToTbkM584SpousalConsent
  · simp [Verdict.mkViol]
  · have hv : (Verdict.and (Verdict.mkViol "ttk6102_m701_invalid_calendar_date")
        (evalSpousalConsentM584 r { s with guarantorKind := gk }).verdict).status = .viol :=
      verdict_and_status_viol_of_left _ _ rfl (evalSpousalConsentM584_ne_conf _ _)
    simp [hv]

/-- 47. M5 (`TTK m. 701`): Aval tarihinin senet duzenlenme tarihinden once olmasi kanuni
    hukumsuzluk sebebi (`.viol`) degildir; diger unsurlar tamken acik police / kronoloji
    incelemesi gerektiginden `.undet` uretir. -/
theorem ttk_m701_aval_predating_instrument_is_undet_not_viol (r : SuretyAvalReading)
    (gk : GuarantorKind) (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (id ad : SimpleDate)
    (hIbbgk : r.avalSubjectToTbkM584SpousalConsent = false)
    (hKind : a.instrumentKind = .billOfExchange)
    (hCov : a.coverageScope = .fullAmount)
    (hIssue : a.instrumentIssueDate = some id)
    (hAvalD : a.avalDate = some ad)
    (hDates : isValidSimpleDate id = true ∧ isValidSimpleDate ad = true)
    (hPredates : lexDateLe id ad = false)
    (hPlace : a.placement = .faceOfBill)
    (hSig : a.signedByAvalist = .yes)
    (hNotDD : a.signerIsDraweeOrDrawer = .no)
    (hNotDrawee : a.avalistIsDrawee ≠ .yes)
    (hNoFormal : a.underlyingFormalDefect = .no) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .undet ∧
    UncertaintyItem.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check" ∈
      (evalAvalTtkM700_702 r gk a s).verdict.uncertain := by
  have hDr : (a.avalistIsDrawee == .yes) = false := by
    cases hd : a.avalistIsDrawee <;> simp_all
  cases hep : a.explicitAvalPhrase <;>
    simp [evalAvalTtkM700_702, hDr, hIbbgk, hKind, hCov, hIssue, hAvalD, optDateValid,
      hDates.1, hDates.2, hPredates, hPlace, hSig, hep, hNotDD, hNoFormal,
      triToVerdict, Verdict.andAll, List.foldl, Verdict.and, Verdict.or,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]

/-- 48. M2 (`TTK m. 701`): Varsayilan `placement = .unknown` ve `instrumentIssueDate = none`
    ile bos veya kismi aval girdisi asla sahte `.sat` uretmez (`.undet`). -/
theorem ttk_m701_default_placement_and_missing_issue_date_undet (r : SuretyAvalReading)
    (hIbbgk : r.avalSubjectToTbkM584SpousalConsent = false) :
    (evalAvalTtkM700_702 r .naturalPerson {} {}).verdict.status = .undet ∧
    (evalAvalTtkM700_702 r .naturalPerson
      { signedByAvalist := .yes
        explicitAvalPhrase := .yes
        underlyingFormalDefect := .no
        instrumentIssueDate := some ⟨2026, 5, 1⟩ } {}).verdict.status = .undet ∧
    (evalAvalTtkM700_702 r .naturalPerson
      { placement := .faceOfBill
        signedByAvalist := .yes
        explicitAvalPhrase := .yes
        underlyingFormalDefect := .no
        instrumentIssueDate := none } {}).verdict.status = .undet := by
  have hV : isValidSimpleDate ⟨2026, 5, 1⟩ = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [evalAvalTtkM700_702, hIbbgk, optDateValid, triToVerdict, Verdict.andAll,
      Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · simp [evalAvalTtkM700_702, hIbbgk, optDateValid, hV, triToVerdict, Verdict.andAll,
      Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]
  · simp [evalAvalTtkM700_702, hIbbgk, optDateValid, triToVerdict, Verdict.andAll,
      Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkUndet, statusAnd, statusOr]

/-- 49. `TTK m. 701/1`: Senet veya alonj disinda ayri bir belgeye yazilan aval gecersizdir. -/
theorem ttk_m701_1_separate_document_aval_void (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hDates : optDateValid a.instrumentIssueDate = true ∧ optDateValid a.avalDate = true)
    (hSep : a.placement = .separateDocument) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .viol := by
  have hTtk : (Verdict.andAll [
      (match a.coverageScope with
       | .fullAmount => Verdict.mkSat
       | .partialAmount covered total =>
           if 0 < covered && covered ≤ total then Verdict.mkSat
           else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"),
      (match a.instrumentKind with
       | .billOfExchange | .promissoryNote => Verdict.mkSat
       | .cheque =>
           match a.avalistIsDrawee with
           | .yes => Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval"
           | .no  => Verdict.mkSat
           | .unknown =>
               if a.signerIsDraweeOrDrawer == .no then Verdict.mkSat
               else Verdict.mkUndet (.missingFact "ttk6102_m794_2_cheque_drawee_status_unknown")),
      (match a.instrumentIssueDate, a.avalDate with
       | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
       | some _, none => Verdict.mkSat
       | some id, some ad =>
           if lexDateLe id ad then Verdict.mkSat
           else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")),
      triToVerdict "ttk6102_m701_2_aval_signature_unknown"
        "ttk6102_m701_2_aval_not_signed" a.signedByAvalist,
      Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge",
      (match a.underlyingFormalDefect with
       | .no      => Verdict.mkSat
       | .yes     => Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m702_2_formal_defect_unknown"))
    ]).status = .viol := by
    apply andAll_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · cases a.coverageScope with
        | fullAmount => simp [Verdict.mkSat]
        | partialAmount c t =>
            by_cases hb : (0 < c && c ≤ t) = true <;> simp [hb, Verdict.mkSat, Verdict.mkViol]
      · cases a.instrumentKind
        · simp [Verdict.mkSat]
        · simp [Verdict.mkSat]
        · cases a.avalistIsDrawee
          · simp [Verdict.mkViol]
          · simp [Verdict.mkSat]
          · by_cases hdd : (a.signerIsDraweeOrDrawer == .no) = true <;>
              simp [hdd, Verdict.mkSat, Verdict.mkUndet]
      · cases a.instrumentIssueDate with
        | none => simp [Verdict.mkUndet]
        | some id =>
            cases a.avalDate with
            | none => simp [Verdict.mkSat]
            | some ad =>
                by_cases hle : lexDateLe id ad = true <;>
                  simp [hle, Verdict.mkSat, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · simp [Verdict.mkViol]
      · cases a.underlyingFormalDefect <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · exact ⟨Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge", by simp, rfl⟩
  unfold evalAvalTtkM700_702
  simp only [hNoDraweeConf, hDates.1, hDates.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hSep]
  cases r.avalSubjectToTbkM584SpousalConsent
  · exact hTtk
  · exact verdict_and_status_viol_of_left _ _ hTtk (evalSpousalConsentM584_ne_conf _ _)

/-- 50. `TTK m. 701/3`: Senedin on yuzune muhatap veya duzenleyen disinda bir kisi tarafindan
    atilan yalin imza, acik "aval icindir" ibaresi olmadan dahi gecerli aval sayilir. -/
theorem ttk_m701_3_face_signature_other_than_drawee_or_drawer_valid_without_phrase
    (r : SuretyAvalReading) (gk : GuarantorKind) (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (id : SimpleDate)
    (hIbbgk : r.avalSubjectToTbkM584SpousalConsent = false)
    (hKind : a.instrumentKind = .billOfExchange ∨ a.instrumentKind = .promissoryNote)
    (hCov : a.coverageScope = .fullAmount)
    (hIssue : a.instrumentIssueDate = some id)
    (hDates : isValidSimpleDate id = true ∧ optDateValid a.avalDate = true)
    (hChrono : match a.avalDate with | some ad => lexDateLe id ad = true | none => True)
    (hFace : a.placement = .faceOfBill)
    (hSig : a.signedByAvalist = .yes)
    (hNoPhrase : a.explicitAvalPhrase = .no)
    (hNotDD : a.signerIsDraweeOrDrawer = .no)
    (hNotDrawee : a.avalistIsDrawee ≠ .yes)
    (hNoFormal : a.underlyingFormalDefect = .no) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .sat := by
  have hDr : (a.avalistIsDrawee == .yes) = false := by
    cases hd : a.avalistIsDrawee <;> simp_all
  have hch : (match a.instrumentIssueDate, a.avalDate with
      | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
      | some _, none => Verdict.mkSat
      | some id', some ad =>
          if lexDateLe id' ad then Verdict.mkSat
          else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")) =
      Verdict.mkSat := by
    rw [hIssue]
    cases ha : a.avalDate <;> simp_all
  have hD : (optDateValid a.instrumentIssueDate && optDateValid a.avalDate) = true := by
    rw [hIssue, hDates.2]; simp [optDateValid, hDates.1]
  unfold evalAvalTtkM700_702
  simp only [hDr, Bool.false_and, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIbbgk]
  rw [hch]
  rcases hKind with hk | hk <;>
    simp [hk, hCov, hFace, hSig, hNoPhrase, hNotDD, hNoFormal, triToVerdict,
      Verdict.andAll, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol, statusAnd, statusOr]

/-- 51. `TTK m. 701/2`: Senedin arka yuzunde veya alonjda acik "aval icindir" ibaresi yoksa
    yalin imza aval olusturmaz (`.viol`). -/
theorem ttk_m701_2_back_or_allonge_without_phrase_void (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hDates : optDateValid a.instrumentIssueDate = true ∧ optDateValid a.avalDate = true)
    (hPlace : a.placement = .backOfBill ∨ a.placement = .allonge)
    (hNoPhrase : a.explicitAvalPhrase = .no) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .viol := by
  have hTtk : (Verdict.andAll [
      (match a.coverageScope with
       | .fullAmount => Verdict.mkSat
       | .partialAmount covered total =>
           if 0 < covered && covered ≤ total then Verdict.mkSat
           else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"),
      (match a.instrumentKind with
       | .billOfExchange | .promissoryNote => Verdict.mkSat
       | .cheque =>
           match a.avalistIsDrawee with
           | .yes => Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval"
           | .no  => Verdict.mkSat
           | .unknown =>
               if a.signerIsDraweeOrDrawer == .no then Verdict.mkSat
               else Verdict.mkUndet (.missingFact "ttk6102_m794_2_cheque_drawee_status_unknown")),
      (match a.instrumentIssueDate, a.avalDate with
       | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
       | some _, none => Verdict.mkSat
       | some id, some ad =>
           if lexDateLe id ad then Verdict.mkSat
           else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")),
      triToVerdict "ttk6102_m701_2_aval_signature_unknown"
        "ttk6102_m701_2_aval_not_signed" a.signedByAvalist,
      triToVerdict "ttk6102_m701_2_phrase_unknown"
        "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" .no,
      (match a.underlyingFormalDefect with
       | .no      => Verdict.mkSat
       | .yes     => Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m702_2_formal_defect_unknown"))
    ]).status = .viol := by
    apply andAll_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · cases a.coverageScope with
        | fullAmount => simp [Verdict.mkSat]
        | partialAmount c t =>
            by_cases hb : (0 < c && c ≤ t) = true <;> simp [hb, Verdict.mkSat, Verdict.mkViol]
      · cases a.instrumentKind
        · simp [Verdict.mkSat]
        · simp [Verdict.mkSat]
        · cases a.avalistIsDrawee
          · simp [Verdict.mkViol]
          · simp [Verdict.mkSat]
          · by_cases hdd : (a.signerIsDraweeOrDrawer == .no) = true <;>
              simp [hdd, Verdict.mkSat, Verdict.mkUndet]
      · cases a.instrumentIssueDate with
        | none => simp [Verdict.mkUndet]
        | some id =>
            cases a.avalDate with
            | none => simp [Verdict.mkSat]
            | some ad =>
                by_cases hle : lexDateLe id ad = true <;>
                  simp [hle, Verdict.mkSat, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
      · cases a.underlyingFormalDefect <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · exact ⟨triToVerdict "ttk6102_m701_2_phrase_unknown"
        "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" .no,
        by simp, by simp [triToVerdict, Verdict.mkViol]⟩
  unfold evalAvalTtkM700_702
  rcases hPlace with hp | hp <;>
  · simp only [hNoDraweeConf, hDates.1, hDates.2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hp, hNoPhrase]
    cases r.avalSubjectToTbkM584SpousalConsent
    · exact hTtk
    · exact verdict_and_status_viol_of_left _ _ hTtk (evalSpousalConsentM584_ne_conf _ _)

/-- 52. `TTK m. 701/4` & M5: Kimin hesabina verildigi belirtilmemisse veya `.specified ""`
    (bos/bosluk metin) girilmisse aval duzenleyen icin verilmis sayilir; `.namedParty ""` uretilmez. -/
theorem ttk_m701_4_unspecified_or_blank_account_defaults_to_drawer (a : AvalInputTtkM700)
    (hCase : a.specifiedAccount = .unspecified ∨
             (∃ lbl, a.specifiedAccount = .specified lbl ∧ isBlankLabel lbl = true)) :
    resolveAvalBeneficiaryM701_4 a = .drawerByStatutoryDefault := by
  rcases hCase with hU | ⟨lbl, hS, hB⟩
  · simp [resolveAvalBeneficiaryM701_4, hU]
  · simp [resolveAvalBeneficiaryM701_4, hS, hB]

/-- 53. M5 (`TTK m. 700/1`, `m. 702/1`, `m. 702/3`, `m. 794/2`):
    - Kismi aval `0 < covered ≤ total` ile gecerli (`.sat`), `covered = 0` veya `covered > total` ile `.viol`.
    - Cekte muhatap acik ibareyle dahi aval veremez (`TTK m. 794/2` -> `.viol`).
    - Gecerli avalde `m. 702/1` sorumluluk kapsami ve odeme sonrasi `m. 702/3` hak iktisabi dogar. -/
theorem ttk_m700_m702_m794_2_scope_partial_cheque_drawee_and_subrogation :
    let validPartial : AvalInputTtkM700 :=
      { witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 with
        coverageScope := .partialAmount 50000 100000
        specifiedAccount := .specified "Kabul Eden A.S."
        avalistPaidInstrument := .yes }
    let invalidZeroPartial : AvalInputTtkM700 :=
      { validPartial with coverageScope := .partialAmount 0 100000 }
    let invalidOverPartial : AvalInputTtkM700 :=
      { validPartial with coverageScope := .partialAmount 150000 100000 }
    let chequeDraweeAval : AvalInputTtkM700 :=
      { instrumentKind := .cheque
        placement := .backOfBill
        signedByAvalist := .yes
        explicitAvalPhrase := .yes
        avalistIsDrawee := .yes
        underlyingFormalDefect := .no
        instrumentIssueDate := some ⟨2026, 5, 1⟩
        avalDate := some ⟨2026, 5, 2⟩ }
    let blankLabelAval : AvalInputTtkM700 :=
      { witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 with
        specifiedAccount := .specified "" }
    let resP := evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson validPartial {}
    resP.verdict.status = .sat ∧
    resP.liabilityScope = some ⟨.namedParty "Kabul Eden A.S.", .partialAmount 50000 100000⟩ ∧
    resP.postPaymentRights =
      .acquiresBillRightsAgainstBeneficiaryAndPriorObligors
        (.namedParty "Kabul Eden A.S.") (.partialAmount 50000 100000) ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson invalidZeroPartial {}).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson invalidOverPartial {}).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson chequeDraweeAval {}).verdict.status = .viol ∧
    "ttk6102_m794_2_cheque_drawee_cannot_give_aval" ∈
      (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson chequeDraweeAval {}).verdict.violations ∧
    resolveAvalBeneficiaryM701_4 blankLabelAval = .drawerByStatutoryDefault := by
  decide

/-- 54. M5 (`TTK m. 794/2`): Cekte muhatap (`avalistIsDrawee = .yes`) hicbir konumda ve
    acik ibareyle dahi gecerli aval veremez (`.viol`). -/
theorem ttk_m794_2_cheque_drawee_never_valid_aval (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hDates : optDateValid a.instrumentIssueDate = true ∧ optDateValid a.avalDate = true)
    (hCheque : a.instrumentKind = .cheque)
    (hDrawee : a.avalistIsDrawee = .yes) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r gk a s).postPaymentRights = .noRightsInvalidAval := by
  have hTtk : (Verdict.andAll [
      (match a.coverageScope with
       | .fullAmount => Verdict.mkSat
       | .partialAmount covered total =>
           if 0 < covered && covered ≤ total then Verdict.mkSat
           else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"),
      Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval",
      (match a.instrumentIssueDate, a.avalDate with
       | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
       | some _, none => Verdict.mkSat
       | some id, some ad =>
           if lexDateLe id ad then Verdict.mkSat
           else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")),
      triToVerdict "ttk6102_m701_2_aval_signature_unknown"
        "ttk6102_m701_2_aval_not_signed" a.signedByAvalist,
      (match a.placement with
       | .separateDocument => Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_1_placement_unknown")
       | .faceOfBill =>
           Verdict.or
             (triToVerdict "ttk6102_m701_2_phrase_unknown"
               "ttk6102_m701_2_no_explicit_phrase" a.explicitAvalPhrase)
             (Verdict.mkViol "ttk6102_m701_3_face_signer_is_drawee_or_drawer")
       | .backOfBill | .allonge =>
           triToVerdict "ttk6102_m701_2_phrase_unknown"
             "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" a.explicitAvalPhrase),
      (match a.underlyingFormalDefect with
       | .no      => Verdict.mkSat
       | .yes     => Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m702_2_formal_defect_unknown"))
    ]).status = .viol := by
    apply andAll_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · cases a.coverageScope with
        | fullAmount => simp [Verdict.mkSat]
        | partialAmount c t =>
            by_cases hb : (0 < c && c ≤ t) = true <;> simp [hb, Verdict.mkSat, Verdict.mkViol]
      · simp [Verdict.mkViol]
      · cases a.instrumentIssueDate with
        | none => simp [Verdict.mkUndet]
        | some id =>
            cases a.avalDate with
            | none => simp [Verdict.mkSat]
            | some ad =>
                by_cases hle : lexDateLe id ad = true <;>
                  simp [hle, Verdict.mkSat, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · cases a.placement
        · exact verdict_or_ne_conf _ _ (triToVerdict_ne_conf _ _ _) (by simp [Verdict.mkViol])
        · exact triToVerdict_ne_conf _ _ _
        · exact triToVerdict_ne_conf _ _ _
        · simp [Verdict.mkViol]
        · simp [Verdict.mkUndet]
      · cases a.underlyingFormalDefect <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · exact ⟨Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval", by simp, rfl⟩
  unfold evalAvalTtkM700_702
  simp only [hNoDraweeConf, Bool.false_eq_true, ↓reduceIte]
  simp only [hDates.1, hDates.2, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hCheque, hDrawee, beq_self_eq_true]
  cases r.avalSubjectToTbkM584SpousalConsent
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hTtk]
    exact ⟨rfl, rfl⟩
  · have hv := verdict_and_status_viol_of_left _ _ hTtk
      (evalSpousalConsentM584_ne_conf r { s with guarantorKind := gk })
    simp only [↓reduceIte]
    rw [hv]
    exact ⟨rfl, rfl⟩

/-- 55. `TTK m. 702/2`: Sekil noksanligi yoksa, alttaki borcun baska herhangi bir nedenle
    gecersiz olmasi avalin gecerliligini ETKILEMEZ (`.sat` kalir). -/
theorem ttk_m702_2_aval_survives_substantive_invalidity_without_formal_defect
    (r : SuretyAvalReading) (gk : GuarantorKind) (a : AvalInputTtkM700)
    (s : SpousalConsentInputM584) (substInv : TriBool) (id : SimpleDate)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hIbbgk : r.avalSubjectToTbkM584SpousalConsent = false)
    (hKind : a.instrumentKind = .billOfExchange ∨ a.instrumentKind = .promissoryNote)
    (hCov : a.coverageScope = .fullAmount)
    (hIssue : a.instrumentIssueDate = some id)
    (hDates : isValidSimpleDate id = true ∧ optDateValid a.avalDate = true)
    (hChrono : match a.avalDate with | some ad => lexDateLe id ad = true | none => True)
    (hPlace : a.placement = .faceOfBill ∨ a.placement = .backOfBill ∨ a.placement = .allonge)
    (hSig : a.signedByAvalist = .yes)
    (hPhrase : a.explicitAvalPhrase = .yes)
    (hNoFormal : a.underlyingFormalDefect = .no) :
    (evalAvalTtkM700_702 r gk { a with underlyingSubstantiveInvalidity := substInv } s).verdict.status = .sat := by
  have hch : (match a.instrumentIssueDate, a.avalDate with
      | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
      | some _, none => Verdict.mkSat
      | some id', some ad =>
          if lexDateLe id' ad then Verdict.mkSat
          else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")) =
      Verdict.mkSat := by
    rw [hIssue]
    cases ha : a.avalDate <;> simp_all
  have hD : (optDateValid a.instrumentIssueDate && optDateValid a.avalDate) = true := by
    rw [hIssue, hDates.2]; simp [optDateValid, hDates.1]
  unfold evalAvalTtkM700_702
  dsimp only
  simp only [hNoDraweeConf, hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIbbgk]
  rw [hch]
  rcases hKind with hk | hk <;> rcases hPlace with hp | hp | hp
  · cases a.avalistIsDrawee <;> cases a.signerIsDraweeOrDrawer <;>
      simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
        Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]
  · simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]
  · simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]
  · cases a.avalistIsDrawee <;> cases a.signerIsDraweeOrDrawer <;>
      simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
        Verdict.or, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]
  · simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]
  · simp [hk, hCov, hp, hSig, hPhrase, hNoFormal, triToVerdict, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-- 56. `TTK m. 702/2`: Senedin sekil noksanligi varsa aval de gecersiz olur (`.viol`). -/
theorem ttk_m702_2_formal_defect_voids_aval (r : SuretyAvalReading) (gk : GuarantorKind)
    (a : AvalInputTtkM700) (s : SpousalConsentInputM584)
    (hNoDraweeConf : (a.avalistIsDrawee == .yes && a.signerIsDraweeOrDrawer == .no) = false)
    (hDates : optDateValid a.instrumentIssueDate = true ∧ optDateValid a.avalDate = true)
    (hFormal : a.underlyingFormalDefect = .yes) :
    (evalAvalTtkM700_702 r gk a s).verdict.status = .viol := by
  have hTtk : (Verdict.andAll [
      (match a.coverageScope with
       | .fullAmount => Verdict.mkSat
       | .partialAmount covered total =>
           if 0 < covered && covered ≤ total then Verdict.mkSat
           else Verdict.mkViol "ttk6102_m700_1_invalid_partial_aval_amount"),
      (match a.instrumentKind with
       | .billOfExchange | .promissoryNote => Verdict.mkSat
       | .cheque =>
           match a.avalistIsDrawee with
           | .yes => Verdict.mkViol "ttk6102_m794_2_cheque_drawee_cannot_give_aval"
           | .no  => Verdict.mkSat
           | .unknown =>
               if a.signerIsDraweeOrDrawer == .no then Verdict.mkSat
               else Verdict.mkUndet (.missingFact "ttk6102_m794_2_cheque_drawee_status_unknown")),
      (match a.instrumentIssueDate, a.avalDate with
       | none, _ => Verdict.mkUndet (.missingFact "ttk6102_m701_instrument_issue_date_missing")
       | some _, none => Verdict.mkSat
       | some id, some ad =>
           if lexDateLe id ad then Verdict.mkSat
           else Verdict.mkUndet (.missingFact "ttk6102_m701_aval_predates_instrument_open_bill_check")),
      triToVerdict "ttk6102_m701_2_aval_signature_unknown"
        "ttk6102_m701_2_aval_not_signed" a.signedByAvalist,
      (match a.placement with
       | .separateDocument => Verdict.mkViol "ttk6102_m701_1_not_on_bill_or_allonge"
       | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_1_placement_unknown")
       | .faceOfBill =>
           Verdict.or
             (triToVerdict "ttk6102_m701_2_phrase_unknown"
               "ttk6102_m701_2_no_explicit_phrase" a.explicitAvalPhrase)
             (match (if a.avalistIsDrawee == .yes then TriBool.yes else a.signerIsDraweeOrDrawer) with
              | .no      => Verdict.mkSat
              | .yes     => Verdict.mkViol "ttk6102_m701_3_face_signer_is_drawee_or_drawer"
              | .unknown => Verdict.mkUndet (.missingFact "ttk6102_m701_3_signer_role_unknown"))
       | .backOfBill | .allonge =>
           triToVerdict "ttk6102_m701_2_phrase_unknown"
             "ttk6102_m701_2_back_or_allonge_requires_explicit_phrase" a.explicitAvalPhrase),
      Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval"
    ]).status = .viol := by
    apply andAll_viol_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · cases a.coverageScope with
        | fullAmount => simp [Verdict.mkSat]
        | partialAmount c t =>
            by_cases hb : (0 < c && c ≤ t) = true <;> simp [hb, Verdict.mkSat, Verdict.mkViol]
      · cases a.instrumentKind
        · simp [Verdict.mkSat]
        · simp [Verdict.mkSat]
        · cases a.avalistIsDrawee
          · simp [Verdict.mkViol]
          · simp [Verdict.mkSat]
          · by_cases hdd : (a.signerIsDraweeOrDrawer == .no) = true <;>
              simp [hdd, Verdict.mkSat, Verdict.mkUndet]
      · cases a.instrumentIssueDate with
        | none => simp [Verdict.mkUndet]
        | some id =>
            cases a.avalDate with
            | none => simp [Verdict.mkSat]
            | some ad =>
                by_cases hle : lexDateLe id ad = true <;>
                  simp [hle, Verdict.mkSat, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · cases a.placement
        · exact verdict_or_ne_conf _ _ (triToVerdict_ne_conf _ _ _)
            (by cases a.avalistIsDrawee <;> cases a.signerIsDraweeOrDrawer <;>
                  simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet])
        · exact triToVerdict_ne_conf _ _ _
        · exact triToVerdict_ne_conf _ _ _
        · simp [Verdict.mkViol]
        · simp [Verdict.mkUndet]
      · simp [Verdict.mkViol]
    · exact ⟨Verdict.mkViol "ttk6102_m702_2_formal_defect_voids_aval", by simp, rfl⟩
  unfold evalAvalTtkM700_702
  simp only [hNoDraweeConf, hDates.1, hDates.2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hFormal]
  cases r.avalSubjectToTbkM584SpousalConsent
  · exact hTtk
  · exact verdict_and_status_viol_of_left _ _ hTtk (evalSpousalConsentM584_ne_conf _ _)

/-- 57. `Yargitay IBBGK 20.4.2018 E. 2017/4 K. 2018/5` (`2797 m. 45/5`): Kabul edilen HER
    okumada avalin gecerliligi es rizasi girdisinden tamamen bagimsizdir (`spousalCheckApplied = false`). -/
theorem ibbgk_2018_5_aval_exempt_from_spousal_consent_all_admissible (r : SuretyAvalReading)
    (gk : GuarantorKind) (a : AvalInputTtkM700) (s1 s2 : SpousalConsentInputM584)
    (hAdm : isAdmissibleReading r = true) :
    evalAvalTtkM700_702 r gk a s1 = evalAvalTtkM700_702 r gk a s2 ∧
    (evalAvalTtkM700_702 r gk a s1).spousalCheckApplied = false := by
  have hFalse : r.avalSubjectToTbkM584SpousalConsent = false :=
    every_admissible_reading_follows_ibbgk2018_on_aval r hAdm
  simp [evalAvalTtkM700_702, hFalse]

/-- 58. Tarihsel 2018 oncesi doktrin ayrismasi ve R1 duyarlilik tanigi (NC47 pozitif ikizi):
    Ayni evli avalist + es rizasiz aval vakasi, baglayici `r_bindingIbbgk2018` altinda `.sat`,
    kabul edilmez tarihsel `r_pre2018DoctrinalExtension` altinda `.viol` uretir. -/
theorem pre2018_doctrinal_reading_splits_from_ibbgk2018_on_married_aval :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessMarriedAvalWithoutSpousalConsent).verdict.status = .sat ∧
    (evalPersonalSecurity r_bindingIbbgk2018 witnessMarriedAvalWithoutSpousalConsent).scopeTag =
      .negotiableAvalTtkM700_Ibbgk2018 ∧
    (evalPersonalSecurity r_pre2018DoctrinalExtension witnessMarriedAvalWithoutSpousalConsent).verdict.status = .viol ∧
    (evalPersonalSecurity r_pre2018DoctrinalExtension witnessMarriedAvalWithoutSpousalConsent).scopeTag =
      .negotiableAvalPre2018Doctrinal := by
  decide

/-- 59. `TBK m. 603`: Gercek kisi tarafindan baska ad altinda verilen kisisel guvenceler
    (garanti sozlesmesi, borca katilma, diger kisisel guvence) kabul edilen her okumada
    kefaletle birebir ayni sekil, ehliyet, tutarlilik ve es rizasi hukmune tabidir. -/
theorem tbk_m603_extends_form_and_spousal_consent_to_natural_person_guarantee
    (r : SuretyAvalReading) (c : PersonalSecurityCase)
    (hAdm : isAdmissibleReading r = true)
    (hNP : c.guarantorKind = .naturalPerson)
    (hInst : c.instrument = .guaranteeContractM603 ∨
             c.instrument = .cumulativeDebtAssumptionM603 ∨
             c.instrument = .otherPersonalSecurityContractM603) :
    (evalPersonalSecurity r c).verdict =
      (evalPersonalSecurity r { c with instrument := .suretyship }).verdict ∧
    (evalPersonalSecurity r c).requestedTypeVerdict =
      (evalPersonalSecurity r { c with instrument := .suretyship }).requestedTypeVerdict ∧
    (evalPersonalSecurity r c).scopeTag = .extendedNaturalPersonSecurityTbkM603 := by
  have hm603 : r.tbkM603ExtendsToNaturalPersonGuarantee = true :=
    (every_admissible_reading_enforces_tbk_m603_and_open_texture r hAdm).1
  rcases hInst with h | h | h <;>
  · unfold evalPersonalSecurity
    simp only [h, hNP, hm603, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      syncSpousalInput, syncFormInput]
    cases detectSuretySpousalConflicts c.formM583 c.spousalConsentM584 <;> simp

/-- 60. `TBK m. 603` ("gercek kisilerce"): Tuzel kisinin garanti sozlesmesine TBK m. 603
    uzatimi uygulanmaz (`outsideTbkM603Scope`). -/
theorem tbk_m603_does_not_apply_to_legal_entity_guarantee (r : SuretyAvalReading)
    (c : PersonalSecurityCase)
    (hLE : c.guarantorKind = .legalEntity)
    (hInst : c.instrument = .guaranteeContractM603 ∨
             c.instrument = .cumulativeDebtAssumptionM603 ∨
             c.instrument = .otherPersonalSecurityContractM603)
    (hCap : c.guarantorHasCapacity = .yes) :
    (evalPersonalSecurity r c).verdict.status = .sat ∧
    (evalPersonalSecurity r c).scopeTag = .outsideTbkM603Scope := by
  rcases hInst with h | h | h <;>
    simp [evalPersonalSecurity, h, hLE, hCap, triToVerdict, Verdict.mkSat]

/-- 61. M6 (`4721 TMK m. 9-15` & `6102 TTK m. 670`): Guvence verenin / avalistin genel
    fiil ehliyeti yoksa (`.no`), tutarli her vakada ve tum okumalarda sonuc `.viol` olur;
    gerekce kodu kefalet/m.603 icin `TMK m. 9-15`, aval icin `TTK m. 670` + `TMK m. 9-15` tasir. -/
theorem tmk_m9_15_ttk_m670_lacks_capacity_always_voids_personal_security
    (r : SuretyAvalReading) (c : PersonalSecurityCase)
    (hNoCap : c.guarantorHasCapacity = .no)
    (hConsistent : detectSuretySpousalConflicts c.formM583 c.spousalConsentM584 = [])
    (hAvalConsistent : !(c.avalTtkM700.avalistIsDrawee == .yes &&
      c.avalTtkM700.signerIsDraweeOrDrawer == .no) = true) :
    (evalPersonalSecurity r c).verdict.status = .viol ∧
    (c.instrument = .negotiableAvalTtkM700 →
      "ttk6102_m670_tmk4721_m9_15_lacks_aval_capacity" ∈ (evalPersonalSecurity r c).verdict.violations) ∧
    (c.instrument ≠ .negotiableAvalTtkM700 →
      "tmk4721_m9_15_lacks_guarantor_capacity" ∈ (evalPersonalSecurity r c).verdict.violations) := by
  have hAnd3 : ∀ (code : String) (b d : Verdict), b.status ≠ .conf → d.status ≠ .conf →
      (Verdict.andAll [Verdict.mkViol code, b, d]).status = .viol ∧
      code ∈ (Verdict.andAll [Verdict.mkViol code, b, d]).violations := by
    intro code b d hb hd
    constructor
    · simp only [Verdict.andAll, List.foldl, Verdict.and, Verdict.mkViol]
      cases hb' : b.status <;> cases hd' : d.status <;> simp_all [statusAnd]
    · simp [Verdict.andAll, List.foldl, Verdict.and, Verdict.mkViol]
  unfold evalPersonalSecurity
  simp only [hNoCap, hConsistent, triToVerdict]
  cases c.instrument
  · have h := hAnd3 "tmk4721_m9_15_lacks_guarantor_capacity"
      (evalSuretyFormM583 r (syncFormInput c)).contractSurvivalVerdict
      (evalSpousalConsentM584 r (syncSpousalInput c)).verdict
      (evalSuretyFormM583_ne_conf r _).2 (evalSpousalConsentM584_ne_conf r _)
    refine ⟨h.1, fun hEq => (by cases hEq), fun _ => h.2⟩
  · dsimp only
    split
    · have h := hAnd3 "tmk4721_m9_15_lacks_guarantor_capacity"
        (evalSuretyFormM583 r (syncFormInput c)).contractSurvivalVerdict
        (evalSpousalConsentM584 r (syncSpousalInput c)).verdict
        (evalSuretyFormM583_ne_conf r _).2 (evalSpousalConsentM584_ne_conf r _)
      refine ⟨h.1, fun hEq => (by cases hEq), fun _ => h.2⟩
    · simp [Verdict.mkViol]
  · dsimp only
    split
    · have h := hAnd3 "tmk4721_m9_15_lacks_guarantor_capacity"
        (evalSuretyFormM583 r (syncFormInput c)).contractSurvivalVerdict
        (evalSpousalConsentM584 r (syncSpousalInput c)).verdict
        (evalSuretyFormM583_ne_conf r _).2 (evalSpousalConsentM584_ne_conf r _)
      refine ⟨h.1, fun hEq => (by cases hEq), fun _ => h.2⟩
    · simp [Verdict.mkViol]
  · dsimp only
    split
    · have h := hAnd3 "tmk4721_m9_15_lacks_guarantor_capacity"
        (evalSuretyFormM583 r (syncFormInput c)).contractSurvivalVerdict
        (evalSpousalConsentM584 r (syncSpousalInput c)).verdict
        (evalSuretyFormM583_ne_conf r _).2 (evalSpousalConsentM584_ne_conf r _)
      refine ⟨h.1, fun hEq => (by cases hEq), fun _ => h.2⟩
    · simp [Verdict.mkViol]
  · refine ⟨verdict_and_status_viol_of_left _ _ (by simp [Verdict.mkViol])
        (evalAvalTtkM700_702_ne_conf r c.guarantorKind c.avalTtkM700 _ hAvalConsistent),
      fun _ => by simp [Verdict.and, Verdict.mkViol],
      fun hNe => absurd rfl hNe⟩

/-- 62. B4 (Evrensel): Birlesik degerlendiricide `formM583` ile `spousalConsentM584`
    arasinda herhangi bir girdi celiskisi varsa sonuc kesin `.conf` olur ve asla `.sat` olmaz. -/
theorem unified_contradiction_returns_conf_never_sat (r : SuretyAvalReading)
    (c : PersonalSecurityCase) (h : NormativeCollision) (t : List NormativeCollision)
    (hConf : detectSuretySpousalConflicts c.formM583 c.spousalConsentM584 = h :: t)
    (hScope : c.instrument = .suretyship ∨
              ((c.instrument = .guaranteeContractM603 ∨
                c.instrument = .cumulativeDebtAssumptionM603 ∨
                c.instrument = .otherPersonalSecurityContractM603) ∧
               c.guarantorKind = .naturalPerson ∧
               r.tbkM603ExtendsToNaturalPersonGuarantee = true)) :
    (evalUnifiedGuarantee r c).verdict.status = .conf ∧
    (evalUnifiedGuarantee r c).verdict.status ≠ .sat := by
  rcases hScope with hs | ⟨hi, hnp, hm603⟩
  · simp [evalUnifiedGuarantee, evalPersonalSecurity, hs, hConf, Verdict.mkConf]
  · rcases hi with hi | hi | hi <;>
      simp [evalUnifiedGuarantee, evalPersonalSecurity, hi, hnp, hm603, hConf, Verdict.mkConf]

/-- 63. B4 (3 celiski karsi ornegi): Farkli kurulus tarihleri, ilk sozlesme vs agirlastirmayan
    degisiklik celiskisi ve sorumluluk artmiyor vs azami miktar artiyor celiskisinin ucu de
    kesin `.conf` uretir (hicbiri `.sat` olmaz). -/
theorem unified_three_contradiction_counterexamples_never_sat :
    let diffDates : PersonalSecurityCase :=
      { witnessValidMarriedSimpleSurety with
        spousalConsentM584 :=
          { witnessValidMarriedSimpleSurety.spousalConsentM584 with
            formationDate := some ⟨2026, 5, 12⟩ } }
    let initialVsAmendment : PersonalSecurityCase :=
      { witnessSuretyMissingSpousalConsent with
        formM583 := { witnessSuretyMissingSpousalConsent.formM583 with actKind := .suretyContract }
        spousalConsentM584 :=
          { witnessSuretyMissingSpousalConsent.spousalConsentM584 with
            isSubsequentAmendment := true
            amendmentIncreasesMaxAmount := .no
            amendmentConvertsSimpleToJoint := .no
            amendmentSignificantlyReducesSecurities := .no } }
    let noIncVsMaxInc : PersonalSecurityCase :=
      { witnessValidMarriedSimpleSurety with
        formM583 :=
          { witnessValidMarriedSimpleSurety.formM583 with
            actKind := .subsequentAmendment
            amendmentIncreasesLiability := .no
            inWriting := .no
            maxAmountHandwritten := .no }
        spousalConsentM584 :=
          { witnessValidMarriedSimpleSurety.spousalConsentM584 with
            isSubsequentAmendment := true
            amendmentIncreasesMaxAmount := .yes
            amendmentConvertsSimpleToJoint := .no
            amendmentSignificantlyReducesSecurities := .no } }
    (evalUnifiedGuarantee r_bindingIbbgk2018 diffDates).verdict.status = .conf ∧
    (evalUnifiedGuarantee r_bindingIbbgk2018 diffDates).verdict.status ≠ .sat ∧
    (evalUnifiedGuarantee r_bindingIbbgk2018 initialVsAmendment).verdict.status = .conf ∧
    (evalUnifiedGuarantee r_bindingIbbgk2018 initialVsAmendment).verdict.status ≠ .sat ∧
    (evalUnifiedGuarantee r_bindingIbbgk2018 noIncVsMaxInc).verdict.status = .conf ∧
    (evalUnifiedGuarantee r_bindingIbbgk2018 noIncVsMaxInc).verdict.status ≠ .sat := by
  decide

/-! #### Grup E: Alt Sistem 4 - Adi kefalet, acigin kapatilmasi kefaleti ve vade defileri (`6098 TBK m. 585/1-3` & `m. 590/1`) -/

private theorem evalPursuitTimingM590_1_eq_sat (inp : SimpleSuretyPursuitInputM585)
    (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True) :
    evalPursuitTimingM590_1 inp = Verdict.mkSat := by
  unfold evalPursuitTimingM590_1
  simp only [hP, hA, hAgreedOk, ↓reduceIte]
  cases hd : inp.principalDebtDueDate with
  | none => rfl
  | some dueD =>
      rw [hd] at hDueOk
      simp [hDueOk]

/-- 64. `TBK m. 585` & `m. 590/1`: Gecersiz takvim tarihi, asil borc muacceliyetinden once
    takip veya belirlenen sozlesmesel vadeden once takip daima `.viol` uretir. -/
theorem m585_invalid_date_or_premature_pursuit_viol (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true)
    (hBad : (optDateValid inp.pursuitDate && optDateValid inp.principalDebtDueDate && optDateValid inp.agreedDueDate) = false ∨
            (∃ pd agreedD, inp.pursuitDate = some pd ∧ inp.agreedDueDate = some agreedD ∧
              lexDateLe agreedD pd = false) ∨
            (∃ pd dueD, inp.pursuitDate = some pd ∧ inp.principalDebtDueDate = some dueD ∧
              lexDateLe dueD pd = false)) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .invalidDateOrPrematurePursuit := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  unfold evalSimpleSuretyDirectPursuitM585Core
  rcases hBad with hInv | ⟨pd, agreedD, hP, hA, hOrd⟩ | ⟨pd, dueD, hP, hD, hOrd⟩
  · simp [hInv, Verdict.mkViol]
  · cases hd : (optDateValid inp.pursuitDate && optDateValid inp.principalDebtDueDate && optDateValid inp.agreedDueDate)
    · simp [Verdict.mkViol]
    · simp [evalPursuitTimingM590_1, hP, hA, hOrd, Verdict.mkViol]
  · cases hd : (optDateValid inp.pursuitDate && optDateValid inp.principalDebtDueDate && optDateValid inp.agreedDueDate)
    · simp [Verdict.mkViol]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalPursuitTimingM590_1, hP, hD, hOrd]
      cases inp.agreedDueDate with
      | none => simp [Verdict.mkViol]
      | some agreedD =>
          by_cases hle : lexDateLe agreedD pd = true <;> simp [hle, Verdict.mkViol]

/-- 65. M7 (`TBK m. 590/1`): Borclunun iflasi asil borcu muaccel kilsa dahi belirlenen
    sozlesmesel vadeden (`agreedDueDate`) once kefile karsi takibat YAPILAMAZ (`.viol`). -/
theorem tbk_m590_1_bankruptcy_still_bars_pursuit_before_agreed_due_date
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hDates : optDateValid inp.pursuitDate = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              optDateValid inp.agreedDueDate = true)
    (hBank : inp.principalDebtorBankrupt = .yes)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hBeforeAgreed : lexDateLe agreedD pd = false) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .invalidDateOrPrematurePursuit ∧
    "tbk6098_m590_1_pursuit_before_agreed_due_date" ∈
      (evalSimpleSuretyDirectPursuitM585 inp).verdict.violations := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have _ := hBank
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hDates.1, hDates.2.1, hDates.2.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [evalPursuitTimingM590_1, hP, hA, hBeforeAgreed, Verdict.mkViol]

private theorem pursuitDatesValid (inp : SimpleSuretyPursuitInputM585) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true) :
    (optDateValid inp.pursuitDate && optDateValid inp.principalDebtDueDate && optDateValid inp.agreedDueDate) = true := by
  rw [hP, hA, hDates.2.1]
  simp [optDateValid, hDates.1, hDates.2.2]

private theorem evalPledgeDefenseM585_2_ne_conf (inp : SimpleSuretyPursuitInputM585) :
    (evalPledgeDefenseM585_2 inp).status ≠ .conf := by
  unfold evalPledgeDefenseM585_2
  cases inp.principalDebtorBankrupt <;> cases inp.principalDebtorConcordatMoratorium <;>
    cases inp.claimSecuredByPriorOrContemporaneousPledge <;> cases inp.pledgeExhaustedFirst <;>
    simp [triOr, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- 66. `TBK m. 585-586`: Tartisma defi adi kefalet icindir; vadesi gelmis muteselsil kefalette
    sonuc `outsideSimpleSuretyScope` olur, ancak m. 586 kosullari denetlenmediginden `.undet`. -/
theorem m585_joint_surety_outside_subsidiarity_scope (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true)
    (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hJoint : inp.suretyType = .jointSurety) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .undet ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .outsideSimpleSuretyScope := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp [hD, hT, hJoint, Verdict.mkSat, Verdict.mkUndet]

/-- 67. `TBK m. 585/1`: Olagan adi kefalette dort istisnanin hicbiri yoksa alacakli asil
    borcluya basvurmadan kefili dogrudan takip edemez (`.viol`, `barredBySubsidiarityDefenseM585_1`). -/
theorem m585_1_simple_surety_direct_pursuit_barred_when_no_exception
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hSimple : inp.suretyType = .simpleSurety)
    (h1 : inp.definitiveInsolvencyCertificate = .no)
    (h2a : inp.pursuitInTurkiyeImpossible = .no)
    (h2b : inp.pursuitInTurkiyeSignificantlyDifficult = .no)
    (h3 : inp.principalDebtorBankrupt = .no)
    (h4 : inp.principalDebtorConcordatMoratorium = .no) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .barredBySubsidiarityDefenseM585_1 := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSimple, h1, h2a, h2b, h3, h4,
    evalPledgeDefenseM585_2, triToVerdict, triOr, Verdict.orAll, List.foldl]
  cases inp.claimSecuredByPriorOrContemporaneousPledge <;>
    cases inp.pledgeExhaustedFirst <;>
    simp [Verdict.andAll, List.foldl, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

/-- 68. `TBK m. 585/1`: Olagan adi kefalette dort istisnadan herhangi biri varsa, vade gelmisse
    ve alacak rehinle teminat altina alinmamissa dogrudan basvuru mumkundur (`.sat`). -/
theorem m585_1_direct_pursuit_allowed_with_exception_and_no_pledge
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hSimple : inp.suretyType = .simpleSurety)
    (hExc : inp.definitiveInsolvencyCertificate = .yes ∨
            inp.pursuitInTurkiyeImpossible = .yes ∨
            inp.pursuitInTurkiyeSignificantlyDifficult = .yes ∨
            inp.principalDebtorBankrupt = .yes ∨
            inp.principalDebtorConcordatMoratorium = .yes)
    (hNoPledge : inp.claimSecuredByPriorOrContemporaneousPledge = .no) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .sat ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .directPursuitPermitted := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkSat := by
    unfold evalPledgeDefenseM585_2
    simp only [hNoPledge, beq_self_eq_true]
    cases (triOr inp.principalDebtorBankrupt inp.principalDebtorConcordatMoratorium == .yes) <;> rfl
  have hDirSat : (Verdict.orAll "tbk6098_m585_1_must_pursue_principal_debtor_first" [
      triToVerdict "tbk6098_m585_1_1_insolvency_cert_unknown" "tbk6098_m585_1_1_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_1_2_turkiye_impossible_unknown" "tbk6098_m585_1_2_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      (match inp.pursuitInTurkiyeSignificantlyDifficult with
       | .yes => Verdict.mkSat
       | .no => Verdict.mkViol "tbk6098_m585_1_2_turkiye_not_difficult"
       | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk585_1_2_turkiye_takibat_onemli_guclesme"))),
      triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown" "tbk6098_m585_1_3_not_bankrupt"
        inp.principalDebtorBankrupt,
      triToVerdict "tbk6098_m585_1_4_concordat_unknown" "tbk6098_m585_1_4_no_concordat_moratorium"
        inp.principalDebtorConcordatMoratorium]).status = .sat := by
    apply orAll_sat_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
      · cases inp.pursuitInTurkiyeSignificantlyDifficult <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
    · rcases hExc with h | h | h | h | h
      · exact ⟨triToVerdict "tbk6098_m585_1_1_insolvency_cert_unknown" "tbk6098_m585_1_1_no_insolvency_cert"
          inp.definitiveInsolvencyCertificate, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
      · exact ⟨triToVerdict "tbk6098_m585_1_2_turkiye_impossible_unknown" "tbk6098_m585_1_2_turkiye_not_impossible"
          inp.pursuitInTurkiyeImpossible, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
      · exact ⟨(match inp.pursuitInTurkiyeSignificantlyDifficult with
          | .yes => Verdict.mkSat
          | .no => Verdict.mkViol "tbk6098_m585_1_2_turkiye_not_difficult"
          | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk585_1_2_turkiye_takibat_onemli_guclesme"))),
          by simp, by simp [h, Verdict.mkSat]⟩
      · exact ⟨triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown" "tbk6098_m585_1_3_not_bankrupt"
          inp.principalDebtorBankrupt, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
      · exact ⟨triToVerdict "tbk6098_m585_1_4_concordat_unknown" "tbk6098_m585_1_4_no_concordat_moratorium"
          inp.principalDebtorConcordatMoratorium, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
  have hSatNotViol : (Verdict.mkSat.status == .viol) = false := rfl
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, hSatNotViol, hSimple, hPl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.andAll, List.foldl, Verdict.and]
  rw [hDirSat]
  simp [Verdict.mkSat, statusAnd]

/-- 69. `TBK m. 585/2`: Kesin aciz belgesi olsa dahi iflas veya konkordato mehli yoksa,
    kefaletten once/sirasinda verilmis ve paraya cevrilmemis rehin adi kefil aleyhine
    dogrudan takibi engeller (`.viol`, `barredByPledgeDefenseM585_2`). -/
theorem m585_2_pledge_defense_bars_insolvency_cert_without_bankruptcy_or_concordat
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hSimple : inp.suretyType = .simpleSurety)
    (hAciz : inp.definitiveInsolvencyCertificate = .yes)
    (hNoBank : inp.principalDebtorBankrupt = .no)
    (hNoConc : inp.principalDebtorConcordatMoratorium = .no)
    (hPledge : inp.claimSecuredByPriorOrContemporaneousPledge = .yes)
    (hNotExh : inp.pledgeExhaustedFirst = .no) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .barredByPledgeDefenseM585_2 ∧
    "tbk6098_m585_2_pledge_must_be_exhausted_first" ∈
      (evalSimpleSuretyDirectPursuitM585 inp).verdict.violations := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkViol "tbk6098_m585_2_pledge_must_be_exhausted_first" := by
    simp [evalPledgeDefenseM585_2, hNoBank, hNoConc, hPledge, hNotExh, triOr]
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSimple, hAciz, hNoBank, hNoConc, hPl]
  cases inp.pursuitInTurkiyeImpossible <;> cases inp.pursuitInTurkiyeSignificantlyDifficult <;>
    simp [triToVerdict, Verdict.orAll, Verdict.andAll, List.foldl, Verdict.and, Verdict.or,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]

/-- 70. `TBK m. 585/1-3` & `m. 585/2` c. 2 (yalniz olagan adi kefalet `simpleSurety` ve
    belirlenen vadenin gelmesi kosuluyla): Borclunun iflasina karar verilmesi hem tartisma
    defini hem rehnin paraya cevrilmesi defini yener. -/
theorem m585_2_bankruptcy_defeats_both_subsidiarity_and_pledge_defense_simple_surety
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hSimple : inp.suretyType = .simpleSurety)
    (hBank : inp.principalDebtorBankrupt = .yes) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .sat ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .directPursuitPermitted := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkSat := by
    simp [evalPledgeDefenseM585_2, hBank, triOr]
  have hDirSat : (Verdict.orAll "tbk6098_m585_1_must_pursue_principal_debtor_first" [
      triToVerdict "tbk6098_m585_1_1_insolvency_cert_unknown" "tbk6098_m585_1_1_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_1_2_turkiye_impossible_unknown" "tbk6098_m585_1_2_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      (match inp.pursuitInTurkiyeSignificantlyDifficult with
       | .yes => Verdict.mkSat
       | .no => Verdict.mkViol "tbk6098_m585_1_2_turkiye_not_difficult"
       | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk585_1_2_turkiye_takibat_onemli_guclesme"))),
      triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown" "tbk6098_m585_1_3_not_bankrupt" .yes,
      triToVerdict "tbk6098_m585_1_4_concordat_unknown" "tbk6098_m585_1_4_no_concordat_moratorium"
        inp.principalDebtorConcordatMoratorium]).status = .sat := by
    apply orAll_sat_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
      · cases inp.pursuitInTurkiyeSignificantlyDifficult <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
    · exact ⟨triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown" "tbk6098_m585_1_3_not_bankrupt" .yes,
        by simp, by simp [triToVerdict, Verdict.mkSat]⟩
  have hSatNotViol : (Verdict.mkSat.status == .viol) = false := rfl
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, hSatNotViol, hSimple, hBank, hPl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.andAll, List.foldl, Verdict.and]
  rw [hDirSat]
  simp [Verdict.mkSat, statusAnd]

/-- 71. `TBK m. 585/1-4` & `m. 585/2` c. 2 (yalniz olagan adi kefalet `simpleSurety` ve
    belirlenen vadenin gelmesi kosuluyla): Borcluya konkordato mehli verilmesi hem tartisma
    defini hem rehnin paraya cevrilmesi defini yener. -/
theorem m585_2_concordat_defeats_both_subsidiarity_and_pledge_defense_simple_surety
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hSimple : inp.suretyType = .simpleSurety)
    (hConc : inp.principalDebtorConcordatMoratorium = .yes) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .sat ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .directPursuitPermitted := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hTri : triOr inp.principalDebtorBankrupt .yes = .yes := by
    cases inp.principalDebtorBankrupt <;> rfl
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkSat := by
    simp [evalPledgeDefenseM585_2, hConc, hTri]
  have hDirSat : (Verdict.orAll "tbk6098_m585_1_must_pursue_principal_debtor_first" [
      triToVerdict "tbk6098_m585_1_1_insolvency_cert_unknown" "tbk6098_m585_1_1_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_1_2_turkiye_impossible_unknown" "tbk6098_m585_1_2_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      (match inp.pursuitInTurkiyeSignificantlyDifficult with
       | .yes => Verdict.mkSat
       | .no => Verdict.mkViol "tbk6098_m585_1_2_turkiye_not_difficult"
       | .unknown => Verdict.mkUndet (.openTexture (.custom "tbk585_1_2_turkiye_takibat_onemli_guclesme"))),
      triToVerdict "tbk6098_m585_1_3_bankruptcy_unknown" "tbk6098_m585_1_3_not_bankrupt"
        inp.principalDebtorBankrupt,
      triToVerdict "tbk6098_m585_1_4_concordat_unknown" "tbk6098_m585_1_4_no_concordat_moratorium" .yes]).status = .sat := by
    apply orAll_sat_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
      · cases inp.pursuitInTurkiyeSignificantlyDifficult <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · exact triToVerdict_ne_conf _ _ _
      · exact triToVerdict_ne_conf _ _ _
    · exact ⟨triToVerdict "tbk6098_m585_1_4_concordat_unknown" "tbk6098_m585_1_4_no_concordat_moratorium" .yes,
        by simp, by simp [triToVerdict, Verdict.mkSat]⟩
  have hSatNotViol : (Verdict.mkSat.status == .viol) = false := rfl
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, hSatNotViol, hSimple, hConc, hPl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.andAll, List.foldl, Verdict.and]
  rw [hDirSat]
  simp [Verdict.mkSat, statusAnd]

/-- 72. B3 (`TBK m. 585/3` acigin kapatilmasi kefaleti): Borclunun iflasi, konkordato mehli ve
    Turkiye'de takibin onemli olcude guclesmesi birlikte `.yes` olsa dahi; kesin aciz belgesi,
    Turkiye'de takibin imkansizligi ve konkordatonun kesinlesmesi `.no` ise dogrudan takip `.viol` olur. -/
theorem m585_3_loss_guarantee_bankruptcy_moratorium_and_difficulty_insufficient
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hLoss : inp.suretyType = .lossGuarantee)
    (hNoAciz : inp.definitiveInsolvencyCertificate = .no)
    (hNoImp : inp.pursuitInTurkiyeImpossible = .no)
    (hNoConf : inp.concordatConfirmed = .no)
    (hDiff : inp.pursuitInTurkiyeSignificantlyDifficult = .yes)
    (hBank : inp.principalDebtorBankrupt = .yes)
    (hMor : inp.principalDebtorConcordatMoratorium = .yes) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .barredByLossGuaranteeDefenseM585_3 := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  let _ := hDiff
  let _ := hMor
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkSat := by
    simp [evalPledgeDefenseM585_2, hBank, triOr]
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoss, hNoAciz, hNoImp, hNoConf, hPl]
  cases inp.contractRequiresPriorDebtorPursuit <;>
    simp [triToVerdict, Verdict.orAll, Verdict.andAll, List.foldl, Verdict.and, Verdict.or,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr]

/-- 73. B3 (`TBK m. 585/3` acigin kapatilmasi kefaleti): Kesin aciz belgesi, Turkiye'de takibin
    imkansizligi veya konkordatonun kesinlesmesi (`.yes`) ile sozlesmede oncelik kaydi yoksa (`.no`),
    rehin yoksa ve vade gelmisse dogrudan takip `.sat` olur. -/
theorem m585_3_loss_guarantee_allowed_with_statutory_ground
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hLoss : inp.suretyType = .lossGuarantee)
    (hGround : inp.definitiveInsolvencyCertificate = .yes ∨
               inp.pursuitInTurkiyeImpossible = .yes ∨
               inp.concordatConfirmed = .yes)
    (hNoClause : inp.contractRequiresPriorDebtorPursuit = .no)
    (hNoPledge : inp.claimSecuredByPriorOrContemporaneousPledge = .no) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .sat ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .directPursuitPermitted := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPl : evalPledgeDefenseM585_2 inp = Verdict.mkSat := by
    unfold evalPledgeDefenseM585_2
    simp only [hNoPledge, beq_self_eq_true]
    cases (triOr inp.principalDebtorBankrupt inp.principalDebtorConcordatMoratorium == .yes) <;> rfl
  have hLossSat : (Verdict.orAll "tbk6098_m585_3_loss_guarantee_prerequisites_not_met" [
      triToVerdict "tbk6098_m585_3_insolvency_cert_unknown" "tbk6098_m585_3_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_3_turkiye_impossible_unknown" "tbk6098_m585_3_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      triToVerdict "tbk6098_m585_3_concordat_confirmed_unknown" "tbk6098_m585_3_concordat_not_confirmed"
        inp.concordatConfirmed]).status = .sat := by
    apply orAll_sat_of_mem
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact triToVerdict_ne_conf _ _ _
    · rcases hGround with h | h | h
      · exact ⟨triToVerdict "tbk6098_m585_3_insolvency_cert_unknown" "tbk6098_m585_3_no_insolvency_cert"
          inp.definitiveInsolvencyCertificate, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
      · exact ⟨triToVerdict "tbk6098_m585_3_turkiye_impossible_unknown" "tbk6098_m585_3_turkiye_not_impossible"
          inp.pursuitInTurkiyeImpossible, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
      · exact ⟨triToVerdict "tbk6098_m585_3_concordat_confirmed_unknown" "tbk6098_m585_3_concordat_not_confirmed"
          inp.concordatConfirmed, by simp, by simp [h, triToVerdict, Verdict.mkSat]⟩
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, hLoss, hNoClause, hPl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.andAll, List.foldl, Verdict.and]
  simp [hLossSat, Verdict.mkSat, statusAnd]

/-- 74. B3 (`TBK m. 585/3` son cumle): Sozlesmede once asil borcluya basvuru zorunlulugu
    kararlastirilmissa (`contractRequiresPriorDebtorPursuit = .yes`), konkordatonun kesinlesmesi
    veya diger istisnalar olsa dahi dogrudan takip `.viol` olur. -/
theorem m585_3_loss_guarantee_contract_clause_bars_direct_pursuit
    (inp : SimpleSuretyPursuitInputM585) (hPlain : isPlainPursuit inp = true) (pd agreedD : SimpleDate)
    (hP : inp.pursuitDate = some pd)
    (hA : inp.agreedDueDate = some agreedD)
    (hDates : isValidSimpleDate pd = true ∧ optDateValid inp.principalDebtDueDate = true ∧
              isValidSimpleDate agreedD = true)
    (hAgreedOk : lexDateLe agreedD pd = true)
    (hDueOk : match inp.principalDebtDueDate with | some dueD => lexDateLe dueD pd = true | none => True)
    (hLoss : inp.suretyType = .lossGuarantee)
    (hClause : inp.contractRequiresPriorDebtorPursuit = .yes) :
    (evalSimpleSuretyDirectPursuitM585 inp).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 inp).outcome = .barredByLossGuaranteeDefenseM585_3 ∧
    "tbk6098_m585_3_contract_requires_prior_debtor_pursuit" ∈
      (evalSimpleSuretyDirectPursuitM585 inp).verdict.violations := by
  rw [evalSimpleSuretyDirectPursuitM585_eq_core inp hPlain]
  have hD := pursuitDatesValid inp pd agreedD hP hA hDates
  have hT := evalPursuitTimingM590_1_eq_sat inp pd agreedD hP hA hAgreedOk hDueOk
  have hPlNc := evalPledgeDefenseM585_2_ne_conf inp
  have hLgNc : (Verdict.orAll "tbk6098_m585_3_loss_guarantee_prerequisites_not_met" [
      triToVerdict "tbk6098_m585_3_insolvency_cert_unknown" "tbk6098_m585_3_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_3_turkiye_impossible_unknown" "tbk6098_m585_3_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      triToVerdict "tbk6098_m585_3_concordat_confirmed_unknown" "tbk6098_m585_3_concordat_not_confirmed"
        inp.concordatConfirmed]).status ≠ .conf := by
    cases inp.definitiveInsolvencyCertificate <;> cases inp.pursuitInTurkiyeImpossible <;>
      cases inp.concordatConfirmed <;>
      simp [Verdict.orAll, List.foldl, Verdict.or, triToVerdict, Verdict.mkSat, Verdict.mkViol,
        Verdict.mkUndet, statusOr]
  have hDL : (Verdict.and (Verdict.orAll "tbk6098_m585_3_loss_guarantee_prerequisites_not_met" [
      triToVerdict "tbk6098_m585_3_insolvency_cert_unknown" "tbk6098_m585_3_no_insolvency_cert"
        inp.definitiveInsolvencyCertificate,
      triToVerdict "tbk6098_m585_3_turkiye_impossible_unknown" "tbk6098_m585_3_turkiye_not_impossible"
        inp.pursuitInTurkiyeImpossible,
      triToVerdict "tbk6098_m585_3_concordat_confirmed_unknown" "tbk6098_m585_3_concordat_not_confirmed"
        inp.concordatConfirmed])
      (Verdict.mkViol "tbk6098_m585_3_contract_requires_prior_debtor_pursuit")).status = .viol :=
    verdict_and_status_viol_of_right _ _ hLgNc rfl
  unfold evalSimpleSuretyDirectPursuitM585Core
  simp only [hD, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLoss, hClause, hDL]
  have hSatNotViol : (Verdict.mkSat.status == .viol) = false := rfl
  simp only [hSatNotViol, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, trivial, ?_⟩
  · simp only [Verdict.andAll, List.foldl]
    have h1 : (Verdict.and Verdict.mkSat _).status = .viol :=
      verdict_and_status_viol_of_right _ _ (by simp [Verdict.mkSat]) hDL
    exact verdict_and_status_viol_of_left _ _ h1 hPlNc
  · simp [Verdict.andAll, List.foldl, Verdict.and, Verdict.mkSat, Verdict.mkViol]

/-- 75. M2: Varsayilan (bos, `pursuitDate = none`) `SimpleSuretyPursuitInputM585` girdisi
    asla `.sat` uretmez, `.undet` doner. -/
theorem m585_default_input_is_undetermined_never_sat :
    (evalSimpleSuretyDirectPursuitM585 {}).verdict.status = .undet ∧
    (evalSimpleSuretyDirectPursuitM585 {}).outcome = .undeterminedPursuitPrerequisites := by
  decide

/-- A11 taniklari: 6455 (11.04.2013) oncesi sirket yoneticisi kefaletinde m. 584/3 muafiyeti
    yoktur; 01.07.2012 oncesi kefalette TBK es rizasi kurali uygulanmaz. -/
theorem spousal_consent_transition_witnesses :
    let managerSurety : SpousalConsentInputM584 :=
      { guarantorKind := .naturalPerson, isMarried := .yes
        hasCourtSeparationDecree := .no, hasLegalRightToLiveSeparately := .no
        isCommercialCompanyShareholderOrManager := .yes, suretyRelatesToEnterpriseOrCompany := .yes
        spousalConsentWritten := .no, formationDate := some ⟨2012, 10, 1⟩ }
    (evalSpousalConsentM584 r_bindingIbbgk2018 managerSurety).verdict.status = .viol ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 { managerSurety with formationDate := some ⟨2013, 4, 11⟩ }).verdict.status = .sat ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 { managerSurety with formationDate := some ⟨2010, 10, 1⟩ }).verdict.status = .undet := by
  decide

/-! #### Grup F: Duyarlilik taniklari ve negatif kontrol yalitim / pozitif ikiz teoremleri -/

/-- 76. R2 duyarlilik tanigi: Muteselsil el yazisi eksik fakat taban sekli tam kefalette
    siki okuma `.viol`, donusum okumasi adi kefalet icin `.sat` (fakat muteselsil hala `.viol`). -/
theorem sensitivity_r2_missingJointHandwritingConvertsToSimple :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessJointSuretyMissingJointHandwriting).verdict.status = .viol ∧
    (evalPersonalSecurity r_bindingIbbgk2018_simpleConversion witnessJointSuretyMissingJointHandwriting).verdict.status = .sat ∧
    (evalPersonalSecurity r_bindingIbbgk2018_simpleConversion witnessJointSuretyMissingJointHandwriting).requestedTypeVerdict.status = .viol := by
  decide

/-- 77. R3 duyarlilik tanigi: Gercek kisi garanti sozlesmesi es rizasizken m. 603 aktif okumada
    `.viol`, m. 603 karsi-okumasinda `.sat`. -/
theorem sensitivity_r3_tbkM603ExtendsToNaturalPersonGuarantee :
    (evalPersonalSecurity ⟨false, false, true, true⟩ witnessNaturalPersonGuaranteeMissingConsent).verdict.status = .viol ∧
    (evalPersonalSecurity ⟨false, false, false, true⟩ witnessNaturalPersonGuaranteeMissingConsent).verdict.status = .sat := by
  decide

/-- 78. R4 duyarlilik tanigi: `TBK m. 584/2` guvence azalmasi `.unknown` iken acik doku
    koruyucu okuma `.undet`, karsi-okuma `.sat` uretir. -/
theorem sensitivity_r4_m584_2SecurityReductionOpenTexture :
    (evalSpousalConsentM584 ⟨false, false, true, true⟩ witnessAmendmentUnknownSecurityReduction).verdict.status = .undet ∧
    (evalSpousalConsentM584 ⟨false, false, true, false⟩ witnessAmendmentUnknownSecurityReduction).verdict.status = .sat := by
  decide

/-- 79. NC46 yalitim ve pozitif ikiz dogrulamasi: Hem el yazisi eksik tanik hem es rizasi eksik
    tanik baglayici okumada `.viol` olur; yalniz eksik tek unsur tamamlandiginda `.sat` olur. -/
theorem witness_nc46_isolated_handwriting_and_spousal_consent :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessSuretyMissingHandwrittenMaxAmount).verdict.status = .viol ∧
    (evalPersonalSecurity r_bindingIbbgk2018 witnessSuretyMissingSpousalConsent).verdict.status = .viol ∧
    (evalPersonalSecurity r_bindingIbbgk2018 witnessValidMarriedSimpleSurety).verdict.status = .sat := by
  decide

/-- 80. NC47 pozitif ikizi: Baglayici `r_bindingIbbgk2018` altinda evli gercek kisinin es rizasiz
    kambiyo avali `.sat` (gecerli) doner ve lehtari kanun geregi duzenleyendir (`TTK m. 701/4`). -/
theorem witness_nc47_positive_twin_ibbgk2018_aval_valid :
    (evalPersonalSecurity r_bindingIbbgk2018 witnessMarriedAvalWithoutSpousalConsent).verdict.status = .sat ∧
    resolveAvalBeneficiaryM701_4 witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 =
      .drawerByStatutoryDefault := by
  decide

/-! ### 9. Derleme-zamani `example` regresyon ve sinir kontrolleri -/

/-- Ornek 1 (B2): Ayni gun es rizasinda zamanlama ayrimi (`beforeOrSimultaneous` -> `.sat`,
    `afterFormation` -> `.viol`, `unknown` -> `.undet`) ve ertesi gun icazet -> `.viol`. -/
example :
    let sameDayBefore := { witnessValidMarriedSimpleSurety.spousalConsentM584 with
      spousalConsentDate := some ⟨2026, 5, 10⟩
      sameDayConsentTiming := .beforeOrSimultaneous }
    let sameDayAfter := { witnessValidMarriedSimpleSurety.spousalConsentM584 with
      spousalConsentDate := some ⟨2026, 5, 10⟩
      sameDayConsentTiming := .afterFormation }
    let sameDayUnknown := { witnessValidMarriedSimpleSurety.spousalConsentM584 with
      spousalConsentDate := some ⟨2026, 5, 10⟩
      sameDayConsentTiming := .unknown }
    let nextDay := { witnessValidMarriedSimpleSurety.spousalConsentM584 with
      spousalConsentDate := some ⟨2026, 5, 11⟩ }
    (evalSpousalConsentM584 r_bindingIbbgk2018 sameDayBefore).verdict.status = .sat ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 sameDayAfter).verdict.status = .viol ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 sameDayAfter).outcome = .invalidRetroactiveConsent ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 sameDayUnknown).verdict.status = .undet ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 nextDay).verdict.status = .viol := by
  decide

/-- Ornek 2 (M4): Sirket ortagi kisisel borc icin kefil olursa es rizasi olmadan `.viol`;
    sirketle ilgili kefalette ve `isMarried = .unknown` + 5570 kredisi halinde `.sat`. -/
example :
    let personalDebt := { witnessSuretyMissingSpousalConsent.spousalConsentM584 with
      isCommercialCompanyShareholderOrManager := .yes
      suretyRelatesToEnterpriseOrCompany := .no }
    let companyDebt := { personalDebt with
      suretyRelatesToEnterpriseOrCompany := .yes }
    let unknownMarital5570 : SpousalConsentInputM584 :=
      { guarantorKind := .naturalPerson
        isMarried := .unknown
        formationDate := some ⟨2026, 5, 10⟩
        isLaw5570InterestSupportedPublicBankLoan := .yes }
    (evalSpousalConsentM584 r_bindingIbbgk2018 personalDebt).verdict.status = .viol ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 companyDebt).verdict.status = .sat ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 unknownMarital5570).verdict.status = .sat := by
  decide

/-- Ornek 3 (B1): Takvim gecersizligi (`2026-02-29` ve `0000-01-01`) tum alt sistemlerde `.viol` uretir. -/
example :
    let badForm : SuretyFormInputM583 :=
      { witnessValidMarriedSimpleSurety.formM583 with suretyDate := some ⟨2026, 2, 29⟩ }
    let zeroYearConsent : SpousalConsentInputM584 :=
      { witnessValidMarriedSimpleSurety.spousalConsentM584 with formationDate := some ⟨0, 1, 1⟩ }
    let badAval : AvalInputTtkM700 :=
      { witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 with avalDate := some ⟨2026, 2, 29⟩ }
    let badPursuit : SimpleSuretyPursuitInputM585 :=
      { pursuitDate := some ⟨0, 1, 1⟩ }
    (evalSuretyFormM583 r_bindingIbbgk2018 badForm).requestedTypeVerdict.status = .viol ∧
    (evalSpousalConsentM584 r_bindingIbbgk2018 zeroYearConsent).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson badAval {}).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 badPursuit).verdict.status = .viol := by
  decide

/-- Ornek 4 (B3 & M7): Adi kefalet vs. acigin kapatilmasi kefaleti ve `TBK m. 590/1` vade siniri. -/
example :
    let acizWithPledge : SimpleSuretyPursuitInputM585 :=
      { suretyType := .simpleSurety
        definitiveInsolvencyCertificate := .yes
        pursuitInTurkiyeImpossible := .no
        pursuitInTurkiyeSignificantlyDifficult := .no
        principalDebtorBankrupt := .no
        principalDebtorConcordatMoratorium := .no
        claimSecuredByPriorOrContemporaneousPledge := .yes
        pledgeExhaustedFirst := .no
        pursuitDate := some ⟨2026, 6, 15⟩
        principalDebtDueDate := some ⟨2026, 6, 1⟩
        agreedDueDate := some ⟨2026, 6, 1⟩ }
    let bankruptBeforeAgreed : SimpleSuretyPursuitInputM585 :=
      { acizWithPledge with
        principalDebtorBankrupt := .yes
        agreedDueDate := some ⟨2026, 12, 1⟩ }
    let bankruptAtAgreed : SimpleSuretyPursuitInputM585 :=
      { acizWithPledge with principalDebtorBankrupt := .yes }
    let lossGuaranteeConfirmedConcordat : SimpleSuretyPursuitInputM585 :=
      { suretyType := .lossGuarantee
        definitiveInsolvencyCertificate := .no
        pursuitInTurkiyeImpossible := .no
        concordatConfirmed := .yes
        contractRequiresPriorDebtorPursuit := .no
        claimSecuredByPriorOrContemporaneousPledge := .no
        pursuitDate := some ⟨2026, 6, 15⟩
        agreedDueDate := some ⟨2026, 6, 1⟩ }
    (evalSimpleSuretyDirectPursuitM585 acizWithPledge).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 acizWithPledge).outcome = .barredByPledgeDefenseM585_2 ∧
    (evalSimpleSuretyDirectPursuitM585 bankruptBeforeAgreed).verdict.status = .viol ∧
    (evalSimpleSuretyDirectPursuitM585 bankruptAtAgreed).verdict.status = .sat ∧
    (evalSimpleSuretyDirectPursuitM585 lossGuaranteeConfirmedConcordat).verdict.status = .sat := by
  decide

/-- Ornek 5 (`TTK m. 702/2`): Alttaki borcun sekil disi gecersizliginde aval gecerli kalir (`.sat`),
    sekil noksanliginda ise gecersiz olur (`.viol`). -/
example :
    let substInvAval : AvalInputTtkM700 :=
      { witnessMarriedAvalWithoutSpousalConsent.avalTtkM700 with
        underlyingSubstantiveInvalidity := .yes
        underlyingFormalDefect := .no }
    let formalDefAval : AvalInputTtkM700 :=
      { substInvAval with underlyingFormalDefect := .yes }
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson substInvAval {}).verdict.status = .sat ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson formalDefAval {}).verdict.status = .viol := by
  decide

/-- Regresyon (B5, `6098 TBK m. 583/1, m. 583/3`): Adi kefaletin sonradan muteselsil
    kefalete donusturulmesinde (`amendmentConvertsSimpleToJoint = .yes`) `formM583.suretyType`
    `.simpleSurety` birakilsa dahi muteselsil sifatin el yazisi sarti atlanamaz;
    `requestedTypeVerdict` tum okumalarda `.viol`, kati butlan okumasinda `verdict` de `.viol` olur. -/
theorem unified_b5_simple_to_joint_amendment_requires_handwritten_joint_capacity :
    let baseCase : PersonalSecurityCase := {
      instrument := .suretyship,
      guarantorKind := .naturalPerson,
      guarantorHasCapacity := .yes,
      formM583 := {
        actKind := .subsequentAmendment,
        suretyType := .simpleSurety,
        amendmentIncreasesLiability := .yes,
        inWriting := .yes,
        maxAmountStated := .yes,
        suretyDateStated := .yes,
        suretyDate := some ⟨2026, 5, 10⟩,
        maxAmountHandwritten := .yes,
        dateHandwritten := .yes,
        jointCapacityHandwritten := .no
      },
      spousalConsentM584 := {
        guarantorKind := .naturalPerson,
        isMarried := .yes,
        formationDate := some ⟨2026, 5, 10⟩,
        isSubsequentAmendment := true,
        amendmentConvertsSimpleToJoint := .yes,
        spousalConsentWritten := .yes,
        spousalConsentDate := some ⟨2026, 5, 9⟩
      }
    }
    (evalPersonalSecurity r_bindingIbbgk2018 baseCase).requestedTypeVerdict.status = .viol ∧
    (evalPersonalSecurity { r_bindingIbbgk2018 with missingJointHandwritingConvertsToSimple := false } baseCase).verdict.status = .viol ∧
    (evalPersonalSecurity { r_bindingIbbgk2018 with missingJointHandwritingConvertsToSimple := false } baseCase).requestedTypeVerdict.status = .viol := by
  decide

/-- Regresyon (B6, `6102 TTK m. 701/3`): Policenin on yuzunde acik aval ibaresi olmadan
    atilan imzada `avalistIsDrawee = .yes` iken `signerIsDraweeOrDrawer = .yes` ve `.unknown`
    icin `.viol`, celiskili `.no` icin `.conf` uretilir (asla `.sat` olmaz). -/
theorem ttk_m701_3_b6_bill_drawee_bare_face_signature_never_sat :
    let baseAval : AvalInputTtkM700 := {
      instrumentKind := .billOfExchange,
      instrumentIssueDate := some ⟨2026, 5, 1⟩,
      avalDate := some ⟨2026, 5, 2⟩,
      signedByAvalist := .yes,
      placement := .faceOfBill,
      explicitAvalPhrase := .no,
      avalistIsDrawee := .yes,
      underlyingFormalDefect := .no
    }
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson
      { baseAval with signerIsDraweeOrDrawer := .yes } {}).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson
      { baseAval with signerIsDraweeOrDrawer := .unknown } {}).verdict.status = .viol ∧
    (evalAvalTtkM700_702 r_bindingIbbgk2018 .naturalPerson
      { baseAval with signerIsDraweeOrDrawer := .no } {}).verdict.status = .conf := by
  decide

end TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible

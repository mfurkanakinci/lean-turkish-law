/-
  TrLaw/Reasoning/ConcordatStayDefeasible.lean
  2004 sayili Icra ve Iflas Kanunu (IIK m. 288, m. 289, m. 293, m. 294, m. 295
  [7327/3 degisikligi], m. 297 [AYM 4.4.2024, E.2024/10, K.2024/97; RG yayim ve
  yururluk tarihi 6 Haziran 2024 / 6.6.2024], m. 308/c [7327/7 degisikligi]),
  6098 sayili Turk Borclar Kanunu (TBK m. 585/1-3-4, m. 585/2, m. 585/3, m. 586/1-2)
  ve 2429 sayili Kanun tatil uzamasi uzerinde konkordato muhleti ve bozulabilir
  (defeasible) istisnalari modeli (Lean 4, sifir Mathlib, tum teoremler eksiksiz ve
  yalniz standart cekirdek aksiyomlariyla kanitlanmistir).

  Bes alt sistem:
    1. IIK m. 288, m. 289 ve m. 293: Gecici muhlet ile kesin muhlet sonuclarinin
       esdegerligi (m. 288/1), gecici muhlet ilanina karsi 7 gunluk kesin alacakli
       itiraz suresi (m. 288/2; 1970+ takvim gecerliligi, leksikografik kronolojik
       sira, 2429 tatil uzamasi ve 2020-2035 kapsam kilidi) ile kesin muhlet kararinin
       yeni bir m. 288/2 itirazina tabi olmamasi (m. 293/1 uyarinca kesin muhlet
       talebinin kabulune karsi kanun yolu kapali, m. 293/2 uyarinca yalniz talebin
       reddine karsi istinaf yolu aciktir).
    2. IIK m. 294 ve m. 308/c (7327/7): Genel takip yasagi (6183 kamu alacaklari ve
       iflas takibi dahil), tedbir/ihtiyati haciz uygulama yasagi, zamanasimi/hak
       dusurucu sure durmasi (m. 294/1), IIK m. 206'nin birinci sirasindaki imtiyazli
       alacaklar icin haciz yoluyla takip istisnasi (Bozucu #1, m. 294/2), gecici muhlet
       kararindan sonra komiser izniyle akdedilmis borclar ile surekli borc iliskilerinde
       komiser izniyle borclu tarafindan kabul edilen karsi edimlerin temerrut halinde
       icra takibine konu edilebilmesi (Bozucu #3, m. 308/c/son, 7327/7; iflas takibi
       haric), kesin muhlet tarihinden itibaren teminatsiz alacaklarda faiz durmasi ve
       rehinli/tasdikli proje ayrimi (m. 294/3), muhlet oncesi yapilan mustakbel alacak
       devrinin muhletin verilmesinden sonra dogan alacaklar bakimindan hukumsuzlugu
       (ayni gun icin `SameDayOrder` ayrimi) ve bu hukumsuzlugun konkordatonun
       kesinlesmesiyle ortadan kalkmamasi (m. 294/6).
    3. IIK m. 295 (7327/3 dahil): Rehinle temin edilmis alacaklar icin rehnin paraya
       cevrilmesi yoluyla takip istisnasi (Bozucu #2) ile muhafaza tedbiri ve satis
       yasagi (m. 295/1), ayrica uc maddi kosuldan biri + m. 297/2 usulu ile rehinli
       malin satis izni alt-bozucusu (m. 295/2).
    4. IIK m. 297 ve AYM 4.4.2024, E.2024/10, K.2024/97 (RG 6 Haziran 2024): Borclunun
       mahkeme izni disinda yapamayacagi kanunen hukumsuz islemler (`voidUnderM297_2`),
       mahkeme izni verildigi halde komiser gorusu (veya 6.6.2024 oncesi tarihsel rejimde
       alacaklilar kurulu muvafakati) alinmamasindaki usul sakatligi ayrimi ve mahkeme
       izni bilinmiyorken (`.unknown`) kesin siniflandirma yapilmamasi.
    5. 6098 TBK m. 585 ve m. 586: Asil borcluya konkordato mehli verilmesinin veya
       iflasina karar verilmesinin (muhlet durumu bilinmiyorken dahi) adi kefalette
       tartisma def'ini (m. 585/1-3, 1-4) ve once rehnin paraya cevrilmesi def'ini
       (m. 585/2) dusurmesi; acigi kapama kefaletinde (m. 585/3) salt muhletin yetmeyip
       konkordatonun kesinlesmesinin aranmasi ve sozlesme sartinda asil borclunun fiilen
       takip edilmesi kosulu; muteselsil kefalette m. 586/1 (gecikme+ihtar veya acik
       odeme gucsuzlugu / iflas) ile m. 586/2 (teslime bagli tasinir/alacak rehni ve
       konkordato/iflas/hakim yetersizlik tespiti istisnasi) kosullarinin ayri denetimi.
-/

import TrLaw.Codes.Tatiller2429
import TrLaw.TextReader
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.ConcordatStayDefeasible

open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Reasoning.Verdict

/-- Takvim tarihi gecerliligi: `SimpleDate` 1970-01-01 epok alt siniri ve Miladi takvim denetimi. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1970 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Opsiyonel takvim tarihi gecerliligi: `none` gecerli sayilir, `some d` ise `isValidSimpleDate`
    denetiminden gecmek zorundadir. -/
def isValidOptionalSimpleDate : Option SimpleDate → Bool
  | none   => true
  | some d => isValidSimpleDate d

/-- Miladi tarihlerde leksikografik `<=` karsilastirmasi (yil, ay, gun). -/
def simpleDateLe (d1 d2 : SimpleDate) : Bool :=
  d1.year < d2.year ||
  (d1.year == d2.year && (d1.month < d2.month || (d1.month == d2.month && d1.day ≤ d2.day)))

/-- Miladi tarihlerde leksikografik `<` karsilastirmasi (yil, ay, gun). -/
def simpleDateLt (d1 d2 : SimpleDate) : Bool :=
  d1.year < d2.year ||
  (d1.year == d2.year && (d1.month < d2.month || (d1.month == d2.month && d1.day < d2.day)))

/-- `Verdict` sonucunu uc degerli def'i uygulama alanina cevirir (`.undet` -> `.unknown`). -/
def defenseTriOfVerdict (v : Verdict) : TriBool :=
  match v.status with
  | .viol  => .yes
  | .sat   => .no
  | .undet => .unknown
  | .conf  => .unknown

/-! ### 0. Yururluk rejimi ve 4-okumali parametrik yorum uzayi (`2^2 = 4`) -/

/-- 2004 IIK m. 297/2 (ve m. 295/2 yollamasi) bakimindan AYM E.2024/10, K.2024/97 rejimi.
    Karar tarihi 4.4.2024, Resmi Gazete yayim ve yururluk tarihi 6 Haziran 2024 (6.6.2024)'tur.
    - `postAym2024_10`: 6 Haziran 2024 (6.6.2024) yayim/yururluk tarihi sonrasi 2026 kanonik
      metin; alacaklilar kurulu muvafakati sarti iptal edilmistir, komiser gorusu ve mahkeme
      izni yeterlidir.
    - `preAym2024_10Historical`: 6 Haziran 2024 oncesi tarihsel metin okumasi; mahkeme izni ve
      komiser gorusune ek olarak alacaklilar kurulu muvafakati de aranir. -/
inductive ConcordatRegime where
  | postAym2024_10
  | preAym2024_10Historical
  deriving DecidableEq, Repr

/-- Konkordato muhleti modulunde 2 ortogonal koordinatli (`2^2 = 4`) parametrik okuma. -/
structure ConcordatReading where
  /-- AYM 4.4.2024, E.2024/10, K.2024/97 (RG 6 Haziran 2024) sonrasi guncel rejim mi,
      yoksa 6.6.2024 oncesi tarihsel metin mi? -/
  regime                          : ConcordatRegime
  /-- IIK m. 297/2 kapsaminda isletme acisindan esasliligi sinirda kalan tasinirlarin
      devri/takyidi de mahkeme iznine tabi tutulur mu (`true`: genis koruyucu okuma;
      `false`: dar okuma)? Tartismasiz tasinmaz, devamli tesisat, esasli tasinir, rehin,
      kefalet ve ivazsiz tasarruf tum okumalarda istisnasiz mahkeme iznine tabidir. -/
  strictBorderlineEnterpriseAsset : Bool
  deriving DecidableEq, Repr

/-- 2026 kanonik okuma: AYM E.2024/10, K.2024/97 (RG 6 Haziran 2024) sonrasi rejim + sinirda
    isletme tasinirinda koruyucu mahkeme izni denetimi. -/
def r_canonical2026 : ConcordatReading := ⟨.postAym2024_10, true⟩

/-- 2026 kanonik rejim + sinirda isletme tasinirinda dar okuma. -/
def r_canonical2026NarrowAsset : ConcordatReading := ⟨.postAym2024_10, false⟩

/-- 6 Haziran 2024 oncesi tarihsel metin okumasi (alacaklilar kurulu muvafakati arar). -/
def r_historicalPreAym2024 : ConcordatReading := ⟨.preAym2024_10Historical, true⟩

/-- 6 Haziran 2024 oncesi tarihsel metin + sinirda tasinirda dar okuma. -/
def r_historicalPreAym2024NarrowAsset : ConcordatReading := ⟨.preAym2024_10Historical, false⟩

/-- Tum 4 okumanin deterministik listesi. -/
def allConcordatReadings : List ConcordatReading :=
  [.postAym2024_10, .preAym2024_10Historical].flatMap fun reg =>
    [false, true].map fun strictAsset =>
      ⟨reg, strictAsset⟩

/-- Guncel 2026 hukuku uyarinca yururlukte olan okuma alt kumesi (RG 6.6.2024 sonrasi). -/
def isCurrent2026Reading (r : ConcordatReading) : Bool :=
  r.regime == .postAym2024_10

/-! ### 1. Alt Sistem 1: Muhlet evreleri, esdegerlik ve 7 gunluk alacakli itirazi (`2004 IIK m. 288, m. 289, m. 293`) -/

/-- 2004 IIK m. 287, m. 288, m. 289 ve m. 305-308 uyarinca konkordato evresi. -/
inductive MoratoriumStage where
  /-- Konkordato muhleti yok. -/
  | none
  /-- IIK m. 287 ve m. 288/1: gecici muhlet (kesin muhletin sonuclarini dogurur). -/
  | temporary
  /-- IIK m. 289: kesin muhlet. -/
  | definitive
  /-- IIK m. 305-308: konkordatonun tasdik edilip kesinlesmesi evresi (TBK m. 585/3 ayrimi). -/
  | concordatFinalized
  deriving DecidableEq, Repr

/-- IIK m. 288/1 uyarinca gecici muhlet ile kesin muhlet ayni muhlet korumasi sonucunu dogurur. -/
def MoratoriumStage.isMoratoriumActive : MoratoriumStage → Bool
  | .temporary          => true
  | .definitive         => true
  | .none               => false
  | .concordatFinalized => false

/-- Borcluya bir konkordato muhleti verilmis mi (gecici, kesin veya tasdik edilmis evre)? -/
def MoratoriumStage.hasMoratoriumBeenGranted : MoratoriumStage → Bool
  | .none               => false
  | .temporary          => true
  | .definitive         => true
  | .concordatFinalized => true

/-- 2004 IIK m. 288/2, m. 289 ve m. 293 kapsaminda ilan veya karar turu. -/
inductive AnnouncementKind where
  /-- IIK m. 288/2: gecici muhlet kararinin ilani (7 gunluk kesin alacakli itirazina tabidir). -/
  | temporaryMoratoriumAnnouncementM288_2
  /-- IIK m. 289 ve m. 293: kesin muhlet karari (yeni bir m. 288/2 7 gunluk itirazina tabi
      degildir; m. 293/1 uyarinca kesin muhlet talebinin kabulune karsi kanun yolu kapali,
      m. 293/2 uyarinca yalniz talebin reddine karsi istinaf yolu aciktir). -/
  | definitiveMoratoriumRulingM293
  deriving DecidableEq, Repr

/-- IIK m. 288/2 uyarinca ilandan itibaren 7 gunluk ham sure sonu. -/
def m288RawDeadline (announcementDate : SimpleDate) : SimpleDate :=
  addDays announcementDate 7

/-- IIK m. 288/2 + IIK m. 19 / 2429 tatil uzamasi uyarinca 7 gunluk kesin itiraz suresinin son gunu. -/
def m288EffectiveDeadline (announcementDate : SimpleDate) : SimpleDate :=
  nextBusinessDay (m288RawDeadline announcementDate)

/-- IIK m. 288/2 tekil 7 gunluk kesin sure denetleyicisi:
    - Once her iki tarihin 1970+ Miladi takvim gecerliligi (`isValidSimpleDate`) ve
      leksikografik kronolojik sirasi (`simpleDateLe announcementDate filingDate`) denetlenir;
      gecersiz veya ters sirali tarihler daima `.undet` doner.
    - `simpleDateLe filingDate (nextBusinessDay (addDays announcementDate 7))` ise sure
      korunmustur (`.sat`).
    - Sure asildiginda yalniz 2429 dini bayram takvimi 2020-2035 kapsaminda dogrulanmissa
      (`.verified2020_2035`) hak dusumu `.viol` uretilir; kapsam disinda `.undet` donulur. -/
def evalM288DeadlineBound (announcementDate filingDate : SimpleDate) : Verdict :=
  if !(isValidSimpleDate announcementDate && isValidSimpleDate filingDate) then
    Verdict.mkUndet (.missingFact "iik2004_m288_2_invalid_calendar_date")
  else if !simpleDateLe announcementDate filingDate then
    Verdict.mkUndet (.missingFact "iik2004_m288_2_objection_before_announcement")
  else
    let rawDl := m288RawDeadline announcementDate
    if simpleDateLe filingDate (nextBusinessDay rawDl) then
      Verdict.mkSat
    else if simpleDateLe filingDate (latestReadingBusinessDay rawDl) then
      Verdict.mkHalfDayEveUndet
    else if nextBusinessDayCalendarStatus rawDl == .verified2020_2035 then
      Verdict.mkViol "iik2004_m288_2_seven_day_peremptory_deadline_expired"
    else
      Verdict.mkUndet (.missingFact "iik2004_m288_2_religious_holiday_calendar_out_of_coverage")

/-- IIK m. 288/2 alacakli itirazi degerlendirme girdisi.
    Tum sonuc belirleyici secim ve `TriBool` alanlari `none` / `.unknown` varsayilanlidir;
    bos `{}` kaydi asla `.sat` veya `.viol` uretmez. -/
structure CreditorObjectionInputM288 where
  moratoriumStage              : Option MoratoriumStage := none
  announcementKind             : Option AnnouncementKind := none
  announcementDate             : Option SimpleDate := none
  objectionFilingDate          : Option SimpleDate := none
  /-- Itiraz edenin alacakli sifati tasiyip tasimadigi. -/
  isCreditor                   : TriBool := .unknown
  /-- Itirazin dilekceyle ve delilleriyle birlikte sunulup sunulmadigi (`m. 288/2`). -/
  filedByPetitionWithEvidence  : TriBool := .unknown
  /-- Konkordato muhleti verilmesini gerektiren bir hal bulunmadiginin ileri surulup surulmedigi. -/
  allegesNoGroundForMoratorium : TriBool := .unknown
  deriving DecidableEq, Repr

/-- IIK m. 288/2 itiraz inceleme sonucu. -/
inductive CreditorObjectionDisposition where
  | admissibleForMeritsReview
  | rejectedTimeBarredOrDefective
  | rejectedNoActiveMoratorium
  | governedByM293NotM288_2Objection
  | undeterminedMissingFactsOrCalendar
  deriving DecidableEq, Repr

structure CreditorObjectionResultM288 where
  disposition : CreditorObjectionDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 288/2 alacakli itirazi degerlendiricisi:
    - Sunulan herhangi bir tarih gecersizse (`isValidOptionalSimpleDate = false`) dogrudan
      `.undet` donulur.
    - `announcementKind` veya `moratoriumStage` eksikse `.undet` donulur.
    - Kesin muhlet karari (`definitiveMoratoriumRulingM293`) veya kesin muhlet evresi
      (`.definitive`) yeni bir m. 288/2 7 gunluk itirazina tabi degildir; m. 293/1 uyarinca
      kesin muhlet talebinin kabulune karsi kanun yolu kapali olup m. 293/2 uyarinca yalniz
      talebin reddine karsi istinaf yolu aciktir (`governedByM293NotM288_2Objection`).
    - Gecici muhlet ilani (`temporaryMoratoriumAnnouncementM288_2`) ve gecici muhlet evresinde
      7 gunluk kesin sure, 2429 tatil uzamasi ve 2020-2035 kapsam kilidi uygulanir. -/
def evalCreditorObjectionM288 (inp : CreditorObjectionInputM288) : CreditorObjectionResultM288 :=
  if !(isValidOptionalSimpleDate inp.announcementDate &&
       isValidOptionalSimpleDate inp.objectionFilingDate) then
    { disposition := .undeterminedMissingFactsOrCalendar
      verdict := Verdict.mkUndet (.missingFact "iik2004_m288_2_invalid_calendar_date") }
  else
    match inp.announcementKind, inp.moratoriumStage with
    | none, _ =>
        { disposition := .undeterminedMissingFactsOrCalendar
          verdict := Verdict.mkUndet (.missingFact "iik2004_m288_2_announcement_kind_unknown") }
    | _, none =>
        { disposition := .undeterminedMissingFactsOrCalendar
          verdict := Verdict.mkUndet (.missingFact "iik2004_m288_2_moratorium_stage_unknown") }
    | some _, some .none =>
        { disposition := .rejectedNoActiveMoratorium
          verdict := Verdict.mkViol "iik2004_m288_2_no_active_moratorium_to_object" }
    | some _, some .concordatFinalized =>
        { disposition := .rejectedNoActiveMoratorium
          verdict := Verdict.mkViol "iik2004_m288_2_no_active_moratorium_to_object" }
    | some .definitiveMoratoriumRulingM293, some .temporary =>
        { disposition := .governedByM293NotM288_2Objection
          verdict := Verdict.mkViol "iik2004_m293_definitive_moratorium_not_subject_to_m288_2_seven_day_objection" }
    | some .definitiveMoratoriumRulingM293, some .definitive =>
        { disposition := .governedByM293NotM288_2Objection
          verdict := Verdict.mkViol "iik2004_m293_definitive_moratorium_not_subject_to_m288_2_seven_day_objection" }
    | some .temporaryMoratoriumAnnouncementM288_2, some .definitive =>
        { disposition := .governedByM293NotM288_2Objection
          verdict := Verdict.mkViol "iik2004_m293_definitive_moratorium_stage_governed_by_m293" }
    | some .temporaryMoratoriumAnnouncementM288_2, some .temporary =>
        match inp.announcementDate, inp.objectionFilingDate with
        | some annDate, some filDate =>
            if !simpleDateLe annDate filDate then
              { disposition := .undeterminedMissingFactsOrCalendar
                verdict := Verdict.mkUndet (.missingFact "iik2004_m288_2_objection_before_announcement") }
            else
              let vDeadline := evalM288DeadlineBound annDate filDate
              let vCreditor := triToGroundVerdict
                "iik2004_m288_2_creditor_status_unknown"
                "iik2004_m288_2_objector_not_creditor"
                inp.isCreditor
              let vEvidence := triToGroundVerdict
                "iik2004_m288_2_petition_evidence_unknown"
                "iik2004_m288_2_missing_petition_or_evidence"
                inp.filedByPetitionWithEvidence
              let vGround := triToGroundVerdict
                "iik2004_m288_2_alleged_ground_unknown"
                "iik2004_m288_2_no_moratorium_absence_allegation"
                inp.allegesNoGroundForMoratorium
              let v := Verdict.andAll [vDeadline, vCreditor, vEvidence, vGround]
              let disp : CreditorObjectionDisposition :=
                match v.status with
                | .sat   => .admissibleForMeritsReview
                | .viol  => .rejectedTimeBarredOrDefective
                | .undet => .undeterminedMissingFactsOrCalendar
                | .conf  => .undeterminedMissingFactsOrCalendar
              { disposition := disp, verdict := v }
        | _, _ =>
            { disposition := .undeterminedMissingFactsOrCalendar
              verdict := Verdict.mkUndet (.missingFact "iik2004_m288_2_missing_announcement_or_filing_date") }

/-! ### 2. Alt Sistem 2: Genel takip yasagi, istisnalar (`m. 294/2`, `m. 308/c`), faiz durmasi ve mustakbel alacak devri (`2004 IIK m. 294`, `m. 308/c`) -/

/-- 2004 IIK m. 206, m. 294 ve m. 295 bakimindan alacak sinifi. -/
inductive ClaimCategory where
  /-- Adi (teminatsiz ve birinci sira imtiyazli olmayan) alacak. -/
  | ordinaryUnsecured
  /-- 6183 sayili Kanun kapsamindaki kamu alacagi (`m. 294/1` acikca yasak kapsamina alir). -/
  | publicReceivable6183
  /-- IIK m. 206'nin birinci sirasindaki imtiyazli alacak (isci alacagi, nafaka vb., `m. 294/2`). -/
  | firstRankPrivilegedM206
  /-- Rehinle temin edilmis alacak (`m. 295` ozel rejimine tabidir; genel haciz yolunu acmaz). -/
  | pledgedSecured
  deriving DecidableEq, Repr

/-- IIK m. 294/1-2 ve m. 308/c kapsaminda borcluya karsi yoneltilen icra/tedbir islemi. -/
inductive GeneralEnforcementAction where
  /-- Haciz yoluyla yeni icra takibi baslatilmasi. -/
  | newSeizureTracking
  /-- Haciz yoluyla mevcut takibe devam edilmesi. -/
  | continueSeizureTracking
  /-- Iflas yolu disinda diger yeni icra takibi baslatilmasi (`m. 308/c/son` icra takibi kapsaminda). -/
  | newExecutionTrackingExceptBankruptcy
  /-- Iflas yoluyla yeni takip baslatilmasi (`m. 294/1` ve `m. 308/c/son` kapsaminda yasak;
      `m. 308/c/son` yalniz "icra takibi" istisnasi ongorur). -/
  | newBankruptcyTracking
  /-- 6183 sayili Kanuna gore yeni kamu alacagi takibi baslatilmasi. -/
  | newPublic6183Tracking
  /-- Mevcut genel/6183 takibin surdurulmesi. -/
  | continueExistingGeneralTracking
  /-- Ihtiyati tedbir veya ihtiyati haciz kararinin uygulanmasi. -/
  | enforceInterimInjunctionOrProvisionalAttachment
  deriving DecidableEq, Repr

/-- Eylem haciz yoluyla takip kapsaminda mi (`m. 294/2`)? -/
def GeneralEnforcementAction.isSeizureTracking : GeneralEnforcementAction → Bool
  | .newSeizureTracking      => true
  | .continueSeizureTracking => true
  | _                        => false

/-- Eylem iflas takibi, 6183 veya tedbir disinda genel icra takibi niteliginde mi (`m. 308/c/son`)? -/
def GeneralEnforcementAction.isGeneralExecutionTracking : GeneralEnforcementAction → Bool
  | .newSeizureTracking                   => true
  | .continueSeizureTracking              => true
  | .newExecutionTrackingExceptBankruptcy => true
  | .continueExistingGeneralTracking      => true
  | _                                     => false

/-- IIK m. 294/1-2 ve m. 308/c (7327/7) genel takip yasagi degerlendirme girdisi.
    Tum sonuc belirleyici alanlar `none` / `.unknown` varsayilanlidir; bos `{}` kaydi `.undet` doner. -/
structure GeneralEnforcementInputM294 where
  moratoriumStage                                            : Option MoratoriumStage := none
  claimCategory                                              : Option ClaimCategory := none
  action                                                     : Option GeneralEnforcementAction := none
  /-- Alacagin IIK m. 206'nin birinci sirasindaki imtiyazli alacak niteligi dogrulandi mi (`m. 294/2`)? -/
  firstRankPrivilegedVerified                                : TriBool := .unknown
  /-- IIK m. 308/c/son c. 1 (`7327/7`): Borc gecici muhlet kararindan sonra komiserin izniyle
      akdedilmis bir borc mu? -/
  contractedPostTempMoratoriumWithCommissionerApproval       : TriBool := .unknown
  /-- IIK m. 308/c/son c. 2 (`7327/7`): Surekli borc iliskilerinde komiserin izniyle borclu
      tarafindan kabul edilen karsi edim mi? -/
  continuingContractCounterPerformanceApprovedByCommissioner : TriBool := .unknown
  /-- IIK m. 308/c/son (`7327/7`): Gecici muhlet sonrasi komiser izniyle akdedilen borcta veya
      komiser izniyle kabul edilen surekli borc iliskisi karsi ediminde borclu temerrude dustu mu? -/
  debtorInDefaultOnPostMoratoriumDebt                        : TriBool := .unknown
  deriving DecidableEq, Repr

/-- IIK m. 294/1-2 ve m. 308/c degerlendirme sonucu (`RuleApplicability` ile bozulabilirlik izini tasir). -/
structure GeneralEnforcementResultM294 where
  stayApplicability : RuleApplicability
  verdict           : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 294/1 genel takip yasagi, m. 294/2 Bozucu #1 (IIK m. 206'nin birinci sirasindaki
    imtiyazli alacaklar icin haciz yoluyla takip) ve m. 308/c/son (`7327/7`) Bozucu #3 (gecici
    muhlet sonrasi komiser izniyle akdedilmis borclar ile surekli borc iliskilerinde komiserin
    izniyle borclu tarafindan kabul edilen karsi edimlerin temerrut halinde icra takibine konu
    edilebilmesi) degerlendiricisi.
    - Zorunlu alanlardan (`moratoriumStage`, `claimCategory`, `action`) biri `none` ise `.undet` doner.
    - Gecici ve kesin muhlet `m. 288/1` uyarinca birebir ayni sonucu uretir.
    - 6183 kamu alacaklari, ihtiyati tedbir/ihtiyati haciz uygulamasi, iflas yoluyla takip
      (`newBankruptcyTracking`) ve muhlet oncesi adi alacaklar yasaktir (`.viol`).
    - Bozucu #1 (`m. 294/2`): dogrulanmis `firstRankPrivilegedM206` alacaklari icin haciz yoluyla
      takip yasagi bozar (`.sat`).
    - Bozucu #3 (`m. 308/c/son`, `7327/7`): gecici muhlet kararindan sonra komiser izniyle
      akdedilen adi borclarda veya surekli borc iliskilerinde komiserin izniyle borclu tarafindan
      kabul edilen karsi edimlerde temerrut halinde muhlet sirasinda da genel icra takibi
      (`isGeneralExecutionTracking = true`; iflas takibi haric) yapilabilir (`.sat`). -/
def evalGeneralEnforcementM294 (inp : GeneralEnforcementInputM294) : GeneralEnforcementResultM294 :=
  match inp.moratoriumStage, inp.claimCategory, inp.action with
  | none, _, _ =>
      let item := UncertaintyItem.missingFact "iik2004_m294_1_moratorium_stage_unknown"
      { stayApplicability := .undetermined item []
        verdict := Verdict.mkUndet item }
  | _, none, _ =>
      let item := UncertaintyItem.missingFact "iik2004_m294_1_claim_category_unknown"
      { stayApplicability := .undetermined item []
        verdict := Verdict.mkUndet item }
  | _, _, none =>
      let item := UncertaintyItem.missingFact "iik2004_m294_1_enforcement_action_unknown"
      { stayApplicability := .undetermined item []
        verdict := Verdict.mkUndet item }
  | some stage, some cat, some act =>
      if !stage.isMoratoriumActive then
        { stayApplicability := .inapplicablePrereq "iik2004_m294_1_no_active_moratorium"
          verdict := Verdict.mkSat }
      else
        match act with
        | .enforceInterimInjunctionOrProvisionalAttachment =>
            { stayApplicability := .applicable
              verdict := Verdict.mkViol "iik2004_m294_1_interim_injunction_or_attachment_prohibited" }
        | .newPublic6183Tracking =>
            { stayApplicability := .applicable
              verdict := Verdict.mkViol "iik2004_m294_1_6183_public_tracking_prohibited" }
        | .newBankruptcyTracking =>
            { stayApplicability := .applicable
              verdict := Verdict.mkViol "iik2004_m294_1_and_m308_c_bankruptcy_tracking_prohibited" }
        | _ =>
            match cat with
            | .ordinaryUnsecured =>
                if inp.contractedPostTempMoratoriumWithCommissionerApproval == .yes ||
                   inp.continuingContractCounterPerformanceApprovedByCommissioner == .yes then
                  match inp.debtorInDefaultOnPostMoratoriumDebt with
                  | .yes =>
                      let defeaterName :=
                        if inp.contractedPostTempMoratoriumWithCommissionerApproval == .yes then
                          "iik2004_m308_c_7327_7_post_moratorium_commissioner_approved_debt_defeater"
                        else
                          "iik2004_m308_c_7327_7_continuing_contract_counter_performance_defeater"
                      { stayApplicability :=
                          applyDefeasible .applicable .applicable defeaterName
                        verdict := Verdict.mkSat }
                  | .no =>
                      { stayApplicability := .applicable
                        verdict := Verdict.mkViol "iik2004_m308_c_post_moratorium_debt_not_in_default_stay_applies" }
                  | .unknown =>
                      let item := UncertaintyItem.missingFact "iik2004_m308_c_post_moratorium_debt_default_status_unknown"
                      { stayApplicability := applyDefeasible .applicable (.undetermined item []) ""
                        verdict := Verdict.mkUndet item }
                else if inp.contractedPostTempMoratoriumWithCommissionerApproval == .no &&
                        inp.continuingContractCounterPerformanceApprovedByCommissioner == .no then
                  { stayApplicability := .applicable
                    verdict := Verdict.mkViol "iik2004_m294_1_general_enforcement_stay_prohibits" }
                else
                  let item :=
                    if inp.contractedPostTempMoratoriumWithCommissionerApproval == .unknown then
                      UncertaintyItem.missingFact "iik2004_m308_c_post_moratorium_commissioner_approval_unknown"
                    else
                      UncertaintyItem.missingFact "iik2004_m308_c_continuing_contract_counter_performance_unknown"
                  { stayApplicability := applyDefeasible .applicable (.undetermined item []) ""
                    verdict := Verdict.mkUndet item }
            | .publicReceivable6183 =>
                { stayApplicability := .applicable
                  verdict := Verdict.mkViol "iik2004_m294_1_6183_public_tracking_prohibited" }
            | .pledgedSecured =>
                { stayApplicability := .applicable
                  verdict := Verdict.mkViol "iik2004_m294_1_pledged_claim_must_use_m295_foreclosure_only" }
            | .firstRankPrivilegedM206 =>
                if !act.isSeizureTracking then
                  { stayApplicability := .applicable
                    verdict := Verdict.mkViol "iik2004_m294_2_only_seizure_tracking_permitted_for_m206_first_rank" }
                else
                  match inp.firstRankPrivilegedVerified with
                  | .yes =>
                      { stayApplicability :=
                          applyDefeasible .applicable .applicable
                            "iik2004_m294_2_first_rank_privileged_seizure_defeater"
                        verdict := Verdict.mkSat }
                  | .no =>
                      { stayApplicability := .applicable
                        verdict := Verdict.mkViol "iik2004_m294_2_claim_not_verified_m206_first_rank_stay_applies" }
                  | .unknown =>
                      let item := UncertaintyItem.missingFact "iik2004_m294_2_first_rank_status_unknown"
                      { stayApplicability := applyDefeasible .applicable (.undetermined item []) ""
                        verdict := Verdict.mkUndet item }

/-- IIK m. 294/1 son cumle: bir takip muamelesi ile kesilebilen zamanasimi ve hak dusurucu
    surelerin muhlet boyunca islememesi girdisi. -/
structure LimitationPeriodInputM294_1 where
  moratoriumStage            : Option MoratoriumStage := none
  /-- Sure bir takip muamelesi ile kesilebilir nitelikte mi (`m. 294/1`)? -/
  interruptibleByTrackingAct : TriBool := .unknown
  deriving DecidableEq, Repr

inductive LimitationPeriodOutcomeM294_1 where
  | suspendedDuringMoratorium
  | continuesRunning
  | undetermined
  deriving DecidableEq, Repr

structure LimitationPeriodResultM294_1 where
  outcome : LimitationPeriodOutcomeM294_1
  /-- Sure durdugu halde surenin isledigi iddiasina karsi uyum hukmu:
      `suspendedDuringMoratorium` durumunda surenin islemedigi saptanir (`.sat`),
      `continuesRunning` durumunda m. 294/1 durdurma savunmasi ileri surulemez (`.viol`). -/
  verdict : Verdict
  deriving DecidableEq

/-- IIK m. 294/1 zamanasimi ve hak dusurucu sure durmasi degerlendiricisi. -/
def evalLimitationSuspensionM294_1 (inp : LimitationPeriodInputM294_1) : LimitationPeriodResultM294_1 :=
  match inp.moratoriumStage with
  | none =>
      { outcome := .undetermined
        verdict := Verdict.mkUndet (.missingFact "iik2004_m294_1_moratorium_stage_unknown") }
  | some stage =>
      if !stage.isMoratoriumActive then
        { outcome := .continuesRunning
          verdict := Verdict.mkViol "iik2004_m294_1_no_active_moratorium_period_runs" }
      else
        match inp.interruptibleByTrackingAct with
        | .yes =>
            { outcome := .suspendedDuringMoratorium
              verdict := Verdict.mkSat }
        | .no =>
            { outcome := .continuesRunning
              verdict := Verdict.mkViol "iik2004_m294_1_period_not_interruptible_by_tracking_act" }
        | .unknown =>
            { outcome := .undetermined
              verdict := Verdict.mkUndet (.missingFact "iik2004_m294_1_interruptibility_unknown") }

/-- IIK m. 294/3 faiz durmasi girdisi:
    Tasdik edilen konkordato projesi aksine hukum icermedigi takdirde **kesin muhlet**
    tarihinden itibaren rehinle temin edilmemis her turlu alacaga faiz islemesi durur. -/
structure InterestAccrualInputM294_3 where
  moratoriumStage                 : Option MoratoriumStage := none
  /-- Alacak rehinle temin edilmis mi (`.yes`: rehinli; `.no`: teminatsiz)? -/
  isPledgedSecured                : TriBool := .unknown
  /-- Tasdik edilen konkordato projesi faiz islemeye devam edecegine dair aksine hukum
      iceriyor mu (`m. 294/3`)? -/
  approvedConcordatAllowsInterest : TriBool := .unknown
  /-- Kesin muhlet tarihi (`m. 294/3` baslangic noktasi; sunuldugunda tum dallarda dogrulanir). -/
  definitiveMoratoriumDate        : Option SimpleDate := none
  /-- Faiz talep edilen/isletilmek istenen donem tarihi (sunuldugunda tum dallarda dogrulanir). -/
  accrualDate                     : Option SimpleDate := none
  deriving DecidableEq, Repr

inductive InterestAccrualOutcomeM294_3 where
  | accruesSecuredCarveOut
  | accruesNoMoratorium
  | accruesPendingDefinitiveMoratorium
  | accruesPreDefinitiveDate
  | accruesByApprovedProject
  | interestStopped
  | undetermined
  deriving DecidableEq, Repr

structure InterestAccrualResultM294_3 where
  outcome : InterestAccrualOutcomeM294_3
  /-- Faiz isletme talebinin `m. 294/3` karsisindaki hukmu (`.sat`: faiz isleyebilir;
      `.viol`: faiz durmustur; `.undet`: eksik olgu veya gecersiz tarih). -/
  verdict : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 294/3 faiz durmasi degerlendiricisi:
    - En basta, rehinli/teminatsiz ayrimindan ONCE sunulan tum tarihler (`some d`)
      `isValidOptionalSimpleDate` ile dogrulanir; gecersiz tarih (orn. `2026-02-29`) hicbir
      dalda `.sat` uretemez.
    - `moratoriumStage = none` ise `.undet` donulur.
    - Rehinli alacaklarda (`isPledgedSecured = .yes`) m. 294/3 faiz durdurmaz (`.sat`).
    - Teminatsiz alacaklarda gecici muhlet ile kesin muhlet ayrilir; m. 294/3 faiz durmasini
      kesin muhlet tarihinden baslatir.
    - Kesin muhlet tarihinde veya sonrasinda tasdikli proje aksine hukum icermiyorsa faiz durur
      (`.viol`); tasdikli proje izin veriyorsa bozucu devreye girer (`.sat`). -/
def evalInterestAccrualM294_3 (inp : InterestAccrualInputM294_3) : InterestAccrualResultM294_3 :=
  if !(isValidOptionalSimpleDate inp.definitiveMoratoriumDate &&
       isValidOptionalSimpleDate inp.accrualDate) then
    { outcome := .undetermined
      verdict := Verdict.mkUndet (.missingFact "iik2004_m294_3_invalid_calendar_date") }
  else
    match inp.moratoriumStage with
    | none =>
        { outcome := .undetermined
          verdict := Verdict.mkUndet (.missingFact "iik2004_m294_3_moratorium_stage_unknown") }
    | some stage =>
        match inp.isPledgedSecured with
        | .yes =>
            { outcome := .accruesSecuredCarveOut
              verdict := Verdict.mkSat }
        | .unknown =>
            { outcome := .undetermined
              verdict := Verdict.mkUndet (.missingFact "iik2004_m294_3_pledge_security_status_unknown") }
        | .no =>
            match stage with
            | .none =>
                { outcome := .accruesNoMoratorium
                  verdict := Verdict.mkSat }
            | .temporary =>
                { outcome := .accruesPendingDefinitiveMoratorium
                  verdict := Verdict.mkSat }
            | .definitive | .concordatFinalized =>
                match inp.definitiveMoratoriumDate, inp.accrualDate with
                | some defDate, some accDate =>
                    if !simpleDateLe defDate accDate then
                      { outcome := .accruesPreDefinitiveDate
                        verdict := Verdict.mkSat }
                    else
                      match inp.approvedConcordatAllowsInterest with
                      | .yes =>
                          { outcome := .accruesByApprovedProject
                            verdict := Verdict.mkSat }
                      | .no =>
                          { outcome := .interestStopped
                            verdict := Verdict.mkViol "iik2004_m294_3_unsecured_interest_stopped_from_definitive_moratorium" }
                      | .unknown =>
                          { outcome := .undetermined
                            verdict := Verdict.mkUndet (.missingFact "iik2004_m294_3_project_interest_clause_unknown") }
                | _, _ =>
                    { outcome := .undetermined
                      verdict := Verdict.mkUndet (.missingFact "iik2004_m294_3_missing_definitive_or_accrual_date") }

/-- Ayni takvim gununde dogan mustakbel alacagin muhlet kararina gore saat/an sirasi
    (`2004 IIK m. 294/6`). -/
inductive SameDayOrder where
  /-- Alacak ayni gun muhlet kararinin verilmesinden once dogmustur. -/
  | beforeMoratoriumOrder
  /-- Alacak ayni gun muhlet kararinin verilmesinden sonra dogmustur. -/
  | afterMoratoriumOrder
  /-- Ayni gun icindeki saat/an sirasi bilinmemektedir (varsayilan). -/
  | unknown
  deriving DecidableEq, Repr

/-- IIK m. 294/6 mustakbel alacagin devri degerlendirme girdisi.
    Konkordato muhletinin verilmesinden once mustakbel bir alacagin devri sozlesmesi
    yapilmis ve devredilen alacak muhletin verilmesinden sonra dogmus ise devir hukumsuzdur;
    bu hukumsuzluk konkordatonun sonradan tasdik edilip kesinlesmesiyle ortadan kalkmaz. -/
structure FutureReceivableAssignmentInputM294_6 where
  moratoriumStage              : Option MoratoriumStage := none
  moratoriumGrantDate          : Option SimpleDate := none
  assignmentContractDate       : Option SimpleDate := none
  receivableAriseDate          : Option SimpleDate := none
  /-- Devir sozlesmesinin konusu dogmamis/mustakbel bir alacak mi (`m. 294/6`)? -/
  isFutureReceivableAssignment : TriBool := .unknown
  /-- `receivableAriseDate == moratoriumGrantDate` ayni takvim gununde alacagin muhlet
      kararindan once mi yoksa sonra mi dogdugu (varsayilan `.unknown`). -/
  sameDayOrder                 : SameDayOrder := .unknown
  deriving DecidableEq, Repr

inductive AssignmentValidityM294_6 where
  | voidUnderM294_6
  | validAroseBeforeMoratorium
  | validNotFutureReceivable
  | outsideMoratoriumNoGrant
  | postMoratoriumContractRequiresM297Review
  | undetermined
  deriving DecidableEq, Repr

structure FutureReceivableAssignmentResultM294_6 where
  validity : AssignmentValidityM294_6
  verdict  : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 294/6 mustakbel alacak devri degerlendiricisi:
    - Sunulan tum takvim tarihleri en basta `isValidOptionalSimpleDate` ile dogrulanir.
    - Muhlet verilmis herhangi bir evrede (`temporary`, `definitive` veya `concordatFinalized`),
      sozlesme muhletten ONCE (`assignmentContractDate < moratoriumGrantDate`) yapilmis ve
      alacak muhletin verilmesinden SONRA (`moratoriumGrantDate < receivableAriseDate`) dogmussa
      devir hukumsuzdur (`.viol`); alacak muhletten ONCE (`receivableAriseDate < moratoriumGrantDate`)
      dogmussa devir gecerlidir (`.sat`).
    - Ayni takvim gunu (`receivableAriseDate == moratoriumGrantDate`) durumunda `sameDayOrder`
      dikkate alinir: `.beforeMoratoriumOrder` -> `.sat`, `.afterMoratoriumOrder` -> `.viol`,
      `.unknown` -> `.undet`. Konkordatonun kesinlesmesi hukumsuz devri canlandirmaz. -/
def evalFutureReceivableAssignmentM294_6 (inp : FutureReceivableAssignmentInputM294_6) :
    FutureReceivableAssignmentResultM294_6 :=
  if !(isValidOptionalSimpleDate inp.moratoriumGrantDate &&
       isValidOptionalSimpleDate inp.assignmentContractDate &&
       isValidOptionalSimpleDate inp.receivableAriseDate) then
    { validity := .undetermined
      verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_invalid_calendar_date") }
  else
    match inp.moratoriumStage with
    | none =>
        { validity := .undetermined
          verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_moratorium_stage_unknown") }
    | some .none =>
        { validity := .outsideMoratoriumNoGrant
          verdict := Verdict.mkSat }
    | some .temporary | some .definitive | some .concordatFinalized =>
        match inp.isFutureReceivableAssignment with
        | .unknown =>
            { validity := .undetermined
              verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_future_assignment_nature_unknown") }
        | .no =>
            { validity := .validNotFutureReceivable
              verdict := Verdict.mkSat }
        | .yes =>
            match inp.moratoriumGrantDate, inp.assignmentContractDate, inp.receivableAriseDate with
            | some morDate, some assignDate, some ariseDate =>
                if !simpleDateLe assignDate ariseDate then
                  { validity := .undetermined
                    verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_inconsistent_assignment_chronology") }
                else if !simpleDateLt assignDate morDate then
                  { validity := .postMoratoriumContractRequiresM297Review
                    verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_post_moratorium_assignment_requires_m297_review") }
                else if simpleDateLt morDate ariseDate then
                  { validity := .voidUnderM294_6
                    verdict := Verdict.mkViol "iik2004_m294_6_future_receivable_assignment_void" }
                else if simpleDateLt ariseDate morDate then
                  { validity := .validAroseBeforeMoratorium
                    verdict := Verdict.mkSat }
                else
                  match inp.sameDayOrder with
                  | .afterMoratoriumOrder =>
                      { validity := .voidUnderM294_6
                        verdict := Verdict.mkViol "iik2004_m294_6_future_receivable_assignment_void_same_day_after_order" }
                  | .beforeMoratoriumOrder =>
                      { validity := .validAroseBeforeMoratorium
                        verdict := Verdict.mkSat }
                  | .unknown =>
                      { validity := .undetermined
                        verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_same_day_order_unknown") }
            | _, _, _ =>
                { validity := .undetermined
                  verdict := Verdict.mkUndet (.missingFact "iik2004_m294_6_missing_required_dates") }

/-! ### 3. Alt Sistem 3: Rehinle temin edilmis alacaklar, muhafaza/satis yasagi ve 7327/3 satis izni (`2004 IIK m. 295`) -/

/-- 2004 IIK m. 295 kapsaminda rehinli alacaklinin giristigi islem turu. -/
inductive PledgedClaimActionM295 where
  /-- Rehnin paraya cevrilmesi yoluyla takip baslatilmasi (`m. 295/1` Bozucu #2: serbest). -/
  | initiatePledgeForeclosureTracking
  /-- Baslamis rehnin paraya cevrilmesi yoluyla takibe devam edilmesi (`m. 295/1` Bozucu #2: serbest). -/
  | continuePledgeForeclosureTracking
  /-- Rehinli mal uzerinde muhafaza tedbiri alinmasi (`m. 295/1`: kesinlikle yasak). -/
  | takeCustodyMeasure
  /-- Rehinli malin satisi (`m. 295/1` yasak; `m. 295/2` 7327/3 alt-bozucusuna tabi). -/
  | sellPledgedAsset
  deriving DecidableEq, Repr

/-- 2004 IIK m. 295 (7327/3 degisikligi dahil) degerlendirme girdisi.
    Tum sonuc belirleyici secim ve `TriBool` alanlari `none` / `.unknown` varsayilanlidir. -/
structure PledgedClaimInputM295 where
  moratoriumStage               : Option MoratoriumStage := none
  action                        : Option PledgedClaimActionM295 := none
  /-- Alacagin gecerli bir rehinle temin edilmis olmasi (`m. 295/1`). -/
  isValidPledgedClaim           : TriBool := .unknown
  /-- m. 295/2 (a): rehinli malin konkordato projesine gore isletme tarafindan kullanilmasinin
      ongorulmemesi. -/
  notForeseenForEnterpriseUse   : TriBool := .unknown
  /-- m. 295/2 (b): rehinli malin kiymetinin dusecek olmasi. -/
  assetDepreciatingInValue      : TriBool := .unknown
  /-- m. 295/2 (c): rehinli malin muhafazasinin masrafli olacak olmasi. -/
  assetCostlyToPreserve         : TriBool := .unknown
  /-- m. 295/2 -> m. 297/2 usulu: mahkeme izni oncesi komiserin gorusu alindi mi? -/
  commissionerOpinionObtained   : TriBool := .unknown
  /-- m. 295/2 -> m. 297/2 usulu: mahkeme satisa izin verdi mi? -/
  courtPermissionGranted        : TriBool := .unknown
  /-- Yalniz AYM E.2024/10, K.2024/97 (RG 6 Haziran 2024) oncesi tarihsel rejim
      (`preAym2024_10Historical`) icin alacaklilar kurulu muvafakati; 2026 kanonik rejimde
      (`postAym2024_10`) aranmaz. -/
  creditorsBoardConsentObtained : TriBool := .unknown
  deriving DecidableEq, Repr

inductive PledgedClaimDispositionM295 where
  | outsideMoratorium
  | foreclosureTrackingPermittedM295_1
  | custodyProhibitedM295_1
  | salePermittedM295_2
  | saleProhibitedM295_1
  | notPledgedClaimStayApplies
  | undetermined
  deriving DecidableEq, Repr

structure PledgedClaimResultM295 where
  disposition : PledgedClaimDispositionM295
  verdict     : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 295 (7327/3 dahil) rehinli alacak islem degerlendiricisi:
    - `moratoriumStage` veya `action` `none` ise `.undet` donulur.
    - `m. 295/1` (Bozucu #2): Rehnin paraya cevrilmesi yoluyla takip baslatilabilir veya
      surdurulebilir (`.sat`), ANCAK muhafaza tedbiri (`.viol`) ve satis (`.viol`) yasaktir.
    - `m. 295/2` (Alt-bozucu): Rehinli malin satisina ancak (a) isletme kullanimi ongorulmemesi
      VEYA (b) kiymet dusumu VEYA (c) muhafazanin masrafli olmasi kosullarindan en az biri
      saglanirsa VE `m. 297/2` usulune uygun olarak komiser gorusu + mahkeme izni (ve 6.6.2024
      oncesi tarihsel rejimde alacaklilar kurulu muvafakati) alinirsa izin verilir (`.sat`). -/
def evalPledgedClaimM295 (r : ConcordatReading) (inp : PledgedClaimInputM295) :
    PledgedClaimResultM295 :=
  match inp.moratoriumStage, inp.action with
  | none, _ =>
      { disposition := .undetermined
        verdict := Verdict.mkUndet (.missingFact "iik2004_m295_moratorium_stage_unknown") }
  | _, none =>
      { disposition := .undetermined
        verdict := Verdict.mkUndet (.missingFact "iik2004_m295_action_unknown") }
  | some stage, some act =>
      if !stage.isMoratoriumActive then
        { disposition := .outsideMoratorium
          verdict := Verdict.mkSat }
      else
        match inp.isValidPledgedClaim with
        | .no =>
            { disposition := .notPledgedClaimStayApplies
              verdict := Verdict.mkViol "iik2004_m295_1_not_a_pledged_claim_general_stay_applies" }
        | .unknown =>
            { disposition := .undetermined
              verdict := Verdict.mkUndet (.missingFact "iik2004_m295_1_pledged_claim_status_unknown") }
        | .yes =>
            match act with
            | .initiatePledgeForeclosureTracking | .continuePledgeForeclosureTracking =>
                { disposition := .foreclosureTrackingPermittedM295_1
                  verdict := Verdict.mkSat }
            | .takeCustodyMeasure =>
                { disposition := .custodyProhibitedM295_1
                  verdict := Verdict.mkViol "iik2004_m295_1_custody_measure_prohibited" }
            | .sellPledgedAsset =>
                let vGrounds :=
                  Verdict.orAll "iik2004_m295_2_no_substantive_sale_ground" [
                    triToGroundVerdict
                      "iik2004_m295_2_a_enterprise_use_unknown"
                      "iik2004_m295_2_a_foreseen_for_enterprise_use"
                      inp.notForeseenForEnterpriseUse,
                    triToGroundVerdict
                      "iik2004_m295_2_b_depreciation_unknown"
                      "iik2004_m295_2_b_not_depreciating"
                      inp.assetDepreciatingInValue,
                    triToGroundVerdict
                      "iik2004_m295_2_c_preservation_cost_unknown"
                      "iik2004_m295_2_c_not_costly_to_preserve"
                      inp.assetCostlyToPreserve
                  ]
                let vComm := triToGroundVerdict
                  "iik2004_m295_2_commissioner_opinion_unknown"
                  "iik2004_m295_2_missing_commissioner_opinion"
                  inp.commissionerOpinionObtained
                let vCourt := triToGroundVerdict
                  "iik2004_m295_2_court_permission_unknown"
                  "iik2004_m295_1_sale_prohibited_without_court_permission"
                  inp.courtPermissionGranted
                let vProc :=
                  match r.regime with
                  | .postAym2024_10 =>
                      Verdict.and vComm vCourt
                  | .preAym2024_10Historical =>
                      let vBoard := triToGroundVerdict
                        "iik2004_m295_2_pre_aym2024_board_consent_unknown"
                        "iik2004_m295_2_pre_aym2024_missing_creditors_board_consent"
                        inp.creditorsBoardConsentObtained
                      Verdict.andAll [vComm, vCourt, vBoard]
                let v := Verdict.and vGrounds vProc
                let disp : PledgedClaimDispositionM295 :=
                  match v.status with
                  | .sat   => .salePermittedM295_2
                  | .viol  => .saleProhibitedM295_1
                  | .undet => .undetermined
                  | .conf  => .undetermined
                { disposition := disp, verdict := v }

/-! ### 4. Alt Sistem 4: Borclunun yasakli islemleri ve AYM `E.2024/10, K.2024/97` (karar `4.4.2024`, RG `6 Haziran 2024`) iptali (`2004 IIK m. 297`) -/

/-- 2004 IIK m. 297 kapsaminda borclunun muhlet suresince giristigi tasarruf/borclanma islemi. -/
inductive DebtorTransactionKindM297 where
  /-- m. 297/2: rehin tesis etme. -/
  | grantPledge
  /-- m. 297/2: kefil olma. -/
  | actAsSurety
  /-- m. 297/2: ivazsiz tasarrufta bulunma. -/
  | gratuitousTransfer
  /-- m. 297/2: tasinmazin kismen dahi olsa devri veya takyidi. -/
  | immovableTransferOrEncumbrance
  /-- m. 297/2: isletmenin devamli tesisati veya esasli tasinirinin devri/takyidi. -/
  | essentialEnterpriseMovableOrFixture
  /-- Isletme acisindan esasliligi sinirda kalan tasinir devri (yorum koordinatina tabi). -/
  | borderlineEnterpriseMovable
  /-- m. 297/1: komiser nezaretinde olagan ticari faaliyet islemi. -/
  | ordinaryCourseBusiness
  deriving DecidableEq, Repr

/-- IIK m. 297/2 kapsaminda tum okumalarda istisnasiz mahkeme izni gerektiren cekirdek islemler. -/
def DebtorTransactionKindM297.isCoreRestrictedM297_2 : DebtorTransactionKindM297 → Bool
  | .grantPledge                         => true
  | .actAsSurety                         => true
  | .gratuitousTransfer                  => true
  | .immovableTransferOrEncumbrance      => true
  | .essentialEnterpriseMovableOrFixture => true
  | .borderlineEnterpriseMovable         => false
  | .ordinaryCourseBusiness              => false

/-- Verili okuma altinda islemin `m. 297/2` mahkeme izni rejimine tabi olup olmadigi. -/
def DebtorTransactionKindM297.requiresCourtPermission (r : ConcordatReading)
    (k : DebtorTransactionKindM297) : Bool :=
  match k with
  | .borderlineEnterpriseMovable => r.strictBorderlineEnterpriseAsset
  | .ordinaryCourseBusiness      => false
  | _                            => true

/-- 2004 IIK m. 297 islem degerlendirme girdisi.
    Tum sonuc belirleyici secim ve `TriBool` alanlari `none` / `.unknown` varsayilanlidir. -/
structure DebtorTransactionInputM297 where
  moratoriumStage               : Option MoratoriumStage := none
  txKind                        : Option DebtorTransactionKindM297 := none
  /-- m. 297/2 c. 1-2: mahkeme izni alindi mi (yoklugu islemi kanunen hukumsuz kilar)? -/
  courtPermissionGranted        : TriBool := .unknown
  /-- m. 297/2 c. 3: mahkeme karar vermeden once komiserin gorusu alindi mi (mahkemenin
      izin kararindaki usul sarti)? -/
  commissionerOpinionObtained   : TriBool := .unknown
  /-- AYM 4.4.2024, E.2024/10, K.2024/97 (RG 6 Haziran 2024) ile iptal edilen alacaklilar
      kurulu muvafakati; yalniz 6.6.2024 oncesi tarihsel `preAym2024_10Historical` rejiminde
      mahkeme izni usul sarti olarak dikkate alinir, `postAym2024_10` rejiminde aranmaz. -/
  creditorsBoardConsentObtained : TriBool := .unknown
  /-- m. 297/1: olagan ticari islemde komiser nezareti ve mahkeme kararlariyla uyum. -/
  underCommissionerSupervision  : TriBool := .unknown
  deriving DecidableEq, Repr

/-- IIK m. 297 islem sonucu:
    - `voidUnderM297_2`: borclunun mahkeme izni olmaksizin yaptigi islemdeki kanuni hukumsuzluk.
    - `courtProceduralDefectMissingCommissionerOpinion`: mahkemenin komiser gorusunu almadan
      izin vermesindeki karar/usul sakatligi (islemin kendiliginden hukumsuzlugu ile karistirilmaz).
    - `courtProceduralDefectPreAymMissingCreditorsBoardConsent`: 6 Haziran 2024 oncesi tarihsel
      rejimde alacaklilar kurulu muvafakati almadan verilen izindeki usul sakatligi. -/
inductive TransactionDispositionM297 where
  | outsideMoratorium
  | validPermittedM297_2
  | validOrdinaryCourseM297_1
  | voidUnderM297_2
  | courtProceduralDefectMissingCommissionerOpinion
  | courtProceduralDefectPreAymMissingCreditorsBoardConsent
  | invalidSupervisionBreachM297_1
  | undetermined
  deriving DecidableEq, Repr

structure DebtorTransactionResultM297 where
  requiresCourtPermission       : Bool
  creditorsBoardConsentRequired : Bool
  disposition                   : TransactionDispositionM297
  verdict                       : Verdict
  deriving DecidableEq

/-- 2004 IIK m. 297 borclu islem degerlendiricisi (AYM 4.4.2024, E.2024/10, K.2024/97,
    RG 6 Haziran 2024 rejimiyle):
    - `moratoriumStage` veya `txKind` `none` ise `.undet` donulur.
    - Aktif muhlette (`temporary` veya `definitive`, `m. 288/1` esdegerligi):
      - Mahkeme izni olmadan (`courtPermissionGranted = .no`) yapilan kisitli islem kanunen
        hukumsuzdur (`voidUnderM297_2`, `.viol`).
      - Mahkeme izni bilinmiyorsa (`courtPermissionGranted = .unknown`), komiser gorusu veya
        tarihsel kurul muvafakati `.no` olsa dahi islem hukumsuz de olabileceginden kesin usul
        sakatligi uretilmez; `.undetermined` ve `.undet` donulur.
      - Mahkeme izni verildigi halde (`courtPermissionGranted = .yes`) komiser gorusu alinmadiysa
        (`commissionerOpinionObtained = .no`) islem kendiliginden hukumsuz sayilmaz; mahkeme
        kararindaki usul sakatligi (`courtProceduralDefectMissingCommissionerOpinion`, `.viol`)
        olarak ayrilir.
      - Tarihsel 6.6.2024 oncesi rejimde mahkeme izni verildigi halde alacaklilar kurulu
        muvafakati eksikligi ayrica `courtProceduralDefectPreAymMissingCreditorsBoardConsent`
        olarak ayrilir.
      - `postAym2024_10` rejiminde alacaklilar kurulu muvafakati iptal edildiginden komiser
        gorusu + mahkeme izni yeterlidir (`creditorsBoardConsentRequired = false`). -/
def evalDebtorTransactionM297 (r : ConcordatReading) (inp : DebtorTransactionInputM297) :
    DebtorTransactionResultM297 :=
  match inp.moratoriumStage, inp.txKind with
  | none, _ =>
      { requiresCourtPermission := false
        creditorsBoardConsentRequired := false
        disposition := .undetermined
        verdict := Verdict.mkUndet (.missingFact "iik2004_m297_moratorium_stage_unknown") }
  | _, none =>
      { requiresCourtPermission := false
        creditorsBoardConsentRequired := false
        disposition := .undetermined
        verdict := Verdict.mkUndet (.missingFact "iik2004_m297_transaction_kind_unknown") }
  | some stage, some kind =>
      if !stage.isMoratoriumActive then
        { requiresCourtPermission := false
          creditorsBoardConsentRequired := false
          disposition := .outsideMoratorium
          verdict := Verdict.mkSat }
      else if kind.requiresCourtPermission r then
        let boardReq : Bool :=
          match r.regime with
          | .postAym2024_10          => false
          | .preAym2024_10Historical => true
        match inp.courtPermissionGranted with
        | .no =>
            { requiresCourtPermission := true
              creditorsBoardConsentRequired := boardReq
              disposition := .voidUnderM297_2
              verdict := Verdict.mkViol "iik2004_m297_2_void_without_court_permission" }
        | .unknown =>
            { requiresCourtPermission := true
              creditorsBoardConsentRequired := boardReq
              disposition := .undetermined
              verdict := Verdict.mkUndet (.missingFact "iik2004_m297_2_court_permission_unknown") }
        | .yes =>
            let vComm := triToGroundVerdict
              "iik2004_m297_2_commissioner_opinion_unknown"
              "iik2004_m297_2_court_procedural_defect_missing_commissioner_opinion"
              inp.commissionerOpinionObtained
            let v :=
              match r.regime with
              | .postAym2024_10 => vComm
              | .preAym2024_10Historical =>
                  let vBoard := triToGroundVerdict
                    "iik2004_m297_2_pre_aym2024_creditors_board_consent_unknown"
                    "iik2004_m297_2_pre_aym2024_procedural_defect_missing_creditors_board_consent"
                    inp.creditorsBoardConsentObtained
                  Verdict.and vComm vBoard
            let disp : TransactionDispositionM297 :=
              match v.status with
              | .sat   => .validPermittedM297_2
              | .viol  =>
                  if inp.commissionerOpinionObtained == .no then
                    .courtProceduralDefectMissingCommissionerOpinion
                  else
                    .courtProceduralDefectPreAymMissingCreditorsBoardConsent
              | .undet => .undetermined
              | .conf  => .undetermined
            { requiresCourtPermission := true
              creditorsBoardConsentRequired := boardReq
              disposition := disp
              verdict := v }
      else
        let v := triToGroundVerdict
          "iik2004_m297_1_commissioner_supervision_unknown"
          "iik2004_m297_1_violated_supervision_or_restriction"
          inp.underCommissionerSupervision
        let disp : TransactionDispositionM297 :=
          match v.status with
          | .sat   => .validOrdinaryCourseM297_1
          | .viol  => .invalidSupervisionBreachM297_1
          | .undet => .undetermined
          | .conf  => .undetermined
        { requiresCourtPermission := false
          creditorsBoardConsentRequired := false
          disposition := disp
          verdict := v }

/-! ### 5. Alt Sistem 5: Asil borclunun konkordatosu ve iflasi karsisinda kefile dogrudan basvuru (`6098 TBK m. 585`, `m. 586`) -/

/-- 6098 TBK m. 585 ve m. 586 kapsaminda kefalet turu. -/
inductive SuretyTypeM585 where
  /-- Adi kefalet (`TBK m. 585/1-2`). -/
  | simpleSurety
  /-- Acigi kapama kefaleti / sadece acigin kapatilmasi icin kefalet (`TBK m. 585/3`). -/
  | deficiencySurety
  /-- Muteselsil kefalet (`TBK m. 586/1-2`: gecikme+ihtar veya acik odeme gucsuzlugu ile
      teslime bagli tasinir/alacak rehni kosullarina tabi). -/
  | jointAndSeveralSurety
  deriving DecidableEq, Repr

/-- 6098 TBK m. 585 ve m. 586 uyarinca alacaklinin kefile dogrudan basvuru girdisi.
    Tum sonuc belirleyici secim ve `TriBool` alanlari `none` / `.unknown` varsayilanlidir;
    bos `{}` kaydi daima `.undet` uretir. -/
structure SuretyRecourseInputM585 where
  suretyType                                 : Option SuretyTypeM585 := none
  /-- Asil borclunun konkordato evresi. -/
  principalMoratoriumStage                   : Option MoratoriumStage := none
  /-- TBK m. 585/1-3, m. 585/2 ve m. 586/2: asil borclunun iflasina karar verildi mi?
      Iflas, diger m. 585/1 hallerinden bagimsiz olarak hem tartisma def'ini hem de
      once rehnin paraya cevrilmesi def'ini tek basina dusurur. -/
  principalDebtorBankrupt                    : TriBool := .unknown
  /-- TBK m. 585/1 ve m. 585/3 c. 2: alacakli once asil borcluyu fiilen takip edip
      sonucsuz kaldi mi? -/
  principalActuallyPursued                   : TriBool := .unknown
  /-- TBK m. 585/1-1 ve m. 585/1-2: kesin aciz belgesi alinmasi veya Turkiye'de takibatin
      imkansizlasmasi / onemli olcude guclesmesi gibi diger m. 585/1 dogrudan basvuru hali
      (tek basina m. 585/2 rehin def'ini veya m. 585/3 sozlesme sartini dusurmez). -/
  otherM585_1DirectGround                    : TriBool := .unknown
  /-- TBK m. 585/2: alacak kefaletten once veya kefalet sirasinda rehinle de temin edilmis mi? -/
  claimAlsoSecuredByPledgeBeforeOrAtSurety   : TriBool := .unknown
  /-- TBK m. 585/2 ve m. 586/2: rehin onceden paraya cevrildi mi? -/
  pledgeAlreadyRealized                      : TriBool := .unknown
  /-- TBK m. 585/3 c. 2: acigi kapama kefaletinde sozlesmede bu durumlarda dahi once asil
      borcluya basvurma zorunlulugu kararlastirilmis mi? -/
  contractRequiresPrincipalFirstInM585_3     : TriBool := .unknown
  /-- TBK m. 585/3 diger haller: kesin aciz belgesi alinmasi veya Turkiye'de takibatin
      imkansiz hale gelmesi. -/
  otherM585_3TriggerPresent                  : TriBool := .unknown
  /-- TBK m. 586/1: muteselsil kefalette borclu ifada gecikti ve ihtar sonucsuz kaldi mi? -/
  principalDelayedAndNoticeIneffective       : TriBool := .unknown
  /-- TBK m. 586/1: muteselsil kefalette borclu acikca odeme gucsuzlugu icinde mi? -/
  principalManifestlyInsolvent               : TriBool := .unknown
  /-- TBK m. 586/2: muteselsil kefalette alacak teslime bagli tasinir rehni veya alacak rehni
      ile guvenceye alinmis mi? -/
  securedByPossessoryMovableOrReceivablePledge : TriBool := .unknown
  /-- TBK m. 586/2 istisnasi: alacagin rehnin paraya cevrilmesiyle tamamen karsilanamayacagi
      onceden hakim tarafindan belirlendi mi? -/
  judgeDeterminedPledgeInsufficient          : TriBool := .unknown
  deriving DecidableEq, Repr

inductive SuretyRecourseDispositionM585 where
  | directRecoursePermitted
  | blockedByDiscussionOrPledgeDefense
  | blockedByJointSuretyM586Prerequisites
  | blockedAwaitingConcordatFinalization
  | blockedByContractualPrincipalFirstClause
  | undetermined
  deriving DecidableEq, Repr

structure SuretyRecourseResultM585 where
  /-- Tartisma def'i uygulanir mi (`.yes`, `.no`, `.unknown`)? -/
  discussionDefenseApplies  : TriBool
  /-- Once rehnin paraya cevrilmesi def'i uygulanir mi (`.yes`, `.no`, `.unknown`)? -/
  pledgeFirstDefenseApplies : TriBool
  applicability             : RuleApplicability
  disposition               : SuretyRecourseDispositionM585
  verdict                   : Verdict
  deriving DecidableEq

/-- 6098 TBK m. 585/1-3-4, m. 585/2, m. 585/3 ve m. 586/1-2 kefalet dogrudan basvuru
    degerlendiricisi:
    - `suretyType` `none` ise `.undet` donulur.
    - Adi kefalette (`simpleSurety`), asil borclunun iflasina karar verilmesi
      (`principalDebtorBankrupt = .yes`) `principalMoratoriumStage` bilinmiyorken (`none`)
      dahi bagimsiz olarak hem tartisma def'ini (`m. 585/1-3`) hem de once rehnin paraya
      cevrilmesi def'ini (`m. 585/2`) dusurur ve `.sat` uretir. Ayni sekilde asil borcluya
      konkordato muhleti (`temporary`, `definitive`) verilmesi veya konkordatonun kesinlesmesi
      de her iki def'i (`m. 585/1-4`, `m. 585/2`) bozar (`.sat`).
    - Acigi kapama kefaletinde (`deficiencySurety`), `m. 585/3` uyarinca salt muhlet yetmez;
      konkordatonun kesinlesmesi (veya diger m. 585/3 hali) gerekir ve sozlesmede once asil
      borcluya basvurma zorunlulugu kararlastirildiysa yalniz `principalActuallyPursued` bu sarti
      karsilar.
    - Muteselsil kefalette (`jointAndSeveralSurety`), `m. 586/1` (gecikme+ihtar VEYA acik odeme
      gucsuzlugu; ayrica kesin iflas) ile `m. 586/2` (teslime bagli tasinir/alacak rehni varsa
      paraya cevirme, hakim yetersizlik tespiti, iflas VEYA konkordato mehli) ayri degerlendirilir.
      Konkordato mehli `m. 586/2` rehin def'ini kesin kaldirir (`pledgeFirstDefenseApplies = .no`),
      ancak IIK m. 285 vadesinde odeyememe tehlikesini de kapsadigindan `m. 586/1` bakimindan
      tek basina `.sat` uretmez (`principalManifestlyInsolvent` ve `principalDelayedAndNoticeIneffective`
      `.no` ise `.viol`, bilinmiyorsa `.undet`). -/
def evalSuretyRecourseM585 (inp : SuretyRecourseInputM585) : SuretyRecourseResultM585 :=
  match inp.suretyType with
  | none =>
      let item := UncertaintyItem.missingFact "tbk6098_m585_surety_type_unknown"
      { discussionDefenseApplies := .unknown
        pledgeFirstDefenseApplies := .unknown
        applicability := .undetermined item []
        disposition := .undetermined
        verdict := Verdict.mkUndet item }
  | some .simpleSurety =>
      if inp.principalDebtorBankrupt == .yes then
        { discussionDefenseApplies := .no
          pledgeFirstDefenseApplies := .no
          applicability :=
            applyDefeasible .applicable .applicable
              "tbk6098_m585_1_3_and_m585_2_bankruptcy_defeats_surety_defenses"
          disposition := .directRecoursePermitted
          verdict := Verdict.mkSat }
      else
        match inp.principalMoratoriumStage with
        | none =>
            let item := UncertaintyItem.missingFact "tbk6098_m585_moratorium_stage_unknown"
            { discussionDefenseApplies := .unknown
              pledgeFirstDefenseApplies := .unknown
              applicability := .undetermined item []
              disposition := .undetermined
              verdict := Verdict.mkUndet item }
        | some .temporary | some .definitive | some .concordatFinalized =>
            { discussionDefenseApplies := .no
              pledgeFirstDefenseApplies := .no
              applicability :=
                applyDefeasible .applicable .applicable
                  "tbk6098_m585_1_4_and_m585_2_concordat_moratorium_defeats_surety_defenses"
              disposition := .directRecoursePermitted
              verdict := Verdict.mkSat }
        | some .none =>
            let vDisc :=
              Verdict.orAll "tbk6098_m585_1_discussion_defense_must_pursue_principal_first" [
                triToGroundVerdict
                  "tbk6098_m585_1_principal_bankruptcy_unknown"
                  "tbk6098_m585_1_principal_not_bankrupt"
                  inp.principalDebtorBankrupt,
                triToGroundVerdict
                  "tbk6098_m585_1_principal_pursuit_unknown"
                  "tbk6098_m585_1_principal_not_pursued"
                  inp.principalActuallyPursued,
                triToGroundVerdict
                  "tbk6098_m585_1_other_direct_ground_unknown"
                  "tbk6098_m585_1_no_other_direct_ground"
                  inp.otherM585_1DirectGround
              ]
            let vPledge :=
              match inp.claimAlsoSecuredByPledgeBeforeOrAtSurety with
              | .no      => Verdict.mkSat
              | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_2_pledge_existence_unknown")
              | .yes     =>
                  match inp.pledgeAlreadyRealized with
                  | .yes     => Verdict.mkSat
                  | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_2_pledge_realization_unknown")
                  | .no      =>
                      match inp.principalDebtorBankrupt with
                      | .yes     => Verdict.mkSat
                      | .no      => Verdict.mkViol "tbk6098_m585_2_pledge_first_defense_must_realize_pledge"
                      | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_2_principal_bankruptcy_unknown")
            let v := Verdict.and vDisc vPledge
            let disp : SuretyRecourseDispositionM585 :=
              match v.status with
              | .sat   => .directRecoursePermitted
              | .viol  => .blockedByDiscussionOrPledgeDefense
              | .undet => .undetermined
              | .conf  => .undetermined
            { discussionDefenseApplies := defenseTriOfVerdict vDisc
              pledgeFirstDefenseApplies := defenseTriOfVerdict vPledge
              applicability := .applicable
              disposition := disp
              verdict := v }
  | some .jointAndSeveralSurety =>
      if inp.principalDebtorBankrupt == .yes then
        { discussionDefenseApplies := .no
          pledgeFirstDefenseApplies := .no
          applicability :=
            applyDefeasible .applicable .applicable
              "tbk6098_m586_bankruptcy_permits_joint_surety_recourse"
          disposition := .directRecoursePermitted
          verdict := Verdict.mkSat }
      else
        match inp.principalMoratoriumStage with
        | none =>
            let item := UncertaintyItem.missingFact "tbk6098_m585_moratorium_stage_unknown"
            { discussionDefenseApplies := .no
              pledgeFirstDefenseApplies := .unknown
              applicability := .undetermined item []
              disposition := .undetermined
              verdict := Verdict.mkUndet item }
        | some stage =>
            let hasConcordat := stage.hasMoratoriumBeenGranted
            let vM586_1 : Verdict :=
              Verdict.orAll "tbk6098_m586_1_joint_surety_prerequisite_not_met" [
                triToGroundVerdict
                  "tbk6098_m586_1_delay_and_notice_unknown"
                  "tbk6098_m586_1_no_delay_or_ineffective_notice"
                  inp.principalDelayedAndNoticeIneffective,
                triToGroundVerdict
                  "tbk6098_m586_1_manifest_insolvency_unknown"
                  "tbk6098_m586_1_not_manifestly_insolvent"
                  inp.principalManifestlyInsolvent
              ]
            let vM586_2 : Verdict :=
              if hasConcordat then
                Verdict.mkSat
              else
                match inp.securedByPossessoryMovableOrReceivablePledge with
                | .no => Verdict.mkSat
                | .unknown =>
                    Verdict.mkUndet (.missingFact "tbk6098_m586_2_movable_or_receivable_pledge_status_unknown")
                | .yes =>
                    Verdict.orAll "tbk6098_m586_2_must_realize_movable_or_receivable_pledge_first" [
                      triToGroundVerdict
                        "tbk6098_m586_2_pledge_realization_unknown"
                        "tbk6098_m586_2_pledge_not_realized"
                        inp.pledgeAlreadyRealized,
                      triToGroundVerdict
                        "tbk6098_m586_2_judge_insufficiency_determination_unknown"
                        "tbk6098_m586_2_no_judge_insufficiency_determination"
                        inp.judgeDeterminedPledgeInsufficient,
                      triToGroundVerdict
                        "tbk6098_m586_2_principal_bankruptcy_unknown"
                        "tbk6098_m586_2_principal_not_bankrupt"
                        inp.principalDebtorBankrupt
                    ]
            let v := Verdict.and vM586_1 vM586_2
            let disp : SuretyRecourseDispositionM585 :=
              match v.status with
              | .sat   => .directRecoursePermitted
              | .viol  => .blockedByJointSuretyM586Prerequisites
              | .undet => .undetermined
              | .conf  => .undetermined
            let app : RuleApplicability :=
              if hasConcordat && v.status == .sat then
                applyDefeasible .applicable .applicable
                  "tbk6098_m586_2_concordat_moratorium_defeats_pledge_first_defense"
              else
                .applicable
            { discussionDefenseApplies := .no
              pledgeFirstDefenseApplies := defenseTriOfVerdict vM586_2
              applicability := app
              disposition := disp
              verdict := v }
  | some .deficiencySurety =>
      match inp.principalMoratoriumStage with
      | none =>
          let item := UncertaintyItem.missingFact "tbk6098_m585_moratorium_stage_unknown"
          { discussionDefenseApplies := .unknown
            pledgeFirstDefenseApplies := .unknown
            applicability := .undetermined item []
            disposition := .undetermined
            verdict := Verdict.mkUndet item }
      | some stage =>
          let vTrigger : Verdict :=
            match stage with
            | .concordatFinalized => Verdict.mkSat
            | .temporary | .definitive =>
                match inp.otherM585_3TriggerPresent with
                | .yes     => Verdict.mkSat
                | .no      =>
                    Verdict.mkViol
                      "tbk6098_m585_3_moratorium_alone_insufficient_requires_concordat_finalization"
                | .unknown =>
                    Verdict.mkUndet (.missingFact "tbk6098_m585_3_other_trigger_unknown")
            | .none =>
                match inp.otherM585_3TriggerPresent with
                | .yes     => Verdict.mkSat
                | .no      => Verdict.mkViol "tbk6098_m585_3_no_deficiency_trigger"
                | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_3_other_trigger_unknown")
          let vContract : Verdict :=
            match inp.contractRequiresPrincipalFirstInM585_3 with
            | .no      => Verdict.mkSat
            | .unknown => Verdict.mkUndet (.missingFact "tbk6098_m585_3_contract_clause_unknown")
            | .yes     =>
                triToGroundVerdict
                  "tbk6098_m585_3_principal_pursuit_unknown"
                  "tbk6098_m585_3_contract_requires_pursuing_principal_first"
                  inp.principalActuallyPursued
          let v := Verdict.and vTrigger vContract
          let disp : SuretyRecourseDispositionM585 :=
            match v.status with
            | .sat   => .directRecoursePermitted
            | .viol  =>
                if vTrigger.status == .viol then .blockedAwaitingConcordatFinalization
                else .blockedByContractualPrincipalFirstClause
            | .undet => .undetermined
            | .conf  => .undetermined
          let app : RuleApplicability :=
            if v.status == .sat then
              applyDefeasible .applicable .applicable "tbk6098_m585_3_deficiency_recourse_triggered"
            else
              .applicable
          { discussionDefenseApplies := defenseTriOfVerdict v
            pledgeFirstDefenseApplies := .no
            applicability := app
            disposition := disp
            verdict := v }

/-! ### 6. Evrensel ve hedefli teoremler -/

/-! #### 6.A. Parametrik yorum, tarih sirasi ve bos kayit guvenligi degismezleri -/

theorem allConcordatReadings_length : allConcordatReadings.length = 4 := rfl

theorem allConcordatReadings_complete (r : ConcordatReading) :
    r ∈ allConcordatReadings := by
  rcases r with ⟨reg, strict⟩
  cases reg <;> cases strict <;> simp [allConcordatReadings]

theorem canonical2026_is_post_aym :
    isCurrent2026Reading r_canonical2026 = true := rfl

theorem historical_pre_aym_not_current2026 :
    isCurrent2026Reading r_historicalPreAym2024 = false := rfl

theorem simpleDateLe_of_lt_le (a b c : SimpleDate)
    (h1 : simpleDateLt a b = true) (h2 : simpleDateLe b c = true) :
    simpleDateLe a c = true := by
  unfold simpleDateLt at h1
  unfold simpleDateLe at h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

theorem simpleDateLt_imp_le (a b : SimpleDate) (h : simpleDateLt a b = true) :
    simpleDateLe a b = true := by
  unfold simpleDateLt at h
  unfold simpleDateLe
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  omega

theorem simpleDateLt_irrefl (a : SimpleDate) : simpleDateLt a a = false := by
  unfold simpleDateLt
  simp

theorem simpleDateLe_false_imp_lt_and_not_lt (a b : SimpleDate)
    (h : simpleDateLe a b = false) :
    simpleDateLt b a = true ∧ simpleDateLt a b = false := by
  unfold simpleDateLe at h
  unfold simpleDateLt
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_false_iff_not, decide_eq_true_eq, beq_eq_false_iff_ne, beq_iff_eq] at h ⊢
  omega

theorem isValidSimpleDate_rejects_pre1970 (d : SimpleDate) (h : d.year < 1970) :
    isValidSimpleDate d = false := by
  unfold isValidSimpleDate
  have hnot : ¬ (1970 ≤ d.year) := Nat.not_le.mpr h
  simp [hnot]

/-- M8 bos kayit guvenligi: tum 8 degerlendiricide bos `{}` girdisi asla `.sat` veya `.viol`
    degil, daima `.undet` uretir. -/
theorem empty_inputs_always_undet (r : ConcordatReading) :
    (evalCreditorObjectionM288 {}).verdict.status = .undet ∧
    (evalGeneralEnforcementM294 {}).verdict.status = .undet ∧
    (evalLimitationSuspensionM294_1 {}).verdict.status = .undet ∧
    (evalInterestAccrualM294_3 {}).verdict.status = .undet ∧
    (evalFutureReceivableAssignmentM294_6 {}).verdict.status = .undet ∧
    (evalPledgedClaimM295 r {}).verdict.status = .undet ∧
    (evalDebtorTransactionM297 r {}).verdict.status = .undet ∧
    (evalSuretyRecourseM585 {}).verdict.status = .undet := by
  simp [evalCreditorObjectionM288, evalGeneralEnforcementM294, evalLimitationSuspensionM294_1,
    evalInterestAccrualM294_3, evalFutureReceivableAssignmentM294_6, evalPledgedClaimM295,
    evalDebtorTransactionM297, evalSuretyRecourseM585, isValidOptionalSimpleDate, Verdict.mkUndet]

theorem empty_surety_never_permitted_or_viol :
    (evalSuretyRecourseM585 {}).disposition = .undetermined ∧
    (evalSuretyRecourseM585 {}).discussionDefenseApplies = .unknown ∧
    (evalSuretyRecourseM585 {}).pledgeFirstDefenseApplies = .unknown := by
  decide

/-! #### 6.B. Alt Sistem 1 (`2004 IIK m. 288, m. 289, m. 293`): Esdegerlik, 7 gunluk sure ve kesin muhlet ayrimi -/

theorem m288_1_temporary_and_definitive_both_active :
    MoratoriumStage.isMoratoriumActive .temporary = true ∧
    MoratoriumStage.isMoratoriumActive .definitive = true := ⟨rfl, rfl⟩

theorem m288_1_none_and_finalized_not_active :
    MoratoriumStage.isMoratoriumActive .none = false ∧
    MoratoriumStage.isMoratoriumActive .concordatFinalized = false := ⟨rfl, rfl⟩

/-- B1 regresyon teoremi 1: `0000-01-02 -> 0000-01-03` 1970 oncesi tarihleri `.undet` doner. -/
theorem m288_deadline_bound_year_zero_undet :
    (evalM288DeadlineBound ⟨0, 1, 2⟩ ⟨0, 1, 3⟩).status = .undet := by
  decide

/-- B1 regresyon teoremi 2: `1969-01-02 -> 1968-01-03` hem 1970 oncesi hem ters sirali olup `.undet` doner. -/
theorem m288_deadline_bound_pre1970_reversed_undet :
    (evalM288DeadlineBound ⟨1969, 1, 2⟩ ⟨1968, 1, 3⟩).status = .undet := by
  decide

theorem m288_deadline_bound_invalid_date_undet (annDate filDate : SimpleDate)
    (hInv : isValidSimpleDate annDate = false ∨ isValidSimpleDate filDate = false) :
    (evalM288DeadlineBound annDate filDate).status = .undet := by
  rcases hInv with h | h <;> simp [evalM288DeadlineBound, h, Verdict.mkUndet]

theorem m288_deadline_bound_filing_before_announcement_undet (annDate filDate : SimpleDate)
    (hValA : isValidSimpleDate annDate = true)
    (hValF : isValidSimpleDate filDate = true)
    (hBefore : simpleDateLe annDate filDate = false) :
    (evalM288DeadlineBound annDate filDate).status = .undet := by
  simp [evalM288DeadlineBound, hValA, hValF, hBefore, Verdict.mkUndet]

/-- M9: Kesin muhlet karari yeni bir m. 288/2 7 gunluk itirazina tabi degildir
    (m. 293/1 uyarinca kesin muhlet talebinin kabulune karsi kanun yolu kapali,
    m. 293/2 uyarinca yalniz talebin reddine karsi istinaf yolu aciktir). -/
theorem m288_2_definitive_ruling_governed_by_m293_not_m288_2 (inp : CreditorObjectionInputM288)
    (hValA : isValidOptionalSimpleDate inp.announcementDate = true)
    (hValF : isValidOptionalSimpleDate inp.objectionFilingDate = true)
    (hKind : inp.announcementKind = some .definitiveMoratoriumRulingM293)
    (hStage : inp.moratoriumStage = some .definitive) :
    (evalCreditorObjectionM288 inp).verdict.status = .viol ∧
    (evalCreditorObjectionM288 inp).disposition = .governedByM293NotM288_2Objection := by
  simp [evalCreditorObjectionM288, hValA, hValF, hKind, hStage, Verdict.mkViol]

/-- M9: Kesin muhlet evresinde gecici muhlet ilani itirazi acilamaz; m. 293/1 uyarinca
    kesin muhlet talebinin kabulune karsi kanun yolu kapalidir. -/
theorem m288_2_definitive_stage_not_equivalent_to_temporary_objection (inp : CreditorObjectionInputM288)
    (hValA : isValidOptionalSimpleDate inp.announcementDate = true)
    (hValF : isValidOptionalSimpleDate inp.objectionFilingDate = true)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .definitive) :
    (evalCreditorObjectionM288 inp).verdict.status = .viol ∧
    (evalCreditorObjectionM288 inp).disposition = .governedByM293NotM288_2Objection := by
  simp [evalCreditorObjectionM288, hValA, hValF, hKind, hStage, Verdict.mkViol]

theorem m288_2_no_active_moratorium_rejected (inp : CreditorObjectionInputM288)
    (hValA : isValidOptionalSimpleDate inp.announcementDate = true)
    (hValF : isValidOptionalSimpleDate inp.objectionFilingDate = true)
    (hKind : inp.announcementKind = some k)
    (hStage : inp.moratoriumStage = some .none ∨ inp.moratoriumStage = some .concordatFinalized) :
    (evalCreditorObjectionM288 inp).verdict.status = .viol ∧
    (evalCreditorObjectionM288 inp).disposition = .rejectedNoActiveMoratorium := by
  rcases hStage with hs | hs <;>
    simp [evalCreditorObjectionM288, hValA, hValF, hKind, hs, Verdict.mkViol]

theorem m288_2_invalid_announcement_date_undet (inp : CreditorObjectionInputM288)
    (hInv : isValidOptionalSimpleDate inp.announcementDate = false) :
    (evalCreditorObjectionM288 inp).verdict.status = .undet := by
  simp [evalCreditorObjectionM288, hInv, Verdict.mkUndet]

theorem m288_2_invalid_filing_date_undet (inp : CreditorObjectionInputM288)
    (hInv : isValidOptionalSimpleDate inp.objectionFilingDate = false) :
    (evalCreditorObjectionM288 inp).verdict.status = .undet := by
  simp [evalCreditorObjectionM288, hInv, Verdict.mkUndet]

theorem m288_2_filing_before_announcement_undet (inp : CreditorObjectionInputM288)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .temporary)
    (hAnn : inp.announcementDate = some annD)
    (hFil : inp.objectionFilingDate = some filD)
    (hValA : isValidSimpleDate annD = true)
    (hValF : isValidSimpleDate filD = true)
    (hBefore : simpleDateLe annD filD = false) :
    (evalCreditorObjectionM288 inp).verdict.status = .undet := by
  simp [evalCreditorObjectionM288, isValidOptionalSimpleDate,
    hKind, hStage, hAnn, hFil, hValA, hValF, hBefore, Verdict.mkUndet]

theorem m288_2_timely_complete_objection_sat (inp : CreditorObjectionInputM288)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .temporary)
    (hAnn : inp.announcementDate = some annD)
    (hFil : inp.objectionFilingDate = some filD)
    (hValA : isValidSimpleDate annD = true)
    (hValF : isValidSimpleDate filD = true)
    (hOrd : simpleDateLe annD filD = true)
    (hTimely : simpleDateLe filD (m288EffectiveDeadline annD) = true)
    (hCred : inp.isCreditor = .yes)
    (hEvid : inp.filedByPetitionWithEvidence = .yes)
    (hGrnd : inp.allegesNoGroundForMoratorium = .yes) :
    (evalCreditorObjectionM288 inp).verdict.status = .sat ∧
    (evalCreditorObjectionM288 inp).disposition = .admissibleForMeritsReview := by
  unfold m288EffectiveDeadline at hTimely
  simp [evalCreditorObjectionM288, evalM288DeadlineBound, isValidOptionalSimpleDate,
    hKind, hStage, hAnn, hFil, hValA, hValF, hOrd, hTimely, hCred, hEvid, hGrnd,
    triToGroundVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

theorem m288_2_late_objection_verified_calendar_viol (inp : CreditorObjectionInputM288)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .temporary)
    (hAnn : inp.announcementDate = some annD)
    (hFil : inp.objectionFilingDate = some filD)
    (hValA : isValidSimpleDate annD = true)
    (hValF : isValidSimpleDate filD = true)
    (hOrd : simpleDateLe annD filD = true)
    (hLate : simpleDateLe filD (m288EffectiveDeadline annD) = false)
    (hEve : simpleDateLe filD (latestReadingBusinessDay (m288RawDeadline annD)) = false)
    (hCov : nextBusinessDayCalendarStatus (m288RawDeadline annD) = .verified2020_2035) :
    (evalCreditorObjectionM288 inp).verdict.status = .viol ∧
    (evalCreditorObjectionM288 inp).disposition = .rejectedTimeBarredOrDefective := by
  simp only [evalCreditorObjectionM288, evalM288DeadlineBound, m288EffectiveDeadline,
    isValidOptionalSimpleDate] at *
  simp only [hKind, hStage, hAnn, hFil, hValA, hValF, hOrd, hLate, hEve, hCov, Bool.not_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Verdict.andAll, List.foldl]
  cases inp.isCreditor <;> cases inp.filedByPetitionWithEvidence <;>
    cases inp.allegesNoGroundForMoratorium <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

theorem m288_2_late_objection_outside_2020_2035_never_viol (inp : CreditorObjectionInputM288)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .temporary)
    (hAnn : inp.announcementDate = some annD)
    (hFil : inp.objectionFilingDate = some filD)
    (hValA : isValidSimpleDate annD = true)
    (hValF : isValidSimpleDate filD = true)
    (hOrd : simpleDateLe annD filD = true)
    (hLate : simpleDateLe filD (m288EffectiveDeadline annD) = false)
    (hOut : nextBusinessDayCalendarStatus (m288RawDeadline annD) ≠ .verified2020_2035)
    (hCred : inp.isCreditor = .yes)
    (hEvid : inp.filedByPetitionWithEvidence = .yes)
    (hGrnd : inp.allegesNoGroundForMoratorium = .yes) :
    (evalCreditorObjectionM288 inp).verdict.status = .undet := by
  unfold m288EffectiveDeadline at hLate
  have hBeq : (nextBusinessDayCalendarStatus (m288RawDeadline annD) == .verified2020_2035) = false :=
    beq_false_of_ne hOut
  cases hEve : simpleDateLe filD (latestReadingBusinessDay (m288RawDeadline annD)) <;>
    simp [hEve, Verdict.mkHalfDayEveUndet, evalCreditorObjectionM288, evalM288DeadlineBound, isValidOptionalSimpleDate,
    hKind, hStage, hAnn, hFil, hValA, hValF, hOrd, hLate, hBeq, hCred, hEvid, hGrnd,
    triToGroundVerdict, Verdict.andAll, Verdict.and, Verdict.mkSat, Verdict.mkUndet, statusAnd]

theorem m288_2_missing_evidence_viol (inp : CreditorObjectionInputM288)
    (hKind : inp.announcementKind = some .temporaryMoratoriumAnnouncementM288_2)
    (hStage : inp.moratoriumStage = some .temporary)
    (hAnn : inp.announcementDate = some annD)
    (hFil : inp.objectionFilingDate = some filD)
    (hValA : isValidSimpleDate annD = true)
    (hValF : isValidSimpleDate filD = true)
    (hOrd : simpleDateLe annD filD = true)
    (hEvid : inp.filedByPetitionWithEvidence = .no) :
    (evalCreditorObjectionM288 inp).verdict.status = .viol := by
  simp only [evalCreditorObjectionM288, isValidOptionalSimpleDate,
    hKind, hStage, hAnn, hFil, hValA, hValF, hOrd, hEvid,
    Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Verdict.andAll, List.foldl]
  have hdl : (evalM288DeadlineBound annD filD).status ≠ .conf := by
    dsimp only [evalM288DeadlineBound]
    split
    · simp [Verdict.mkUndet]
    · split
      · simp [Verdict.mkUndet]
      · split
        · simp [Verdict.mkSat]
        · split
          · simp [Verdict.mkHalfDayEveUndet, Verdict.mkUndet]
          · split <;> simp [Verdict.mkViol, Verdict.mkUndet]
  cases hd : (evalM288DeadlineBound annD filD).status
  · cases inp.isCreditor <;> cases inp.allegesNoGroundForMoratorium <;>
      simp [Verdict.and, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, hd]
  · cases inp.isCreditor <;> cases inp.allegesNoGroundForMoratorium <;>
      simp [Verdict.and, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, hd]
  · cases inp.isCreditor <;> cases inp.allegesNoGroundForMoratorium <;>
      simp [Verdict.and, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd, hd]
  · exact absurd hd hdl

theorem m288_2_unknown_factual_field_never_sat (inp : CreditorObjectionInputM288)
    (hUnk : inp.isCreditor = .unknown ∨ inp.filedByPetitionWithEvidence = .unknown ∨
            inp.allegesNoGroundForMoratorium = .unknown) :
    (evalCreditorObjectionM288 inp).verdict.status ≠ .sat := by
  unfold evalCreditorObjectionM288
  split
  · simp [Verdict.mkUndet]
  · cases inp.announcementKind <;> cases inp.moratoriumStage
    · simp [Verdict.mkUndet]
    · simp [Verdict.mkUndet]
    · simp [Verdict.mkUndet]
    · rename_i k s
      cases k <;> cases s <;> simp [Verdict.mkViol]
      cases inp.announcementDate <;> cases inp.objectionFilingDate <;> simp [Verdict.mkUndet]
      rename_i annD filD
      split
      · simp
      · simp only [Verdict.andAll, List.foldl]
        cases hd : (evalM288DeadlineBound annD filD).status <;>
          rcases hUnk with h | h | h
        all_goals
          rw [h]
          cases inp.isCreditor <;> cases inp.filedByPetitionWithEvidence <;>
            cases inp.allegesNoGroundForMoratorium <;>
            simp [Verdict.and, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol,
              Verdict.mkUndet, statusAnd, hd]

/-- 2026-04-16 ilani + 7 gun = 2026-04-23 (23 Nisan Ulusal Egemenlik ve Cocuk Bayrami) ->
    2429 tatil uzamasiyla 2026-04-24 Cuma gunu yapilan itiraz suresindedir (`.sat`). -/
theorem m288_2_holiday_rollover_april23_timely :
    (evalCreditorObjectionM288 {
      moratoriumStage := some .temporary,
      announcementKind := some .temporaryMoratoriumAnnouncementM288_2,
      announcementDate := some ⟨2026, 4, 16⟩,
      objectionFilingDate := some ⟨2026, 4, 24⟩,
      isCreditor := .yes,
      filedByPetitionWithEvidence := .yes,
      allegesNoGroundForMoratorium := .yes
    }).verdict.status = .sat := by
  decide

/-- 2026-04-16 ilani + 7 gun (23 Nisan tatili -> 24 Nisan uzamasi) asilarak 2026-04-27
    tarihinde yapilan itiraz 2020-2035 dogrulanmis takvimde kesin sure asimidir (`.viol`). -/
theorem m288_2_holiday_rollover_after_next_business_day_viol :
    (evalCreditorObjectionM288 {
      moratoriumStage := some .temporary,
      announcementKind := some .temporaryMoratoriumAnnouncementM288_2,
      announcementDate := some ⟨2026, 4, 16⟩,
      objectionFilingDate := some ⟨2026, 4, 27⟩,
      isCreditor := .yes,
      filedByPetitionWithEvidence := .yes,
      allegesNoGroundForMoratorium := .yes
    }).verdict.status = .viol := by
  decide

/-- B1 regresyon teoremi 3 (`evalCreditorObjectionM288` uzerinden): 1970 oncesi tarihler `.undet` doner. -/
theorem m288_2_objection_pre1970_dates_undet :
    (evalCreditorObjectionM288 {
      moratoriumStage := some .temporary,
      announcementKind := some .temporaryMoratoriumAnnouncementM288_2,
      announcementDate := some ⟨0, 1, 2⟩,
      objectionFilingDate := some ⟨0, 1, 3⟩,
      isCreditor := .yes,
      filedByPetitionWithEvidence := .yes,
      allegesNoGroundForMoratorium := .yes
    }).verdict.status = .undet ∧
    (evalCreditorObjectionM288 {
      moratoriumStage := some .temporary,
      announcementKind := some .temporaryMoratoriumAnnouncementM288_2,
      announcementDate := some ⟨1969, 1, 2⟩,
      objectionFilingDate := some ⟨1968, 1, 3⟩,
      isCreditor := .yes,
      filedByPetitionWithEvidence := .yes,
      allegesNoGroundForMoratorium := .yes
    }).verdict.status = .undet := by
  decide

/-! #### 6.C. Alt Sistem 2 (`2004 IIK m. 294` ve `m. 308/c`): Genel takip yasagi, Bozucu #1, Bozucu #3, faiz ve mustakbel alacak -/

theorem m294_1_temporary_definitive_enforcement_equivalence (inp : GeneralEnforcementInputM294) :
    evalGeneralEnforcementM294 { inp with moratoriumStage := some .temporary } =
    evalGeneralEnforcementM294 { inp with moratoriumStage := some .definitive } := by
  cases inp.claimCategory <;> cases inp.action <;>
    simp [evalGeneralEnforcementM294, MoratoriumStage.isMoratoriumActive]

theorem m294_1_no_moratorium_permits_tracking (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hInact : s.isMoratoriumActive = false)
    (hCat : inp.claimCategory = some c)
    (hAct : inp.action = some a) :
    (evalGeneralEnforcementM294 inp).verdict.status = .sat := by
  simp [evalGeneralEnforcementM294, hStage, hInact, hCat, hAct, Verdict.mkSat]

/-- B4 ile daraltilmis genel takip yasagi teoremi: ne gecici muhlet sonrasi komiser izniyle
    akdedilmis borc ne de surekli borc iliskisinde komiser izniyle kabul edilmis karsi edim
    olmayan adi alacaklar icin tum eylemler m. 294/1 uyarinca `.viol` olur. -/
theorem m294_1_ordinary_unsecured_all_actions_viol (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hNotPost : inp.contractedPostTempMoratoriumWithCommissionerApproval = .no)
    (hNotCont : inp.continuingContractCounterPerformanceApprovedByCommissioner = .no) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  cases act <;>
    simp [evalGeneralEnforcementM294, hStage, hAct, hCat, hAction, hNotPost, hNotCont, Verdict.mkViol]

/-- B4 (IIK m. 308/c/son c. 1, 7327/7) Bozucu #3 teoremi: gecici muhlet kararindan sonra
    komiserin izniyle akdedilmis adi borcta borclu temerrude dustugunde muhlet sirasinda dahi
    genel icra takibi (iflas takibi haric) yapilabilir (`.sat`). -/
theorem m308_c_post_moratorium_approved_debt_in_default_defeats_stay (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hApproved : inp.contractedPostTempMoratoriumWithCommissionerApproval = .yes)
    (hDefault : inp.debtorInDefaultOnPostMoratoriumDebt = .yes) :
    (evalGeneralEnforcementM294 inp).verdict.status = .sat ∧
    (evalGeneralEnforcementM294 inp).stayApplicability =
      .defeatedByException "iik2004_m308_c_7327_7_post_moratorium_commissioner_approved_debt_defeater" := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      applyDefeasible, Verdict.mkSat]

/-- B4 (IIK m. 308/c/son c. 2, 7327/7) Bozucu #3 teoremi: surekli borc iliskilerinde komiserin
    izniyle borclu tarafindan kabul edilen karsi edimlerde temerrut halinde muhlet sirasinda
    dahi genel icra takibi (iflas takibi haric) yapilabilir (`.sat`). -/
theorem m308_c_continuing_contract_counter_performance_in_default_defeats_stay
    (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hNotPost : inp.contractedPostTempMoratoriumWithCommissionerApproval ≠ .yes)
    (hContApproved : inp.continuingContractCounterPerformanceApprovedByCommissioner = .yes)
    (hDefault : inp.debtorInDefaultOnPostMoratoriumDebt = .yes) :
    (evalGeneralEnforcementM294 inp).verdict.status = .sat ∧
    (evalGeneralEnforcementM294 inp).stayApplicability =
      .defeatedByException "iik2004_m308_c_7327_7_continuing_contract_counter_performance_defeater" := by
  have hBeq : (inp.contractedPostTempMoratoriumWithCommissionerApproval == .yes) = false :=
    beq_false_of_ne hNotPost
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      applyDefeasible, Verdict.mkSat]

/-- B4 (IIK m. 308/c/son) iflas takibi siniri: `m. 308/c/son` yalniz "icra takibi" istisnasi
    ongordugunden `newBankruptcyTracking` komiser izni ve temerrut olsa dahi `.viol` doner. -/
theorem m308_c_bankruptcy_tracking_always_prohibited (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some c)
    (hAction : inp.action = some .newBankruptcyTracking) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  simp [evalGeneralEnforcementM294, hStage, hAct, hCat, hAction, Verdict.mkViol]

/-- B4: Komiser izniyle akdedilmis muhlet sonrasi borcta veya kabul edilmis surekli borc
    karsi ediminde temerrut yoksa m. 308/c/son istisnasi devreye girmez (`.viol`). -/
theorem m308_c_post_moratorium_approved_debt_not_in_default_viol (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hApproved : inp.contractedPostTempMoratoriumWithCommissionerApproval = .yes ∨
                 inp.continuingContractCounterPerformanceApprovedByCommissioner = .yes)
    (hNoDefault : inp.debtorInDefaultOnPostMoratoriumDebt = .no) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  rcases hApproved with h | h <;>
    cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      Verdict.mkViol]

theorem m308_c_post_moratorium_approval_unknown_undet (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hUnk : inp.contractedPostTempMoratoriumWithCommissionerApproval = .unknown)
    (hNotCont : inp.continuingContractCounterPerformanceApprovedByCommissioner ≠ .yes) :
    (evalGeneralEnforcementM294 inp).verdict.status = .undet := by
  have hBeq : (inp.continuingContractCounterPerformanceApprovedByCommissioner == .yes) = false :=
    beq_false_of_ne hNotCont
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      Verdict.mkUndet]

theorem m308_c_continuing_contract_unknown_when_not_post_moratorium_undet
    (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hNotPost : inp.contractedPostTempMoratoriumWithCommissionerApproval = .no)
    (hUnkCont : inp.continuingContractCounterPerformanceApprovedByCommissioner = .unknown) :
    (evalGeneralEnforcementM294 inp).verdict.status = .undet := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      Verdict.mkUndet]

theorem m308_c_post_moratorium_default_unknown_undet (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .ordinaryUnsecured)
    (hAction : inp.action = some act)
    (hExec : act.isGeneralExecutionTracking = true)
    (hApproved : inp.contractedPostTempMoratoriumWithCommissionerApproval = .yes ∨
                 inp.continuingContractCounterPerformanceApprovedByCommissioner = .yes)
    (hUnk : inp.debtorInDefaultOnPostMoratoriumDebt = .unknown) :
    (evalGeneralEnforcementM294 inp).verdict.status = .undet := by
  rcases hApproved with h | h <;>
    cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isGeneralExecutionTracking,
      Verdict.mkUndet]

/-- B4 regresyon teoremi: (1) iflas takibi (`newBankruptcyTracking`) komiser izni ve temerrut
    varken dahi `.viol` doner; (2) surekli borc iliskisinde komiser izniyle borclu tarafindan
    kabul edilen karsi edim temerrut halinde genel icra takibine aciktir (`.sat`). -/
theorem m308_c_b4_regression_bankruptcy_blocked_and_continuing_contract_permitted :
    (evalGeneralEnforcementM294 {
      moratoriumStage := some .temporary,
      claimCategory := some .ordinaryUnsecured,
      action := some .newBankruptcyTracking,
      contractedPostTempMoratoriumWithCommissionerApproval := .yes,
      continuingContractCounterPerformanceApprovedByCommissioner := .yes,
      debtorInDefaultOnPostMoratoriumDebt := .yes
    }).verdict.status = .viol ∧
    (evalGeneralEnforcementM294 {
      moratoriumStage := some .temporary,
      claimCategory := some .ordinaryUnsecured,
      action := some .newExecutionTrackingExceptBankruptcy,
      contractedPostTempMoratoriumWithCommissionerApproval := .no,
      continuingContractCounterPerformanceApprovedByCommissioner := .yes,
      debtorInDefaultOnPostMoratoriumDebt := .yes
    }).verdict.status = .sat := by
  decide

theorem m294_1_6183_public_receivable_all_actions_viol (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .publicReceivable6183)
    (hAction : inp.action = some act) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  cases act <;> simp [evalGeneralEnforcementM294, hStage, hAct, hCat, hAction, Verdict.mkViol]

theorem m294_1_interim_injunction_and_attachment_prohibited (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some c)
    (hAction : inp.action = some .enforceInterimInjunctionOrProvisionalAttachment) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  simp [evalGeneralEnforcementM294, hStage, hAct, hCat, hAction, Verdict.mkViol]

theorem m294_1_new_public_6183_action_always_prohibited (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some c)
    (hAction : inp.action = some .newPublic6183Tracking) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  simp [evalGeneralEnforcementM294, hStage, hAct, hCat, hAction, Verdict.mkViol]

theorem m294_2_first_rank_privileged_seizure_defeats_stay (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .firstRankPrivilegedM206)
    (hAction : inp.action = some act)
    (hSeiz : act.isSeizureTracking = true)
    (hVer : inp.firstRankPrivilegedVerified = .yes) :
    (evalGeneralEnforcementM294 inp).verdict.status = .sat ∧
    (evalGeneralEnforcementM294 inp).stayApplicability =
      .defeatedByException "iik2004_m294_2_first_rank_privileged_seizure_defeater" := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isSeizureTracking,
      applyDefeasible, Verdict.mkSat]

theorem m294_2_first_rank_unverified_unknown_undet (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .firstRankPrivilegedM206)
    (hAction : inp.action = some act)
    (hSeiz : act.isSeizureTracking = true)
    (hUnk : inp.firstRankPrivilegedVerified = .unknown) :
    (evalGeneralEnforcementM294 inp).verdict.status = .undet := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isSeizureTracking, Verdict.mkUndet]

theorem m294_2_first_rank_disproved_viol (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .firstRankPrivilegedM206)
    (hAction : inp.action = some act)
    (hSeiz : act.isSeizureTracking = true)
    (hNo : inp.firstRankPrivilegedVerified = .no) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isSeizureTracking, Verdict.mkViol]

theorem m294_2_first_rank_non_seizure_still_prohibited (inp : GeneralEnforcementInputM294)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hCat : inp.claimCategory = some .firstRankPrivilegedM206)
    (hAction : inp.action = some act)
    (hNonSeiz : act.isSeizureTracking = false) :
    (evalGeneralEnforcementM294 inp).verdict.status = .viol := by
  cases act <;>
    simp_all [evalGeneralEnforcementM294, GeneralEnforcementAction.isSeizureTracking, Verdict.mkViol]

theorem m294_1_limitation_suspended_if_interruptible (inp : LimitationPeriodInputM294_1)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hInt : inp.interruptibleByTrackingAct = .yes) :
    (evalLimitationSuspensionM294_1 inp).outcome = .suspendedDuringMoratorium ∧
    (evalLimitationSuspensionM294_1 inp).verdict.status = .sat := by
  simp [evalLimitationSuspensionM294_1, hStage, hAct, hInt, Verdict.mkSat]

theorem m294_1_limitation_continues_if_not_interruptible (inp : LimitationPeriodInputM294_1)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hNo : inp.interruptibleByTrackingAct = .no) :
    (evalLimitationSuspensionM294_1 inp).outcome = .continuesRunning ∧
    (evalLimitationSuspensionM294_1 inp).verdict.status = .viol := by
  simp [evalLimitationSuspensionM294_1, hStage, hAct, hNo, Verdict.mkViol]

theorem m294_1_limitation_unknown_interruptibility_undet (inp : LimitationPeriodInputM294_1)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hUnk : inp.interruptibleByTrackingAct = .unknown) :
    (evalLimitationSuspensionM294_1 inp).outcome = .undetermined ∧
    (evalLimitationSuspensionM294_1 inp).verdict.status = .undet := by
  simp [evalLimitationSuspensionM294_1, hStage, hAct, hUnk, Verdict.mkUndet]

/-- M10: `evalInterestAccrualM294_3` tum dallarda (rehinli alacaklar dahil) gecersiz takvim
    tarihini en basta reddeder ve `.undet` doner. -/
theorem m294_3_invalid_calendar_date_always_undet (inp : InterestAccrualInputM294_3)
    (hInv : isValidOptionalSimpleDate inp.definitiveMoratoriumDate = false ∨
            isValidOptionalSimpleDate inp.accrualDate = false) :
    (evalInterestAccrualM294_3 inp).verdict.status = .undet := by
  rcases hInv with h | h <;> simp [evalInterestAccrualM294_3, h, Verdict.mkUndet]

/-- M10 regresyon teoremi: rehinli alacakta dahi `2026-02-29` gecersiz tarihi `.sat` degil `.undet` doner. -/
theorem m294_3_secured_claim_invalid_feb29_2026_undet :
    (evalInterestAccrualM294_3 {
      moratoriumStage := some .definitive,
      isPledgedSecured := .yes,
      definitiveMoratoriumDate := some ⟨2026, 2, 1⟩,
      accrualDate := some ⟨2026, 2, 29⟩
    }).verdict.status = .undet := by
  decide

theorem m294_3_secured_claim_interest_not_stopped (inp : InterestAccrualInputM294_3)
    (hValD : isValidOptionalSimpleDate inp.definitiveMoratoriumDate = true)
    (hValA : isValidOptionalSimpleDate inp.accrualDate = true)
    (hStage : inp.moratoriumStage = some s)
    (hSec : inp.isPledgedSecured = .yes) :
    (evalInterestAccrualM294_3 inp).outcome = .accruesSecuredCarveOut ∧
    (evalInterestAccrualM294_3 inp).verdict.status = .sat := by
  simp [evalInterestAccrualM294_3, hValD, hValA, hStage, hSec, Verdict.mkSat]

theorem m294_3_unknown_security_status_undet (inp : InterestAccrualInputM294_3)
    (hValD : isValidOptionalSimpleDate inp.definitiveMoratoriumDate = true)
    (hValA : isValidOptionalSimpleDate inp.accrualDate = true)
    (hStage : inp.moratoriumStage = some s)
    (hUnk : inp.isPledgedSecured = .unknown) :
    (evalInterestAccrualM294_3 inp).verdict.status = .undet := by
  simp [evalInterestAccrualM294_3, hValD, hValA, hStage, hUnk, Verdict.mkUndet]

theorem m294_3_unsecured_temporary_distinguished_from_definitive (inp : InterestAccrualInputM294_3)
    (hValD : isValidOptionalSimpleDate inp.definitiveMoratoriumDate = true)
    (hValA : isValidOptionalSimpleDate inp.accrualDate = true)
    (hUnsec : inp.isPledgedSecured = .no)
    (hTemp : inp.moratoriumStage = some .temporary) :
    (evalInterestAccrualM294_3 inp).outcome = .accruesPendingDefinitiveMoratorium ∧
    (evalInterestAccrualM294_3 inp).verdict.status = .sat := by
  simp [evalInterestAccrualM294_3, hValD, hValA, hUnsec, hTemp, Verdict.mkSat]

theorem m294_3_unsecured_definitive_stops_interest (inp : InterestAccrualInputM294_3)
    (hUnsec : inp.isPledgedSecured = .no)
    (hDef : inp.moratoriumStage = some .definitive)
    (hDefD : inp.definitiveMoratoriumDate = some defD)
    (hAccD : inp.accrualDate = some accD)
    (hValD : isValidSimpleDate defD = true)
    (hValA : isValidSimpleDate accD = true)
    (hOnAfter : simpleDateLe defD accD = true)
    (hProjNo : inp.approvedConcordatAllowsInterest = .no) :
    (evalInterestAccrualM294_3 inp).outcome = .interestStopped ∧
    (evalInterestAccrualM294_3 inp).verdict.status = .viol := by
  simp [evalInterestAccrualM294_3, isValidOptionalSimpleDate,
    hUnsec, hDef, hDefD, hAccD, hValD, hValA, hOnAfter, hProjNo, Verdict.mkViol]

theorem m294_3_approved_project_allows_interest_defeater (inp : InterestAccrualInputM294_3)
    (hUnsec : inp.isPledgedSecured = .no)
    (hDef : inp.moratoriumStage = some .definitive)
    (hDefD : inp.definitiveMoratoriumDate = some defD)
    (hAccD : inp.accrualDate = some accD)
    (hValD : isValidSimpleDate defD = true)
    (hValA : isValidSimpleDate accD = true)
    (hOnAfter : simpleDateLe defD accD = true)
    (hProjYes : inp.approvedConcordatAllowsInterest = .yes) :
    (evalInterestAccrualM294_3 inp).outcome = .accruesByApprovedProject ∧
    (evalInterestAccrualM294_3 inp).verdict.status = .sat := by
  simp [evalInterestAccrualM294_3, isValidOptionalSimpleDate,
    hUnsec, hDef, hDefD, hAccD, hValD, hValA, hOnAfter, hProjYes, Verdict.mkSat]

theorem m294_3_unknown_project_clause_undet (inp : InterestAccrualInputM294_3)
    (hUnsec : inp.isPledgedSecured = .no)
    (hDef : inp.moratoriumStage = some .definitive)
    (hDefD : inp.definitiveMoratoriumDate = some defD)
    (hAccD : inp.accrualDate = some accD)
    (hValD : isValidSimpleDate defD = true)
    (hValA : isValidSimpleDate accD = true)
    (hOnAfter : simpleDateLe defD accD = true)
    (hProjUnk : inp.approvedConcordatAllowsInterest = .unknown) :
    (evalInterestAccrualM294_3 inp).verdict.status = .undet := by
  simp [evalInterestAccrualM294_3, isValidOptionalSimpleDate,
    hUnsec, hDef, hDefD, hAccD, hValD, hValA, hOnAfter, hProjUnk, Verdict.mkUndet]

theorem m294_6_temporary_definitive_equivalence (inp : FutureReceivableAssignmentInputM294_6) :
    evalFutureReceivableAssignmentM294_6 { inp with moratoriumStage := some .temporary } =
    evalFutureReceivableAssignmentM294_6 { inp with moratoriumStage := some .definitive } := by
  simp [evalFutureReceivableAssignmentM294_6]

/-- M6: Konkordatonun kesinlesmesi, IIK m. 294/6 kapsamindaki degerlendirmeyi degistirmez;
    hukumsuz mustakbel alacak devri `.concordatFinalized` evresinde `.sat` halini almaz. -/
theorem m294_6_definitive_finalized_equivalence (inp : FutureReceivableAssignmentInputM294_6) :
    evalFutureReceivableAssignmentM294_6 { inp with moratoriumStage := some .definitive } =
    evalFutureReceivableAssignmentM294_6 { inp with moratoriumStage := some .concordatFinalized } := by
  simp [evalFutureReceivableAssignmentM294_6]

/-- M6 ile daraltilmis teorem: muhletin verilmesinden kesin olarak sonraki takvim gununde
    (`simpleDateLt morD ariD = true`) dogan mustakbel alacagin devri hukumsuzdur (`.viol`). -/
theorem m294_6_future_receivable_pre_contract_during_or_post_arise_void
    (inp : FutureReceivableAssignmentInputM294_6)
    (hStage : inp.moratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hMorD : inp.moratoriumGrantDate = some morD)
    (hConD : inp.assignmentContractDate = some conD)
    (hAriD : inp.receivableAriseDate = some ariD)
    (hValM : isValidSimpleDate morD = true)
    (hValC : isValidSimpleDate conD = true)
    (hValA : isValidSimpleDate ariD = true)
    (hFut : inp.isFutureReceivableAssignment = .yes)
    (hPre : simpleDateLt conD morD = true)
    (hPost : simpleDateLt morD ariD = true) :
    (evalFutureReceivableAssignmentM294_6 inp).validity = .voidUnderM294_6 ∧
    (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .viol := by
  have hPostLe : simpleDateLe morD ariD = true := simpleDateLt_imp_le morD ariD hPost
  have hOrd : simpleDateLe conD ariD = true :=
    simpleDateLe_of_lt_le conD morD ariD hPre hPostLe
  cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalFutureReceivableAssignmentM294_6,
      isValidOptionalSimpleDate, Verdict.mkViol]

/-- M6 ayni gun teoremi: `receivableAriseDate = moratoriumGrantDate` oldugunda sonuc
    `sameDayOrder` alanina gore belirlenir (`.unknown` -> `.undet`, `.beforeMoratoriumOrder` ->
    `.sat`, `.afterMoratoriumOrder` -> `.viol`). -/
theorem m294_6_same_day_order_determines_validity
    (inp : FutureReceivableAssignmentInputM294_6)
    (hStage : inp.moratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hMorD : inp.moratoriumGrantDate = some morD)
    (hConD : inp.assignmentContractDate = some conD)
    (hAriD : inp.receivableAriseDate = some morD)
    (hValM : isValidSimpleDate morD = true)
    (hValC : isValidSimpleDate conD = true)
    (hFut : inp.isFutureReceivableAssignment = .yes)
    (hPre : simpleDateLt conD morD = true) :
    (inp.sameDayOrder = .unknown →
      (evalFutureReceivableAssignmentM294_6 inp).validity = .undetermined ∧
      (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .undet) ∧
    (inp.sameDayOrder = .beforeMoratoriumOrder →
      (evalFutureReceivableAssignmentM294_6 inp).validity = .validAroseBeforeMoratorium ∧
      (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .sat) ∧
    (inp.sameDayOrder = .afterMoratoriumOrder →
      (evalFutureReceivableAssignmentM294_6 inp).validity = .voidUnderM294_6 ∧
      (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .viol) := by
  have hOrd : simpleDateLe conD morD = true := simpleDateLt_imp_le conD morD hPre
  have hIrrefl : simpleDateLt morD morD = false := simpleDateLt_irrefl morD
  refine ⟨?_, ?_, ?_⟩ <;> intro hSdo <;>
    cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalFutureReceivableAssignmentM294_6,
      isValidOptionalSimpleDate, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- M6 regresyon teoremi 1: muhletin verilmesinden sonra (ertesi gun veya ayni gun karar sonrasi)
    dogan mustakbel alacak devri, konkordato kesinlestiginde (`.concordatFinalized`) de
    `.voidUnderM294_6` / `.viol` kalir. -/
theorem m294_6_voidness_persists_after_concordat_finalization :
    let resNextDay := evalFutureReceivableAssignmentM294_6 {
      moratoriumStage := some .concordatFinalized,
      moratoriumGrantDate := some ⟨2026, 5, 10⟩,
      assignmentContractDate := some ⟨2026, 3, 1⟩,
      receivableAriseDate := some ⟨2026, 5, 11⟩,
      isFutureReceivableAssignment := .yes
    }
    let resSameDayAfter := evalFutureReceivableAssignmentM294_6 {
      moratoriumStage := some .concordatFinalized,
      moratoriumGrantDate := some ⟨2026, 5, 10⟩,
      assignmentContractDate := some ⟨2026, 3, 1⟩,
      receivableAriseDate := some ⟨2026, 5, 10⟩,
      isFutureReceivableAssignment := .yes,
      sameDayOrder := .afterMoratoriumOrder
    }
    resNextDay.validity = .voidUnderM294_6 ∧ resNextDay.verdict.status = .viol ∧
    resSameDayAfter.validity = .voidUnderM294_6 ∧ resSameDayAfter.verdict.status = .viol := by
  decide

/-- M6 regresyon teoremi 2: ayni takvim gunu (`2026-05-10`) dogan mustakbel alacakta
    `sameDayOrder` bilinmiyorken (`.unknown`) `.undet`, `.beforeMoratoriumOrder` iken `.sat`,
    `.afterMoratoriumOrder` iken `.viol` donulur. -/
theorem m294_6_m6_regression_same_day_arise_order :
    let base : FutureReceivableAssignmentInputM294_6 := {
      moratoriumStage := some .temporary,
      moratoriumGrantDate := some ⟨2026, 5, 10⟩,
      assignmentContractDate := some ⟨2026, 3, 1⟩,
      receivableAriseDate := some ⟨2026, 5, 10⟩,
      isFutureReceivableAssignment := .yes
    }
    (evalFutureReceivableAssignmentM294_6 base).validity = .undetermined ∧
    (evalFutureReceivableAssignmentM294_6 base).verdict.status = .undet ∧
    (evalFutureReceivableAssignmentM294_6 { base with sameDayOrder := .beforeMoratoriumOrder }).validity =
      .validAroseBeforeMoratorium ∧
    (evalFutureReceivableAssignmentM294_6 { base with sameDayOrder := .beforeMoratoriumOrder }).verdict.status = .sat ∧
    (evalFutureReceivableAssignmentM294_6 { base with sameDayOrder := .afterMoratoriumOrder }).validity =
      .voidUnderM294_6 ∧
    (evalFutureReceivableAssignmentM294_6 { base with sameDayOrder := .afterMoratoriumOrder }).verdict.status = .viol := by
  decide

theorem m294_6_receivable_arose_before_moratorium_valid
    (inp : FutureReceivableAssignmentInputM294_6)
    (hStage : inp.moratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hMorD : inp.moratoriumGrantDate = some morD)
    (hConD : inp.assignmentContractDate = some conD)
    (hAriD : inp.receivableAriseDate = some ariD)
    (hValM : isValidSimpleDate morD = true)
    (hValC : isValidSimpleDate conD = true)
    (hValA : isValidSimpleDate ariD = true)
    (hFut : inp.isFutureReceivableAssignment = .yes)
    (hOrd : simpleDateLe conD ariD = true)
    (hPre : simpleDateLt conD morD = true)
    (hBeforeMor : simpleDateLe morD ariD = false) :
    (evalFutureReceivableAssignmentM294_6 inp).validity = .validAroseBeforeMoratorium ∧
    (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .sat := by
  have ⟨hLtAriMor, hNotLtMorAri⟩ := simpleDateLe_false_imp_lt_and_not_lt morD ariD hBeforeMor
  cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalFutureReceivableAssignmentM294_6,
      isValidOptionalSimpleDate, Verdict.mkSat]

theorem m294_6_invalid_date_undet (inp : FutureReceivableAssignmentInputM294_6)
    (hInv : isValidOptionalSimpleDate inp.moratoriumGrantDate = false ∨
            isValidOptionalSimpleDate inp.assignmentContractDate = false ∨
            isValidOptionalSimpleDate inp.receivableAriseDate = false) :
    (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .undet := by
  rcases hInv with h | h | h <;>
    simp [evalFutureReceivableAssignmentM294_6, h, Verdict.mkUndet]

theorem m294_6_inconsistent_chronology_undet (inp : FutureReceivableAssignmentInputM294_6)
    (hStage : inp.moratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hMorD : inp.moratoriumGrantDate = some morD)
    (hConD : inp.assignmentContractDate = some conD)
    (hAriD : inp.receivableAriseDate = some ariD)
    (hValM : isValidSimpleDate morD = true)
    (hValC : isValidSimpleDate conD = true)
    (hValA : isValidSimpleDate ariD = true)
    (hFut : inp.isFutureReceivableAssignment = .yes)
    (hBadOrd : simpleDateLe conD ariD = false) :
    (evalFutureReceivableAssignmentM294_6 inp).verdict.status = .undet := by
  cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalFutureReceivableAssignmentM294_6,
      isValidOptionalSimpleDate, Verdict.mkUndet]

/-! #### 6.D. Alt Sistem 3 (`2004 IIK m. 295` ve `7327/3`): Rehinli alacak takibi, muhafaza/satis yasagi ve satis izni -/

theorem m295_temporary_definitive_equivalence (r : ConcordatReading) (inp : PledgedClaimInputM295) :
    evalPledgedClaimM295 r { inp with moratoriumStage := some .temporary } =
    evalPledgedClaimM295 r { inp with moratoriumStage := some .definitive } := by
  cases inp.action <;> simp [evalPledgedClaimM295, MoratoriumStage.isMoratoriumActive]

theorem m295_1_initiate_foreclosure_defeats_stay (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .initiatePledgeForeclosureTracking) :
    (evalPledgedClaimM295 r inp).verdict.status = .sat ∧
    (evalPledgedClaimM295 r inp).disposition = .foreclosureTrackingPermittedM295_1 := by
  simp [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, Verdict.mkSat]

theorem m295_1_continue_foreclosure_defeats_stay (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .continuePledgeForeclosureTracking) :
    (evalPledgedClaimM295 r inp).verdict.status = .sat ∧
    (evalPledgedClaimM295 r inp).disposition = .foreclosureTrackingPermittedM295_1 := by
  simp [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, Verdict.mkSat]

theorem m295_1_custody_measure_always_prohibited (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .takeCustodyMeasure) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol ∧
    (evalPledgedClaimM295 r inp).disposition = .custodyProhibitedM295_1 := by
  simp [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, Verdict.mkViol]

theorem m295_1_sale_without_court_permission_always_prohibited
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hNoPerm : inp.courtPermissionGranted = .no) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol ∧
    (evalPledgedClaimM295 r inp).disposition = .saleProhibitedM295_1 := by
  simp only [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, hNoPerm,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.orAll, Verdict.andAll, List.foldl]
  cases r.regime <;>
    cases inp.notForeseenForEnterpriseUse <;> cases inp.assetDepreciatingInValue <;>
    cases inp.assetCostlyToPreserve <;> cases inp.commissionerOpinionObtained <;>
    cases inp.creditorsBoardConsentObtained <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

theorem m295_2_sale_without_commissioner_opinion_always_prohibited
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hNoComm : inp.commissionerOpinionObtained = .no) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol ∧
    (evalPledgedClaimM295 r inp).disposition = .saleProhibitedM295_1 := by
  simp only [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, hNoComm,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.orAll, Verdict.andAll, List.foldl]
  cases r.regime <;>
    cases inp.notForeseenForEnterpriseUse <;> cases inp.assetDepreciatingInValue <;>
    cases inp.assetCostlyToPreserve <;> cases inp.courtPermissionGranted <;>
    cases inp.creditorsBoardConsentObtained <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

theorem m295_2_sale_permitted_post_aym_with_any_ground
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hReg : r.regime = .postAym2024_10)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hComm : inp.commissionerOpinionObtained = .yes)
    (hCourt : inp.courtPermissionGranted = .yes)
    (hGround : inp.notForeseenForEnterpriseUse = .yes ∨
               inp.assetDepreciatingInValue = .yes ∨
               inp.assetCostlyToPreserve = .yes) :
    (evalPledgedClaimM295 r inp).verdict.status = .sat ∧
    (evalPledgedClaimM295 r inp).disposition = .salePermittedM295_2 := by
  simp only [evalPledgedClaimM295, hReg, hStage, hAct, hPledge, hAction, hComm, hCourt,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.orAll, List.foldl]
  rcases hGround with h | h | h
  all_goals
    rw [h]
    cases inp.notForeseenForEnterpriseUse <;> cases inp.assetDepreciatingInValue <;>
      cases inp.assetCostlyToPreserve <;>
      simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
        Verdict.mkUndet, statusAnd, statusOr]

theorem m295_2_sale_all_grounds_no_prohibited
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hNoA : inp.notForeseenForEnterpriseUse = .no)
    (hNoB : inp.assetDepreciatingInValue = .no)
    (hNoC : inp.assetCostlyToPreserve = .no) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol ∧
    (evalPledgedClaimM295 r inp).disposition = .saleProhibitedM295_1 := by
  simp only [evalPledgedClaimM295, hStage, hAct, hPledge, hAction, hNoA, hNoB, hNoC,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.orAll, Verdict.andAll, List.foldl]
  cases r.regime <;>
    cases inp.commissionerOpinionObtained <;> cases inp.courtPermissionGranted <;>
    cases inp.creditorsBoardConsentObtained <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

theorem m295_2_sale_all_grounds_unknown_undet
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hReg : r.regime = .postAym2024_10)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hComm : inp.commissionerOpinionObtained = .yes)
    (hCourt : inp.courtPermissionGranted = .yes)
    (hUnkA : inp.notForeseenForEnterpriseUse = .unknown)
    (hUnkB : inp.assetDepreciatingInValue = .unknown)
    (hUnkC : inp.assetCostlyToPreserve = .unknown) :
    (evalPledgedClaimM295 r inp).verdict.status = .undet ∧
    (evalPledgedClaimM295 r inp).disposition = .undetermined := by
  simp [evalPledgedClaimM295, hReg, hStage, hAct, hPledge, hAction, hComm, hCourt,
    hUnkA, hUnkB, hUnkC, triToGroundVerdict, Verdict.orAll, Verdict.and, Verdict.or,
    Verdict.mkSat, Verdict.mkUndet, statusAnd, statusOr]

theorem m295_2_sale_pre_aym_missing_board_consent_viol
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hReg : r.regime = .preAym2024_10Historical)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hPledge : inp.isValidPledgedClaim = .yes)
    (hAction : inp.action = some .sellPledgedAsset)
    (hNoBoard : inp.creditorsBoardConsentObtained = .no) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol := by
  simp only [evalPledgedClaimM295, hReg, hStage, hAct, hPledge, hAction, hNoBoard,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Verdict.orAll, Verdict.andAll, List.foldl]
  cases inp.notForeseenForEnterpriseUse <;> cases inp.assetDepreciatingInValue <;>
    cases inp.assetCostlyToPreserve <;> cases inp.commissionerOpinionObtained <;>
    cases inp.courtPermissionGranted <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

theorem m295_unknown_pledged_claim_status_undet
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hAction : inp.action = some a)
    (hUnk : inp.isValidPledgedClaim = .unknown) :
    (evalPledgedClaimM295 r inp).verdict.status = .undet := by
  simp [evalPledgedClaimM295, hStage, hAct, hAction, hUnk, Verdict.mkUndet]

theorem m295_not_pledged_claim_rejected
    (r : ConcordatReading) (inp : PledgedClaimInputM295)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hAction : inp.action = some a)
    (hNo : inp.isValidPledgedClaim = .no) :
    (evalPledgedClaimM295 r inp).verdict.status = .viol := by
  simp [evalPledgedClaimM295, hStage, hAct, hAction, hNo, Verdict.mkViol]

/-! #### 6.E. Alt Sistem 4 (`2004 IIK m. 297` ve AYM `E.2024/10, K.2024/97`, karar `4.4.2024`, RG `6 Haziran 2024`): Borclu islemleri ve usul sakatligi ayrimi -/

theorem m297_temporary_definitive_equivalence (r : ConcordatReading)
    (inp : DebtorTransactionInputM297) :
    evalDebtorTransactionM297 r { inp with moratoriumStage := some .temporary } =
    evalDebtorTransactionM297 r { inp with moratoriumStage := some .definitive } := by
  cases inp.txKind <;> simp [evalDebtorTransactionM297, MoratoriumStage.isMoratoriumActive]

theorem m297_2_core_tx_always_requires_court_permission
    (r : ConcordatReading) (k : DebtorTransactionKindM297)
    (hCore : k.isCoreRestrictedM297_2 = true) :
    k.requiresCourtPermission r = true := by
  cases k <;> simp_all [DebtorTransactionKindM297.isCoreRestrictedM297_2,
    DebtorTransactionKindM297.requiresCourtPermission]

/-- M5: Mahkeme izni olmadan yapilan kisitli islem kanunen hukumsuzdur (`voidUnderM297_2`). -/
theorem m297_2_without_court_permission_always_void
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hNoPerm : inp.courtPermissionGranted = .no) :
    (evalDebtorTransactionM297 r inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r inp).disposition = .voidUnderM297_2 := by
  simp [evalDebtorTransactionM297, hStage, hAct, hKind, hReq, hNoPerm, Verdict.mkViol]

/-- M5: Mahkeme izni verildigi halde komiser gorusu alinmadiysa islem kendiliginden hukumsuz
    (`voidUnderM297_2`) sayilmaz; mahkeme izni kararindaki usul sakatligi olarak ayrilir. -/
theorem m297_2_permitted_without_commissioner_opinion_procedural_defect_not_void
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hPerm : inp.courtPermissionGranted = .yes)
    (hNoComm : inp.commissionerOpinionObtained = .no) :
    (evalDebtorTransactionM297 r inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r inp).disposition = .courtProceduralDefectMissingCommissionerOpinion ∧
    (evalDebtorTransactionM297 r inp).disposition ≠ .voidUnderM297_2 := by
  simp only [evalDebtorTransactionM297, hStage, hAct, hKind, hReq, hPerm, hNoComm,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  cases r.regime <;> cases inp.creditorsBoardConsentObtained <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- M5: 6 Haziran 2024 oncesi tarihsel rejimde mahkeme izni ve komiser gorusu varken alacaklilar
    kurulu muvafakatinin eksikligi de `voidUnderM297_2` degil, tarihsel usul sakatligidir. -/
theorem m297_2_pre_aym_permitted_without_board_consent_procedural_defect_not_void
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hReg : r.regime = .preAym2024_10Historical)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hPerm : inp.courtPermissionGranted = .yes)
    (hComm : inp.commissionerOpinionObtained = .yes)
    (hNoBoard : inp.creditorsBoardConsentObtained = .no) :
    (evalDebtorTransactionM297 r inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r inp).disposition = .courtProceduralDefectPreAymMissingCreditorsBoardConsent ∧
    (evalDebtorTransactionM297 r inp).disposition ≠ .voidUnderM297_2 := by
  simp [evalDebtorTransactionM297, hReg, hStage, hAct, hKind, hReq, hPerm, hComm, hNoBoard,
    triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- M5 degismezi 1: `voidUnderM297_2` sonucu yalniz `courtPermissionGranted = .no` oldugunda uretilir. -/
theorem m297_2_void_disposition_implies_no_court_permission
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hVoid : (evalDebtorTransactionM297 r inp).disposition = .voidUnderM297_2) :
    inp.courtPermissionGranted = .no := by
  cases hms : inp.moratoriumStage <;> cases htk : inp.txKind
  · simp [evalDebtorTransactionM297, hms, htk] at hVoid
  · simp [evalDebtorTransactionM297, hms, htk] at hVoid
  · simp [evalDebtorTransactionM297, hms, htk] at hVoid
  · rename_i stage kind
    simp only [evalDebtorTransactionM297, hms, htk] at hVoid
    cases hact : stage.isMoratoriumActive
    · simp [hact] at hVoid
    · cases hreq : kind.requiresCourtPermission r
      · simp only [hact, hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVoid
        cases hsup : inp.underCommissionerSupervision <;>
          simp [hsup, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hVoid
      · simp only [hact, hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hVoid
        cases hcp : inp.courtPermissionGranted
        · cases hreg : r.regime <;>
            cases hco : inp.commissionerOpinionObtained <;>
            cases hcb : inp.creditorsBoardConsentObtained <;>
            simp_all [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol,
              Verdict.mkUndet, statusAnd]
        · rfl
        · simp [hcp] at hVoid

/-- M5 degismezi 2: usul sakatligi siniflandirmalari yalniz `courtPermissionGranted = .yes`
    bilindiginde uretilir; mahkeme izni `.unknown` iken asla kesin usul sakatligi verilmez. -/
theorem m297_2_procedural_defect_implies_court_permission_yes
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hProc : (evalDebtorTransactionM297 r inp).disposition = .courtProceduralDefectMissingCommissionerOpinion ∨
             (evalDebtorTransactionM297 r inp).disposition = .courtProceduralDefectPreAymMissingCreditorsBoardConsent) :
    inp.courtPermissionGranted = .yes := by
  cases hms : inp.moratoriumStage <;> cases htk : inp.txKind
  · simp [evalDebtorTransactionM297, hms, htk] at hProc
  · simp [evalDebtorTransactionM297, hms, htk] at hProc
  · simp [evalDebtorTransactionM297, hms, htk] at hProc
  · rename_i stage kind
    simp only [evalDebtorTransactionM297, hms, htk] at hProc
    cases hact : stage.isMoratoriumActive
    · simp [hact] at hProc
    · cases hreq : kind.requiresCourtPermission r
      · simp only [hact, hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProc
        cases hsup : inp.underCommissionerSupervision <;>
          simp [hsup, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hProc
      · simp only [hact, hreq, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hProc
        cases hcp : inp.courtPermissionGranted
        · rfl
        · simp [hcp] at hProc
        · simp [hcp] at hProc

/-- M5 evrensel teoremi: `courtPermissionGranted = .unknown` iken komiser gorusu veya tarihsel
    alacaklilar kurulu muvafakati `.no` olsa dahi kesin siniflandirma yapilmaz; `.undetermined`
    ve `.undet` donulur. -/
theorem m297_2_unknown_court_permission_always_undet
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hUnkPerm : inp.courtPermissionGranted = .unknown) :
    (evalDebtorTransactionM297 r inp).disposition = .undetermined ∧
    (evalDebtorTransactionM297 r inp).verdict.status = .undet := by
  simp [evalDebtorTransactionM297, hStage, hAct, hKind, hReq, hUnkPerm, Verdict.mkUndet]

/-- M5 regresyon teoremi: `courtPermissionGranted = .unknown` iken `commissionerOpinionObtained = .no`
    veya tarihsel `creditorsBoardConsentObtained = .no` verilse dahi sonuc `.undetermined` ve `.undet`
    olur (asla usul sakatligi uretilmez). -/
theorem m297_2_m5_regression_unknown_court_permission_never_procedural_defect :
    let postRes := evalDebtorTransactionM297 r_canonical2026 {
      moratoriumStage := some .definitive,
      txKind := some .grantPledge,
      courtPermissionGranted := .unknown,
      commissionerOpinionObtained := .no
    }
    let preRes := evalDebtorTransactionM297 r_historicalPreAym2024 {
      moratoriumStage := some .definitive,
      txKind := some .grantPledge,
      courtPermissionGranted := .unknown,
      commissionerOpinionObtained := .yes,
      creditorsBoardConsentObtained := .no
    }
    postRes.disposition = .undetermined ∧ postRes.verdict.status = .undet ∧
    preRes.disposition = .undetermined ∧ preRes.verdict.status = .undet := by
  decide

/-- AYM 4.4.2024, E.2024/10, K.2024/97 (RG 6 Haziran 2024) cekirdek teoremi: guncel 2026
    rejiminde (`postAym2024_10`) komiser gorusu ve mahkeme izni varsa alacaklilar kurulu
    muvafakati olmaksizin (`.no` veya `.unknown` dahi olsa) islem gecerlidir (`.sat`). -/
theorem m297_2_post_aym_2024_10_valid_without_creditors_board_consent
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hReg : r.regime = .postAym2024_10)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hPerm : inp.courtPermissionGranted = .yes)
    (hComm : inp.commissionerOpinionObtained = .yes) :
    (evalDebtorTransactionM297 r inp).verdict.status = .sat ∧
    (evalDebtorTransactionM297 r inp).creditorsBoardConsentRequired = false ∧
    (evalDebtorTransactionM297 r inp).disposition = .validPermittedM297_2 := by
  simp [evalDebtorTransactionM297, hReg, hStage, hAct, hKind, hReq, hPerm, hComm,
    triToGroundVerdict, Verdict.mkSat]

/-- Tarihsel 6 Haziran 2024 oncesi rejim teoremi: `preAym2024_10Historical` rejiminde mahkeme izni
    verildigi halde alacaklilar kurulu muvafakati `.no` ise komiser gorusu olsa dahi islem `.viol` olur. -/
theorem m297_2_pre_aym_historical_requires_creditors_board_consent
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hReg : r.regime = .preAym2024_10Historical)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hPerm : inp.courtPermissionGranted = .yes)
    (hNoBoard : inp.creditorsBoardConsentObtained = .no) :
    (evalDebtorTransactionM297 r inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r inp).creditorsBoardConsentRequired = true := by
  simp only [evalDebtorTransactionM297, hReg, hStage, hAct, hKind, hReq, hPerm, hNoBoard,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases inp.commissionerOpinionObtained <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

theorem m297_2_unknown_permission_or_opinion_never_sat
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hKind : inp.txKind = some k)
    (hReq : k.requiresCourtPermission r = true)
    (hUnk : inp.courtPermissionGranted = .unknown ∨ inp.commissionerOpinionObtained = .unknown) :
    (evalDebtorTransactionM297 r inp).verdict.status ≠ .sat := by
  simp only [evalDebtorTransactionM297, hStage, hAct, hKind, hReq,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hUnk with h | h
  all_goals
    rw [h]
    cases r.regime <;> cases inp.courtPermissionGranted <;>
      cases inp.commissionerOpinionObtained <;> cases inp.creditorsBoardConsentObtained <;>
      simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol,
        Verdict.mkUndet, statusAnd]

theorem m297_1_ordinary_course_under_supervision_sat
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hOrd : inp.txKind = some .ordinaryCourseBusiness)
    (hSup : inp.underCommissionerSupervision = .yes) :
    (evalDebtorTransactionM297 r inp).verdict.status = .sat ∧
    (evalDebtorTransactionM297 r inp).disposition = .validOrdinaryCourseM297_1 := by
  simp [evalDebtorTransactionM297, DebtorTransactionKindM297.requiresCourtPermission,
    hStage, hAct, hOrd, hSup, triToGroundVerdict, Verdict.mkSat]

theorem m297_1_ordinary_course_unknown_supervision_undet
    (r : ConcordatReading) (inp : DebtorTransactionInputM297)
    (hStage : inp.moratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hOrd : inp.txKind = some .ordinaryCourseBusiness)
    (hUnk : inp.underCommissionerSupervision = .unknown) :
    (evalDebtorTransactionM297 r inp).verdict.status = .undet := by
  simp [evalDebtorTransactionM297, DebtorTransactionKindM297.requiresCourtPermission,
    hStage, hAct, hOrd, hUnk, triToGroundVerdict, Verdict.mkUndet]

/-- Duyarlilik tanigi 1 (AYM 4.4.2024, E.2024/10, K.2024/97; RG 6 Haziran 2024 rejimi):
    komiser gorusu + mahkeme izni var, alacaklilar kurulu muvafakati yokken 2026 kanonik rejim
    `.sat`, 6.6.2024 oncesi tarihsel rejim `.viol` ve tarihsel usul sakatligi verir. -/
theorem m297_sensitivity_witness_aym_2024_10_regime :
    let inp : DebtorTransactionInputM297 := {
      moratoriumStage := some .definitive,
      txKind := some .immovableTransferOrEncumbrance,
      courtPermissionGranted := .yes,
      commissionerOpinionObtained := .yes,
      creditorsBoardConsentObtained := .no
    }
    (evalDebtorTransactionM297 r_canonical2026 inp).verdict.status = .sat ∧
    (evalDebtorTransactionM297 r_historicalPreAym2024 inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r_historicalPreAym2024 inp).disposition =
      .courtProceduralDefectPreAymMissingCreditorsBoardConsent := by
  decide

/-- Duyarlilik tanigi 2 (`strictBorderlineEnterpriseAsset`): sinirda isletme tasiniri devrinde
    komiser nezareti var ancak mahkeme izni yokken genis koruyucu okuma `.viol`, dar okuma `.sat` verir. -/
theorem m297_sensitivity_witness_borderline_enterprise_movable :
    let inp : DebtorTransactionInputM297 := {
      moratoriumStage := some .definitive,
      txKind := some .borderlineEnterpriseMovable,
      courtPermissionGranted := .no,
      commissionerOpinionObtained := .no,
      underCommissionerSupervision := .yes
    }
    (evalDebtorTransactionM297 r_canonical2026 inp).verdict.status = .viol ∧
    (evalDebtorTransactionM297 r_canonical2026NarrowAsset inp).verdict.status = .sat := by
  decide

/-! #### 6.F. Alt Sistem 5 (`6098 TBK m. 585` ve `m. 586`): Konkordato, iflas ve muteselsil kefalet -/

theorem tbk_m585_1_4_moratorium_defeats_simple_surety_discussion_defense
    (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true) :
    (evalSuretyRecourseM585 inp).verdict.status = .sat ∧
    (evalSuretyRecourseM585 inp).discussionDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).disposition = .directRecoursePermitted := by
  cases hBank : inp.principalDebtorBankrupt <;> cases s <;>
    simp_all [evalSuretyRecourseM585, MoratoriumStage.isMoratoriumActive, Verdict.mkSat]

theorem tbk_m585_2_moratorium_defeats_pledge_first_defense
    (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true) :
    let inpWithUnrealizedPledge : SuretyRecourseInputM585 := {
      inp with
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }
    (evalSuretyRecourseM585 inpWithUnrealizedPledge).verdict.status = .sat ∧
    (evalSuretyRecourseM585 inpWithUnrealizedPledge).pledgeFirstDefenseApplies = .no := by
  cases hBank : inp.principalDebtorBankrupt <;> cases s <;>
    simp_all [evalSuretyRecourseM585, MoratoriumStage.isMoratoriumActive, Verdict.mkSat]

/-- B2 (TBK m. 585/1-3 ve m. 585/2) bagimsiz iflas teoremi: `principalMoratoriumStage` ister
    `none` (bilinmiyor) ister `some .none` ister baska bir evre olsun, asil borclunun iflasi
    (`principalDebtorBankrupt = .yes`) adi kefalette hem tartisma def'ini hem de once rehnin
    paraya cevrilmesi def'ini bagimsiz olarak dusurur (`.sat`). -/
theorem tbk_m585_1_3_and_m585_2_bankruptcy_defeats_both_defenses
    (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hBankrupt : inp.principalDebtorBankrupt = .yes) :
    (evalSuretyRecourseM585 inp).verdict.status = .sat ∧
    (evalSuretyRecourseM585 inp).discussionDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).disposition = .directRecoursePermitted := by
  simp [evalSuretyRecourseM585, hSimple, hBankrupt, Verdict.mkSat]

/-- B2 regresyon teoremi 1: `principalMoratoriumStage := none` (bilinmiyor) ve paraya
    cevrilmemis rehin varken dahi `principalDebtorBankrupt := .yes` adi kefalette her iki
    def'i (`.no`, `.no`) kaldirir ve `.sat` uretir. -/
theorem tbk_m585_b2_regression_bankruptcy_with_unknown_moratorium_stage :
    let res := evalSuretyRecourseM585 {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := none,
      principalDebtorBankrupt := .yes,
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }
    res.verdict.status = .sat ∧
    res.discussionDefenseApplies = .no ∧
    res.pledgeFirstDefenseApplies = .no ∧
    res.disposition = .directRecoursePermitted := by
  decide

/-- B2 regresyon teoremi 2: muhletsiz (`some .none`) ve paraya cevrilmemis rehinli dosyada asil
    borclunun iflasi adi kefile dogrudan basvuruyu acar (`.sat`). -/
theorem tbk_m585_bankruptcy_with_unrealized_pledge_regression :
    let res := evalSuretyRecourseM585 {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := some .none,
      principalDebtorBankrupt := .yes,
      principalActuallyPursued := .no,
      otherM585_1DirectGround := .no,
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }
    res.verdict.status = .sat ∧
    res.discussionDefenseApplies = .no ∧
    res.pledgeFirstDefenseApplies = .no ∧
    res.disposition = .directRecoursePermitted := by
  decide

/-- B2 ayrim teoremi: iflas ve muhlet disindaki bir m. 585/1 hali (orn. Turkiye'de takibatin
    imkansizlasmasi) tartisma def'ini dusurse de m. 585/2 rehin def'ini tek basina dusurmez. -/
theorem tbk_m585_2_other_m585_1_ground_does_not_defeat_pledge_first_defense
    (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hNone : inp.principalMoratoriumStage = some .none)
    (hNotBankrupt : inp.principalDebtorBankrupt = .no)
    (hOther : inp.otherM585_1DirectGround = .yes)
    (hPledged : inp.claimAlsoSecuredByPledgeBeforeOrAtSurety = .yes)
    (hUnrealized : inp.pledgeAlreadyRealized = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).discussionDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .yes := by
  simp only [evalSuretyRecourseM585, hSimple, hNone, hNotBankrupt, hOther, hPledged, hUnrealized,
    Verdict.orAll, List.foldl]
  cases inp.principalActuallyPursued <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]

theorem tbk_m585_simple_surety_temporary_definitive_equivalence (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety) :
    evalSuretyRecourseM585 { inp with principalMoratoriumStage := some .temporary } =
    evalSuretyRecourseM585 { inp with principalMoratoriumStage := some .definitive } := by
  cases inp.principalDebtorBankrupt <;> simp [evalSuretyRecourseM585, hSimple]

theorem tbk_m585_1_no_moratorium_principal_not_pursued_viol (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hNone : inp.principalMoratoriumStage = some .none)
    (hNotBankrupt : inp.principalDebtorBankrupt = .no)
    (hNotPursued : inp.principalActuallyPursued = .no)
    (hNoOther : inp.otherM585_1DirectGround = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).discussionDefenseApplies = .yes := by
  simp only [evalSuretyRecourseM585, hSimple, hNone, hNotBankrupt, hNotPursued, hNoOther,
    Verdict.orAll, List.foldl]
  cases inp.claimAlsoSecuredByPledgeBeforeOrAtSurety <;> cases inp.pledgeAlreadyRealized <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]

/-- B2 ile guncellenen m. 585/2 teoremi: iflasin bulunmamasi (`principalDebtorBankrupt = .no`)
    acikca hipotez olarak eklenmistir. -/
theorem tbk_m585_2_no_moratorium_unrealized_pledge_viol (inp : SuretyRecourseInputM585)
    (hSimple : inp.suretyType = some .simpleSurety)
    (hNone : inp.principalMoratoriumStage = some .none)
    (hNotBankrupt : inp.principalDebtorBankrupt = .no)
    (hPledged : inp.claimAlsoSecuredByPledgeBeforeOrAtSurety = .yes)
    (hUnrealized : inp.pledgeAlreadyRealized = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .yes := by
  simp only [evalSuretyRecourseM585, hSimple, hNone, hNotBankrupt, hPledged, hUnrealized,
    Verdict.orAll, List.foldl]
  cases inp.principalActuallyPursued <;> cases inp.otherM585_1DirectGround <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]

theorem tbk_m585_3_deficiency_surety_moratorium_alone_insufficient (inp : SuretyRecourseInputM585)
    (hDef : inp.suretyType = some .deficiencySurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hAct : s.isMoratoriumActive = true)
    (hNoOther : inp.otherM585_3TriggerPresent = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).disposition = .blockedAwaitingConcordatFinalization := by
  cases s <;>
    simp_all [MoratoriumStage.isMoratoriumActive]
  all_goals
    simp only [evalSuretyRecourseM585, hDef, hStage, hNoOther]
    cases inp.contractRequiresPrincipalFirstInM585_3 <;>
      cases inp.principalActuallyPursued <;>
      simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

theorem tbk_m585_3_deficiency_surety_finalization_permits_recourse (inp : SuretyRecourseInputM585)
    (hDef : inp.suretyType = some .deficiencySurety)
    (hFin : inp.principalMoratoriumStage = some .concordatFinalized)
    (hNoClause : inp.contractRequiresPrincipalFirstInM585_3 = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .sat ∧
    (evalSuretyRecourseM585 inp).disposition = .directRecoursePermitted := by
  simp [evalSuretyRecourseM585, hDef, hFin, hNoClause, Verdict.and, Verdict.mkSat, statusAnd]

/-- M7: Acigi kapama kefaletinde sozlesme geregi once asil borcluya basvurma sarti varsa
    `otherM585_1DirectGround` veya `principalDebtorBankrupt` degil, yalniz `principalActuallyPursued`
    bu sarti karsilar. -/
theorem tbk_m585_3_deficiency_surety_contract_carve_out_blocks (inp : SuretyRecourseInputM585)
    (hDef : inp.suretyType = some .deficiencySurety)
    (hFin : inp.principalMoratoriumStage = some .concordatFinalized)
    (hClause : inp.contractRequiresPrincipalFirstInM585_3 = .yes)
    (hNotPursued : inp.principalActuallyPursued = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).disposition = .blockedByContractualPrincipalFirstClause := by
  simp [evalSuretyRecourseM585, hDef, hFin, hClause, hNotPursued,
    triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

theorem tbk_m585_3_deficiency_surety_contract_carve_out_ignores_other_m585_1_ground :
    let res := evalSuretyRecourseM585 {
      suretyType := some .deficiencySurety,
      principalMoratoriumStage := some .concordatFinalized,
      contractRequiresPrincipalFirstInM585_3 := .yes,
      principalActuallyPursued := .no,
      otherM585_1DirectGround := .yes,
      principalDebtorBankrupt := .yes
    }
    res.verdict.status = .viol ∧
    res.disposition = .blockedByContractualPrincipalFirstClause := by
  decide

theorem tbk_m585_3_deficiency_surety_unknown_contract_clause_undet (inp : SuretyRecourseInputM585)
    (hDef : inp.suretyType = some .deficiencySurety)
    (hFin : inp.principalMoratoriumStage = some .concordatFinalized)
    (hUnk : inp.contractRequiresPrincipalFirstInM585_3 = .unknown) :
    (evalSuretyRecourseM585 inp).verdict.status = .undet ∧
    (evalSuretyRecourseM585 inp).discussionDefenseApplies = .unknown := by
  simp [evalSuretyRecourseM585, hDef, hFin, hUnk, Verdict.and, Verdict.mkSat, Verdict.mkUndet,
    statusAnd, defenseTriOfVerdict]

/-- B3 (TBK m. 586/1-2): Muteselsil kefalette bilinmeyen olgularla dogrudan `.sat` uretilemez;
    `.undet` donulur. -/
theorem tbk_m586_joint_surety_unknown_prerequisites_undet :
    let res := evalSuretyRecourseM585 {
      suretyType := some .jointAndSeveralSurety,
      principalMoratoriumStage := some .none
    }
    res.verdict.status = .undet ∧
    res.pledgeFirstDefenseApplies = .unknown ∧
    res.disposition = .undetermined := by
  decide

/-- B3 (TBK m. 586/1): Muhlet, iflas, gecikme+ihtar ve acik odeme gucsuzlugu yokken muteselsil
    kefile dogrudan basvuru `.viol` ile engellenir. -/
theorem tbk_m586_1_joint_surety_missing_all_triggers_viol (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hNone : inp.principalMoratoriumStage = some .none)
    (hNoDelay : inp.principalDelayedAndNoticeIneffective = .no)
    (hNoInsolv : inp.principalManifestlyInsolvent = .no)
    (hNoBankrupt : inp.principalDebtorBankrupt = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).disposition = .blockedByJointSuretyM586Prerequisites := by
  simp only [evalSuretyRecourseM585, MoratoriumStage.hasMoratoriumBeenGranted,
    hJoint, hNone, hNoDelay, hNoInsolv, hNoBankrupt, Verdict.orAll, List.foldl]
  cases inp.securedByPossessoryMovableOrReceivablePledge <;>
    cases inp.pledgeAlreadyRealized <;> cases inp.judgeDeterminedPledgeInsufficient <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr]

/-- B3 (TBK m. 586/2): Muhlet ve iflas yokken teslime bagli tasinir/alacak rehni paraya
    cevrilmemis ve hakim yetersizlik tespiti yoksa muteselsil kefile basvuru engellenir. -/
theorem tbk_m586_2_joint_surety_unrealized_movable_pledge_viol (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hNone : inp.principalMoratoriumStage = some .none)
    (hNoBankrupt : inp.principalDebtorBankrupt = .no)
    (hMovPledge : inp.securedByPossessoryMovableOrReceivablePledge = .yes)
    (hNotRealized : inp.pledgeAlreadyRealized = .no)
    (hNoJudge : inp.judgeDeterminedPledgeInsufficient = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .yes ∧
    (evalSuretyRecourseM585 inp).disposition = .blockedByJointSuretyM586Prerequisites := by
  simp only [evalSuretyRecourseM585, MoratoriumStage.hasMoratoriumBeenGranted,
    hJoint, hNone, hNoBankrupt, hMovPledge, hNotRealized, hNoJudge, Verdict.orAll, List.foldl]
  cases inp.principalDelayedAndNoticeIneffective <;> cases inp.principalManifestlyInsolvent <;>
    simp [triToGroundVerdict, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]

/-- B3 (TBK m. 586/2): Konkordato mehli muteselsil kefalette `m. 586/2` tasinir/alacak rehni
    def'ini daima kaldirir (`pledgeFirstDefenseApplies = .no`). -/
theorem tbk_m586_2_moratorium_always_defeats_pledge_first_defense (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true) :
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .no := by
  cases hBank : inp.principalDebtorBankrupt <;> cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalSuretyRecourseM585,
      Verdict.mkSat, defenseTriOfVerdict]

/-- B3 ile daraltilmis TBK m. 586/1-2 teoremi: konkordato mehli `m. 586/2` rehin def'ini
    kaldirir; ayrica `m. 586/1` on kosullarindan biri (gecikme+ihtar, acik odeme gucsuzlugu
    veya kesin iflas) saglandiginda muteselsil kefile dogrudan basvuru serbesttir (`.sat`). -/
theorem tbk_m586_joint_surety_moratorium_permits_recourse (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hM586_1 : inp.principalDelayedAndNoticeIneffective = .yes ∨
               inp.principalManifestlyInsolvent = .yes ∨
               inp.principalDebtorBankrupt = .yes) :
    (evalSuretyRecourseM585 inp).verdict.status = .sat ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).disposition = .directRecoursePermitted := by
  rcases hM586_1 with hDelay | hInsolv | hBankrupt
  · cases hBank : inp.principalDebtorBankrupt <;> cases s <;>
      cases hIns : inp.principalManifestlyInsolvent <;>
      simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalSuretyRecourseM585,
        triToGroundVerdict, Verdict.orAll, Verdict.and, Verdict.or, Verdict.mkSat,
        Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]
  · cases hBank : inp.principalDebtorBankrupt <;> cases s <;>
      cases hDel : inp.principalDelayedAndNoticeIneffective <;>
      simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalSuretyRecourseM585,
        triToGroundVerdict, Verdict.orAll, Verdict.and, Verdict.or, Verdict.mkSat,
        Verdict.mkViol, Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]
  · simp [evalSuretyRecourseM585, hJoint, hBankrupt, Verdict.mkSat]

/-- B3 (TBK m. 586/1 vs m. 586/2): Konkordato mehli verilmis olsa dahi borclu iflas etmemisse
    ve `principalDelayedAndNoticeIneffective = .no` ile `principalManifestlyInsolvent = .no`
    bildirildiyse `m. 586/2` rehin def'i kalksa da `m. 586/1` nedeniyle sonuc `.viol` olur. -/
theorem tbk_m586_1_moratorium_without_delay_or_insolvency_viol (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hNotBankrupt : inp.principalDebtorBankrupt ≠ .yes)
    (hNoDelay : inp.principalDelayedAndNoticeIneffective = .no)
    (hNoInsolv : inp.principalManifestlyInsolvent = .no) :
    (evalSuretyRecourseM585 inp).verdict.status = .viol ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).disposition = .blockedByJointSuretyM586Prerequisites := by
  have hBeq : (inp.principalDebtorBankrupt == .yes) = false := beq_false_of_ne hNotBankrupt
  cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalSuretyRecourseM585,
      triToGroundVerdict, Verdict.orAll, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      statusAnd, statusOr, defenseTriOfVerdict]

/-- B3 (TBK m. 586/1 vs m. 586/2): Konkordato mehli varken borclu iflas etmemisse ve
    `principalDelayedAndNoticeIneffective = .no` iken `principalManifestlyInsolvent = .unknown`
    ise `m. 586/2` rehin def'i kalksa da `m. 586/1` nedeniyle sonuc `.undet` doner. -/
theorem tbk_m586_1_moratorium_unknown_insolvency_undet (inp : SuretyRecourseInputM585)
    (hJoint : inp.suretyType = some .jointAndSeveralSurety)
    (hStage : inp.principalMoratoriumStage = some s)
    (hGranted : s.hasMoratoriumBeenGranted = true)
    (hNotBankrupt : inp.principalDebtorBankrupt ≠ .yes)
    (hNoDelay : inp.principalDelayedAndNoticeIneffective = .no)
    (hUnkInsolv : inp.principalManifestlyInsolvent = .unknown) :
    (evalSuretyRecourseM585 inp).verdict.status = .undet ∧
    (evalSuretyRecourseM585 inp).pledgeFirstDefenseApplies = .no ∧
    (evalSuretyRecourseM585 inp).disposition = .undetermined := by
  have hBeq : (inp.principalDebtorBankrupt == .yes) = false := beq_false_of_ne hNotBankrupt
  cases s <;>
    simp_all [MoratoriumStage.hasMoratoriumBeenGranted, evalSuretyRecourseM585,
      triToGroundVerdict, Verdict.orAll, Verdict.and, Verdict.or, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd, statusOr, defenseTriOfVerdict]

/-- B3 regresyon teoremi: konkordato mehli muteselsil kefalette `m. 586/2` rehin def'ini
    kaldirir (`pledgeFirstDefenseApplies = .no`), ancak `m. 586/1` sartlari `.no` iken `.viol`,
    `principalManifestlyInsolvent = .unknown` iken `.undet`, `.yes` iken `.sat` doner. -/
theorem tbk_m586_b3_regression_moratorium_lifts_m586_2_only_not_m586_1 :
    let base : SuretyRecourseInputM585 := {
      suretyType := some .jointAndSeveralSurety,
      principalMoratoriumStage := some .temporary,
      principalDebtorBankrupt := .no,
      principalDelayedAndNoticeIneffective := .no,
      securedByPossessoryMovableOrReceivablePledge := .yes,
      pledgeAlreadyRealized := .no
    }
    let resNo := evalSuretyRecourseM585 { base with principalManifestlyInsolvent := .no }
    let resUnk := evalSuretyRecourseM585 { base with principalManifestlyInsolvent := .unknown }
    let resYes := evalSuretyRecourseM585 { base with principalManifestlyInsolvent := .yes }
    resNo.verdict.status = .viol ∧ resNo.pledgeFirstDefenseApplies = .no ∧
      resNo.disposition = .blockedByJointSuretyM586Prerequisites ∧
    resUnk.verdict.status = .undet ∧ resUnk.pledgeFirstDefenseApplies = .no ∧
      resUnk.disposition = .undetermined ∧
    resYes.verdict.status = .sat ∧ resYes.pledgeFirstDefenseApplies = .no ∧
      resYes.disposition = .directRecoursePermitted := by
  decide

/-- B3 (TBK m. 586/1-2): Gecikme + sonucsuz ihtar ve tasinir/alacak rehni yoklugu (veya hakim
    yetersizlik tespiti) halinde muteselsil kefile dogrudan basvuru serbesttir (`.sat`). -/
theorem tbk_m586_joint_surety_delay_or_judge_insufficiency_sat :
    (evalSuretyRecourseM585 {
      suretyType := some .jointAndSeveralSurety,
      principalMoratoriumStage := some .none,
      principalDelayedAndNoticeIneffective := .yes,
      securedByPossessoryMovableOrReceivablePledge := .no
    }).verdict.status = .sat ∧
    (evalSuretyRecourseM585 {
      suretyType := some .jointAndSeveralSurety,
      principalMoratoriumStage := some .none,
      principalManifestlyInsolvent := .yes,
      securedByPossessoryMovableOrReceivablePledge := .yes,
      pledgeAlreadyRealized := .no,
      judgeDeterminedPledgeInsufficient := .yes
    }).verdict.status = .sat := by
  decide

theorem tbk_m585_simple_vs_deficiency_contrast_under_moratorium :
    let simpleInp : SuretyRecourseInputM585 := {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := some .definitive,
      principalDebtorBankrupt := .no,
      principalActuallyPursued := .no,
      otherM585_1DirectGround := .no,
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }
    let defInp : SuretyRecourseInputM585 := {
      suretyType := some .deficiencySurety,
      principalMoratoriumStage := some .definitive,
      otherM585_3TriggerPresent := .no,
      contractRequiresPrincipalFirstInM585_3 := .no
    }
    (evalSuretyRecourseM585 simpleInp).verdict.status = .sat ∧
    (evalSuretyRecourseM585 defInp).verdict.status = .viol := by
  decide

theorem tbk_m585_no_moratorium_unknown_facts_undet :
    let res := evalSuretyRecourseM585 {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := some .none
    }
    res.verdict.status = .undet ∧
    res.discussionDefenseApplies = .unknown ∧
    res.pledgeFirstDefenseApplies = .unknown := by
  decide

/-! ### 7. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC40, muhafaza tedbiri): gecerli rehinli alacakta dahi muhafaza tedbiri
    IIK m. 295/1 uyarinca `.viol` ile yasaklanir. -/
example :
    let res := evalPledgedClaimM295 r_canonical2026 {
      moratoriumStage := some .definitive,
      action := some .takeCustodyMeasure,
      isValidPledgedClaim := .yes
    }
    res.verdict.status = .viol ∧ res.disposition = .custodyProhibitedM295_1 := by
  decide

/-- Pozitif ikiz (NC40, izinsiz satis): gecerli rehinli alacakta mahkeme izni olmadan satis
    IIK m. 295/1 uyarinca `.viol` ile yasaklanir. -/
example :
    let res := evalPledgedClaimM295 r_canonical2026 {
      moratoriumStage := some .temporary,
      action := some .sellPledgedAsset,
      isValidPledgedClaim := .yes,
      assetDepreciatingInValue := .yes,
      commissionerOpinionObtained := .yes,
      courtPermissionGranted := .no
    }
    res.verdict.status = .viol ∧ res.disposition = .saleProhibitedM295_1 := by
  decide

/-- Pozitif ikiz (NC41): asil borcluya gecici veya kesin konkordato muhleti verildiginde
    adi kefile dogrudan basvuru TBK m. 585/1-4 ve m. 585/2 uyarinca `.sat` sonucunu verir. -/
example :
    let res := evalSuretyRecourseM585 {
      suretyType := some .simpleSurety,
      principalMoratoriumStage := some .temporary,
      principalDebtorBankrupt := .no,
      principalActuallyPursued := .no,
      otherM585_1DirectGround := .no,
      claimAlsoSecuredByPledgeBeforeOrAtSurety := .yes,
      pledgeAlreadyRealized := .no
    }
    res.verdict.status = .sat ∧
    res.discussionDefenseApplies = .no ∧
    res.pledgeFirstDefenseApplies = .no := by
  decide

/-- IIK m. 294/2 (Bozucu #1), m. 308/c/son (Bozucu #3, 7327/7) ve 6183 kamu alacagi duman kontrolu. -/
example :
    (evalGeneralEnforcementM294 {
      moratoriumStage := some .temporary,
      claimCategory := some .firstRankPrivilegedM206,
      action := some .newSeizureTracking,
      firstRankPrivilegedVerified := .yes
    }).verdict.status = .sat ∧
    (evalGeneralEnforcementM294 {
      moratoriumStage := some .temporary,
      claimCategory := some .ordinaryUnsecured,
      action := some .newSeizureTracking,
      contractedPostTempMoratoriumWithCommissionerApproval := .yes,
      debtorInDefaultOnPostMoratoriumDebt := .yes
    }).verdict.status = .sat ∧
    (evalGeneralEnforcementM294 {
      moratoriumStage := some .temporary,
      claimCategory := some .publicReceivable6183,
      action := some .newPublic6183Tracking
    }).verdict.status = .viol := by
  decide

/-- IIK m. 294/6 mustakbel alacak devri duman kontrolu: muhletten once yapilan devir
    muhletten sonra dogan alacak icin `.viol` (hukumsuz) uretir. -/
example :
    (evalFutureReceivableAssignmentM294_6 {
      moratoriumStage := some .temporary,
      moratoriumGrantDate := some ⟨2026, 5, 10⟩,
      assignmentContractDate := some ⟨2026, 3, 1⟩,
      receivableAriseDate := some ⟨2026, 6, 15⟩,
      isFutureReceivableAssignment := .yes
    }).verdict.status = .viol := by
  decide

/-- IIK m. 295/2 (7327/3) + AYM 4.4.2024, E.2024/10, K.2024/97 (RG 6 Haziran 2024) duman kontrolu:
    kiymet dusumu + komiser gorusu + mahkeme izni ile 2026 kanonik rejimde alacaklilar kurulu
    muvafakati olmadan satis `.sat`. -/
example :
    (evalPledgedClaimM295 r_canonical2026 {
      moratoriumStage := some .definitive,
      action := some .sellPledgedAsset,
      isValidPledgedClaim := .yes,
      assetDepreciatingInValue := .yes,
      commissionerOpinionObtained := .yes,
      courtPermissionGranted := .yes,
      creditorsBoardConsentObtained := .no
    }).verdict.status = .sat := by
  decide

/-! ### Yarim gun arefe penceresi: erken son gunden sonra, arefeyi tatil sayan son gune
    kadar yapilan islem `.viol` degil `.undet` doner (28 Ekim 2026; 19 Mart 2026). -/

example :
    (evalM288DeadlineBound ⟨2026, 3, 12⟩ ⟨2026, 3, 19⟩).status = .sat ∧
    (evalM288DeadlineBound ⟨2026, 3, 12⟩ ⟨2026, 3, 23⟩).status = .undet ∧
    (evalM288DeadlineBound ⟨2026, 3, 12⟩ ⟨2026, 3, 24⟩).status = .viol := by
  decide

end TrLaw.Reasoning.ConcordatStayDefeasible

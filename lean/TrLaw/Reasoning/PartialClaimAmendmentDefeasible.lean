/-
  TrLaw/Reasoning/PartialClaimAmendmentDefeasible.lean
  6100 sayili Hukuk Muhakemeleri Kanunu (HMK m. 107/2, m. 109/1-3-4, m. 176/1-2,
  m. 177/1-2, m. 448/1), 16/7/2026 tarihli 7589 sayili Kanun (m. 19, m. 20,
  Gecici m. 1/10; RG 31 Temmuz 2026) ve 22/7/2020 tarihli 7251 sayili Kanun
  (m. 7, m. 18; RG 28 Temmuz 2020) uzerinde zamansal rejim gecisi, kismi dava ve
  bir defalik talep artirimi, eski HMK m. 107/2 talep belirlemesi, olagan ve
  bozma/kaldirma sonrasi islah, zamanasimi kesilme tarihi ayrimi ve iki
  alternatif yorum varsayimli koordinat modeli
  (Lean 4, sifir Mathlib, yalniz standart cekirdek aksiyomlari).

  Tasarim ilkeleri:
    - Tum sonuc-belirleyici `TriBool` ve `Option` olgu, taraf, asama, miktar
      artirimi ve kullanim gecmisi alanlari belirsiz varsayilan tasir
      (`.unknown` / `none`); eksik bilgi asla sessizce `.sat` veya sahte `.viol`
      uretmez.
    - Tum takvim tarihleri `1 <= d.year && TrLaw.TextReader.isValidCalendarDate`
      ile, kronolojik siralamalar ise saf sozlukbilimsel `(year, month, day)`
      karsilastirmasi (`lexDateLe` / `lexDateLt`) ile dogrulanir; 1970 oncesi
      tarihler dahil tum gecerli Miladi tarihlerde dogru calisir.
    - 7589/19-20 yururluk siniri kesin takvim tarihi olarak `⟨2026, 7, 31⟩`
      (31 Temmuz 2026) biciminde kodlanir:
        * `2026-07-31` ve sonrasinda acilan davalarda HMK m. 107 belirsiz alacak
          davasi mulgadir (`.viol`); HMK m. 109 kismi dava ve m. 109/4 bir
          defalik talep artirimi yururluktedir.
        * 7589 Gecici m. 1/10 uyarinca `2026-07-31` oncesinde acilan m. 107
          davalari, ayri bir derdestlik/kesinlesme kosulu aranmaksizin eski
          m. 107 rejimine tabi olmaya devam eder; derdestlik/kesinlesme durumu
          zamansal gecisten ayri olarak modellenir.
        * HMK m. 448/1 geregince yeni usul kurallari tamamlanmis usul islemlerini
          etkilememek kaydiyla derhal uygulanir; birlesik degerlendiriciye dogrudan
          baglanir ve celiskili zamanlama girdilerini `.undet` ile durdurur.
    - 7251/7 (HMK m. 107/2 iki haftalik kesin sure) ve 7251/18 (HMK m. 177/2
      bozma/kaldirma sonrasi islah) yururluk tarihi kesin olarak `⟨2020, 7, 28⟩`
      (28 Temmuz 2020) biciminde kodlanir: bu tarihten once bozma/kaldirma
      sonrasi islah, baglayici Yargitay IBBGK 4.2.1948 E.1944/10 K.1948/3 ve
      6.5.2016 E.2015/1 K.2016/1 kararlari uyarinca yasaktir (`.viol`).
    - Zamanasimi kesilme etkisi uc bagimsiz islem yolunda izlenir:
        * HMK m. 109/4 c. 2 (7589/20) talep artirimi: geriye etkili olarak dava
          tarihinden itibaren (`.retroactiveToOriginalFilingDate`).
        * 2026-07-31 oncesi eski HMK m. 107/2 (7251/7) belirsiz alacak davasinda
          bagimsiz talep belirlemesi: islah degildir, HMK m. 176/2 islah hakkini
          gerektirmez ve tuketmez, dava tarihinden itibaren geriye etkili olarak
          zamanasimini keser (`.retroactiveToOriginalFilingDate`).
        * Klasik HMK m. 176-177 islahla miktar artirimi: yalniz islah tarihinden
          itibaren (`.asOfAmendmentDate`).
      Sirali `.m109_4ThenIslah` sonucunda her iki islemin zamanasimi etkisi ayri
      alanlarda (`primaryPrescriptionEffect`, `secondaryPrescriptionEffect`) korunur.
    - Temmuz 2026'da yururluge giren HMK m. 109/4 ile HMK m. 176/2 iliskisi,
      yerlesik ictihat degil iki **alternatif yorum varsayimi**
      (`m109_4IncreaseIndependentOfM176Islah`: `.separateStatutoryRights` ve
      `.sharedBudget`) olarak parametrik bicimde temsil edilir.
-/

import TrLaw.TextReader
import TrLaw.Codes.Tatiller2429
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.PartialClaimAmendmentDefeasible

open TrLaw.Iyuk
open TrLaw.Reasoning.Verdict

/-! ### 1. Takvim tarihi dogrulamasi, saf sozlukbilimsel tarih sirasi ve yururluk esikleri -/

/-- Miladi takvim gecerliligi: yil en az `1` olmali ve ay/gun takvim kuralina uymalidir. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Saf sozlukbilimsel `(year, month, day)` tarih karsilastirmasi (`d₁ ≤ d₂`).
    1970 oncesi tarihlerde `daysBeforeYear` sinirina takilmaz. -/
def lexDateLe (d₁ d₂ : SimpleDate) : Bool :=
  if d₁.year != d₂.year then d₁.year < d₂.year
  else if d₁.month != d₂.month then d₁.month < d₂.month
  else d₁.day ≤ d₂.day

/-- Saf sozlukbilimsel `(year, month, day)` kesin kucukluk karsilastirmasi (`d₁ < d₂`). -/
def lexDateLt (d₁ d₂ : SimpleDate) : Bool :=
  if d₁.year != d₂.year then d₁.year < d₂.year
  else if d₁.month != d₂.month then d₁.month < d₂.month
  else d₁.day < d₂.day

/-- 22/7/2020 tarihli 7251 sayili Kanun m. 7 ile HMK m. 107/2'ye iki haftalik kesin sure
    eklenen tarihin yururlugu: 28 Temmuz 2020 (RG 31199). -/
def law7251M7EffectiveDate : SimpleDate := ⟨2020, 7, 28⟩

/-- 22/7/2020 tarihli 7251 sayili Kanun m. 18 ile HMK m. 177/2'nin (bozma/kaldirma
    sonrasi islah) yururluge girdigi tarih: 28 Temmuz 2020 (RG 31199). -/
def law7251M18EffectiveDate : SimpleDate := ⟨2020, 7, 28⟩

/-- 16/7/2026 tarihli 7589 sayili Kanunun HMK m. 107'yi yururlukten kaldiran (m. 19)
    ve HMK m. 109/4'u ekleyen (m. 20) hukumlerinin yururluk tarihi: 31 Temmuz 2026. -/
def law7589CutoffDate : SimpleDate := ⟨2026, 7, 31⟩

/-- 6100 sayili HMK'nin yururluk tarihi: 1 Ekim 2011 (m. 451). Daha once acilan davalarda
    1086 sayili Kanun donemine ait gecis sorunlari bu modelde degildir (`.undet`). -/
def hmk6100EffectiveDate : SimpleDate := ⟨2011, 10, 1⟩

/-! ### 2. Temmuz 2026 hukmu icin alternatif yorum varsayimlari (`PartialAmendmentReading`) -/

/-- Temmuz 2026 tarihli 7589/20 ile yeni eklenen HMK m. 109/4 bir defalik talep artirimi
    ile HMK m. 176/2 bir defalik islah hakki arasindaki iliskiye dair iki
    **alternatif yorum varsayimi** (yerlesik yargi uygulamasi degil, acik yorum koordinati). -/
inductive AmendmentBudgetReading where
  /-- Alternatif yorum varsayimi 1 (ayri kanuni haklar): HMK m. 109/4 ve HMK m. 176/2
      birbirinden bagimsiz haklardir; birinin kullanilmasi digerini tuketmez. -/
  | separateStatutoryRights
  /-- Alternatif yorum varsayimi 2 (ortak butce): ayni taraf icin m. 109/4 talep
      artirimi ile m. 176/2 islah ayni tek defalik degisiklik butcesini paylasir. -/
  | sharedBudget
  deriving DecidableEq, Repr

/-- Yeni Temmuz 2026 duzenlemesine iliskin parametrik alternatif yorum varsayimi koordinati. -/
structure PartialAmendmentReading where
  /-- Alternatif yorum varsayimlari:
      `true` (`.separateStatutoryRights`): HMK m. 109/4 talep artirimi ile HMK m. 176/2
      islah hakki ayri haklar sayilir.
      `false` (`.sharedBudget`): ayni tarafin m. 109/4 talep artirimi ile m. 176/2
      islah hakki ortak tek defalik butce sayilir. -/
  m109_4IncreaseIndependentOfM176Islah : Bool
  deriving DecidableEq, Repr

def PartialAmendmentReading.budgetMode (r : PartialAmendmentReading) : AmendmentBudgetReading :=
  if r.m109_4IncreaseIndependentOfM176Islah then .separateStatutoryRights else .sharedBudget

/-- Alternatif yorum varsayimi 1: ayri kanuni haklar (`m. 109/4` ve `m. 176/2` bagimsiz). -/
def r_separateRights : PartialAmendmentReading := ⟨true⟩

/-- Alternatif yorum varsayimi 2: ortak butce (`m. 109/4` kullanimi ayni tarafin `m. 176/2`
    butcesini tuketir). -/
def r_sharedBudget : PartialAmendmentReading := ⟨false⟩

/-- Tum alternatif yorum varsayimlarinin deterministik listesi (`2` varsayim). -/
def allPartialAmendmentReadings : List PartialAmendmentReading :=
  [r_separateRights, r_sharedBudget]

/-! ### 3. Taraf kimligi ve paylasilan usuli gecmis (`ActingParty`, `PartyProceduralHistory`) -/

/-- Usul islemini gerceklestiren taraf sifati (`HMK m. 176/1-2` her taraf icin ayridir;
    `HMK m. 109/4` davacinin talep artirimi hakkidir). -/
inductive ActingParty where
  | plaintiff
  | defendant
  deriving DecidableEq, Repr

/-- Bir tarafin ayni davadaki onceki HMK m. 176/2 islah ve HMK m. 109/4 artirim gecmisi.
    Varsayilan degerler bilerek belirsizdir (`none` / `.unknown`); eksik gecmis asla
    sessizce `0` veya `.no` kabul edilmez. -/
structure PartyProceduralHistory where
  priorIslahCount     : Option Nat := none
  priorM109_4Increase : TriBool := .unknown
  deriving DecidableEq, Repr

/-! ### 4. Alt Sistem 1: Zamansal rejim gecisi (`HMK m. 107`, `7589 Gecici m. 1/10`, `HMK m. 448/1`) -/

/-- Davanin acilis bicimi. -/
inductive ActionFilingForm where
  /-- 6100 HMK m. 107 belirsiz alacak davasi (7589/19 ile 31.07.2026'da mulga). -/
  | unquantifiedM107
  /-- 6100 HMK m. 109 kismi dava (7589/20 ile m. 109/4 eklendi). -/
  | partialM109
  /-- Tam eda veya diger mutad dava. -/
  | fullClaim
  deriving DecidableEq, Repr

/-- Derdestlik / kesinlesme durumu (7589 Gecici m. 1/10 zamansal gecisinden ayri usuli kayit). -/
inductive ProceduralFinalityStatus where
  | pendingActionOpen
  | finalizedNoPendingLitigation
  | finalityStatusUnknown
  deriving DecidableEq, Repr

/-- Ayri derdestlik/kesinlesme siniflandiricisi: `7589 Gecici m. 1/10` gecis kosulu degildir. -/
def evalProceduralFinality (pendingStatus : TriBool) : ProceduralFinalityStatus :=
  match pendingStatus with
  | .yes     => .pendingActionOpen
  | .no      => .finalizedNoPendingLitigation
  | .unknown => .finalityStatusUnknown

/-- Zamansal rejim gecisi girdisi. -/
structure TemporalRegimeInput where
  /-- Davanin acildigi takvim tarihi. -/
  filingDate                   : SimpleDate
  /-- Incelenen islem veya degerlendirme tarihi (`filingDate <= evaluationDate`). -/
  evaluationDate               : SimpleDate
  /-- Davanin acilis bicimi. -/
  filingForm                   : ActionFilingForm
  /-- Derdestlik bilgisi (ayri usuli kayit; 7589 Gecici m. 1/10 zamansal uygulanabilirlik
      kosulu degildir, yalniz ayri kesinlesme incelemesinde kullanilir). -/
  pendingAtCutoff              : TriBool := .unknown
  /-- HMK m. 448/1: incelenen usul islemi 31.07.2026 yururluk sinirindan once tamamlandi mi?
      Sinir tarihinde veya sonrasinda acilan davalarda/islemlerde `.yes` verilmesi
      kronolojik celiski sayilir ve `.undet` doner. -/
  actCompletedBefore7589Cutoff : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Zamansal rejim sonucu etiketi. -/
inductive TemporalRegimeDisposition where
  | invalidDateOrChronology
  | pre7589LegacyM107Allowed
  | pre7589PartialM109LegacyPhase
  | pre7589PartialM109ImmediateM448
  /-- 31.07.2026 oncesi kismi dava, sinir tarihinde artik derdest degil: m. 109/4 acilmaz. -/
  | pre7589PartialM109NoLongerPending
  | pre7589FullClaim
  | post7589M107Repealed
  | post7589PartialM109WithM109_4
  | post7589FullClaim
  deriving DecidableEq, Repr

/-- Zamansal rejim degerlendirme kaydi. -/
structure TemporalRegimeResult where
  disposition       : TemporalRegimeDisposition
  legacyM107Allowed : Bool
  m109_4Available   : Bool
  verdict           : Verdict
  deriving DecidableEq

/-- 7589/19-20 ve Gecici m. 1/10 ile HMK m. 448/1 zamansal rejim degerlendiricisi.
    31.07.2026 oncesi acilan kismi davada m. 109/4 (m. 448/1 derhal uygulanma) yalniz dava hala
    derdestse aciktir; `pendingAtCutoff = .no` ise kapalidir.
    7589 Gecici m. 1/10 geregince `2026-07-31` oncesinde acilan belirsiz alacak davalari
    (`lexDateLt filingDate ⟨2026, 7, 31⟩`), `pendingAtCutoff` alanindan bagimsiz olarak
    eski `m. 107` rejimine tabi olmaya devam eder. -/
def evalTemporalRegime (inp : TemporalRegimeInput) : TemporalRegimeResult :=
  if !(isValidSimpleDate inp.filingDate && isValidSimpleDate inp.evaluationDate) then
    { disposition := .invalidDateOrChronology
      legacyM107Allowed := false
      m109_4Available := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_temporal_invalid_calendar_date") }
  else if !lexDateLe inp.filingDate inp.evaluationDate then
    { disposition := .invalidDateOrChronology
      legacyM107Allowed := false
      m109_4Available := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_temporal_evaluation_before_filing") }
  else if lexDateLe law7589CutoffDate inp.filingDate then
    match inp.filingForm with
    | .unquantifiedM107 =>
        { disposition := .post7589M107Repealed
          legacyM107Allowed := false
          m109_4Available := false
          verdict := Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19" }
    | .partialM109 =>
        { disposition := .post7589PartialM109WithM109_4
          legacyM107Allowed := false
          m109_4Available := true
          verdict := Verdict.mkSat }
    | .fullClaim =>
        { disposition := .post7589FullClaim
          legacyM107Allowed := false
          m109_4Available := false
          verdict := Verdict.mkSat }
  else
    match inp.filingForm with
    | .unquantifiedM107 =>
        { disposition := .pre7589LegacyM107Allowed
          legacyM107Allowed := true
          m109_4Available := false
          verdict := Verdict.mkSat }
    | .partialM109 =>
        if lexDateLt inp.evaluationDate law7589CutoffDate then
          { disposition := .pre7589PartialM109LegacyPhase
            legacyM107Allowed := false
            m109_4Available := false
            verdict := Verdict.mkSat }
        else if inp.pendingAtCutoff == .no then
          { disposition := .pre7589PartialM109NoLongerPending
            legacyM107Allowed := false
            m109_4Available := false
            verdict := Verdict.mkSat }
        else
          { disposition := .pre7589PartialM109ImmediateM448
            legacyM107Allowed := false
            m109_4Available := true
            verdict := Verdict.mkSat }
    | .fullClaim =>
        { disposition := .pre7589FullClaim
          legacyM107Allowed := false
          m109_4Available := false
          verdict := Verdict.mkSat }

/-- HMK m. 448/1 derhal uygulanma ve tamamlanmis usul islemlerinin korunmasi girdisi. -/
structure HmkM448ActInput where
  filingDate             : SimpleDate
  proceduralActDate      : SimpleDate
  amendmentEffectiveDate : SimpleDate := law7589CutoffDate
  /-- Usul islemi kanun degisikliginin yururlugunden once tamamlandi mi? -/
  actCompletedBeforeCut  : TriBool := .unknown
  deriving DecidableEq, Repr

/-- HMK m. 448/1 sonucu etiketi. -/
inductive HmkM448Outcome where
  | invalidDateOrChronology
  | completedActPreservedUnderPriorRule
  | newProceduralRuleAppliesImmediately
  | undeterminedCompletionStatus
  deriving DecidableEq, Repr

/-- HMK m. 448/1 degerlendirme kaydi. -/
structure HmkM448Result where
  outcome                   : HmkM448Outcome
  priorCompletedActIntact   : Bool
  newRuleAppliesImmediately : Bool
  verdict                   : Verdict
  deriving DecidableEq

/-- 6100 HMK m. 448/1 degerlendiricisi:
    yeni usul hukumleri tamamlanmis islemleri etkilememek kaydiyla derhal uygulanir.
    Yururluk tarihinde veya sonrasinda yapilan bir islem (ya da sinir sonrasinda acilan
    bir davadaki islem) icin `actCompletedBeforeCut = .yes` verilmesi kronolojik celiski
    sayilir ve `.invalidDateOrChronology` / `.undet` doner. -/
def evalHmkM448ProceduralAct (inp : HmkM448ActInput) : HmkM448Result :=
  if !(isValidSimpleDate inp.filingDate &&
       isValidSimpleDate inp.proceduralActDate &&
       isValidSimpleDate inp.amendmentEffectiveDate) then
    { outcome := .invalidDateOrChronology
      priorCompletedActIntact := false
      newRuleAppliesImmediately := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m448_1_invalid_calendar_date") }
  else if !lexDateLe inp.filingDate inp.proceduralActDate then
    { outcome := .invalidDateOrChronology
      priorCompletedActIntact := false
      newRuleAppliesImmediately := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m448_1_act_before_filing") }
  else if lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate then
    if inp.actCompletedBeforeCut == .yes then
      { outcome := .invalidDateOrChronology
        priorCompletedActIntact := false
        newRuleAppliesImmediately := false
        verdict := Verdict.mkUndet (.missingFact "hmk6100_m448_1_contradictory_completed_before_cutoff") }
    else
      { outcome := .newProceduralRuleAppliesImmediately
        priorCompletedActIntact := false
        newRuleAppliesImmediately := true
        verdict := Verdict.mkSat }
  else
    match inp.actCompletedBeforeCut with
    | .yes =>
        { outcome := .completedActPreservedUnderPriorRule
          priorCompletedActIntact := true
          newRuleAppliesImmediately := false
          verdict := Verdict.mkSat }
    | .no =>
        { outcome := .newProceduralRuleAppliesImmediately
          priorCompletedActIntact := false
          newRuleAppliesImmediately := true
          verdict := Verdict.mkSat }
    | .unknown =>
        { outcome := .undeterminedCompletionStatus
          priorCompletedActIntact := false
          newRuleAppliesImmediately := false
          verdict := Verdict.mkUndet (.missingFact "hmk6100_m448_1_act_completion_unknown") }

/-! ### 5. Alt Sistem 2: Kismi dava ve 2026 bir defalik talep artirimi (`HMK m. 109/1, 3, 4`) -/

/-- Kismi dava acildiginda kalan kisim uzerindeki feragat durumu (`HMK m. 109/3`). -/
inductive RemainderWaiverStatus where
  | preservedNoImpliedWaiver
  | expresslyWaivedAtFiling
  | waiverFactUnknown
  | invalidDate
  deriving DecidableEq, Repr

/-- Kismi dava acma temel girdisi (`HMK m. 109/1 & m. 109/3`). -/
structure PartialActionFilingInput where
  filingDate            : SimpleDate
  /-- HMK m. 109/1: talep konusu niteligi itibariyla bolunebilir mi? -/
  claimDivisible        : TriBool := .unknown
  /-- HMK m. 109/3: dava acilirken talep konusunun kalan kismindan acikca feragat edildi mi? -/
  expressWaiverAtFiling : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Kismi dava acma degerlendirme sonucu. -/
structure PartialActionFilingResult where
  remainderStatus : RemainderWaiverStatus
  remainderWaived : Bool
  verdict         : Verdict
  deriving DecidableEq

/-- 6100 HMK m. 109/1 (bolunebilirlik) ve m. 109/3 (zimni feragat yoklugu) degerlendiricisi.
    Kayit: eski m. 109/2 (miktari belli alacakta kismi dava yasagi) 6644 sayili Kanunla
    (RG 11.04.2015) kaldirilmistir; kaldirma derdest davalara da derhal uygulandigi
    gorusu benimsendiginden eski yasak icin ayri bir kural yoktur. HMK'nin yururlugunden
    (01.10.2011) once acilan davalar `.undet` kalir. -/
def evalPartialActionFilingM109 (inp : PartialActionFilingInput) : PartialActionFilingResult :=
  if !isValidSimpleDate inp.filingDate then
    { remainderStatus := .invalidDate
      remainderWaived := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m109_invalid_filing_date") }
  else if !lexDateLe hmk6100EffectiveDate inp.filingDate then
    { remainderStatus := .waiverFactUnknown
      remainderWaived := false
      verdict := Verdict.mkUndet (.missingFact "hmk6100_yururluk_oncesi_dava_2011_10_01") }
  else
    let vDiv : Verdict :=
      match inp.claimDivisible with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "hmk6100_m109_1_claim_not_divisible"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_1_claim_divisibility_unknown")
    let (remStatus, remWaived, vWaiver) : RemainderWaiverStatus × Bool × Verdict :=
      match inp.expressWaiverAtFiling with
      | .no      => (.preservedNoImpliedWaiver, false, Verdict.mkSat)
      | .yes     => (.expresslyWaivedAtFiling, true, Verdict.mkSat)
      | .unknown => (.waiverFactUnknown, false,
                      Verdict.mkUndet (.missingFact "hmk6100_m109_3_express_waiver_unknown"))
    { remainderStatus := remStatus
      remainderWaived := remWaived
      verdict := Verdict.and vDiv vWaiver }

/-- Artirilan kisim icin zamanasiminin kesilme tarihi etkisi:
    - HMK m. 109/4 c. 2 (7589/20) talep artirimi: geriye etkili olarak dava tarihinden itibaren.
    - 2026-07-31 oncesi eski HMK m. 107 belirsiz alacak davasinda talep artirimi/belirlemesi:
      dava acilisi tum alacak icin zamanasimini kestiginden dava tarihinden itibaren.
    - Klasik kismi davada HMK m. 176-177 islahla miktar artirimi: islah tarihinde. -/
inductive PrescriptionInterruptionEffect where
  | retroactiveToOriginalFilingDate (filingDate : SimpleDate)
  | asOfAmendmentDate (amendmentDate : SimpleDate)
  | notApplicableNoClaimIncrease
  | noneNotEstablished
  deriving DecidableEq, Repr

/-- 6100 HMK m. 109/4 (Ek: 16/7/2026 - 7589/20 md.) bir defalik talep artirimi girdisi. -/
structure M109_4IncreaseInput where
  /-- Islemi yapan taraf (HMK m. 109/4 yalniz davacinin talep artirimi hakkidir;
      varsayilan `none`, taraf belirtilmeden artirim asla `.sat` olmaz). -/
  party                       : Option ActingParty := none
  filingDate                  : SimpleDate
  increaseDate                : SimpleDate
  /-- Acilan dava HMK m. 109 kapsaminda bir kismi dava mi? -/
  isPartialAction             : TriBool := .unknown
  /-- HMK m. 109/1: talep konusu bolunebilir mi? -/
  claimDivisible              : TriBool := .unknown
  /-- HMK m. 109/3: dava acilirken kalan kisimdan acikca feragat edilmis mi? -/
  expressWaiverAtFiling       : TriBool := .unknown
  /-- HMK m. 307-311: dava acildiktan sonra kalan kisimdan feragat edildi mi? Feragat acik irade
      beyani gerektirdiginden (m. 309) varsayilan "boyle bir beyan yok"tur. -/
  remainderWaivedAfterFiling  : TriBool := .no
  /-- HMK m. 109/4: tahkikat sona ermis mi? (Sona ermeden once artirilabilir.) -/
  investigationClosed         : TriBool := .unknown
  /-- Davali iddianin genisletilmesine acik muvafakat verdi mi?
      (HMK m. 109/4 geregince muvafakat ARANMAZ; `.no` veya `.unknown` olmasi sonucu bozmaz.) -/
  defendantConsentToExpansion : TriBool := .unknown
  /-- HMK m. 109/4: ayni davada bu bir defalik talep artirimi daha once kullanildi mi?
      Varsayilan `.unknown`; eksik bilgi asla sessizce `.no` sayilmaz. -/
  priorM109_4IncreaseUsed     : TriBool := .unknown
  /-- Ayni taraf daha once HMK m. 176 kapsaminda kac kez islah yapti? (`none`: bilinmiyor.) -/
  priorIslahCountByParty      : Option Nat := none
  deriving DecidableEq, Repr

/-- `M109_4IncreaseInput` icinden tarafin paylasilan usuli gecmis kaydini cikarir. -/
def M109_4IncreaseInput.partyHistory (inp : M109_4IncreaseInput) : PartyProceduralHistory :=
  { priorIslahCount := inp.priorIslahCountByParty
    priorM109_4Increase := inp.priorM109_4IncreaseUsed }

/-- HMK m. 109/4 talep artirimi sonucu. -/
structure M109_4IncreaseResult where
  exemptFromExpansionProhibition : Bool
  prescriptionEffect             : PrescriptionInterruptionEffect
  verdict                        : Verdict
  deriving DecidableEq

/-- HMK m. 109/4 maddi ve usuli kosullar listesi. -/
def m109_4Checks (r : PartialAmendmentReading) (inp : M109_4IncreaseInput) : List Verdict :=
  [ (if lexDateLe law7589CutoffDate inp.increaseDate then
        Verdict.mkSat
      else
        Verdict.mkViol "hmk6100_m109_4_not_in_force_before_2026_07_31"),
    (match inp.party with
      | some .plaintiff => Verdict.mkSat
      | some .defendant => Verdict.mkViol "hmk6100_m109_4_claim_increase_requires_plaintiff"
      | none            => Verdict.mkUndet (.missingFact "hmk6100_m109_4_acting_party_unknown")),
    (match inp.isPartialAction with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "hmk6100_m109_4_requires_partial_action"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_4_partial_action_status_unknown")),
    (match inp.claimDivisible with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "hmk6100_m109_1_claim_not_divisible"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_1_claim_divisibility_unknown")),
    (match inp.expressWaiverAtFiling with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m109_3_remainder_expressly_waived"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_3_express_waiver_unknown")),
    (match inp.remainderWaivedAfterFiling with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m307_311_remainder_waived_after_filing"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m307_311_later_waiver_unknown")),
    (match inp.priorM109_4IncreaseUsed with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m109_4_second_increase_prohibited"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_4_prior_increase_usage_unknown")),
    (match inp.investigationClosed with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m109_4_investigation_already_closed"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m109_4_investigation_phase_unknown")),
    (if r.m109_4IncreaseIndependentOfM176Islah then
        Verdict.mkSat
      else
        match inp.priorIslahCountByParty with
        | none         => Verdict.mkUndet (.missingFact "hmk6100_m109_4_prior_islah_count_unknown_shared_reading")
        | some 0       => Verdict.mkSat
        | some (_ + 1) => Verdict.mkViol "hmk6100_m109_4_budget_consumed_by_prior_m176_shared_reading") ]

/-- 6100 HMK m. 109/1, 3, 4 (Ek: 16/7/2026 - 7589/20 md.) talep artirimi degerlendiricisi.
    Acik kalan sorular (model bir cozum iddia etmez):
    - 31.07.2026 oncesi acilan davada, kalan kisim bakimindan zamanasimi bu tarihten once
      dolmussa sonradan yapilan artirimin dava tarihine geriye yuruyup yurumeyecegi
      tartismalidir; model m. 109/4 c. 2 metnini uygular.
    - Bozma veya kaldirma sonrasi artirim bakimindan m. 109/4'te, m. 177/2 c. 2'deki usuli
      kazanilmis hak kaydinin karsiligi yoktur; model bu kaydi aramaz. -/
def evalM109_4ClaimIncrease (r : PartialAmendmentReading) (inp : M109_4IncreaseInput) :
    M109_4IncreaseResult :=
  if !(isValidSimpleDate inp.filingDate && isValidSimpleDate inp.increaseDate) then
    { exemptFromExpansionProhibition := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m109_4_invalid_calendar_date") }
  else if !lexDateLe inp.filingDate inp.increaseDate then
    { exemptFromExpansionProhibition := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m109_4_increase_before_filing") }
  else
    let combined := Verdict.andAll (m109_4Checks r inp)
    if combined.status == .sat then
      { exemptFromExpansionProhibition := true
        prescriptionEffect := .retroactiveToOriginalFilingDate inp.filingDate
        verdict := combined }
    else
      { exemptFromExpansionProhibition := false
        prescriptionEffect := .noneNotEstablished
        verdict := combined }

/-! ### 5b. Alt Sistem 2b: Eski `HMK m. 107/2` (7251 m. 7) belirsiz alacak talep belirlemesi -/

/-- 6100 HMK m. 107/2 (7251/7 ile degisik; 7589/19 ile 31.07.2026'da mulga,
    7589 Gecici m. 1/10 uyarinca 31.07.2026 oncesi davalarda sakli) talep belirlemesi girdisi.
    Islah degildir: HMK m. 176/2 islah hakkini gerektirmez ve tuketmez. -/
structure M107_2QuantificationInput where
  /-- Islemi yapan taraf (HMK m. 107/2 yalniz davacinin talep belirleme hakkidir;
      varsayilan `none`). -/
  party                       : Option ActingParty := none
  filingDate                  : SimpleDate
  quantificationDate          : SimpleDate
  /-- Acilan dava 6100 HMK m. 107 kapsaminda belirsiz alacak davasi mi? -/
  isUnquantifiedM107Action    : TriBool := .unknown
  /-- HMK m. 107/2: alacagin miktar veya degerinin tam ve kesin olarak belirlenmesi
      mumkun hale geldi mi? -/
  claimBecameDeterminable     : TriBool := .unknown
  /-- HMK m. 107/2 (7251/7): 28.07.2020 ve sonrasinda hakimin verdigi iki haftalik
      kesin sure icinde talep belirlendi mi? -/
  withinJudicialPeriod        : TriBool := .unknown
  /-- Hakim m. 107/2'deki iki haftalik kesin sureyi henuz vermeden davaci kendiliginden mi
      belirledi? (`true` ise sureye uyma sorunu dogmaz.) -/
  judicialPeriodNotYetSet     : Bool := false
  /-- Tahkikat sona ermis mi? (Sona ermeden once belirlenebilir.) -/
  investigationClosed         : TriBool := .unknown
  /-- Davali iddianin genisletilmesine muvafakat verdi mi?
      (HMK m. 107/2 geregince muvafakat ARANMAZ; `.no` veya `.unknown` sonucu bozmaz.) -/
  defendantConsentToExpansion : TriBool := .unknown
  /-- Ayni tarafin daha onceki HMK m. 176/2 islah sayisi.
      HMK m. 107/2 talep belirlemesi islah olmadigindan `some 1` veya `none` olmasi
      belirlemeyi engellemez ve islah hakkini tuketmez. -/
  priorIslahCountByParty      : Option Nat := none
  deriving DecidableEq, Repr

/-- Eski HMK m. 107/2 talep belirlemesi sonucu. -/
structure M107_2QuantificationResult where
  exemptFromExpansionProhibition : Bool
  consumesIslahRight             : Bool
  prescriptionEffect             : PrescriptionInterruptionEffect
  verdict                        : Verdict
  deriving DecidableEq

/-- Eski HMK m. 107/2 (7251/7) maddi ve usuli kosullar listesi. -/
def m107_2Checks (inp : M107_2QuantificationInput) : List Verdict :=
  [ (if lexDateLe law7589CutoffDate inp.filingDate then
        Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19"
      else
        Verdict.mkSat),
    (match inp.party with
      | some .plaintiff => Verdict.mkSat
      | some .defendant => Verdict.mkViol "hmk6100_m107_2_quantification_requires_plaintiff"
      | none            => Verdict.mkUndet (.missingFact "hmk6100_m107_2_acting_party_unknown")),
    (match inp.isUnquantifiedM107Action with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "hmk6100_m107_2_requires_unquantified_m107_action"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m107_2_action_status_unknown")),
    (match inp.claimBecameDeterminable with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "hmk6100_m107_2_claim_not_yet_determinable"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m107_2_determinability_unknown")),
    (match inp.investigationClosed with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m107_2_investigation_already_closed"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m107_2_investigation_phase_unknown")),
    (if lexDateLe law7251M7EffectiveDate inp.quantificationDate && !inp.judicialPeriodNotYetSet then
        match inp.withinJudicialPeriod with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "hmk6100_m107_2_missed_7251_m7_two_week_period"
        | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m107_2_two_week_period_unknown")
      else
        Verdict.mkSat) ]

/-- 6100 HMK m. 107/2 (7251/7; 7589 Gecici m. 1/10 ile 31.07.2026 oncesi davalarda sakli)
    bagimsiz talep belirlemesi degerlendiricisi.
    Islah hakkini gerektirmez ve tuketmez (`consumesIslahRight = false`); kosullari
    saglandiginda zamanasimini dava tarihine geriye yuruyerek keser. -/
def evalM107_2ClaimQuantification (inp : M107_2QuantificationInput) :
    M107_2QuantificationResult :=
  if !(isValidSimpleDate inp.filingDate && isValidSimpleDate inp.quantificationDate) then
    { exemptFromExpansionProhibition := false
      consumesIslahRight := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m107_2_invalid_calendar_date") }
  else if !lexDateLe inp.filingDate inp.quantificationDate then
    { exemptFromExpansionProhibition := false
      consumesIslahRight := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m107_2_quantification_before_filing") }
  else if !lexDateLe hmk6100EffectiveDate inp.filingDate then
    { exemptFromExpansionProhibition := false
      consumesIslahRight := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_yururluk_oncesi_dava_2011_10_01") }
  else
    let combined := Verdict.andAll (m107_2Checks inp)
    if combined.status == .sat then
      { exemptFromExpansionProhibition := true
        consumesIslahRight := false
        prescriptionEffect := .retroactiveToOriginalFilingDate inp.filingDate
        verdict := combined }
    else
      { exemptFromExpansionProhibition := false
        consumesIslahRight := false
        prescriptionEffect := .noneNotEstablished
        verdict := combined }

/-! ### 6. Alt Sistem 3: Usul islemlerinin islahi (`HMK m. 176/1-2 & m. 177/1-2`) -/

/-- HMK m. 176/1: kismi veya tamamen islah ayrimi. -/
inductive IslahScope where
  | partialIslah
  | totalIslah
  deriving DecidableEq, Repr

/-- HMK m. 177/1-2: islahin yapildigi yargilama asamasi. -/
inductive IslahStage where
  /-- HMK m. 177/1: olagan ilk derece yargilamasi (bozma/kaldirma oncesi). -/
  | ordinaryFirstInstance
  /-- HMK m. 177/2 (7251/18): Yargitay bozma karari uzerine ilk dereceye iade sonrasi. -/
  | postYargitayReversalRemand
  /-- HMK m. 177/2 (7251/18): BAM kaldirma karari uzerine ilk dereceye iade sonrasi. -/
  | postBamVacaturRemand
  deriving DecidableEq, Repr

def IslahStage.isPostRemand : IslahStage → Bool
  | .ordinaryFirstInstance      => false
  | .postYargitayReversalRemand => true
  | .postBamVacaturRemand       => true

/-- 6100 HMK m. 176/1-2 ve m. 177/1-2 islah degerlendirme girdisi.
    Tum sonuc-belirleyici alanlar (`party`, `stage`, `increasesClaimAmount`, gecmis ve
    tahkikat olgulari) belirsiz varsayilan (`none` / `.unknown`) tasir. -/
structure IslahInput where
  /-- Islahi yapan taraf (varsayilan `none`; taraf belirtilmeden `.sat` uretilmez). -/
  party                                            : Option ActingParty := none
  scope                                            : IslahScope := .partialIslah
  /-- Yargilama asamasi (varsayilan `none`; asama belirtilmeden bozma sonrasi tahkikat
      denetimi sessizce atlanmaz). -/
  stage                                            : Option IslahStage := none
  /-- Davanin acilis bicimi (`increasesClaimAmount = .yes` iken dava turunun dogrulanmasi
      icin zorunludur; `none` birakilirsa `.undet` doner). -/
  actionForm                                       : Option ActionFilingForm := none
  filingDate                                       : SimpleDate
  islahDate                                        : SimpleDate
  /-- Bozma veya kaldirma kararinin/iadenin tarihi (`stage` bozma/kaldirma sonrasi iken zorunlu). -/
  remandDate                                       : Option SimpleDate := none
  /-- HMK m. 176/2: bu taraf ayni davada daha once kac kez islah yapti? (`none`: bilinmiyor.) -/
  priorIslahCountByParty                           : Option Nat := none
  /-- Karsi tarafin onceki islah sayisi (bu tarafin HMK m. 176/2 hakkini tuketmez;
      sirali `.m109_4ThenIslah` icinde capraz gecmis tutarliligi icin denetlenir). -/
  otherPartyPriorIslahCount                        : Option Nat := none
  /-- Bu taraf ayni davada daha once HMK m. 109/4 talep artirimi kullandi mi? -/
  priorM109_4IncreaseUsedByParty                   : TriBool := .unknown
  /-- Bu islah talep sonucunu (miktari) artiriyor mu?
      Varsayilan `.unknown`; belirsizse zamanasimi etkisi sessizce yok sayilmaz. -/
  increasesClaimAmount                             : TriBool := .unknown
  /-- HMK m. 177/1-2: mevcut tahkikat asamasi sona ermis mi? -/
  investigationClosed                              : TriBool := .unknown
  /-- HMK m. 177/2 c. 1: bozma veya kaldirma sonrasi ilk derece mahkemesi tahkikata
      iliskin bir islem yapti mi? -/
  firstInstancePerformedInvestigationActAfterRemand : TriBool := .unknown
  /-- HMK m. 177/2 c. 2: yapilmak istenen bozma sonrasi islah, bozmaya uymakla ortaya
      cikan hukuki durumu / usuli kazanilmisligi ortadan kaldiriyor mu? -/
  undoesReversalComplianceStatus                   : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `IslahInput` icinden tarafin paylasilan usuli gecmis kaydini cikarir. -/
def IslahInput.partyHistory (inp : IslahInput) : PartyProceduralHistory :=
  { priorIslahCount := inp.priorIslahCountByParty
    priorM109_4Increase := inp.priorM109_4IncreaseUsedByParty }

/-- Islah degerlendirme sonucu. -/
structure IslahResult where
  prescriptionEffect : PrescriptionInterruptionEffect
  verdict            : Verdict
  deriving DecidableEq

/-- Islah asamasi ve iade tarihi tutarlilik denetimi.
    `stage = none` iken asama belirsiz oldugundan bozma sonrasi denetim asla atlanmaz (`.undet`). -/
def islahStageDateError (inp : IslahInput) : Option String :=
  match inp.stage, inp.remandDate with
  | none, _ =>
      some "hmk6100_m177_procedural_stage_unknown"
  | some .ordinaryFirstInstance, none => none
  | some .ordinaryFirstInstance, some _ =>
      some "hmk6100_m177_1_unexpected_remand_date_in_ordinary_stage"
  | some .postYargitayReversalRemand, none =>
      some "hmk6100_m177_2_remand_date_unknown"
  | some .postBamVacaturRemand, none =>
      some "hmk6100_m177_2_remand_date_unknown"
  | some .postYargitayReversalRemand, some rd =>
      if !isValidSimpleDate rd then
        some "hmk6100_m177_2_invalid_remand_date"
      else if !(lexDateLe inp.filingDate rd && lexDateLe rd inp.islahDate) then
        some "hmk6100_m177_2_inconsistent_remand_chronology"
      else
        none
  | some .postBamVacaturRemand, some rd =>
      if !isValidSimpleDate rd then
        some "hmk6100_m177_2_invalid_remand_date"
      else if !(lexDateLe inp.filingDate rd && lexDateLe rd inp.islahDate) then
        some "hmk6100_m177_2_inconsistent_remand_chronology"
      else
        none

/-- HMK m. 176-177 maddi ve usuli kosullar listesi. -/
def islahChecks (r : PartialAmendmentReading) (inp : IslahInput) : List Verdict :=
  let vParty : Verdict :=
    match inp.party with
    | some _ => Verdict.mkSat
    | none   => Verdict.mkUndet (.missingFact "hmk6100_m176_acting_party_unknown")
  let vStage : Verdict :=
    match inp.stage with
    | some _ => Verdict.mkSat
    | none   => Verdict.mkUndet (.missingFact "hmk6100_m177_procedural_stage_unknown")
  let vOnce : Verdict :=
    match inp.priorIslahCountByParty with
    | none         => Verdict.mkUndet (.missingFact "hmk6100_m176_2_prior_islah_count_unknown")
    | some 0       => Verdict.mkSat
    | some (_ + 1) => Verdict.mkViol "hmk6100_m176_2_party_already_used_islah"
  let vBudget : Verdict :=
    if r.m109_4IncreaseIndependentOfM176Islah then
      Verdict.mkSat
    else
      match inp.priorM109_4IncreaseUsedByParty with
      | .no      => Verdict.mkSat
      | .yes     => Verdict.mkViol "hmk6100_m176_2_budget_consumed_by_prior_m109_4_shared_reading"
      | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m176_2_prior_m109_4_usage_unknown_shared_reading")
  let vIncreases : Verdict :=
    match inp.increasesClaimAmount with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkSat
    | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m176_claim_increase_flag_unknown")
  let vActionForm : Verdict :=
    match inp.actionForm with
    | some .unquantifiedM107 =>
        if lexDateLe law7589CutoffDate inp.filingDate then
          Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19"
        else
          Verdict.mkSat
    | some .partialM109 => Verdict.mkSat
    | some .fullClaim   => Verdict.mkSat
    | none =>
        match inp.increasesClaimAmount with
        | .yes     => Verdict.mkUndet (.missingFact "hmk6100_m176_claim_increase_action_form_unknown")
        | .no      => Verdict.mkSat
        | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m176_claim_increase_flag_unknown")
  let isPostRemand : Bool :=
    match inp.stage with
    | some st => st.isPostRemand
    | none    => false
  let vPhase : Verdict :=
    match inp.investigationClosed with
    | .no => Verdict.mkSat
    | .yes =>
        if isPostRemand then
          Verdict.mkViol "hmk6100_m177_2_post_remand_investigation_closed"
        else
          Verdict.mkViol "hmk6100_m177_1_investigation_already_closed"
    | .unknown =>
        if isPostRemand then
          Verdict.mkUndet (.missingFact "hmk6100_m177_2_post_remand_investigation_phase_unknown")
        else
          Verdict.mkUndet (.missingFact "hmk6100_m177_1_investigation_phase_unknown")
  let postRemandChecks : List Verdict :=
    if isPostRemand then
      -- 28.07.2020 oncesi yasak Yargitay IBBGK kararlarina dayanir ve Yargitay bozmasina
      -- iliskindir; BAM kaldirmasina uygulanmasi bir okumadir (`.undet`).
      let vEffective7251 : Verdict :=
        if lexDateLe law7251M18EffectiveDate inp.islahDate then
          Verdict.mkSat
        else if inp.stage == some .postBamVacaturRemand then
          Verdict.mkUndet (.openTexture (.custom "hmk6100_m177_2_bam_kaldirma_sonrasi_2020_oncesi_islah_okumasi"))
        else
          Verdict.mkViol "hmk6100_m177_2_post_remand_islah_barred_before_7251_m18_2020_07_28"
      let vInvAct : Verdict :=
        match inp.firstInstancePerformedInvestigationActAfterRemand with
        | .yes     => Verdict.mkSat
        | .no      => Verdict.mkViol "hmk6100_m177_2_no_investigation_act_after_remand"
        | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m177_2_post_remand_investigation_act_unknown")
      let vCompliance : Verdict :=
        match inp.undoesReversalComplianceStatus with
        | .no      => Verdict.mkSat
        | .yes     => Verdict.mkViol "hmk6100_m177_2_c2_undoes_reversal_compliance_status"
        | .unknown => Verdict.mkUndet (.missingFact "hmk6100_m177_2_c2_reversal_compliance_impact_unknown")
      [vEffective7251, vInvAct, vCompliance]
    else
      []
  [vParty, vStage, vOnce, vBudget, vIncreases, vActionForm, vPhase] ++ postRemandChecks

/-- 6100 HMK m. 176/1-2 ve m. 177/1-2 klasik islah degerlendiricisi.
    Miktar artiran klasik islah (`.yes`) zamanasimini islah tarihinden itibaren
    (`.asOfAmendmentDate inp.islahDate`) keser. Eski HMK m. 107/2 belirsiz alacak
    talep belirlemesi islah degildir ve `evalM107_2ClaimQuantification` uzerinden
    ayri degerlendirilir. -/
def evalIslah (r : PartialAmendmentReading) (inp : IslahInput) : IslahResult :=
  if !(isValidSimpleDate inp.filingDate && isValidSimpleDate inp.islahDate) then
    { prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m177_invalid_calendar_date") }
  else if !lexDateLe inp.filingDate inp.islahDate then
    { prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_m177_islah_before_filing") }
  else if !lexDateLe hmk6100EffectiveDate inp.islahDate then
    { prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkUndet (.missingFact "hmk6100_yururluk_oncesi_islah_2011_10_01") }
  else
    match islahStageDateError inp with
    | some errCode =>
        { prescriptionEffect := .noneNotEstablished
          verdict := Verdict.mkUndet (.missingFact errCode) }
    | none =>
        let combined := Verdict.andAll (islahChecks r inp)
        let presc : PrescriptionInterruptionEffect :=
          if combined.status == .sat then
            match inp.increasesClaimAmount with
            | .yes =>
                match inp.actionForm with
                | some _ => .asOfAmendmentDate inp.islahDate
                | none   => .noneNotEstablished
            | .no      => .notApplicableNoClaimIncrease
            | .unknown => .noneNotEstablished
          else
            .noneNotEstablished
        { prescriptionEffect := presc
          verdict := combined }

/-! ### 7. Birlesik dava degerlendiricisi (tum alt sistemlerin ve HMK m. 448/1'in birlesimi) -/

/-- Birlesik degerlendiricide incelenebilecek usul islemi talepleri. -/
inductive ProceduralActionRequest where
  /-- Yalniz dava acilisi ve kismi davada zorunlu temel denetim (`HMK m. 109/1, 3`). -/
  | filingOnly (partialDetails : Option PartialActionFilingInput)
  /-- 6100 HMK m. 107/2 (7251/7; 7589 Gecici m. 1/10 ile 31.07.2026 oncesi davalarda sakli)
      belirsiz alacak davasinda bagimsiz talep belirlemesi (islah degildir). -/
  | m107_2ClaimQuantification (req : M107_2QuantificationInput)
  /-- 6100 HMK m. 109/4 bir defalik talep artirimi (yalniz `.partialM109` davasinda). -/
  | m109_4Increase (req : M109_4IncreaseInput)
  /-- 6100 HMK m. 176-177 klasik islah. -/
  | islah (req : IslahInput)
  /-- Ayni davada once HMK m. 109/4 talep artirimi, ardindan HMK m. 176-177 islah sirasi. -/
  | m109_4ThenIslah (inc : M109_4IncreaseInput) (isl : IslahInput)
  deriving DecidableEq, Repr

/-- Birlesik dava degerlendirme sonucu.
    Sirali `.m109_4ThenIslah` islemlerinde ilk islemin (`m. 109/4`) ve ikinci islemin
    (`HMK m. 176-177` islah) zamanasimi kesilme etkileri ayri alanlarda
    (`primaryPrescriptionEffect` ve `secondaryPrescriptionEffect`) korunur. -/
structure PartialClaimAmendmentCaseResult where
  regimeResult                : TemporalRegimeResult
  m448Result                  : Option HmkM448Result
  primaryPrescriptionEffect   : PrescriptionInterruptionEffect
  secondaryPrescriptionEffect : Option PrescriptionInterruptionEffect
  actionVerdict               : Verdict
  overall                     : Verdict
  deriving DecidableEq

/-- Tekil islemlerde `[primaryPrescriptionEffect]`, sirali iki islemli vakalarda
    `[primaryPrescriptionEffect, sec]` listesini dondurur. -/
def PartialClaimAmendmentCaseResult.prescriptionEffects
    (res : PartialClaimAmendmentCaseResult) : List PrescriptionInterruptionEffect :=
  match res.secondaryPrescriptionEffect with
  | none     => [res.primaryPrescriptionEffect]
  | some sec => [res.primaryPrescriptionEffect, sec]

/-- `evaluationDate >= 2026-07-31` iken HMK m. 448/1 degerlendiricisini tek bir islem tarihi
    uzerinde calistirir. -/
def evalM448ForCase (regime : TemporalRegimeInput) (actDate : SimpleDate) :
    Option HmkM448Result :=
  if lexDateLe law7589CutoffDate regime.evaluationDate then
    some (evalHmkM448ProceduralAct {
      filingDate := regime.filingDate
      proceduralActDate := actDate
      amendmentEffectiveDate := law7589CutoffDate
      actCompletedBeforeCut := regime.actCompletedBefore7589Cutoff
    })
  else
    none

/-- Birlesik degerlendiricide m. 109/4: 31.07.2026 oncesi acilip sinir tarihinde derdest
    olmayan davada artirim kapalidir. -/
def evalM109_4ForRegime (r : PartialAmendmentReading) (regime : TemporalRegimeInput)
    (inp : M109_4IncreaseInput) : M109_4IncreaseResult :=
  if regime.pendingAtCutoff == .no && !lexDateLe law7589CutoffDate regime.filingDate then
    { exemptFromExpansionProhibition := false
      prescriptionEffect := .noneNotEstablished
      verdict := Verdict.mkViol "hmk6100_m109_4_dava_sinir_tarihinde_derdest_degil" }
  else
    evalM109_4ClaimIncrease r inp

/-- `.m109_4ThenIslah` sirali isleminde taraf kimligi ve hem ayni taraf hem farkli
    taraflar arasi capraz onceki islah gecmisi tutarliligi denetimi:
    - Her iki adimda taraf (`party`) belirtilmis olmalidir (aksi `.undet`).
    - Ayni tarafsa `inc.priorIslahCountByParty == isl.priorIslahCountByParty` ve
      `priorM109_4IncreaseUsed` celiskisiz olmalidir.
    - Farkli taraflarsa (`inc.party ≠ isl.party`) `inc.priorIslahCountByParty` ile
      `isl.otherPartyPriorIslahCount` ikisi de `some` iken esit olmalidir (aksi `.undet`). -/
def sequencePartyHistoryError (inc : M109_4IncreaseInput) (isl : IslahInput) : Option String :=
  match inc.party, isl.party with
  | none, _ =>
      some "hmk6100_sequence_m109_4_party_unknown"
  | _, none =>
      some "hmk6100_sequence_islah_party_unknown"
  | some pInc, some pIsl =>
      if pInc == pIsl then
        if inc.priorIslahCountByParty != isl.priorIslahCountByParty then
          some "hmk6100_sequence_inconsistent_prior_islah_count"
        else if inc.priorM109_4IncreaseUsed == .yes && isl.priorM109_4IncreaseUsedByParty == .no then
          some "hmk6100_sequence_inconsistent_prior_m109_4_usage"
        else
          none
      else
        match inc.priorIslahCountByParty, isl.otherPartyPriorIslahCount with
        | some nInc, some nOther =>
            if nInc != nOther then
              some "hmk6100_sequence_inconsistent_cross_party_prior_islah_count"
            else
              none
        | _, _ => none

/-- Tum alt sistemleri ve HMK m. 448/1 kuralini birlestiren tekil giris noktasi:
    - Dava turu ile usul islemi uyumunu zorunlu kilar (`m. 109/4` yalniz `.partialM109`
      davasinda, `m. 107/2` yalniz `.unquantifiedM107` davasinda izinli; aksi `.viol`).
    - Tum islem tarihlerinin `filingDate <= actDate <= evaluationDate` araliginda ve
      sirali islemde `increaseDate <= islahDate` olmasini zorunlu kilar (aksi `.undet`).
    - `.filingOnly none` kismi davada sessiz `.sat` vermez (`.undet`).
    - `.m109_4ThenIslah` icinde hem ayni taraf hem farkli taraflarda capraz gecmis
      tutarliligini denetler, taraf kimligini (`plaintiff` / `defendant`) korur,
      1. adim `.undet` dondugunde butceyi kesin tuketilmis saymaz ve her iki
      islemin zamanasimi kesilme etkisini ayri alanlarda saklar. -/
def evalPartialClaimAmendmentCase (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (action : ProceduralActionRequest) :
    PartialClaimAmendmentCaseResult :=
  let regRes := evalTemporalRegime regime
  if regRes.disposition == .invalidDateOrChronology then
    { regimeResult := regRes
      m448Result := none
      primaryPrescriptionEffect := .noneNotEstablished
      secondaryPrescriptionEffect := none
      actionVerdict := regRes.verdict
      overall := regRes.verdict }
  else
    let mkGuardUndet (m448Opt : Option HmkM448Result) (v : Verdict) :
        PartialClaimAmendmentCaseResult :=
      { regimeResult := regRes
        m448Result := m448Opt
        primaryPrescriptionEffect := .noneNotEstablished
        secondaryPrescriptionEffect := none
        actionVerdict := v
        overall := v }
    let combineWithM448 (m448Opt : Option HmkM448Result) (actV : Verdict)
        (rawPrimary : PrescriptionInterruptionEffect)
        (rawSecondary : Option PrescriptionInterruptionEffect := none) :
        PartialClaimAmendmentCaseResult :=
      match m448Opt with
      | some m448 =>
          if m448.outcome == .invalidDateOrChronology then
            mkGuardUndet (some m448) m448.verdict
          else
            let ov := Verdict.and (Verdict.and regRes.verdict m448.verdict) actV
            { regimeResult := regRes
              m448Result := some m448
              primaryPrescriptionEffect :=
                if ov.status == .sat then rawPrimary else .noneNotEstablished
              secondaryPrescriptionEffect :=
                if ov.status == .sat then rawSecondary else none
              actionVerdict := actV
              overall := ov }
      | none =>
          let ov := Verdict.and regRes.verdict actV
          { regimeResult := regRes
            m448Result := none
            primaryPrescriptionEffect :=
              if ov.status == .sat then rawPrimary else .noneNotEstablished
            secondaryPrescriptionEffect :=
              if ov.status == .sat then rawSecondary else none
            actionVerdict := actV
            overall := ov }
    match action with
    | .filingOnly opt =>
        let m448Opt := evalM448ForCase regime regime.filingDate
        match regime.filingForm, opt with
        | .partialM109, none =>
            combineWithM448 m448Opt
              (Verdict.mkUndet (.missingFact "hmk6100_m109_partial_filing_details_missing"))
              .noneNotEstablished
        | .partialM109, some pf =>
            if pf.filingDate != regime.filingDate then
              mkGuardUndet m448Opt
                (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_filing_date_partial"))
            else
              combineWithM448 m448Opt
                (evalPartialActionFilingM109 pf).verdict
                .notApplicableNoClaimIncrease
        | .unquantifiedM107, none =>
            combineWithM448 m448Opt Verdict.mkSat .notApplicableNoClaimIncrease
        | .fullClaim, none =>
            combineWithM448 m448Opt Verdict.mkSat .notApplicableNoClaimIncrease
        | .unquantifiedM107, some _ =>
            mkGuardUndet m448Opt
              (Verdict.mkUndet (.missingFact "hmk6100_partial_filing_details_for_non_partial_action"))
        | .fullClaim, some _ =>
            mkGuardUndet m448Opt
              (Verdict.mkUndet (.missingFact "hmk6100_partial_filing_details_for_non_partial_action"))
    | .m107_2ClaimQuantification req =>
        if req.filingDate != regime.filingDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_filing_date_m107_2"))
        else if !isValidSimpleDate req.quantificationDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m107_2_invalid_calendar_date"))
        else if !lexDateLe regime.filingDate req.quantificationDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m107_2_quantification_before_filing"))
        else if !lexDateLe req.quantificationDate regime.evaluationDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m107_2_quantification_after_evaluation_date"))
        else
          let m448Opt := evalM448ForCase regime req.quantificationDate
          if regime.filingForm != .unquantifiedM107 then
            combineWithM448 m448Opt
              (Verdict.mkViol "hmk6100_m107_2_only_applies_to_unquantified_m107_suit")
              .noneNotEstablished
          else
            let resQ := evalM107_2ClaimQuantification req
            combineWithM448 m448Opt resQ.verdict resQ.prescriptionEffect
    | .m109_4Increase req =>
        if req.filingDate != regime.filingDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_filing_date_m109_4"))
        else if !isValidSimpleDate req.increaseDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m109_4_invalid_calendar_date"))
        else if !lexDateLe regime.filingDate req.increaseDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m109_4_increase_before_filing"))
        else if !lexDateLe req.increaseDate regime.evaluationDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m109_4_increase_after_evaluation_date"))
        else
          let m448Opt := evalM448ForCase regime req.increaseDate
          if regime.filingForm != .partialM109 then
            combineWithM448 m448Opt
              (Verdict.mkViol "hmk6100_m109_4_only_applies_to_partial_suit_m109")
              .noneNotEstablished
          else
            let resInc := evalM109_4ForRegime r regime req
            combineWithM448 m448Opt resInc.verdict resInc.prescriptionEffect
    | .islah req =>
        if req.filingDate != regime.filingDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_filing_date_islah"))
        else if !isValidSimpleDate req.islahDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m177_invalid_calendar_date"))
        else if !lexDateLe regime.filingDate req.islahDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m177_islah_before_filing"))
        else if !lexDateLe req.islahDate regime.evaluationDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_m177_islah_after_evaluation_date"))
        else
          match req.actionForm with
          | some f =>
              if f != regime.filingForm then
                mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_action_form_islah"))
              else
                let m448Opt := evalM448ForCase regime req.islahDate
                let resIsl := evalIslah r req
                combineWithM448 m448Opt resIsl.verdict resIsl.prescriptionEffect
          | none =>
              let m448Opt := evalM448ForCase regime req.islahDate
              let resolvedReq : IslahInput := { req with actionForm := some regime.filingForm }
              let resIsl := evalIslah r resolvedReq
              combineWithM448 m448Opt resIsl.verdict resIsl.prescriptionEffect
    | .m109_4ThenIslah inc isl =>
        if inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_inconsistent_filing_date_sequence"))
        else if !(isValidSimpleDate inc.increaseDate && isValidSimpleDate isl.islahDate) then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_sequence_invalid_date"))
        else if !(lexDateLe regime.filingDate inc.increaseDate && lexDateLe regime.filingDate isl.islahDate) then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_sequence_act_before_filing"))
        else if !lexDateLe inc.increaseDate isl.islahDate then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_sequence_islah_before_m109_4_increase"))
        else if !(lexDateLe inc.increaseDate regime.evaluationDate && lexDateLe isl.islahDate regime.evaluationDate) then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_sequence_act_after_evaluation_date"))
        else if (match isl.actionForm with | some f => f != regime.filingForm | none => false) then
          mkGuardUndet none (Verdict.mkUndet (.missingFact "hmk6100_sequence_inconsistent_action_form"))
        else
          match sequencePartyHistoryError inc isl with
          | some errCode =>
              mkGuardUndet none (Verdict.mkUndet (.missingFact errCode))
          | none =>
              let m448Inc := evalM448ForCase regime inc.increaseDate
              let m448Isl := evalM448ForCase regime isl.islahDate
              match m448Inc, m448Isl with
              | some m1, some m2 =>
                  if m1.outcome == .invalidDateOrChronology then
                    mkGuardUndet (some m1) m1.verdict
                  else if m2.outcome == .invalidDateOrChronology then
                    mkGuardUndet (some m2) m2.verdict
                  else if regime.filingForm != .partialM109 then
                    let m448V := Verdict.and m1.verdict m2.verdict
                    let actV := Verdict.mkViol "hmk6100_m109_4_only_applies_to_partial_suit_m109"
                    let ov := Verdict.and (Verdict.and regRes.verdict m448V) actV
                    { regimeResult := regRes
                      m448Result := some m2
                      primaryPrescriptionEffect := .noneNotEstablished
                      secondaryPrescriptionEffect := none
                      actionVerdict := actV
                      overall := ov }
                  else
                    let resInc := evalM109_4ForRegime r regime inc
                    let islBase : IslahInput := { isl with actionForm := some regime.filingForm }
                    let islAfter : IslahInput :=
                      if inc.party != isl.party then
                        islBase
                      else
                        match resInc.verdict.status with
                        | .sat =>
                            { islBase with priorM109_4IncreaseUsedByParty := .yes }
                        | .undet =>
                            let effPrior : TriBool :=
                              if inc.priorM109_4IncreaseUsed == .yes then .yes else .unknown
                            { islBase with priorM109_4IncreaseUsedByParty := effPrior }
                        | .viol =>
                            { islBase with priorM109_4IncreaseUsedByParty := inc.priorM109_4IncreaseUsed }
                        | .conf =>
                            { islBase with priorM109_4IncreaseUsedByParty := .unknown }
                    let resIsl := evalIslah r islAfter
                    let actV := Verdict.and resInc.verdict resIsl.verdict
                    let m448V := Verdict.and m1.verdict m2.verdict
                    let ov := Verdict.and (Verdict.and regRes.verdict m448V) actV
                    { regimeResult := regRes
                      m448Result := some m2
                      primaryPrescriptionEffect :=
                        if ov.status == .sat then resInc.prescriptionEffect else .noneNotEstablished
                      secondaryPrescriptionEffect :=
                        if ov.status == .sat then some resIsl.prescriptionEffect else none
                      actionVerdict := actV
                      overall := ov }
              | _, _ =>
                  if regime.filingForm != .partialM109 then
                    combineWithM448 none
                      (Verdict.mkViol "hmk6100_m109_4_only_applies_to_partial_suit_m109")
                      .noneNotEstablished
                  else
                    let resInc := evalM109_4ForRegime r regime inc
                    let islBase : IslahInput := { isl with actionForm := some regime.filingForm }
                    let islAfter : IslahInput :=
                      if inc.party != isl.party then
                        islBase
                      else
                        match resInc.verdict.status with
                        | .sat =>
                            { islBase with priorM109_4IncreaseUsedByParty := .yes }
                        | .undet =>
                            let effPrior : TriBool :=
                              if inc.priorM109_4IncreaseUsed == .yes then .yes else .unknown
                            { islBase with priorM109_4IncreaseUsedByParty := effPrior }
                        | .viol =>
                            { islBase with priorM109_4IncreaseUsedByParty := inc.priorM109_4IncreaseUsed }
                        | .conf =>
                            { islBase with priorM109_4IncreaseUsedByParty := .unknown }
                    let resIsl := evalIslah r islAfter
                    combineWithM448 none (Verdict.and resInc.verdict resIsl.verdict)
                      resInc.prescriptionEffect (some resIsl.prescriptionEffect)

/-! ### 8. Referans tanik vakalari (duyarlilik ve negatif kontrol ikizleri) -/

/-- NC42 ikizi: Yargitay bozma karari sonrasi ilk derece mahkemesi tahkikata iliskin
    hicbir islem yapmadan yapilmak istenen islah istemi (`2020-07-28` sonrasi). -/
def witnessPostRemandIslahWithoutInvestigation : IslahInput :=
  { party := some .plaintiff
    scope := .partialIslah
    stage := some .postYargitayReversalRemand
    actionForm := some .partialM109
    filingDate := ⟨2024, 3, 15⟩
    remandDate := some ⟨2026, 6, 10⟩
    islahDate := ⟨2026, 9, 20⟩
    priorIslahCountByParty := some 0
    priorM109_4IncreaseUsedByParty := .no
    increasesClaimAmount := .yes
    investigationClosed := .no
    firstInstancePerformedInvestigationActAfterRemand := .no
    undoesReversalComplianceStatus := .no }

/-- NC43 ikizi (1): 7589 sonrasi acilan kismi davada kalan kisimdan acik feragat yok. -/
def witnessPost7589PartialFilingNoWaiver : PartialActionFilingInput :=
  { filingDate := ⟨2026, 8, 10⟩
    claimDivisible := .yes
    expressWaiverAtFiling := .no }

/-- NC43 ikizi (2): 7589 sonrasi kismi davada ikinci kez HMK m. 109/4 talep artirimi girisimi. -/
def witnessPost7589SecondM109_4Increase : M109_4IncreaseInput :=
  { party := some .plaintiff
    filingDate := ⟨2026, 8, 10⟩
    increaseDate := ⟨2026, 10, 15⟩
    isPartialAction := .yes
    claimDivisible := .yes
    expressWaiverAtFiling := .no
    investigationClosed := .no
    defendantConsentToExpansion := .no
    priorM109_4IncreaseUsed := .yes
    priorIslahCountByParty := some 0 }

/-- 2026 alternatif yorum varsayimlari tanigi (1): once m. 109/4 talep artirimi kullanilmis,
    ardindan ayni tarafin HMK m. 176-177 islah istemi. -/
def witnessIslahAfterPriorM109_4 : IslahInput :=
  { party := some .plaintiff
    scope := .partialIslah
    stage := some .ordinaryFirstInstance
    actionForm := some .partialM109
    filingDate := ⟨2026, 8, 10⟩
    islahDate := ⟨2026, 11, 5⟩
    remandDate := none
    priorIslahCountByParty := some 0
    priorM109_4IncreaseUsedByParty := .yes
    increasesClaimAmount := .no
    investigationClosed := .no }

/-- 2026 alternatif yorum varsayimlari tanigi (2): once HMK m. 176 islahi yapilmis,
    ardindan ayni tarafin HMK m. 109/4 talep artirimi istemi. -/
def witnessM109_4AfterPriorIslah : M109_4IncreaseInput :=
  { party := some .plaintiff
    filingDate := ⟨2026, 8, 10⟩
    increaseDate := ⟨2026, 11, 5⟩
    isPartialAction := .yes
    claimDivisible := .yes
    expressWaiverAtFiling := .no
    investigationClosed := .no
    defendantConsentToExpansion := .no
    priorM109_4IncreaseUsed := .no
    priorIslahCountByParty := some 1 }

/-! ### 9. Ic yardimci lemmalar (`Verdict.andAll` uzerinde status korunumu ve tarih sirasi) -/

private theorem verdict_and_viol_of_left (a b : Verdict)
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_viol_of_right (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases ha' : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_ne_sat_of_left_ne_sat (a b : Verdict)
    (ha : a.status ≠ .sat) :
    (Verdict.and a b).status ≠ .sat := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_ne_sat_of_right_ne_sat (a b : Verdict)
    (hb : b.status ≠ .sat) :
    (Verdict.and a b).status ≠ .sat := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_ne_conf (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem foldl_and_ne_conf (acc : Verdict) (vs : List Verdict)
    (hacc : acc.status ≠ .conf) (hvs : ∀ v ∈ vs, v.status ≠ .conf) :
    (vs.foldl Verdict.and acc).status ≠ .conf := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      simp only [List.foldl]
      apply ih
      · exact verdict_and_ne_conf acc x hacc (hvs x (List.Mem.head _))
      · intro v hv; exact hvs v (List.Mem.tail _ hv)

private theorem foldl_and_viol_of_acc (acc : Verdict) (vs : List Verdict)
    (hacc : acc.status = .viol) (hvs : ∀ v ∈ vs, v.status ≠ .conf) :
    (vs.foldl Verdict.and acc).status = .viol := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      simp only [List.foldl]
      apply ih
      · exact verdict_and_viol_of_left acc x hacc (hvs x (List.Mem.head _))
      · intro v hv; exact hvs v (List.Mem.tail _ hv)

private theorem foldl_and_viol_of_mem (acc : Verdict) (vs : List Verdict) (w : Verdict)
    (hacc : acc.status ≠ .conf) (hvs : ∀ v ∈ vs, v.status ≠ .conf)
    (hmem : w ∈ vs) (hw : w.status = .viol) :
    (vs.foldl Verdict.and acc).status = .viol := by
  induction vs generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.foldl]
      cases hmem with
      | head =>
          apply foldl_and_viol_of_acc
          · exact verdict_and_viol_of_right acc w hacc hw
          · intro v hv; exact hvs v (List.Mem.tail _ hv)
      | tail _ htail =>
          apply ih (Verdict.and acc x)
          · exact verdict_and_ne_conf acc x hacc (hvs x (List.Mem.head _))
          · intro v hv; exact hvs v (List.Mem.tail _ hv)
          · exact htail

private theorem foldl_and_ne_sat_of_acc (acc : Verdict) (vs : List Verdict)
    (hacc : acc.status ≠ .sat) :
    (vs.foldl Verdict.and acc).status ≠ .sat := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
      simp only [List.foldl]
      exact ih (Verdict.and acc x) (verdict_and_ne_sat_of_left_ne_sat acc x hacc)

private theorem foldl_and_ne_sat_of_mem (acc : Verdict) (vs : List Verdict) (w : Verdict)
    (hmem : w ∈ vs) (hw : w.status ≠ .sat) :
    (vs.foldl Verdict.and acc).status ≠ .sat := by
  induction vs generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.foldl]
      cases hmem with
      | head =>
          exact foldl_and_ne_sat_of_acc (Verdict.and acc w) xs
            (verdict_and_ne_sat_of_right_ne_sat acc w hw)
      | tail _ htail =>
          exact ih (Verdict.and acc x) htail

private theorem andAll_viol_of_mem (vs : List Verdict) (w : Verdict)
    (hall : ∀ x ∈ vs, x.status ≠ .conf)
    (hmem : w ∈ vs) (hw : w.status = .viol) :
    (Verdict.andAll vs).status = .viol := by
  cases vs with
  | nil => cases hmem
  | cons v rest =>
      simp only [Verdict.andAll]
      cases hmem with
      | head =>
          exact foldl_and_viol_of_acc w rest hw (fun x hx => hall x (List.Mem.tail _ hx))
      | tail _ htail =>
          exact foldl_and_viol_of_mem v rest w (hall v (List.Mem.head _))
            (fun x hx => hall x (List.Mem.tail _ hx)) htail hw

private theorem andAll_ne_sat_of_mem (vs : List Verdict) (w : Verdict)
    (hmem : w ∈ vs) (hw : w.status ≠ .sat) :
    (Verdict.andAll vs).status ≠ .sat := by
  cases vs with
  | nil => cases hmem
  | cons v rest =>
      simp only [Verdict.andAll]
      cases hmem with
      | head => exact foldl_and_ne_sat_of_acc w rest hw
      | tail _ htail => exact foldl_and_ne_sat_of_mem v rest w htail hw

private theorem andAll_ne_conf (vs : List Verdict)
    (hall : ∀ x ∈ vs, x.status ≠ .conf) :
    (Verdict.andAll vs).status ≠ .conf := by
  cases vs with
  | nil => simp [Verdict.andAll, Verdict.mkSat]
  | cons v rest =>
      simp only [Verdict.andAll]
      exact foldl_and_ne_conf v rest (hall v (List.Mem.head _))
        (fun x hx => hall x (List.Mem.tail _ hx))

private theorem mkSat_ne_conf : Verdict.mkSat.status ≠ .conf := by decide
private theorem mkUndet_ne_conf (u : UncertaintyItem) : (Verdict.mkUndet u).status ≠ .conf := by
  simp [Verdict.mkUndet]

/-- `lexDateLe` geciskenligi (`d₁ ≤ d₂` ve `d₂ ≤ d₃` ise `d₁ ≤ d₃`). -/
theorem lexDateLe_trans (d₁ d₂ d₃ : SimpleDate)
    (h12 : lexDateLe d₁ d₂ = true) (h23 : lexDateLe d₂ d₃ = true) :
    lexDateLe d₁ d₃ = true := by
  rcases d₁ with ⟨y1, m1, day1⟩
  rcases d₂ with ⟨y2, m2, day2⟩
  rcases d₃ with ⟨y3, m3, day3⟩
  unfold lexDateLe at h12 h23 ⊢
  simp only [bne_iff_ne, ne_eq] at h12 h23 ⊢
  split at h12 <;> split at h23
  · rename_i hy12 hy23
    simp only [decide_eq_true_eq] at h12 h23
    have hy13 : y1 < y3 := Nat.lt_trans h12 h23
    have hne : y1 ≠ y3 := Nat.ne_of_lt hy13
    simp [hne, hy13]
  · rename_i hy12 hy23
    have heq : y2 = y3 := Classical.byContradiction hy23
    subst heq
    simp [hy12, h12]
  · rename_i hy12 hy23
    have heq : y1 = y2 := Classical.byContradiction hy12
    subst heq
    simp [hy23, h23]
  · rename_i hy12 hy23
    have heq1 : y1 = y2 := Classical.byContradiction hy12
    have heq2 : y2 = y3 := Classical.byContradiction hy23
    subst heq1; subst heq2
    simp only [not_true_eq_false, ↓reduceIte]
    split at h12 <;> split at h23
    · rename_i hm12 hm23
      simp only [decide_eq_true_eq] at h12 h23
      have hm13 : m1 < m3 := Nat.lt_trans h12 h23
      have hne : m1 ≠ m3 := Nat.ne_of_lt hm13
      simp [hne, hm13]
    · rename_i hm12 hm23
      have heq : m2 = m3 := Classical.byContradiction hm23
      subst heq
      simp [hm12, h12]
    · rename_i hm12 hm23
      have heq : m1 = m2 := Classical.byContradiction hm12
      subst heq
      simp [hm23, h23]
    · rename_i hm12 hm23
      have heq1 : m1 = m2 := Classical.byContradiction hm12
      have heq2 : m2 = m3 := Classical.byContradiction hm23
      subst heq1; subst heq2
      simp only [not_true_eq_false, ↓reduceIte, decide_eq_true_eq] at h12 h23 ⊢
      exact Nat.le_trans h12 h23

/-- `lexDateLt` ile `lexDateLe` arasindaki temel ikilik: `d₁ < d₂` ancak ve ancak `¬ (d₂ ≤ d₁)`. -/
theorem lexDateLt_iff_not_lexDateLe (d₁ d₂ : SimpleDate) :
    lexDateLt d₁ d₂ = true ↔ lexDateLe d₂ d₁ = false := by
  rcases d₁ with ⟨y1, m1, day1⟩
  rcases d₂ with ⟨y2, m2, day2⟩
  unfold lexDateLt lexDateLe
  simp only [bne_iff_ne, ne_eq, Bool.eq_false_iff]
  by_cases hy : y1 = y2
  · subst hy
    simp only [not_true_eq_false, ↓reduceIte]
    by_cases hm : m1 = m2
    · subst hm
      simp only [not_true_eq_false, ↓reduceIte, decide_eq_true_eq]
      exact ⟨fun h hle => Nat.not_le_of_gt h hle, fun h => Nat.lt_of_not_le h⟩
    · have hm' : m2 ≠ m1 := Ne.symm hm
      simp only [hm, hm', ↓reduceIte, not_false_eq_true, decide_eq_true_eq]
      exact ⟨fun h hlt => Nat.lt_asymm h hlt,
             fun h => Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) hm⟩
  · have hy' : y2 ≠ y1 := Ne.symm hy
    simp only [hy, hy', ↓reduceIte, not_false_eq_true, decide_eq_true_eq]
    exact ⟨fun h hlt => Nat.lt_asymm h hlt,
           fun h => Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) hy⟩

/-! ### 10. Grup A: Alternatif yorum uzayi, tarih dogrulamasi ve yururluk takvimi teoremleri -/

/-- 7589/19-20 yururluk tarihi (`31 Temmuz 2026`) gecerli bir Miladi takvim tarihidir. -/
theorem law7589CutoffDate_valid :
    isValidSimpleDate law7589CutoffDate = true := by
  decide

/-- 7251/7 yururluk tarihi (`28 Temmuz 2020`) gecerli bir Miladi takvim tarihidir. -/
theorem law7251M7EffectiveDate_valid :
    isValidSimpleDate law7251M7EffectiveDate = true := by
  decide

/-- 7251/18 yururluk tarihi (`28 Temmuz 2020`) gecerli bir Miladi takvim tarihidir. -/
theorem law7251M18EffectiveDate_valid :
    isValidSimpleDate law7251M18EffectiveDate = true := by
  decide

/-- B2 regresyonu (1): yil `0` (`⟨0, 1, 1⟩` ve tum `d.year = 0` kayitlari) gecersiz sayilir. -/
theorem isValidSimpleDate_rejects_year_zero (d : SimpleDate) (hy : d.year = 0) :
    isValidSimpleDate d = false := by
  simp [isValidSimpleDate, hy]

/-- B2 regresyonu (2): `⟨0, 1, 1⟩` gecersizdir ve `evalTemporalRegime` uzerinde `.undet` doner. -/
theorem regression_year_zero_date_invalid_and_undet :
    isValidSimpleDate ⟨0, 1, 1⟩ = false ∧
    (evalTemporalRegime {
      filingDate := ⟨0, 1, 1⟩,
      evaluationDate := ⟨2026, 8, 10⟩,
      filingForm := .partialM109
    }).verdict.status = .undet := by
  decide

/-- B2 regresyonu (3): 1970 sinirinda saf sozlukbilimsel tarih siralamasi:
    - `1970-01-01` dava tarihine karsi `1969-12-31` islah ters kronolojidir (`.undet`).
    - `1969-12-31` dava tarihine karsi `1970-01-01` islah gecerli kronolojidir (`.sat`). -/
theorem regression_pre1970_boundary_lexicographic_chronology :
    lexDateLe ⟨1970, 1, 1⟩ ⟨1969, 12, 31⟩ = false ∧
    lexDateLe ⟨1969, 12, 31⟩ ⟨1970, 1, 1⟩ = true ∧
    (evalIslah r_separateRights {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨1970, 1, 1⟩,
      islahDate := ⟨1969, 12, 31⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }).verdict.status = .undet ∧
    (evalIslah r_separateRights {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨1969, 12, 31⟩,
      islahDate := ⟨1970, 1, 1⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }).verdict.status = .undet ∧
    (evalIslah r_separateRights {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2011, 12, 31⟩,
      islahDate := ⟨2012, 1, 1⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }).verdict.status = .sat := by
  decide

/-- Alternatif yorum varsayimi uzayi tam olarak iki varsayimdan olusur
    (`.separateStatutoryRights` ve `.sharedBudget`). -/
theorem allPartialAmendmentReadings_count :
    allPartialAmendmentReadings.length = 2 := by
  decide

/-- Herhangi bir `PartialAmendmentReading` kaydi `allPartialAmendmentReadings` listesinde yer alir. -/
theorem allPartialAmendmentReadings_exhaustive (r : PartialAmendmentReading) :
    r ∈ allPartialAmendmentReadings := by
  rcases r with ⟨b⟩
  cases b <;> decide

/-- `budgetMode`, `m109_4IncreaseIndependentOfM176Islah` koordinatini birebir yansitir. -/
theorem budgetMode_iff_independent (r : PartialAmendmentReading) :
    r.budgetMode = .separateStatutoryRights ↔ r.m109_4IncreaseIndependentOfM176Islah = true := by
  rcases r with ⟨b⟩
  cases b <;> simp [PartialAmendmentReading.budgetMode]

/-! ### 11. Grup B: Alt Sistem 1 - Zamansal rejim (`HMK m. 107`, `7589 Gecici m. 1/10`, `HMK m. 448/1`) teoremleri -/

/-- Gecersiz takvim tarihi veya `evaluationDate < filingDate` kronoloji hatasi
    asla `.sat` veya `.viol` uretmez; `.invalidDateOrChronology` ve `.undet` doner. -/
theorem temporal_invalid_dates_or_chronology_undet (inp : TemporalRegimeInput)
    (hBad : isValidSimpleDate inp.filingDate = false ∨
            isValidSimpleDate inp.evaluationDate = false ∨
            lexDateLe inp.filingDate inp.evaluationDate = false) :
    (evalTemporalRegime inp).disposition = .invalidDateOrChronology ∧
    (evalTemporalRegime inp).verdict.status = .undet := by
  unfold evalTemporalRegime
  rcases hBad with hf | he | ho
  · simp [hf, Verdict.mkUndet]
  · simp [he, Verdict.mkUndet]
  · cases isValidSimpleDate inp.filingDate <;>
      cases isValidSimpleDate inp.evaluationDate <;>
      simp [ho, Verdict.mkUndet]

/-- 7589/19 kesin kural: `2026-07-31` ve sonrasinda acilan herhangi bir `HMK m. 107`
    belirsiz alacak davasi, `pendingAtCutoff` ne olursa olsun daima mulga (`.viol`) sayilir. -/
theorem post7589_m107_always_repealed_viol (inp : TemporalRegimeInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hve : isValidSimpleDate inp.evaluationDate = true)
    (hord : lexDateLe inp.filingDate inp.evaluationDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.filingDate = true)
    (hform : inp.filingForm = .unquantifiedM107) :
    (evalTemporalRegime inp).disposition = .post7589M107Repealed ∧
    (evalTemporalRegime inp).legacyM107Allowed = false ∧
    (evalTemporalRegime inp).verdict.status = .viol := by
  simp [evalTemporalRegime, hvf, hve, hord, hpost, hform, Verdict.mkViol]

/-- Kesin yururluk gunu siniri (`2026-07-31`): tam yururluk gununde acilan `m. 107` davasi
    `.post7589M107Repealed` ve `.viol` sonucunu verir. -/
theorem post7589_cutoff_day_exact_m107_repealed (evalDate : SimpleDate)
    (hve : isValidSimpleDate evalDate = true)
    (hord : lexDateLe law7589CutoffDate evalDate = true)
    (pending : TriBool) :
    (evalTemporalRegime {
      filingDate := law7589CutoffDate,
      evaluationDate := evalDate,
      filingForm := .unquantifiedM107,
      pendingAtCutoff := pending
    }).verdict.status = .viol := by
  have hcut : isValidSimpleDate law7589CutoffDate = true := law7589CutoffDate_valid
  have hrefl : lexDateLe law7589CutoffDate law7589CutoffDate = true := by decide
  simp [evalTemporalRegime, hcut, hve, hord, hrefl, Verdict.mkViol]

/-- B1 (7589 Gecici m. 1/10): `m. 107` davalarinda zamansal gecis degerlendirmesi
    `pendingAtCutoff` alanindan bagimsizdir; kanun metninde yer almayan ek bir derdestlik engeli
    koymaz. (Kismi davada m. 109/4'un derhal uygulanmasi ise derdestligi arar.) -/
theorem pre7589_m107_gecici_m1_10_independent_of_pendingAtCutoff
    (inp : TemporalRegimeInput) (p1 p2 : TriBool)
    (hForm : inp.filingForm = .unquantifiedM107) :
    evalTemporalRegime { inp with pendingAtCutoff := p1 } =
    evalTemporalRegime { inp with pendingAtCutoff := p2 } := by
  unfold evalTemporalRegime
  simp only [hForm]

/-- B1 (7589 Gecici m. 1/10): `2026-07-31` oncesinde (`lexDateLt filingDate ⟨2026, 7, 31⟩`)
    acilan her `HMK m. 107` belirsiz alacak davasi, `pendingAtCutoff` (`.yes`, `.no`, `.unknown`)
    ve degerlendirme tarihinden bagimsiz olarak eski `m. 107` rejimine tabi olmaya devam eder. -/
theorem pre7589_m107_filed_before_cutoff_always_legacy_allowed (inp : TemporalRegimeInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hve : isValidSimpleDate inp.evaluationDate = true)
    (hord : lexDateLe inp.filingDate inp.evaluationDate = true)
    (hpreF : lexDateLt inp.filingDate law7589CutoffDate = true)
    (hform : inp.filingForm = .unquantifiedM107) :
    (evalTemporalRegime inp).disposition = .pre7589LegacyM107Allowed ∧
    (evalTemporalRegime inp).legacyM107Allowed = true ∧
    (evalTemporalRegime inp).verdict.status = .sat := by
  have hnotPost : lexDateLe law7589CutoffDate inp.filingDate = false :=
    (lexDateLt_iff_not_lexDateLe inp.filingDate law7589CutoffDate).mp hpreF
  simp [evalTemporalRegime, hvf, hve, hord, hnotPost, hform, Verdict.mkSat]

/-- B1 regresyonu: yururlukten bir gun once (`2026-07-30`) acilan `m. 107` davasi
    `pendingAtCutoff` degeri `.yes`, `.no` veya `.unknown` olsa dahi 7589 Gecici m. 1/10
    kapsaminda `.pre7589LegacyM107Allowed` ve `.sat` sonucunu verir. -/
theorem pre7589_day_before_cutoff_m107_allowed_all_pending_states (p : TriBool) :
    let res := evalTemporalRegime {
      filingDate := ⟨2026, 7, 30⟩,
      evaluationDate := ⟨2026, 9, 15⟩,
      filingForm := .unquantifiedM107,
      pendingAtCutoff := p
    }
    res.disposition = .pre7589LegacyM107Allowed ∧
    res.legacyM107Allowed = true ∧
    res.verdict.status = .sat := by
  cases p <;> decide

/-- `2026-07-31` ve sonrasinda acilan `HMK m. 109` kismi davada `m. 109/4` bir defalik
    talep artirimi olanagi aciktir. -/
theorem post7589_partial_m109_unlocks_m109_4 (inp : TemporalRegimeInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hve : isValidSimpleDate inp.evaluationDate = true)
    (hord : lexDateLe inp.filingDate inp.evaluationDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.filingDate = true)
    (hform : inp.filingForm = .partialM109) :
    (evalTemporalRegime inp).disposition = .post7589PartialM109WithM109_4 ∧
    (evalTemporalRegime inp).m109_4Available = true ∧
    (evalTemporalRegime inp).verdict.status = .sat := by
  simp [evalTemporalRegime, hvf, hve, hord, hpost, hform, Verdict.mkSat]

/-- `2026-07-31` oncesindeki degerlendirme tarihinde `m. 109/4` henuz yururlukte olmadigindan
    `m109_4Available = false` olur. -/
theorem pre7589_partial_m109_before_cutoff_no_m109_4 (inp : TemporalRegimeInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hve : isValidSimpleDate inp.evaluationDate = true)
    (hord : lexDateLe inp.filingDate inp.evaluationDate = true)
    (hpreF : lexDateLe law7589CutoffDate inp.filingDate = false)
    (hpreE : lexDateLt inp.evaluationDate law7589CutoffDate = true)
    (hform : inp.filingForm = .partialM109) :
    (evalTemporalRegime inp).disposition = .pre7589PartialM109LegacyPhase ∧
    (evalTemporalRegime inp).m109_4Available = false ∧
    (evalTemporalRegime inp).verdict.status = .sat := by
  simp [evalTemporalRegime, hvf, hve, hord, hpreF, hpreE, hform, Verdict.mkSat]

/-- HMK m. 448/1 derhal uygulanma koprusu: `2026-07-31` oncesinde acilan kismi davada
    `2026-07-31` ve sonrasinda `m. 109/4` olanagi derhal acilir. -/
theorem pre7589_partial_m109_post_cutoff_immediate_m448 (inp : TemporalRegimeInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hve : isValidSimpleDate inp.evaluationDate = true)
    (hord : lexDateLe inp.filingDate inp.evaluationDate = true)
    (hpreF : lexDateLe law7589CutoffDate inp.filingDate = false)
    (hpostE : lexDateLt inp.evaluationDate law7589CutoffDate = false)
    (hform : inp.filingForm = .partialM109)
    (hPend : inp.pendingAtCutoff ≠ .no) :
    (evalTemporalRegime inp).disposition = .pre7589PartialM109ImmediateM448 ∧
    (evalTemporalRegime inp).m109_4Available = true ∧
    (evalTemporalRegime inp).verdict.status = .sat := by
  have hp : (inp.pendingAtCutoff == .no) = false := beq_false_of_ne hPend
  simp [evalTemporalRegime, hvf, hve, hord, hpreF, hpostE, hform, hp, Verdict.mkSat]

/-- HMK m. 448/1 tarih ve kronoloji guvencesi: gecersiz tarih veya davadan onceki usul islemi
    `.invalidDateOrChronology` ve `.undet` verir. -/
theorem hmk_m448_invalid_date_or_chronology_undet (inp : HmkM448ActInput)
    (hBad : isValidSimpleDate inp.filingDate = false ∨
            isValidSimpleDate inp.proceduralActDate = false ∨
            isValidSimpleDate inp.amendmentEffectiveDate = false ∨
            lexDateLe inp.filingDate inp.proceduralActDate = false) :
    (evalHmkM448ProceduralAct inp).outcome = .invalidDateOrChronology ∧
    (evalHmkM448ProceduralAct inp).verdict.status = .undet := by
  unfold evalHmkM448ProceduralAct
  rcases hBad with hf | ha | he | ho
  · simp [hf, Verdict.mkUndet]
  · simp [ha, Verdict.mkUndet]
  · simp [he, Verdict.mkUndet]
  · cases isValidSimpleDate inp.filingDate <;>
      cases isValidSimpleDate inp.proceduralActDate <;>
      cases isValidSimpleDate inp.amendmentEffectiveDate <;>
      simp [ho, Verdict.mkUndet]

/-- M8 (HMK m. 448/1 celiski guvencesi): yururluk tarihinde veya sonrasinda yapilan bir islem
    (veya yururluk tarihinde/sonrasinda acilan bir davadaki islem) icin `actCompletedBeforeCut = .yes`
    iddiasi `.invalidDateOrChronology` ve `.undet` doner. -/
theorem hmk_m448_contradictory_post_cutoff_completed_before_cutoff_undet (inp : HmkM448ActInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hva : isValidSimpleDate inp.proceduralActDate = true)
    (hve : isValidSimpleDate inp.amendmentEffectiveDate = true)
    (hord : lexDateLe inp.filingDate inp.proceduralActDate = true)
    (hpost : lexDateLe inp.amendmentEffectiveDate inp.filingDate = true ∨
             lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate = true)
    (hclaim : inp.actCompletedBeforeCut = .yes) :
    (evalHmkM448ProceduralAct inp).outcome = .invalidDateOrChronology ∧
    (evalHmkM448ProceduralAct inp).verdict.status = .undet := by
  have hactPost : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate = true := by
    rcases hpost with hf | ha
    · exact lexDateLe_trans inp.amendmentEffectiveDate inp.filingDate inp.proceduralActDate hf hord
    · exact ha
  simp [evalHmkM448ProceduralAct, hvf, hva, hve, hord, hactPost, hclaim, Verdict.mkUndet]

/-- HMK m. 448/1: yeni usul kurali yururluge girmeden once tamamlanan usul islemi korunur. -/
theorem hmk_m448_completed_act_before_cutoff_preserved (inp : HmkM448ActInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hva : isValidSimpleDate inp.proceduralActDate = true)
    (hve : isValidSimpleDate inp.amendmentEffectiveDate = true)
    (hord : lexDateLe inp.filingDate inp.proceduralActDate = true)
    (hpre : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate = false)
    (hcomp : inp.actCompletedBeforeCut = .yes) :
    (evalHmkM448ProceduralAct inp).outcome = .completedActPreservedUnderPriorRule ∧
    (evalHmkM448ProceduralAct inp).priorCompletedActIntact = true ∧
    (evalHmkM448ProceduralAct inp).verdict.status = .sat := by
  simp [evalHmkM448ProceduralAct, hvf, hva, hve, hord, hpre, hcomp, Verdict.mkSat]

/-- HMK m. 448/1: yururluk oncesinde tamamlanmamis (`actCompletedBeforeCut = .no`) veya
    yururluk tarihinde/sonrasinda yapilan celiskisiz (`actCompletedBeforeCut ≠ .yes`)
    usul islemine yeni usul kurali derhal uygulanir. -/
theorem hmk_m448_incomplete_or_post_cutoff_act_immediate (inp : HmkM448ActInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hva : isValidSimpleDate inp.proceduralActDate = true)
    (hve : isValidSimpleDate inp.amendmentEffectiveDate = true)
    (hord : lexDateLe inp.filingDate inp.proceduralActDate = true)
    (hNoContra : inp.actCompletedBeforeCut ≠ .yes)
    (hCase : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate = true ∨
             inp.actCompletedBeforeCut = .no) :
    (evalHmkM448ProceduralAct inp).outcome = .newProceduralRuleAppliesImmediately ∧
    (evalHmkM448ProceduralAct inp).newRuleAppliesImmediately = true ∧
    (evalHmkM448ProceduralAct inp).verdict.status = .sat := by
  have hbeq : (inp.actCompletedBeforeCut == .yes) = false := beq_false_of_ne hNoContra
  rcases hCase with hpost | hno
  · simp [evalHmkM448ProceduralAct, hvf, hva, hve, hord, hpost, hbeq, Verdict.mkSat]
  · cases hle : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate <;>
      simp [evalHmkM448ProceduralAct, hvf, hva, hve, hord, hle, hno, Verdict.mkSat]

/-- HMK m. 448/1: yururluk oncesindeki usul isleminin tamamlanip tamamlanmadigi belirsizse
    (`.unknown`) sonuc `.undet` kalir. -/
theorem hmk_m448_unknown_completion_before_cutoff_undet (inp : HmkM448ActInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hva : isValidSimpleDate inp.proceduralActDate = true)
    (hve : isValidSimpleDate inp.amendmentEffectiveDate = true)
    (hord : lexDateLe inp.filingDate inp.proceduralActDate = true)
    (hpre : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate = false)
    (hunk : inp.actCompletedBeforeCut = .unknown) :
    (evalHmkM448ProceduralAct inp).outcome = .undeterminedCompletionStatus ∧
    (evalHmkM448ProceduralAct inp).verdict.status = .undet := by
  simp [evalHmkM448ProceduralAct, hvf, hva, hve, hord, hpre, hunk, Verdict.mkUndet]

/-! ### 12. Grup C: Alt Sistem 2 - Kismi dava ve `HMK m. 109/1, 3, 4` teoremleri -/

/-- Gecersiz dava tarihiyle `evalPartialActionFilingM109` `.invalidDate` ve `.undet` doner. -/
theorem partial_filing_invalid_date_undet (inp : PartialActionFilingInput)
    (hBad : isValidSimpleDate inp.filingDate = false) :
    (evalPartialActionFilingM109 inp).remainderStatus = .invalidDate ∧
    (evalPartialActionFilingM109 inp).verdict.status = .undet := by
  simp [evalPartialActionFilingM109, hBad, Verdict.mkUndet]

/-- HMK m. 109/1: talep konusu bolunemiyorsa (`claimDivisible = .no`) kismi dava acilmasi
    acik feragat durumundan bagimsiz olarak daima `.viol` olur. -/
theorem partial_filing_m109_1_indivisible_always_viol (inp : PartialActionFilingInput)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hno : inp.claimDivisible = .no) :
    (evalPartialActionFilingM109 inp).verdict.status = .viol := by
  cases hw : inp.expressWaiverAtFiling <;>
    simp [evalPartialActionFilingM109, hvf, hHmk, hno, hw, Verdict.and, Verdict.mkViol,
      Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- HMK m. 109/1: bolunebilirlik olgusu `.unknown` iken kismi dava asla `.sat` uretmez. -/
theorem partial_filing_m109_1_unknown_divisibility_never_sat (inp : PartialActionFilingInput)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (hunk : inp.claimDivisible = .unknown) :
    (evalPartialActionFilingM109 inp).verdict.status ≠ .sat := by
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [evalPartialActionFilingM109, hvf, Verdict.mkUndet]
  · cases hw : inp.expressWaiverAtFiling <;>
      simp [evalPartialActionFilingM109, hvf, hHmk, hunk, hw, Verdict.and,
        Verdict.mkSat, Verdict.mkUndet, statusAnd]

/-- HMK m. 109/3: acik feragat olmadigi surece (`expressWaiverAtFiling = .no`) kismi dava
    acilmasi kalan kisimdan feragat edildigi anlamina gelmez (`remainderWaived = false`). -/
theorem partial_filing_m109_3_no_implied_waiver (inp : PartialActionFilingInput)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hdiv : inp.claimDivisible = .yes)
    (hnowaiv : inp.expressWaiverAtFiling = .no) :
    (evalPartialActionFilingM109 inp).remainderStatus = .preservedNoImpliedWaiver ∧
    (evalPartialActionFilingM109 inp).remainderWaived = false ∧
    (evalPartialActionFilingM109 inp).verdict.status = .sat := by
  simp [evalPartialActionFilingM109, hvf, hHmk, hdiv, hnowaiv, Verdict.and, Verdict.mkSat, statusAnd]

/-- HMK m. 109/3 istisnasi: dava acilirken kalan kisimdan acikca feragat edildiyse
    (`expressWaiverAtFiling = .yes`), `remainderWaived = true` olarak kayda alinir. -/
theorem partial_filing_m109_3_express_waiver_recorded (inp : PartialActionFilingInput)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hdiv : inp.claimDivisible = .yes)
    (hwaiv : inp.expressWaiverAtFiling = .yes) :
    (evalPartialActionFilingM109 inp).remainderStatus = .expresslyWaivedAtFiling ∧
    (evalPartialActionFilingM109 inp).remainderWaived = true ∧
    (evalPartialActionFilingM109 inp).verdict.status = .sat := by
  simp [evalPartialActionFilingM109, hvf, hHmk, hdiv, hwaiv, Verdict.and, Verdict.mkSat, statusAnd]

/-- HMK m. 109/3 belirsizlik korunumu: acik feragat olgusu `.unknown` iken kalan kisim
    sessizce korunmus veya feragat edilmis sayilmaz; sonuc `.sat` olamaz. -/
theorem partial_filing_m109_3_unknown_waiver_never_silent_preserved (inp : PartialActionFilingInput)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hunk : inp.expressWaiverAtFiling = .unknown) :
    (evalPartialActionFilingM109 inp).remainderStatus = .waiverFactUnknown ∧
    (evalPartialActionFilingM109 inp).verdict.status ≠ .sat := by
  cases hd : inp.claimDivisible <;>
    simp [evalPartialActionFilingM109, hvf, hHmk, hd, hunk, Verdict.and,
      Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- Okuma ve kapsam regresyonlari: (i) 01.10.2011 oncesi kismi dava `.undet`; (ii) sinir
    tarihinde derdest olmayan kismi davada m. 109/4 kapali; (iii) sonradan feragat (m. 307-311)
    artirimi engeller; (iv) sure verilmeden yapilan m. 107/2 belirlemesi; (v) 2020 oncesi BAM
    kaldirmasi sonrasi islah `.undet`, Yargitay bozmasi sonrasi `.viol`. -/
theorem pca_reading_and_scope_regressions :
    (evalPartialActionFilingM109 {
      filingDate := ⟨2010, 3, 1⟩, claimDivisible := .yes,
      expressWaiverAtFiling := .no }).verdict.status = .undet ∧
    (evalTemporalRegime {
      filingDate := ⟨2024, 3, 1⟩, evaluationDate := ⟨2026, 9, 1⟩,
      filingForm := .partialM109, pendingAtCutoff := .no }).m109_4Available = false ∧
    (evalM109_4ClaimIncrease r_separateRights {
      party := some .plaintiff, filingDate := ⟨2026, 8, 3⟩, increaseDate := ⟨2026, 9, 1⟩,
      isPartialAction := .yes, claimDivisible := .yes, expressWaiverAtFiling := .no,
      remainderWaivedAfterFiling := .yes, investigationClosed := .no,
      priorM109_4IncreaseUsed := .no }).verdict.status = .viol ∧
    (evalM107_2ClaimQuantification {
      party := some .plaintiff, filingDate := ⟨2025, 3, 1⟩, quantificationDate := ⟨2025, 9, 1⟩,
      isUnquantifiedM107Action := .yes, claimBecameDeterminable := .yes,
      withinJudicialPeriod := .no, judicialPeriodNotYetSet := true,
      investigationClosed := .no }).verdict.status = .sat ∧
    (evalIslah r_separateRights {
      party := some .plaintiff, stage := some .postBamVacaturRemand, actionForm := some .partialM109,
      filingDate := ⟨2017, 3, 10⟩, remandDate := some ⟨2019, 2, 15⟩, islahDate := ⟨2019, 6, 20⟩,
      priorIslahCountByParty := some 0, priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes, investigationClosed := .no,
      firstInstancePerformedInvestigationActAfterRemand := .yes,
      undoesReversalComplianceStatus := .no }).verdict.status = .undet := by
  decide

/-- HMK m. 109/4 tarih ve kronoloji guvencesi: gecersiz tarih veya davadan onceki artirim
    daima `.undet` uretir ve zamanasimi kesilmesi dogurmaz. -/
theorem m109_4_invalid_date_or_chronology_undet (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hBad : isValidSimpleDate inp.filingDate = false ∨
            isValidSimpleDate inp.increaseDate = false ∨
            lexDateLe inp.filingDate inp.increaseDate = false) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .undet ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalM109_4ClaimIncrease
  rcases hBad with hf | hi | ho
  · simp [hf, Verdict.mkUndet]
  · simp [hi, Verdict.mkUndet]
  · cases isValidSimpleDate inp.filingDate <;>
      cases isValidSimpleDate inp.increaseDate <;>
      simp [ho, Verdict.mkUndet]

private theorem m109_4Checks_ne_conf (r : PartialAmendmentReading) (inp : M109_4IncreaseInput) :
    ∀ v ∈ m109_4Checks r inp, v.status ≠ .conf := by
  intro v hv
  simp only [m109_4Checks, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.party with
    | none => simp [Verdict.mkUndet]
    | some p => cases p <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.isPartialAction <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.claimDivisible <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.expressWaiverAtFiling <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.remainderWaivedAfterFiling <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.priorM109_4IncreaseUsed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.investigationClosed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · split
    · simp [Verdict.mkSat]
    · cases inp.priorIslahCountByParty with
      | none => simp [Verdict.mkUndet]
      | some n => cases n <;> simp [Verdict.mkSat, Verdict.mkViol]

private theorem evalM109_4_of_viol_check (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (w : Verdict) (hmem : w ∈ m109_4Checks r inp) (hw : w.status = .viol) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  have hviol : (Verdict.andAll (m109_4Checks r inp)).status = .viol :=
    andAll_viol_of_mem (m109_4Checks r inp) w (m109_4Checks_ne_conf r inp) hmem hw
  simp [evalM109_4ClaimIncrease, hvf, hvi, hord, hviol]

/-- 7589/20 yururluk siniri: `2026-07-31` oncesinde `HMK m. 109/4` talep artirimi yapilamaz
    (tum varsayimlarda `.viol`). -/
theorem m109_4_before_cutoff_always_viol (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hpre : lexDateLe law7589CutoffDate inp.increaseDate = false) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_not_in_force_before_2026_07_31")
  · simp [m109_4Checks, hpre]
  · simp [Verdict.mkViol]

/-- HMK m. 109/4 taraf kosulu: davali sifatiyla talep artirimi yapilamaz (`.viol`). -/
theorem m109_4_defendant_cannot_increase_claim_viol (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hdef : inp.party = some .defendant) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol := by
  exact (evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_claim_increase_requires_plaintiff")
    (by simp [m109_4Checks, hdef]) (by simp [Verdict.mkViol])).1

/-- HMK m. 109/4 tek kullanimlik siniri: ikinci kez `m. 109/4` talep artirimi
    (`priorM109_4IncreaseUsed = .yes`) tum varsayimlarda daima `.viol` olur. -/
theorem m109_4_second_increase_always_viol (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hused : inp.priorM109_4IncreaseUsed = .yes) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_second_increase_prohibited")
  · simp [m109_4Checks, hused]
  · simp [Verdict.mkViol]

/-- HMK m. 109/4 asama siniri: tahkikat sona erdikten sonra (`investigationClosed = .yes`)
    talep artirimi tum varsayimlarda `.viol` olur. -/
theorem m109_4_after_investigation_closed_always_viol (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hclosed : inp.investigationClosed = .yes) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_investigation_already_closed")
  · simp [m109_4Checks, hclosed]
  · simp [Verdict.mkViol]

/-- HMK m. 109/1 + m. 109/4: talep konusu bolunemiyorsa (`claimDivisible = .no`) talep artirimi `.viol` olur. -/
theorem m109_4_indivisible_claim_always_viol (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hno : inp.claimDivisible = .no) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol := by
  exact (evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_1_claim_not_divisible")
    (by simp [m109_4Checks, hno]) (by simp [Verdict.mkViol])).1

/-- HMK m. 109/4: kismi dava olmayan bir davada (`isPartialAction = .no`) `m. 109/4` uygulanamaz (`.viol`). -/
theorem m109_4_not_partial_action_always_viol (r : PartialAmendmentReading) (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hno : inp.isPartialAction = .no) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol := by
  exact (evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_requires_partial_action")
    (by simp [m109_4Checks, hno]) (by simp [Verdict.mkViol])).1

/-- HMK m. 109/3 + m. 109/4: dava acilirken kalan kisimdan acikca feragat edildiyse
    (`expressWaiverAtFiling = .yes`), sonradan `m. 109/4` talep artirimi yapilamaz (`.viol`). -/
theorem m109_4_express_waiver_bars_increase_always_viol (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hwaiv : inp.expressWaiverAtFiling = .yes) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .viol := by
  exact (evalM109_4_of_viol_check r inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_3_remainder_expressly_waived")
    (by simp [m109_4Checks, hwaiv]) (by simp [Verdict.mkViol])).1

/-- M5 (taraf, olgu ve kullanim gecmisi eksikligi korunumu): `party = none` veya
    `isPartialAction`, `claimDivisible`, `expressWaiverAtFiling`,
    `priorM109_4IncreaseUsed`, `investigationClosed` alanlarindan herhangi biri
    `.unknown` iken `evalM109_4ClaimIncrease` asla `.sat` uretmez. -/
theorem m109_4_unknown_required_fact_never_sat (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hunk : inp.party = none ∨
            inp.isPartialAction = .unknown ∨
            inp.claimDivisible = .unknown ∨
            inp.expressWaiverAtFiling = .unknown ∨
            inp.priorM109_4IncreaseUsed = .unknown ∨
            inp.investigationClosed = .unknown) :
    (evalM109_4ClaimIncrease r inp).verdict.status ≠ .sat ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalM109_4ClaimIncrease
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.increaseDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.increaseDate
      · simp [Verdict.mkUndet]
      · have hne : (Verdict.andAll (m109_4Checks r inp)).status ≠ .sat := by
          rcases hunk with h0 | h1 | h2 | h3 | h4 | h5
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_4_acting_party_unknown"))
              (by simp [m109_4Checks, h0]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_4_partial_action_status_unknown"))
              (by simp [m109_4Checks, h1]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_1_claim_divisibility_unknown"))
              (by simp [m109_4Checks, h2]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_3_express_waiver_unknown"))
              (by simp [m109_4Checks, h3]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_4_prior_increase_usage_unknown"))
              (by simp [m109_4Checks, h4]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m109_4Checks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m109_4_investigation_phase_unknown"))
              (by simp [m109_4Checks, h5]) (by simp [Verdict.mkUndet])
        have hbeq : ((Verdict.andAll (m109_4Checks r inp)).status == .sat) = false :=
          beq_false_of_ne hne
        simp [hbeq, hne]

/-- M5 (taraf eksikligi kesin `.undet`): diger tum kosullar saglansa dahi `party = none`
    birakildiginda `evalM109_4ClaimIncrease` kesin `.undet` doner. -/
theorem m109_4_missing_party_undet (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.increaseDate = true)
    (hparty : inp.party = none)
    (hpart : inp.isPartialAction = .yes)
    (hdiv : inp.claimDivisible = .yes)
    (hnowaiv : inp.expressWaiverAtFiling = .no)
    (hNoLater : inp.remainderWaivedAfterFiling = .no)
    (hopen : inp.investigationClosed = .no)
    (hunused : inp.priorM109_4IncreaseUsed = .no)
    (hnoIslah : inp.priorIslahCountByParty = some 0) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .undet ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect = .noneNotEstablished := by
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalM109_4ClaimIncrease, m109_4Checks, hvf, hvi, hord, hpost, hparty, hpart, hdiv,
      hnowaiv, hNoLater, hopen, hunused, hnoIslah, Verdict.andAll, Verdict.and, Verdict.mkSat,
      Verdict.mkUndet, statusAnd]

/-- M5 (`r_sharedBudget`): ortak butce varsayiminda `priorIslahCountByParty = none` birakildiginda
    `evalM109_4ClaimIncrease` asla `.sat` uretmez. -/
theorem m109_4_shared_budget_unknown_prior_islah_never_sat (inp : M109_4IncreaseInput)
    (hunk : inp.priorIslahCountByParty = none) :
    (evalM109_4ClaimIncrease r_sharedBudget inp).verdict.status ≠ .sat := by
  unfold evalM109_4ClaimIncrease
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.increaseDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.increaseDate
      · simp [Verdict.mkUndet]
      · have hne : (Verdict.andAll (m109_4Checks r_sharedBudget inp)).status ≠ .sat :=
          andAll_ne_sat_of_mem (m109_4Checks r_sharedBudget inp)
            (Verdict.mkUndet (.missingFact "hmk6100_m109_4_prior_islah_count_unknown_shared_reading"))
            (by simp [m109_4Checks, r_sharedBudget, hunk]) (by simp [Verdict.mkUndet])
        have hbeq : ((Verdict.andAll (m109_4Checks r_sharedBudget inp)).status == .sat) = false :=
          beq_false_of_ne hne
        simp [hbeq, hne]

/-- HMK m. 109/4 c. 1: kosullari saglanan bir defalik talep artirimi, davalinin muvafakati
    olmasa dahi (`defendantConsentToExpansion` her degerde, `.no` dahil) iddianin genisletilmesi
    yasagina tabi olmaksizin `.sat` olur. -/
theorem m109_4_valid_once_exempt_from_expansion_bar (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.increaseDate = true)
    (hparty : inp.party = some .plaintiff)
    (hpart : inp.isPartialAction = .yes)
    (hdiv : inp.claimDivisible = .yes)
    (hnowaiv : inp.expressWaiverAtFiling = .no)
    (hNoLater : inp.remainderWaivedAfterFiling = .no)
    (hopen : inp.investigationClosed = .no)
    (hunused : inp.priorM109_4IncreaseUsed = .no)
    (hnoIslah : inp.priorIslahCountByParty = some 0) :
    (evalM109_4ClaimIncrease r inp).verdict.status = .sat ∧
    (evalM109_4ClaimIncrease r inp).exemptFromExpansionProhibition = true := by
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalM109_4ClaimIncrease, m109_4Checks, hvf, hvi, hord, hpost, hparty, hpart, hdiv,
      hnowaiv, hNoLater, hopen, hunused, hnoIslah, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- HMK m. 109/4 c. 2: gecerli `m. 109/4` talep artiriminda artirilan kisim icin zamanasimi
    artirim tarihinden degil, geriye etkili olarak dava tarihinden itibaren kesilmis sayilir. -/
theorem m109_4_c2_prescription_retroactive_to_filing_date (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.increaseDate = true)
    (hparty : inp.party = some .plaintiff)
    (hpart : inp.isPartialAction = .yes)
    (hdiv : inp.claimDivisible = .yes)
    (hnowaiv : inp.expressWaiverAtFiling = .no)
    (hNoLater : inp.remainderWaivedAfterFiling = .no)
    (hopen : inp.investigationClosed = .no)
    (hunused : inp.priorM109_4IncreaseUsed = .no)
    (hnoIslah : inp.priorIslahCountByParty = some 0) :
    (evalM109_4ClaimIncrease r inp).prescriptionEffect =
      .retroactiveToOriginalFilingDate inp.filingDate ∧
    (evalM109_4ClaimIncrease r inp).prescriptionEffect ≠
      .asOfAmendmentDate inp.increaseDate := by
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalM109_4ClaimIncrease, m109_4Checks, hvf, hvi, hord, hpost, hparty, hpart, hdiv,
      hnowaiv, hNoLater, hopen, hunused, hnoIslah, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- `defendantConsentToExpansion` degerinin degismesi `evalM109_4ClaimIncrease` sonucunu hic degistirmez
    (iddianin genisletilmesi yasagindan tam muafiyet). -/
theorem m109_4_completely_independent_of_defendant_consent (r : PartialAmendmentReading)
    (inp : M109_4IncreaseInput) (c1 c2 : TriBool) :
    evalM109_4ClaimIncrease r { inp with defendantConsentToExpansion := c1 } =
    evalM109_4ClaimIncrease r { inp with defendantConsentToExpansion := c2 } := by
  rfl

/-! ### 12b. Grup C2: Alt Sistem 2b - Eski `HMK m. 107/2` (7251 m. 7) talep belirlemesi teoremleri -/

private theorem m107_2Checks_ne_conf (inp : M107_2QuantificationInput) :
    ∀ v ∈ m107_2Checks inp, v.status ≠ .conf := by
  intro v hv
  simp only [m107_2Checks, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.party with
    | none => simp [Verdict.mkUndet]
    | some p => cases p <;> simp [Verdict.mkSat, Verdict.mkViol]
  · cases inp.isUnquantifiedM107Action <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.claimBecameDeterminable <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.investigationClosed <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · split
    · cases inp.withinJudicialPeriod <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · simp [Verdict.mkSat]

private theorem evalM107_2_of_viol_check (inp : M107_2QuantificationInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvq : isValidSimpleDate inp.quantificationDate = true)
    (hord : lexDateLe inp.filingDate inp.quantificationDate = true)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true)
    (w : Verdict) (hmem : w ∈ m107_2Checks inp) (hw : w.status = .viol) :
    (evalM107_2ClaimQuantification inp).verdict.status = .viol ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect = .noneNotEstablished := by
  have hviol : (Verdict.andAll (m107_2Checks inp)).status = .viol :=
    andAll_viol_of_mem (m107_2Checks inp) w (m107_2Checks_ne_conf inp) hmem hw
  simp [evalM107_2ClaimQuantification, hvf, hvq, hord, hHmk, hviol]

/-- Eski `HMK m. 107/2` talep belirlemesi degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalM107_2ClaimQuantification_never_conf (inp : M107_2QuantificationInput) :
    (evalM107_2ClaimQuantification inp).verdict.status ≠ .conf := by
  unfold evalM107_2ClaimQuantification
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · split
      · exact mkUndet_ne_conf _
      · dsimp only
        have hnc := andAll_ne_conf (m107_2Checks inp) (m107_2Checks_ne_conf inp)
        split <;> exact hnc

/-- Eski `HMK m. 107/2` tarih ve kronoloji guvencesi: gecersiz tarih veya davadan once
    talep belirlemesi daima `.undet` uretir. -/
theorem m107_2_invalid_date_or_chronology_undet (inp : M107_2QuantificationInput)
    (hBad : isValidSimpleDate inp.filingDate = false ∨
            isValidSimpleDate inp.quantificationDate = false ∨
            lexDateLe inp.filingDate inp.quantificationDate = false) :
    (evalM107_2ClaimQuantification inp).verdict.status = .undet ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalM107_2ClaimQuantification
  rcases hBad with hf | hq | ho
  · simp [hf, Verdict.mkUndet]
  · simp [hq, Verdict.mkUndet]
  · cases isValidSimpleDate inp.filingDate <;>
      cases isValidSimpleDate inp.quantificationDate <;>
      simp [ho, Verdict.mkUndet]

/-- 7589/19 siniri: `2026-07-31` ve sonrasinda acilan davada `HMK m. 107/2` talep belirlemesi
    yapilamaz (`.viol`). -/
theorem m107_2_post7589_filing_always_viol (inp : M107_2QuantificationInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvq : isValidSimpleDate inp.quantificationDate = true)
    (hord : lexDateLe inp.filingDate inp.quantificationDate = true)
    (hpost : lexDateLe law7589CutoffDate inp.filingDate = true)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true) :
    (evalM107_2ClaimQuantification inp).verdict.status = .viol ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect = .noneNotEstablished := by
  apply evalM107_2_of_viol_check inp hvf hvq hord hHmk
    (Verdict.mkViol "hmk6100_m107_repealed_by_7589_m19")
  · simp [m107_2Checks, hpost]
  · simp [Verdict.mkViol]

/-- `HMK m. 107/2` taraf kosulu: davali sifatiyla talep belirlemesi yapilamaz (`.viol`). -/
theorem m107_2_defendant_cannot_quantify_viol (inp : M107_2QuantificationInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvq : isValidSimpleDate inp.quantificationDate = true)
    (hord : lexDateLe inp.filingDate inp.quantificationDate = true)
    (hdef : inp.party = some .defendant)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true) :
    (evalM107_2ClaimQuantification inp).verdict.status = .viol := by
  exact (evalM107_2_of_viol_check inp hvf hvq hord hHmk
    (Verdict.mkViol "hmk6100_m107_2_quantification_requires_plaintiff")
    (by simp [m107_2Checks, hdef]) (by simp [Verdict.mkViol])).1

/-- M5 (`HMK m. 107/2` eksik olgu/taraf guvencesi): `party = none`, zorunlu olgulardan
    herhangi biri `.unknown` veya `7251/7` yururlugu sonrasinda `withinJudicialPeriod = .unknown`
    iken `evalM107_2ClaimQuantification` asla `.sat` uretmez. -/
theorem m107_2_unknown_required_fact_never_sat (inp : M107_2QuantificationInput)
    (hunk : inp.party = none ∨
            inp.isUnquantifiedM107Action = .unknown ∨
            inp.claimBecameDeterminable = .unknown ∨
            inp.investigationClosed = .unknown ∨
            (lexDateLe law7251M7EffectiveDate inp.quantificationDate = true ∧
              inp.withinJudicialPeriod = .unknown ∧ inp.judicialPeriodNotYetSet = false)) :
    (evalM107_2ClaimQuantification inp).verdict.status ≠ .sat ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalM107_2ClaimQuantification
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvq : isValidSimpleDate inp.quantificationDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.quantificationDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate
        · simp [Verdict.mkUndet]
        have hne : (Verdict.andAll (m107_2Checks inp)).status ≠ .sat := by
          rcases hunk with h0 | h1 | h2 | h3 | ⟨h7251, h4, hSet⟩
          · exact andAll_ne_sat_of_mem (m107_2Checks inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m107_2_acting_party_unknown"))
              (by simp [m107_2Checks, h0]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m107_2Checks inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m107_2_action_status_unknown"))
              (by simp [m107_2Checks, h1]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m107_2Checks inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m107_2_determinability_unknown"))
              (by simp [m107_2Checks, h2]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m107_2Checks inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m107_2_investigation_phase_unknown"))
              (by simp [m107_2Checks, h3]) (by simp [Verdict.mkUndet])
          · exact andAll_ne_sat_of_mem (m107_2Checks inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m107_2_two_week_period_unknown"))
              (by simp [m107_2Checks, h7251, h4, hSet]) (by simp [Verdict.mkUndet])
        have hbeq : ((Verdict.andAll (m107_2Checks inp)).status == .sat) = false :=
          beq_false_of_ne hne
        simp [hbeq, hne]

/-- M9 Parca 1 (islah hakkindan tam bagimsizlik): `priorIslahCountByParty` degerinin
    degismesi (`none`, `some 0`, `some 1`, ...) `evalM107_2ClaimQuantification` sonucunu
    hic degistirmez; eski `HMK m. 107/2` talep belirlemesi islah degildir. -/
theorem m107_2_completely_independent_of_prior_islah (inp : M107_2QuantificationInput)
    (n1 n2 : Option Nat) :
    evalM107_2ClaimQuantification { inp with priorIslahCountByParty := n1 } =
    evalM107_2ClaimQuantification { inp with priorIslahCountByParty := n2 } := by
  rfl

/-- `HMK m. 107/2` iddianin genisletilmesi yasagindan muafiyet: davalinin muvafakati aranmaz. -/
theorem m107_2_completely_independent_of_defendant_consent (inp : M107_2QuantificationInput)
    (c1 c2 : TriBool) :
    evalM107_2ClaimQuantification { inp with defendantConsentToExpansion := c1 } =
    evalM107_2ClaimQuantification { inp with defendantConsentToExpansion := c2 } := by
  rfl

/-- M9 Parca 1 (eski HMK m. 107/2 talep belirlemesi, islah hakki tukenmis olsa dahi `.sat`):
    `2026-07-31` oncesinde acilmis belirsiz alacak davasinda, davaci daha once islah hakkini
    kullanmis olsa dahi (`priorIslahCountByParty = some (k + 1)` veya herhangi bir deger)
    `evalM107_2ClaimQuantification` `.sat` olur, islah hakkini tuketmez
    (`consumesIslahRight = false`) ve zamanasimini dava tarihine geriye yuruyerek keser. -/
theorem m107_2_quantification_valid_even_after_prior_islah_and_retroactive
    (inp : M107_2QuantificationInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvq : isValidSimpleDate inp.quantificationDate = true)
    (hord : lexDateLe inp.filingDate inp.quantificationDate = true)
    (hPre7589 : lexDateLt inp.filingDate law7589CutoffDate = true)
    (hparty : inp.party = some .plaintiff)
    (hm107 : inp.isUnquantifiedM107Action = .yes)
    (hdet : inp.claimBecameDeterminable = .yes)
    (hopen : inp.investigationClosed = .no)
    (hper : inp.withinJudicialPeriod = .yes)
    (hHmk : lexDateLe hmk6100EffectiveDate inp.filingDate = true) :
    (evalM107_2ClaimQuantification inp).verdict.status = .sat ∧
    (evalM107_2ClaimQuantification inp).exemptFromExpansionProhibition = true ∧
    (evalM107_2ClaimQuantification inp).consumesIslahRight = false ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect =
      .retroactiveToOriginalFilingDate inp.filingDate ∧
    (evalM107_2ClaimQuantification inp).prescriptionEffect ≠
      .asOfAmendmentDate inp.quantificationDate := by
  have hnotPost : lexDateLe law7589CutoffDate inp.filingDate = false :=
    (lexDateLt_iff_not_lexDateLe inp.filingDate law7589CutoffDate).mp hPre7589
  cases h7251 : lexDateLe law7251M7EffectiveDate inp.quantificationDate <;>
    simp [evalM107_2ClaimQuantification, m107_2Checks, hvf, hvq, hord, hHmk, hnotPost, hparty,
      hm107, hdet, hopen, hper, h7251, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-! ### 13. Grup D: Alt Sistem 3 - Usul islemlerinin islahi (`HMK m. 176/1-2 & m. 177/1-2`) teoremleri -/

/-- Islah tarih, asama ve kronoloji guvencesi: gecersiz tarih, davadan once islah,
    belirtilmemis yargilama asamasi (`stage = none`) veya bozma/kaldirma sonrasi asamada
    eksik/gecersiz/celiskili iade tarihi daima `.undet` doner. -/
theorem islah_invalid_date_or_chronology_undet (r : PartialAmendmentReading) (inp : IslahInput)
    (hBad : isValidSimpleDate inp.filingDate = false ∨
            isValidSimpleDate inp.islahDate = false ∨
            lexDateLe inp.filingDate inp.islahDate = false ∨
            inp.stage = none ∨
            (∃ st : IslahStage, inp.stage = some st ∧ st.isPostRemand = true ∧
              match inp.remandDate with
              | none => True
              | some rd =>
                  isValidSimpleDate rd = false ∨
                  lexDateLe inp.filingDate rd = false ∨
                  lexDateLe rd inp.islahDate = false)) :
    (evalIslah r inp).verdict.status = .undet ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalIslah
  cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
  · cases isValidSimpleDate inp.filingDate <;> cases isValidSimpleDate inp.islahDate <;>
      cases lexDateLe inp.filingDate inp.islahDate <;> simp [Verdict.mkUndet]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hBad with hf | hi | ho | hnoneStage | hrem
  · simp [hf, Verdict.mkUndet]
  · simp [hi, Verdict.mkUndet]
  · cases isValidSimpleDate inp.filingDate <;>
      cases isValidSimpleDate inp.islahDate <;>
      simp [ho, Verdict.mkUndet]
  · cases hvf : isValidSimpleDate inp.filingDate
    · simp [Verdict.mkUndet]
    · cases hvi : isValidSimpleDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hord : lexDateLe inp.filingDate inp.islahDate
        · simp [Verdict.mkUndet]
        · simp [islahStageDateError, hnoneStage, Verdict.mkUndet]
  · rcases hrem with ⟨st, hst, hpr, hrd⟩
    cases hvf : isValidSimpleDate inp.filingDate
    · simp [Verdict.mkUndet]
    · cases hvi : isValidSimpleDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hord : lexDateLe inp.filingDate inp.islahDate
        · simp [Verdict.mkUndet]
        · cases st
          · simp [IslahStage.isPostRemand] at hpr
          · cases hr : inp.remandDate
            · simp [islahStageDateError, hst, hr, Verdict.mkUndet]
            · rename_i rd
              simp only [hr] at hrd
              rcases hrd with hvr | hfr | hri
              · simp [islahStageDateError, hst, hr, hvr, Verdict.mkUndet]
              · cases hv : isValidSimpleDate rd <;>
                  simp [islahStageDateError, hst, hr, hv, hfr, Verdict.mkUndet]
              · cases hv : isValidSimpleDate rd <;>
                  cases hf' : lexDateLe inp.filingDate rd <;>
                  simp [islahStageDateError, hst, hr, hv, hf', hri, Verdict.mkUndet]
          · cases hr : inp.remandDate
            · simp [islahStageDateError, hst, hr, Verdict.mkUndet]
            · rename_i rd
              simp only [hr] at hrd
              rcases hrd with hvr | hfr | hri
              · simp [islahStageDateError, hst, hr, hvr, Verdict.mkUndet]
              · cases hv : isValidSimpleDate rd <;>
                  simp [islahStageDateError, hst, hr, hv, hfr, Verdict.mkUndet]
              · cases hv : isValidSimpleDate rd <;>
                  cases hf' : lexDateLe inp.filingDate rd <;>
                  simp [islahStageDateError, hst, hr, hv, hf', hri, Verdict.mkUndet]

/-- M5 (yargilama asamasi eksikligi): `stage = none` iken `evalIslah` bozma sonrasi
    tahkikat denetimini asla atlamaz; tum kosullarda kesin `.undet` doner. -/
theorem islah_missing_stage_always_undet (r : PartialAmendmentReading) (inp : IslahInput)
    (hStageNone : inp.stage = none) :
    (evalIslah r inp).verdict.status = .undet ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished :=
  islah_invalid_date_or_chronology_undet r inp (Or.inr (Or.inr (Or.inr (Or.inl hStageNone))))

/-- Gecerli islah tarih onkosulu (hem olagan hem bozma/kaldirma sonrasi). -/
def IslahDatesValid (inp : IslahInput) : Prop :=
  isValidSimpleDate inp.filingDate = true ∧
  isValidSimpleDate inp.islahDate = true ∧
  lexDateLe inp.filingDate inp.islahDate = true ∧
  islahStageDateError inp = none ∧
  lexDateLe hmk6100EffectiveDate inp.islahDate = true

private theorem islahChecks_ne_conf (r : PartialAmendmentReading) (inp : IslahInput) :
    ∀ v ∈ islahChecks r inp, v.status ≠ .conf := by
  intro v hv
  unfold islahChecks at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hpost
  · cases inp.party <;> simp [Verdict.mkSat, Verdict.mkUndet]
  · cases inp.stage <;> simp [Verdict.mkSat, Verdict.mkUndet]
  · cases inp.priorIslahCountByParty with
    | none => simp [Verdict.mkUndet]
    | some n => cases n <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split
    · simp [Verdict.mkSat]
    · cases inp.priorM109_4IncreaseUsedByParty <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · cases inp.increasesClaimAmount <;> simp [Verdict.mkSat, Verdict.mkUndet]
  · cases inp.actionForm with
    | none =>
        cases inp.increasesClaimAmount <;> simp [Verdict.mkSat, Verdict.mkUndet]
    | some f =>
        cases f
        · dsimp only
          split <;> simp [Verdict.mkSat, Verdict.mkViol]
        · simp [Verdict.mkSat]
        · simp [Verdict.mkSat]
  · cases inp.investigationClosed <;> cases inp.stage with
    | none => simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    | some st => cases st <;> simp [IslahStage.isPostRemand, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  · by_cases hpr : (match inp.stage with | some st => st.isPostRemand | none => false) = true
    · simp only [hpr, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpost
      rcases hpost with rfl | rfl | rfl
      · split
        · simp [Verdict.mkSat]
        · split <;> simp [Verdict.mkViol, Verdict.mkUndet]
      · cases inp.firstInstancePerformedInvestigationActAfterRemand <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
      · cases inp.undoesReversalComplianceStatus <;>
          simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · simp [hpr] at hpost

private theorem evalIslah_of_viol_check (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (w : Verdict)
    (hmem : w ∈ islahChecks r inp) (hw : w.status = .viol) :
    (evalIslah r inp).verdict.status = .viol ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  rcases hd with ⟨hvf, hvi, hord, hnone, hHmk⟩
  have hviol : (Verdict.andAll (islahChecks r inp)).status = .viol :=
    andAll_viol_of_mem (islahChecks r inp) w (islahChecks_ne_conf r inp) hmem hw
  simp [evalIslah, hvf, hvi, hord, hnone, hHmk, hviol]

/-- HMK m. 176/2 kesin kural: ayni tarafin ikinci islahi (`priorIslahCountByParty = some (k + 1)`)
    hem olagan hem bozma/kaldirma sonrasi asamalarda ve tum varsayimlarda daima `.viol` olur. -/
theorem islah_m176_2_second_attempt_always_viol (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (k : Nat)
    (hPrior : inp.priorIslahCountByParty = some (k + 1)) :
    (evalIslah r inp).verdict.status = .viol ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m176_2_party_already_used_islah")
  · simp [islahChecks, hPrior]
  · simp [Verdict.mkViol]

/-- M5 (taraf eksikligi): `party = none` iken `evalIslah` tum yorum varsayimlarinda asla `.sat` uretmez. -/
theorem islah_missing_party_never_sat (r : PartialAmendmentReading) (inp : IslahInput)
    (hPartyNone : inp.party = none) :
    (evalIslah r inp).verdict.status ≠ .sat ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hne : (Verdict.andAll (islahChecks r inp)).status ≠ .sat :=
            andAll_ne_sat_of_mem (islahChecks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m176_acting_party_unknown"))
              (by simp [islahChecks, hPartyNone]) (by simp [Verdict.mkUndet])
          have hbeq : ((Verdict.andAll (islahChecks r inp)).status == .sat) = false :=
            beq_false_of_ne hne
          simp [hbeq, hne]
        · simp [Verdict.mkUndet]

/-- M5 (miktar artirimi bayragi eksikligi): `increasesClaimAmount = .unknown` iken `evalIslah`
    zamanasimi etkisini sessizce yok saymaz; asla `.sat` uretmez ve `.noneNotEstablished` doner. -/
theorem islah_unknown_increases_claim_amount_never_sat (r : PartialAmendmentReading) (inp : IslahInput)
    (hUnk : inp.increasesClaimAmount = .unknown) :
    (evalIslah r inp).verdict.status ≠ .sat ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hne : (Verdict.andAll (islahChecks r inp)).status ≠ .sat :=
            andAll_ne_sat_of_mem (islahChecks r inp)
              (Verdict.mkUndet (.missingFact "hmk6100_m176_claim_increase_flag_unknown"))
              (by simp [islahChecks, hUnk]) (by simp [Verdict.mkUndet])
          have hbeq : ((Verdict.andAll (islahChecks r inp)).status == .sat) = false :=
            beq_false_of_ne hne
          simp [hbeq, hne]
        · simp [Verdict.mkUndet]

/-- M5 (kullanim gecmisi eksikligi): `priorIslahCountByParty = none` iken `evalIslah`
    tum yorum varsayimlarinda asla `.sat` uretmez. -/
theorem islah_m176_2_unknown_prior_count_never_sat (r : PartialAmendmentReading) (inp : IslahInput)
    (hUnk : inp.priorIslahCountByParty = none) :
    (evalIslah r inp).verdict.status ≠ .sat := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact andAll_ne_sat_of_mem (islahChecks r inp)
            (Verdict.mkUndet (.missingFact "hmk6100_m176_2_prior_islah_count_unknown"))
            (by simp [islahChecks, hUnk]) (by simp [Verdict.mkUndet])
        · simp [Verdict.mkUndet]

/-- HMK m. 176/2 taraf bagimsizligi: karsi tarafin daha once islah yapmis olmasi,
    bu tarafin islah degerlendirmesini hic etkilemez. -/
theorem islah_m176_2_other_party_islah_does_not_exhaust_own_right
    (r : PartialAmendmentReading) (inp : IslahInput) (n1 n2 : Option Nat) :
    evalIslah r { inp with otherPartyPriorIslahCount := n1 } =
    evalIslah r { inp with otherPartyPriorIslahCount := n2 } := by
  rfl

/-- HMK m. 177/1: olagan ilk derece yargilamasinda tahkikat sona erdikten sonra
    (`investigationClosed = .yes`) islah daima `.viol` olur. -/
theorem islah_m177_1_ordinary_after_investigation_closed_always_viol
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp)
    (hStage : inp.stage = some .ordinaryFirstInstance)
    (hClosed : inp.investigationClosed = .yes) :
    (evalIslah r inp).verdict.status = .viol := by
  exact (evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m177_1_investigation_already_closed")
    (by simp [islahChecks, hStage, hClosed, IslahStage.isPostRemand])
    (by simp [Verdict.mkViol])).1

/-- HMK m. 177/1 belirsizlik korunumu: olagan asamada tahkikat durumu `.unknown` iken
    islah asla `.sat` uretmez. -/
theorem islah_m177_1_ordinary_unknown_investigation_never_sat
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hStage : inp.stage = some .ordinaryFirstInstance)
    (hUnk : inp.investigationClosed = .unknown) :
    (evalIslah r inp).verdict.status ≠ .sat := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact andAll_ne_sat_of_mem (islahChecks r inp)
            (Verdict.mkUndet (.missingFact "hmk6100_m177_1_investigation_phase_unknown"))
            (by simp [islahChecks, hStage, hUnk, IslahStage.isPostRemand])
            (by simp [Verdict.mkUndet])
        · simp [Verdict.mkUndet]

/-- HMK m. 177/1: olagan ilk derece yargilamasinda tahkikat bitmeden yapilan ilk islah,
    bozma-sonrasi alanlar `.unknown` kalsa dahi tum varsayimlarda `.sat` olur. -/
theorem islah_m177_1_ordinary_valid_sat (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (p : ActingParty)
    (hParty : inp.party = some p)
    (hStage : inp.stage = some .ordinaryFirstInstance)
    (hForm : inp.actionForm = some .partialM109)
    (hFirst : inp.priorIslahCountByParty = some 0)
    (hNoPrior109 : inp.priorM109_4IncreaseUsedByParty = .no)
    (hIncKnown : inp.increasesClaimAmount = .yes ∨ inp.increasesClaimAmount = .no)
    (hOpen : inp.investigationClosed = .no) :
    (evalIslah r inp).verdict.status = .sat := by
  rcases hd with ⟨hvf, hvi, hord, hnone⟩
  rcases r with ⟨b⟩
  rcases hIncKnown with hInc | hInc <;> cases b <;>
    simp [evalIslah, islahChecks, hvf, hvi, hord, hnone, hParty, hStage, hForm, hFirst,
      hNoPrior109, hInc, hOpen, IslahStage.isPostRemand, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-- M7 (7251/18 yururluk tarihi `2020-07-28`): 28 Temmuz 2020 oncesinde Yargitay bozmasi
    sonrasi islah (BAM kaldirmasi sonrasi islahta `.undet`, bkz. `pca_reading_and_scope_regressions`), baglayici Yargitay IBBGK 4.2.1948 E.1944/10 K.1948/3 ve 6.5.2016
    E.2015/1 K.2016/1 kararlari geregince tum varsayimlarda `.viol` olur. -/
theorem islah_m177_2_before_7251_m18_always_viol
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp)
    (hStage : inp.stage = some .postYargitayReversalRemand)
    (hPre7251 : lexDateLe law7251M18EffectiveDate inp.islahDate = false) :
    (evalIslah r inp).verdict.status = .viol ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m177_2_post_remand_islah_barred_before_7251_m18_2020_07_28")
  · have hne : (some IslahStage.postYargitayReversalRemand == some IslahStage.postBamVacaturRemand) = false := rfl
    simp [islahChecks, IslahStage.isPostRemand, hStage, hPre7251, hne]
  · simp [Verdict.mkViol]

/-- M7 regresyonu: 2019 yilinda (7251/18 oncesi) bozma sonrasi yapilmak istenen islah,
    ilk derece mahkemesi tahkikat islemi yapsa dahi `.viol` doner (asla `.sat` degil). -/
theorem regression_2019_post_remand_islah_viol :
    let pre7251PostRemand : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .postYargitayReversalRemand,
      actionForm := some .partialM109,
      filingDate := ⟨2017, 3, 10⟩,
      remandDate := some ⟨2019, 2, 15⟩,
      islahDate := ⟨2019, 6, 20⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes,
      investigationClosed := .no,
      firstInstancePerformedInvestigationActAfterRemand := .yes,
      undoesReversalComplianceStatus := .no
    }
    (evalIslah r_separateRights pre7251PostRemand).verdict.status = .viol ∧
    (evalIslah r_sharedBudget pre7251PostRemand).verdict.status = .viol := by
  decide

/-- HMK m. 177/2 c. 1 (7251/18) kesin siniri: Yargitay bozmasi veya BAM kaldirmasi sonrasinda
    ilk derece mahkemesi tahkikata iliskin bir islem yapmadikca
    (`firstInstancePerformedInvestigationActAfterRemand = .no`) islah tum varsayimlarda `.viol` olur. -/
theorem islah_m177_2_post_remand_without_investigation_act_always_viol
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (st : IslahStage)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hNoAct : inp.firstInstancePerformedInvestigationActAfterRemand = .no) :
    (evalIslah r inp).verdict.status = .viol ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m177_2_no_investigation_act_after_remand")
  · simp [islahChecks, hStage, hPost, hNoAct]
  · simp [Verdict.mkViol]

/-- HMK m. 177/2 c. 1 belirsizlik korunumu: bozma/kaldirma sonrasinda tahkikat islemi yapilip
    yapilmadigi `.unknown` iken islah asla `.sat` uretmez. -/
theorem islah_m177_2_post_remand_unknown_investigation_act_never_sat
    (r : PartialAmendmentReading) (inp : IslahInput) (st : IslahStage)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hUnk : inp.firstInstancePerformedInvestigationActAfterRemand = .unknown) :
    (evalIslah r inp).verdict.status ≠ .sat := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact andAll_ne_sat_of_mem (islahChecks r inp)
            (Verdict.mkUndet (.missingFact "hmk6100_m177_2_post_remand_investigation_act_unknown"))
            (by simp [islahChecks, hStage, hPost, hUnk])
            (by simp [Verdict.mkUndet])
        · simp [Verdict.mkUndet]

/-- HMK m. 177/2 c. 2 kesin siniri: bozma/kaldirma sonrasi islah, bozmaya uymakla ortaya cikan
    hukuki durumu ortadan kaldiriyorsa (`undoesReversalComplianceStatus = .yes`), ilk derece
    mahkemesi tahkikat islemi yapmis olsa dahi tum varsayimlarda `.viol` olur. -/
theorem islah_m177_2_c2_undoes_reversal_compliance_always_viol
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (st : IslahStage)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hUndo : inp.undoesReversalComplianceStatus = .yes) :
    (evalIslah r inp).verdict.status = .viol ∧
    (evalIslah r inp).prescriptionEffect = .noneNotEstablished := by
  apply evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m177_2_c2_undoes_reversal_compliance_status")
  · simp [islahChecks, hStage, hPost, hUndo]
  · simp [Verdict.mkViol]

/-- HMK m. 177/2 c. 2 belirsizlik korunumu: bozmaya uymakla olusan hukuki duruma etki
    `.unknown` iken bozma/kaldirma sonrasi islah asla `.sat` uretmez. -/
theorem islah_m177_2_c2_unknown_compliance_impact_never_sat
    (r : PartialAmendmentReading) (inp : IslahInput) (st : IslahStage)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hUnk : inp.undoesReversalComplianceStatus = .unknown) :
    (evalIslah r inp).verdict.status ≠ .sat := by
  unfold evalIslah
  cases hvf : isValidSimpleDate inp.filingDate
  · simp [Verdict.mkUndet]
  · cases hvi : isValidSimpleDate inp.islahDate
    · simp [Verdict.mkUndet]
    · cases hord : lexDateLe inp.filingDate inp.islahDate
      · simp [Verdict.mkUndet]
      · cases hHmk : lexDateLe hmk6100EffectiveDate inp.islahDate
        · simp [Verdict.mkUndet]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases herr : islahStageDateError inp
        · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact andAll_ne_sat_of_mem (islahChecks r inp)
            (Verdict.mkUndet (.missingFact "hmk6100_m177_2_c2_reversal_compliance_impact_unknown"))
            (by simp [islahChecks, hStage, hPost, hUnk])
            (by simp [Verdict.mkUndet])
        · simp [Verdict.mkUndet]

/-- HMK m. 177/2: bozma/kaldirma sonrasinda yeni tahkikat sona erdikten sonra
    (`investigationClosed = .yes`) islah daima `.viol` olur. -/
theorem islah_m177_2_post_remand_after_new_investigation_closed_always_viol
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (st : IslahStage)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hClosed : inp.investigationClosed = .yes) :
    (evalIslah r inp).verdict.status = .viol := by
  exact (evalIslah_of_viol_check r inp hd
    (Verdict.mkViol "hmk6100_m177_2_post_remand_investigation_closed")
    (by simp [islahChecks, hStage, hPost, hClosed])
    (by simp [Verdict.mkViol])).1

/-- HMK m. 177/2 (7251/18): 28.07.2020 ve sonrasinda hem Yargitay bozmasi hem BAM kaldirmasi
    sonrasinda, ilk derece mahkemesi tahkikat islemi yaptiysa, yeni tahkikat bitmediyse,
    taraf ilk kez islah yapiyorsa ve bozmaya uyma hukuki durumu bozulmuyorsa islah `.sat` olur. -/
theorem islah_m177_2_post_remand_valid_sat_both_remand_routes
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (p : ActingParty) (st : IslahStage)
    (hParty : inp.party = some p)
    (hStage : inp.stage = some st)
    (hPost : st.isPostRemand = true)
    (hEff7251 : lexDateLe law7251M18EffectiveDate inp.islahDate = true)
    (hForm : inp.actionForm = some .partialM109)
    (hFirst : inp.priorIslahCountByParty = some 0)
    (hNoPrior109 : inp.priorM109_4IncreaseUsedByParty = .no)
    (hIncKnown : inp.increasesClaimAmount = .yes ∨ inp.increasesClaimAmount = .no)
    (hOpen : inp.investigationClosed = .no)
    (hInvAct : inp.firstInstancePerformedInvestigationActAfterRemand = .yes)
    (hNoUndo : inp.undoesReversalComplianceStatus = .no) :
    (evalIslah r inp).verdict.status = .sat := by
  rcases hd with ⟨hvf, hvi, hord, hnone⟩
  rcases r with ⟨b⟩
  rcases hIncKnown with hInc | hInc <;> cases b <;>
    simp [evalIslah, islahChecks, hvf, hvi, hord, hnone, hParty, hStage, hPost, hEff7251,
      hForm, hFirst, hNoPrior109, hInc, hOpen, hInvAct, hNoUndo, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-- Klasik kismi davada (`actionForm = some .partialM109`) HMK m. 176-177 islahla talep
    artiriminda zamanasimi kesilme tarihi islah tarihidir. -/
theorem islah_partial_claim_increase_prescription_at_amendment_date
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (p : ActingParty)
    (hParty : inp.party = some p)
    (hStage : inp.stage = some .ordinaryFirstInstance)
    (hForm : inp.actionForm = some .partialM109)
    (hFirst : inp.priorIslahCountByParty = some 0)
    (hNoPrior109 : inp.priorM109_4IncreaseUsedByParty = .no)
    (hOpen : inp.investigationClosed = .no)
    (hInc : inp.increasesClaimAmount = .yes) :
    (evalIslah r inp).prescriptionEffect = .asOfAmendmentDate inp.islahDate := by
  rcases hd with ⟨hvf, hvi, hord, hnone, hHmk⟩
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalIslah, islahChecks, hvf, hvi, hord, hnone, hHmk, hParty, hStage, hForm, hFirst,
      hNoPrior109, hOpen, hInc, IslahStage.isPostRemand, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-- M9 Parca 1 karsitlik teoremi: ayni `2026-07-31` oncesi dava tarihinde acilan davada
    bagimsiz eski `HMK m. 107/2` talep belirlemesi (davacinin daha once islah yapmis olmasi
    `priorIslahCountByParty = some 1` halinde dahi `.sat`) zamanasimini dava tarihinden
    itibaren keserken, klasik `HMK m. 109` kismi dava islahi yalniz islah tarihinde keser. -/
theorem prescription_contrast_legacy_m107_2_vs_classic_partial_islah
    (r : PartialAmendmentReading) (filingDate actionDate : SimpleDate)
    (hvf : isValidSimpleDate filingDate = true)
    (hva : isValidSimpleDate actionDate = true)
    (hord : lexDateLe filingDate actionDate = true)
    (hPre7589 : lexDateLt filingDate law7589CutoffDate = true)
    (hHmk : lexDateLe hmk6100EffectiveDate filingDate = true) :
    let legacy107Res := evalM107_2ClaimQuantification {
      party := some .plaintiff,
      filingDate := filingDate,
      quantificationDate := actionDate,
      isUnquantifiedM107Action := .yes,
      claimBecameDeterminable := .yes,
      withinJudicialPeriod := .yes,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorIslahCountByParty := some 1
    }
    let classicPartialRes := evalIslah r {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := filingDate,
      islahDate := actionDate,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes,
      investigationClosed := .no
    }
    legacy107Res.verdict.status = .sat ∧
    legacy107Res.consumesIslahRight = false ∧
    legacy107Res.prescriptionEffect = .retroactiveToOriginalFilingDate filingDate ∧
    classicPartialRes.prescriptionEffect = .asOfAmendmentDate actionDate ∧
    legacy107Res.prescriptionEffect ≠ classicPartialRes.prescriptionEffect := by
  have hnotPost : lexDateLe law7589CutoffDate filingDate = false :=
    (lexDateLt_iff_not_lexDateLe filingDate law7589CutoffDate).mp hPre7589
  have hHmkA := lexDateLe_trans _ _ _ hHmk hord
  rcases r with ⟨b⟩
  cases h7251 : lexDateLe law7251M7EffectiveDate actionDate <;> cases b <;>
    simp [evalM107_2ClaimQuantification, m107_2Checks, evalIslah, islahStageDateError,
      islahChecks, hvf, hva, hord, hHmk, hHmkA, hnotPost, h7251, IslahStage.isPostRemand,
      Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- Talep artirimi icermeyen gecerli islah (orn. vakia/delil islahi) `.notApplicableNoClaimIncrease` doner. -/
theorem islah_non_monetary_prescription_not_applicable
    (r : PartialAmendmentReading) (inp : IslahInput)
    (hd : IslahDatesValid inp) (p : ActingParty)
    (hParty : inp.party = some p)
    (hStage : inp.stage = some .ordinaryFirstInstance)
    (hForm : inp.actionForm = some .partialM109)
    (hFirst : inp.priorIslahCountByParty = some 0)
    (hNoPrior109 : inp.priorM109_4IncreaseUsedByParty = .no)
    (hOpen : inp.investigationClosed = .no)
    (hNoInc : inp.increasesClaimAmount = .no) :
    (evalIslah r inp).prescriptionEffect = .notApplicableNoClaimIncrease := by
  rcases hd with ⟨hvf, hvi, hord, hnone, hHmk⟩
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalIslah, islahChecks, hvf, hvi, hord, hnone, hHmk, hParty, hStage, hForm, hFirst,
      hNoPrior109, hOpen, hNoInc, IslahStage.isPostRemand, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-- 2026 reformu karsitlik teoremi (`HMK m. 109/4 c. 2` vs. klasik `HMK m. 176-177` islah):
    ayni dava tarihi (`filingDate`) ve ayni artirim tarihi (`actionDate`, `2026-07-31 ≤ actionDate`)
    uzerinde gecerli `m. 109/4` artirimi zamanasimini geriye etkili olarak `filingDate` tarihinde
    keserken, klasik kismi dava islahi `actionDate` tarihinde keser ve iki hukuki sonuc farklidir. -/
theorem prescription_contrast_m109_4_vs_classic_islah
    (r : PartialAmendmentReading) (filingDate actionDate : SimpleDate)
    (hvf : isValidSimpleDate filingDate = true)
    (hva : isValidSimpleDate actionDate = true)
    (hord : lexDateLe filingDate actionDate = true)
    (hpost : lexDateLe law7589CutoffDate actionDate = true) :
    let m109Res := evalM109_4ClaimIncrease r {
      party := some .plaintiff,
      filingDate := filingDate,
      increaseDate := actionDate,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let islahRes := evalIslah r {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := filingDate,
      islahDate := actionDate,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes,
      investigationClosed := .no
    }
    m109Res.prescriptionEffect = .retroactiveToOriginalFilingDate filingDate ∧
    islahRes.prescriptionEffect = .asOfAmendmentDate actionDate ∧
    m109Res.prescriptionEffect ≠ islahRes.prescriptionEffect := by
  have hHmkA : lexDateLe hmk6100EffectiveDate actionDate = true :=
    lexDateLe_trans _ law7589CutoffDate _ (by decide) hpost
  rcases r with ⟨b⟩
  cases b <;>
    simp [evalM109_4ClaimIncrease, m109_4Checks, evalIslah, islahStageDateError, islahChecks,
      hvf, hva, hord, hHmkA, hpost, IslahStage.isPostRemand, Verdict.andAll, Verdict.and,
      Verdict.mkSat, statusAnd]

/-! ### 14. Grup E: Alternatif yorum varsayimlari duyarliligi ve birlesik dava teoremleri -/

/-- Duyarlilik tanigi 1 (Temmuz 2026 hukmu icin iki alternatif yorum varsayimi):
    daha once `HMK m. 109/4` talep artirimi kullanmis tarafin ayni davada `HMK m. 176-177`
    islahina basvurmasi `.separateStatutoryRights` varsayiminda `.sat`, `.sharedBudget`
    varsayiminda `.viol` sonucunu uretir. -/
theorem sensitivity_witness_m109_4_then_islah_doctrinal_split :
    (evalIslah r_separateRights witnessIslahAfterPriorM109_4).verdict.status = .sat ∧
    (evalIslah r_sharedBudget witnessIslahAfterPriorM109_4).verdict.status = .viol := by
  decide

/-- Duyarlilik tanigi 2 (ters yon, iki alternatif yorum varsayimi): daha once `HMK m. 176`
    islahi yapmis tarafin ayni davada `HMK m. 109/4` talep artirimina basvurmasi
    `.separateStatutoryRights` varsayiminda `.sat`, `.sharedBudget` varsayiminda `.viol` verir. -/
theorem sensitivity_witness_islah_then_m109_4_doctrinal_split :
    (evalM109_4ClaimIncrease r_separateRights witnessM109_4AfterPriorIslah).verdict.status = .sat ∧
    (evalM109_4ClaimIncrease r_sharedBudget witnessM109_4AfterPriorIslah).verdict.status = .viol := by
  decide

/-- Evrensel kural (`r_separateRights` alternatif yorum varsayimi): onceki `m. 109/4`
    kullanimi, tarafin `HMK m. 176-177` islah degerlendirmesini hic degistirmez. -/
theorem separate_rights_reading_preserves_islah_after_m109_4 (inp : IslahInput) (b1 b2 : TriBool) :
    evalIslah r_separateRights { inp with priorM109_4IncreaseUsedByParty := b1 } =
    evalIslah r_separateRights { inp with priorM109_4IncreaseUsedByParty := b2 } := by
  unfold evalIslah islahStageDateError islahChecks r_separateRights
  simp

/-- Evrensel kural (`r_separateRights` ters yon): onceki `m. 176` islah sayisi,
    `HMK m. 109/4` talep artirimi degerlendirmesini hic degistirmez. -/
theorem separate_rights_reading_preserves_m109_4_after_islah (inp : M109_4IncreaseInput)
    (n1 n2 : Option Nat) :
    evalM109_4ClaimIncrease r_separateRights { inp with priorIslahCountByParty := n1 } =
    evalM109_4ClaimIncrease r_separateRights { inp with priorIslahCountByParty := n2 } := by
  unfold evalM109_4ClaimIncrease m109_4Checks r_separateRights
  simp

/-- Evrensel kural (`r_sharedBudget` alternatif yorum varsayimi): daha once `m. 109/4`
    kullanan tarafin islah girisimi gecerli tarihlerde daima `.viol` olur. -/
theorem shared_budget_reading_blocks_islah_after_m109_4 (inp : IslahInput)
    (hd : IslahDatesValid inp)
    (hPrior109 : inp.priorM109_4IncreaseUsedByParty = .yes) :
    (evalIslah r_sharedBudget inp).verdict.status = .viol := by
  exact (evalIslah_of_viol_check r_sharedBudget inp hd
    (Verdict.mkViol "hmk6100_m176_2_budget_consumed_by_prior_m109_4_shared_reading")
    (by simp [islahChecks, r_sharedBudget, hPrior109])
    (by simp [Verdict.mkViol])).1

/-- Evrensel kural (`r_sharedBudget` ters yon): daha once `m. 176` islahi yapan tarafin
    `m. 109/4` talep artirimi gecerli tarihlerde daima `.viol` olur. -/
theorem shared_budget_reading_blocks_m109_4_after_islah (inp : M109_4IncreaseInput)
    (hvf : isValidSimpleDate inp.filingDate = true)
    (hvi : isValidSimpleDate inp.increaseDate = true)
    (hord : lexDateLe inp.filingDate inp.increaseDate = true) (k : Nat)
    (hPriorIsl : inp.priorIslahCountByParty = some (k + 1)) :
    (evalM109_4ClaimIncrease r_sharedBudget inp).verdict.status = .viol := by
  exact (evalM109_4_of_viol_check r_sharedBudget inp hvf hvi hord
    (Verdict.mkViol "hmk6100_m109_4_budget_consumed_by_prior_m176_shared_reading")
    (by simp [m109_4Checks, r_sharedBudget, hPriorIsl])
    (by simp [Verdict.mkViol])).1

/-- Zamansal rejim degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalTemporalRegime_never_conf (inp : TemporalRegimeInput) :
    (evalTemporalRegime inp).verdict.status ≠ .conf := by
  unfold evalTemporalRegime
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · split
      · cases inp.filingForm <;> simp [Verdict.mkSat, Verdict.mkViol]
      · cases inp.filingForm
        · exact mkSat_ne_conf
        · dsimp only
          repeat' split
          all_goals exact mkSat_ne_conf
        · exact mkSat_ne_conf

/-- HMK m. 448/1 degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalHmkM448ProceduralAct_never_conf (inp : HmkM448ActInput) :
    (evalHmkM448ProceduralAct inp).verdict.status ≠ .conf := by
  unfold evalHmkM448ProceduralAct
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · split
      · split
        · exact mkUndet_ne_conf _
        · exact mkSat_ne_conf
      · cases inp.actCompletedBeforeCut <;> simp [Verdict.mkSat, Verdict.mkUndet]

/-- Kismi dava acilisi degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalPartialActionFilingM109_never_conf (inp : PartialActionFilingInput) :
    (evalPartialActionFilingM109 inp).verdict.status ≠ .conf := by
  unfold evalPartialActionFilingM109
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · cases inp.claimDivisible <;> cases inp.expressWaiverAtFiling <;>
        simp [Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- HMK m. 109/4 talep artirimi degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalM109_4ClaimIncrease_never_conf (r : PartialAmendmentReading) (inp : M109_4IncreaseInput) :
    (evalM109_4ClaimIncrease r inp).verdict.status ≠ .conf := by
  unfold evalM109_4ClaimIncrease
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · dsimp only
      have hnc := andAll_ne_conf (m109_4Checks r inp) (m109_4Checks_ne_conf r inp)
      split <;> exact hnc

/-- HMK m. 176-177 islah degerlendiricisi asla sahte `.conf` uretmez. -/
theorem evalIslah_never_conf (r : PartialAmendmentReading) (inp : IslahInput) :
    (evalIslah r inp).verdict.status ≠ .conf := by
  unfold evalIslah
  split
  · exact mkUndet_ne_conf _
  · split
    · exact mkUndet_ne_conf _
    · split
      · exact mkUndet_ne_conf _
      · split
        · exact mkUndet_ne_conf _
        · exact andAll_ne_conf (islahChecks r inp) (islahChecks_ne_conf r inp)

private theorem evalTemporalRegime_invalid_implies_undet (inp : TemporalRegimeInput)
    (h : (evalTemporalRegime inp).disposition = .invalidDateOrChronology) :
    (evalTemporalRegime inp).verdict.status = .undet := by
  unfold evalTemporalRegime at h ⊢
  cases h1 : (isValidSimpleDate inp.filingDate && isValidSimpleDate inp.evaluationDate)
  · simp [Verdict.mkUndet]
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h2 : lexDateLe inp.filingDate inp.evaluationDate
    · simp [Verdict.mkUndet]
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h3 : lexDateLe law7589CutoffDate inp.filingDate
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases hf : inp.filingForm
        · simp [hf] at h
        · simp only [hf] at h
          repeat' split at h
          all_goals simp at h
        · simp [hf] at h
      · simp only [h3, ↓reduceIte] at h
        cases hf : inp.filingForm <;> simp [hf] at h

private theorem evalHmkM448_invalid_implies_undet (inp : HmkM448ActInput)
    (h : (evalHmkM448ProceduralAct inp).outcome = .invalidDateOrChronology) :
    (evalHmkM448ProceduralAct inp).verdict.status = .undet := by
  unfold evalHmkM448ProceduralAct at h ⊢
  cases h1 : (isValidSimpleDate inp.filingDate && isValidSimpleDate inp.proceduralActDate &&
      isValidSimpleDate inp.amendmentEffectiveDate)
  · simp [Verdict.mkUndet]
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h2 : lexDateLe inp.filingDate inp.proceduralActDate
    · simp [Verdict.mkUndet]
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h3 : lexDateLe inp.amendmentEffectiveDate inp.proceduralActDate
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases hc : inp.actCompletedBeforeCut <;> simp [hc] at h
      · simp only [h3, ↓reduceIte] at h
        simp only [↓reduceIte]
        cases h4 : (inp.actCompletedBeforeCut == .yes)
        · simp [h4] at h
        · simp [Verdict.mkUndet]

private theorem evalTemporalRegime_not_invalid (regime : TemporalRegimeInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true) :
    ((evalTemporalRegime regime).disposition == .invalidDateOrChronology) = false := by
  unfold evalTemporalRegime
  simp only [hvf, hve, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hord]
  split
  · cases regime.filingForm <;> rfl
  · cases regime.filingForm
    · rfl
    · dsimp only
      repeat' split
      all_goals rfl
    · rfl

/-- M5 (birlesik degerlendirici): kismi davada `.filingOnly none` sessiz `.sat` uretmez;
    temel `HMK m. 109/1, 3` bilgileri olmadigindan `.undet` doner. -/
theorem unified_case_partial_filing_only_none_never_sat (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput)
    (hform : regime.filingForm = .partialM109) :
    (evalPartialClaimAmendmentCase r regime (.filingOnly none)).overall.status ≠ .sat := by
  unfold evalPartialClaimAmendmentCase
  dsimp only
  split
  · rename_i hdisp
    have hnd := evalTemporalRegime_invalid_implies_undet regime (beq_iff_eq.mp hdisp)
    rw [hnd]
    decide
  · simp only [hform]
    cases hm : evalM448ForCase regime regime.filingDate
    · apply verdict_and_ne_sat_of_right_ne_sat
      simp [Verdict.mkUndet]
    · rename_i m448
      dsimp only
      split
      · rename_i hbad
        have hmUndet : m448.verdict.status = .undet := by
          unfold evalM448ForCase at hm
          split at hm
          · simp only [Option.some.injEq] at hm
            rw [← hm] at hbad ⊢
            exact evalHmkM448_invalid_implies_undet _ (beq_iff_eq.mp hbad)
          · cases hm
        rw [hmUndet]
        decide
      · apply verdict_and_ne_sat_of_right_ne_sat
        simp [Verdict.mkUndet]

/-- B3 (dava turu uyumu): `evalPartialClaimAmendmentCase`, tam eda (`.fullClaim`) veya eski
    belirsiz alacak (`.unquantifiedM107`) davasinda `HMK m. 109/4` talep artirimini reddeder (`.viol`). -/
theorem unified_case_m109_4_rejected_for_non_partial_suit (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (req : M109_4IncreaseInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hvi : isValidSimpleDate req.increaseDate = true)
    (hMatch : req.filingDate = regime.filingDate)
    (hAfterFile : lexDateLe regime.filingDate req.increaseDate = true)
    (hBeforeEval : lexDateLe req.increaseDate regime.evaluationDate = true)
    (hNoContra : regime.actCompletedBefore7589Cutoff ≠ .yes)
    (hNotPartial : regime.filingForm ≠ .partialM109) :
    (evalPartialClaimAmendmentCase r regime (.m109_4Increase req)).overall.status = .viol := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  have hRegNc : (evalTemporalRegime regime).verdict.status ≠ .conf := evalTemporalRegime_never_conf regime
  have hBneFile : (req.filingDate != regime.filingDate) = false := by simp [hMatch]
  have hBneForm : (regime.filingForm != .partialM109) = true := bne_iff_ne.mpr hNotPartial
  unfold evalPartialClaimAmendmentCase
  simp only [hRegNotInv, Bool.false_eq_true, ↓reduceIte, hBneFile, hvi, Bool.not_true,
    hAfterFile, hBeforeEval, hBneForm]
  cases hm : evalM448ForCase regime req.increaseDate
  · exact verdict_and_viol_of_right _ _ hRegNc (by simp [Verdict.mkViol])
  · rename_i m448
    have hmNotInv : (m448.outcome == .invalidDateOrChronology) = false := by
      unfold evalM448ForCase at hm
      split at hm
      · simp only [Option.some.injEq] at hm
        rw [← hm]
        have hbeqY : (regime.actCompletedBefore7589Cutoff == .yes) = false := beq_false_of_ne hNoContra
        unfold evalHmkM448ProceduralAct
        simp only [hvf, hvi, law7589CutoffDate_valid, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hAfterFile]
        split
        · simp [hbeqY]
        · cases hcb : regime.actCompletedBefore7589Cutoff
          · exact absurd hcb hNoContra
          · rfl
          · rfl
      · cases hm
    have hmNc : m448.verdict.status ≠ .conf := by
      unfold evalM448ForCase at hm
      split at hm
      · simp only [Option.some.injEq] at hm
        rw [← hm]
        exact evalHmkM448ProceduralAct_never_conf _
      · cases hm
    simp only [hmNotInv, Bool.false_eq_true, ↓reduceIte]
    exact verdict_and_viol_of_right _ _ (verdict_and_ne_conf _ _ hRegNc hmNc) (by simp [Verdict.mkViol])

/-- B3 (zaman cizelgesi guvencesi): `m. 109/4` artirimi `evaluationDate` sonrasindaysa
    birlesik degerlendirici `.undet` doner, asla `.sat` degil. -/
theorem unified_case_act_after_evaluation_date_undet (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (req : M109_4IncreaseInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hvi : isValidSimpleDate req.increaseDate = true)
    (hMatch : req.filingDate = regime.filingDate)
    (hAfterFile : lexDateLe regime.filingDate req.increaseDate = true)
    (hAfterEval : lexDateLe req.increaseDate regime.evaluationDate = false) :
    (evalPartialClaimAmendmentCase r regime (.m109_4Increase req)).overall.status = .undet := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  unfold evalPartialClaimAmendmentCase
  simp [hRegNotInv, hMatch, hvi, hAfterFile, hAfterEval, Verdict.mkUndet]

/-- B3 (zaman cizelgesi guvencesi - islah): `islahDate`, `evaluationDate` sonrasindaysa
    birlesik degerlendirici `.undet` doner, asla `.sat` degil. -/
theorem unified_case_islah_after_evaluation_date_undet (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (req : IslahInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hvi : isValidSimpleDate req.islahDate = true)
    (hMatch : req.filingDate = regime.filingDate)
    (hAfterFile : lexDateLe regime.filingDate req.islahDate = true)
    (hAfterEval : lexDateLe req.islahDate regime.evaluationDate = false) :
    (evalPartialClaimAmendmentCase r regime (.islah req)).overall.status = .undet := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  unfold evalPartialClaimAmendmentCase
  simp [hRegNotInv, hMatch, hvi, hAfterFile, hAfterEval, Verdict.mkUndet]

/-- B3 (dava turu uyumu - sirali islem): tam eda (`.fullClaim`) veya eski belirsiz alacak
    (`.unquantifiedM107`) davasinda `.m109_4ThenIslah` istemi `.viol` ile reddedilir. -/
theorem unified_case_m109_4_then_islah_rejected_for_non_partial_suit :
    let fullReg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .fullClaim
    }
    let legacy107Reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 5, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .unquantifiedM107,
      actCompletedBefore7589Cutoff := .no
    }
    let mkInc (fd : SimpleDate) : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := fd,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let mkIsl (fd : SimpleDate) : IslahInput := {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := none,
      filingDate := fd,
      islahDate := ⟨2026, 11, 15⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_separateRights fullReg
      (.m109_4ThenIslah (mkInc ⟨2026, 8, 10⟩) (mkIsl ⟨2026, 8, 10⟩))).overall.status = .viol ∧
    (evalPartialClaimAmendmentCase r_separateRights legacy107Reg
      (.m109_4ThenIslah (mkInc ⟨2026, 5, 10⟩) (mkIsl ⟨2026, 5, 10⟩))).overall.status = .viol := by
  decide

/-- M9 Parca 1 (dava turu uyumu): `evalPartialClaimAmendmentCase`, kismi dava (`.partialM109`)
    veya tam eda (`.fullClaim`) davasinda `.m107_2ClaimQuantification` istemini `.viol` ile reddeder. -/
theorem unified_case_m107_2_rejected_for_non_m107_suit (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (req : M107_2QuantificationInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hvq : isValidSimpleDate req.quantificationDate = true)
    (hMatch : req.filingDate = regime.filingDate)
    (hAfterFile : lexDateLe regime.filingDate req.quantificationDate = true)
    (hBeforeEval : lexDateLe req.quantificationDate regime.evaluationDate = true)
    (hNoContra : regime.actCompletedBefore7589Cutoff ≠ .yes)
    (hNotM107 : regime.filingForm ≠ .unquantifiedM107) :
    (evalPartialClaimAmendmentCase r regime (.m107_2ClaimQuantification req)).overall.status = .viol := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  have hRegNc : (evalTemporalRegime regime).verdict.status ≠ .conf := evalTemporalRegime_never_conf regime
  have hBneFile : (req.filingDate != regime.filingDate) = false := by simp [hMatch]
  have hBneForm : (regime.filingForm != .unquantifiedM107) = true := bne_iff_ne.mpr hNotM107
  unfold evalPartialClaimAmendmentCase
  simp only [hRegNotInv, Bool.false_eq_true, ↓reduceIte, hBneFile, hvq, Bool.not_true,
    hAfterFile, hBeforeEval, hBneForm]
  cases hm : evalM448ForCase regime req.quantificationDate
  · exact verdict_and_viol_of_right _ _ hRegNc (by simp [Verdict.mkViol])
  · rename_i m448
    have hmNotInv : (m448.outcome == .invalidDateOrChronology) = false := by
      unfold evalM448ForCase at hm
      split at hm
      · simp only [Option.some.injEq] at hm
        rw [← hm]
        have hbeqY : (regime.actCompletedBefore7589Cutoff == .yes) = false := beq_false_of_ne hNoContra
        unfold evalHmkM448ProceduralAct
        simp only [hvf, hvq, law7589CutoffDate_valid, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hAfterFile]
        split
        · simp [hbeqY]
        · cases hcb : regime.actCompletedBefore7589Cutoff
          · exact absurd hcb hNoContra
          · rfl
          · rfl
      · cases hm
    have hmNc : m448.verdict.status ≠ .conf := by
      unfold evalM448ForCase at hm
      split at hm
      · simp only [Option.some.injEq] at hm
        rw [← hm]
        exact evalHmkM448ProceduralAct_never_conf _
      · cases hm
    simp only [hmNotInv, Bool.false_eq_true, ↓reduceIte]
    exact verdict_and_viol_of_right _ _ (verdict_and_ne_conf _ _ hRegNc hmNc) (by simp [Verdict.mkViol])

/-- B3 (sirali islem kronoloji guvencesi `m109_4ThenIslah`): dava tarihleri tutarsizsa,
    islem tarihleri gecersizse, islah `m. 109/4` artirimindan onceyse veya herhangi bir islem
    `evaluationDate` sonrasindaysa genel hukum asla `.sat` olmaz (`.undet` doner). -/
theorem unified_case_m109_4_then_islah_chronology_guard (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (inc : M109_4IncreaseInput) (isl : IslahInput)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hBad : inc.filingDate ≠ regime.filingDate ∨
            isl.filingDate ≠ regime.filingDate ∨
            isValidSimpleDate inc.increaseDate = false ∨
            isValidSimpleDate isl.islahDate = false ∨
            lexDateLe inc.increaseDate isl.islahDate = false ∨
            lexDateLe inc.increaseDate regime.evaluationDate = false ∨
            lexDateLe isl.islahDate regime.evaluationDate = false) :
    (evalPartialClaimAmendmentCase r regime (.m109_4ThenIslah inc isl)).overall.status = .undet := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  unfold evalPartialClaimAmendmentCase
  simp only [hRegNotInv, Bool.false_eq_true, ↓reduceIte]
  rcases hBad with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · have hb : (inc.filingDate != regime.filingDate) = true := bne_iff_ne.mpr h1
    simp [hb, Verdict.mkUndet]
  · have hb : (isl.filingDate != regime.filingDate) = true := bne_iff_ne.mpr h2
    simp [hb, Verdict.mkUndet]
  · cases (inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate) <;>
      simp [h3, Verdict.mkUndet]
  · cases (inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate) <;>
      simp [h4, Verdict.mkUndet]
  · cases (inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate) <;>
      cases (isValidSimpleDate inc.increaseDate && isValidSimpleDate isl.islahDate) <;>
      cases (lexDateLe regime.filingDate inc.increaseDate && lexDateLe regime.filingDate isl.islahDate) <;>
      simp [h5, Verdict.mkUndet]
  · cases (inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate) <;>
      cases (isValidSimpleDate inc.increaseDate && isValidSimpleDate isl.islahDate) <;>
      cases (lexDateLe regime.filingDate inc.increaseDate && lexDateLe regime.filingDate isl.islahDate) <;>
      cases (lexDateLe inc.increaseDate isl.islahDate) <;>
      simp [h6, Verdict.mkUndet]
  · cases (inc.filingDate != regime.filingDate || isl.filingDate != regime.filingDate) <;>
      cases (isValidSimpleDate inc.increaseDate && isValidSimpleDate isl.islahDate) <;>
      cases (lexDateLe regime.filingDate inc.increaseDate && lexDateLe regime.filingDate isl.islahDate) <;>
      cases (lexDateLe inc.increaseDate isl.islahDate) <;>
      simp [h7, Verdict.mkUndet]

/-- B4 (ayni tarafta adimlar arasi HMK m. 176/2 gecmis tutarliligi): ayni tarafin
    `.m109_4ThenIslah` girdisinde 1. adimda `priorIslahCountByParty = some 1`, 2. adimda
    `some 0` gibi celiskili gecmis verilmesi daima `.undet` uretir (asla `.sat` degil). -/
theorem unified_case_m109_4_then_islah_inconsistent_prior_islah_history_undet
    (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (inc : M109_4IncreaseInput) (isl : IslahInput)
    (p : ActingParty)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hMatch1 : inc.filingDate = regime.filingDate)
    (hMatch2 : isl.filingDate = regime.filingDate)
    (hvi : isValidSimpleDate inc.increaseDate = true)
    (hvs : isValidSimpleDate isl.islahDate = true)
    (hf1 : lexDateLe regime.filingDate inc.increaseDate = true)
    (hf2 : lexDateLe regime.filingDate isl.islahDate = true)
    (hseq : lexDateLe inc.increaseDate isl.islahDate = true)
    (he1 : lexDateLe inc.increaseDate regime.evaluationDate = true)
    (he2 : lexDateLe isl.islahDate regime.evaluationDate = true)
    (hFormOk : isl.actionForm = none ∨ isl.actionForm = some regime.filingForm)
    (hP1 : inc.party = some p)
    (hP2 : isl.party = some p)
    (hMismatch : inc.priorIslahCountByParty ≠ isl.priorIslahCountByParty) :
    (evalPartialClaimAmendmentCase r regime (.m109_4ThenIslah inc isl)).overall.status = .undet := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  have hBneHist : (inc.priorIslahCountByParty != isl.priorIslahCountByParty) = true :=
    bne_iff_ne.mpr hMismatch
  have hFormCheck : (match isl.actionForm with | some f => f != regime.filingForm | none => false) = false := by
    rcases hFormOk with h | h <;> simp [h]
  unfold evalPartialClaimAmendmentCase
  simp [hRegNotInv, hMatch1, hMatch2, hvi, hvs, hf1, hf2, hseq, he1, he2,
    hFormCheck, sequencePartyHistoryError, hP1, hP2, hBneHist, Verdict.mkUndet]

/-- B4 (farkli taraflarda capraz gecmis tutarliligi, evrensel teorem): `.m109_4ThenIslah`
    icinde `inc.party ≠ isl.party` iken dahi `inc.priorIslahCountByParty = some n1` ile
    `isl.otherPartyPriorIslahCount = some n2` (`n1 ≠ n2`) celisiyorsa kesin `.undet` doner. -/
theorem unified_case_m109_4_then_islah_inconsistent_cross_party_prior_islah_history_undet
    (r : PartialAmendmentReading)
    (regime : TemporalRegimeInput) (inc : M109_4IncreaseInput) (isl : IslahInput)
    (p1 p2 : ActingParty) (n1 n2 : Nat)
    (hvf : isValidSimpleDate regime.filingDate = true)
    (hve : isValidSimpleDate regime.evaluationDate = true)
    (hord : lexDateLe regime.filingDate regime.evaluationDate = true)
    (hMatch1 : inc.filingDate = regime.filingDate)
    (hMatch2 : isl.filingDate = regime.filingDate)
    (hvi : isValidSimpleDate inc.increaseDate = true)
    (hvs : isValidSimpleDate isl.islahDate = true)
    (hf1 : lexDateLe regime.filingDate inc.increaseDate = true)
    (hf2 : lexDateLe regime.filingDate isl.islahDate = true)
    (hseq : lexDateLe inc.increaseDate isl.islahDate = true)
    (he1 : lexDateLe inc.increaseDate regime.evaluationDate = true)
    (he2 : lexDateLe isl.islahDate regime.evaluationDate = true)
    (hFormOk : isl.actionForm = none ∨ isl.actionForm = some regime.filingForm)
    (hP1 : inc.party = some p1)
    (hP2 : isl.party = some p2)
    (hDiffParty : p1 ≠ p2)
    (hIncHist : inc.priorIslahCountByParty = some n1)
    (hOtherHist : isl.otherPartyPriorIslahCount = some n2)
    (hNeq : n1 ≠ n2) :
    (evalPartialClaimAmendmentCase r regime (.m109_4ThenIslah inc isl)).overall.status = .undet := by
  have hRegNotInv := evalTemporalRegime_not_invalid regime hvf hve hord
  have hBeqParty : (p1 == p2) = false := beq_false_of_ne hDiffParty
  have hBneCount : (n1 != n2) = true := bne_iff_ne.mpr hNeq
  have hFormCheck : (match isl.actionForm with | some f => f != regime.filingForm | none => false) = false := by
    rcases hFormOk with h | h <;> simp [h]
  unfold evalPartialClaimAmendmentCase
  simp [hRegNotInv, hMatch1, hMatch2, hvi, hvs, hf1, hf2, hseq, he1, he2,
    hFormCheck, sequencePartyHistoryError, hP1, hP2, hBeqParty, hIncHist, hOtherHist,
    hBneCount, Verdict.mkUndet]

/-- B4 regresyon teoremi (karsi ornek): davaci `m. 109/4` artiriminda onceki islah sayisini
    `some 1` bildirirken davali sonraki islahinda `otherPartyPriorIslahCount := some 0`
    bildirdiginde her iki yorum varsayiminda kesin `.undet` doner. -/
theorem regression_b4_cross_party_plaintiff_some1_defendant_other_some0_undet :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let plaintiffInc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 1
    }
    let defendantIsl : IslahInput := {
      party := some .defendant,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      otherPartyPriorIslahCount := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_separateRights reg
      (.m109_4ThenIslah plaintiffInc defendantIsl)).overall.status = .undet ∧
    (evalPartialClaimAmendmentCase r_sharedBudget reg
      (.m109_4ThenIslah plaintiffInc defendantIsl)).overall.status = .undet := by
  decide

/-- M6 (taraf kimligi `plaintiff` vs `defendant`): ortak butce varsayiminda (`r_sharedBudget`)
    dahi davacinin `HMK m. 109/4` talep artirimi yalniz davacinin butcesini etkiler;
    davalinin sonraki `HMK m. 176-177` islahi (gecmis tutarliysa) `.sat` olarak kalir. -/
theorem unified_case_m109_4_plaintiff_does_not_block_defendant_islah :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let plaintiffInc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let defendantIsl : IslahInput := {
      party := some .defendant,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      otherPartyPriorIslahCount := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah plaintiffInc defendantIsl)).overall.status = .sat ∧
    (evalPartialClaimAmendmentCase r_sharedBudget reg (.m109_4ThenIslah plaintiffInc defendantIsl)).overall.status = .sat := by
  decide

/-- M6 (1. adim `.undet` korunumu): `.m109_4ThenIslah` icinde 1. adim (`m. 109/4` artirimi)
    `.undet` dondugunde (icra edildigi kesinlesmediginde), ortak butce varsayiminda dahi
    2. adim sahte `.viol` uretmez; genel sonuc `.undet` kalir. -/
theorem unified_case_m109_4_undet_first_step_not_conclusively_consumed :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let incUndet : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .unknown,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let islOk : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_sharedBudget reg (.m109_4ThenIslah incUndet islOk)).overall.status = .undet ∧
    (evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah incUndet islOk)).overall.status = .undet := by
  decide

/-- M8 (birlesik HMK m. 448/1 celiski guvencesi): `2026-07-31` sonrasinda acilan bir davada
    usul isleminin sinirdan once tamamlandigi (`actCompletedBefore7589Cutoff = .yes`) iddia
    edilirse `evalPartialClaimAmendmentCase` `.undet` doner. -/
theorem unified_case_m448_post_cutoff_filing_claiming_pre_cutoff_completion_undet :
    let badReg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 10, 15⟩,
      filingForm := .partialM109,
      actCompletedBefore7589Cutoff := .yes
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    (evalPartialClaimAmendmentCase r_separateRights badReg (.m109_4Increase inc)).overall.status = .undet := by
  decide

/-- M8 (HMK m. 448/1 derhal uygulanma tanigi): `2026-07-31` oncesinde acilmis bir kismi davada
    tahkikat `2026-07-31` sonrasinda hala aciksa, HMK m. 448/1 geregince `HMK m. 109/4`
    bir defalik talep artirimina basvurulabilir (`.sat` ve geriye etkili zamanasimi kesilmesi). -/
theorem unified_case_pre7589_partial_suit_open_investigation_invokes_m109_4_under_m448 :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 5, 10⟩,
      evaluationDate := ⟨2026, 9, 20⟩,
      filingForm := .partialM109,
      actCompletedBefore7589Cutoff := .no
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 5, 10⟩,
      increaseDate := ⟨2026, 9, 15⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let res := evalPartialClaimAmendmentCase r_separateRights reg (.m109_4Increase inc)
    res.regimeResult.disposition = .pre7589PartialM109ImmediateM448 ∧
    res.regimeResult.m109_4Available = true ∧
    (match res.m448Result with
      | some m => m.newRuleAppliesImmediately
      | none => false) = true ∧
    res.primaryPrescriptionEffect = .retroactiveToOriginalFilingDate ⟨2026, 5, 10⟩ ∧
    res.secondaryPrescriptionEffect = none ∧
    res.overall.status = .sat := by
  decide

/-- Birlesik uc-uca duyarlilik tanigi (`m109_4ThenIslah`, iki alternatif yorum varsayimi):
    31.07.2026 sonrasinda acilan kismi davada ayni davacinin once `m. 109/4` talep artirimi,
    ardindan olagan `m. 176-177` islahi yapmasi `.separateStatutoryRights` varsayiminda `.sat`,
    `.sharedBudget` varsayiminda `.viol` olur. -/
theorem unified_case_m109_4_then_islah_sensitivity :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let isl : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah inc isl)).overall.status = .sat ∧
    (evalPartialClaimAmendmentCase r_sharedBudget reg (.m109_4ThenIslah inc isl)).overall.status = .viol := by
  decide

/-- M9 Parca 1 regresyon teoremi (birlesik degerlendiricide bagimsiz eski HMK m. 107/2
    talep belirlemesi): `2026-07-31` oncesinde acilmis belirsiz alacak davasinda davaci
    daha once islah hakkini kullanmis olsa dahi (`priorIslahCountByParty := some 1`),
    `.m107_2ClaimQuantification` her iki yorum varsayiminda `.sat` doner ve zamanasimi
    etkisini dava tarihine geriye yuruyerek (`.retroactiveToOriginalFilingDate`) raporlar. -/
theorem regression_m9_legacy_m107_2_quantification_after_prior_islah_sat_and_retroactive :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 3, 10⟩,
      evaluationDate := ⟨2026, 10, 15⟩,
      filingForm := .unquantifiedM107,
      actCompletedBefore7589Cutoff := .no
    }
    let quant : M107_2QuantificationInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 3, 10⟩,
      quantificationDate := ⟨2026, 9, 10⟩,
      isUnquantifiedM107Action := .yes,
      claimBecameDeterminable := .yes,
      withinJudicialPeriod := .yes,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorIslahCountByParty := some 1
    }
    let resSep := evalPartialClaimAmendmentCase r_separateRights reg (.m107_2ClaimQuantification quant)
    let resSh  := evalPartialClaimAmendmentCase r_sharedBudget reg (.m107_2ClaimQuantification quant)
    resSep.overall.status = .sat ∧
    resSh.overall.status = .sat ∧
    resSep.primaryPrescriptionEffect = .retroactiveToOriginalFilingDate ⟨2026, 3, 10⟩ ∧
    resSep.secondaryPrescriptionEffect = none ∧
    resSep.prescriptionEffects = [.retroactiveToOriginalFilingDate ⟨2026, 3, 10⟩] := by
  decide

/-- M9 Parca 2 regresyon teoremi (ardisik `.m109_4ThenIslah` icinde iki ayri zamanasimi
    etkisinin korunmasi): `r_separateRights` altinda hem `HMK m. 109/4` talep artirimi
    (`2026-10-01`) hem miktari artiran klasik `HMK m. 176-177` islahi (`2026-11-15`) kabul
    edildiginde, ilk artirimin dava tarihine geriye yuruyen etkisi
    (`primaryPrescriptionEffect = .retroactiveToOriginalFilingDate ⟨2026, 8, 10⟩`) ile
    ikinci artirimin islah tarihi etkisi
    (`secondaryPrescriptionEffect = some (.asOfAmendmentDate ⟨2026, 11, 15⟩)`) birlikte ve
    kayipsiz saklanir; `r_sharedBudget` altinda ise sonuc `.viol` olur. -/
theorem regression_m9_sequence_m109_4_then_claim_increasing_islah_preserves_both_prescription_effects :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let isl : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes,
      investigationClosed := .no
    }
    let resSep := evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah inc isl)
    let resSh  := evalPartialClaimAmendmentCase r_sharedBudget reg (.m109_4ThenIslah inc isl)
    resSep.overall.status = .sat ∧
    resSep.primaryPrescriptionEffect = .retroactiveToOriginalFilingDate ⟨2026, 8, 10⟩ ∧
    resSep.secondaryPrescriptionEffect = some (.asOfAmendmentDate ⟨2026, 11, 15⟩) ∧
    resSep.prescriptionEffects =
      [.retroactiveToOriginalFilingDate ⟨2026, 8, 10⟩, .asOfAmendmentDate ⟨2026, 11, 15⟩] ∧
    resSh.overall.status = .viol := by
  decide

/-- M9 Parca 2 (evrensel sembolik teorem): `2026-07-31` ve sonrasinda acilan herhangi bir
    kismi davada `r_separateRights` altinda gecerli `HMK m. 109/4` artirimi ile bunu izleyen
    miktar artiran klasik `HMK m. 176-177` islahi birlikte `.sat` olur ve iki islem icin
    ayri zamanasimi kesilme etkileri (`filingDate` ve `islahDate`) eksiksiz korunur. -/
theorem unified_case_m109_4_then_claim_increasing_islah_both_prescription_effects
    (filingDate incDate islahDate evalDate : SimpleDate)
    (hvf : isValidSimpleDate filingDate = true)
    (hvi : isValidSimpleDate incDate = true)
    (hvs : isValidSimpleDate islahDate = true)
    (hve : isValidSimpleDate evalDate = true)
    (hPostFile : lexDateLe law7589CutoffDate filingDate = true)
    (hFInc : lexDateLe filingDate incDate = true)
    (hIncIsl : lexDateLe incDate islahDate = true)
    (hIslEval : lexDateLe islahDate evalDate = true) :
    let reg : TemporalRegimeInput := {
      filingDate := filingDate,
      evaluationDate := evalDate,
      filingForm := .partialM109,
      actCompletedBefore7589Cutoff := .no
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := filingDate,
      increaseDate := incDate,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let isl : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := filingDate,
      islahDate := islahDate,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .yes,
      investigationClosed := .no
    }
    let res := evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah inc isl)
    res.overall.status = .sat ∧
    res.primaryPrescriptionEffect = .retroactiveToOriginalFilingDate filingDate ∧
    res.secondaryPrescriptionEffect = some (.asOfAmendmentDate islahDate) ∧
    res.prescriptionEffects =
      [.retroactiveToOriginalFilingDate filingDate, .asOfAmendmentDate islahDate] := by
  have hFIsl : lexDateLe filingDate islahDate = true := lexDateLe_trans filingDate incDate islahDate hFInc hIncIsl
  have hIncEval : lexDateLe incDate evalDate = true := lexDateLe_trans incDate islahDate evalDate hIncIsl hIslEval
  have hFEval : lexDateLe filingDate evalDate = true := lexDateLe_trans filingDate incDate evalDate hFInc hIncEval
  have hPostInc : lexDateLe law7589CutoffDate incDate = true :=
    lexDateLe_trans law7589CutoffDate filingDate incDate hPostFile hFInc
  have hPostIsl : lexDateLe law7589CutoffDate islahDate = true :=
    lexDateLe_trans law7589CutoffDate filingDate islahDate hPostFile hFIsl
  have hPostEval : lexDateLe law7589CutoffDate evalDate = true :=
    lexDateLe_trans law7589CutoffDate filingDate evalDate hPostFile hFEval
  have hHmkIsl : lexDateLe hmk6100EffectiveDate islahDate = true :=
    lexDateLe_trans _ law7589CutoffDate _ (by decide) hPostIsl
  simp [evalPartialClaimAmendmentCase, PartialClaimAmendmentCaseResult.prescriptionEffects,
    evalTemporalRegime, evalM448ForCase, evalHmkM448ProceduralAct,
    sequencePartyHistoryError, evalM109_4ForRegime, evalM109_4ClaimIncrease, m109_4Checks,
    evalIslah, islahStageDateError, islahChecks, r_separateRights, hHmkIsl,
    law7589CutoffDate_valid, IslahStage.isPostRemand,
    hvf, hvi, hvs, hve, hPostFile, hFInc, hIncIsl, hIslEval, hFIsl, hIncEval, hFEval,
    hPostInc, hPostIsl, hPostEval, Verdict.andAll, Verdict.and, Verdict.mkSat, statusAnd]

/-- M5 regresyon teoremi (tek tek eksik birakilan guvensiz varsayilan alanlar):
    gecerli bir `M109_4IncreaseInput` kaydinda `party`, ya da gecerli bir `IslahInput`
    kaydinda `party`, `stage` veya `increasesClaimAmount` alanlarindan herhangi biri
    eksik (varsayilan `none` / `.unknown`) birakildiginda kesin `.undet` doner. -/
theorem regression_m5_single_missing_unsafe_default_fields_return_undet :
    let validM109 : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      defendantConsentToExpansion := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 0
    }
    let validIslah : IslahInput := {
      party := some .plaintiff,
      scope := .partialIslah,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      remandDate := none,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalM109_4ClaimIncrease r_separateRights validM109).verdict.status = .sat ∧
    (evalM109_4ClaimIncrease r_separateRights { validM109 with party := none }).verdict.status = .undet ∧
    (evalIslah r_separateRights validIslah).verdict.status = .sat ∧
    (evalIslah r_separateRights { validIslah with party := none }).verdict.status = .undet ∧
    (evalIslah r_separateRights { validIslah with stage := none }).verdict.status = .undet ∧
    (evalIslah r_separateRights { validIslah with increasesClaimAmount := .unknown }).verdict.status = .undet ∧
    (evalIslah r_separateRights { validIslah with increasesClaimAmount := .unknown }).prescriptionEffect =
      .noneNotEstablished := by
  decide

/-! ### 15. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri -/

/-- Pozitif ikiz (NC42): Yargitay bozmasi sonrasinda ilk derece mahkemesi tahkikata iliskin
    islem yapmadigi halde yapilmak istenen islah `.viol` ile reddedilir. -/
example :
    (evalIslah r_separateRights witnessPostRemandIslahWithoutInvestigation).verdict.status = .viol ∧
    (evalIslah r_sharedBudget witnessPostRemandIslahWithoutInvestigation).verdict.status = .viol := by
  decide

/-- Pozitif ikiz (NC43): 7589 sonrasi acilan kismi davada acik feragat olmadikca kalan kisimdan
    feragat sayilmaz (`remainderWaived = false`) ve ikinci `m. 109/4` talep artirimi `.viol` olur. -/
example :
    (evalPartialActionFilingM109 witnessPost7589PartialFilingNoWaiver).remainderWaived = false ∧
    (evalPartialActionFilingM109 witnessPost7589PartialFilingNoWaiver).verdict.status = .sat ∧
    (evalM109_4ClaimIncrease r_separateRights witnessPost7589SecondM109_4Increase).verdict.status = .viol ∧
    (evalM109_4ClaimIncrease r_sharedBudget witnessPost7589SecondM109_4Increase).verdict.status = .viol := by
  decide

/-- BAM kaldirma sonrasi islah duman kontrolu (`2020-07-28` sonrasi): tahkikat islemi
    yapildiginda ve bozmaya uyma hukuki durumu bozulmadiginda `.sat`; bozuldugunda `.viol`. -/
example :
    let okBam : IslahInput := {
      party := some .plaintiff,
      stage := some .postBamVacaturRemand,
      actionForm := some .partialM109,
      filingDate := ⟨2025, 1, 10⟩,
      remandDate := some ⟨2026, 4, 5⟩,
      islahDate := ⟨2026, 6, 15⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no,
      firstInstancePerformedInvestigationActAfterRemand := .yes,
      undoesReversalComplianceStatus := .no
    }
    let badBam : IslahInput := { okBam with undoesReversalComplianceStatus := .yes }
    (evalIslah r_separateRights okBam).verdict.status = .sat ∧
    (evalIslah r_separateRights badBam).verdict.status = .viol := by
  decide

/-- Varsayilan `.unknown` / `none` guvenlik kontrolu (M5): doldurulmamis olgu, taraf,
    asama, miktar artirimi ve kullanim gecmisi kayitlari asla `.sat` uretmez. -/
example :
    let defaultPartial : PartialActionFilingInput := { filingDate := ⟨2026, 8, 10⟩ }
    let defaultM109 : M109_4IncreaseInput := { filingDate := ⟨2026, 8, 10⟩, increaseDate := ⟨2026, 9, 1⟩ }
    let defaultM107 : M107_2QuantificationInput := { filingDate := ⟨2026, 5, 10⟩, quantificationDate := ⟨2026, 9, 1⟩ }
    let defaultIslah : IslahInput := { filingDate := ⟨2026, 8, 10⟩, islahDate := ⟨2026, 9, 1⟩ }
    (evalPartialActionFilingM109 defaultPartial).verdict.status = .undet ∧
    (evalM109_4ClaimIncrease r_separateRights defaultM109).verdict.status = .undet ∧
    (evalM107_2ClaimQuantification defaultM107).verdict.status = .undet ∧
    (evalIslah r_separateRights defaultIslah).verdict.status = .undet := by
  decide

/-- B4 somut duman kontrolu (ayni taraf): `inc` adiminda `some 1`, `isl` adiminda `some 0` verilmesi `.undet` doner. -/
example :
    let reg : TemporalRegimeInput := {
      filingDate := ⟨2026, 8, 10⟩,
      evaluationDate := ⟨2026, 11, 20⟩,
      filingForm := .partialM109
    }
    let inc : M109_4IncreaseInput := {
      party := some .plaintiff,
      filingDate := ⟨2026, 8, 10⟩,
      increaseDate := ⟨2026, 10, 1⟩,
      isPartialAction := .yes,
      claimDivisible := .yes,
      expressWaiverAtFiling := .no,
      investigationClosed := .no,
      priorM109_4IncreaseUsed := .no,
      priorIslahCountByParty := some 1
    }
    let isl : IslahInput := {
      party := some .plaintiff,
      stage := some .ordinaryFirstInstance,
      actionForm := some .partialM109,
      filingDate := ⟨2026, 8, 10⟩,
      islahDate := ⟨2026, 11, 15⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no
    }
    (evalPartialClaimAmendmentCase r_separateRights reg (.m109_4ThenIslah inc isl)).overall.status = .undet := by
  decide

/-- 7251/18 kesin yururluk gunu siniri (`2020-07-27` -> `.viol`, `2020-07-28` -> `.sat`). -/
example :
    let base : IslahInput := {
      party := some .plaintiff,
      stage := some .postYargitayReversalRemand,
      actionForm := some .partialM109,
      filingDate := ⟨2018, 5, 1⟩,
      remandDate := some ⟨2020, 6, 15⟩,
      islahDate := ⟨2020, 7, 27⟩,
      priorIslahCountByParty := some 0,
      priorM109_4IncreaseUsedByParty := .no,
      increasesClaimAmount := .no,
      investigationClosed := .no,
      firstInstancePerformedInvestigationActAfterRemand := .yes,
      undoesReversalComplianceStatus := .no
    }
    (evalIslah r_separateRights base).verdict.status = .viol ∧
    (evalIslah r_separateRights { base with islahDate := ⟨2020, 7, 28⟩ }).verdict.status = .sat := by
  decide

/-- Imkansiz takvim tarihi (29 Subat 2026, artik yil degil) guvenlik kontrolu. -/
example :
    (evalTemporalRegime {
      filingDate := ⟨2026, 2, 29⟩,
      evaluationDate := ⟨2026, 8, 10⟩,
      filingForm := .partialM109
    }).verdict.status = .undet := by
  decide

end TrLaw.Reasoning.PartialClaimAmendmentDefeasible

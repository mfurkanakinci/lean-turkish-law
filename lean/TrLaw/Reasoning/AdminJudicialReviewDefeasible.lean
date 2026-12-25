/-
  TrLaw/Reasoning/AdminJudicialReviewDefeasible.lean
  2577 sayili Idari Yargilama Usulu Kanunu (IYUK m. 2, m. 11, m. 12, m. 13,
  m. 14/3, m. 15, m. 27) ve 2709 sayili Turkiye Cumhuriyeti Anayasasi
  (AY m. 125/4-6) uzerinde sirali ilk inceleme, dava turune gore ayri esas
  denetimi, anayasal yargi yetkisi siniri ile idari islem hukuka uygunlugunun
  ayrimi, kumulatif yurutmenin durdurulmasi ve 8-okumali parametrik yorum
  modeli (Lean 4, sifir acik kanit, sifir Mathlib, yalniz standart cekirdek
  aksiyomlari).
-/

import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.AdminJudicialReviewDefeasible

open TrLaw.Reasoning.Verdict

/-! ### 1. Parametrik yorum uzayi (`2^3 = 8` okuma) -/

/-- Idari yargi denetiminde gercek doktriner/ictihadi yorum alanlarina karsilik
    gelen uc ortogonal koordinat (`2^3 = 8` okuma). Acik kanun metinleri
    (`m. 11/1`, `m. 12`, `m. 13/1-2`, `m. 27/2` c. 2-3) hicbir okuma tarafindan
    tersine cevrilemez. -/
structure AdminReviewReading where
  /-- Tali (sonuca etkili olmayan) sekil sakatligi tek basina iptal nedeni sayilir mi? -/
  secondaryFormDefectAnnuls    : Bool
  /-- Sinirda kalan menfaat ihlali iddialarinda (`IYUK m. 2/1-a`, `m. 14/3-c`)
      dar menfaat yorumu mu uygulanir? -/
  strictStandingInterest       : Bool
  /-- Uygulanmakla etkisi tukenme niteligi tartismali sinir islemlerde
      (`IYUK m. 27/2` c. 2) dar yorumla once savunma mi aranir? -/
  strictUrgentEffectExhaustion : Bool
  deriving DecidableEq, Repr

/-- Yerlesik uygulama okumasi: tali sekil iptal etmez, sinirdaki menfaat ve
    sinirdaki aciliyet genis yorumlanir. -/
def r_orthodox : AdminReviewReading := ⟨false, false, false⟩

/-- Kati okuma: uc doktriner koordinatta da dar/siki yorum. -/
def r_strict : AdminReviewReading := ⟨true, true, true⟩

/-- Tum 8 okumanin deterministik listesi. -/
def allAdminReadings : List AdminReviewReading :=
  [false, true].flatMap fun s =>
    [false, true].flatMap fun st =>
      [false, true].map fun u =>
        ⟨s, st, u⟩

/-! ### 2. Dava turleri ve sirali ilk inceleme (`IYUK m. 2/1`, `m. 11`, `m. 12`, `m. 13`, `m. 14/3`, `m. 15`) -/

/-- IYUK m. 2/1-a,b,c, m. 12 ve m. 13 uyarinca idari dava turleri. -/
inductive SuitType where
  /-- IYUK m. 2/1-a: idari islemler hakkinda iptal davasi. -/
  | annulment
  /-- IYUK m. 2/1-b ve m. 12: idari islemden dogan tam yargi davasi. -/
  | fullRemedyFromDecision
  /-- IYUK m. 2/1-b ve m. 13/1: idari eylemden dogan tam yargi davasi. -/
  | fullRemedyFromAction
  /-- IYUK m. 2/1-c: kamu hizmetlerinin yurutulmesi icin yapilan idari sozlesmelerden dogan dava. -/
  | adminContract
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-d (kesin ve yurutulmesi gereken idari islem) kapisi yalniz
    idari isleme dayanan davalarda (`annulment`, `fullRemedyFromDecision`) uygulanir;
    idari eylem (`m. 13/1`) ve idari sozlesme (`m. 2/1-c`) davalarina uygulanmaz. -/
def SuitType.requiresExecutableActGate : SuitType → Bool
  | .annulment              => true
  | .fullRemedyFromDecision => true
  | .fullRemedyFromAction   => false
  | .adminContract          => false

/-- IYUK m. 14/3-a gorev ve yetki durumu (`m. 15/1-a`). -/
inductive JurisdictionStatus where
  | valid
  | civilCourtCompetent
  | wrongAdminCourtJurisdiction
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-b idari merci tecavuzu durumu (`m. 15/1-e`, `m. 11`, `m. 12`, `m. 13`). -/
inductive AdminAuthorityBypassStatus where
  | noBypass
  | clearBypass
  | preSuitApplicationOmitted
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-c ehliyet durumu (`m. 2/1-a,b,c`, `m. 15/1-b`, `m. 15/1-d`, `m. 15/5`). -/
inductive StandingStatus where
  /-- Dava turunun aradigi ehliyet kosulu tam (iptalde menfaat, tam yargida kisisel hak ihlali,
      idari sozlesmede sozlesme tarafi ehliyeti). -/
  | valid
  /-- Iptal davasinda gecerli menfaat ihlali var ancak tam yargi davasinin (`m. 2/1-b`)
      aradigi kisisel hakkin dogrudan muhtel olmasi kosulu saglanmiyor. -/
  | interestValidButNoDirectPersonalRight
  /-- Iptal davasinda sinirda menfaat ihlali (orn. dolayli menfaat veya meslek kurulusu davasi);
      `m. 2/1-b` tam yargi davalarinda kisisel hak ihlali yerine gecmez. -/
  | borderlineInterest
  | lacksStandingOrCapacity
  | nonLawyerRepresentative
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-d idari davaya konu olacak kesin ve yurutulmesi gereken islem durumu (`m. 15/1-b`). -/
inductive ActExecutabilityStatus where
  | finalAndExecutable
  | preparatoryOrNonExecutable
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-e sure asimi durumu (`m. 15/1-b`). -/
inductive DeadlineStatus where
  | timely
  | timeBarred
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-f husumet durumu (`m. 15/1-c`). -/
inductive DefendantStatus where
  | correctDefendant
  | missingOrWrongDefendant
  deriving DecidableEq, Repr

/-- IYUK m. 14/3-g (3 ve 5 inci maddelere uygunluk) durumu (`m. 15/1-d`, `m. 15/5`). -/
inductive PetitionFormStatus where
  | compliant
  | defectiveFirstTime
  | sameDefectRepeatedAfterRenewal
  deriving DecidableEq, Repr

/-- IYUK m. 14/3 ilk inceleme girdisi. -/
structure PreliminaryExamInput where
  suitType                             : SuitType := .annulment
  jurisdiction                         : JurisdictionStatus := .valid
  bypassStatus                         : AdminAuthorityBypassStatus := .noBypass
  /-- Ozel bir kanun hukmunun dava oncesi zorunlu idari basvuru/itiraz sarti
      getirip getirmedigine iliskin kanuni olgu (yorum koordinati degildir). -/
  specialStatuteRequiresExhaustion     : Bool := false
  /-- IYUK m. 13/2: gorevsiz adli yargida gorev yonunden red sonrasi acilan
      idari eylemden dogan tam yargi davasinda (`m. 13/1`) on basvuru aranmaz. -/
  priorCivilCourtJurisdictionDismissal : Bool := false
  standing                             : StandingStatus := .valid
  actExecutability                     : ActExecutabilityStatus := .finalAndExecutable
  deadline                             : DeadlineStatus := .timely
  defendant                            : DefendantStatus := .correctDefendant
  petitionForm                         : PetitionFormStatus := .compliant
  /-- m. 15/1-d kapsaminda avukat olmayan vekille acilan ilk davada verilen dilekce
      reddi sonrasi yenilenen dilekcede ayni aykiriligin tekrarlanmasi (`m. 15/5` davanin reddi). -/
  repeatedNonLawyerDefect              : Bool := false
  deriving DecidableEq, Repr

/-- IYUK m. 27/2 kapsaminda yurutmesi durdurulabilecek kesin ve yurutulmesi gereken
    bir idari islem mevcut mu? (`fullRemedyFromAction` ve `adminContract` ile hazirlik/icrai
    olmayan islemler YD konusu olamaz.) -/
def PreliminaryExamInput.hasExecutableAdminActForStay (inp : PreliminaryExamInput) : Bool :=
  inp.suitType.requiresExecutableActGate && inp.actExecutability == .finalAndExecutable

/-- IYUK m. 14/3-a..g bent etiketleri (kanuni inceleme sirasiyla). -/
inductive PreliminaryGate where
  | m14_3_a_gorevVeYetki
  | m14_3_b_idariMerciTecavuzu
  | m14_3_c_ehliyet
  | m14_3_d_kesinVeYurutulmesiGerekenIslem
  | m14_3_e_sureAsimi
  | m14_3_f_husumet
  | m14_3_g_m3VeM5Uygunluk
  deriving DecidableEq, Repr

/-- IYUK m. 14/5 ve m. 15/1-a..e, m. 15/2, m. 15/5 ilk inceleme kararlari.
    - `dismissForAdminLackOfJurisdictionAndForward`: `m. 15/1-a` uyarinca idari yargi
      icinde gorev/yetki yonunden RED ve dosyanin gorevli/yetkili mahkemeye GONDERILMESI.
    - `serveTrueDefendantAndProceed`: `m. 14/3-g` dilekce sekli de tamamsa gercek hasma
      tebligat (`m. 15/1-c`) ile yargilamanin surdurulmesi.
    - `rejectPetitionWith30DayRenewal`: `m. 15/1-d` 30 gun icinde yenileme icin dilekce reddi;
      `trueDefendantCorrectionNoted` alani yanlis hasmin dilekce eksigini gizlemeden kayda
      alindigini gosterir. -/
inductive PreliminaryDisposition where
  | proceedToServiceAndMerits
  | serveTrueDefendantAndProceed (code : String)
  | dismissForCivilJurisdiction
  | dismissForAdminLackOfJurisdictionAndForward
  | referToAdminAuthority (applicationDatePreservedM15_2 : Bool)
  | dismissAction (gate : PreliminaryGate) (code : String)
  | rejectPetitionWith30DayRenewal (gate : PreliminaryGate) (code : String)
      (trueDefendantCorrectionNoted : Bool)
  deriving DecidableEq, Repr

/-- Karar `IYUK m. 15/1-a` kapsaminda idari yargi ici gorev/yetki yonunden red ve
    gorevli/yetkili mahkemeye gonderme karari mi? -/
def PreliminaryDisposition.isJurisdictionDismissalWithForward : PreliminaryDisposition → Bool
  | .dismissForAdminLackOfJurisdictionAndForward => true
  | _                                            => false

/-- Karar dosyayi baska idari mahkemeye gondermeksizin davayi sona erdiren bir red mi? -/
def PreliminaryDisposition.isDismissalEndingSuit : PreliminaryDisposition → Bool
  | .dismissForCivilJurisdiction => true
  | .dismissAction _ _           => true
  | _                            => false

/-- Karar herhangi bir turde davanin reddi iceriyor mu (`m. 15/1-a` gorev/yetki reddi dahil,
    `m. 15/1-c` husumet ve `m. 15/1-d` dilekce reddi haric)? -/
def PreliminaryDisposition.isAnyDismissal (d : PreliminaryDisposition) : Bool :=
  d.isDismissalEndingSuit || d.isJurisdictionDismissalWithForward

/-- Karar dosyanin gorevli veya yetkili idari mahkemeye gonderilmesini iceriyor mu? -/
def PreliminaryDisposition.forwardsToCompetentAdminCourt : PreliminaryDisposition → Bool
  | .dismissForAdminLackOfJurisdictionAndForward => true
  | _                                            => false

/-- Ilk inceleme sonucu mahkeme esas incelemesine (gerekirse gercek hasma tebligatla)
    gecebilir mi? -/
def PreliminaryDisposition.allowsMeritsContinuation : PreliminaryDisposition → Bool
  | .proceedToServiceAndMerits      => true
  | .serveTrueDefendantAndProceed _ => true
  | _                               => false

/-- IYUK m. 14/3-b idari merci tecavuzu tespiti (`m. 11/1`, `m. 12`, `m. 13/1-2`).
    - `m. 11/1` (iptal) ve `m. 12` (islemden dogan tam yargi) ile idari sozlesme davalarinda
      ozel bir kanun zorunlu kilmadikca dogrudan dava acilabilir.
    - `m. 13/1` (idari eylemden dogan tam yargi) on basvuruyu zorunlu kilar; `m. 13/2`
      adli yargi gorevsizlik istisnasi YALNIZCA `fullRemedyFromAction` icin gecerlidir. -/
def hasAdminAuthorityBypass (inp : PreliminaryExamInput) : Bool :=
  match inp.bypassStatus with
  | .noBypass    => false
  | .clearBypass => true
  | .preSuitApplicationOmitted =>
      match inp.suitType with
      | .fullRemedyFromAction =>
          !inp.priorCivilCourtJurisdictionDismissal
      | .annulment | .fullRemedyFromDecision | .adminContract =>
          inp.specialStatuteRequiresExhaustion

/-- IYUK m. 14/3 kesin kanuni sirasiyla (`a -> b -> c -> d -> e -> f, g`) ilk inceleme
    ve `m. 15` hukumleri.
    - `m. 14/3-d` kapisi yalniz isleme dayanan davalarda (`annulment`, `fullRemedyFromDecision`)
      uygulanir.
    - `m. 14/3-f` (yanlis hasim) hicbir zaman `m. 14/3-g` (`m. 3/5` dilekce eksigi veya `m. 15/5`
      yenilenen dilekcede ayni aykirilik) denetimini atlatmaz veya maskelemez. -/
def evalPreliminaryExam (r : AdminReviewReading) (inp : PreliminaryExamInput) :
    PreliminaryDisposition :=
  match inp.jurisdiction with
  | .civilCourtCompetent         => .dismissForCivilJurisdiction
  | .wrongAdminCourtJurisdiction => .dismissForAdminLackOfJurisdictionAndForward
  | .valid =>
      if hasAdminAuthorityBypass inp then
        .referToAdminAuthority true
      else
        let standingCheck : Option PreliminaryDisposition :=
          match inp.standing with
          | .lacksStandingOrCapacity =>
              some (.dismissAction .m14_3_c_ehliyet "iyuk2577_m15_1_b_ehliyet_yok")
          | .nonLawyerRepresentative =>
              if inp.repeatedNonLawyerDefect then
                some (.dismissAction .m14_3_c_ehliyet "iyuk2577_m15_5_yenilenen_dilekce_ehliyet_vekil")
              else
                some (.rejectPetitionWith30DayRenewal .m14_3_c_ehliyet
                  "iyuk2577_m15_1_d_avukat_olmayan_vekil_30_gun" false)
          | .interestValidButNoDirectPersonalRight =>
              match inp.suitType with
              | .annulment => none
              | .fullRemedyFromDecision | .fullRemedyFromAction =>
                  some (.dismissAction .m14_3_c_ehliyet
                    "iyuk2577_m2_1_b_kisisel_hak_dogrudan_ihlali_yok")
              | .adminContract =>
                  some (.dismissAction .m14_3_c_ehliyet
                    "iyuk2577_m2_1_c_sozlesme_tarafi_ehliyet_yok")
          | .borderlineInterest =>
              match inp.suitType with
              | .annulment =>
                  if r.strictStandingInterest then
                    some (.dismissAction .m14_3_c_ehliyet
                      "iyuk2577_m15_1_b_ehliyet_dar_menfaat_okumasi")
                  else
                    none
              | .fullRemedyFromDecision | .fullRemedyFromAction =>
                  some (.dismissAction .m14_3_c_ehliyet
                    "iyuk2577_m2_1_b_tam_yargida_kisisel_hak_dogrudan_ihlali_gerekli")
              | .adminContract =>
                  some (.dismissAction .m14_3_c_ehliyet
                    "iyuk2577_m2_1_c_sozlesme_tarafi_ehliyet_yok")
          | .valid => none
        match standingCheck with
        | some disp => disp
        | none =>
            if inp.suitType.requiresExecutableActGate &&
               inp.actExecutability == .preparatoryOrNonExecutable then
              .dismissAction .m14_3_d_kesinVeYurutulmesiGerekenIslem
                "iyuk2577_m15_1_b_kesin_yurutulmesi_gereken_islem_yok"
            else
              match inp.deadline with
              | .timeBarred =>
                  .dismissAction .m14_3_e_sureAsimi "iyuk2577_m15_1_b_sure_asimi"
              | .timely =>
                  let wrongDef := inp.defendant == .missingOrWrongDefendant
                  match inp.petitionForm with
                  | .defectiveFirstTime =>
                      .rejectPetitionWith30DayRenewal .m14_3_g_m3VeM5Uygunluk
                        "iyuk2577_m15_1_d_m3_m5_aykirilik_30_gun" wrongDef
                  | .sameDefectRepeatedAfterRenewal =>
                      .dismissAction .m14_3_g_m3VeM5Uygunluk
                        "iyuk2577_m15_5_yenilenen_dilekcede_ayni_aykirilik"
                  | .compliant =>
                      if wrongDef then
                        .serveTrueDefendantAndProceed "iyuk2577_m15_1_c_gercek_hasma_teblig"
                      else
                        .proceedToServiceAndMerits

/-! ### 3. Anayasal yargi yetkisi siniri (`AY m. 125/4`, `IYUK m. 2/2`) ve dava turune gore esas denetimi -/

/-- Yargi denetiminin niteligi: hukuka uygunluk denetimi vs. `AY m. 125/4` ve `IYUK m. 2/2`
    kapsamindaki dort anayasal yasak alan. -/
inductive ReviewAttempt where
  /-- Hukuka uygunluk denetimi (acik takdir hatasi ve yetki saptirmasi denetimi dahil). -/
  | legalityReview
  /-- Yerindelik denetimi girisimi (`AY m. 125/4` c. 1, `IYUK m. 2/2`). -/
  | expediencyMeritSubstitution
  /-- Yurutme gorevinin kanunlarda ve CBK'larda gosterilen sekil ve esaslara uygun olarak
      yerine getirilmesini kisitlayacak bicimde karar girisimi (`AY m. 125/4` c. 2, `IYUK m. 2/2`). -/
  | restrictingExecutiveFunction
  /-- Idari eylem ve islem niteliginde yargi karari girisimi (`AY m. 125/4` c. 2, `IYUK m. 2/2`). -/
  | directAdminActOrder
  /-- Idarenin takdir yetkisini kaldiracak bicimde yargi karari girisimi (`AY m. 125/4` c. 2, `IYUK m. 2/2`). -/
  | discretionRemovalOrder
  deriving DecidableEq, Repr

/-- Mahkemenin kendi yargi yetkisi sinirina uygunluk degerlendirmesi (`AY m. 125/4`, `IYUK m. 2/2`).
    Idari islemin hukuka aykiriligindan ayri tutulur. -/
structure JudicialReviewBoundaryVerdict where
  attempt : ReviewAttempt
  verdict : Verdict
  deriving DecidableEq

/-- `AY m. 125/4` ve `IYUK m. 2/2` yargi yetkisi siniri denetimi. -/
def evalJudicialReviewBoundary (attempt : ReviewAttempt) : JudicialReviewBoundaryVerdict :=
  let v :=
    match attempt with
    | .legalityReview => Verdict.mkSat
    | .expediencyMeritSubstitution =>
        Verdict.mkViol "ay2709_m125_4_yerindelik_yasagi" ["iyuk2577_m2_2_takdir_yetkisi_siniri"]
    | .restrictingExecutiveFunction =>
        Verdict.mkViol "ay2709_m125_4_yurutme_gorevini_kisitlama_yasagi"
          ["iyuk2577_m2_2_yurutme_gorevi_siniri"]
    | .directAdminActOrder =>
        Verdict.mkViol "ay2709_m125_4_idari_islem_niteliginde_karar_yasagi"
          ["iyuk2577_m2_2_takdir_yetkisi_siniri"]
    | .discretionRemovalOrder =>
        Verdict.mkViol "ay2709_m125_4_takdir_yetkisini_kaldirma_yasagi"
          ["iyuk2577_m2_2_takdir_yetkisi_siniri"]
  { attempt := attempt, verdict := v }

/-- Idari islemin bes unsuru (`IYUK m. 2/1-a`: yetki, sekil, sebep, konu, maksat).
    Tum bes unsur varsayilan olarak `.unknown` degerindedir; bos bir kayit asla
    kendiliginden `.sat` uretmez. -/
structure FiveElementsInput where
  /-- Yasama veya yargi islevine el atma (fonksiyon gaspi). -/
  fonksiyonGaspi             : Bool := false
  /-- Idari yetki gaspi. -/
  yetkiGaspi                 : Bool := false
  /-- Kanuni yetki unsuru (`.no` kesin yetkisizlik, `.unknown` eksik olgu). -/
  yetki                      : TriBool := .unknown
  /-- Asli (esasli) sekil ve usul kurallarina uygunluk. -/
  esasliSekil                : TriBool := .unknown
  /-- Tali (sonuca etkili olmayan) sekil sakatligi mevcut mu? -/
  taliSekilDefective         : Bool := false
  /-- Sebep unsuru (`.no` dayanaksiz/gercege aykiri, `.unknown` olgusal ihtilaf). -/
  sebep                      : TriBool := .unknown
  /-- Konu unsuru (`.no` imkansiz veya kanunen yasak konu, `.unknown` eksik olgu). -/
  konu                       : TriBool := .unknown
  /-- Maksat unsuru (`.no` ispatli yetki saptirmasi, `.unknown` kamu yarari/orantililik takdiri). -/
  maksat                     : TriBool := .unknown
  /-- Takdir yetkisinin acik hatali kullanimi / acik olcusuzluk veya yetki saptirmasi
      (yerindelik denetimi degil, hukuka uygunluk denetimi kapsaminda iptal nedeni). -/
  manifestDiscretionaryError : Bool := false
  deriving DecidableEq, Repr

/-- Idari islemin bes unsur yonunden hukuka uygunluk sonucu (`IYUK m. 2/1-a`).
    `.sat`: incelenen bes unsurda hukuka uygunluk;
    `.viol`: iptal nedeni olusturan idari islem sakatligi;
    `.undet`: olgu eksikligi veya acik doku. -/
structure AdminActLegalityVerdict where
  verdict : Verdict
  deriving DecidableEq

def evalElementYetki (elems : FiveElementsInput) : Verdict :=
  if elems.fonksiyonGaspi then
    Verdict.mkViol "iyuk2577_m2_1_a_fonksiyon_gaspi"
  else if elems.yetkiGaspi then
    Verdict.mkViol "iyuk2577_m2_1_a_yetki_gaspi"
  else
    match elems.yetki with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_a_yetki_sakatligi"
    | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_a_yetki_belirsiz")

def evalElementSekil (r : AdminReviewReading) (elems : FiveElementsInput) : Verdict :=
  match elems.esasliSekil with
  | .no      => Verdict.mkViol "iyuk2577_m2_1_a_esasli_sekil_sakatligi"
  | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_a_esasli_sekil_belirsiz")
  | .yes =>
      if elems.taliSekilDefective && r.secondaryFormDefectAnnuls then
        Verdict.mkViol "iyuk2577_m2_1_a_tali_sekil_sakatligi_iptal_okumasi"
      else
        Verdict.mkSat

def evalElementSebep (elems : FiveElementsInput) : Verdict :=
  match elems.sebep with
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iyuk2577_m2_1_a_sebep_sakatligi"
  | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_a_sebep_olgusu_belirsiz")

def evalElementKonu (elems : FiveElementsInput) : Verdict :=
  match elems.konu with
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iyuk2577_m2_1_a_konu_sakatligi"
  | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_a_konu_belirsiz")

def evalElementMaksat (elems : FiveElementsInput) : Verdict :=
  if elems.manifestDiscretionaryError then
    Verdict.mkViol "iyuk2577_m2_1_a_takdir_yetkisi_acik_hata"
  else
    match elems.maksat with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_a_maksat_yetki_saptirmasi"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m2_1_a_maksat_kamu_yarari_takdiri"))

/-- Yalniz idari islemin bes unsuru yonunden hukuka uygunluk denetimi (`IYUK m. 2/1-a`).
    Anayasal yargi siniri (`evalJudicialReviewBoundary`) ile karistirilmaz. -/
def evalAdminActLegality (r : AdminReviewReading) (elems : FiveElementsInput) :
    AdminActLegalityVerdict :=
  { verdict := Verdict.andAll [
      evalElementYetki elems,
      evalElementSekil r elems,
      evalElementSebep elems,
      evalElementKonu elems,
      evalElementMaksat elems
    ] }

/-- Idari eylemden dogan tam yargi davasi (`IYUK m. 2/1-b`, `m. 13/1`) esas girdisi.
    Bes unsur iptal denetimine girmez; hizmet kusuru / kusursuz sorumluluk acik doku
    siniri uzerinden degerlendirilir. -/
structure ActionLiabilityInput where
  /-- Hizmet kusuru (hizmetin kotu, gec veya hic islememesi). -/
  serviceFault         : TriBool := .unknown
  /-- Kusursuz sorumluluk (tehlike veya kamu kulferi karsisinda esitlik). -/
  strictLiabilityBasis : TriBool := .unknown
  /-- Gercek ve dogrudan zarar. -/
  actualDamage         : TriBool := .unknown
  /-- Idari eylem ile zarar arasinda illiyet bagi. -/
  causalLink           : TriBool := .unknown
  /-- Mucbir sebep veya zarar gorenin/ucuncu kisinin agir kusuruyla illiyetin kesilmesi. -/
  causalLinkBroken     : Bool := false
  deriving DecidableEq, Repr

/-- Idari eylemden dogan tam yargi davasi esastan sorumluluk degerlendirmesi. -/
def evalActionLiabilityMerits (inp : ActionLiabilityInput) : Verdict :=
  let vFault :=
    match inp.serviceFault with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_b_hizmet_kusuru_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m2_1_b_hizmet_kusuru_takdiri"))
  let vStrict :=
    match inp.strictLiabilityBasis with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_b_kusursuz_sorumluluk_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m2_1_b_kusursuz_sorumluluk_takdiri"))
  let vBasis := Verdict.or vFault vStrict
  let vDamage :=
    match inp.actualDamage with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_b_gercek_zarar_yok"
    | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_b_zarar_belirsiz")
  let vCausal :=
    if inp.causalLinkBroken then
      Verdict.mkViol "iyuk2577_m2_1_b_illiyet_bagi_kesildi"
    else
      match inp.causalLink with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "iyuk2577_m2_1_b_illiyet_bagi_yok"
      | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_b_illiyet_bagi_belirsiz")
  Verdict.andAll [vBasis, vDamage, vCausal]

/-- Idari sozlesmeden dogan uyusmazlik (`IYUK m. 2/1-c`) esas girdisi.
    Tek tarafli idari islem bes unsur denetimine girmez; sozlesme ifasi/ihlali
    acik doku siniri uzerinden degerlendirilir. -/
structure AdminContractMeritsInput where
  /-- Tahkim sarti haric gecerli idari sozlesme iliskisi. -/
  validAdminContract         : TriBool := .unknown
  /-- Sozlesme hukumlerine aykirilik veya ifa kusuru. -/
  breachOrPerformanceDefault : TriBool := .unknown
  /-- Sozlesmesel talep/edim hakkinin varligi. -/
  remedyEntitlement          : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Idari sozlesme uyusmazligi (`IYUK m. 2/1-c`) esastan degerlendirme. -/
def evalAdminContractMerits (inp : AdminContractMeritsInput) : Verdict :=
  let vContract :=
    match inp.validAdminContract with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_c_gecerli_idari_sozlesme_yok"
    | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m2_1_c_sozlesme_niteligi_belirsiz")
  let vBreach :=
    match inp.breachOrPerformanceDefault with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_c_sozlesme_ihlali_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m2_1_c_sozlesme_ifa_ihlal_takdiri"))
  let vRemedy :=
    match inp.remedyEntitlement with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "iyuk2577_m2_1_c_sozlesmesel_talep_hakki_yok"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m2_1_c_sozlesmesel_edim_takdiri"))
  Verdict.andAll [vContract, vBreach, vRemedy]

/-- Dava turune ozgu esastan inceleme girdisi. -/
inductive SuitMeritsInput where
  | actFiveElements (elems : FiveElementsInput)
  | actionLiability (inp : ActionLiabilityInput)
  | contractDispute (inp : AdminContractMeritsInput)
  deriving DecidableEq, Repr

/-- Dava turune gore ayrilmis esas incelemesi sonucu. -/
inductive SubstantiveMeritsOutcome where
  | actLegality (result : AdminActLegalityVerdict)
  | actionLiability (result : Verdict)
  | contractDispute (result : Verdict)
  | suitTypeMeritsMismatch (code : String)
  deriving DecidableEq

/-- Dava turune gore esas incelemesini yonlendirir:
    - `annulment` ve `fullRemedyFromDecision` -> bes unsur hukuka uygunluk denetimi;
    - `fullRemedyFromAction` -> idari eylem hizmet kusuru / kusursuz sorumluluk denetimi;
    - `adminContract` -> idari sozlesme ifa/ihlal denetimi. -/
def evalSubstantiveMerits (r : AdminReviewReading) (suitType : SuitType)
    (merits : SuitMeritsInput) : SubstantiveMeritsOutcome :=
  match suitType, merits with
  | .annulment, .actFiveElements elems              => .actLegality (evalAdminActLegality r elems)
  | .fullRemedyFromDecision, .actFiveElements elems => .actLegality (evalAdminActLegality r elems)
  | .fullRemedyFromAction, .actionLiability inp     => .actionLiability (evalActionLiabilityMerits inp)
  | .adminContract, .contractDispute inp            => .contractDispute (evalAdminContractMerits inp)
  | _, _ => .suitTypeMeritsMismatch "iyuk2577_m2_1_dava_turu_esas_uyumsuzlugu"

/-- Yargi yetkisi siniri (`AY m. 125/4`, `IYUK m. 2/2`) ile esas incelemesini birbirinden
    ayri alanlarda tutan bilesik degerlendirme. Yargi siniri asildiginda (`boundary.verdict.status = .viol`),
    esasa gecilmez (`substantive = none`); boylece mahkemenin yerindelik ihlali ile idari
    islemin hukuka aykiriligi asla ayni sonucta birlestirilmez. -/
structure JudicialReviewAssessment where
  boundary    : JudicialReviewBoundaryVerdict
  substantive : Option SubstantiveMeritsOutcome
  deriving DecidableEq

def evalMeritsWithBoundary (r : AdminReviewReading) (suitType : SuitType)
    (attempt : ReviewAttempt) (merits : SuitMeritsInput) : JudicialReviewAssessment :=
  let b := evalJudicialReviewBoundary attempt
  if b.verdict.status == .sat then
    { boundary := b, substantive := some (evalSubstantiveMerits r suitType merits) }
  else
    { boundary := b, substantive := none }

/-! ### 4. Kumulatif yurutmenin durdurulmasi (`IYUK m. 27/1, 2, 10`, `AY m. 125/5-6`) -/

/-- AY m. 125/6 kapsamindaki anayasal hal veya nedenler. -/
inductive Ay125_6ConstitutionalGround where
  | stateOfEmergency
  | mobilization
  | war
  | nationalSecurity
  | publicOrder
  | publicHealth
  deriving DecidableEq, Repr

/-- AY m. 125/6 uyarinca yurutmenin durdurulmasi sinirlamasi:
    sayilan anayasal hal/nedenlerden birinin varligi VE bu hal/neden icin acik bir
    kanuni sinirlama hukmunun bulunmasi birlikte aranir. -/
structure Ay125_6StatutoryLimitation where
  ground              : Option Ay125_6ConstitutionalGround := none
  restrictedByStatute : Bool := false
  deriving DecidableEq, Repr

def Ay125_6StatutoryLimitation.isActive (lim : Ay125_6StatutoryLimitation) : Bool :=
  lim.ground.isSome && lim.restrictedByStatute

/-- IYUK m. 27/2 c. 2 "uygulanmakla etkisi tukenecek idari islem" durumu.
    Acik kanuni aciliyet (`clearlyExhaustedUponExecution`) hicbir okuma tarafindan
    etkisizlestirilemez; yalniz sinirdaki tartismali durum (`disputedUrgencyBorderline`)
    doktriner okuma koordinatina tabidir; olgu eksikligi (`unknownFact`) belirsiz kalir. -/
inductive EffectExhaustionStatus where
  | notUrgent
  | clearlyExhaustedUponExecution
  | disputedUrgencyBorderline
  | unknownFact
  deriving DecidableEq, Repr

/-- IYUK m. 27/2 ve AY m. 125/5 gerekceli karar yukumlulugu:
    YD karari verildiginde her iki kumulatif kosulun gerekcesi ayri ayri gosterilmelidir. -/
structure StayReasonedOrderRequirement where
  mustExplainManifestIllegality : Bool := true
  mustExplainIrreparableHarm    : Bool := true
  deriving DecidableEq, Repr

/-- Yurutmenin durdurulmasi karar turleri (`IYUK m. 27/2-3`, `AY m. 125/5`):
    1. `stayDenied`: red (`.viol` — kesin engel, eksik kosul veya `m. 27/3` uyarinca savunma
       alinmadan istemin yerinde olmadiginin anlasilmasi);
    2. `awaitingDefenseBeforeStayDecision`: savunma henuz alinmamisken ve aciliyet istisnasi
       bulunmazken (veya `m. 27/2` c. 3 kamu gorevlisi atama yasaginda) istem reddedilmez,
       savunmanin gelmesi veya surenin gecmesi beklenir (`.undet`);
    3. `provisionalStayPendingDefenseReconsideration`: savunma oncesi yalniz uygulanmakla
       etkisi tukenecek islemde (`m. 27/2` c. 2) savunma alindiktan sonra yeniden karar
       verilmek uzere gecici YD;
    4. `stayEligibleAfterDefense`: savunma alindiktan veya sure gectikten sonra iki kumulatif
       kosulla YD elverisliligi (ayri gerekcelendirme yukumlulugu ile);
    5. `stayUndetermined`: engel yokken kosul veya aciliyet olgusu belirsiz (`.undet`). -/
inductive StayDisposition where
  | stayDenied
  | awaitingDefenseBeforeStayDecision (reasonCode : String)
  | provisionalStayPendingDefenseReconsideration
      (mustReconsiderAfterDefense : Bool)
      (reasoningReq : StayReasonedOrderRequirement)
  | stayEligibleAfterDefense
      (reasoningReq : StayReasonedOrderRequirement)
  | stayUndetermined
  /-- m. 27/4: vergi mahkemesinde tarhiyata karsi dava acilmasi tahsil islemini kendiliginden
      durdurur; ayrica YD karari gerekmez. -/
  | automaticStayByFilingM27_4
  deriving DecidableEq, Repr

/-- Yurutmenin durdurulmasi istemi girdisi. Ilk inceleme kapisi ve yurutulmesi gereken islem
    kosulu bagimsiz `Bool` degildir; dogrudan `prelim` ve `evalPreliminaryExam` sonucundan turetilir. -/
structure StayOfExecutionInput where
  /-- IYUK m. 27/1: dava acilmasi kendiliginden yurutmeyi durdurmaz; ayrica istem gerekir. -/
  stayRequested                    : Bool := true
  /-- IYUK m. 27/2 c. 1 & AY m. 125/5 birinci kumulatif sart: telafisi guc veya imkansiz zarar. -/
  irreparableOrHardToRepairHarm    : TriBool
  /-- IYUK m. 27/2 c. 1 & AY m. 125/5 ikinci kumulatif sart: idari islemin acikca hukuka aykiriligi. -/
  manifestIllegality               : TriBool
  /-- IYUK m. 27/2 c. 1: davali idarenin savunmasi alindi veya savunma suresi gecti mi? -/
  defenseReceivedOrExpired         : Bool := true
  /-- IYUK m. 27/3: savunma alinmadan istemin yerinde olmadigi acikca anlasiliyor mu? -/
  manifestlyUnfoundedWithoutDefense : Bool := false
  /-- IYUK m. 27/2 c. 2: uygulanmakla etkisi tukenecek islem durumu. -/
  effectExhaustedUponExecution     : EffectExhaustionStatus := .notUrgent
  /-- IYUK m. 27/2 c. 3 (6526/17): kamu gorevlisi atama/nakil/gorev-unvan degisikligi/gorevlendirme
      islemleri uygulanmakla etkisi tukenecek islem sayilmaz. -/
  publicOfficialAssignmentAct      : Bool := false
  /-- IYUK m. 27/2 son cumle: yalnizca AYM iptal basvurusu gerekcesiyle YD verilemez. -/
  soleGroundAymApplication         : Bool := false
  /-- IYUK m. 27/10: ayni sebeplere dayanilarak ikinci kez YD isteminde bulunulamaz. -/
  repeatRequestSameGrounds         : Bool := false
  /-- AY m. 125/6: anayasal hal/neden ve acik kanuni sinirlama kaydi. -/
  ay125_6Limitation                : Ay125_6StatutoryLimitation := {}
  /-- IYUK m. 27/4: vergi mahkemesinde tarh edilen vergi, resim, harc ve benzeri mali
      yukumler ile bunlarin zam ve cezalarina karsi (dava konusu edilen bolum icin) dava mi? -/
  taxAssessmentInTaxCourt          : TriBool := .no
  /-- IYUK m. 27/4 istisnasi: m. 26/3 uyarinca islemden kaldirilip yeniden islem gorecek dosya,
      ihtirazi kayitla verilen beyanname uzerine yapilan islem veya tahsilat islemine karsi dava. -/
  m27_4ExceptionApplies            : TriBool := .no
  deriving DecidableEq, Repr

/-- YD degerlendirme sonucu: ilk inceleme karari, ayrismis YD sonucu ve gerekce hukmu. -/
structure StayOutcome where
  preliminary : PreliminaryDisposition
  disposition : StayDisposition
  verdict     : Verdict
  deriving DecidableEq

def evalStayProngHarm : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iyuk2577_m27_2_telafisi_guc_zarar_yok"
  | .unknown => Verdict.mkUndet (.missingFact "iyuk2577_m27_2_zarar_belirsiz")

def evalStayProngIllegality : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "iyuk2577_m27_2_acikca_hukuka_aykirilik_yok"
  | .unknown => Verdict.mkUndet (.openTexture (.custom "iyuk2577_m27_2_acikca_hukuka_aykirilik_takdiri"))

/-- IYUK m. 27/2 ve AY m. 125/5 iki kumulatif kosulunun `Verdict.and` ile birlesimi. -/
def evalStayCumulativeProngs (harm illegality : TriBool) : Verdict :=
  Verdict.and (evalStayProngHarm harm) (evalStayProngIllegality illegality)

/-- IYUK m. 27/2 savunma onceligi, acik kanuni aciliyet istisnasi (`m. 27/2` c. 2)
    ve 6526/17 kamu gorevlisi atama yasagi (`m. 27/2` c. 3) kapisi.
    Savunma beklenmesini gerektiren haller istemi reddetmez (`.viol` degildir);
    savunmanin gelmesini bekleyen `.undet` sonucu uretir. -/
def awaitingDefenseReason? (r : AdminReviewReading) (req : StayOfExecutionInput) : Option String :=
  if req.defenseReceivedOrExpired then
    none
  else if req.publicOfficialAssignmentAct then
    some "iyuk2577_m27_2_kamu_gorevlisi_atama_savunma_beklenmeli"
  else
    match req.effectExhaustedUponExecution with
    | .clearlyExhaustedUponExecution => none
    | .notUrgent                     => some "iyuk2577_m27_2_savunma_bekleniyor"
    | .unknownFact                   => none
    | .disputedUrgencyBorderline =>
        if r.strictUrgentEffectExhaustion then
          some "iyuk2577_m27_2_etki_tukenme_dar_yorum_savunma_beklenmeli"
        else
          none

def evalStayDefenseGate (r : AdminReviewReading) (req : StayOfExecutionInput) : Verdict :=
  if req.defenseReceivedOrExpired then
    Verdict.mkSat
  else if req.publicOfficialAssignmentAct then
    Verdict.mkUndet (.missingFact "iyuk2577_m27_2_kamu_gorevlisi_atama_savunma_beklenmeli")
  else
    match req.effectExhaustedUponExecution with
    | .clearlyExhaustedUponExecution =>
        Verdict.mkSat
    | .notUrgent =>
        Verdict.mkUndet (.missingFact "iyuk2577_m27_2_savunma_bekleniyor")
    | .unknownFact =>
        Verdict.mkUndet (.missingFact "iyuk2577_m27_2_etki_tukenme_olgusu_belirsiz")
    | .disputedUrgencyBorderline =>
        if r.strictUrgentEffectExhaustion then
          Verdict.mkUndet (.missingFact "iyuk2577_m27_2_etki_tukenme_dar_yorum_savunma_beklenmeli")
        else
          Verdict.mkSat

/-- IYUK m. 27/1, 2, 3, 10 ve AY m. 125/5-6 uyarinca mahkeme karariyla yurutmenin durdurulmasi
    degerlendirmesi. Ilk inceleme engeli ve yurutulmesi gereken islem kosulu dogrudan `prelim`
    uzerinden turetilir. -/
def evalStayDiscretionary (r : AdminReviewReading) (prelim : PreliminaryExamInput)
    (req : StayOfExecutionInput) : StayOutcome :=
  let disp := evalPreliminaryExam r prelim
  let vRequested :=
    if req.stayRequested then Verdict.mkSat
    else Verdict.mkViol "iyuk2577_m27_1_dava_acmak_yurutmeyi_durdurmaz"
  let vPrelim :=
    if disp.allowsMeritsContinuation then Verdict.mkSat
    else Verdict.mkViol "iyuk2577_m14_15_ilk_inceleme_engeli"
  let vStaySubject :=
    if prelim.hasExecutableAdminActForStay then Verdict.mkSat
    else Verdict.mkViol "iyuk2577_m27_2_yurutmesi_durdurulabilecek_idari_islem_yok"
  let vAym :=
    if !req.soleGroundAymApplication then Verdict.mkSat
    else Verdict.mkViol "iyuk2577_m27_2_sadece_aym_basvurusu_ile_yd_verilemez"
  let vRepeat :=
    if !req.repeatRequestSameGrounds then Verdict.mkSat
    else Verdict.mkViol "iyuk2577_m27_10_ayni_sebeple_ikinci_yd_yasagi"
  let vAy125_6 :=
    if !req.ay125_6Limitation.isActive then Verdict.mkSat
    else Verdict.mkViol "ay2709_m125_6_kanuni_yd_sinirlamasi"
  let vUnfoundedM27_3 :=
    if req.manifestlyUnfoundedWithoutDefense && !req.defenseReceivedOrExpired then
      Verdict.mkViol "iyuk2577_m27_3_savunmasiz_istem_yerinde_degil_red"
    else Verdict.mkSat
  let vDefense := evalStayDefenseGate r req
  let vProngs := evalStayCumulativeProngs req.irreparableOrHardToRepairHarm req.manifestIllegality
  let v := Verdict.andAll
    [vRequested, vPrelim, vStaySubject, vAym, vRepeat, vAy125_6, vUnfoundedM27_3, vDefense, vProngs]
  let stayDisp :=
    match v.status with
    | .sat =>
        if req.defenseReceivedOrExpired then
          .stayEligibleAfterDefense ⟨true, true⟩
        else
          .provisionalStayPendingDefenseReconsideration true ⟨true, true⟩
    | .undet =>
        match awaitingDefenseReason? r req with
        | some code => .awaitingDefenseBeforeStayDecision code
        | none      => .stayUndetermined
    | .viol  => .stayDenied
    | .conf  => .stayDenied
  { preliminary := disp, disposition := stayDisp, verdict := v }

/-- IYUK m. 27/4 kendiliginden durma kosulu. -/
def automaticTaxStay (req : StayOfExecutionInput) : Bool :=
  req.taxAssessmentInTaxCourt == .yes && req.m27_4ExceptionApplies == .no

/-- Yurutmenin durmasi: once m. 27/4 kendiliginden durma (vergi tarhiyati davasi); degilse
    m. 27/2 vd. karariyla durdurma (`evalStayDiscretionary`). Vergi niteligi veya istisna
    belirsizken istem yoksa sonuc `.undet` kalir. -/
def evalStayOfExecution (r : AdminReviewReading) (prelim : PreliminaryExamInput)
    (req : StayOfExecutionInput) : StayOutcome :=
  let disp := evalPreliminaryExam r prelim
  if automaticTaxStay req then
    { preliminary := disp
      disposition := .automaticStayByFilingM27_4
      verdict :=
        if disp.allowsMeritsContinuation then Verdict.mkSat
        else Verdict.mkUndet (.openTexture (.custom "iyuk2577_m27_4_ilk_incelemede_sona_eren_davada_durma")) }
  else if !req.stayRequested && req.taxAssessmentInTaxCourt != .no &&
      req.m27_4ExceptionApplies != .yes then
    { preliminary := disp
      disposition := .stayUndetermined
      verdict := Verdict.mkUndet (.missingFact "iyuk2577_m27_4_vergi_tarhiyati_veya_istisna_belirsiz") }
  else
    evalStayDiscretionary r prelim req

/-! ### 5. Bilesik idari dava hatti (`m. 14/3` ilk inceleme -> `AY m. 125/4` sinir -> `m. 2` esas + `m. 27` YD) -/

structure AdminCaseOutcome where
  preliminary : PreliminaryDisposition
  review      : Option JudicialReviewAssessment
  stay        : Option StayOutcome
  deriving DecidableEq

/-- Ilk inceleme gecilmeden esasa girilmez; hem esas incelemesi hem de istege bagli
    YD degerlendirmesi ayni `evalPreliminaryExam r prelim` kararindan turetilir. -/
def evalAdminCase (r : AdminReviewReading) (prelim : PreliminaryExamInput)
    (attempt : ReviewAttempt) (merits : SuitMeritsInput)
    (stayReq : Option StayOfExecutionInput := none) : AdminCaseOutcome :=
  let disp := evalPreliminaryExam r prelim
  let rev :=
    if disp.allowsMeritsContinuation then
      some (evalMeritsWithBoundary r prelim.suitType attempt merits)
    else
      none
  { preliminary := disp
    review := rev
    stay := stayReq.map (evalStayOfExecution r prelim) }

/-! ### Yardimci (private) cebir lemmalari -/

private theorem status_and_viol_of_left {a b : Verdict}
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hs : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_viol_of_right {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases hs : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem status_and_sat_iff {a b : Verdict} :
    (Verdict.and a b).status = .sat ↔ a.status = .sat ∧ b.status = .sat := by
  cases hsa : a.status <;> cases hsb : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem foldl_and_ne_conf : ∀ (acc : Verdict) (vs : List Verdict),
    acc.status ≠ .conf → (∀ v ∈ vs, v.status ≠ .conf) →
    (vs.foldl Verdict.and acc).status ≠ .conf
  | acc, [], hacc, _ => hacc
  | acc, v :: vs, hacc, hvs => by
      simp only [List.foldl]
      apply foldl_and_ne_conf
      · exact status_and_ne_conf hacc (hvs v (by simp))
      · intro x hx; exact hvs x (by simp [hx])

private theorem foldl_and_viol_preserve : ∀ (acc : Verdict) (vs : List Verdict),
    acc.status = .viol → (∀ v ∈ vs, v.status ≠ .conf) →
    (vs.foldl Verdict.and acc).status = .viol
  | acc, [], hacc, _ => hacc
  | acc, v :: vs, hacc, hvs => by
      simp only [List.foldl]
      apply foldl_and_viol_preserve
      · exact status_and_viol_of_left hacc (hvs v (by simp))
      · intro x hx; exact hvs x (by simp [hx])

private theorem foldl_and_viol_of_mem : ∀ (acc : Verdict) (vs : List Verdict),
    acc.status ≠ .conf → (∀ v ∈ vs, v.status ≠ .conf) → (∃ v ∈ vs, v.status = .viol) →
    (vs.foldl Verdict.and acc).status = .viol
  | acc, [], _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | acc, v :: vs, hacc, hvs, ⟨w, hmem, hw⟩ => by
      simp only [List.foldl]
      rcases List.mem_cons.mp hmem with rfl | htail
      · apply foldl_and_viol_preserve
        · exact status_and_viol_of_right hacc hw
        · intro x hx; exact hvs x (by simp [hx])
      · apply foldl_and_viol_of_mem
        · exact status_and_ne_conf hacc (hvs v (by simp))
        · intro x hx; exact hvs x (by simp [hx])
        · exact ⟨w, htail, hw⟩

private theorem foldl_and_sat_implies_all : ∀ (acc : Verdict) (vs : List Verdict),
    (vs.foldl Verdict.and acc).status = .sat →
    acc.status = .sat ∧ ∀ v ∈ vs, v.status = .sat
  | acc, [], h => ⟨h, fun _ hm => nomatch hm⟩
  | acc, v :: vs, h => by
      simp only [List.foldl] at h
      have ⟨hhead, htail⟩ := foldl_and_sat_implies_all (Verdict.and acc v) vs h
      have ⟨hacc, hv⟩ := status_and_sat_iff.mp hhead
      refine ⟨hacc, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hv
      · exact htail x hrest

private theorem evalElementYetki_ne_conf (e : FiveElementsInput) :
    (evalElementYetki e).status ≠ .conf := by
  unfold evalElementYetki
  split
  · simp [Verdict.mkViol]
  · split
    · simp [Verdict.mkViol]
    · cases e.yetki <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalElementSekil_ne_conf (r : AdminReviewReading) (e : FiveElementsInput) :
    (evalElementSekil r e).status ≠ .conf := by
  cases h : e.esasliSekil
  · simp only [evalElementSekil, h]; split <;> simp [Verdict.mkViol, Verdict.mkSat]
  · simp [evalElementSekil, h, Verdict.mkViol]
  · simp [evalElementSekil, h, Verdict.mkUndet]

private theorem evalElementSebep_ne_conf (e : FiveElementsInput) :
    (evalElementSebep e).status ≠ .conf := by
  unfold evalElementSebep
  cases e.sebep <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalElementKonu_ne_conf (e : FiveElementsInput) :
    (evalElementKonu e).status ≠ .conf := by
  unfold evalElementKonu
  cases e.konu <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalElementMaksat_ne_conf (e : FiveElementsInput) :
    (evalElementMaksat e).status ≠ .conf := by
  unfold evalElementMaksat
  split
  · simp [Verdict.mkViol]
  · cases e.maksat <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalStayDefenseGate_ne_conf (r : AdminReviewReading) (req : StayOfExecutionInput) :
    (evalStayDefenseGate r req).status ≠ .conf := by
  unfold evalStayDefenseGate
  split
  · simp [Verdict.mkSat]
  · split
    · simp [Verdict.mkUndet]
    · cases req.effectExhaustedUponExecution
      · simp [Verdict.mkUndet]
      · simp [Verdict.mkSat]
      · cases r.strictUrgentEffectExhaustion <;> simp [Verdict.mkUndet, Verdict.mkSat]
      · simp [Verdict.mkUndet]

private theorem stay_prongs_ne_conf (h i : TriBool) :
    (evalStayCumulativeProngs h i).status ≠ .conf := by
  cases h <;> cases i <;>
    simp [evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
      Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem stay_gates_ne_conf (r : AdminReviewReading) (prelim : PreliminaryExamInput)
    (req : StayOfExecutionInput) :
    ∀ v ∈ [
      (if (evalPreliminaryExam r prelim).allowsMeritsContinuation then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m14_15_ilk_inceleme_engeli"),
      (if prelim.hasExecutableAdminActForStay then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m27_2_yurutmesi_durdurulabilecek_idari_islem_yok"),
      (if !req.soleGroundAymApplication then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m27_2_sadece_aym_basvurusu_ile_yd_verilemez"),
      (if !req.repeatRequestSameGrounds then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m27_10_ayni_sebeple_ikinci_yd_yasagi"),
      (if !req.ay125_6Limitation.isActive then Verdict.mkSat
        else Verdict.mkViol "ay2709_m125_6_kanuni_yd_sinirlamasi"),
      (if req.manifestlyUnfoundedWithoutDefense && !req.defenseReceivedOrExpired then
        Verdict.mkViol "iyuk2577_m27_3_savunmasiz_istem_yerinde_degil_red"
        else Verdict.mkSat),
      evalStayDefenseGate r req,
      evalStayCumulativeProngs req.irreparableOrHardToRepairHarm req.manifestIllegality
    ], v.status ≠ .conf := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · split <;> simp [Verdict.mkSat, Verdict.mkViol]
  · exact evalStayDefenseGate_ne_conf r req
  · exact stay_prongs_ne_conf _ _

private theorem stay_req_gate_ne_conf (req : StayOfExecutionInput) :
    (if req.stayRequested then Verdict.mkSat
      else Verdict.mkViol "iyuk2577_m27_1_dava_acmak_yurutmeyi_durdurmaz").status ≠ .conf := by
  split <;> simp [Verdict.mkSat, Verdict.mkViol]

/-! ### 6. Resmi teoremler - Grup A: Sirali ilk inceleme (`IYUK m. 14/3`, `m. 15`, `m. 11`, `m. 12`, `m. 13`) -/

/-- `IYUK m. 14/3-a` ve `m. 15/1-a`: adli yargi gorevli ise ilk inceleme tum sonraki
    bentleri kisa devre yaparak davayi sona erdiren gorev yonunden redle sonuclanir. -/
theorem m14_3_a_civil_jurisdiction_precedes_all_later_gates
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (h : inp.jurisdiction = .civilCourtCompetent) :
    evalPreliminaryExam r inp = .dismissForCivilJurisdiction ∧
    (evalPreliminaryExam r inp).isDismissalEndingSuit = true ∧
    (evalPreliminaryExam r inp).forwardsToCompetentAdminCourt = false := by
  simp [evalPreliminaryExam, PreliminaryDisposition.isDismissalEndingSuit,
    PreliminaryDisposition.forwardsToCompetentAdminCourt, h]

/-- `IYUK m. 14/3-a` ve `m. 15/1-a`: idari yargi icinde gorevsiz/yetkisiz mahkemeye acilan
    dava HEM gorev/yetki yonunden reddedilir HEM DE gorevli/yetkili idari mahkemeye gonderilir;
    davayi tamamen sona erdiren red degildir ve bu mahkeme esasa gecemez. -/
theorem m14_3_a_wrong_admin_court_dismisses_and_forwards
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (h : inp.jurisdiction = .wrongAdminCourtJurisdiction) :
    evalPreliminaryExam r inp = .dismissForAdminLackOfJurisdictionAndForward ∧
    (evalPreliminaryExam r inp).isAnyDismissal = true ∧
    (evalPreliminaryExam r inp).isJurisdictionDismissalWithForward = true ∧
    (evalPreliminaryExam r inp).forwardsToCompetentAdminCourt = true ∧
    (evalPreliminaryExam r inp).isDismissalEndingSuit = false ∧
    (evalPreliminaryExam r inp).allowsMeritsContinuation = false := by
  simp [evalPreliminaryExam, PreliminaryDisposition.isAnyDismissal,
    PreliminaryDisposition.isJurisdictionDismissalWithForward,
    PreliminaryDisposition.forwardsToCompetentAdminCourt,
    PreliminaryDisposition.isDismissalEndingSuit,
    PreliminaryDisposition.allowsMeritsContinuation, h]

/-- `IYUK m. 14/3-b` ve `m. 15/1-e`: gorev/yetki tamamsa acik idari merci tecavuzu
    ehliyet, sure ve husumet incelemelerinden once gelir ve merciye tevdi karari verilir
    (`m. 15/2` basvuru tarihi korunur). -/
theorem m14_3_b_clear_bypass_precedes_standing_and_deadline
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid) (hb : inp.bypassStatus = .clearBypass) :
    evalPreliminaryExam r inp = .referToAdminAuthority true := by
  simp [evalPreliminaryExam, hasAdminAuthorityBypass, hj, hb]

/-- `IYUK m. 11/1`: iptal davasinda ozel bir kanun zorunlu kilmadikca ust makama on
    basvuru ihtiyaridir; yapilmamasi merci tecavuzu sayilmaz. -/
theorem m11_1_annulment_direct_suit_allowed_without_special_statute
    (inp : PreliminaryExamInput)
    (hk : inp.suitType = .annulment)
    (hb : inp.bypassStatus = .preSuitApplicationOmitted)
    (hs : inp.specialStatuteRequiresExhaustion = false) :
    hasAdminAuthorityBypass inp = false := by
  simp [hasAdminAuthorityBypass, hk, hb, hs]

/-- `IYUK m. 12`: idari islemden dogan tam yargi davasinda ozel bir kanun zorunlu
    kilmadikca dogrudan dava acilabilir; on basvuru eksikligi merci tecavuzu sayilmaz. -/
theorem m12_decision_full_remedy_direct_suit_allowed_without_special_statute
    (inp : PreliminaryExamInput)
    (hk : inp.suitType = .fullRemedyFromDecision)
    (hb : inp.bypassStatus = .preSuitApplicationOmitted)
    (hs : inp.specialStatuteRequiresExhaustion = false) :
    hasAdminAuthorityBypass inp = false := by
  simp [hasAdminAuthorityBypass, hk, hb, hs]

/-- `IYUK m. 13/1` ve `m. 15/1-e`: idari eylemden dogan tam yargi davasinda `m. 13/2`
    istisnasi olmaksizin on basvuru yapilmamissa tum okumalarda idari merciye tevdi verilir. -/
theorem m13_1_action_full_remedy_omitted_pre_suit_refers_to_admin
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hk : inp.suitType = .fullRemedyFromAction)
    (hb : inp.bypassStatus = .preSuitApplicationOmitted)
    (hc : inp.priorCivilCourtJurisdictionDismissal = false) :
    evalPreliminaryExam r inp = .referToAdminAuthority true := by
  simp [evalPreliminaryExam, hasAdminAuthorityBypass, hj, hk, hb, hc]

/-- `IYUK m. 13/2`: adli yargi gorevsizlik reddi sonrasi on basvuru muafiyeti YALNIZCA
    `m. 13/1` kapsamindaki idari eylemden dogan tam yargi davasina (`fullRemedyFromAction`)
    uygulanir; baska dava turlerinde ozel kanuni on basvuru zorunlulugunu kaldirmaz. -/
theorem m13_2_exemption_exclusive_to_m13_1_action_suits
    (inp : PreliminaryExamInput)
    (hb : inp.bypassStatus = .preSuitApplicationOmitted)
    (hc : inp.priorCivilCourtJurisdictionDismissal = true) :
    (inp.suitType = .fullRemedyFromAction → hasAdminAuthorityBypass inp = false) ∧
    (inp.suitType ≠ .fullRemedyFromAction →
      inp.specialStatuteRequiresExhaustion = true →
      hasAdminAuthorityBypass inp = true) := by
  constructor
  · intro hk; simp [hasAdminAuthorityBypass, hk, hb, hc]
  · intro hne hs
    cases hk : inp.suitType
    · simp [hasAdminAuthorityBypass, hk, hb, hs]
    · simp [hasAdminAuthorityBypass, hk, hb, hs]
    · exact absurd hk hne
    · simp [hasAdminAuthorityBypass, hk, hb, hs]

/-- `IYUK m. 14/3-c` ve `m. 15/1-b`: acik ehliyet yoklugu tum okumalarda davanin reddiyle
    sonuclanir ve `d`, `e`, `f`, `g` bentlerinden once gelir. -/
theorem m14_3_c_lacks_standing_dismisses_precedes_later_gates
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hb : hasAdminAuthorityBypass inp = false)
    (hs : inp.standing = .lacksStandingOrCapacity) :
    evalPreliminaryExam r inp =
      .dismissAction .m14_3_c_ehliyet "iyuk2577_m15_1_b_ehliyet_yok" := by
  simp [evalPreliminaryExam, hj, hb, hs]

/-- `IYUK m. 14/3-c`, `m. 15/1-d` ve `m. 15/5`: avukat olmayan vekille acilan ilk davada
    30 gun icinde yenileme icin dilekce reddi verilir (davanin reddi degil); yenilenen
    dilekcede ayni aykirilik tekrarlanirsa dava reddedilir. -/
theorem m14_3_c_non_lawyer_rep_first_renews_repeat_dismisses
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hb : hasAdminAuthorityBypass inp = false)
    (hs : inp.standing = .nonLawyerRepresentative) :
    (inp.repeatedNonLawyerDefect = false →
      evalPreliminaryExam r inp =
        .rejectPetitionWith30DayRenewal .m14_3_c_ehliyet
          "iyuk2577_m15_1_d_avukat_olmayan_vekil_30_gun" false ∧
      (evalPreliminaryExam r inp).isAnyDismissal = false) ∧
    (inp.repeatedNonLawyerDefect = true →
      evalPreliminaryExam r inp =
        .dismissAction .m14_3_c_ehliyet
          "iyuk2577_m15_5_yenilenen_dilekce_ehliyet_vekil" ∧
      (evalPreliminaryExam r inp).isDismissalEndingSuit = true) := by
  constructor
  · intro hr
    simp [evalPreliminaryExam, PreliminaryDisposition.isAnyDismissal,
      PreliminaryDisposition.isDismissalEndingSuit,
      PreliminaryDisposition.isJurisdictionDismissalWithForward, hj, hb, hs, hr]
  · intro hr
    simp [evalPreliminaryExam, PreliminaryDisposition.isDismissalEndingSuit, hj, hb, hs, hr]

/-- `IYUK m. 14/3-d`: kesin ve yurutulmesi gereken islem kapisi yalniz isleme dayanan
    davalarda (`annulment`, `fullRemedyFromDecision`) isler; idari eylem (`m. 2/1-b`,
    `m. 13/1`) ve idari sozlesme (`m. 2/1-c`) davalarini hicbir zaman reddetmez. -/
theorem m14_3_d_executable_act_gate_only_for_act_based_suits
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hb : hasAdminAuthorityBypass inp = false)
    (hs : inp.standing = .valid)
    (ha : inp.actExecutability = .preparatoryOrNonExecutable)
    (hd : inp.deadline = .timely)
    (hf : inp.defendant = .correctDefendant)
    (hg : inp.petitionForm = .compliant) :
    (inp.suitType.requiresExecutableActGate = true →
      evalPreliminaryExam r inp =
        .dismissAction .m14_3_d_kesinVeYurutulmesiGerekenIslem
          "iyuk2577_m15_1_b_kesin_yurutulmesi_gereken_islem_yok") ∧
    ((inp.suitType = .fullRemedyFromAction ∨ inp.suitType = .adminContract) →
      evalPreliminaryExam r inp = .proceedToServiceAndMerits) := by
  constructor
  · intro hreq
    simp [evalPreliminaryExam, hj, hb, hs, ha, hreq]
  · intro hnonact
    rcases hnonact with hk | hk <;>
      simp [evalPreliminaryExam, SuitType.requiresExecutableActGate,
        hj, hb, hs, ha, hd, hf, hg, hk]

/-- `IYUK m. 14/3-e` ve `m. 15/1-b`: sure asimi davanin reddine yol acar ve `f` (husumet)
    ile `g` (m. 3-5) bentlerinden once gelir. -/
theorem m14_3_e_time_barred_dismissed_precedes_wrong_defendant
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hb : hasAdminAuthorityBypass inp = false)
    (hs : inp.standing = .valid)
    (ha : inp.actExecutability = .finalAndExecutable)
    (hd : inp.deadline = .timeBarred) :
    evalPreliminaryExam r inp =
      .dismissAction .m14_3_e_sureAsimi "iyuk2577_m15_1_b_sure_asimi" := by
  simp [evalPreliminaryExam, hj, hb, hs, ha, hd]

/-- `IYUK m. 14/3-f, g`, `m. 15/1-c, d` ve `m. 15/5`:
    - Dilekce `m. 3-5` yonunden tamamsa yanlis hasim tek basina asla red sebebi degildir;
      gercek hasma tebligat karariyla dava surer.
    - Ancak yanlis hasim, `m. 3-5` dilekce eksigini (`m. 15/1-d`) veya yenilenen dilekcede
      ayni aykiriligin tekrarlanmasini (`m. 15/5`) asla maskelemez. -/
theorem m14_3_f_wrong_defendant_respects_m14_3_g_petition_gates
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hj : inp.jurisdiction = .valid)
    (hb : hasAdminAuthorityBypass inp = false)
    (hs : inp.standing = .valid)
    (ha : inp.actExecutability = .finalAndExecutable)
    (hd : inp.deadline = .timely)
    (hf : inp.defendant = .missingOrWrongDefendant) :
    (inp.petitionForm = .compliant →
      evalPreliminaryExam r inp =
        .serveTrueDefendantAndProceed "iyuk2577_m15_1_c_gercek_hasma_teblig" ∧
      (evalPreliminaryExam r inp).isAnyDismissal = false ∧
      (evalPreliminaryExam r inp).allowsMeritsContinuation = true) ∧
    (inp.petitionForm = .defectiveFirstTime →
      evalPreliminaryExam r inp =
        .rejectPetitionWith30DayRenewal .m14_3_g_m3VeM5Uygunluk
          "iyuk2577_m15_1_d_m3_m5_aykirilik_30_gun" true ∧
      (evalPreliminaryExam r inp).allowsMeritsContinuation = false) ∧
    (inp.petitionForm = .sameDefectRepeatedAfterRenewal →
      evalPreliminaryExam r inp =
        .dismissAction .m14_3_g_m3VeM5Uygunluk
          "iyuk2577_m15_5_yenilenen_dilekcede_ayni_aykirilik" ∧
      (evalPreliminaryExam r inp).isDismissalEndingSuit = true ∧
      (evalPreliminaryExam r inp).allowsMeritsContinuation = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    simp [evalPreliminaryExam, PreliminaryDisposition.isAnyDismissal,
      PreliminaryDisposition.isDismissalEndingSuit,
      PreliminaryDisposition.isJurisdictionDismissalWithForward,
      PreliminaryDisposition.allowsMeritsContinuation, hj, hb, hs, ha, hd, hf, hg]
  · intro hg
    simp [evalPreliminaryExam, PreliminaryDisposition.allowsMeritsContinuation,
      hj, hb, hs, ha, hd, hf, hg]
  · intro hg
    simp [evalPreliminaryExam, PreliminaryDisposition.isDismissalEndingSuit,
      PreliminaryDisposition.allowsMeritsContinuation, hj, hb, hs, ha, hd, hg]

/-- Evrensel guvence (`IYUK m. 14/3-f, g` & `m. 15/5`): yanlis hasim ile yenilenen
    dilekcede ayni aykiriligin tekrari (`sameDefectRepeatedAfterRenewal`) birlikte
    bulundugunda, diger tum kosullar ne olursa olsun dava ASLA esasa gecmez ve YD
    ASLA `.sat` olmaz. -/
theorem m14_3_f_wrong_defendant_with_repeated_defect_never_reaches_merits_or_sat
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (attempt : ReviewAttempt) (merits : SuitMeritsInput)
    (stayReq : StayOfExecutionInput)
    (_hf : inp.defendant = .missingOrWrongDefendant)
    (hg : inp.petitionForm = .sameDefectRepeatedAfterRenewal) :
    (evalPreliminaryExam r inp).allowsMeritsContinuation = false ∧
    (evalAdminCase r inp attempt merits (some stayReq)).review = none ∧
    (evalStayDiscretionary r inp stayReq).verdict.status = .viol ∧
    (evalStayDiscretionary r inp stayReq).disposition = .stayDenied := by
  have hno : (evalPreliminaryExam r inp).allowsMeritsContinuation = false := by
    unfold evalPreliminaryExam
    cases inp.jurisdiction
    · simp only
      split
      · rfl
      · cases inp.standing
        · simp only
          split
          · rfl
          · cases inp.deadline
            · simp [hg, PreliminaryDisposition.allowsMeritsContinuation]
            · rfl
        · cases inp.suitType
          · simp only
            split
            · rfl
            · cases inp.deadline
              · simp [hg, PreliminaryDisposition.allowsMeritsContinuation]
              · rfl
          · rfl
          · rfl
          · rfl
        · cases inp.suitType
          · cases r.strictStandingInterest
            · simp only [Bool.false_eq_true, ↓reduceIte]
              split
              · rfl
              · cases inp.deadline
                · simp [hg, PreliminaryDisposition.allowsMeritsContinuation]
                · rfl
            · simp [PreliminaryDisposition.allowsMeritsContinuation]
          · rfl
          · rfl
          · rfl
        · rfl
        · cases inp.repeatedNonLawyerDefect <;> rfl
    · rfl
    · rfl
  have hviol : (evalStayDiscretionary r inp stayReq).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf stayReq) (stay_gates_ne_conf r inp stayReq)
    exact ⟨if (evalPreliminaryExam r inp).allowsMeritsContinuation then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m14_15_ilk_inceleme_engeli",
      by simp, by simp [hno, Verdict.mkViol]⟩
  refine ⟨hno, ?_, hviol, ?_⟩
  · simp [evalAdminCase, hno]
  · unfold evalStayDiscretionary at hviol ⊢
    simp only at hviol ⊢
    rw [hviol]

/-- `IYUK m. 2/1-a,b` ehliyet ayrimi: tam yargi davalarinda (`fullRemedyFromDecision`,
    `fullRemedyFromAction`) sinirda veya sirf menfaat ihlali (`borderlineInterest` veya
    `interestValidButNoDirectPersonalRight`) genis menfaat okumasinda (`strictStandingInterest = false`)
    dahi `m. 14/3-c` ehliyet kapisini gecemez ve tum 8 okumada reddedilir; buna karsilik
    iptal davasinda (`annulment`) dogrudan kisisel hak ihlali olmaksizin gecerli menfaat
    (`interestValidButNoDirectPersonalRight`) ehliyet kapisini gecer. -/
theorem m2_1_b_full_remedy_requires_direct_personal_right_not_mere_interest
    (r : AdminReviewReading) (inp : PreliminaryExamInput)
    (hjur : inp.jurisdiction = .valid)
    (hbyp : hasAdminAuthorityBypass inp = false) :
    ((inp.suitType = .fullRemedyFromDecision ∨ inp.suitType = .fullRemedyFromAction) →
     (inp.standing = .borderlineInterest ∨ inp.standing = .interestValidButNoDirectPersonalRight) →
     (evalPreliminaryExam r inp).allowsMeritsContinuation = false ∧
     (evalPreliminaryExam r inp).isDismissalEndingSuit = true) ∧
    (inp.suitType = .annulment →
     inp.standing = .interestValidButNoDirectPersonalRight →
     inp.actExecutability = .finalAndExecutable →
     inp.deadline = .timely →
     inp.defendant = .correctDefendant →
     inp.petitionForm = .compliant →
     evalPreliminaryExam r inp = .proceedToServiceAndMerits) := by
  constructor
  · intro hst hstand
    rcases hst with hst | hst <;> rcases hstand with hs | hs <;>
      simp [evalPreliminaryExam, PreliminaryDisposition.allowsMeritsContinuation,
        PreliminaryDisposition.isDismissalEndingSuit, hjur, hbyp, hst, hs]
  · intro hst hs hact hdl hdef hpet
    simp [evalPreliminaryExam, SuitType.requiresExecutableActGate,
      hjur, hbyp, hst, hs, hact, hdl, hdef, hpet]

/-! ### 7. Resmi teoremler - Grup B: Anayasal sinir (`AY m. 125/4`, `IYUK m. 2/2`) ve dava turu esas ayrimi -/

/-- `AY m. 125/4` ve `IYUK m. 2/2`: yerindelik denetimi girisimi her zaman yargi siniri
    ihlali (`.viol`) uretir ve esas incelemesine asla gecmez (`substantive = none`). -/
theorem ay_m125_4_expediency_review_violates_boundary_not_act
    (r : AdminReviewReading) (st : SuitType) (merits : SuitMeritsInput) :
    (evalMeritsWithBoundary r st .expediencyMeritSubstitution merits).boundary.verdict.status = .viol ∧
    "ay2709_m125_4_yerindelik_yasagi" ∈
      (evalMeritsWithBoundary r st .expediencyMeritSubstitution merits).boundary.verdict.violations ∧
    (evalMeritsWithBoundary r st .expediencyMeritSubstitution merits).substantive = none := by
  simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]

/-- `AY m. 125/4` c. 2 ve `IYUK m. 2/2`: yurutme gorevinin kanunlarda ve CBK'larda
    gosterilen sekil ve esaslara uygun olarak yerine getirilmesini kisitlayacak bicimde
    karar girisimi her zaman yargi siniri ihlali uretir ve esasa gecmez. -/
theorem ay_m125_4_restricting_executive_function_always_viol
    (r : AdminReviewReading) (st : SuitType) (merits : SuitMeritsInput) :
    (evalMeritsWithBoundary r st .restrictingExecutiveFunction merits).boundary.verdict.status = .viol ∧
    "ay2709_m125_4_yurutme_gorevini_kisitlama_yasagi" ∈
      (evalMeritsWithBoundary r st .restrictingExecutiveFunction merits).boundary.verdict.violations ∧
    (evalMeritsWithBoundary r st .restrictingExecutiveFunction merits).substantive = none := by
  simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]

/-- `AY m. 125/4` ve `IYUK m. 2/2`: hukuka uygunluk denetimi disindaki dort yasak
    girisimin tamami yargi siniri ihlali (`.viol`) uretir ve esas hukmunu bloke eder. -/
theorem ay_m125_4_non_legality_attempt_always_violates_boundary
    (r : AdminReviewReading) (st : SuitType) (attempt : ReviewAttempt) (merits : SuitMeritsInput)
    (h : attempt ≠ .legalityReview) :
    (evalMeritsWithBoundary r st attempt merits).boundary.verdict.status = .viol ∧
    (evalMeritsWithBoundary r st attempt merits).substantive = none := by
  cases attempt
  · exact absurd rfl h
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkViol]

/-- `IYUK m. 2/1-a` ve `AY m. 125/4` ayrimi: takdir yetkisinin acik hatali kullanimi
    (`manifestDiscretionaryError = true`) veya ispatli yetki saptirmasi (`maksat = .no`),
    yasakli yerindelik denetimi DEGIL, hukuka uygunluk denetimi siniri icindedir:
    yargi siniri `.sat`, idari islemin hukuka uygunluk sonucu ise `.viol` (iptal nedeni) olur. -/
theorem iyuk_m2_1_a_manifest_discretionary_error_stays_inside_legality_review
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (herr : elems.manifestDiscretionaryError = true ∨ elems.maksat = .no) :
    let res := evalMeritsWithBoundary r .annulment .legalityReview (.actFiveElements elems)
    res.boundary.verdict.status = .sat ∧
    res.substantive = some (.actLegality (evalAdminActLegality r elems)) ∧
    (evalAdminActLegality r elems).verdict.status = .viol := by
  have hm : (evalElementMaksat elems).status = .viol := by
    unfold evalElementMaksat
    rcases herr with hmd | hmk
    · simp [hmd, Verdict.mkViol]
    · split
      · simp [Verdict.mkViol]
      · simp [hmk, Verdict.mkViol]
  have hact : (evalAdminActLegality r elems).verdict.status = .viol := by
    simp only [evalAdminActLegality, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (evalElementYetki_ne_conf elems)
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact evalElementSekil_ne_conf r elems
      · exact evalElementSebep_ne_conf elems
      · exact evalElementKonu_ne_conf elems
      · exact evalElementMaksat_ne_conf elems
    · exact ⟨evalElementMaksat elems, by simp, hm⟩
  refine ⟨?_, ?_, hact⟩
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, Verdict.mkSat]
  · simp [evalMeritsWithBoundary, evalJudicialReviewBoundary, evalSubstantiveMerits, Verdict.mkSat]

/-- Varsayilan (bos) `FiveElementsInput` kaydi tum bes unsurda `.unknown` oldugundan
    asla `.sat` uretmez; `.undet` olarak korunur. -/
theorem five_elements_default_never_sat (r : AdminReviewReading) :
    (evalAdminActLegality r {}).verdict.status = .undet := by
  cases r with
  | mk s st u => cases s <;> cases st <;> cases u <;> decide

/-- `IYUK m. 2/1-a` yetki unsuru: fonksiyon gaspi, yetki gaspi veya acik yetkisizlik
    (`.no`) obur unsurlarin durumundan bagimsiz olarak kesin `.viol` uretir. -/
theorem iyuk_m2_1_a_authority_defect_always_viol
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (h : elems.fonksiyonGaspi = true ∨ elems.yetkiGaspi = true ∨ elems.yetki = .no) :
    (evalAdminActLegality r elems).verdict.status = .viol := by
  have hy : (evalElementYetki elems).status = .viol := by
    unfold evalElementYetki
    rcases h with hf | hg | hy'
    · simp [hf, Verdict.mkViol]
    · by_cases hf : elems.fonksiyonGaspi = true
      · simp [hf, Verdict.mkViol]
      · simp [hf, hg, Verdict.mkViol]
    · split
      · simp [Verdict.mkViol]
      · split
        · simp [Verdict.mkViol]
        · simp [hy', Verdict.mkViol]
  simp only [evalAdminActLegality, Verdict.andAll]
  apply foldl_and_viol_preserve _ _ hy
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact evalElementSekil_ne_conf r elems
  · exact evalElementSebep_ne_conf elems
  · exact evalElementKonu_ne_conf elems
  · exact evalElementMaksat_ne_conf elems

/-- `IYUK m. 2/1-a` asli sekil unsuru: esasli sekil sakatligi (`.no`) tum okumalarda
    kesin `.viol` uretir. -/
theorem iyuk_m2_1_a_essential_form_defect_always_viol
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (h : elems.esasliSekil = .no) :
    (evalAdminActLegality r elems).verdict.status = .viol := by
  simp only [evalAdminActLegality, Verdict.andAll]
  apply foldl_and_viol_of_mem _ _ (evalElementYetki_ne_conf elems)
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact evalElementSekil_ne_conf r elems
    · exact evalElementSebep_ne_conf elems
    · exact evalElementKonu_ne_conf elems
    · exact evalElementMaksat_ne_conf elems
  · exact ⟨evalElementSekil r elems, by simp, by simp [evalElementSekil, h, Verdict.mkViol]⟩

/-- `IYUK m. 2/1-a` konu unsuru: imkansiz veya kanunen yasak konu (`.no`) tum okumalarda
    kesin `.viol` uretir. -/
theorem iyuk_m2_1_a_forbidden_subject_always_viol
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (h : elems.konu = .no) :
    (evalAdminActLegality r elems).verdict.status = .viol := by
  simp only [evalAdminActLegality, Verdict.andAll]
  apply foldl_and_viol_of_mem _ _ (evalElementYetki_ne_conf elems)
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact evalElementSekil_ne_conf r elems
    · exact evalElementSebep_ne_conf elems
    · exact evalElementKonu_ne_conf elems
    · exact evalElementMaksat_ne_conf elems
  · exact ⟨evalElementKonu elems, by simp, by simp [evalElementKonu, h, Verdict.mkViol]⟩

/-- Sert kanuni sakatlik (`yetki = .no`, `esasliSekil = .no` veya `konu = .no`), `maksat`
    acik dokuda (`.unknown`) kalsa dahi kesin `.viol` sonucunu baskilar. -/
theorem iyuk_m2_1_a_hard_defect_dominates_unknown_maksat
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (hhard : elems.yetki = .no ∨ elems.esasliSekil = .no ∨ elems.konu = .no)
    (_hm : elems.maksat = .unknown) :
    (evalAdminActLegality r elems).verdict.status = .viol := by
  rcases hhard with hy | hs | hk
  · exact iyuk_m2_1_a_authority_defect_always_viol r elems (Or.inr (Or.inr hy))
  · exact iyuk_m2_1_a_essential_form_defect_always_viol r elems hs
  · exact iyuk_m2_1_a_forbidden_subject_always_viol r elems hk

/-- Acik doku korunumu (`maksat`): sert unsurlar temiz ve acik takdir hatasi yokken
    kamu yarari/orantililik maksat degerlendirmesi `.unknown` ise hukum `.undet` kalir. -/
theorem iyuk_m2_1_a_open_texture_maksat_stays_undet
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (hf : elems.fonksiyonGaspi = false) (hg : elems.yetkiGaspi = false)
    (hy : elems.yetki = .yes) (hs : elems.esasliSekil = .yes)
    (ht : elems.taliSekilDefective = false ∨ r.secondaryFormDefectAnnuls = false)
    (hb : elems.sebep = .yes) (hk : elems.konu = .yes)
    (hmd : elems.manifestDiscretionaryError = false)
    (hm : elems.maksat = .unknown) :
    (evalAdminActLegality r elems).verdict.status = .undet := by
  rcases ht with ht' | ht' <;>
    simp [evalAdminActLegality, Verdict.andAll, evalElementYetki, evalElementSekil,
      evalElementSebep, evalElementKonu, evalElementMaksat, Verdict.and, statusAnd,
      Verdict.mkSat, Verdict.mkUndet, hf, hg, hy, hs, ht', hb, hk, hmd, hm]

/-- Olgu belirsizligi korunumu (`sebep`): sert unsurlar temiz, acik takdir hatasi yok ve
    maksat `.no` degilken olgusal sebep ihtilafli (`.unknown`) ise hukum `.undet` kalir. -/
theorem iyuk_m2_1_a_disputed_sebep_stays_undet
    (r : AdminReviewReading) (elems : FiveElementsInput)
    (hf : elems.fonksiyonGaspi = false) (hg : elems.yetkiGaspi = false)
    (hy : elems.yetki = .yes) (hs : elems.esasliSekil = .yes)
    (ht : elems.taliSekilDefective = false ∨ r.secondaryFormDefectAnnuls = false)
    (hb : elems.sebep = .unknown) (hk : elems.konu = .yes)
    (hmd : elems.manifestDiscretionaryError = false)
    (hm : elems.maksat ≠ .no) :
    (evalAdminActLegality r elems).verdict.status = .undet := by
  cases hm' : elems.maksat
  · rcases ht with ht' | ht' <;>
      simp [evalAdminActLegality, Verdict.andAll, evalElementYetki, evalElementSekil,
        evalElementSebep, evalElementKonu, evalElementMaksat, Verdict.and, statusAnd,
        Verdict.mkSat, Verdict.mkUndet, hf, hg, hy, hs, ht', hb, hk, hmd, hm']
  · exact absurd hm' hm
  · rcases ht with ht' | ht' <;>
      simp [evalAdminActLegality, Verdict.andAll, evalElementYetki, evalElementSekil,
        evalElementSebep, evalElementKonu, evalElementMaksat, Verdict.and, statusAnd,
        Verdict.mkSat, Verdict.mkUndet, hf, hg, hy, hs, ht', hb, hk, hmd, hm']

/-- `IYUK m. 2/1-b` (idari eylem) ve `m. 2/1-c` (idari sozlesme) davalari bes unsur iptal
    denetiminden gecirilmez; kendi acik doku sinirlarinda (hizmet kusuru / sozlesme ifasi)
    degerlendirilir ve bos girdide `.undet` kalir. -/
theorem iyuk_m2_1_action_and_contract_bypass_five_elements_and_preserve_open_texture
    (r : AdminReviewReading) (elems : FiveElementsInput) :
    evalSubstantiveMerits r .fullRemedyFromAction (.actFiveElements elems) =
      .suitTypeMeritsMismatch "iyuk2577_m2_1_dava_turu_esas_uyumsuzlugu" ∧
    evalSubstantiveMerits r .adminContract (.actFiveElements elems) =
      .suitTypeMeritsMismatch "iyuk2577_m2_1_dava_turu_esas_uyumsuzlugu" ∧
    evalSubstantiveMerits r .fullRemedyFromAction (.actionLiability {}) =
      .actionLiability (evalActionLiabilityMerits {}) ∧
    evalSubstantiveMerits r .adminContract (.contractDispute {}) =
      .contractDispute (evalAdminContractMerits {}) ∧
    (evalActionLiabilityMerits {}).status = .undet ∧
    (evalAdminContractMerits {}).status = .undet := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-! ### 8. Resmi teoremler - Grup C: Kumulatif yurutmenin durdurulmasi (`IYUK m. 27`, `AY m. 125/5-6`) -/

/-- `IYUK m. 27/2` iki kumulatif kosulunun birlesimi tum 9 `(TriBool, TriBool)` hucrede
    asla `.conf` uretmez. -/
theorem iyuk_m27_2_prongs_never_conf_exhaustive (h i : TriBool) :
    (evalStayCumulativeProngs h i).status ≠ .conf :=
  stay_prongs_ne_conf h i

/-- `IYUK m. 27/1`: vergi tarhiyatina iliskin olmayan davada dava acilmasi yurutmeyi
    kendiliginden durdurmaz; YD istemi olmadan sonuc `.viol` ve `.stayDenied` olur
    (m. 27/4 istisnasi icin bkz. `iyuk_m27_4_tax_assessment_suit_stays_collection`). -/
theorem iyuk_m27_1_suit_filing_alone_never_stays
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (h : req.stayRequested = false)
    (hTax : req.taxAssessmentInTaxCourt = .no) :
    (evalStayOfExecution r prelim req).verdict.status = .viol ∧
    (evalStayOfExecution r prelim req).disposition = .stayDenied := by
  have hEq : evalStayOfExecution r prelim req = evalStayDiscretionary r prelim req := by
    have h1 : (TriBool.no == TriBool.yes) = false := rfl
    simp [evalStayOfExecution, automaticTaxStay, hTax, h1]
  rw [hEq]
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_preserve _ _ (by simp [h, Verdict.mkViol])
    exact stay_gates_ne_conf r prelim req
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/4`: vergi mahkemesinde tarhiyata karsi acilan (istisna disi) davada, YD istemi
    olmasa da tahsil islemi dava acilmasiyla durur; tahsilat islemine karsi davada durmaz. -/
theorem iyuk_m27_4_tax_assessment_suit_stays_collection (r : AdminReviewReading) :
    let tax : StayOfExecutionInput := {
      stayRequested := false, irreparableOrHardToRepairHarm := .unknown,
      manifestIllegality := .unknown, taxAssessmentInTaxCourt := .yes }
    (evalStayOfExecution r {} tax).disposition = .automaticStayByFilingM27_4 ∧
    (evalStayOfExecution r {} tax).verdict.status = .sat ∧
    (evalStayOfExecution r {} { tax with m27_4ExceptionApplies := .yes }).disposition =
      .stayDenied := by
  cases r with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- Ilk inceleme kapisi gecilemediginde (`allowsMeritsContinuation = false`) YD istemi
    bagimsiz hicbir bayrakla gecirilemez; dogrudan `.stayDenied` ve `.viol` doner. -/
theorem iyuk_m27_preliminary_failure_always_denies_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (h : (evalPreliminaryExam r prelim).allowsMeritsContinuation = false) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    exact ⟨if (evalPreliminaryExam r prelim).allowsMeritsContinuation then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m14_15_ilk_inceleme_engeli",
      by simp, by simp [h, Verdict.mkViol]⟩
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/2` ve `AY m. 125/5`: telafisi guc veya imkansiz zarar kosulu `.no` iken
    acikca hukuka aykirilik `.yes` olsa dahi YD istemi her zaman reddedilir. -/
theorem iyuk_m27_2_no_harm_always_denies_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (h : req.irreparableOrHardToRepairHarm = .no) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    refine ⟨evalStayCumulativeProngs req.irreparableOrHardToRepairHarm req.manifestIllegality,
      by simp, ?_⟩
    cases hi : req.manifestIllegality <;>
      simp [evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
        h, Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/2` ve `AY m. 125/5`: acikca hukuka aykirilik kosulu `.no` iken
    telafisi guc zarar `.yes` olsa dahi YD istemi her zaman reddedilir. -/
theorem iyuk_m27_2_no_manifest_illegality_always_denies_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (h : req.manifestIllegality = .no) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    refine ⟨evalStayCumulativeProngs req.irreparableOrHardToRepairHarm req.manifestIllegality,
      by simp, ?_⟩
    cases hh : req.irreparableOrHardToRepairHarm <;>
      simp [evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
        h, Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/2`: yurutmesi durdurulabilecek kesin ve yurutulmesi gereken bir idari islem
    bulunmadiginda (`fullRemedyFromAction`, `adminContract` veya `preparatoryOrNonExecutable`),
    iki kumulatif kosul `.yes` olsa dahi YD istemi tum okumalarda `.viol` ve `.stayDenied` doner. -/
theorem iyuk_m27_2_non_executable_or_non_act_suit_denies_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hnoAct : prelim.hasExecutableAdminActForStay = false) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    exact ⟨if prelim.hasExecutableAdminActForStay then Verdict.mkSat
        else Verdict.mkViol "iyuk2577_m27_2_yurutmesi_durdurulabilecek_idari_islem_yok",
      by simp, by simp [hnoAct, Verdict.mkViol]⟩
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/2`: bir kosul `.yes` iken diger kosul `.unknown` ise YD verilemez;
    tum kapilar temiz olsa dahi sonuc `.stayUndetermined` ve `.undet` kalir. -/
theorem iyuk_m27_2_single_prong_yes_other_unknown_stays_undet
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hreq : req.stayRequested = true)
    (hpre : (evalPreliminaryExam r prelim).allowsMeritsContinuation = true)
    (hact : prelim.hasExecutableAdminActForStay = true)
    (haym : req.soleGroundAymApplication = false)
    (hrep : req.repeatRequestSameGrounds = false)
    (hem  : req.ay125_6Limitation.isActive = false)
    (hdef : req.defenseReceivedOrExpired = true)
    (hprongs : (req.irreparableOrHardToRepairHarm = .yes ∧ req.manifestIllegality = .unknown) ∨
               (req.irreparableOrHardToRepairHarm = .unknown ∧ req.manifestIllegality = .yes)) :
    (evalStayDiscretionary r prelim req).verdict.status = .undet ∧
    (evalStayDiscretionary r prelim req).disposition = .stayUndetermined := by
  rcases hprongs with ⟨hh, hi⟩ | ⟨hh, hi⟩ <;>
    simp [evalStayDiscretionary, Verdict.andAll, evalStayDefenseGate, awaitingDefenseReason?,
      evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
      Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkUndet,
      hreq, hpre, hact, haym, hrep, hem, hdef, hh, hi]

/-- `IYUK m. 27/2` gereklilik teoremi: herhangi bir okuma ve girdide YD'nin `.sat`
    olabilmesi icin ilk incelemenin gecilmesi, yurutulmesi gereken bir idari islemin
    bulunmasi VE her iki kumulatif kosulun birlikte `.yes` olmasi zorunludur. -/
theorem iyuk_m27_2_stay_sat_requires_prelim_and_both_prongs_yes
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hsat : (evalStayDiscretionary r prelim req).verdict.status = .sat) :
    (evalPreliminaryExam r prelim).allowsMeritsContinuation = true ∧
    prelim.hasExecutableAdminActForStay = true ∧
    req.irreparableOrHardToRepairHarm = .yes ∧
    req.manifestIllegality = .yes := by
  simp only [evalStayDiscretionary, Verdict.andAll] at hsat
  have ⟨_, hall⟩ := foldl_and_sat_implies_all _ _ hsat
  have hpreV : (if (evalPreliminaryExam r prelim).allowsMeritsContinuation then Verdict.mkSat
      else Verdict.mkViol "iyuk2577_m14_15_ilk_inceleme_engeli").status = .sat :=
    hall _ (by simp)
  have hpre : (evalPreliminaryExam r prelim).allowsMeritsContinuation = true := by
    cases hb : (evalPreliminaryExam r prelim).allowsMeritsContinuation <;>
      simp_all [Verdict.mkSat, Verdict.mkViol]
  have hactV : (if prelim.hasExecutableAdminActForStay then Verdict.mkSat
      else Verdict.mkViol "iyuk2577_m27_2_yurutmesi_durdurulabilecek_idari_islem_yok").status = .sat :=
    hall _ (by simp)
  have hact : prelim.hasExecutableAdminActForStay = true := by
    cases ha : prelim.hasExecutableAdminActForStay <;>
      simp_all [Verdict.mkSat, Verdict.mkViol]
  have hprongs : (evalStayCumulativeProngs req.irreparableOrHardToRepairHarm
      req.manifestIllegality).status = .sat :=
    hall _ (by simp)
  refine ⟨hpre, hact, ?_⟩
  cases hh : req.irreparableOrHardToRepairHarm <;>
    cases hi : req.manifestIllegality <;>
    simp_all [evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
      Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- `IYUK m. 27/2` ve `AY m. 125/5` savunma sonrasi YD yeterlilik ve gerekceli karar
    teoremi: savunma alindiginda veya sure gectiginde temiz kapilar, yurutulmesi gereken
    idari islem ve iki `.yes` kosulu her iki kosulun ayri ayri gerekcelendirilmesi sartiyla
    `stayEligibleAfterDefense` uretir. -/
theorem iyuk_m27_2_after_defense_grants_stay_with_separate_reasons
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hreq : req.stayRequested = true)
    (hpre : (evalPreliminaryExam r prelim).allowsMeritsContinuation = true)
    (hact : prelim.hasExecutableAdminActForStay = true)
    (haym : req.soleGroundAymApplication = false)
    (hrep : req.repeatRequestSameGrounds = false)
    (hem  : req.ay125_6Limitation.isActive = false)
    (hdef : req.defenseReceivedOrExpired = true)
    (hh   : req.irreparableOrHardToRepairHarm = .yes)
    (hi   : req.manifestIllegality = .yes) :
    (evalStayDiscretionary r prelim req).verdict.status = .sat ∧
    (evalStayDiscretionary r prelim req).disposition =
      .stayEligibleAfterDefense ⟨true, true⟩ := by
  simp [evalStayDiscretionary, Verdict.andAll, evalStayDefenseGate,
    evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
    Verdict.and, statusAnd, Verdict.mkSat,
    hreq, hpre, hact, haym, hrep, hem, hdef, hh, hi]

/-- `IYUK m. 27/2` c. 2 acik kanuni istisna teoremi: kamu gorevlisi atama islemi olmayan,
    yurutulmesi gereken ve acikca uygulanmakla etkisi tukenecek islemde (`clearlyExhaustedUponExecution`)
    savunma oncesinde (istem acikca yersiz degilse) TUM 8 OKUMADA
    `provisionalStayPendingDefenseReconsideration` verilir. -/
theorem iyuk_m27_2_clear_urgent_act_grants_provisional_stay_all_readings
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hreq : req.stayRequested = true)
    (hpre : (evalPreliminaryExam r prelim).allowsMeritsContinuation = true)
    (hact : prelim.hasExecutableAdminActForStay = true)
    (haym : req.soleGroundAymApplication = false)
    (hrep : req.repeatRequestSameGrounds = false)
    (hem  : req.ay125_6Limitation.isActive = false)
    (hunf : req.manifestlyUnfoundedWithoutDefense = false)
    (hdef : req.defenseReceivedOrExpired = false)
    (hpub : req.publicOfficialAssignmentAct = false)
    (hurg : req.effectExhaustedUponExecution = .clearlyExhaustedUponExecution)
    (hh   : req.irreparableOrHardToRepairHarm = .yes)
    (hi   : req.manifestIllegality = .yes) :
    (evalStayDiscretionary r prelim req).verdict.status = .sat ∧
    (evalStayDiscretionary r prelim req).disposition =
      .provisionalStayPendingDefenseReconsideration true ⟨true, true⟩ := by
  simp [evalStayDiscretionary, Verdict.andAll, evalStayDefenseGate,
    evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
    Verdict.and, statusAnd, Verdict.mkSat,
    hreq, hpre, hact, haym, hrep, hem, hunf, hdef, hpub, hurg, hh, hi]

/-- `IYUK m. 27/2` c. 1 ve `m. 27/3`: iki maddi kosul `.yes` iken ve kesin engel yokken
    savunma henuz alinmamissa ve aciliyet istisnasi bulunmuyorsa istem reddedilmez (`.stayDenied`
    degildir); mahkeme savunmayi bekler (`awaitingDefenseBeforeStayDecision`, `.undet`). -/
theorem iyuk_m27_2_substantive_prongs_yes_without_defense_or_urgency_awaits_defense
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hreq : req.stayRequested = true)
    (hpre : (evalPreliminaryExam r prelim).allowsMeritsContinuation = true)
    (hact : prelim.hasExecutableAdminActForStay = true)
    (haym : req.soleGroundAymApplication = false)
    (hrep : req.repeatRequestSameGrounds = false)
    (hem  : req.ay125_6Limitation.isActive = false)
    (hunf : req.manifestlyUnfoundedWithoutDefense = false)
    (hdef : req.defenseReceivedOrExpired = false)
    (hpub : req.publicOfficialAssignmentAct = false)
    (hurg : req.effectExhaustedUponExecution = .notUrgent)
    (hh   : req.irreparableOrHardToRepairHarm = .yes)
    (hi   : req.manifestIllegality = .yes) :
    (evalStayDiscretionary r prelim req).verdict.status = .undet ∧
    (evalStayDiscretionary r prelim req).disposition =
      .awaitingDefenseBeforeStayDecision "iyuk2577_m27_2_savunma_bekleniyor" := by
  simp [evalStayDiscretionary, Verdict.andAll, evalStayDefenseGate, awaitingDefenseReason?,
    evalStayCumulativeProngs, evalStayProngHarm, evalStayProngIllegality,
    Verdict.and, statusAnd, Verdict.mkSat, Verdict.mkUndet,
    hreq, hpre, hact, haym, hrep, hem, hunf, hdef, hpub, hurg, hh, hi]

/-- `IYUK m. 27/3`: savunma alinmadan istemin yerinde olmadiginin acikca anlasilmasi halinde
    (`manifestlyUnfoundedWithoutDefense = true`) mahkeme savunma beklemeden YD istemini
    reddeder (`.viol` ve `.stayDenied`). -/
theorem iyuk_m27_3_manifestly_unfounded_denied_without_defense
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hdef : req.defenseReceivedOrExpired = false)
    (hunf : req.manifestlyUnfoundedWithoutDefense = true) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    exact ⟨if req.manifestlyUnfoundedWithoutDefense && !req.defenseReceivedOrExpired then
        Verdict.mkViol "iyuk2577_m27_3_savunmasiz_istem_yerinde_degil_red"
        else Verdict.mkSat,
      by simp, by simp [hdef, hunf, Verdict.mkViol]⟩
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-- `IYUK m. 27/2` c. 1-2: savunma alinmadan veya suresi gecmeden hicbir durumda
    kesinlesmis `stayEligibleAfterDefense` verilemez (en fazla savunma sonrasi yeniden
    degerlendirmeye tabi gecici YD verilebilir). -/
theorem iyuk_m27_2_without_defense_never_full_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hdef : req.defenseReceivedOrExpired = false) (rr : StayReasonedOrderRequirement) :
    (evalStayDiscretionary r prelim req).disposition ≠ .stayEligibleAfterDefense rr := by
  unfold evalStayDiscretionary
  simp only [hdef, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split <;> simp
  · simp
  · simp

/-- `IYUK m. 27/2` ucuncu cumle (`6526/17`): kamu gorevlilerinin atama, nakil, gorev ve
    unvan degisikligi ile gorevlendirme islemleri uygulanmakla etkisi tukenecek islem
    sayilmaz; savunma alinmadan gecici veya kesin YD asla verilemez (`status ≠ .sat`,
    kesin engel yoksa `awaitingDefenseBeforeStayDecision` ile savunma beklenir). -/
theorem iyuk_m27_2_public_official_assignment_never_bypasses_defense
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hdef : req.defenseReceivedOrExpired = false)
    (hpub : req.publicOfficialAssignmentAct = true) :
    (evalStayDiscretionary r prelim req).verdict.status ≠ .sat ∧
    (∀ m rr, (evalStayDiscretionary r prelim req).disposition ≠
      .provisionalStayPendingDefenseReconsideration m rr) ∧
    (∀ rr, (evalStayDiscretionary r prelim req).disposition ≠
      .stayEligibleAfterDefense rr) := by
  have hnotSat : (evalStayDiscretionary r prelim req).verdict.status ≠ .sat := by
    intro hsat
    simp only [evalStayDiscretionary, Verdict.andAll] at hsat
    have ⟨_, hall⟩ := foldl_and_sat_implies_all _ _ hsat
    have hd : (evalStayDefenseGate r req).status = .sat := hall _ (by simp)
    simp [evalStayDefenseGate, hdef, hpub, Verdict.mkUndet] at hd
  refine ⟨hnotSat, ?_, ?_⟩
  · intro m rr
    unfold evalStayDiscretionary at hnotSat ⊢
    simp only at hnotSat ⊢
    split
    · next h => exact absurd h hnotSat
    · split <;> simp
    · simp
    · simp
  · intro rr
    exact iyuk_m27_2_without_defense_never_full_stay r prelim req hdef rr

/-- `AY m. 125/6` tip-guvenli sinirlama teoremi: sinirlama ancak sayilan anayasal
    hal/nedenlerden biri VE acik kanuni sinirlama hukmu birlikte bulundugunda etkinlesir;
    etkin oldugunda tum okumalarda YD'yi engeller; kanuni sinirlama olmadan anayasal
    halin tek basina varligi YD engeli olusturmaz. -/
theorem ay_m125_6_requires_both_constitutional_ground_and_statute
    (lim : Ay125_6StatutoryLimitation) :
    (lim.isActive = true ↔ (∃ g, lim.ground = some g) ∧ lim.restrictedByStatute = true) := by
  cases hg : lim.ground <;> cases hr : lim.restrictedByStatute <;>
    simp [Ay125_6StatutoryLimitation.isActive, hg, hr]

/-- `IYUK m. 27/2` son cumle (yalniz AYM basvurusu), `m. 27/10` (ayni sebeple ikinci istem)
    ve etkin `AY m. 125/6` kanuni sinirlamasi tum okumalarda YD'yi engeller. -/
theorem iyuk_m27_statutory_bars_always_deny_stay
    (r : AdminReviewReading) (prelim : PreliminaryExamInput) (req : StayOfExecutionInput)
    (hbar : req.soleGroundAymApplication = true ∨
            req.repeatRequestSameGrounds = true ∨
            req.ay125_6Limitation.isActive = true) :
    (evalStayDiscretionary r prelim req).verdict.status = .viol ∧
    (evalStayDiscretionary r prelim req).disposition = .stayDenied := by
  have hviol : (evalStayDiscretionary r prelim req).verdict.status = .viol := by
    simp only [evalStayDiscretionary, Verdict.andAll]
    apply foldl_and_viol_of_mem _ _ (stay_req_gate_ne_conf req) (stay_gates_ne_conf r prelim req)
    rcases hbar with haym | hrep | hem
    · exact ⟨if !req.soleGroundAymApplication then Verdict.mkSat
          else Verdict.mkViol "iyuk2577_m27_2_sadece_aym_basvurusu_ile_yd_verilemez",
        by simp, by simp [haym, Verdict.mkViol]⟩
    · exact ⟨if !req.repeatRequestSameGrounds then Verdict.mkSat
          else Verdict.mkViol "iyuk2577_m27_10_ayni_sebeple_ikinci_yd_yasagi",
        by simp, by simp [hrep, Verdict.mkViol]⟩
    · exact ⟨if !req.ay125_6Limitation.isActive then Verdict.mkSat
          else Verdict.mkViol "ay2709_m125_6_kanuni_yd_sinirlamasi",
        by simp, by simp [hem, Verdict.mkViol]⟩
  refine ⟨hviol, ?_⟩
  unfold evalStayDiscretionary at hviol ⊢
  simp only at hviol ⊢
  rw [hviol]

/-! ### 9. Resmi teoremler - Grup D: Bilesik hat ve 3 doktriner yorum koordinati duyarlilik taniklari -/

/-- `allAdminReadings` tam 8 okuma icerir ve her `AdminReviewReading` bu listede yer alir. -/
theorem admin_reading_space_complete (r : AdminReviewReading) :
    allAdminReadings.length = 8 ∧ r ∈ allAdminReadings := by
  cases r with
  | mk s st u =>
      cases s <;> cases st <;> cases u <;> decide

/-- Ilk inceleme engeli asilamadiginda (`allowsMeritsContinuation = false`) esastan
    incelemeye asla gecilmez. -/
theorem preliminary_gate_failure_short_circuits_merits
    (r : AdminReviewReading) (prelim : PreliminaryExamInput)
    (attempt : ReviewAttempt) (merits : SuitMeritsInput)
    (stayReq : Option StayOfExecutionInput)
    (h : (evalPreliminaryExam r prelim).allowsMeritsContinuation = false) :
    (evalAdminCase r prelim attempt merits stayReq).review = none := by
  simp [evalAdminCase, h]

/-- Duyarlilik tanigi 1 (`secondaryFormDefectAnnuls`): tum diger unsurlar temizken yalniz
    tali sekil sakatligi bulunan islemde bu koordinatin degismesi sonucu `.sat`'tan `.viol`'e cevirir. -/
theorem sensitivity_witness_secondary_form_defect :
    let elems : FiveElementsInput := {
      yetki := .yes,
      esasliSekil := .yes,
      taliSekilDefective := true,
      sebep := .yes,
      konu := .yes,
      maksat := .yes
    }
    let rFalse : AdminReviewReading := { r_orthodox with secondaryFormDefectAnnuls := false }
    let rTrue  : AdminReviewReading := { r_orthodox with secondaryFormDefectAnnuls := true }
    (evalAdminActLegality rFalse elems).verdict.status = .sat ∧
    (evalAdminActLegality rTrue elems).verdict.status = .viol := by
  decide

/-- Duyarlilik tanigi 2 (`strictStandingInterest`): sinirda menfaat ihlali iddiasinda
    (`borderlineInterest`) genis yorum esasa gecirirken dar yorum `m. 15/1-b` ile reddeder. -/
theorem sensitivity_witness_strict_standing_interest :
    let inp : PreliminaryExamInput := {
      suitType := .annulment,
      standing := .borderlineInterest
    }
    let rFalse : AdminReviewReading := { r_orthodox with strictStandingInterest := false }
    let rTrue  : AdminReviewReading := { r_orthodox with strictStandingInterest := true }
    evalPreliminaryExam rFalse inp = .proceedToServiceAndMerits ∧
    evalPreliminaryExam rTrue inp =
      .dismissAction .m14_3_c_ehliyet "iyuk2577_m15_1_b_ehliyet_dar_menfaat_okumasi" := by
  decide

/-- Duyarlilik tanigi 3 (`strictUrgentEffectExhaustion`): uygulanmakla etkisi tukenme
    niteligi tartismali sinir islemde (`disputedUrgencyBorderline`) genis yorum savunma
    sonrasi yeniden degerlendirmeye tabi gecici YD'ye izin verirken dar yorum savunma
    beklenmesine (`awaitingDefenseBeforeStayDecision`) karar verir. -/
theorem sensitivity_witness_urgent_effect_exhaustion_scope :
    let req : StayOfExecutionInput := {
      irreparableOrHardToRepairHarm := .yes,
      manifestIllegality := .yes,
      defenseReceivedOrExpired := false,
      effectExhaustedUponExecution := .disputedUrgencyBorderline,
      publicOfficialAssignmentAct := false
    }
    let rFalse : AdminReviewReading := { r_orthodox with strictUrgentEffectExhaustion := false }
    let rTrue  : AdminReviewReading := { r_orthodox with strictUrgentEffectExhaustion := true }
    (evalStayDiscretionary rFalse {} req).disposition =
      .provisionalStayPendingDefenseReconsideration true ⟨true, true⟩ ∧
    (evalStayDiscretionary rTrue {} req).disposition =
      .awaitingDefenseBeforeStayDecision "iyuk2577_m27_2_etki_tukenme_dar_yorum_savunma_beklenmeli" := by
  decide

/-! ### 10. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC26): `manifestIllegality = .yes` iken `irreparableOrHardToRepairHarm = .no`
    ise YD istemi `.viol` ve `.stayDenied` ile reddedilir. -/
example :
    let res := evalStayDiscretionary r_orthodox {} {
      irreparableOrHardToRepairHarm := .no,
      manifestIllegality := .yes
    }
    res.verdict.status = .viol ∧ res.disposition = .stayDenied := by
  decide

/-- Pozitif ikiz (NC27): yerindelik denetimi girisimi yargi siniri ihlali (`.viol`) uretir. -/
example :
    (evalJudicialReviewBoundary .expediencyMeritSubstitution).verdict.status = .viol := by
  decide

/-- Sirali ilk inceleme duman kontrolu: adli yargi gorevi + yanlis hasim + sure asimi
    birlikteyken yalniz `m. 14/3-a` sonucu uretilir. -/
example :
    evalPreliminaryExam r_orthodox {
      jurisdiction := .civilCourtCompetent,
      deadline := .timeBarred,
      defendant := .missingOrWrongDefendant
    } = .dismissForCivilJurisdiction := by
  decide

/-- `AY m. 125/6` duman kontrolu: anayasal neden (`publicHealth`) tek basina kanuni
    sinirlama olmadan YD engeli olusturmaz; kanuni sinirlama eklendiginde YD reddedilir. -/
example :
    let reqNoStatute : StayOfExecutionInput := {
      irreparableOrHardToRepairHarm := .yes,
      manifestIllegality := .yes,
      ay125_6Limitation := { ground := some .publicHealth, restrictedByStatute := false }
    }
    let reqWithStatute : StayOfExecutionInput := {
      reqNoStatute with
      ay125_6Limitation := { ground := some .publicHealth, restrictedByStatute := true }
    }
    (evalStayDiscretionary r_orthodox {} reqNoStatute).disposition =
      .stayEligibleAfterDefense ⟨true, true⟩ ∧
    (evalStayDiscretionary r_orthodox {} reqWithStatute).disposition = .stayDenied := by
  decide

end TrLaw.Reasoning.AdminJudicialReviewDefeasible

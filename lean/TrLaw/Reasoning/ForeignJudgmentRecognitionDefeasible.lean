/-
  TrLaw/Reasoning/ForeignJudgmentRecognitionDefeasible.lean
  5718 sayili Milletlerarasi Ozel Hukuk ve Usul Hukuku Hakkinda Kanun
  (MOHUK m. 50, m. 54, m. 55, m. 56, m. 58, m. 59) ile 5490 sayili Nufus
  Hizmetleri Kanunu m. 27/A-3 koprusu uyarinca yabanci mahkeme kararlarinin
  taninmasi ve tenfizi, tenfizde eda hukmu on kosulu, karsiliklilik hiyerarsisi
  ve tanima istisnasi, munhasir yetki ile itiraza bagli asiri yetki ayrimi,
  kamu duzeni acik dokusu, savunma hakki itirazi, karar sonrasi ifa/engel
  itirazi, basit yargilama usulu ve teblig istisnasi (`m. 55/1`, `m. 58/3`),
  esastan inceleme (`revision au fond`) yasagi ve kesin hukmun geriye yuruyen
  zamansal etkisi modeli
  (Lean 4, sifir acik kanit, sifir Mathlib, yalniz standart cekirdek aksiyomlari).
-/

import TrLaw.TextReader
import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible

open TrLaw.Iyuk
open TrLaw.Reasoning.Verdict

/-! ### 1. Takvim tarihi dogrulamasi, saf sozluksel tarih siralamasi, oncul kokeni ve okuma uzayi -/

/-- Takvim tarihi gecerliligi: `1 ≤ d.year` kosulu ile birlikte Miladi takvim
    gecerliligini (`TextReader.isValidCalendarDate`) zorunlu kilar; `year = 0`
    (ornegin `⟨0, 1, 1⟩`) her zaman gecersizdir. -/
def isValidSimpleDate (d : SimpleDate) : Bool :=
  1 ≤ d.year && TrLaw.TextReader.isValidCalendarDate d.year d.month d.day

/-- Saf sozluksel `(year, month, day)` tarih siralamasi (`a ≤ b`).
    `Tatiller2429.daysBeforeYear` 1970 altinda doymaya ugradigindan, 1970 oncesi
    yabanci mahkeme kararlari dahil tum tarihlerde dogrudan `(year, month, day)`
    uclusu uzerinden karsilastirma yapilir. -/
def lexDateLe (a b : SimpleDate) : Bool :=
  a.year < b.year ||
  (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day ≤ b.day)))

/-- Saf sozluksel `(year, month, day)` kesin kucukluk siralamasi (`a < b`). -/
def lexDateLt (a b : SimpleDate) : Bool :=
  a.year < b.year ||
  (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day < b.day)))

/-- 5718 MOHUK m. 50-59 ve 5490 m. 27/A-3 kapsamindaki normatif oncul etiketleri. -/
inductive MohukPremiseTag where
  | m50ThresholdEligibility
  | m50FinalityRequirement
  | m50_1ExecutableOrderForEnforcement
  | m54_1_aReciprocity
  | m58_1ReciprocityWaiver
  | m54_1_bExclusiveJurisdiction
  | m54_1_bExorbitantJurisdictionObjection
  | m54_1_cPublicOrderOpenTexture
  | m54_1_chDefenseRightsObjection
  | m55_1SimpleProcedureAndService
  | m55_2PostJudgmentDischargeObjection
  | m58_3AdministrativeActionRecognitionProcedure
  | nufus5490M27_A_3JudicialRecognitionRecourse
  | revisionAuFondProhibition
  | m59_1RetroactiveResJudicata
  | ibk2012UnreasonedJudgmentReading
  deriving DecidableEq, Repr

/-- Her MOHUK onculunun hukuki koken siniflandirmasi (`Verdict.PremiseKind`). -/
def mohukPremiseKind : MohukPremiseTag → PremiseKind
  | .m50ThresholdEligibility                     => .textual
  | .m50FinalityRequirement                      => .textual
  | .m50_1ExecutableOrderForEnforcement          => .textual
  | .m54_1_aReciprocity                          => .textual
  | .m58_1ReciprocityWaiver                      => .textual
  | .m54_1_bExclusiveJurisdiction                => .textual
  | .m54_1_bExorbitantJurisdictionObjection      => .textual
  | .m54_1_cPublicOrderOpenTexture               => .interpretive
  | .m54_1_chDefenseRightsObjection              => .textual
  | .m55_1SimpleProcedureAndService              => .textual
  | .m55_2PostJudgmentDischargeObjection         => .textual
  | .m58_3AdministrativeActionRecognitionProcedure => .textual
  | .nufus5490M27_A_3JudicialRecognitionRecourse => .textual
  | .revisionAuFondProhibition                   => .institutional
  | .m59_1RetroactiveResJudicata                 => .textual
  | .ibk2012UnreasonedJudgmentReading            => .interpretive

/-- Yabanci kararlarin taninmasi ve tenfizinde iki koordinatli okuma uzayi (`2^2 = 4` okuma).
    Acik kanun kurallari (`m. 50`, `m. 54/1-a..ch`, `m. 55`, `m. 58`, `m. 59/1`) ve
    `revision au fond` yasagi hicbir okuma tarafindan degistirilemez.

    Dikkat (`2797 sayili Yargitay Kanunu m. 45/5` baglayiciligi):
    Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1 sayili Ictihadi Birlestirme Karari
    baglayici pozitif hukuktur. Bu nedenle yalniz `unreasonedJudgmentPerSePublicOrderViol = false`
    olan okumalar kabul edilebilir pozitif hukuk okumasidir (`isAdmissibleMohukReading = true`);
    `unreasonedJudgmentPerSePublicOrderViol = true` olan okumalar (`r_strict` dahil)
    baglayici pozitif hukukla esit duzeyde degil, karsi-olgusal duyarlilik deneyidir. -/
structure MohukReading where
  /-- Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1 koordinati:
      `false` (baglayici pozitif hukuk / IBK okumasi): yabanci kararin gerekcesiz olmasi
      tek basina `m. 54/1-c` kamu duzenine acik aykirilik olusturmaz;
      `true` (karsi-olgusal duyarlilik okumasi, `isAdmissibleMohukReading = false`):
      gerekcesiz yabanci karar tek basina kamu duzeni engeli sayilir. -/
  unreasonedJudgmentPerSePublicOrderViol : Bool
  /-- `m. 54/1-a` fiili karsiliklilik ispat esigi parametrik yorum koordinati (yalniz
      anlasma/kanun karsilikliligi bulunmadiginda ve fiili uygulama `.borderline` iken
      devreye girer). Kanun metni sinirda kalan fiili uygulamanin ispat esigini acikca
      belirlemediginden, bu koordinat pozitif kanuni bir esik degil, varsayimsal/doktrinel
      bir duyarlilik eksenidir:
      `false` (esnek/varsayimsal ispat okumasi): sinirda kalan fiili karsiliklilik yeterli sayilir;
      `true` (kati ispat okumasi): sinirda kalan fiili uygulama belirsiz (acik doku)
      birakilir. Tanimada (`m. 58/1` c. 2) ve anlasma/kanun karsilikliligi varsa hic uygulanmaz. -/
  strictDeFactoReciprocityProof          : Bool
  deriving DecidableEq, Repr

/-- `2797 sayili Yargitay Kanunu m. 45/5` uyarinca baglayici Yargitay IBBGK 10.02.2012,
    E. 2010/1, K. 2012/1 ile uyumlu kabul edilebilir pozitif hukuk okumasi suzgeci. -/
def isAdmissibleMohukReading (r : MohukReading) : Bool :=
  !r.unreasonedJudgmentPerSePublicOrderViol

/-- Baglayici Yargitay IBBGK 2012/1 ile uyumlu, sinirda fiili karsiliklilikta varsayimsal
    esnek ispat esigini benimseyen kabul edilebilir okuma (`isAdmissibleMohukReading = true`). -/
def r_orthodox : MohukReading := ⟨false, false⟩

/-- Baglayici Yargitay IBBGK 2012/1 ile uyumlu, sinirda fiili karsiliklilik ispatinda
    kati pozitif hukuk okumasi (`isAdmissibleMohukReading = true`). -/
def r_admissibleStrictProof : MohukReading := ⟨false, true⟩

/-- Karsi-olgusal duyarlilik okumasi (`counterfactual sensitivity experiment`,
    `isAdmissibleMohukReading r_strict = false`): `2797 m. 45/5` kapsaminda baglayici
    Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1 ile bagdasmaz; pozitif hukuka
    esit alternatif degil, yalniz gerekce koordinatinin duyarlilik deneyidir. -/
def r_strict : MohukReading := ⟨true, true⟩

/-- Tum 4 okumanin deterministik listesi (2 kabul edilebilir + 2 karsi-olgusal). -/
def allMohukReadings : List MohukReading :=
  [false, true].flatMap fun u =>
    [false, true].map fun d =>
      ⟨u, d⟩

/-- Baglayici IBBGK 2012/1 ile uyumlu kabul edilebilir pozitif hukuk okumalari (2 okuma). -/
def admissibleMohukReadings : List MohukReading :=
  allMohukReadings.filter isAdmissibleMohukReading

/-- Baglayici IBBGK 2012/1 disinda kalan karsi-olgusal duyarlilik okumalari (2 okuma). -/
def counterfactualMohukReadings : List MohukReading :=
  allMohukReadings.filter (fun r => !isAdmissibleMohukReading r)

/-! ### 2. Alt Sistem 1: Esik Uygunluk, Kesinlesme ve `5490 m. 27/A-3` Koprusu (`m. 50`, `m. 55/1`, `m. 58/2`) -/

/-- Yabanci makam tarafindan verilen kararin niteligi (`5718 MOHUK m. 50`, `m. 55/1`, `m. 58/2`). -/
inductive ForeignDecisionKind where
  /-- `5718 MOHUK m. 50/1`: Yabanci mahkemelerden hukuk davalarina iliskin olarak verilmis ilam. -/
  | civilCourtJudgment
  /-- `5718 MOHUK m. 50/2`: Yabanci ceza ilamlarinda yer alan kisisel haklarla ilgili hukumler. -/
  | criminalJudgmentPersonalRightsPart
  /-- `5718 MOHUK m. 50` kapsam disi: Yabanci ceza ilaminin yalniz cezai yaptirim kismi. -/
  | criminalJudgmentPenalPart
  /-- `5718 MOHUK m. 55/1` & `m. 58/2`: Ihtilafsiz kaza (cekismesiz yargi) karari. -/
  | nonContentiousJudicialDecision
  /-- `5718 MOHUK m. 50` kapsam disi: Yargi organinca verilmemis yabanci idari islem/karar
      (5490 sayili Kanun m. 27/A kapsamindaki ozel idari tescil rejimi ayridir). -/
  | foreignAdministrativeDecisionNotJudicial
  deriving DecidableEq, Repr

/-- Karar turu `5718 MOHUK m. 50` / `m. 58` kapsaminda tanima veya tenfize elverisli midir? -/
def ForeignDecisionKind.isEligibleUnderM50 : ForeignDecisionKind → Bool
  | .civilCourtJudgment                       => true
  | .criminalJudgmentPersonalRightsPart       => true
  | .nonContentiousJudicialDecision           => true
  | .criminalJudgmentPenalPart                => false
  | .foreignAdministrativeDecisionNotJudicial => false

/-- Esik uygunluk (karar turu) degerlendirmesi (`5718 MOHUK m. 50/1-2`, `m. 55/1`, `m. 58/2`). -/
def evalDecisionKindEligibility : ForeignDecisionKind → Verdict
  | .civilCourtJudgment                 => Verdict.mkSat
  | .criminalJudgmentPersonalRightsPart => Verdict.mkSat
  | .nonContentiousJudicialDecision     => Verdict.mkSat
  | .criminalJudgmentPenalPart =>
      Verdict.mkViol "mohuk5718_m50_ceza_ilami_cezai_yaptirim_kismi_uygun_degil"
  | .foreignAdministrativeDecisionNotJudicial =>
      Verdict.mkViol "mohuk5718_m50_yargi_karari_olmayan_yabanci_idari_karar_uygun_degil"

/-- Yabanci kararin verildigi devlet kanunlarina gore kesinlesmis olmasi (`5718 MOHUK m. 50/1`). -/
def evalForeignFinality : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol "mohuk5718_m50_1_yabanci_karar_kesinlesmemis"
  | .unknown => Verdict.mkUndet (.missingFact "mohuk5718_m50_1_yabanci_kesinlesme_olgu_eksik")

/-- Alt Sistem 1 girdisi: `decisionKind` zorunlu alandir (varsayilan atanmaz);
    `finalUnderForeignLaw` varsayilan olarak `.unknown` degerindedir. -/
structure ThresholdEligibilityInput where
  decisionKind         : ForeignDecisionKind
  finalUnderForeignLaw : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 50/1-2` ve `m. 58/2` esik uygunluk degerlendirmesi. -/
def evalThresholdEligibility (inp : ThresholdEligibilityInput) : Verdict :=
  Verdict.and
    (evalDecisionKindEligibility inp.decisionKind)
    (evalForeignFinality inp.finalUnderForeignLaw)

/-- `5490 sayili Nufus Hizmetleri Kanunu m. 27/A` kapsamindaki idari tescil sureci sonucu. -/
inductive CivilRegistryM27AOutcome where
  /-- `5490 m. 27/A-1`: Yabanci bosanma/evlilik karari nufus kutugune idari yoldan tescil edildi. -/
  | registeredInCivilRegistryM27A_1
  /-- `5490 m. 27/A-3`: Maddede sayilan sartlari saglamadigi gerekcesiyle idari tescil reddedildi. -/
  | refusedRegistrationM27A_3
  /-- `5490 m. 27/A` kapsamina girmiyor veya idari tescile basvurulmadi. -/
  | notApplicableOrNotApplied
  deriving DecidableEq, Repr

/-- `5490 m. 27/A-3` ile `5718 MOHUK m. 58` arasindaki yargisal tanima basvuru durumu. -/
inductive JudicialRecognitionRecourse where
  /-- Idari tescil tamamlandigindan ayrica yargisal tanima davasi gerekmemektedir. -/
  | registeredAdministrativelyNoCourtActionRequired
  /-- `5490 m. 27/A-3`: Nufus mudurlugunce idari tescil reddedilse dahi tarafin
      `5718 MOHUK m. 58` uyarinca Turk mahkemesinde yargisal tanima isteme hakki saklidir. -/
  | recourseToMohukM58JudicialRecognitionRetained
  /-- Yabanci karar yargi karari niteliginde olmadigindan `5718 MOHUK m. 50 / m. 58`
      kapsaminda yargisal tanimaya elverisli degildir. -/
  | outsideMohukM50NonJudicialDecision
  /-- Idari makamin verdigi ve nufus tescili reddedilen karar: m. 27/A-3 tanimayi 5718'e
      gonderirken 5718 m. 50 mahkeme ilamindan soz eder; sonuc tartismalidir. -/
  | disputedM27A3RefusedAdministrativeDecision
  deriving DecidableEq, Repr

/-- `5490 m. 27/A-3` uyarinca idari tescil reddi halinde yargisal tanima yolu denetimi. -/
def evalCivilRegistryM27A3Recourse
    (decisionKind : ForeignDecisionKind)
    (registryOutcome : CivilRegistryM27AOutcome) : JudicialRecognitionRecourse :=
  match registryOutcome with
  | .registeredInCivilRegistryM27A_1 =>
      .registeredAdministrativelyNoCourtActionRequired
  | .refusedRegistrationM27A_3 =>
      if decisionKind.isEligibleUnderM50 then
        .recourseToMohukM58JudicialRecognitionRetained
      else if decisionKind == .foreignAdministrativeDecisionNotJudicial then
        .disputedM27A3RefusedAdministrativeDecision
      else
        .outsideMohukM50NonJudicialDecision
  | .notApplicableOrNotApplied =>
      if decisionKind.isEligibleUnderM50 then
        .recourseToMohukM58JudicialRecognitionRetained
      else
        .outsideMohukM50NonJudicialDecision

/-! ### 3. Alt Sistem 2: Tenfiz (`m. 50, 54, 55, 56`), Tanima (`m. 58`) ve Usul Profili (`m. 55/1`, `m. 58/3`) -/

/-- Turk mahkemesi onundeki istem turu. -/
inductive RequestKind where
  /-- `5718 MOHUK m. 50, 54, 55, 56`: Tenfiz (icra kabiliyeti kazandirma). -/
  | enforcementTenfiz
  /-- `5718 MOHUK m. 58`: Tanima (kesin hukum ve kesin delil etkisi). -/
  | recognitionTanima
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 55/1` c. 4 yargilama usulu (`basit yargilama usulu`). -/
inductive MohukTrialProcedure where
  | simpleProcedureBasitYargilamaM55_1
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 55/1` c. 1-4 ve `m. 58/3` usul ve teblig gereksinimi profili. -/
structure MohukProceduralProfile where
  /-- `m. 55/1` c. 4: Istemin basit yargilama usulu hukumlerine gore incelenmesi. -/
  trialProcedure              : MohukTrialProcedure
  /-- `m. 55/1` c. 1-3: Karsi tarafa teblig zorunlulugu (`hasimsiz ihtilafsiz kaza`
      kararlarinda `m. 55/1` c. 3 geregi teblig hukmu uygulanmaz -> `false`). -/
  counterpartyServiceRequired : Bool
  /-- `m. 58/1` & `m. 58/3`: Tanima istemi veya yabanci ilama dayanilarak Turkiye'de
      idari bir islemin yapilmasi (`m. 58/3`) tanima usulune tabidir. -/
  followsRecognitionProcedure : Bool
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 54/1-a` kapsaminda fiili karsiliklilik (de facto uygulama) durumu.
    Anlasma veya kanun karsilikliligi (`treatyOrStatutoryReciprocity`) ile ayri tutulur. -/
inductive DeFactoReciprocityStatus where
  /-- Yerlesik ve acik fiili uygulama ile karsiliklilik sabit. -/
  | established
  /-- Sinirda kalan fiili uygulama (okumanin `strictDeFactoReciprocityProof` koordinatina duyarli). -/
  | borderline
  /-- Fiili karsiliklilik uygulamasi yok. -/
  | absent
  /-- Fiili uygulama olgusu belirsiz. -/
  | unknown
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 50/1` eda hukmu kosulunun istem turune gore uygulanabilirligi:
    tenfizde zorunlu (`.applicable`), tanimada aranmaz (`.inapplicablePrereq`). -/
def executableOrderRuleApplicability : RequestKind → RuleApplicability
  | .enforcementTenfiz => .applicable
  | .recognitionTanima => .inapplicablePrereq "mohuk5718_m58_1_tanimada_eda_hukmu_aranmaz"

/-- `5718 MOHUK m. 50/1` tenfiz icin icra kabiliyeti tasiyan eda hukmu (`eda hukmu`) on kosulu.
    Yalniz tespit veya yenilik doguran (insai) kararlar (`.no`) tenfize konu edilemez (`.viol`);
    `.unknown` iken tenfiz `.undet` doner. Tanimada (`m. 58`) eda hukmu aranmaz (`.sat`). -/
def evalM50_1ExecutableOrder
    (reqKind : RequestKind)
    (containsExecutableOrder : TriBool) : Verdict :=
  match reqKind with
  | .recognitionTanima => Verdict.mkSat
  | .enforcementTenfiz =>
      match containsExecutableOrder with
      | .yes     => Verdict.mkSat
      | .no      => Verdict.mkViol "mohuk5718_m50_1_eda_hukmu_yok_tespit_veya_insai_karar_tenfiz_edilemez"
      | .unknown => Verdict.mkUndet (.missingFact "mohuk5718_m50_1_eda_hukmu_olgu_eksik")

/-- `m. 54/1-a` karsiliklilik kuralinin istem turune gore uygulanabilirligi:
    `m. 58/1` c. 2 uyarinca tanimada karsiliklilik kurali istisna ile devre disidir. -/
def reciprocityRuleApplicability : RequestKind → RuleApplicability
  | .enforcementTenfiz => .applicable
  | .recognitionTanima => .defeatedByException "mohuk5718_m58_1_c2_tanimada_karsiliklilik_aranmaz"

/-- `m. 54/1-b` (2. dal) asiri yetki kuralinin uygulanabilirligi: yalniz davalinin
    itirazi halinde devreye girer (`davalinin itiraz etmesi sartiyla`); itiraz olgusu
    `.unknown` ise uygulanabilirlik de `.undetermined` doner. -/
def exorbitantJurisdictionRuleApplicability : TriBool → RuleApplicability
  | .yes     => .applicable
  | .no      => .inapplicablePrereq "mohuk5718_m54_1_b_davalinin_asiri_yetki_itirazi_yok"
  | .unknown => .undetermined (.missingFact "mohuk5718_m54_1_b_asiri_yetki_itiraz_durumu_belirsiz") []

/-- `m. 54/1-ch` savunma hakki kuralinin uygulanabilirligi: yalniz kendisine karsi
    istemde bulunulan kisinin Turk mahkemesine itirazi halinde devreye girer; itiraz
    olgusu `.unknown` ise `.undetermined` doner. -/
def defenseRightsRuleApplicability : TriBool → RuleApplicability
  | .yes     => .applicable
  | .no      => .inapplicablePrereq "mohuk5718_m54_1_ch_davalinin_savunma_hakki_itirazi_yok"
  | .unknown => .undetermined (.missingFact "mohuk5718_m54_1_ch_savunma_hakki_itiraz_durumu_belirsiz") []

/-- `m. 55/2` karar sonrasi ifa/engel itirazinin uygulanabilirligi: tenfiz isteminde
    ve davalinin itirazi uzerine incelenir; itiraz olgusu `.unknown` ise `.undetermined` doner. -/
def postJudgmentDischargeRuleApplicability
    (reqKind : RequestKind) (defendantObjected : TriBool) : RuleApplicability :=
  match reqKind with
  | .recognitionTanima =>
      .inapplicablePrereq "mohuk5718_m58_1_tanimada_m55_2_icra_ifasi_engeli_uygulanmaz"
  | .enforcementTenfiz =>
      match defendantObjected with
      | .yes     => .applicable
      | .no      => .inapplicablePrereq "mohuk5718_m55_2_ifa_veya_engel_itirazi_yok"
      | .unknown => .undetermined (.missingFact "mohuk5718_m55_2_ifa_itiraz_durumu_belirsiz") []

/-- `5718 MOHUK m. 54/1-a` karsiliklilik hiyerarsisi ve `m. 58/1` c. 2 tanima istisnasi:
    - Tanimada (`m. 58/1` c. 2): karsiliklilik aranmaz -> daima `Verdict.mkSat`.
    - Tenfizde:
      1. `treatyOrStatutoryReciprocity = .yes` (anlasma veya kanun hukmu varsa):
         fiili uygulama durumu (`.borderline` veya `.absent` dahil) ne olursa olsun
         daima `Verdict.mkSat` doner.
      2. Anlasma/kanun karsilikliligi yoksa (`.no`) veya belirsizse (`.unknown`),
         fiili uygulama (`deFactoReciprocityStatus`) incelenir:
         - `.established` -> `Verdict.mkSat`
         - `.borderline`  -> `r.strictDeFactoReciprocityProof` ise `.undet` (acik doku),
           degilse `.sat`
         - `.absent`      -> anlasma/kanun da `.no` ise `.viol`, `.unknown` ise `.undet`
         - `.unknown`     -> `.undet` (olgu eksik). -/
def evalM54_1_aReciprocity
    (r : MohukReading)
    (reqKind : RequestKind)
    (treatyOrStatutoryReciprocity : TriBool)
    (deFactoReciprocityStatus : DeFactoReciprocityStatus) : Verdict :=
  match reqKind with
  | .recognitionTanima => Verdict.mkSat
  | .enforcementTenfiz =>
      match treatyOrStatutoryReciprocity with
      | .yes => Verdict.mkSat
      | .no =>
          match deFactoReciprocityStatus with
          | .established => Verdict.mkSat
          | .borderline =>
              if r.strictDeFactoReciprocityProof then
                Verdict.mkUndet (.openTexture (.custom "mohuk5718_m54_1_a_fiili_karsiliklilik_ispat_siniri"))
              else
                Verdict.mkSat
          | .absent =>
              Verdict.mkViol "mohuk5718_m54_1_a_karsiliklilik_yok"
          | .unknown =>
              Verdict.mkUndet (.missingFact "mohuk5718_m54_1_a_fiili_karsiliklilik_belirsiz")
      | .unknown =>
          match deFactoReciprocityStatus with
          | .established => Verdict.mkSat
          | .borderline =>
              if r.strictDeFactoReciprocityProof then
                Verdict.mkUndet (.openTexture (.custom "mohuk5718_m54_1_a_fiili_karsiliklilik_ispat_siniri"))
              else
                Verdict.mkSat
          | .absent | .unknown =>
              Verdict.mkUndet (.missingFact "mohuk5718_m54_1_a_karsiliklilik_belirsiz")

/-- `5718 MOHUK m. 54/1-b` (1. dal): Turk mahkemelerinin munhasir yetkisi.
    Resen incelenir; davalinin itiraz edip etmedigine bagli degildir. -/
def evalM54_1_bExclusiveJurisdiction (inTurkishExclusiveJurisdiction : TriBool) : Verdict :=
  match inTurkishExclusiveJurisdiction with
  | .no      => Verdict.mkSat
  | .yes     => Verdict.mkViol "mohuk5718_m54_1_b_turk_munhasir_yetkisi"
  | .unknown => Verdict.mkUndet (.missingFact "mohuk5718_m54_1_b_munhasir_yetki_belirsiz")

/-- `5718 MOHUK m. 54/1-b` (2. dal): Asiri yetki (dava konusu veya taraflarla gercek
    iliskisi bulunmayan devlet mahkemesi). Yalniz davalinin itirazi uzerine engeldir.
    Guvenli uc degerli mantik: `defendantObjectedExorbitantJurisdiction = .unknown` iken
    itiraz olmadigi sessizce varsayilmaz; asiri yetki `.no` degilse `.undet` doner. -/
def evalM54_1_bExorbitantJurisdiction
    (exorbitantJurisdiction : TriBool)
    (defendantObjectedExorbitantJurisdiction : TriBool) : Verdict :=
  match defendantObjectedExorbitantJurisdiction, exorbitantJurisdiction with
  | .no, _        => Verdict.mkSat
  | _, .no        => Verdict.mkSat
  | .yes, .yes    => Verdict.mkViol "mohuk5718_m54_1_b_asiri_yetki_itirazi_kabul"
  | .yes, .unknown =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_b_asiri_yetki_gercek_baglanti_belirsiz")
  | .unknown, .yes =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_b_asiri_yetki_itiraz_durumu_belirsiz")
  | .unknown, .unknown =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_b_asiri_yetki_ve_itiraz_belirsiz")

/-- `5718 MOHUK m. 54/1-b` iki ayri dalin birlesik yetki denetimi. -/
def evalM54_1_bJurisdiction
    (inTurkishExclusiveJurisdiction exorbitantJurisdiction : TriBool)
    (defendantObjectedExorbitantJurisdiction : TriBool) : Verdict :=
  Verdict.and
    (evalM54_1_bExclusiveJurisdiction inTurkishExclusiveJurisdiction)
    (evalM54_1_bExorbitantJurisdiction exorbitantJurisdiction defendantObjectedExorbitantJurisdiction)

/-- `5718 MOHUK m. 54/1-c` kamu duzeni denetimi (acik doku).
    Resen incelenir; `.unknown` daima `OpenTextureReason` ile `.undet` doner.
    Kabul edilebilir pozitif hukuk okumalarinda (`isAdmissibleMohukReading r = true`,
    `Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1`) yabanci kararin gerekcesiz olmasi
    tek basina kamu duzeni engeli olusturmaz. -/
def evalM54_1_cPublicOrder
    (r : MohukReading)
    (manifestlyContraryToPublicOrder : TriBool)
    (unreasonedForeignJudgment : Bool := false) : Verdict :=
  match manifestlyContraryToPublicOrder with
  | .yes =>
      Verdict.mkViol "mohuk5718_m54_1_c_kamu_duzenine_acikca_aykiri"
  | .unknown =>
      Verdict.mkUndet (.openTexture (.custom "mohuk5718_m54_1_c_kamu_duzeni_acik_doku"))
  | .no =>
      if unreasonedForeignJudgment && r.unreasonedJudgmentPerSePublicOrderViol then
        Verdict.mkViol "mohuk5718_m54_1_c_gerekcesiz_karar_karsi_olgusal_duyarlilik_okumasi"
      else
        Verdict.mkSat

/-- `5718 MOHUK m. 54/1-ch` savunma hakki denetimi (usulsuz cagirma, temsil eksikligi
    veya yabanci hukuka aykiri giyap). Yalniz kendisine karsi istemde bulunulan kisinin
    Turk mahkemesine itirazi halinde engel olur.
    Guvenli uc degerli mantik: `defendantObjectedDefenseRights = .unknown` iken itiraz
    olmadigi sessizce varsayilmaz; ihlal `.no` degilse `.undet` doner. -/
def evalM54_1_chDefenseRights
    (defenseRightsViolatedUnderForeignLaw : TriBool)
    (defendantObjectedDefenseRights : TriBool) : Verdict :=
  match defendantObjectedDefenseRights, defenseRightsViolatedUnderForeignLaw with
  | .no, _        => Verdict.mkSat
  | _, .no        => Verdict.mkSat
  | .yes, .yes    => Verdict.mkViol "mohuk5718_m54_1_ch_savunma_hakki_ihlali_itirazi_kabul"
  | .yes, .unknown =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_ch_savunma_hakki_olgu_eksik")
  | .unknown, .yes =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_ch_savunma_hakki_itiraz_durumu_belirsiz")
  | .unknown, .unknown =>
      Verdict.mkUndet (.missingFact "mohuk5718_m54_1_ch_savunma_hakki_ve_itiraz_belirsiz")

/-- `5718 MOHUK m. 55/2` & `m. 56/1` karar sonrasi ifa/engel itirazi sonucu. -/
inductive DischargeEffect where
  | noDischargeBar
  | partialEnforcementOnly
  | barredFullDischargeOrImpediment
  | undeterminedDischarge
  deriving DecidableEq, Repr

/-- `m. 55/2` karar sonrasi ifa veya yerine getirme engeli degerlendirme kaydi. -/
structure PostJudgmentDischargeOutcome where
  effect  : DischargeEffect
  verdict : Verdict
  deriving DecidableEq

/-- `5718 MOHUK m. 55/2` & `m. 56/1` karar sonrasi kismi/tam ifa veya engel itirazi denetimi.
    - Tanimada (`m. 58/1`) icrai ifa itirazi kesin hukum etkisinin taninmasina engel degildir.
    - Tenfizde `defendantObjectedPostJudgmentDischarge = .no` veya `alreadySatisfiedOrImpeded = .no`
      iken engel dogmaz (`.sat`).
    - Itiraz durumu `.unknown` iken ifa `.no` degilse itiraz yoklugu sessizce varsayilmaz (`.undet`).
    - Tam ifa veya tam engel (`dischargeIsPartialOnly = .no`) tenfizi engeller (`.viol`).
    - Yalniz kismi ifa (`dischargeIsPartialOnly = .yes`) kalan kisim icin `m. 56/1` kismi
      tenfize izin verir (`.partialEnforcementOnly`, `.sat`). -/
def evalM55_2PostJudgmentDischarge
    (reqKind : RequestKind)
    (defendantObjectedPostJudgmentDischarge : TriBool)
    (alreadySatisfiedOrImpeded dischargeIsPartialOnly : TriBool) :
    PostJudgmentDischargeOutcome :=
  match reqKind with
  | .recognitionTanima =>
      { effect := .noDischargeBar, verdict := Verdict.mkSat }
  | .enforcementTenfiz =>
      match defendantObjectedPostJudgmentDischarge, alreadySatisfiedOrImpeded with
      | .no, _ =>
          { effect := .noDischargeBar, verdict := Verdict.mkSat }
      | _, .no =>
          { effect := .noDischargeBar, verdict := Verdict.mkSat }
      | .yes, .unknown =>
          { effect := .undeterminedDischarge
            verdict := Verdict.mkUndet (.missingFact "mohuk5718_m55_2_ifa_veya_engel_olgu_eksik") }
      | .unknown, .yes =>
          { effect := .undeterminedDischarge
            verdict := Verdict.mkUndet (.missingFact "mohuk5718_m55_2_ifa_itiraz_durumu_belirsiz") }
      | .unknown, .unknown =>
          { effect := .undeterminedDischarge
            verdict := Verdict.mkUndet (.missingFact "mohuk5718_m55_2_ifa_ve_itiraz_belirsiz") }
      | .yes, .yes =>
          match dischargeIsPartialOnly with
          | .yes =>
              { effect := .partialEnforcementOnly
                verdict := Verdict.mkSat }
          | .no =>
              { effect := .barredFullDischargeOrImpediment
                verdict := Verdict.mkViol "mohuk5718_m55_2_tamamen_ifa_veya_yerine_getirme_engeli" }
          | .unknown =>
              { effect := .undeterminedDischarge
                verdict := Verdict.mkUndet (.missingFact "mohuk5718_m55_2_kismi_tam_kapsam_belirsiz") }

/-- Yabanci mahkeme kararinin taninmasi veya tenfizi istemi girdisi.
    - `requestKind` ve `decisionKind` zorunlu alanlardir (varsayilan atanmaz).
    - Sonucu belirleyen tum olgu ve itiraz alanlari (`TriBool` / `DeFactoReciprocityStatus`)
      varsayilan olarak `.unknown` degerindedir; eksik olgu veya eksik itiraz bilgisi asla
      sessizce olumlu/olumsuz varsayilip `.sat` uretmez. -/
structure ForeignJudgmentRequestInput where
  requestKind                             : RequestKind
  decisionKind                            : ForeignDecisionKind
  finalUnderForeignLaw                    : TriBool := .unknown
  /-- `5718 MOHUK m. 50/1`: Yabanci ilamin icra kabiliyeti tasiyan eda hukmu icermesi.
      Tenfiz icin `.yes` zorunludur; tespit/insai kararlarda (`.no`) tenfiz reddedilir,
      tanima (`m. 58`) ise eda hukmu aramaz. -/
  containsExecutableOrder                 : TriBool := .unknown
  /-- `5718 MOHUK m. 54/1-a` (ust basamak): Anlasma veya kanun hukmu ile karsiliklilik.
      `.yes` oldugunda fiili uygulama durumundan bagimsiz olarak `m. 54/1-a` saglanir. -/
  treatyOrStatutoryReciprocity            : TriBool := .unknown
  /-- `5718 MOHUK m. 54/1-a` (alt basamak): Fiili karsiliklilik uygulamasi durumu. -/
  deFactoReciprocityStatus                : DeFactoReciprocityStatus := .unknown
  inTurkishExclusiveJurisdiction          : TriBool := .unknown
  exorbitantJurisdiction                  : TriBool := .unknown
  defendantObjectedExorbitantJurisdiction : TriBool := .unknown
  manifestlyContraryToPublicOrder         : TriBool := .unknown
  unreasonedForeignJudgment               : Bool := false
  defenseRightsViolatedUnderForeignLaw    : TriBool := .unknown
  defendantObjectedDefenseRights          : TriBool := .unknown
  defendantObjectedPostJudgmentDischarge  : TriBool := .unknown
  alreadySatisfiedOrImpeded               : TriBool := .unknown
  dischargeIsPartialOnly                  : TriBool := .unknown
  /-- `5718 MOHUK m. 55/1` c. 3: Hasimsiz ihtilafsiz kaza kararlarinda karsi tarafa
      teblig hukmu uygulanmaz. -/
  isUncontestedNonContentious             : Bool := false
  /-- `5718 MOHUK m. 58/3`: Yabanci mahkeme ilamina dayanilarak Turkiye'de idari bir
      islemin yapilmasinda da tanima usulu uygulanir. -/
  forTurkishAdministrativeActionM58_3     : Bool := false
  /-- `5490 m. 27/A`: Nufus mudurlugunde idari tescil basvurusunun sonucu;
      `.refusedRegistrationM27A_3` olsa dahi `MOHUK m. 58` yargisal tanima hakki saklidir. -/
  civilRegistryM27AOutcome                : CivilRegistryM27AOutcome := .notApplicableOrNotApplied
  /-- Turk mahkemesinin yabanci kararin esasina veya uyguladigi hukuka katilmamasi;
      `revision au fond` yasagi geregi tek basina tanima/tenfiz engeli olusturmaz. -/
  courtDisagreesWithForeignMerits         : Bool := false
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 55/1` c. 1-4 ve `m. 58/3` usul profili hesaplayicisi. -/
def evalProceduralProfile (inp : ForeignJudgmentRequestInput) : MohukProceduralProfile :=
  { trialProcedure := .simpleProcedureBasitYargilamaM55_1
    counterpartyServiceRequired :=
      !(inp.decisionKind == .nonContentiousJudicialDecision && inp.isUncontestedNonContentious)
    followsRecognitionProcedure :=
      (inp.requestKind == .recognitionTanima) || inp.forTurkishAdministrativeActionM58_3 }

/-- Tanima ve tenfiz isteminin nihai yargisal sonucu (`5718 MOHUK m. 50, 54, 55, 56, 58`). -/
inductive RecognitionEnforcementDisposition where
  | grantedFullRecognition
  | grantedFullEnforcement
  | grantedPartialEnforcementM56_1
  | refusedStatutoryBar
  | undeterminedPendingFactsOrOpenTexture
  deriving DecidableEq, Repr

/-- Tanima ve tenfiz istemi degerlendirme kaydi. -/
structure ForeignJudgmentEvalOutcome where
  requestKind       : RequestKind
  disposition       : RecognitionEnforcementDisposition
  proceduralProfile : MohukProceduralProfile
  verdict           : Verdict
  deriving DecidableEq

/-- `5718 MOHUK m. 58/3` uyarinca etkin istem turu: Turkiye'de idari bir islem
    yapilmasi amaci (`forTurkishAdministrativeActionM58_3 = true`) istemi dogrudan
    `m. 58` tanima usulu ve esas kosullarina yonlendirir. -/
def effectiveRequestKind (inp : ForeignJudgmentRequestInput) : RequestKind :=
  if inp.forTurkishAdministrativeActionM58_3 then .recognitionTanima else inp.requestKind

/-- Tam istemde esik denetimi: m. 27/A-3 uyarinca tescili reddedilen idari karar icin sonuc
    tartismalidir (`.undet`); digerlerinde `evalThresholdEligibility`. -/
def evalRequestThreshold (registry : CivilRegistryM27AOutcome) (kind : ForeignDecisionKind)
    (finality : TriBool) : Verdict :=
  if registry == .refusedRegistrationM27A_3 &&
      kind == .foreignAdministrativeDecisionNotJudicial then
    Verdict.and
      (Verdict.mkUndet (.openTexture (.custom "mohuk5718_m50_5490_m27A_3_idari_karar_tanima_okumasi")))
      (evalForeignFinality finality)
  else
    evalThresholdEligibility { decisionKind := kind, finalUnderForeignLaw := finality }

/-- `5718 MOHUK m. 50, 54, 55, 56, 58` birlesik tanima/tenfiz degerlendirmesi.
    Not (`m. 58/3`): `forTurkishAdministrativeActionM58_3 = true` iken istem
    `m. 58` tanima usulu ve esas kosullarina yonlendirilir (karsiliklilik ve
    eda hukmu aranmaz); usul profili ile esas degerlendirmesi birbiriyle tutarlidir. -/
def evalForeignJudgmentRequest
    (r : MohukReading)
    (inp : ForeignJudgmentRequestInput) : ForeignJudgmentEvalOutcome :=
  let effectiveKind : RequestKind := effectiveRequestKind inp
  let vThreshold := evalRequestThreshold inp.civilRegistryM27AOutcome inp.decisionKind
    inp.finalUnderForeignLaw
  let vExec := evalM50_1ExecutableOrder effectiveKind inp.containsExecutableOrder
  let vRecip := evalM54_1_aReciprocity r effectiveKind
    inp.treatyOrStatutoryReciprocity inp.deFactoReciprocityStatus
  let vJuris := evalM54_1_bJurisdiction
    inp.inTurkishExclusiveJurisdiction
    inp.exorbitantJurisdiction
    inp.defendantObjectedExorbitantJurisdiction
  let vPublicOrder := evalM54_1_cPublicOrder r
    inp.manifestlyContraryToPublicOrder inp.unreasonedForeignJudgment
  let vDefense := evalM54_1_chDefenseRights
    inp.defenseRightsViolatedUnderForeignLaw inp.defendantObjectedDefenseRights
  let discharge := evalM55_2PostJudgmentDischarge
    effectiveKind
    inp.defendantObjectedPostJudgmentDischarge
    inp.alreadySatisfiedOrImpeded
    inp.dischargeIsPartialOnly
  let combined :=
    Verdict.and vThreshold
      (Verdict.and vExec
        (Verdict.and vRecip
          (Verdict.and vJuris
            (Verdict.and vPublicOrder
              (Verdict.and vDefense discharge.verdict)))))
  let disp :=
    match combined.status with
    | .sat =>
        match effectiveKind with
        | .recognitionTanima => .grantedFullRecognition
        | .enforcementTenfiz =>
            match discharge.effect with
            | .partialEnforcementOnly => .grantedPartialEnforcementM56_1
            | _                       => .grantedFullEnforcement
    | .viol => .refusedStatutoryBar
    | .undet | .conf => .undeterminedPendingFactsOrOpenTexture
  { requestKind := effectiveKind
    disposition := disp
    proceduralProfile := evalProceduralProfile inp
    verdict := combined }

/-! ### 4. Esastan Inceleme Yasagi (`Revision au Fond`, `PremiseKind.institutional` & `m. 54-55`) -/

/-- Turk mahkemesinin tanima/tenfiz istemini reddetme girisiminin dayanagi. -/
inductive RefusalBasisAttempt where
  /-- `5718 MOHUK m. 50, 54 veya 55` kapsaminda kanuni sart incelemesine dayanan karar. -/
  | statutoryM50M54M55Ground
  /-- Yabanci mahkeme kararinin esastan yeniden incelenmesi (`revision au fond`). -/
  | meritsReexaminationRevisionAuFond
  /-- Yabanci mahkemenin uyguladigi hukukun Turk kanunlar ihtilafi kurallarina gore
      farkli olmasi gerekcesiyle ret (2675 sayili eski MOHUK m. 38/e 5718'de kaldirilmistir). -/
  | foreignChoiceOfLawDisagreement
  /-- Yabanci mahkemenin maddi vakaa ve delil degerlendirmesine katilmama gerekcesiyle ret. -/
  | foreignFactFindingDisagreement
  deriving DecidableEq, Repr

/-- Turk mahkemesinin ret gerekcesinin `revision au fond` yasagina uygunluk girdisi.
    Tum olgu alanlari varsayilan olarak `.unknown` / `none` degerindedir; bos kayit `{}`
    asla `.sat` uretmez, daima `.undet` doner. -/
structure RevisionAuFondInput where
  /-- Ret gerekcesinin yalnizca yabanci kararin esasina veya uygulanan hukuka katilmamaya
      dayanip dayanmadigi (`.yes` ise `revision au fond` yasagi ihlalidir). -/
  meritsDisagreementOnly        : TriBool := .unknown
  /-- Ret gerekcesinin `5718 MOHUK m. 50, 54 veya 55` kapsaminda kanuni bir engele
      dayanip dayanmadigi (`.no` ise kanuni dayanak yoktur -> `.viol`). -/
  refusalGroundedOnStatutoryBar : TriBool := .unknown
  /-- Biliniyorsa somut ret girisiminin siniflandirmasi (`none` iken belirsiz). -/
  attempt                       : Option RefusalBasisAttempt := none
  deriving DecidableEq, Repr

/-- `Revision au fond` yargi siniri denetimi sonucu (kurumsal oncul kokeni tasir). -/
structure MeritsReviewBoundaryOutcome where
  premiseKind : PremiseKind
  attempt     : Option RefusalBasisAttempt
  verdict     : Verdict
  deriving DecidableEq

/-- `Revision au fond` yasagi denetimi (`PremiseKind.institutional` + `5718 MOHUK m. 54-55`).
    - Esasa katilmama (`.yes`), yasakli `attempt` turleri veya kanuni engel dayanaginin
      yoklugu (`.no`) daima `.viol` uretir.
    - Yalniz `meritsDisagreementOnly = .no` ve `refusalGroundedOnStatutoryBar = .yes`
      birlikte kanitlandiginda (ve yasakli `attempt` bulunmadiginda) `.sat` doner.
    - Bos girdi `{}` dahil eksik bilgide daima `.undet` doner. -/
def evalRevisionAuFondBoundary (inp : RevisionAuFondInput) : MeritsReviewBoundaryOutcome :=
  let v :=
    if inp.meritsDisagreementOnly == .yes then
      Verdict.mkViol "mohuk5718_revision_au_fond_yasagi_esas_gorus_ayriligi"
    else
      match inp.attempt with
      | some .meritsReexaminationRevisionAuFond =>
          Verdict.mkViol "mohuk5718_revision_au_fond_yasagi_esastan_inceleme"
      | some .foreignChoiceOfLawDisagreement =>
          Verdict.mkViol "mohuk5718_revision_au_fond_yasagi_uygulanan_hukuk_denetimi"
      | some .foreignFactFindingDisagreement =>
          Verdict.mkViol "mohuk5718_revision_au_fond_yasagi_delil_ve_olgu_denetimi"
      | some .statutoryM50M54M55Ground | none =>
          match inp.refusalGroundedOnStatutoryBar, inp.meritsDisagreementOnly with
          | .no, _ =>
              Verdict.mkViol "mohuk5718_revision_au_fond_kanuni_engel_dayanagi_yok"
          | .yes, .no =>
              Verdict.mkSat
          | _, _ =>
              Verdict.mkUndet (.missingFact "mohuk5718_revision_au_fond_ret_dayanagi_belirsiz")
  { premiseKind := mohukPremiseKind .revisionAuFondProhibition
    attempt := inp.attempt
    verdict := v }

/-! ### 5. Alt Sistem 3: Kesin Hukum ve Kesin Delil Etkisinin Geriye Yurumesi (`5718 MOHUK m. 59/1`) -/

/-- `5718 MOHUK m. 59/1` zamansal kesin hukum etkisi girdisi.
    `recognitionOrEnforcementGranted` varsayilan olarak `.unknown` degerindedir. -/
structure ResJudicataTemporalInput where
  /-- Yabanci mahkeme kararinin yabanci hukuka gore kesinlestigi tarih. -/
  foreignFinalizationDate         : SimpleDate
  /-- Turk mahkemesinin tanima veya tenfiz kararini verdigi tarih. -/
  turkishDecisionDate             : SimpleDate
  /-- Kesin hukum / kesin delil etkisinin sorgulandigi tarih. -/
  queryDate                       : SimpleDate
  /-- Tanima veya tenfiz isteminin kabul edilip edilmedigi. -/
  recognitionOrEnforcementGranted : TriBool := .unknown
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 59/1` uyarinca kesin hukum / kesin delil etkisi durumu. -/
inductive ResJudicataEffectStatus where
  /-- Yabanci ilamin kesin hukum ve kesin delil etkisi `since` (= `foreignFinalizationDate`)
      tarihinden itibaren yururluktedir ve `queryDate` tarihinde aktiftir. -/
  | effectiveRetroactively (since : SimpleDate)
  /-- `queryDate`, yabanci kararin kesinlesme tarihinden oncedir; kesin hukum henuz dogmamistir. -/
  | notYetEffectiveBeforeFinalization (finalizationDate : SimpleDate)
  /-- Tanima istemi (veya tanima sartlari) reddedildigi icin kesin hukum etkisi dogmamistir. -/
  | noEffectRecognitionDenied
  /-- Gecersiz takvim tarihi (`year = 0` dahil) veya kronoloji tutarsizligi
      (`turkishDecisionDate < foreignFinalizationDate`); hukum `.undet` doner. -/
  | invalidTemporalInput (code : String)
  /-- Tanima/tenfiz karari henuz belirsizdir (`.unknown`). -/
  | undeterminedStatus (code : String)
  deriving DecidableEq, Repr

/-- `5718 MOHUK m. 59/1` zamansal etki degerlendirme kaydi. -/
structure ResJudicataTemporalOutcome where
  status             : ResJudicataEffectStatus
  effectiveStartDate : Option SimpleDate
  verdict            : Verdict
  deriving DecidableEq

/-- `5718 MOHUK m. 59/1` degerlendiricisi:
    - Tum uc takvim tarihi (`isValidSimpleDate`, `1 ≤ d.year` dahil) ve kronoloji sirasi
      (`lexDateLe foreignFinalizationDate turkishDecisionDate`, 1970 oncesi dahil saf
      sozluksel karsilastirma) dogrulanir; gecersiz tarih veya ters kronoloji `.invalidTemporalInput`
      ve `.undet` doner.
    - Kabul edilen tanima/tenfizde kesin hukum etkisi Turk mahkemesi karar tarihinde degil,
      yabanci mahkeme kararinin kesinlestigi `foreignFinalizationDate` tarihinde baslar. -/
def evalResJudicataTemporalEffect (inp : ResJudicataTemporalInput) : ResJudicataTemporalOutcome :=
  if !isValidSimpleDate inp.foreignFinalizationDate then
    { status := .invalidTemporalInput "mohuk5718_m59_gecersiz_yabanci_kesinlesme_tarihi"
      effectiveStartDate := none
      verdict := Verdict.mkUndet (.missingFact "mohuk5718_m59_gecersiz_yabanci_kesinlesme_tarihi") }
  else if !isValidSimpleDate inp.turkishDecisionDate then
    { status := .invalidTemporalInput "mohuk5718_m59_gecersiz_turk_karar_tarihi"
      effectiveStartDate := none
      verdict := Verdict.mkUndet (.missingFact "mohuk5718_m59_gecersiz_turk_karar_tarihi") }
  else if !isValidSimpleDate inp.queryDate then
    { status := .invalidTemporalInput "mohuk5718_m59_gecersiz_sorgu_tarihi"
      effectiveStartDate := none
      verdict := Verdict.mkUndet (.missingFact "mohuk5718_m59_gecersiz_sorgu_tarihi") }
  else if !lexDateLe inp.foreignFinalizationDate inp.turkishDecisionDate then
    { status := .invalidTemporalInput "mohuk5718_m59_kronoloji_hatasi_turk_karari_kesinlesmeden_once"
      effectiveStartDate := none
      verdict := Verdict.mkUndet (.missingFact "mohuk5718_m59_kronoloji_hatasi_turk_karari_kesinlesmeden_once") }
  else
    match inp.recognitionOrEnforcementGranted with
    | .no =>
        { status := .noEffectRecognitionDenied
          effectiveStartDate := none
          verdict := Verdict.mkViol "mohuk5718_m59_tanima_tenfiz_reddedildi" }
    | .unknown =>
        { status := .undeterminedStatus "mohuk5718_m59_tanima_tenfiz_sonucu_belirsiz"
          effectiveStartDate := none
          verdict := Verdict.mkUndet (.missingFact "mohuk5718_m59_tanima_tenfiz_sonucu_belirsiz") }
    | .yes =>
        if lexDateLe inp.foreignFinalizationDate inp.queryDate then
          { status := .effectiveRetroactively inp.foreignFinalizationDate
            effectiveStartDate := some inp.foreignFinalizationDate
            verdict := Verdict.mkSat }
        else
          { status := .notYetEffectiveBeforeFinalization inp.foreignFinalizationDate
            effectiveStartDate := some inp.foreignFinalizationDate
            verdict := Verdict.mkViol "mohuk5718_m59_sorgu_tarihi_yabanci_kesinlesmeden_once" }

/-- Sorgu tarihinde kesin hukum ve kesin delil etkisi yururlukte midir? -/
def isResJudicataInEffectAt (inp : ResJudicataTemporalInput) : Bool :=
  match (evalResJudicataTemporalEffect inp).status with
  | .effectiveRetroactively _ => true
  | _                         => false

/-! ### 6. Butunlesik Dava Koprusu (`m. 50-59` + Ayri `m. 58` Tanima Degerlendirmesi + `Revision au Fond`) -/

/-- Uc alt sistemi tek olayda birlestiren butunlesik sonuc kaydi.
    Tenfiz isteminin reddedilmesi (`requestOutcome.verdict.status = .viol`), `m. 58`
    tanima elverisliligini (`recognitionOutcome`, `recognitionEligibleSeparately`) ve
    `m. 59/1` kesin hukum etkisini kendiliginden ortadan kaldirmaz. -/
structure FullForeignJudgmentCaseOutcome where
  /-- Basvurunun fiili istem turune (`tenfiz` veya `tanima`) gore sonucu. -/
  requestOutcome                : ForeignJudgmentEvalOutcome
  /-- Ayni yabanci kararin `5718 MOHUK m. 58` uyarinca bagimsiz tanima degerlendirmesi. -/
  recognitionOutcome            : ForeignJudgmentEvalOutcome
  /-- Kararin `5718 MOHUK m. 58` uyarinca taninmaya ayrica elverisli olup olmadigi. -/
  recognitionEligibleSeparately : Bool
  /-- `Revision au fond` yargi siniri denetimi sonucu. -/
  boundaryOutcome               : MeritsReviewBoundaryOutcome
  /-- `5718 MOHUK m. 59/1` zamansal kesin hukum etkisi: `recognitionOutcome` (`m. 58`)
      uzerinden degerlendirilir; yalniz karsiliklilik (`m. 54/1-a`), karar sonrasi tam ifa
      (`m. 55/2`) veya eda hukmu yoklugu (`m. 50/1`) nedeniyle reddedilen tenfiz istemi
      `m. 58` tanima ve `m. 59/1` kesin hukum yolunu kapatmaz. -/
  temporalOutcome               : ResJudicataTemporalOutcome
  deriving DecidableEq

/-- Tanima/tenfiz kosullarini, ayri `m. 58` tanima elverisliligini, `revision au fond`
    sinirini ve `m. 59/1` zamansal etkisini birlikte degerlendiren butunlesik fonksiyon.
    - `m. 58/1` & `m. 59/1` ayrimi: Yalniz tanimaya elverisli olmak (`recognitionEligibleSeparately = true`),
      mahkemece tanima tespiti yapilmadan otomatik olarak kesin hukum etkisi baslatmaz.
    - Asil istem (tenfiz veya tanima) `.sat` ile kabul edilirse mahkeme karari verildiginden
      `m. 59/1` etkisi `foreignFinalizationDate` tarihinden itibaren baslar.
    - Asil tenfiz istemi reddedildiginde (veya belirsiz kaldiginda), ayri bir Turk mahkemesi
      tanima tespiti (`separateRecognitionDeterminationGranted`, varsayilan `.unknown`)
      bilinmiyorsa `temporalOutcome` `.undet` kalir; mahkemece ayri tanima tespiti `.yes`
      verildiginde `m. 59/1` geriye yuruyen kesin hukum etkisi baslar. -/
def evalFullForeignJudgmentCase
    (r : MohukReading)
    (req : ForeignJudgmentRequestInput)
    (refusalAttempt : RevisionAuFondInput)
    (foreignFinalizationDate turkishDecisionDate queryDate : SimpleDate)
    (separateRecognitionDeterminationGranted : TriBool := .unknown) :
    FullForeignJudgmentCaseOutcome :=
  let reqRes := evalForeignJudgmentRequest r req
  let recogRes := evalForeignJudgmentRequest r { req with requestKind := .recognitionTanima }
  let recogEligible := recogRes.verdict.status == .sat
  let boundRes := evalRevisionAuFondBoundary refusalAttempt
  let recogGrantedTri : TriBool :=
    match reqRes.verdict.status with
    | .sat => .yes
    | .viol =>
        match reqRes.requestKind with
        | .recognitionTanima => .no
        | .enforcementTenfiz =>
            match recogRes.verdict.status with
            | .viol => .no
            | .sat | .undet | .conf => separateRecognitionDeterminationGranted
    | .undet | .conf =>
        match reqRes.requestKind with
        | .recognitionTanima => .unknown
        | .enforcementTenfiz =>
            match recogRes.verdict.status with
            | .viol => .no
            | .sat | .undet | .conf => separateRecognitionDeterminationGranted
  let tempRes := evalResJudicataTemporalEffect {
    foreignFinalizationDate := foreignFinalizationDate
    turkishDecisionDate := turkishDecisionDate
    queryDate := queryDate
    recognitionOrEnforcementGranted := recogGrantedTri
  }
  { requestOutcome := reqRes
    recognitionOutcome := recogRes
    recognitionEligibleSeparately := recogEligible
    boundaryOutcome := boundRes
    temporalOutcome := tempRes }

/-! ### 7. Evrensel Yardimci Lemmalar (`Verdict.and` Monotonlugu ve Catismasizlik) -/

private theorem verdict_and_status_viol_of_left (a b : Verdict)
    (ha : a.status = .viol) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status = .viol := by
  cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_status_viol_of_right (a b : Verdict)
    (ha : a.status ≠ .conf) (hb : b.status = .viol) :
    (Verdict.and a b).status = .viol := by
  cases ha' : a.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_not_sat_of_left_ne_sat (a b : Verdict)
    (ha : a.status ≠ .sat) : (Verdict.and a b).status ≠ .sat := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_not_sat_of_right_ne_sat (a b : Verdict)
    (hb : b.status ≠ .sat) : (Verdict.and a b).status ≠ .sat := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem verdict_and_sat_iff (a b : Verdict) :
    (Verdict.and a b).status = .sat ↔ a.status = .sat ∧ b.status = .sat := by
  cases ha : a.status <;> cases hb : b.status <;> simp [Verdict.and, statusAnd, ha, hb]

private theorem verdict_and_ne_conf {a b : Verdict}
    (ha : a.status ≠ .conf) (hb : b.status ≠ .conf) :
    (Verdict.and a b).status ≠ .conf := by
  cases ha' : a.status <;> cases hb' : b.status <;> simp_all [Verdict.and, statusAnd]

private theorem evalThresholdEligibility_ne_conf (inp : ThresholdEligibilityInput) :
    (evalThresholdEligibility inp).status ≠ .conf := by
  rcases inp with ⟨k, f⟩
  cases k <;> cases f <;>
    simp [evalThresholdEligibility, evalDecisionKindEligibility, evalForeignFinality,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

private theorem evalM50_1ExecutableOrder_ne_conf (rk : RequestKind) (ex : TriBool) :
    (evalM50_1ExecutableOrder rk ex).status ≠ .conf := by
  cases rk <;> cases ex <;>
    simp [evalM50_1ExecutableOrder, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalM54_1_aReciprocity_ne_conf
    (r : MohukReading) (rk : RequestKind) (ts : TriBool) (df : DeFactoReciprocityStatus) :
    (evalM54_1_aReciprocity r rk ts df).status ≠ .conf := by
  rcases r with ⟨u, s⟩
  cases rk <;> cases ts <;> cases df <;> cases s <;>
    simp [evalM54_1_aReciprocity, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalM54_1_bJurisdiction_ne_conf
    (ex orb obj : TriBool) :
    (evalM54_1_bJurisdiction ex orb obj).status ≠ .conf := by
  cases ex <;> cases orb <;> cases obj <;>
    simp [evalM54_1_bJurisdiction, evalM54_1_bExclusiveJurisdiction,
      evalM54_1_bExorbitantJurisdiction, Verdict.and, Verdict.mkSat, Verdict.mkViol,
      Verdict.mkUndet, statusAnd]

private theorem evalM54_1_cPublicOrder_ne_conf
    (r : MohukReading) (po : TriBool) (unr : Bool) :
    (evalM54_1_cPublicOrder r po unr).status ≠ .conf := by
  rcases r with ⟨u, s⟩
  cases po <;> cases unr <;> cases u <;>
    simp [evalM54_1_cPublicOrder, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalM54_1_chDefenseRights_ne_conf
    (defv obj : TriBool) :
    (evalM54_1_chDefenseRights defv obj).status ≠ .conf := by
  cases defv <;> cases obj <;>
    simp [evalM54_1_chDefenseRights, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalM55_2PostJudgmentDischarge_ne_conf
    (rk : RequestKind) (obj sat part : TriBool) :
    (evalM55_2PostJudgmentDischarge rk obj sat part).verdict.status ≠ .conf := by
  cases rk <;> cases obj <;> cases sat <;> cases part <;>
    simp [evalM55_2PostJudgmentDischarge, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem evalForeignJudgmentRequest_viol_of_any
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (h :
      (evalRequestThreshold inp.civilRegistryM27AOutcome inp.decisionKind
        inp.finalUnderForeignLaw).status = .viol ∨
      (evalM50_1ExecutableOrder (effectiveRequestKind inp) inp.containsExecutableOrder).status = .viol ∨
      (evalM54_1_aReciprocity r (effectiveRequestKind inp)
        inp.treatyOrStatutoryReciprocity inp.deFactoReciprocityStatus).status = .viol ∨
      (evalM54_1_bJurisdiction inp.inTurkishExclusiveJurisdiction
        inp.exorbitantJurisdiction inp.defendantObjectedExorbitantJurisdiction).status = .viol ∨
      (evalM54_1_cPublicOrder r inp.manifestlyContraryToPublicOrder
        inp.unreasonedForeignJudgment).status = .viol ∨
      (evalM54_1_chDefenseRights inp.defenseRightsViolatedUnderForeignLaw
        inp.defendantObjectedDefenseRights).status = .viol ∨
      (evalM55_2PostJudgmentDischarge (effectiveRequestKind inp) inp.defendantObjectedPostJudgmentDischarge
        inp.alreadySatisfiedOrImpeded inp.dischargeIsPartialOnly).verdict.status = .viol) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  unfold evalForeignJudgmentRequest
  have h1 : (evalRequestThreshold inp.civilRegistryM27AOutcome inp.decisionKind
      inp.finalUnderForeignLaw).status ≠ .conf := by
    unfold evalRequestThreshold
    split
    · apply verdict_and_ne_conf
      · simp [Verdict.mkUndet]
      · cases inp.finalUnderForeignLaw <;> simp [evalForeignFinality, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · exact evalThresholdEligibility_ne_conf _
  have h2 := evalM50_1ExecutableOrder_ne_conf (effectiveRequestKind inp) inp.containsExecutableOrder
  have h3 := evalM54_1_aReciprocity_ne_conf r (effectiveRequestKind inp)
    inp.treatyOrStatutoryReciprocity inp.deFactoReciprocityStatus
  have h4 := evalM54_1_bJurisdiction_ne_conf inp.inTurkishExclusiveJurisdiction
    inp.exorbitantJurisdiction inp.defendantObjectedExorbitantJurisdiction
  have h5 := evalM54_1_cPublicOrder_ne_conf r inp.manifestlyContraryToPublicOrder
    inp.unreasonedForeignJudgment
  have h6 := evalM54_1_chDefenseRights_ne_conf inp.defenseRightsViolatedUnderForeignLaw
    inp.defendantObjectedDefenseRights
  have h7 := evalM55_2PostJudgmentDischarge_ne_conf (effectiveRequestKind inp)
    inp.defendantObjectedPostJudgmentDischarge inp.alreadySatisfiedOrImpeded
    inp.dischargeIsPartialOnly
  have h67 := verdict_and_ne_conf h6 h7
  have h567 := verdict_and_ne_conf h5 h67
  have h4567 := verdict_and_ne_conf h4 h567
  have h34567 := verdict_and_ne_conf h3 h4567
  have h234567 := verdict_and_ne_conf h2 h34567
  have hcomb :
      (Verdict.and
        (evalRequestThreshold inp.civilRegistryM27AOutcome inp.decisionKind
          inp.finalUnderForeignLaw)
        (Verdict.and
          (evalM50_1ExecutableOrder (effectiveRequestKind inp) inp.containsExecutableOrder)
          (Verdict.and
            (evalM54_1_aReciprocity r (effectiveRequestKind inp)
              inp.treatyOrStatutoryReciprocity inp.deFactoReciprocityStatus)
            (Verdict.and
              (evalM54_1_bJurisdiction inp.inTurkishExclusiveJurisdiction
                inp.exorbitantJurisdiction inp.defendantObjectedExorbitantJurisdiction)
              (Verdict.and
                (evalM54_1_cPublicOrder r inp.manifestlyContraryToPublicOrder
                  inp.unreasonedForeignJudgment)
                (Verdict.and
                  (evalM54_1_chDefenseRights inp.defenseRightsViolatedUnderForeignLaw
                    inp.defendantObjectedDefenseRights)
                  (evalM55_2PostJudgmentDischarge (effectiveRequestKind inp)
                    inp.defendantObjectedPostJudgmentDischarge inp.alreadySatisfiedOrImpeded
                    inp.dischargeIsPartialOnly).verdict)))))).status = .viol := by
    rcases h with hv1 | hv2 | hv3 | hv4 | hv5 | hv6 | hv7
    · exact verdict_and_status_viol_of_left _ _ hv1 h234567
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_left _ _ hv2 h34567)
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_right _ _ h2
          (verdict_and_status_viol_of_left _ _ hv3 h4567))
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_right _ _ h2
          (verdict_and_status_viol_of_right _ _ h3
            (verdict_and_status_viol_of_left _ _ hv4 h567)))
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_right _ _ h2
          (verdict_and_status_viol_of_right _ _ h3
            (verdict_and_status_viol_of_right _ _ h4
              (verdict_and_status_viol_of_left _ _ hv5 h67))))
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_right _ _ h2
          (verdict_and_status_viol_of_right _ _ h3
            (verdict_and_status_viol_of_right _ _ h4
              (verdict_and_status_viol_of_right _ _ h5
                (verdict_and_status_viol_of_left _ _ hv6 h7)))))
    · exact verdict_and_status_viol_of_right _ _ h1
        (verdict_and_status_viol_of_right _ _ h2
          (verdict_and_status_viol_of_right _ _ h3
            (verdict_and_status_viol_of_right _ _ h4
              (verdict_and_status_viol_of_right _ _ h5
                (verdict_and_status_viol_of_right _ _ h6 hv7)))))
  simp [hcomb]

/-! ### 8. Grup A: Okuma Uzayi, Baglayici IBBGK 2012/1 Ayrimi ve Saf Sozluksel Tarih Teoremleri -/

/-- Tum okuma listesi tam olarak 4 okuma icerir. -/
theorem allMohukReadings_length : allMohukReadings.length = 4 := by
  decide

/-- Her `MohukReading` kaydi `allMohukReadings` listesinde yer alir. -/
theorem allMohukReadings_complete (r : MohukReading) : r ∈ allMohukReadings := by
  rcases r with ⟨u, d⟩
  cases u <;> cases d <;> decide

/-- Baglayici Yargitay IBBGK 2012/1 (`2797 m. 45/5`) kapsaminda kabul edilebilir pozitif
    hukuk okumalari tam olarak 2 tanedir; karsi-olgusal duyarlilik okumalari ayri tutulur. -/
theorem admissibleMohukReadings_length :
    admissibleMohukReadings.length = 2 ∧
    counterfactualMohukReadings.length = 2 ∧
    isAdmissibleMohukReading r_orthodox = true ∧
    isAdmissibleMohukReading r_admissibleStrictProof = true ∧
    isAdmissibleMohukReading r_strict = false := by
  decide

/-- Baglayici Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1 (`2797 m. 45/5`):
    Kabul edilebilir her pozitif hukuk okumasinda (`isAdmissibleMohukReading r = true`),
    baska bir kamu duzeni engeli yoksa gerekcesiz yabanci karar tek basina kamu duzenine
    aykirilik olusturmaz (`Verdict.mkSat`). -/
theorem mohuk_ibk2012_binding_admissible_readings_unreasoned_not_per_se_public_order_viol
    (r : MohukReading) (hadm : isAdmissibleMohukReading r = true) :
    evalM54_1_cPublicOrder r .no true = Verdict.mkSat := by
  rcases r with ⟨u, s⟩
  cases u
  · rfl
  · simp [isAdmissibleMohukReading] at hadm

/-- `Revision au fond` yasaginin oncul kokeni `PremiseKind.institutional` olarak etiketlidir. -/
theorem mohuk_revision_au_fond_premise_is_institutional :
    mohukPremiseKind .revisionAuFondProhibition = .institutional := rfl

/-- `isValidSimpleDate` yil 0 (`d.year = 0`) olan hicbir tarihi kabul etmez (`⟨0, 1, 1⟩` dahil). -/
theorem isValidSimpleDate_rejects_year_zero (m d : Nat) :
    isValidSimpleDate ⟨0, m, d⟩ = false := by
  simp [isValidSimpleDate]

/-- `lexDateLe` yansimalidir (`d ≤ d`). -/
theorem lexDateLe_refl (d : SimpleDate) : lexDateLe d d = true := by
  rcases d with ⟨y, m, d⟩
  simp [lexDateLe]

/-- Kesin kucukluk (`lexDateLt`) genis kucuklugu (`lexDateLe`) gerektirir. -/
theorem lexDateLe_of_lexDateLt {a b : SimpleDate} (h : lexDateLt a b = true) :
    lexDateLe a b = true := by
  rcases a with ⟨y1, m1, d1⟩
  rcases b with ⟨y2, m2, d2⟩
  simp only [lexDateLt, lexDateLe, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h ⊢
  omega

/-- `lexDateLe` geciskendir (`a ≤ b ∧ b ≤ c → a ≤ c`). -/
theorem lexDateLe_trans {a b c : SimpleDate}
    (h1 : lexDateLe a b = true) (h2 : lexDateLe b c = true) :
    lexDateLe a c = true := by
  rcases a with ⟨y1, m1, d1⟩
  rcases b with ⟨y2, m2, d2⟩
  rcases c with ⟨y3, m3, d3⟩
  simp only [lexDateLe, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

/-- Kesin kucukluk (`lexDateLt a b = true`) iki tarihin farkli olmasini gerektirir (`a ≠ b`). -/
theorem lexDateLt_ne {a b : SimpleDate} (h : lexDateLt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rcases a with ⟨y, m, d⟩
  simp [lexDateLt] at h

/-- `b < a` iken `lexDateLe a b = false` olur. -/
theorem lexDateLe_false_of_lexDateLt {a b : SimpleDate} (h : lexDateLt b a = true) :
    lexDateLe a b = false := by
  rcases a with ⟨y1, m1, d1⟩
  rcases b with ⟨y2, m2, d2⟩
  simp only [lexDateLt, lexDateLe, Bool.or_eq_true, Bool.and_eq_true,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne] at h ⊢
  omega

/-! ### 9. Grup B: Alt Sistem 1, Esik Uygunluk, Kesinlesme, Eda Hukmu (`m. 50/1`) ve `5490 m. 27/A-3` -/

/-- `5718 MOHUK m. 50/1`: Yabanci hukuka gore kesinlesmis hukuk davasi ilami esik denetimini gecer. -/
theorem mohuk_m50_civil_judgment_final_eligible :
    (evalThresholdEligibility {
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes
    }).status = .sat := by
  decide

/-- `5718 MOHUK m. 50/2`: Yabanci ceza ilaminin kisisel haklara iliskin kesinlesmis hukmu
    esik denetimini gecer. -/
theorem mohuk_m50_2_criminal_personal_rights_part_eligible :
    (evalThresholdEligibility {
      decisionKind := .criminalJudgmentPersonalRightsPart,
      finalUnderForeignLaw := .yes
    }).status = .sat := by
  decide

/-- `5718 MOHUK m. 55/1` & `m. 58/2`: Kesinlesmis ihtilafsiz kaza (cekismesiz yargi) karari
    esik denetimini gecer. -/
theorem mohuk_m50_non_contentious_judicial_decision_eligible :
    (evalThresholdEligibility {
      decisionKind := .nonContentiousJudicialDecision,
      finalUnderForeignLaw := .yes
    }).status = .sat := by
  decide

/-- `5718 MOHUK m. 50`: Yabanci ceza ilaminin yalniz cezai yaptirim kismi, yabanci hukukta
    kesinlesmis olsa dahi her durumda `.viol` ile reddedilir. -/
theorem mohuk_m50_criminal_penal_part_barred (fin : TriBool) :
    (evalThresholdEligibility {
      decisionKind := .criminalJudgmentPenalPart,
      finalUnderForeignLaw := fin
    }).status = .viol := by
  cases fin <;> decide

/-- `5718 MOHUK m. 50`: Yargi organinca verilmemis yabanci idari karar (5490 m. 27/A gibi
    ozel kanunlar disinda) MOHUK m. 50 kapsaminda her durumda `.viol` doner. -/
theorem mohuk_m50_foreign_administrative_decision_barred (fin : TriBool) :
    (evalThresholdEligibility {
      decisionKind := .foreignAdministrativeDecisionNotJudicial,
      finalUnderForeignLaw := fin
    }).status = .viol := by
  cases fin <;> decide

/-- `5718 MOHUK m. 50/1`: Yabanci hukukta kesinlesmemis karar (`.no`), karar turu ne olursa
    olsun esik denetiminde `.viol` doner. -/
theorem mohuk_m50_1_non_final_foreign_judgment_barred (k : ForeignDecisionKind) :
    (evalThresholdEligibility {
      decisionKind := k,
      finalUnderForeignLaw := .no
    }).status = .viol := by
  cases k <;> decide

/-- `5718 MOHUK m. 50/1`: Uygun karar turunde kesinlesme durumu `.unknown` iken sonuc
    `.undet` (olgu eksikligi) olur, asla `.sat` veya `.viol` olmaz. -/
theorem mohuk_m50_1_unknown_finality_is_missing_fact
    (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true) :
    (evalThresholdEligibility {
      decisionKind := k,
      finalUnderForeignLaw := .unknown
    }).status = .undet ∧
    (evalThresholdEligibility {
      decisionKind := k,
      finalUnderForeignLaw := .unknown
    }).uncertain = [.missingFact "mohuk5718_m50_1_yabanci_kesinlesme_olgu_eksik"] := by
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;> decide

/-- Evrensel: Yabanci ceza ilaminin cezai yaptirim kismi tum okumalarda ve tum ek olgularda
    tanima/tenfiz istemini `.viol` ve `.refusedStatutoryBar` ile kapatir. -/
theorem mohuk_m50_criminal_penal_part_bars_full_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hk : inp.decisionKind = .criminalJudgmentPenalPart) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  left
  have hne : (ForeignDecisionKind.criminalJudgmentPenalPart ==
      ForeignDecisionKind.foreignAdministrativeDecisionNotJudicial) = false := rfl
  simp only [evalRequestThreshold, hk, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact mohuk_m50_criminal_penal_part_barred inp.finalUnderForeignLaw

/-- Evrensel: Yargi karari niteliginde olmayan yabanci idari karar, m. 27/A-3 tescil reddi
    disinda, tum okumalarda MOHUK m. 50 altinda `.viol` ve `.refusedStatutoryBar` ile
    reddedilir (tescil reddinde sonuc tartismalidir). -/
theorem mohuk_m50_administrative_decision_bars_full_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hk : inp.decisionKind = .foreignAdministrativeDecisionNotJudicial)
    (hReg : inp.civilRegistryM27AOutcome ≠ .refusedRegistrationM27A_3) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  left
  have hne : (inp.civilRegistryM27AOutcome == .refusedRegistrationM27A_3) = false :=
    beq_false_of_ne hReg
  simp only [evalRequestThreshold, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk]
  exact mohuk_m50_foreign_administrative_decision_barred inp.finalUnderForeignLaw

/-- Evrensel: Yabanci hukukta kesinlesmemis karar (`finalUnderForeignLaw = .no`) tum okumalarda
    ve hem tanima hem tenfizde `.viol` ve `.refusedStatutoryBar` uretir. -/
theorem mohuk_m50_1_non_final_bars_full_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hf : inp.finalUnderForeignLaw = .no) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  left
  unfold evalRequestThreshold
  split
  · rw [hf]
    decide
  · rw [hf]
    exact mohuk_m50_1_non_final_foreign_judgment_barred inp.decisionKind

/-- Evrensel (`5718 MOHUK m. 50/1`): Eda hukmu icermeyen (yalniz tespit veya insai)
    yabanci karar (`containsExecutableOrder = .no`) tenfize konu edilemez; tum okumalarda
    `.viol` ve `.refusedStatutoryBar` doner. -/
theorem mohuk_m50_1_no_executable_order_bars_enforcement
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.requestKind = .enforcementTenfiz)
    (hnadm : inp.forTurkishAdministrativeActionM58_3 = false)
    (hno : inp.containsExecutableOrder = .no) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; left
  simp [effectiveRequestKind, he, hnadm, hno, evalM50_1ExecutableOrder, Verdict.mkViol]

/-- Evrensel (`5718 MOHUK m. 50/1`): Tenfiz isteminde `containsExecutableOrder = .unknown`
    iken (idari islem amaci disinda) sonuc hicbir okumada `.sat` olamaz. -/
theorem mohuk_m50_1_unknown_executable_order_never_sat_enforcement
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.requestKind = .enforcementTenfiz)
    (hnadm : inp.forTurkishAdministrativeActionM58_3 = false)
    (hu : inp.containsExecutableOrder = .unknown) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  simp [effectiveRequestKind, he, hnadm, hu, evalM50_1ExecutableOrder, Verdict.mkUndet]

/-- Evrensel degismezlik (`5718 MOHUK m. 58`): Tanima isteminde eda hukmu (`containsExecutableOrder`)
    aranmaz; `.yes`, `.no` veya `.unknown` olmasi sonucu hic degistirmez. -/
theorem mohuk_m58_executable_order_irrelevant_to_recognition
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hrec : inp.requestKind = .recognitionTanima)
    (e1 e2 : TriBool) :
    evalForeignJudgmentRequest r { inp with containsExecutableOrder := e1 } =
    evalForeignJudgmentRequest r { inp with containsExecutableOrder := e2 } := by
  simp [evalForeignJudgmentRequest, effectiveRequestKind, evalProceduralProfile, hrec,
    evalM50_1ExecutableOrder]

/-- `5718 MOHUK m. 58`: Yalniz tespit veya insai nitelikteki yabanci karar (`containsExecutableOrder = .no`)
    tenfize konu edilemese de diger sartlar tamamsa tum okumalarda taninir (`.sat`, `.grantedFullRecognition`). -/
theorem mohuk_m58_declaratory_or_constitutive_judgment_recognizable
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true) :
    let res := evalForeignJudgmentRequest r {
      requestKind := .recognitionTanima,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .no,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    res.verdict.status = .sat ∧ res.disposition = .grantedFullRecognition := by
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;>
    cases u <;> cases s <;> decide

/-- `5490 m. 27/A-3`: Nufus mudurlugunce idari tescil istemi reddedilen (`refusedRegistrationM27A_3`)
    ve `5718 MOHUK m. 50` kapsaminda elverisli olan yabanci yargi karari icin tarafin
    `MOHUK m. 58` uyarinca yargisal tanima yolu acik kalir ve bu ret `evalForeignJudgmentRequest`
    sonucunu hic degistirmez. -/
theorem mohuk_5490_m27_a_3_refusal_retains_m58_judicial_recognition
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hk : inp.decisionKind.isEligibleUnderM50 = true) :
    evalCivilRegistryM27A3Recourse inp.decisionKind .refusedRegistrationM27A_3 =
      .recourseToMohukM58JudicialRecognitionRetained ∧
    evalForeignJudgmentRequest r { inp with civilRegistryM27AOutcome := .refusedRegistrationM27A_3 } =
    evalForeignJudgmentRequest r { inp with civilRegistryM27AOutcome := .notApplicableOrNotApplied } := by
  constructor
  · simp [evalCivilRegistryM27A3Recourse, hk]
  · have hne : (inp.decisionKind == .foreignAdministrativeDecisionNotJudicial) = false := by
      cases h : inp.decisionKind <;> rw [h] at hk <;> first | rfl | exact absurd hk (by decide)
    have hT : evalRequestThreshold .refusedRegistrationM27A_3 inp.decisionKind inp.finalUnderForeignLaw =
        evalRequestThreshold .notApplicableOrNotApplied inp.decisionKind inp.finalUnderForeignLaw := by
      simp only [evalRequestThreshold, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold evalForeignJudgmentRequest
    dsimp only
    rw [hT]
    rfl

/-- 5490 m. 27/A-3 regresyonu: tescili reddedilen idari karar kesin ret yerine `.undet` uretir. -/
theorem mohuk_5490_m27_a_3_refused_administrative_decision_disputed (fin : TriBool)
    (hfin : fin ≠ .no) :
    evalCivilRegistryM27A3Recourse .foreignAdministrativeDecisionNotJudicial .refusedRegistrationM27A_3 =
      .disputedM27A3RefusedAdministrativeDecision ∧
    (evalRequestThreshold .refusedRegistrationM27A_3 .foreignAdministrativeDecisionNotJudicial
      fin).status = .undet := by
  cases fin
  · exact ⟨rfl, by decide⟩
  · exact absurd rfl hfin
  · exact ⟨rfl, by decide⟩

/-! ### 10. Grup C: Alt Sistem 2, `m. 54/1-a` Karsiliklilik Hiyerarsisi ve `m. 58/1` c. 2 Tanima Istisnasi -/

/-- `5718 MOHUK m. 58/1` c. 2: Tanimada karsiliklilik sarti uygulanmaz; anlasma/kanun ve
    fiili uygulama durumlari ne olursa olsun `evalM54_1_aReciprocity` daima `Verdict.mkSat` doner. -/
theorem mohuk_m58_1_reciprocity_waived_for_recognition
    (r : MohukReading) (ts : TriBool) (df : DeFactoReciprocityStatus) :
    evalM54_1_aReciprocity r .recognitionTanima ts df = Verdict.mkSat := rfl

/-- `5718 MOHUK m. 54/1-a` karsiliklilik hiyerarsisi: Anlasma veya kanun hukmu ile
    karsiliklilik sabit oldugunda (`treatyOrStatutoryReciprocity = .yes`), sinirda veya
    olumsuz fiili uygulama verisinden bagimsiz olarak tum okumalarda `Verdict.mkSat` doner. -/
theorem mohuk_m54_1_a_treaty_or_statutory_reciprocity_overrides_defacto
    (r : MohukReading) (rk : RequestKind) (df : DeFactoReciprocityStatus) :
    evalM54_1_aReciprocity r rk .yes df = Verdict.mkSat := by
  cases rk <;> rfl

/-- `5718 MOHUK m. 58/1` c. 2 kural uygulanabilirligi: tenfizde `.applicable`,
    tanimada istisna ile yenilmis (`.defeatedByException`) durumdadir. -/
theorem mohuk_m58_reciprocity_rule_defeated_by_exception :
    reciprocityRuleApplicability .enforcementTenfiz = .applicable ∧
    reciprocityRuleApplicability .recognitionTanima =
      .defeatedByException "mohuk5718_m58_1_c2_tanimada_karsiliklilik_aranmaz" := by
  decide

/-- Evrensel degismezlik: Tanima isteminde (`requestKind = .recognitionTanima`) anlasma/kanun
    ve fiili karsiliklilik alanlari sonucu hic degistirmez. -/
theorem mohuk_m58_1_reciprocity_irrelevant_to_recognition_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hrec : inp.requestKind = .recognitionTanima)
    (ts1 ts2 : TriBool) (df1 df2 : DeFactoReciprocityStatus) :
    evalForeignJudgmentRequest r
      { inp with
        treatyOrStatutoryReciprocity := ts1,
        deFactoReciprocityStatus := df1 } =
    evalForeignJudgmentRequest r
      { inp with
        treatyOrStatutoryReciprocity := ts2,
        deFactoReciprocityStatus := df2 } := by
  simp [evalForeignJudgmentRequest, effectiveRequestKind, evalProceduralProfile, hrec,
    evalM54_1_aReciprocity]

/-- `5718 MOHUK m. 58/1` c. 2 (pozitif ikiz, NC50): Diger tum kanuni sartlar tamamsa,
    karsilikliligin hic bulunmamasi (`treatyOrStatutoryReciprocity = .no`,
    `deFactoReciprocityStatus = .absent`) tanimayi asla engellemez; sonuc tum okumalarda
    `.sat` ve `.grantedFullRecognition` olur. -/
theorem mohuk_m58_1_no_reciprocity_never_bars_recognition
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true) :
    let res := evalForeignJudgmentRequest r {
      requestKind := .recognitionTanima,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    res.verdict.status = .sat ∧ res.disposition = .grantedFullRecognition := by
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;>
    cases u <;> cases s <;> decide

/-- `5718 MOHUK m. 58/1` c. 2: Karsilikliligin belirsiz olmasi (`.unknown`) dahi diger
    sartlar tamamsa tanimayi `.undet` veya `.viol` yapmaz; tum okumalarda `.sat` olur. -/
theorem mohuk_m58_1_unknown_reciprocity_never_bars_recognition
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true) :
    let res := evalForeignJudgmentRequest r {
      requestKind := .recognitionTanima,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .unknown,
      deFactoReciprocityStatus := .unknown,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    res.verdict.status = .sat ∧ res.disposition = .grantedFullRecognition := by
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;>
    cases u <;> cases s <;> decide

/-- Evrensel (`5718 MOHUK m. 54/1-a`): Tenfiz isteminde ne anlasma/kanun (`.no`) ne de
    fiili uygulama (`.absent`) bulunmadiginda tum okumalarda `.viol` ve `.refusedStatutoryBar`
    uretilir. -/
theorem mohuk_m54_1_a_no_reciprocity_bars_enforcement
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.requestKind = .enforcementTenfiz)
    (hnadm : inp.forTurkishAdministrativeActionM58_3 = false)
    (hnoTs : inp.treatyOrStatutoryReciprocity = .no)
    (hnoDf : inp.deFactoReciprocityStatus = .absent) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; left
  simp [effectiveRequestKind, he, hnadm, hnoTs, hnoDf, evalM54_1_aReciprocity, Verdict.mkViol]

/-- Evrensel (`5718 MOHUK m. 54/1-a`): Tenfiz isteminde (idari islem amaci disinda)
    hem anlasma/kanun hem fiili karsiliklilik `.unknown` iken sonuc hicbir okumada `.sat` olamaz. -/
theorem mohuk_m54_1_a_unknown_reciprocity_never_sat_enforcement
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.requestKind = .enforcementTenfiz)
    (hnadm : inp.forTurkishAdministrativeActionM58_3 = false)
    (huTs : inp.treatyOrStatutoryReciprocity = .unknown)
    (huDf : inp.deFactoReciprocityStatus = .unknown) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  simp [effectiveRequestKind, he, hnadm, huTs, huDf, evalM54_1_aReciprocity, Verdict.mkUndet]

/-! ### 11. Grup D: Alt Sistem 2, `m. 54/1-b` Munhasir Yetki (Resen) ve Asiri Yetki (Itiraza Bagli) -/

/-- Evrensel (`5718 MOHUK m. 54/1-b` 1. dal): Turk mahkemelerinin munhasir yetkisine giren
    konudaki yabanci karar, davali hicbir itiraz ileri surmemis olsa dahi tum okumalarda
    resen `.viol` ve `.refusedStatutoryBar` ile reddedilir. -/
theorem mohuk_m54_1_b_exclusive_jurisdiction_bars_ex_officio
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hex : inp.inTurkishExclusiveJurisdiction = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; right; left
  unfold evalM54_1_bJurisdiction
  rw [hex]
  cases inp.exorbitantJurisdiction <;> cases inp.defendantObjectedExorbitantJurisdiction <;>
    simp [evalM54_1_bExclusiveJurisdiction, evalM54_1_bExorbitantJurisdiction,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- Evrensel (`5718 MOHUK m. 54/1-b` 1. dal): Munhasir yetki olgusu `.unknown` iken
    sonuc hicbir okumada `.sat` olamaz. -/
theorem mohuk_m54_1_b_unknown_exclusive_jurisdiction_never_sat
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hu : inp.inTurkishExclusiveJurisdiction = .unknown) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  unfold evalM54_1_bJurisdiction
  apply verdict_and_not_sat_of_left_ne_sat
  simp [hu, evalM54_1_bExclusiveJurisdiction, Verdict.mkUndet]

/-- `5718 MOHUK m. 54/1-b` (2. dal): Davalinin itirazi olmadigi biliniyorken (`.no`),
    asiri yetki `.yes` veya `.unknown` olsa dahi `evalM54_1_bExorbitantJurisdiction`
    daima `Verdict.mkSat` doner. -/
theorem mohuk_m54_1_b_exorbitant_without_objection_never_bars (exorb : TriBool) :
    evalM54_1_bExorbitantJurisdiction exorb .no = Verdict.mkSat := by
  cases exorb <;> rfl

/-- Guvenli varsayilan (`5718 MOHUK m. 54/1-b` 2. dal): Asiri yetki `.yes` iken davalinin
    itiraz edip etmedigi belirtilmezse (`.unknown`), itiraz yoklugu sessizce varsayilmaz;
    sonuc `.undet` (olgu eksikligi) doner ve butun istem asla `.sat` olamaz. -/
theorem mohuk_m54_1_b_exorbitant_yes_unknown_objection_is_undet
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.exorbitantJurisdiction = .yes)
    (hunk : inp.defendantObjectedExorbitantJurisdiction = .unknown) :
    (evalM54_1_bExorbitantJurisdiction .yes .unknown).status = .undet ∧
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  constructor
  · decide
  · unfold evalForeignJudgmentRequest
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_left_ne_sat
    unfold evalM54_1_bJurisdiction
    apply verdict_and_not_sat_of_right_ne_sat
    simp [he, hunk, evalM54_1_bExorbitantJurisdiction, Verdict.mkUndet]

/-- Evrensel degismezlik (`5718 MOHUK m. 54/1-b` 2. dal): Davalinin asiri yetki itirazi
    bulunmadigi biliniyorken (`defendantObjectedExorbitantJurisdiction = .no`), yabanci
    mahkemenin asiri yetki kullanip kullanmamasi sonucu hic degistirmez. -/
theorem mohuk_m54_1_b_exorbitant_without_objection_irrelevant_to_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hnoObj : inp.defendantObjectedExorbitantJurisdiction = .no)
    (e1 e2 : TriBool) :
    evalForeignJudgmentRequest r { inp with exorbitantJurisdiction := e1 } =
    evalForeignJudgmentRequest r { inp with exorbitantJurisdiction := e2 } := by
  simp [evalForeignJudgmentRequest, effectiveRequestKind, evalProceduralProfile,
    evalM54_1_bJurisdiction, hnoObj, mohuk_m54_1_b_exorbitant_without_objection_never_bars]

/-- Evrensel (`5718 MOHUK m. 54/1-b` 2. dal): Davali itiraz ettiginde (`.yes`) ve yabanci
    mahkeme gercek baglanti olmadan asiri yetki kullandiginda (`.yes`), istem tum okumalarda
    `.viol` ve `.refusedStatutoryBar` ile reddedilir. -/
theorem mohuk_m54_1_b_exorbitant_with_objection_bars_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.exorbitantJurisdiction = .yes)
    (hobj : inp.defendantObjectedExorbitantJurisdiction = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; right; left
  unfold evalM54_1_bJurisdiction
  rw [he, hobj]
  cases inp.inTurkishExclusiveJurisdiction <;>
    simp [evalM54_1_bExclusiveJurisdiction, evalM54_1_bExorbitantJurisdiction,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]

/-- `5718 MOHUK m. 54/1-b` (2. dal): Davali itiraz etse dahi yabanci mahkemenin gercek
    baglantisi varsa (`exorbitantJurisdiction = .no`) itiraz reddedilir (`.sat`). -/
theorem mohuk_m54_1_b_exorbitant_with_objection_real_connection_passes :
    evalM54_1_bExorbitantJurisdiction .no .yes = Verdict.mkSat := rfl

/-- Evrensel (`5718 MOHUK m. 54/1-b` 2. dal): Davali asiri yetki itirazi ileri surdugunde
    gercek baglanti olgusu `.unknown` ise sonuc asla `.sat` olamaz. -/
theorem mohuk_m54_1_b_exorbitant_with_objection_unknown_never_sat
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hu : inp.exorbitantJurisdiction = .unknown)
    (hobj : inp.defendantObjectedExorbitantJurisdiction = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  unfold evalM54_1_bJurisdiction
  apply verdict_and_not_sat_of_right_ne_sat
  simp [hu, hobj, evalM54_1_bExorbitantJurisdiction, Verdict.mkUndet]

/-! ### 12. Grup E: Kamu Duzeni, Savunma Hakki, `m. 55/1-2`, `m. 58/3` ve `Revision au Fond` -/

/-- Evrensel (`5718 MOHUK m. 54/1-c`): Turk kamu duzenine acikca aykiri karar (`.yes`)
    tum okumalarda ve itiraz olmasa dahi resen `.viol` ve `.refusedStatutoryBar` uretir. -/
theorem mohuk_m54_1_c_manifest_public_order_violation_bars_all_readings
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hpo : inp.manifestlyContraryToPublicOrder = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; right; right; left
  simp [hpo, evalM54_1_cPublicOrder, Verdict.mkViol]

/-- Evrensel (`5718 MOHUK m. 54/1-c` acik doku): Kamu duzeni olcutu `.unknown` iken
    sonuc tum okumalarda `OpenTextureReason` ile `.undet` olarak korunur; `.viol` veya
    `.sat` degerine zorlanmaz. -/
theorem mohuk_m54_1_c_unknown_public_order_is_open_texture
    (r : MohukReading) (unr : Bool) :
    (evalM54_1_cPublicOrder r .unknown unr).status = .undet ∧
    (evalM54_1_cPublicOrder r .unknown unr).uncertain =
      [.openTexture (.custom "mohuk5718_m54_1_c_kamu_duzeni_acik_doku")] := by
  simp [evalM54_1_cPublicOrder, Verdict.mkUndet]

/-- Evrensel (`5718 MOHUK m. 54/1-c`): Kamu duzeni `.unknown` iken butun istem hicbir
    okumada `.sat` olamaz. -/
theorem mohuk_m54_1_c_unknown_public_order_never_sat
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hpo : inp.manifestlyContraryToPublicOrder = .unknown) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  simp [hpo, evalM54_1_cPublicOrder, Verdict.mkUndet]

/-- `5718 MOHUK m. 54/1-ch`: Kendisine karsi istemde bulunulan kisinin Turk mahkemesine
    savunma hakki itirazinda bulunmadigi biliniyorken (`.no`), `evalM54_1_chDefenseRights`
    daima `Verdict.mkSat` doner. -/
theorem mohuk_m54_1_ch_defense_violation_without_objection_does_not_bar (viol : TriBool) :
    evalM54_1_chDefenseRights viol .no = Verdict.mkSat := by
  cases viol <;> rfl

/-- Guvenli varsayilan (`5718 MOHUK m. 54/1-ch`): Savunma hakki ihlali `.yes` iken davalinin
    itiraz edip etmedigi belirtilmezse (`.unknown`), itiraz yoklugu sessizce varsayilmaz;
    sonuc `.undet` doner ve butun istem asla `.sat` olamaz. -/
theorem mohuk_m54_1_ch_defense_violation_unknown_objection_is_undet
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hviol : inp.defenseRightsViolatedUnderForeignLaw = .yes)
    (hunk : inp.defendantObjectedDefenseRights = .unknown) :
    (evalM54_1_chDefenseRights .yes .unknown).status = .undet ∧
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  constructor
  · decide
  · unfold evalForeignJudgmentRequest
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_right_ne_sat
    apply verdict_and_not_sat_of_left_ne_sat
    simp [hviol, hunk, evalM54_1_chDefenseRights, Verdict.mkUndet]

/-- Evrensel degismezlik (`5718 MOHUK m. 54/1-ch`): Savunma hakki itirazi bulunmadigi
    biliniyorken (`defendantObjectedDefenseRights = .no`), `defenseRightsViolatedUnderForeignLaw`
    alani sonucu hic degistirmez. -/
theorem mohuk_m54_1_ch_defense_violation_without_objection_irrelevant_to_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hnoObj : inp.defendantObjectedDefenseRights = .no)
    (d1 d2 : TriBool) :
    evalForeignJudgmentRequest r { inp with defenseRightsViolatedUnderForeignLaw := d1 } =
    evalForeignJudgmentRequest r { inp with defenseRightsViolatedUnderForeignLaw := d2 } := by
  simp [evalForeignJudgmentRequest, effectiveRequestKind, evalProceduralProfile, hnoObj,
    mohuk_m54_1_ch_defense_violation_without_objection_does_not_bar]

/-- Evrensel (`5718 MOHUK m. 54/1-ch`): Davali savunma hakki ihlaline dayanarak itiraz
    ettiginde (`.yes`) ve yabanci hukuka aykiri cagirma/temsil/giyap gerceklesmisse (`.yes`),
    istem tum okumalarda `.viol` ve `.refusedStatutoryBar` ile reddedilir. -/
theorem mohuk_m54_1_ch_defense_violation_with_objection_bars_request
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hviol : inp.defenseRightsViolatedUnderForeignLaw = .yes)
    (hobj : inp.defendantObjectedDefenseRights = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; right; right; right; left
  simp [hviol, hobj, evalM54_1_chDefenseRights, Verdict.mkViol]

/-- Evrensel (`5718 MOHUK m. 54/1-ch`): Davali savunma hakki itirazi ileri surdugunde
    olgu `.unknown` ise istem hicbir okumada `.sat` olamaz. -/
theorem mohuk_m54_1_ch_defense_unknown_with_objection_never_sat
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hu : inp.defenseRightsViolatedUnderForeignLaw = .unknown)
    (hobj : inp.defendantObjectedDefenseRights = .yes) :
    (evalForeignJudgmentRequest r inp).verdict.status ≠ .sat := by
  unfold evalForeignJudgmentRequest
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_right_ne_sat
  apply verdict_and_not_sat_of_left_ne_sat
  simp [hu, hobj, evalM54_1_chDefenseRights, Verdict.mkUndet]

/-- `5718 MOHUK m. 55/1` c. 3-4: Hasimsiz ihtilafsiz kaza kararlarinda karsi tarafa teblig
    aranmaz (`counterpartyServiceRequired = false`); tum istemler `m. 55/1` c. 4 geregi
    basit yargilama usulune tabidir. -/
theorem mohuk_m55_1_uncontested_non_contentious_waives_service
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hnc : inp.decisionKind = .nonContentiousJudicialDecision)
    (hun : inp.isUncontestedNonContentious = true) :
    (evalForeignJudgmentRequest r inp).proceduralProfile.trialProcedure =
      .simpleProcedureBasitYargilamaM55_1 ∧
    (evalForeignJudgmentRequest r inp).proceduralProfile.counterpartyServiceRequired = false := by
  simp [evalForeignJudgmentRequest, evalProceduralProfile, hnc, hun]

/-- `5718 MOHUK m. 58/3`: Yabanci mahkeme ilamina dayanilarak Turkiye'de idari bir islemin
    yapilmasi (`forTurkishAdministrativeActionM58_3 = true`) tanima usulune ve basit
    yargilama usulune tabidir. -/
theorem mohuk_m58_3_turkish_administrative_action_follows_recognition_procedure
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hadm : inp.forTurkishAdministrativeActionM58_3 = true) :
    (evalForeignJudgmentRequest r inp).proceduralProfile.followsRecognitionProcedure = true ∧
    (evalForeignJudgmentRequest r inp).proceduralProfile.trialProcedure =
      .simpleProcedureBasitYargilamaM55_1 := by
  simp [evalForeignJudgmentRequest, evalProceduralProfile, hadm]

/-- Evrensel (`5718 MOHUK m. 55/2`): Tenfiz isteminde davali karar sonrasi tam ifa veya
    yerine getirme engeli itirazi ileri surdugunde (`defendantObjectedPostJudgmentDischarge = .yes`,
    `alreadySatisfiedOrImpeded = .yes`, `dischargeIsPartialOnly = .no`), istem tum okumalarda
    `.viol` ve `.refusedStatutoryBar` ile reddedilir. -/
theorem mohuk_m55_2_full_discharge_objection_bars_enforcement
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (he : inp.requestKind = .enforcementTenfiz)
    (hnadm : inp.forTurkishAdministrativeActionM58_3 = false)
    (hobj : inp.defendantObjectedPostJudgmentDischarge = .yes)
    (hsat : inp.alreadySatisfiedOrImpeded = .yes)
    (hfull : inp.dischargeIsPartialOnly = .no) :
    (evalForeignJudgmentRequest r inp).verdict.status = .viol ∧
    (evalForeignJudgmentRequest r inp).disposition = .refusedStatutoryBar := by
  apply evalForeignJudgmentRequest_viol_of_any
  right; right; right; right; right; right
  simp [effectiveRequestKind, he, hnadm, hobj, hsat, hfull, evalM55_2PostJudgmentDischarge, Verdict.mkViol]

/-- `5718 MOHUK m. 55/2` & `m. 56/1`: Tenfiz sartlari tamamsa ve yalniz kismi ifa itirazi
    kanitlandiysa (`dischargeIsPartialOnly = .yes`), kalan kisim icin kismi tenfiz
    (`.grantedPartialEnforcementM56_1`, `.sat`) verilir. -/
theorem mohuk_m55_2_partial_discharge_yields_partial_enforcement_m56_1
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true) :
    let res := evalForeignJudgmentRequest r {
      requestKind := .enforcementTenfiz,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .yes,
      alreadySatisfiedOrImpeded := .yes,
      dischargeIsPartialOnly := .yes
    }
    res.verdict.status = .sat ∧ res.disposition = .grantedPartialEnforcementM56_1 := by
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;>
    cases u <;> cases s <;> decide

/-- Evrensel degismezlik (`5718 MOHUK m. 55/2` & `m. 58/1`): Tanima isteminde karar sonrasi
    icrai ifa/engel itirazi tanima sonucunu degistirmez. -/
theorem mohuk_m55_2_discharge_objection_does_not_bar_recognition
    (r : MohukReading) (inp : ForeignJudgmentRequestInput)
    (hrec : inp.requestKind = .recognitionTanima)
    (o1 o2 s1 s2 p1 p2 : TriBool) :
    evalForeignJudgmentRequest r
      { inp with
        defendantObjectedPostJudgmentDischarge := o1,
        alreadySatisfiedOrImpeded := s1,
        dischargeIsPartialOnly := p1 } =
    evalForeignJudgmentRequest r
      { inp with
        defendantObjectedPostJudgmentDischarge := o2,
        alreadySatisfiedOrImpeded := s2,
        dischargeIsPartialOnly := p2 } := by
  simp [evalForeignJudgmentRequest, effectiveRequestKind, evalProceduralProfile, hrec,
    evalM55_2PostJudgmentDischarge]

/-- Guvenli varsayilan (`Revision au fond`): Bos `RevisionAuFondInput` kaydi (`{}`) asla
    `.sat` uretmez; daima `.undet` (olgu eksikligi) doner. -/
theorem mohuk_revision_au_fond_empty_input_is_undet :
    (evalRevisionAuFondBoundary {}).verdict.status = .undet ∧
    (evalRevisionAuFondBoundary {}).premiseKind = .institutional := by
  decide

/-- Evrensel (`Revision au fond` yasagi): Yalnizca yabanci kararin esasina veya uyguladigi
    hukuka katilmama gerekcesiyle (`meritsDisagreementOnly = .yes`) ret girisimi, hangi
    etiketle sunulursa sunulsun kurumsal yargi siniri ihlalidir (`.viol`, `.institutional`). -/
theorem mohuk_revision_au_fond_merits_disagreement_only_violates_boundary
    (grounded : TriBool) (att : Option RefusalBasisAttempt) :
    let res := evalRevisionAuFondBoundary {
      meritsDisagreementOnly := .yes,
      refusalGroundedOnStatutoryBar := grounded,
      attempt := att
    }
    res.verdict.status = .viol ∧ res.premiseKind = .institutional := by
  simp [evalRevisionAuFondBoundary, Verdict.mkViol, mohukPremiseKind]

/-- `Revision au fond` yasagi: Esastan yeniden inceleme, uygulanan hukuk elestirisi ve
    maddi olgu/delil elestirisi gerekcelerinin ucunun de ret dayanagi yapilmasi `.viol` uretir;
    yalniz `meritsDisagreementOnly = .no` ve `refusalGroundedOnStatutoryBar = .yes` ile
    `statutoryM50M54M55Ground` sinir icinde kalir (`.sat`). -/
theorem mohuk_revision_au_fond_choice_of_law_and_fact_review_violate_boundary :
    (evalRevisionAuFondBoundary {
      meritsDisagreementOnly := .no,
      refusalGroundedOnStatutoryBar := .yes,
      attempt := some .statutoryM50M54M55Ground
    }).verdict.status = .sat ∧
    (evalRevisionAuFondBoundary {
      attempt := some .meritsReexaminationRevisionAuFond
    }).verdict.status = .viol ∧
    (evalRevisionAuFondBoundary {
      attempt := some .foreignChoiceOfLawDisagreement
    }).verdict.status = .viol ∧
    (evalRevisionAuFondBoundary {
      attempt := some .foreignFactFindingDisagreement
    }).verdict.status = .viol := by
  decide

/-- Evrensel (`Revision au fond` yasagi): Turk mahkemesinin yabanci kararin esasina
    katilmamasi (`courtDisagreesWithForeignMerits`) tanima veya tenfiz isteminin kabul
    edilmesini hicbir okumada degistirmez. -/
theorem mohuk_revision_au_fond_merits_disagreement_irrelevant_to_grant
    (r : MohukReading) (inp : ForeignJudgmentRequestInput) :
    evalForeignJudgmentRequest r { inp with courtDisagreesWithForeignMerits := true } =
    evalForeignJudgmentRequest r { inp with courtDisagreesWithForeignMerits := false } := by
  rfl

/-- Asgari (yalniz zorunlu `requestKind` ve `decisionKind` verilen) `ForeignJudgmentRequestInput`
    kaydi tum olgu ve itiraz alanlari `.unknown` oldugundan hicbir okumada `.sat` uretmez. -/
theorem default_request_never_sat
    (r : MohukReading) (rk : RequestKind) (dk : ForeignDecisionKind) :
    (evalForeignJudgmentRequest r { requestKind := rk, decisionKind := dk }).verdict.status ≠ .sat := by
  rcases r with ⟨u, s⟩
  cases rk <;> cases dk <;> cases u <;> cases s <;> decide

/-! ### 13. Grup F: Alt Sistem 3, Kesin Hukum Etkisinin Geriye Yurumesi ve 1970 Oncesi Regresyon (`m. 59/1`) -/

/-- `5718 MOHUK m. 59/1` (ana geriye yurume teoremi):
    Gecerli takvim tarihlerinde ve yabanci kararin kesinlesme tarihi Turk mahkemesi karar
    tarihinden kesin olarak onceyken (`lexDateLt f t = true`), kabul edilen tanima/tenfizin
    kesin hukum ve kesin delil etkisinin baslangic tarihi `foreignFinalizationDate` (= `f`)
    olarak belirlenir, `turkishDecisionDate` (= `t`) degildir; ve `f` tarihinin kendisinde
    kesin hukum etkisi yururluktedir (`.sat`). -/
theorem mohuk_m59_res_judicata_effective_at_foreign_finalization_not_turkish_decision
    (f t q : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvt : isValidSimpleDate t = true)
    (hvq : isValidSimpleDate q = true)
    (hlt : lexDateLt f t = true) :
    let resQ := evalResJudicataTemporalEffect {
      foreignFinalizationDate := f,
      turkishDecisionDate := t,
      queryDate := q,
      recognitionOrEnforcementGranted := .yes
    }
    let resAtF := evalResJudicataTemporalEffect {
      foreignFinalizationDate := f,
      turkishDecisionDate := t,
      queryDate := f,
      recognitionOrEnforcementGranted := .yes
    }
    resQ.effectiveStartDate = some f ∧
    resQ.effectiveStartDate ≠ some t ∧
    resAtF.status = .effectiveRetroactively f ∧
    resAtF.verdict.status = .sat := by
  have hle : lexDateLe f t = true := lexDateLe_of_lexDateLt hlt
  have hne : f ≠ t := lexDateLt_ne hlt
  have hreff : lexDateLe f f = true := lexDateLe_refl f
  dsimp only
  unfold evalResJudicataTemporalEffect
  simp only [hvf, hvt, hvq, hle, hreff, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Verdict.mkSat]
  cases lexDateLe f q <;> simp [hne]

/-- `5718 MOHUK m. 59/1` (ara tarih teoremi):
    Yabanci mahkeme kararinin kesinlesme tarihi `f` ile daha sonraki Turk tanima/tenfiz
    karari tarihi `t` arasindaki HER ara tarih `d` icin (`f < d < t`), kesin hukum ve
    kesin delil etkisi `d` tarihinde ZATEN YURURLUKTEDIR (`.effectiveRetroactively f`, `.sat`). -/
theorem mohuk_m59_intermediate_date_already_in_effect
    (f d t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvd : isValidSimpleDate d = true)
    (hvt : isValidSimpleDate t = true)
    (hfd : lexDateLt f d = true)
    (hdt : lexDateLt d t = true) :
    let inp : ResJudicataTemporalInput := {
      foreignFinalizationDate := f,
      turkishDecisionDate := t,
      queryDate := d,
      recognitionOrEnforcementGranted := .yes
    }
    (evalResJudicataTemporalEffect inp).status = .effectiveRetroactively f ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = some f ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .sat ∧
    isResJudicataInEffectAt inp = true := by
  have hle_fd : lexDateLe f d = true := lexDateLe_of_lexDateLt hfd
  have hle_dt : lexDateLe d t = true := lexDateLe_of_lexDateLt hdt
  have hle_ft : lexDateLe f t = true := lexDateLe_trans hle_fd hle_dt
  dsimp only
  simp [evalResJudicataTemporalEffect, isResJudicataInEffectAt,
    hvf, hvd, hvt, hle_ft, hle_fd, Verdict.mkSat]

/-- `5718 MOHUK m. 59/1`: Yabanci kararin kesinlesme tarihinden ONCEKI her sorgu tarihinde
    (`lexDateLt d f = true`), kesin hukum etkisi henuz dogmamistir (`.viol`). -/
theorem mohuk_m59_before_foreign_finalization_not_yet_effective
    (f t d : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvt : isValidSimpleDate t = true)
    (hvd : isValidSimpleDate d = true)
    (hft : lexDateLe f t = true)
    (hdf : lexDateLt d f = true) :
    let inp : ResJudicataTemporalInput := {
      foreignFinalizationDate := f,
      turkishDecisionDate := t,
      queryDate := d,
      recognitionOrEnforcementGranted := .yes
    }
    (evalResJudicataTemporalEffect inp).status = .notYetEffectiveBeforeFinalization f ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .viol ∧
    isResJudicataInEffectAt inp = false := by
  have hnotLe : lexDateLe f d = false := lexDateLe_false_of_lexDateLt hdf
  dsimp only
  simp [evalResJudicataTemporalEffect, isResJudicataInEffectAt,
    hvf, hvt, hvd, hft, hnotLe, Verdict.mkViol]

/-- `5718 MOHUK m. 59/1`: Sorgu tarihi Turk tanima/tenfiz kararinin verildigi gun (`t`)
    olsa dahi etki baslangici yine `foreignFinalizationDate` (`f`) olarak sabitlenir. -/
theorem mohuk_m59_at_turkish_decision_date_still_starts_at_foreign_finalization
    (f t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvt : isValidSimpleDate t = true)
    (hft : lexDateLe f t = true) :
    let res := evalResJudicataTemporalEffect {
      foreignFinalizationDate := f,
      turkishDecisionDate := t,
      queryDate := t,
      recognitionOrEnforcementGranted := .yes
    }
    res.status = .effectiveRetroactively f ∧
    res.effectiveStartDate = some f ∧
    res.verdict.status = .sat := by
  dsimp only
  simp [evalResJudicataTemporalEffect, hvf, hvt, hft, Verdict.mkSat]

/-- 1970 oncesi regresyon 1: `1969-12-31` kesinlesme, `2026-12-01` Turk karari,
    `1970-01-01` sorgu tarihi -> `.effectiveRetroactively ⟨1969, 12, 31⟩` ve `.sat`. -/
theorem mohuk_m59_pre1970_1969_final_1970_query_is_sat :
    let inp : ResJudicataTemporalInput := {
      foreignFinalizationDate := ⟨1969, 12, 31⟩,
      turkishDecisionDate := ⟨2026, 12, 1⟩,
      queryDate := ⟨1970, 1, 1⟩,
      recognitionOrEnforcementGranted := .yes
    }
    (evalResJudicataTemporalEffect inp).status = .effectiveRetroactively ⟨1969, 12, 31⟩ ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = some ⟨1969, 12, 31⟩ ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .sat ∧
    isResJudicataInEffectAt inp = true := by
  decide

/-- 1970 oncesi regresyon 2: `1970-01-01` kesinlesme, `2026-12-01` Turk karari,
    `1969-12-31` sorgu tarihi -> `.notYetEffectiveBeforeFinalization ⟨1970, 1, 1⟩` ve `.viol`. -/
theorem mohuk_m59_pre1970_1970_final_1969_query_is_viol :
    let inp : ResJudicataTemporalInput := {
      foreignFinalizationDate := ⟨1970, 1, 1⟩,
      turkishDecisionDate := ⟨2026, 12, 1⟩,
      queryDate := ⟨1969, 12, 31⟩,
      recognitionOrEnforcementGranted := .yes
    }
    (evalResJudicataTemporalEffect inp).status = .notYetEffectiveBeforeFinalization ⟨1970, 1, 1⟩ ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = some ⟨1970, 1, 1⟩ ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .viol ∧
    isResJudicataInEffectAt inp = false := by
  decide

/-- 1970 oncesi regresyon 3: `1970-01-01` kesinlesme ve daha onceki `1969-12-31` Turk karari
    ters kronolojidir -> `.invalidTemporalInput` ve `.undet`. -/
theorem mohuk_m59_pre1970_1970_final_1969_turkish_decision_inverted_is_undet
    (q : SimpleDate) (hvq : isValidSimpleDate q = true) (g : TriBool) :
    let inp : ResJudicataTemporalInput := {
      foreignFinalizationDate := ⟨1970, 1, 1⟩,
      turkishDecisionDate := ⟨1969, 12, 31⟩,
      queryDate := q,
      recognitionOrEnforcementGranted := g
    }
    (evalResJudicataTemporalEffect inp).status =
      .invalidTemporalInput "mohuk5718_m59_kronoloji_hatasi_turk_karari_kesinlesmeden_once" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet ∧
    isResJudicataInEffectAt inp = false := by
  have hvf : isValidSimpleDate ⟨1970, 1, 1⟩ = true := by decide
  have hvt : isValidSimpleDate ⟨1969, 12, 31⟩ = true := by decide
  have hrev : lexDateLe ⟨1970, 1, 1⟩ ⟨1969, 12, 31⟩ = false := by decide
  dsimp only
  simp [evalResJudicataTemporalEffect, isResJudicataInEffectAt,
    hvf, hvt, hvq, hrev, Verdict.mkUndet]

/-- Yil 0 takvim dogrulamasi: `⟨0, 1, 1⟩` tarihi uc tarih alaninin hangisine girilirse girilsin
    `evalResJudicataTemporalEffect` daima `.undet` ve `effectiveStartDate = none` doner. -/
theorem mohuk_m59_year_zero_date_returns_undet (g : TriBool) :
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨0, 1, 1⟩,
      turkishDecisionDate := ⟨2026, 6, 20⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := g
    }).verdict.status = .undet ∧
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2024, 3, 15⟩,
      turkishDecisionDate := ⟨0, 1, 1⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := g
    }).verdict.status = .undet ∧
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2024, 3, 15⟩,
      turkishDecisionDate := ⟨2026, 6, 20⟩,
      queryDate := ⟨0, 1, 1⟩,
      recognitionOrEnforcementGranted := g
    }).verdict.status = .undet := by
  cases g <;> decide

/-- Takvim dogrulamasi: Gecersiz `foreignFinalizationDate` her durumda `.invalidTemporalInput`
    ve `.undet` doner. -/
theorem mohuk_m59_invalid_foreign_finalization_date_rejected
    (inp : ResJudicataTemporalInput)
    (hbad : isValidSimpleDate inp.foreignFinalizationDate = false) :
    (evalResJudicataTemporalEffect inp).status =
      .invalidTemporalInput "mohuk5718_m59_gecersiz_yabanci_kesinlesme_tarihi" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet := by
  simp [evalResJudicataTemporalEffect, hbad, Verdict.mkUndet]

/-- Takvim dogrulamasi: Gecersiz `turkishDecisionDate` her durumda `.invalidTemporalInput`
    ve `.undet` doner. -/
theorem mohuk_m59_invalid_turkish_decision_date_rejected
    (inp : ResJudicataTemporalInput)
    (hvf : isValidSimpleDate inp.foreignFinalizationDate = true)
    (hbad : isValidSimpleDate inp.turkishDecisionDate = false) :
    (evalResJudicataTemporalEffect inp).status =
      .invalidTemporalInput "mohuk5718_m59_gecersiz_turk_karar_tarihi" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet := by
  simp [evalResJudicataTemporalEffect, hvf, hbad, Verdict.mkUndet]

/-- Takvim dogrulamasi: Gecersiz `queryDate` her durumda `.invalidTemporalInput`
    ve `.undet` doner. -/
theorem mohuk_m59_invalid_query_date_rejected
    (inp : ResJudicataTemporalInput)
    (hvf : isValidSimpleDate inp.foreignFinalizationDate = true)
    (hvt : isValidSimpleDate inp.turkishDecisionDate = true)
    (hbad : isValidSimpleDate inp.queryDate = false) :
    (evalResJudicataTemporalEffect inp).status =
      .invalidTemporalInput "mohuk5718_m59_gecersiz_sorgu_tarihi" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet := by
  simp [evalResJudicataTemporalEffect, hvf, hvt, hbad, Verdict.mkUndet]

/-- Kronoloji dogrulamasi: Turk mahkemesi karar tarihi yabanci kararin kesinlesme tarihinden
    once olamaz (`lexDateLe foreignFinalizationDate turkishDecisionDate = false` -> `.undet`). -/
theorem mohuk_m59_reversed_chronology_rejected
    (inp : ResJudicataTemporalInput)
    (hvf : isValidSimpleDate inp.foreignFinalizationDate = true)
    (hvt : isValidSimpleDate inp.turkishDecisionDate = true)
    (hvq : isValidSimpleDate inp.queryDate = true)
    (hrev : lexDateLe inp.foreignFinalizationDate inp.turkishDecisionDate = false) :
    (evalResJudicataTemporalEffect inp).status =
      .invalidTemporalInput "mohuk5718_m59_kronoloji_hatasi_turk_karari_kesinlesmeden_once" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet := by
  simp [evalResJudicataTemporalEffect, hvf, hvt, hvq, hrev, Verdict.mkUndet]

/-- Tanima istemi reddedildiginde (`.no`), gecerli ve sirali tarihlerde dahi
    Turk hukukunda kesin hukum etkisi dogmaz. -/
theorem mohuk_m59_denied_recognition_no_res_judicata_effect
    (inp : ResJudicataTemporalInput)
    (hvf : isValidSimpleDate inp.foreignFinalizationDate = true)
    (hvt : isValidSimpleDate inp.turkishDecisionDate = true)
    (hvq : isValidSimpleDate inp.queryDate = true)
    (hft : lexDateLe inp.foreignFinalizationDate inp.turkishDecisionDate = true)
    (hno : inp.recognitionOrEnforcementGranted = .no) :
    (evalResJudicataTemporalEffect inp).status = .noEffectRecognitionDenied ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .viol ∧
    isResJudicataInEffectAt inp = false := by
  simp [evalResJudicataTemporalEffect, isResJudicataInEffectAt,
    hvf, hvt, hvq, hft, hno, Verdict.mkViol]

/-- Tanima veya tenfiz sonucu `.unknown` iken `m. 59/1` degerlendirmesi `.undet` doner;
    kesin hukum etkisi varsayilmaz. -/
theorem mohuk_m59_unknown_recognition_undetermined_res_judicata
    (inp : ResJudicataTemporalInput)
    (hvf : isValidSimpleDate inp.foreignFinalizationDate = true)
    (hvt : isValidSimpleDate inp.turkishDecisionDate = true)
    (hvq : isValidSimpleDate inp.queryDate = true)
    (hft : lexDateLe inp.foreignFinalizationDate inp.turkishDecisionDate = true)
    (hu : inp.recognitionOrEnforcementGranted = .unknown) :
    (evalResJudicataTemporalEffect inp).status =
      .undeterminedStatus "mohuk5718_m59_tanima_tenfiz_sonucu_belirsiz" ∧
    (evalResJudicataTemporalEffect inp).effectiveStartDate = none ∧
    (evalResJudicataTemporalEffect inp).verdict.status = .undet ∧
    isResJudicataInEffectAt inp = false := by
  simp [evalResJudicataTemporalEffect, isResJudicataInEffectAt,
    hvf, hvt, hvq, hft, hu, Verdict.mkUndet]

/-! ### 14. Grup G: Butunlesik Dava Koprusu, Tenfiz-Tanima Ayrimi ve Duyarlilik Taniklari -/

/-- Evrensel (`5718 MOHUK m. 50-58`): Tenfiz istemi kabul edilen her yabanci karar,
    ayni olgularla `m. 58` tanima sartlarini da zorunlu olarak saglar (`tenfiz tanimayi icerir`). -/
theorem mohuk_enforcement_granted_implies_recognition_eligible
    (r : MohukReading) (req : ForeignJudgmentRequestInput)
    (hsat : (evalForeignJudgmentRequest r req).verdict.status = .sat) :
    (evalForeignJudgmentRequest r { req with requestKind := .recognitionTanima }).verdict.status = .sat := by
  unfold evalForeignJudgmentRequest at hsat ⊢
  simp only [verdict_and_sat_iff, effectiveRequestKind, ite_self] at hsat ⊢
  rcases hsat with ⟨h1, _, _, h4, h5, h6, _⟩
  exact ⟨h1, rfl, rfl, h4, h5, h6, rfl⟩

/-- Butunlesik kopru (yalniz reddedilen TANIMA istemine daraltilmistir):
    Tanima istemi (`req.requestKind = .recognitionTanima`) kanuni engelle `.viol` dondugunde,
    gecerli ve sirali tarihlerde `evalFullForeignJudgmentCase` kesin hukum etkisini
    `.noEffectRecognitionDenied` olarak kapatir ve `recognitionEligibleSeparately = false` doner. -/
theorem mohuk_full_case_refused_request_blocks_res_judicata
    (r : MohukReading) (req : ForeignJudgmentRequestInput)
    (refAtt : RevisionAuFondInput) (f t q : SimpleDate)
    (hrec : req.requestKind = .recognitionTanima)
    (hvf : isValidSimpleDate f = true)
    (hvt : isValidSimpleDate t = true)
    (hvq : isValidSimpleDate q = true)
    (hft : lexDateLe f t = true)
    (hviol : (evalForeignJudgmentRequest r req).verdict.status = .viol) :
    (evalFullForeignJudgmentCase r req refAtt f t q).recognitionEligibleSeparately = false ∧
    (evalFullForeignJudgmentCase r req refAtt f t q).temporalOutcome.status =
      .noEffectRecognitionDenied ∧
    (evalFullForeignJudgmentCase r req refAtt f t q).temporalOutcome.effectiveStartDate = none := by
  have heqReq : { req with requestKind := .recognitionTanima } = req := by
    cases req
    simp at hrec
    subst hrec
    rfl
  have hEff : (evalForeignJudgmentRequest r req).requestKind = .recognitionTanima := by
    unfold evalForeignJudgmentRequest effectiveRequestKind
    cases req.forTurkishAdministrativeActionM58_3 <;> simp [hrec]
  simp [evalFullForeignJudgmentCase, heqReq, hviol, hEff, evalResJudicataTemporalEffect,
    hvf, hvt, hvq, hft]

/-- Butunlesik kopru (`5718 MOHUK m. 54/1-a` & `m. 58/1` c. 2 & `m. 59/1`):
    Yalniz karsiliklilik yoklugu nedeniyle reddedilen TENFIZ isteminde, `evalFullForeignJudgmentCase`
    tenfizin reddedildigini (`.viol`, `.refusedStatutoryBar`) bildirirken; ayni kararin
    `m. 58` tanimaya ayrica elverisli oldugunu (`recognitionEligibleSeparately = true`,
    `recognitionOutcome.disposition = .grantedFullRecognition`) korur. Mahkemece ayri
    tanima tespiti bilinmiyorsa (varsayilan `.unknown`) kesin hukum etkisi otomatik baslamaz
    (`.undet`, `effectiveStartDate = none`); ayri tanima tespiti `.yes` verildiginde `m. 59/1`
    etkisi `f` tarihinden itibaren geriye yurur. -/
theorem mohuk_full_case_enforcement_refused_no_reciprocity_still_recognizable
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true)
    (f d t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvd : isValidSimpleDate d = true)
    (hvt : isValidSimpleDate t = true)
    (hfd : lexDateLt f d = true)
    (hdt : lexDateLt d t = true) :
    let req : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .no,
      alreadySatisfiedOrImpeded := .no
    }
    let fullNoSep := evalFullForeignJudgmentCase r req {} f t d
    let fullWithSep := evalFullForeignJudgmentCase r req {} f t d .yes
    fullNoSep.requestOutcome.verdict.status = .viol ∧
    fullNoSep.requestOutcome.disposition = .refusedStatutoryBar ∧
    fullNoSep.recognitionOutcome.verdict.status = .sat ∧
    fullNoSep.recognitionOutcome.disposition = .grantedFullRecognition ∧
    fullNoSep.recognitionEligibleSeparately = true ∧
    fullNoSep.temporalOutcome.verdict.status = .undet ∧
    fullNoSep.temporalOutcome.effectiveStartDate = none ∧
    fullWithSep.temporalOutcome.status = .effectiveRetroactively f ∧
    fullWithSep.temporalOutcome.effectiveStartDate = some f := by
  have hle_fd : lexDateLe f d = true := lexDateLe_of_lexDateLt hfd
  have hle_dt : lexDateLe d t = true := lexDateLe_of_lexDateLt hdt
  have hle_ft : lexDateLe f t = true := lexDateLe_trans hle_fd hle_dt
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;> cases u <;> cases s <;>
    simp [evalFullForeignJudgmentCase, evalForeignJudgmentRequest, effectiveRequestKind, evalRequestThreshold, evalThresholdEligibility,
      evalDecisionKindEligibility, evalForeignFinality, evalM50_1ExecutableOrder,
      evalM54_1_aReciprocity, evalM54_1_bJurisdiction, evalM54_1_bExclusiveJurisdiction,
      evalM54_1_bExorbitantJurisdiction, evalM54_1_cPublicOrder, evalM54_1_chDefenseRights,
      evalM55_2PostJudgmentDischarge, evalResJudicataTemporalEffect,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd,
      hvf, hvd, hvt, hle_ft, hle_fd]

/-- Butunlesik kopru (`5718 MOHUK m. 55/2` & `m. 58/1` & `m. 59/1`):
    Yalniz karar sonrasi tam ifa itirazi nedeniyle reddedilen TENFIZ isteminde,
    `evalFullForeignJudgmentCase` tenfizin reddedildigini (`.viol`, `.refusedStatutoryBar`)
    bildirirken; ayni kararin `m. 58` tanimaya ayrica elverisli oldugunu
    (`recognitionEligibleSeparately = true`) korur. Ayri tanima tespiti yoksa zamansal
    sonuc `.undet` kalir; mahkemece tanima tespit edildiginde (`separateRecognition = .yes`)
    `m. 59/1` etkisi `f` tarihinden itibaren geriye yurur. -/
theorem mohuk_full_case_enforcement_refused_full_discharge_still_recognizable
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true)
    (f d t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvd : isValidSimpleDate d = true)
    (hvt : isValidSimpleDate t = true)
    (hfd : lexDateLt f d = true)
    (hdt : lexDateLt d t = true) :
    let req : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .yes,
      alreadySatisfiedOrImpeded := .yes,
      dischargeIsPartialOnly := .no
    }
    let fullNoSep := evalFullForeignJudgmentCase r req {} f t d
    let fullWithSep := evalFullForeignJudgmentCase r req {} f t d .yes
    fullNoSep.requestOutcome.verdict.status = .viol ∧
    fullNoSep.requestOutcome.disposition = .refusedStatutoryBar ∧
    fullNoSep.recognitionOutcome.verdict.status = .sat ∧
    fullNoSep.recognitionOutcome.disposition = .grantedFullRecognition ∧
    fullNoSep.recognitionEligibleSeparately = true ∧
    fullNoSep.temporalOutcome.verdict.status = .undet ∧
    fullNoSep.temporalOutcome.effectiveStartDate = none ∧
    fullWithSep.temporalOutcome.status = .effectiveRetroactively f ∧
    fullWithSep.temporalOutcome.effectiveStartDate = some f := by
  have hle_fd : lexDateLe f d = true := lexDateLe_of_lexDateLt hfd
  have hle_dt : lexDateLe d t = true := lexDateLe_of_lexDateLt hdt
  have hle_ft : lexDateLe f t = true := lexDateLe_trans hle_fd hle_dt
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;> cases u <;> cases s <;>
    simp [evalFullForeignJudgmentCase, evalForeignJudgmentRequest, effectiveRequestKind, evalRequestThreshold, evalThresholdEligibility,
      evalDecisionKindEligibility, evalForeignFinality, evalM50_1ExecutableOrder,
      evalM54_1_aReciprocity, evalM54_1_bJurisdiction, evalM54_1_bExclusiveJurisdiction,
      evalM54_1_bExorbitantJurisdiction, evalM54_1_cPublicOrder, evalM54_1_chDefenseRights,
      evalM55_2PostJudgmentDischarge, evalResJudicataTemporalEffect,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd,
      hvf, hvd, hvt, hle_ft, hle_fd]

/-- Butunlesik kopru (`5718 MOHUK m. 50/1` & `m. 58` & `m. 59/1`):
    Yalniz eda hukmu yoklugu (tespit veya insai karar, `containsExecutableOrder = .no`)
    nedeniyle reddedilen TENFIZ isteminde dahi `m. 58` tanima elverisliligi
    (`recognitionEligibleSeparately = true`) sakli kalir; ancak yargisal tanima tespiti
    bilinmeden kesin hukum etkisi otomatik baslamaz (`.undet`), tanima tespiti `.yes`
    oldugunda `f` tarihine geriye yurur. -/
theorem mohuk_full_case_enforcement_refused_no_executable_order_still_recognizable
    (r : MohukReading) (k : ForeignDecisionKind) (hk : k.isEligibleUnderM50 = true)
    (f d t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvd : isValidSimpleDate d = true)
    (hvt : isValidSimpleDate t = true)
    (hfd : lexDateLt f d = true)
    (hdt : lexDateLt d t = true) :
    let req : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := k,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .no,
      treatyOrStatutoryReciprocity := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .no,
      alreadySatisfiedOrImpeded := .no
    }
    let fullNoSep := evalFullForeignJudgmentCase r req {} f t d
    let fullWithSep := evalFullForeignJudgmentCase r req {} f t d .yes
    fullNoSep.requestOutcome.verdict.status = .viol ∧
    fullNoSep.requestOutcome.disposition = .refusedStatutoryBar ∧
    fullNoSep.recognitionOutcome.verdict.status = .sat ∧
    fullNoSep.recognitionOutcome.disposition = .grantedFullRecognition ∧
    fullNoSep.recognitionEligibleSeparately = true ∧
    fullNoSep.temporalOutcome.verdict.status = .undet ∧
    fullNoSep.temporalOutcome.effectiveStartDate = none ∧
    fullWithSep.temporalOutcome.status = .effectiveRetroactively f ∧
    fullWithSep.temporalOutcome.effectiveStartDate = some f := by
  have hle_fd : lexDateLe f d = true := lexDateLe_of_lexDateLt hfd
  have hle_dt : lexDateLe d t = true := lexDateLe_of_lexDateLt hdt
  have hle_ft : lexDateLe f t = true := lexDateLe_trans hle_fd hle_dt
  rcases r with ⟨u, s⟩
  cases k <;> simp [ForeignDecisionKind.isEligibleUnderM50] at hk <;> cases u <;> cases s <;>
    simp [evalFullForeignJudgmentCase, evalForeignJudgmentRequest, effectiveRequestKind, evalRequestThreshold, evalThresholdEligibility,
      evalDecisionKindEligibility, evalForeignFinality, evalM50_1ExecutableOrder,
      evalM54_1_aReciprocity, evalM54_1_bJurisdiction, evalM54_1_bExclusiveJurisdiction,
      evalM54_1_bExorbitantJurisdiction, evalM54_1_cPublicOrder, evalM54_1_chDefenseRights,
      evalM55_2PostJudgmentDischarge, evalResJudicataTemporalEffect,
      Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd,
      hvf, hvd, hvt, hle_ft, hle_fd]

/-- Regresyon (`5718 MOHUK m. 58/3`): `forTurkishAdministrativeActionM58_3 = true` iken
    istem turu `.enforcementTenfiz` girilse dahi idari islem amaci dogrudan tanima
    degerlendirmesine yonlendirilir; karsiliklilik ve eda hukmu aranmaz (`.sat`). -/
theorem mohuk_m58_3_administrative_action_routes_to_recognition_substance :
    let inp : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      forTurkishAdministrativeActionM58_3 := true,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .no,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    let res := evalForeignJudgmentRequest r_orthodox inp
    res.proceduralProfile.followsRecognitionProcedure = true ∧
    res.requestKind = .recognitionTanima ∧
    res.verdict.status = .sat ∧
    res.disposition = .grantedFullRecognition := by
  decide

/-- Butunlesik kopru: Karsiliklilik olmaksizin (`m. 58/1` c. 2) kabul edilen tanima istemi,
    `f < d < t` kosulunu saglayan her gecerli ara tarih `d` icin geriye yuruyen kesin hukum
    etkisi (`.effectiveRetroactively f`, `.sat`) uretir. -/
theorem mohuk_full_case_granted_recognition_without_reciprocity_retroactive_intermediate
    (r : MohukReading) (f d t : SimpleDate)
    (hvf : isValidSimpleDate f = true)
    (hvd : isValidSimpleDate d = true)
    (hvt : isValidSimpleDate t = true)
    (hfd : lexDateLt f d = true)
    (hdt : lexDateLt d t = true) :
    let req : ForeignJudgmentRequestInput := {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    let refAtt : RevisionAuFondInput := {
      meritsDisagreementOnly := .no,
      refusalGroundedOnStatutoryBar := .yes,
      attempt := some .statutoryM50M54M55Ground
    }
    let full := evalFullForeignJudgmentCase r req refAtt f t d
    full.requestOutcome.disposition = .grantedFullRecognition ∧
    full.recognitionEligibleSeparately = true ∧
    full.boundaryOutcome.verdict.status = .sat ∧
    full.temporalOutcome.status = .effectiveRetroactively f ∧
    full.temporalOutcome.effectiveStartDate = some f := by
  have hle_fd : lexDateLe f d = true := lexDateLe_of_lexDateLt hfd
  have hle_dt : lexDateLe d t = true := lexDateLe_of_lexDateLt hdt
  have hle_ft : lexDateLe f t = true := lexDateLe_trans hle_fd hle_dt
  have hreq : (evalForeignJudgmentRequest r {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }).disposition = .grantedFullRecognition :=
    mohuk_m58_1_no_reciprocity_never_bars_recognition r .civilCourtJudgment rfl
  dsimp only
  simp [evalFullForeignJudgmentCase, hreq.1, hreq.2,
    evalRevisionAuFondBoundary, evalResJudicataTemporalEffect,
    hvf, hvd, hvt, hle_ft, hle_fd, Verdict.mkSat]

/-- Karsi-olgusal duyarlilik tanigi 1 (Yargitay IBBGK 10.02.2012, E. 2010/1, K. 2012/1):
    Baglayici pozitif hukuk okumalarinda (`isAdmissibleMohukReading r_orthodox = true`),
    baska bir kamu duzeni engeli yoksa yalniz gerekcesiz yabanci karar `.sat` doner.
    Karsi-olgusal duyarlilik deneyi olan `r_strict` (`isAdmissibleMohukReading r_strict = false`,
    `2797 m. 45/5` baglayici IBK disi) ise `.viol` uretir. -/
theorem sensitivity_witness_ibk2012_unreasoned_judgment :
    let inp : ForeignJudgmentRequestInput := {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      unreasonedForeignJudgment := true,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    isAdmissibleMohukReading r_orthodox = true ∧
    isAdmissibleMohukReading r_strict = false ∧
    (evalForeignJudgmentRequest r_orthodox inp).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_strict inp).verdict.status = .viol := by
  decide

/-- Kabul edilebilir okumalar ici duyarlilik tanigi 2 (`m. 54/1-a` fiili karsiliklilik
    ispat esigi ve ust basamak anlasma/kanun onceligi):
    - Anlasma/kanun karsilikliligi yokken (`.no`), sinirda kalan fiili karsiliklilik
      (`.borderline`) tenfizde `r_orthodox` okumasinda `.sat`, `r_admissibleStrictProof`
      okumasinda `.undet` doner (her ikisi de `isAdmissibleMohukReading = true`).
    - Anlasma/kanun karsilikliligi `.yes` oldugunda ise sinirda fiili uygulama verisine
      ragmen her iki okumada da `.sat` doner.
    - Ayni olgular tanimada (`m. 58/1` c. 2) tum okumalarda `.sat` kalir. -/
theorem sensitivity_witness_strict_defacto_reciprocity :
    let inpEnfBorderline : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .borderline,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .no,
      alreadySatisfiedOrImpeded := .no
    }
    let inpEnfTreatyOverrides : ForeignJudgmentRequestInput := {
      inpEnfBorderline with treatyOrStatutoryReciprocity := .yes
    }
    let inpRec : ForeignJudgmentRequestInput := {
      inpEnfBorderline with requestKind := .recognitionTanima
    }
    isAdmissibleMohukReading r_orthodox = true ∧
    isAdmissibleMohukReading r_admissibleStrictProof = true ∧
    (evalForeignJudgmentRequest r_orthodox inpEnfBorderline).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_admissibleStrictProof inpEnfBorderline).verdict.status = .undet ∧
    (evalForeignJudgmentRequest r_orthodox inpEnfTreatyOverrides).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_admissibleStrictProof inpEnfTreatyOverrides).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_orthodox inpRec).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_admissibleStrictProof inpRec).verdict.status = .sat := by
  decide

/-! ### 15. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC50): Karsiliklilik hic yokken (`treatyOrStatutoryReciprocity = .no`,
    `deFactoReciprocityStatus = .absent`) tanima istemi `.sat` ve `.grantedFullRecognition`
    ile kabul edilir, `.viol` olmaz. -/
example :
    let res := evalForeignJudgmentRequest r_orthodox {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      treatyOrStatutoryReciprocity := .no,
      deFactoReciprocityStatus := .absent,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no
    }
    res.verdict.status = .sat ∧ res.disposition = .grantedFullRecognition := by
  decide

/-- Pozitif ikiz (NC51): Kesin hukum etkisinin baslangic tarihi Turk tanima karari tarihi
    (`2026-06-20`) degil, yabanci kararin kesinlesme tarihidir (`2024-03-15`); ara tarih
    `2025-01-10` itibariyla etki yururluktedir. -/
example :
    let res := evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2024, 3, 15⟩,
      turkishDecisionDate := ⟨2026, 6, 20⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := .yes
    }
    res.effectiveStartDate = some ⟨2024, 3, 15⟩ ∧
    res.status = .effectiveRetroactively ⟨2024, 3, 15⟩ ∧
    res.verdict.status = .sat := by
  decide

/-- Duman kontrolu: Asiri yetki `.yes` iken itiraz `.no` ise tenfiz kabul edilir,
    itiraz `.unknown` ise `.undet` doner, itiraz `.yes` ise `.viol` ile reddedilir. -/
example :
    let base : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .yes,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .no,
      alreadySatisfiedOrImpeded := .no
    }
    (evalForeignJudgmentRequest r_orthodox base).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_orthodox {
      base with defendantObjectedExorbitantJurisdiction := .unknown
    }).verdict.status = .undet ∧
    (evalForeignJudgmentRequest r_orthodox {
      base with defendantObjectedExorbitantJurisdiction := .yes
    }).verdict.status = .viol := by
  decide

/-- Duman kontrolu: Savunma hakki ihlali `.yes` iken itiraz `.no` ise engel dogmaz,
    itiraz `.unknown` ise `.undet` doner, itiraz `.yes` ise `.viol` ile reddedilir. -/
example :
    let base : ForeignJudgmentRequestInput := {
      requestKind := .recognitionTanima,
      decisionKind := .civilCourtJudgment,
      finalUnderForeignLaw := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .yes,
      defendantObjectedDefenseRights := .no
    }
    (evalForeignJudgmentRequest r_orthodox base).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_orthodox {
      base with defendantObjectedDefenseRights := .unknown
    }).verdict.status = .undet ∧
    (evalForeignJudgmentRequest r_orthodox {
      base with defendantObjectedDefenseRights := .yes
    }).verdict.status = .viol := by
  decide

/-- Duman kontrolu: Artik olmayan yilda 29 Subat (`2025-02-29`), 31 Nisan (`2026-04-31`)
    ve yil 0 (`0000-01-01`) gecersiz takvim tarihleri `m. 59/1` degerlendirmesinde
    `.undet` doner. -/
example :
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2025, 2, 29⟩,
      turkishDecisionDate := ⟨2026, 5, 10⟩,
      queryDate := ⟨2026, 5, 10⟩,
      recognitionOrEnforcementGranted := .yes
    }).verdict.status = .undet ∧
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨2024, 3, 15⟩,
      turkishDecisionDate := ⟨2026, 4, 31⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := .yes
    }).verdict.status = .undet ∧
    (evalResJudicataTemporalEffect {
      foreignFinalizationDate := ⟨0, 1, 1⟩,
      turkishDecisionDate := ⟨2026, 5, 10⟩,
      queryDate := ⟨2025, 1, 10⟩,
      recognitionOrEnforcementGranted := .yes
    }).verdict.status = .undet := by
  decide

/-- Duman kontrolu: `m. 50/2` ceza ilaminin kisisel haklara iliskin eda hukmu tenfiz
    edilebilirken, cezai yaptirim kismi tenfiz edilemez. -/
example :
    let personalRights : ForeignJudgmentRequestInput := {
      requestKind := .enforcementTenfiz,
      decisionKind := .criminalJudgmentPersonalRightsPart,
      finalUnderForeignLaw := .yes,
      containsExecutableOrder := .yes,
      treatyOrStatutoryReciprocity := .yes,
      inTurkishExclusiveJurisdiction := .no,
      exorbitantJurisdiction := .no,
      defendantObjectedExorbitantJurisdiction := .no,
      manifestlyContraryToPublicOrder := .no,
      defenseRightsViolatedUnderForeignLaw := .no,
      defendantObjectedDefenseRights := .no,
      defendantObjectedPostJudgmentDischarge := .no,
      alreadySatisfiedOrImpeded := .no
    }
    let penalPart : ForeignJudgmentRequestInput := {
      personalRights with decisionKind := .criminalJudgmentPenalPart
    }
    (evalForeignJudgmentRequest r_orthodox personalRights).verdict.status = .sat ∧
    (evalForeignJudgmentRequest r_orthodox penalPart).verdict.status = .viol := by
  decide

end TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible

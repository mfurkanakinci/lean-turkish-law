/-
  TrLaw/Reasoning/StatutoryGapsPrecedentDefeasible.lean
  Turk hukuk metodolojisi: kanun bosluklari, yuksek yargi ictihat baglayiciligi
  orgusu, hakkin kotuye kullanimi duzeltici engeli ve ceza/vergi/kabahat hukukunda
  kanunilik ile kiyas yasagi modeli:
    - 2709 AY m. 38, m. 73/3-4, m. 153/6
    - 2797 Yargitay Kanunu m. 45/5 (Ictihadi Birlestirme Karari)
    - 2575 Danistay Kanunu m. 40/4 (Ictihatlari Birlestirme Kurulu Karari)
    - 6100 HMK m. 373 & 5271 CMK m. 307 (Yargitay HGK/CGK somut dosya bozma baglayiciligi)
    - 2577 IYUK m. 50/5 (Danistay IDDK/VDDK somut dosya bozma baglayiciligi)
    - 4721 TMK m. 1/1-3, m. 2/2, m. 4
    - 6102 TTK m. 1/2, m. 2 (ticari hukum -> ticari orf-adet -> genel hukumler basamagi)
    - 5237 TCK m. 2/1-3 (suc, ceza ve guvenlik tedbirlerinde kaynak kanuniligi ve kiyas yasagi)
    - 5326 Kabahatler Kanunu m. 4/1-2 (cerceve kabahat fiil doldurma vs yaptirim kanuniligi)

  Kapsam notu (`2709 AY m. 38` ve `5237 TCK m. 7`):
    Bu modul ceza, vergi ve kabahat hukukunda kaynak kanuniligi ile kiyas yasagini
    resmilestirir; zaman bakimindan geriye yurumezlik ve lehe kanun uygulanmasi
    (`AY m. 38/1`, `TCK m. 7`) ayri `TrLaw.Reasoning.NormHierarchyTemporal` modulunde
    ele alinir.
  (Lean 4, sifir acik kanit, sifir Mathlib, yalniz standart cekirdek aksiyomlari.)
-/

import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible

open TrLaw.Reasoning.Verdict

/-! ### 1. Parametrik metodoloji okuma uzayi (`2^2 = 4` okuma) ve `PremiseKind` kokeni -/

/-- Ceza hukuku metodolojisindeki iki gercek doktriner/ictihadi ayrim koordinati.
    Acik kanun yasaklari (`TCK m. 2/1-3` suc, ceza ve guvenlik tedbiri ihdasinda kiyas,
    kiyasa yol acan genis yorum, idari duzenleyici islemle suc/ceza/guvenlik tedbiri,
    orf-adet veya hakim hukukuyla suc/ceza/guvenlik tedbiri) hicbir okuma tarafindan
    gevsetilemez. -/
inductive MethodologyCoordinate where
  /-- Lafiz siniri icinde kalmak kosuluyla amacsal genis yorumun kabul edilip edilmedigi. -/
  | criminalExpansiveWithinWording
  /-- Suc/ceza/guvenlik tedbiri ihdasi disinda kalan sanik lehine hukuka uygunluk/kusurluluk
      normlarinda gercek bosluk halinde kiyas yapilip yapilamayacagi. -/
  | favorableCriminalDefenseAnalogy
  deriving DecidableEq, Repr

/-- Her metodoloji koordinatinin normatif kokeni (`PremiseKind`): her iki koordinat da
    dogrudan kanun metni (`textual`) degil, yorumsal (`interpretive`) niteliktedir. -/
def coordinatePremiseKind : MethodologyCoordinate → PremiseKind
  | .criminalExpansiveWithinWording  => .interpretive
  | .favorableCriminalDefenseAnalogy => .interpretive

/-- `5326 Kabahatler Kanunu m. 4` kapsaminda lafiz siniri icinde genis yorumun
    `TCK m. 2/3` koordinatiyla eslestirilmesinin normatif kokeni: bu kopru kanun metninden
    degil, kabahatler hukuku ile ceza hukuku kanunilik doktrinini paralel okuyan
    yorumsal (`.interpretive`) onculden gelir. -/
def adminSanctionExpansiveBridgePremiseKind : PremiseKind := .interpretive

/-- Metodoloji yorum koordinatlarini tasiyan 4-okumali parametre kaydi. -/
structure MethodologyReading where
  /-- `TCK m. 2/3` (ve yorumsal kopru ile `5326 m. 4`) lafiz siniri icinde kalan genis
      yoruma izin verilir mi? -/
  allowCriminalExpansiveInterpretationWithinWording : Bool
  /-- Gercek boslukta sanik lehine hukuka uygunluk/kusurluluk sinirlamalarinda kiyasa izin
      verilir mi? Suc, ceza veya guvenlik tedbiri ihdasi/agirlastirilmasi bu koordinattan
      asla etkilenmez. -/
  allowFavorableCriminalAnalogyInLimitingDefenses   : Bool
  deriving DecidableEq, Repr

/-- Lafiz siniri icinde amacsal yorumu ve sanik lehine savunma kiyasini kabul eden okuma. -/
def r_teleologicalWithinWording : MethodologyReading :=
  { allowCriminalExpansiveInterpretationWithinWording := true
    allowFavorableCriminalAnalogyInLimitingDefenses   := true }

/-- Lafiz siniri icinde amacsal yorumu kabul edip sanik lehine kiyasi kapali tutan okuma. -/
def r_teleologicalStrictDefense : MethodologyReading :=
  { allowCriminalExpansiveInterpretationWithinWording := true
    allowFavorableCriminalAnalogyInLimitingDefenses   := false }

/-- Kati lafzi okuma: hem genis yorumu hem sanik lehine savunma kiyasini reddeder. -/
def r_strictLiteralist : MethodologyReading :=
  { allowCriminalExpansiveInterpretationWithinWording := false
    allowFavorableCriminalAnalogyInLimitingDefenses   := false }

/-- Genis yorumda kati, sanik lehine savunma kiyasinda serbest okuma. -/
def r_literalistFavorableDefense : MethodologyReading :=
  { allowCriminalExpansiveInterpretationWithinWording := false
    allowFavorableCriminalAnalogyInLimitingDefenses   := true }

/-- Tum 4 metodoloji okumasinin deterministik listesi. -/
def allMethodologyReadings : List MethodologyReading :=
  [false, true].flatMap fun expWording =>
    [false, true].map fun favDefense =>
      { allowCriminalExpansiveInterpretationWithinWording := expWording
        allowFavorableCriminalAnalogyInLimitingDefenses   := favDefense }

/-! ### 2. Yuksek yargi ictihat baglayiciligi orgusu (`AY m. 153/6`, `2797 m. 45/5`, `2575 m. 40/4`, `IYUK m. 50/5`, `TMK m. 1/3`) -/

/-- Turk hukukunda yargisal ve bilimsel kaynaklarin baglayicilik turleri. -/
inductive PrecedentSource where
  /-- `2709 AY m. 153/6`: Anayasa Mahkemesi karari. -/
  | aymDecision
  /-- `2797 Yargitay Kanunu m. 45/5`: Yargitay Ictihadi Birlestirme Karari (IBK). -/
  | yargitayIbk
  /-- `2575 Danistay Kanunu m. 40/4`: Danistay Ictihatlari Birlestirme Kurulu Karari (IBK). -/
  | danistayIbk
  /-- Yargitay HGK/CGK kararinin somut bozma dosyasi disindaki genel etkisi. -/
  | yargitayHgkOrCgkGeneral
  /-- Direnme uzerine verilen Yargitay HGK/CGK kararinin yalniz ayni davadaki bozma baglayiciligi
      (`6100 HMK m. 373`, `5271 CMK m. 307`). -/
  | yargitayHgkOrCgkSameCaseRemand
  /-- Danistay IDDK/VDDK kararinin somut bozma dosyasi disindaki genel etkisi. -/
  | danistayIddkOrVddkGeneral
  /-- Israr uzerine verilen Danistay IDDK/VDDK kararinin yalniz ayni davadaki bozma baglayiciligi
      (`2577 IYUK m. 50/5`). -/
  | danistayIddkOrVddkSameCaseRemand
  /-- Yargitay/Danistay dairesi, BAM veya BIM karari. -/
  | chamberOrBamDecision
  /-- `4721 TMK m. 1/3`: bilimsel gorusler (doktrin). -/
  | doctrine
  deriving DecidableEq, Repr

/-- Tum 9 ictihat/kaynak turunun tam listesi. -/
def allPrecedentSources : List PrecedentSource :=
  [ .aymDecision
  , .yargitayIbk
  , .danistayIbk
  , .yargitayHgkOrCgkGeneral
  , .yargitayHgkOrCgkSameCaseRemand
  , .danistayIddkOrVddkGeneral
  , .danistayIddkOrVddkSameCaseRemand
  , .chamberOrBamDecision
  , .doctrine ]

/-- Baglayicilik denetiminin muhatap organ ve kisileri. -/
inductive TargetOrgan where
  | legislature
  | executiveAndAdministration
  | judicialCourtAdliye
  | adminCourt
  | yargitayChamberOrAssembly
  | danistayChamberOrAssembly
  | privatePerson
  deriving DecidableEq, Repr

/-- Tum 7 muhatap organin tam listesi. -/
def allTargetOrgans : List TargetOrgan :=
  [ .legislature
  , .executiveAndAdministration
  , .judicialCourtAdliye
  , .adminCourt
  , .yargitayChamberOrAssembly
  , .danistayChamberOrAssembly
  , .privatePerson ]

/-- Kaynagin `PremiseKind` kokeni: bilimsel gorus `.interpretive`, yargi kararlari `.institutional`. -/
def sourcePremiseKind : PrecedentSource → PremiseKind
  | .doctrine => .interpretive
  | _         => .institutional

/-- Ictihat catismasinda hiyerarsi ustunlugu onculunun hukuki kokeni (`PremiseKind`):
    - Anayasa Mahkemesi kararlarinin diger tum yargi kararlari ve kaynaklar uzerindeki
      ustunlugu dogrudan anayasa metninden (`2709 AY m. 153/6`) geldigi icin `.textual`.
    - `AY m. 153/6` disindaki ictihat basamaklandirmalari (orn. `IBK` > somut bozma >
      ikna edici karar) yorumsal/kurumsal hiyerarsi onculu olarak `.interpretive` siniflanir. -/
def precedentHierarchyPremiseKind (superior subordinate : PrecedentSource) : PremiseKind :=
  match superior, subordinate with
  | .aymDecision, .aymDecision => .interpretive
  | .aymDecision, _            => .textual
  | _, _                       => .interpretive

/-- Kaynak turu icin kisaltilmis norm kodu. -/
def PrecedentSource.code : PrecedentSource → String
  | .aymDecision                      => "ay2709_m153_6_aym_decision"
  | .yargitayIbk                      => "yk2797_m45_5_yargitay_ibk"
  | .danistayIbk                      => "dk2575_m40_4_danistay_ibk"
  | .yargitayHgkOrCgkGeneral          => "yargitay_hgk_cgk_general"
  | .yargitayHgkOrCgkSameCaseRemand   => "hmk373_cmk307_hgk_cgk_remand"
  | .danistayIddkOrVddkGeneral        => "danistay_iddk_vddk_general"
  | .danistayIddkOrVddkSameCaseRemand => "iyuk2577_m50_5_iddk_vddk_remand"
  | .chamberOrBamDecision             => "chamber_bam_bim_decision"
  | .doctrine                         => "tmk4721_m1_3_doctrine"

/-- Karar kimligini kaynak turunden ayiran norm etiketi olusturucusu: ayni kademedeki
    iki farkli karar (`decisionAId ≠ decisionBId`) catismada ayri `normA` / `normB`
    kimlikleri tasir. -/
def formatDecisionNormId (src : PrecedentSource) (decisionId : String) : String :=
  if decisionId.isEmpty then src.code else s!"{src.code}:{decisionId}"

/-- Iki karar referansinin kimlik iliskisi:
    - `identical`: ayni kaynak ve ayni bos-olmayan karar kimligi (ozdes karar; kendisiyle catisamaz).
    - `distinct`: farkli kaynak turleri veya ayni kaynakta farkli bos-olmayan karar kimlikleri.
    - `undeterminedSameSource`: ayni kaynak turu ama en az bir karar kimligi eksik (`""`),
      dolayisiyla iki farkli karar mi yoksa ozdes karar mi oldugu belirlenemez. -/
inductive DecisionPairIdentity where
  | identical
  | distinct
  | undeterminedSameSource
  deriving DecidableEq, Repr

/-- Iki karar referansini kaynak turu ve karar kimligi uzerinden siniflandirir. -/
def classifyDecisionPair (srcA : PrecedentSource) (idA : String)
    (srcB : PrecedentSource) (idB : String) : DecisionPairIdentity :=
  if srcA != srcB then
    .distinct
  else if idA.isEmpty || idB.isEmpty then
    .undeterminedSameSource
  else if idA == idB then
    .identical
  else
    .distinct

/-- Kaynagin genel baglayicilik hiyerarsisindeki basamagi (`AYM > IBK > somut bozma > ikna edici > doktrin`). -/
def precedentRank : PrecedentSource → Nat
  | .aymDecision                      => 4
  | .yargitayIbk                      => 3
  | .danistayIbk                      => 3
  | .yargitayHgkOrCgkSameCaseRemand   => 2
  | .danistayIddkOrVddkSameCaseRemand => 2
  | .yargitayHgkOrCgkGeneral          => 1
  | .danistayIddkOrVddkGeneral        => 1
  | .chamberOrBamDecision             => 1
  | .doctrine                         => 0

/-- Kesin genel baglayicilik yuklemi (`bindsTarget`):
    - `aymDecision`: tum 7 muhatap organi baglar (`2709 AY m. 153/6`).
    - `yargitayIbk`: yalniz `yargitayChamberOrAssembly` ve `judicialCourtAdliye` (`2797 m. 45/5`).
    - `danistayIbk`: yalniz `danistayChamberOrAssembly`, `adminCourt` ve `executiveAndAdministration`
      (`2575 m. 40/4`).
    - `yargitayHgkOrCgkSameCaseRemand`, `danistayIddkOrVddkSameCaseRemand`,
      `yargitayHgkOrCgkGeneral`, `danistayIddkOrVddkGeneral`, `chamberOrBamDecision`
      ve `doctrine` genel olarak hicbir organi baglamaz. -/
def bindsTarget : PrecedentSource → TargetOrgan → Bool
  | .aymDecision, _                           => true
  | .yargitayIbk, .yargitayChamberOrAssembly  => true
  | .yargitayIbk, .judicialCourtAdliye        => true
  | .yargitayIbk, _                           => false
  | .danistayIbk, .danistayChamberOrAssembly  => true
  | .danistayIbk, .adminCourt                 => true
  | .danistayIbk, .executiveAndAdministration => true
  | .danistayIbk, _                           => false
  | .yargitayHgkOrCgkSameCaseRemand, _        => false
  | .danistayIddkOrVddkSameCaseRemand, _      => false
  | .yargitayHgkOrCgkGeneral, _               => false
  | .danistayIddkOrVddkGeneral, _             => false
  | .chamberOrBamDecision, _                  => false
  | .doctrine, _                              => false

/-- Somut dava bozma baglayiciligi (`TriBool`):
    - `6100 HMK m. 373` / `5271 CMK m. 307`: `yargitayHgkOrCgkSameCaseRemand`, yalniz
      `judicialCourtAdliye` uzerinde ve yalniz bozulan ayni davada (`isSameRemandedCase = .yes`).
    - `2577 IYUK m. 50/5`: `danistayIddkOrVddkSameCaseRemand`, yalniz `adminCourt`
      uzerinde ve yalniz bozulan ayni davada (`isSameRemandedCase = .yes`).
    - Uygun bozma kaynagi ve mahkeme kolu ciftinde `isSameRemandedCase` degeri korunur
      (`.unknown` iken sessizce `.no` varsayilmaz); diger tum ciftlerde kesin `.no` doner. -/
def caseSpecificRemandOnly (src : PrecedentSource) (target : TargetOrgan)
    (isSameRemandedCase : TriBool) : TriBool :=
  match src, target with
  | .yargitayHgkOrCgkSameCaseRemand, .judicialCourtAdliye => isSameRemandedCase
  | .danistayIddkOrVddkSameCaseRemand, .adminCourt        => isSameRemandedCase
  | _, _                                                  => .no

/-- Somut dosya kosuluyla birlikte etkin baglayicilik (`TriBool`): genel baglayicilik (`.yes`)
    veya ayni davadaki bozmaya uyma yukumlulugu (`caseSpecificRemandOnly`). -/
def isEffectiveBinding (src : PrecedentSource) (target : TargetOrgan)
    (isSameRemandedCase : TriBool) : TriBool :=
  if bindsTarget src target then .yes
  else caseSpecificRemandOnly src target isSameRemandedCase

/-- `4721 TMK m. 1/3` anlaminda ikna edici yardimci kaynaklar (asla genel baglayici degildir). -/
def isPersuasiveAuxiliarySource : PrecedentSource → Bool
  | .yargitayHgkOrCgkGeneral   => true
  | .danistayIddkOrVddkGeneral => true
  | .chamberOrBamDecision      => true
  | .doctrine                  => true
  | _                          => false

/-- Baglayici bir ictihada uyulmamasinin kanuni ihlal kodu. -/
def bindingViolationCode : PrecedentSource → String
  | .aymDecision                      => "ay2709_m153_6_aym_kararina_uyulmadi"
  | .yargitayIbk                      => "yk2797_m45_5_yargitay_ibk_uyulmadi"
  | .danistayIbk                      => "dk2575_m40_4_danistay_ibk_uyulmadi"
  | .yargitayHgkOrCgkSameCaseRemand   => "hmk373_cmk307_somut_bozma_kararina_uyulmadi"
  | .danistayIddkOrVddkSameCaseRemand => "iyuk2577_m50_5_danistay_iddk_vddk_bozma_kararina_uyulmadi"
  | _                                 => "ictihat_baglayicilik_ihlali"

/-- Tekil ictihat uyum denetimi girdisi. Sonucu belirleyen olgusal alanlarin tamami
    guvenli varsayilan olarak `.unknown` tasir; karar kimligi varsayilani `""` olup
    `PrecedentConflictInput` ile tutarlidir. -/
structure PrecedentComplianceInput where
  /-- Kararin kaynak turunden bagimsiz tekil kimligi (orn. `"YIBK_2019_3"`). -/
  decisionId                : String := ""
  source                    : PrecedentSource
  target                    : TargetOrgan
  /-- `6100 HMK m. 373` / `5271 CMK m. 307` / `2577 IYUK m. 50/5`: uyusmazligin bozma
      kararina konu ayni dava dosyasi olup olmadigi (varsayilan `.unknown`). -/
  isSameRemandedCase        : TriBool := .unknown
  /-- `2797 m. 45/5` ("benzer hukuki konular"): farkli dosyalarda genel baglayici ictihadin
      benzer hukuki konu kapsamina girip girmedigi. -/
  sameLegalIssue            : TriBool := .unknown
  organFollowedPrecedent    : TriBool := .unknown
  /-- Kaynagin muhatap organ acisindan genel baglayici (`IBK`/`AYM` gibi) oldugu ileri suruluyor mu? -/
  claimedAsGenerallyBinding : Bool := false
  deriving DecidableEq, Repr

/-- Tekil ictihat uyum sonucu siniflandirmasi. -/
inductive PrecedentComplianceDisposition where
  | compliantWithBindingPrecedent
  | outsideBindingSubjectScope
  | persuasiveAuxiliaryOnly
  | defeatedBySuperiorPrecedent
  | contradictorySimultaneousCompliance
  | falseGeneralBindingClaim
  | disregardedBindingPrecedent
  | bindingScopeOrComplianceUndetermined
  deriving DecidableEq, Repr

/-- Tekil ictihat uyum sonucu. -/
structure PrecedentComplianceResult where
  disposition : PrecedentComplianceDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- Tekil ictihada uyum ve genel baglayicilik iddiasi denetleyicisi:
    - Genel baglayiciligi olmayan bir kaynagi genel baglayici ilan etmek her zaman `.viol`.
    - Genel baglayici kaynaklar (`AYM`, `Yargitay IBK`, `Danistay IBK`) once `sameLegalIssue`,
      ardindan `organFollowedPrecedent` uzerinden uc degerli denetlenir.
    - Somut dosya bozma kararlari (`HMK m. 373`, `CMK m. 307`, `IYUK m. 50/5`) ayni dava
      dosyasinda (`isSameRemandedCase = .yes`) `sameLegalIssue` sorgusundan bagimsiz olarak
      dogrudan baglayicidir; dosya kimligi belirsizse (`isSameRemandedCase = .unknown`)
      sessizce `.sat` uretilmez, `.undet` donulur. -/
def evalPrecedentCompliance (inp : PrecedentComplianceInput) : PrecedentComplianceResult :=
  if inp.claimedAsGenerallyBinding && !bindsTarget inp.source inp.target then
    { disposition := .falseGeneralBindingClaim
      verdict     := Verdict.mkViol "ictihat_genel_baglayicilik_iddiasi_gecersiz" }
  else if bindsTarget inp.source inp.target then
    match inp.sameLegalIssue with
    | .no =>
        { disposition := .outsideBindingSubjectScope
          verdict     := Verdict.mkSat }
    | .unknown =>
        { disposition := .bindingScopeOrComplianceUndetermined
          verdict     := Verdict.mkUndet
            (.openTexture (.custom "ictihat_benzer_hukuki_konu_siniri")) }
    | .yes =>
        match inp.organFollowedPrecedent with
        | .yes =>
            { disposition := .compliantWithBindingPrecedent
              verdict     := Verdict.mkSat }
        | .no =>
            { disposition := .disregardedBindingPrecedent
              verdict     := Verdict.mkViol (bindingViolationCode inp.source) }
        | .unknown =>
            { disposition := .bindingScopeOrComplianceUndetermined
              verdict     := Verdict.mkUndet (.missingFact "organ_precedent_compliance_unknown") }
  else
    match caseSpecificRemandOnly inp.source inp.target inp.isSameRemandedCase with
    | .yes =>
        match inp.organFollowedPrecedent with
        | .yes =>
            { disposition := .compliantWithBindingPrecedent
              verdict     := Verdict.mkSat }
        | .no =>
            { disposition := .disregardedBindingPrecedent
              verdict     := Verdict.mkViol (bindingViolationCode inp.source) }
        | .unknown =>
            { disposition := .bindingScopeOrComplianceUndetermined
              verdict     := Verdict.mkUndet (.missingFact "organ_precedent_compliance_unknown") }
    | .unknown =>
        { disposition := .bindingScopeOrComplianceUndetermined
          verdict     := Verdict.mkUndet (.missingFact "somut_bozma_ayni_dava_dosyasi_belirsiz") }
    | .no =>
        { disposition := .persuasiveAuxiliaryOnly
          verdict     := Verdict.mkSat }

/-- Iki ictihat arasindaki catismada organin secimi:
    - `followsA` / `followsB`: organ kararlardan birini uyguladi.
    - `unresolved`: organ catismayi acikca cozumsiz birakti (ustun baglayici varken `.viol`).
    - `unknown`: organin hangi yonde karar verdigi bilgisi eksik (`.undet`). -/
inductive ConflictResolutionChoice where
  | followsA
  | followsB
  | unresolved
  | unknown
  deriving DecidableEq, Repr

/-- Iki ictihat arasindaki catisma denetimi girdisi (`AYM` vs `IBK`, `IBK` vs `HGK`,
    esit kademeli iki `IBK` vb.). Tum sonucu belirleyen olgusal alanlar `.unknown`
    varsayilaniyla gelir; `decisionAId` ve `decisionBId` varsayilan olarak `""` olup
    `PrecedentComplianceInput.decisionId` ile tutarlidir. -/
structure PrecedentConflictInput where
  decisionAId              : String := ""
  decisionBId              : String := ""
  sourceA                  : PrecedentSource
  sourceB                  : PrecedentSource
  target                   : TargetOrgan
  isSameRemandedCase       : TriBool := .unknown
  /-- Her iki ictihadin yururlukte ve somut olaya uygulanabilir oldugu olgusu. -/
  bothInForceAndApplicable : TriBool := .unknown
  /-- `2797 m. 45/5` ("benzer hukuki konular"): iki ictihadin benzer hukuki konuya iliskin olmasi. -/
  sameLegalIssue           : TriBool := .unknown
  /-- Iki ictihadin yonergelerinin somut olayda birbiriyle bagdasmaz olup olmadigi. -/
  incompatibleDirectives   : TriBool := .unknown
  organChoice              : ConflictResolutionChoice := .unknown
  ctx                      : NormContext := ⟨"court", "apply_precedent", "methodology"⟩
  deriving DecidableEq, Repr

/-- Ictihat catismasi cozum sonucu siniflandirmasi. -/
inductive PrecedentConflictDisposition where
  | noConflict
  | superiorBindingApplied (winner : PrecedentSource)
  | subordinateOverSuperiorViolation (superior : PrecedentSource) (subordinate : PrecedentSource)
  | bindingOverNonBindingViolation (binding : PrecedentSource) (nonBinding : PrecedentSource)
  | bindingSourceIgnoredUnresolved (binding : PrecedentSource)
  | equalRankBindingCollision
  | persuasiveDivergenceAllowed
  | conflictScopeOrChoiceUndetermined
  deriving DecidableEq, Repr

/-- Ictihat catismasi sonucu. -/
structure PrecedentConflictResult where
  disposition : PrecedentConflictDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- Iki ictihat arasindaki catismayi yururluk/uygulanabilirlik, bagdasmazlik, benzer hukuki
    konu ve karar kimligi ayrimi kosullari saglandiktan sonra hiyerarsiye gore cozer:
    - `bothInForceAndApplicable`, `incompatibleDirectives` veya `sameLegalIssue` alanlarindan
      herhangi biri `.no` ise catisma yoktur (`.sat`); aksi halde herhangi biri `.unknown` ise
      hiyerarsi ustunlugu kurulmadan `.undet` donulur.
    - Ayni kaynak ve ayni bos-olmayan karar kimligine sahip ozdes karar kendisiyle catisamaz
      (`.noConflict`, `.sat`); ayni kaynakta en az bir kimlik eksikse `.undet` donulur.
    - Ustun baglayici (`AYM` > `IBK` > somut bozma) alt baglayiciya ustun gelir; alt ictihadin
      secilmesi veya catismanin acikca cozumsiz birakilmasi (`.unresolved`) `.viol`, secim
      bilgisinin eksik olmasi (`.unknown`) `.undet` uretir.
    - Esit kademede iki ayri baglayici ictihat (orn. celisen iki `Yargitay IBK`, iki `Danistay IBK`
      veya iki `AYM` karari) ayri `normA ≠ normB` kimlikleriyle `.conf` uretir.
    - Ikisi de `target` uzerinde baglayici degilse ikna edici gorus ayriligi (`.sat`) olusur. -/
def evalPrecedentConflict (inp : PrecedentConflictInput) : PrecedentConflictResult :=
  if inp.bothInForceAndApplicable == .no ||
     inp.incompatibleDirectives == .no ||
     inp.sameLegalIssue == .no then
    { disposition := .noConflict, verdict := Verdict.mkSat }
  else if inp.bothInForceAndApplicable == .unknown then
    { disposition := .conflictScopeOrChoiceUndetermined
      verdict     := Verdict.mkUndet (.missingFact "ictihat_yururluk_ve_uygulanabilirlik_belirsiz") }
  else if inp.incompatibleDirectives == .unknown then
    { disposition := .conflictScopeOrChoiceUndetermined
      verdict     := Verdict.mkUndet (.missingFact "ictihat_catismasi_bagdasmazlik_belirsiz") }
  else if inp.sameLegalIssue == .unknown then
    { disposition := .conflictScopeOrChoiceUndetermined
      verdict     := Verdict.mkUndet
        (.openTexture (.custom "ictihat_catismasi_benzer_hukuki_konu_belirsiz")) }
  else
    match classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId with
    | .identical =>
        { disposition := .noConflict, verdict := Verdict.mkSat }
    | .undeterminedSameSource =>
        { disposition := .conflictScopeOrChoiceUndetermined
          verdict     := Verdict.mkUndet (.missingFact "ayni_kaynak_karar_kimlikleri_belirsiz") }
    | .distinct =>
        let bindsA := isEffectiveBinding inp.sourceA inp.target inp.isSameRemandedCase
        let bindsB := isEffectiveBinding inp.sourceB inp.target inp.isSameRemandedCase
        match bindsA, bindsB with
        | .yes, .yes =>
            let rA := precedentRank inp.sourceA
            let rB := precedentRank inp.sourceB
            if rA > rB then
              match inp.organChoice with
              | .followsA =>
                  { disposition := .superiorBindingApplied inp.sourceA
                    verdict     := Verdict.mkSat }
              | .followsB =>
                  { disposition := .subordinateOverSuperiorViolation inp.sourceA inp.sourceB
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
              | .unresolved =>
                  { disposition := .bindingSourceIgnoredUnresolved inp.sourceA
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
              | .unknown =>
                  { disposition := .conflictScopeOrChoiceUndetermined
                    verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
            else if rB > rA then
              match inp.organChoice with
              | .followsB =>
                  { disposition := .superiorBindingApplied inp.sourceB
                    verdict     := Verdict.mkSat }
              | .followsA =>
                  { disposition := .subordinateOverSuperiorViolation inp.sourceB inp.sourceA
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
              | .unresolved =>
                  { disposition := .bindingSourceIgnoredUnresolved inp.sourceB
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
              | .unknown =>
                  { disposition := .conflictScopeOrChoiceUndetermined
                    verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
            else
              { disposition := .equalRankBindingCollision
                verdict     := Verdict.mkConf
                  { ctx   := inp.ctx
                    normA := formatDecisionNormId inp.sourceA inp.decisionAId
                    normB := formatDecisionNormId inp.sourceB inp.decisionBId } }
        | .yes, .no =>
            match inp.organChoice with
            | .followsA =>
                { disposition := .superiorBindingApplied inp.sourceA
                  verdict     := Verdict.mkSat }
            | .followsB =>
                { disposition := .bindingOverNonBindingViolation inp.sourceA inp.sourceB
                  verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
            | .unresolved =>
                { disposition := .bindingSourceIgnoredUnresolved inp.sourceA
                  verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
            | .unknown =>
                { disposition := .conflictScopeOrChoiceUndetermined
                  verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
        | .no, .yes =>
            match inp.organChoice with
            | .followsB =>
                { disposition := .superiorBindingApplied inp.sourceB
                  verdict     := Verdict.mkSat }
            | .followsA =>
                { disposition := .bindingOverNonBindingViolation inp.sourceB inp.sourceA
                  verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
            | .unresolved =>
                { disposition := .bindingSourceIgnoredUnresolved inp.sourceB
                  verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
            | .unknown =>
                { disposition := .conflictScopeOrChoiceUndetermined
                  verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
        | .yes, .unknown =>
            if precedentRank inp.sourceA > precedentRank inp.sourceB then
              match inp.organChoice with
              | .followsA =>
                  { disposition := .superiorBindingApplied inp.sourceA
                    verdict     := Verdict.mkSat }
              | .followsB =>
                  { disposition := .subordinateOverSuperiorViolation inp.sourceA inp.sourceB
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
              | .unresolved =>
                  { disposition := .bindingSourceIgnoredUnresolved inp.sourceA
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceA) }
              | .unknown =>
                  { disposition := .conflictScopeOrChoiceUndetermined
                    verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
            else
              { disposition := .conflictScopeOrChoiceUndetermined
                verdict     := Verdict.mkUndet (.missingFact "somut_bozma_ayni_dava_dosyasi_belirsiz") }
        | .unknown, .yes =>
            if precedentRank inp.sourceB > precedentRank inp.sourceA then
              match inp.organChoice with
              | .followsB =>
                  { disposition := .superiorBindingApplied inp.sourceB
                    verdict     := Verdict.mkSat }
              | .followsA =>
                  { disposition := .subordinateOverSuperiorViolation inp.sourceB inp.sourceA
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
              | .unresolved =>
                  { disposition := .bindingSourceIgnoredUnresolved inp.sourceB
                    verdict     := Verdict.mkViol (bindingViolationCode inp.sourceB) }
              | .unknown =>
                  { disposition := .conflictScopeOrChoiceUndetermined
                    verdict     := Verdict.mkUndet (.missingFact "organ_conflict_resolution_choice_unknown") }
            else
              { disposition := .conflictScopeOrChoiceUndetermined
                verdict     := Verdict.mkUndet (.missingFact "somut_bozma_ayni_dava_dosyasi_belirsiz") }
        | .no, .no =>
            { disposition := .persuasiveDivergenceAllowed
              verdict     := Verdict.mkSat }
        | .unknown, .no | .no, .unknown | .unknown, .unknown =>
            { disposition := .conflictScopeOrChoiceUndetermined
              verdict     := Verdict.mkUndet (.missingFact "somut_bozma_ayni_dava_dosyasi_belirsiz") }

/-! ### 3. Kanun boslugu (`TMK m. 1, 2/2, 4`, `TTK m. 1/2`), kanunilik (`TCK m. 2`, `AY m. 73/3-4`, `5326 m. 4/1-2`) -/

/-- Bosluk doldurma ve kiyas sinirlarinin degistigi hukuk alanlari. -/
inductive LegalField where
  /-- `4721 TMK m. 1, 2/2, 4`: genel ozel hukuk ve medeni hukuk rejimi. -/
  | civilPrivateLaw
  /-- `6102 TTK m. 1/2, m. 2`: ticaret hukuku (ticari hukum -> ticari orf-adet -> genel hukumler). -/
  | commercialLaw
  /-- `5237 TCK m. 2/1-3`, `2709 AY m. 38`: maddi ceza hukuku (suc, ceza ve guvenlik tedbiri kanuniligi). -/
  | criminalSubstantiveLaw
  /-- `2709 AY m. 73/3-4`: vergi, resim, harc ve benzeri mali yukumlulukler kanuniligi. -/
  | taxImpositionLaw
  /-- `5326 Kabahatler Kanunu m. 4/1-2`: idari yaptirimlar ve kabahatler hukuku
      (kanuni cerceve icinde fiil doldurma vs. yaptirimin turu, suresi ve miktarinda
      mutlak kanunilik ve kiyas yasagi). -/
  | adminSanctionLaw
  deriving DecidableEq, Repr

/-- Onundeki uyusmazlikta pozitif kanun metninin durumu. -/
inductive NormSituation where
  /-- `TMK m. 1/1`: sozuyle ve ozuyle uygulanabilir kanun hukmu mevcuttur. -/
  | applicableStatuteTextOrSpirit
  /-- Yasa geregi acik atif / kiyasen uygulama emri (bosluk degil, pozitif kanun emri). -/
  | statutoryCrossReference
  /-- Bilincli susma: yasa koyucu bilerek dislamis veya sinirli sayim yapmistir; bosluk yoktur. -/
  | qualifiedSilence
  /-- `TMK m. 4`: kural ici bosluk (hakime hukuka ve hakkaniyete gore takdir yetkisi birakilmistir). -/
  | intraLegemDiscretion
  /-- `2709 AY m. 73/4`: vergide muaflik, istisna, indirim ve oranlarda Cumhurbaskanina kanunla
      yetki verilmesi durumu (yargisal kural ici takdir degildir). -/
  | statutoryTaxDelegationM73_4
  /-- `5326 Kabahatler Kanunu m. 4/1`: kanunun kapsam ve kosullari bakimindan belirledigi
      cerceve kabahat hukmu. -/
  | statutoryFrameworkDelegationM4_1
  /-- `TMK m. 1/2`, `TTK m. 1/2`: gercek / acik kanun boslugu. -/
  | trueStatutoryGap
  /-- Acik doku: gercek bosluk mu yoksa bilincli susma mi oldugu henuz belirlenememistir. -/
  | gapStatusUnknown
  deriving DecidableEq, Repr

/-- Hakimin veya uygulayicinin onerdigi metodolojik islem. -/
inductive ProposedJudicialAction where
  | applyStatute
  | applyCustomaryLaw
  /-- `6102 TTK m. 1/2`: ticari hukum ve ticari orf-adet yokken genel ozel hukuk hukumlerini uygulama. -/
  | applyGeneralPrivateLawTtkM1_2
  | createJudgeMadeRule
  | applyEquityM4
  | applyAnalogy
  | applyExpansiveInterpretationWithinWording
  | applyExpansiveInterpretationCrossingIntoAnalogy
  | applyAdminRegulationAsCrime
  /-- `5326 Kabahatler Kanunu m. 4/1-2`: idarenin duzenleyici islemiyle kabahat fiili doldurma
      veya yaptirim belirleme eylemi. -/
  | applyMisdemeanorFrameworkRegulation
  /-- `2709 AY m. 73/4`: Cumhurbaskaninin kanuni yetki sinirinda muaflik/istisna/indirim/oran degisikligi. -/
  | applyPresidentialTaxDelegationM73_4
  | rejectClaimUnderQualifiedSilence
  | refuseEnforcementForAbuseOfRightM2
  deriving DecidableEq, Repr

/-- Ceza hukuku normunun kapsami (`5237 TCK m. 2/1-3`):
    suc/ceza ihdasi ve guvenlik tedbirleri mutlak kanunilik ve kiyas yasagina tabidir;
    sanik lehine hukuka uygunluk/kusurluluk sinirlamasi gercek bosluk kosuluyla doktrinde
    ayri tartisilir. -/
inductive CriminalProvisionScope where
  | crimeOrPenaltyNorm
  | securityMeasureNorm
  | favorableDefenseOrJustification
  deriving DecidableEq, Repr

/-- `5326 Kabahatler Kanunu m. 4/1-2` uyarinca idari duzenleyici islemin konusu:
    - `misdemeanorActDefinition`: kanuni cerceve icinde kabahat fiilinin icerigini doldurma (`m. 4/1`).
    - `misdemeanorSanctionTypeDurationAmount`: yaptirimin turu, suresi veya miktarini belirleme
      (`m. 4/2`, idari duzenlemeyle her zaman yasaktir). -/
inductive MisdemeanorRegulationTarget where
  | misdemeanorActDefinition
  | misdemeanorSanctionTypeDurationAmount
  deriving DecidableEq, Repr

/-- Kanun boslugu, hakkin kotuye kullanimi ve kanunilik degerlendirmesi girdisi.
    Sonucu belirleyen tum olgusal ve takdiri alanlar varsayilan olarak `.unknown` tasir. -/
structure GapMethodologyInput where
  field                                 : LegalField
  situation                             : NormSituation
  action                                : ProposedJudicialAction
  /-- `TMK m. 1/2` / `TTK m. 1/2`: gercek boslukta (ticari) orf ve adet hukukunun varligi. -/
  customaryLawExists                    : TriBool := .unknown
  /-- `6102 TTK m. 1/2`: ticari hukum ve ticari orf-adet yokken genel ozel hukuk hukumlerinin
      tuketilip tuketilmedigi (`.no`: uygulanabilir genel hukum mevcut; `.yes`: genel hukumde de yok). -/
  generalPrivateLawProvisionsExhausted  : TriBool := .unknown
  /-- `TMK m. 1/2-3`: hakimin koyacagi kuralin hukuk duzeniyle sistemik tutarliligi. -/
  judgeRuleSystemicConsistency          : TriBool := .unknown
  /-- `TMK m. 2/2`: hakkin acikca kotuye kullanilmasinin varligi. -/
  abuseOfRightM2                        : TriBool := .unknown
  /-- `TMK m. 4`: kural ici boslukta hukuka ve hakkaniyete uygunluk degerlendirmesi. -/
  equityAssessment                      : TriBool := .unknown
  /-- Genis yorumda kanun metninin lafiz sinirinin korunup korunmadigi. -/
  wordingBoundaryRespected              : TriBool := .unknown
  /-- Ceza hukukunda normun suc/ceza, guvenlik tedbiri mi yoksa sanik lehine savunma mi oldugu
      (varsayilan `none`: norm kapsami belirtilmeden sahte kesin sonuc uretilmez). -/
  criminalProvisionScope                : Option CriminalProvisionScope := none
  /-- Sanik lehine savunma normunda kiyas kosullarinin (benzerlik/oran) varligi. -/
  favorableDefenseAnalogyJustified      : TriBool := .unknown
  /-- `2709 AY m. 73/4` kosul 1: kanunla yetki verilmis mi? -/
  taxDelegationAuthorizedByStatute      : TriBool := .unknown
  /-- `2709 AY m. 73/4` kosul 2: yetkiyi Cumhurbaskani mi kullaniyor? -/
  taxDelegationActorIsPresident         : TriBool := .unknown
  /-- `2709 AY m. 73/4` kosul 3: degisiklik muaflik, istisna, indirim veya oranla mi sinirli? -/
  taxDelegationTargetPermittedM73_4     : TriBool := .unknown
  /-- `2709 AY m. 73/4` kosul 4: kanunun belirledigi alt ve ust sinirlar icinde mi? -/
  taxDelegationWithinStatutoryLimits    : TriBool := .unknown
  /-- `5326 KK m. 4/1-2`: idari duzenlemenin fiil doldurma mi yoksa yaptirim belirleme mi oldugu. -/
  misdemeanorRegulationTarget           : Option MisdemeanorRegulationTarget := none
  /-- `5326 KK m. 4/1`: kanunun kapsam ve kosullari belirleyen cerceve hukmu var mi? -/
  hasStatutoryFramework                 : TriBool := .unknown
  /-- `5326 KK m. 4/1`: islem idarenin genel ve duzenleyici islemi niteliginde mi? -/
  isGeneralRegulatoryAct                : TriBool := .unknown
  /-- `5326 KK m. 4/1`: duzenleme kanuni cerceve sinirlari icinde kaliyor mu? -/
  withinStatutoryFramework              : TriBool := .unknown
  /-- `5326 KK m. 4/2`: kabahat yaptiriminin turu, suresi ve miktari kanunla belirlenmis mi? -/
  sanctionSetByStatute                  : TriBool := .unknown
  /-- `5326 KK m. 4/1`: idari duzenleyici islemin cerceve doldurma niteliginde olup olmadigi
      (varsayilan `.unknown`: cerceve doldurma niteligi belirtilmeden sahte kesin sonuc uretilmez). -/
  actionIsFrameworkCompletion           : TriBool := .unknown
  deriving DecidableEq, Repr

/-- Metodoloji degerlendirme sonucu siniflandirmasi. -/
inductive GapMethodologyDisposition where
  | lawfulStatuteApplication
  | lawfulAbuseOfRightRefusalM2
  | lawfulQualifiedSilenceRejection
  | lawfulCustomaryGapFillingM1_2
  | lawfulCommercialGeneralProvisionsTtkM1_2
  | lawfulJudgeMadeRuleM1_2
  | lawfulPrivateLawAnalogyM1_2
  | lawfulEquityDiscretionM4
  | lawfulExpansiveInterpretationWithinWording
  | lawfulFavorableCriminalDefenseAnalogy
  | lawfulTaxDelegationM73_4
  | lawfulMisdemeanorFrameworkCompletionM4_1
  | prohibitedAbuseOfRightM2
  | prohibitedContraLegemOrWaterfallBreach
  | prohibitedQualifiedSilenceBreach
  | prohibitedCriminalLegalityOrAnalogyBar
  | prohibitedTaxLegalityBar
  | prohibitedAdminSanctionLegalityBar
  | undeterminedOpenTextureOrFact
  deriving DecidableEq, Repr

/-- Metodoloji degerlendirme sonucu. -/
structure GapMethodologyResult where
  disposition : GapMethodologyDisposition
  verdict     : Verdict
  deriving DecidableEq

/-- `4721 TMK m. 2/2` hakkin acikca kotuye kullanimi duzeltici engeli:
    ozel hukuk ve ticaret hukukunda bir hakkin korunmasina veya uygulanmasina yonelen
    tum dallarda (kanun, kanuni atif, orf-adet, genel hukumler, hakim hukuku, kiyas,
    hakkaniyet ve lafiz ici genis yorum) ortak olarak uygulanir.
    - `abuseOfRightM2 = .yes`: hakkin korunmasi asla `.sat` olmaz, `.viol` uretir.
    - `abuseOfRightM2 = .unknown`: sonuc asla `.sat` olmaz; taban `.viol` ise `.viol`
      korunur, degilse `.undet` donulur.
    - `abuseOfRightM2 = .no`: taban sonuc degismeden gecer. -/
def applyAbuseOfRightGuardM2 (abuse : TriBool) (base : GapMethodologyResult) :
    GapMethodologyResult :=
  match abuse with
  | .no => base
  | .yes =>
      match base.verdict.status with
      | .viol => base
      | _ =>
          { disposition := .prohibitedAbuseOfRightM2
            verdict     := Verdict.and base.verdict
              (Verdict.mkViol "tmk4721_m2_2_hakkin_acikca_kotuye_kullanimi_korunmaz") }
  | .unknown =>
      match base.verdict.status with
      | .viol => base
      | _ =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.and base.verdict
              (Verdict.mkUndet (.openTexture (.custom "tmk4721_m2_2_hakkin_kotuye_kullanimi_takdiri"))) }

/-- `4721 TMK m. 2/2`: hakkin acikca kotuye kullanimi nedeniyle korumanin reddi dalinin
    uc degerli ortak degerlendiricisi. -/
def evalAbuseOfRightRefusalM2 (abuse : TriBool) : GapMethodologyResult :=
  match abuse with
  | .yes =>
      { disposition := .lawfulAbuseOfRightRefusalM2
        verdict     := Verdict.mkSat }
  | .no =>
      { disposition := .prohibitedContraLegemOrWaterfallBreach
        verdict     := Verdict.mkViol "tmk4721_m2_2_kotuye_kullanim_olmadan_koruma_reddedilemez" }
  | .unknown =>
      { disposition := .undeterminedOpenTextureOrFact
        verdict     := Verdict.mkUndet
          (.openTexture (.custom "tmk4721_m2_2_hakkin_kotuye_kullanimi_takdiri")) }

/-- `4721 TMK m. 1, m. 2/2, m. 4` ve `6102 TTK m. 1/2, m. 2` ozel hukuk ile ticaret
    hukuku basamakli bosluk degerlendiricisi. -/
def evalPrivateOrCommercialLaw (inp : GapMethodologyInput) : GapMethodologyResult :=
  match inp.action with
  | .applyAdminRegulationAsCrime =>
      { disposition := .prohibitedContraLegemOrWaterfallBreach
        verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }
  | .applyMisdemeanorFrameworkRegulation =>
      { disposition := .prohibitedContraLegemOrWaterfallBreach
        verdict     := Verdict.mkViol "tmk4721_kabahat_cerceve_duzenlemesi_ozel_hukuk_kaynagi_degildir" }
  | .applyPresidentialTaxDelegationM73_4 =>
      { disposition := .prohibitedContraLegemOrWaterfallBreach
        verdict     := Verdict.mkViol "tmk4721_vergi_yetki_devri_ozel_hukuk_kaynagi_degildir" }
  | _ =>
      match inp.situation with
      | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedContraLegemOrWaterfallBreach
            verdict     := Verdict.mkViol "tmk4721_kamu_hukuku_yetki_devri_ozel_hukuk_bosluk_rejimi_degildir" }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "tmk4721_m1_bosluk_mu_bilincli_susma_mi_belirsiz")) }
      | .applicableStatuteTextOrSpirit =>
          match inp.action with
          | .applyStatute =>
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2
                { disposition := .lawfulStatuteApplication
                  verdict     := Verdict.mkSat }
          | .refuseEnforcementForAbuseOfRightM2 =>
              evalAbuseOfRightRefusalM2 inp.abuseOfRightM2
          | .applyExpansiveInterpretationWithinWording =>
              let base :=
                match inp.wordingBoundaryRespected with
                | .yes =>
                    { disposition := .lawfulExpansiveInterpretationWithinWording
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_1_yorumda_lafiz_siniri_asildi" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tmk4721_m1_1_lafiz_siniri_belirsiz")) }
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .applyCustomaryLaw =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_acik_kanun_varken_orf_adete_gidilemez" }
          | .applyGeneralPrivateLawTtkM1_2 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "ttk6102_m1_2_acik_hukum_varken_bosluk_basamagina_gidilemez" }
          | .createJudgeMadeRule =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_acik_kanun_varken_hakim_hukuk_yaratamaz" }
          | .applyEquityM4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_bosluk_olmadan_hakkaniyetle_kanun_asilamaz" }
          | .applyAnalogy =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_acik_kanun_varken_kiyasa_gidilemez" }
          | .applyExpansiveInterpretationCrossingIntoAnalogy =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_acik_kanun_varken_kiyasa_varan_yorum_yasak" }
          | .rejectClaimUnderQualifiedSilence =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_uygulanabilir_kanun_bilincli_susma_sayilamaz" }
          | .applyAdminRegulationAsCrime | .applyMisdemeanorFrameworkRegulation | .applyPresidentialTaxDelegationM73_4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }
      | .statutoryCrossReference =>
          match inp.action with
          | .applyStatute | .applyAnalogy =>
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2
                { disposition := .lawfulStatuteApplication
                  verdict     := Verdict.mkSat }
          | .refuseEnforcementForAbuseOfRightM2 =>
              evalAbuseOfRightRefusalM2 inp.abuseOfRightM2
          | .applyExpansiveInterpretationWithinWording =>
              let base :=
                match inp.wordingBoundaryRespected with
                | .yes =>
                    { disposition := .lawfulExpansiveInterpretationWithinWording
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_1_yorumda_lafiz_siniri_asildi" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tmk4721_m1_1_lafiz_siniri_belirsiz")) }
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .createJudgeMadeRule =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_kanuni_atif_bosluk_degildir_hakim_hukuk_yaratamaz" }
          | .applyCustomaryLaw =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_kanuni_atif_varken_orf_adete_gidilemez" }
          | .applyGeneralPrivateLawTtkM1_2 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "ttk6102_m1_2_kanuni_atif_varken_genel_hukum_bosluk_basamagina_gidilemez" }
          | .applyEquityM4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kanuni_atif_kural_ici_bosluk_degildir" }
          | .applyExpansiveInterpretationCrossingIntoAnalogy =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_kanuni_atif_siniri_asilamaz" }
          | .rejectClaimUnderQualifiedSilence =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_1_kanuni_atif_bilincli_susma_sayilamaz" }
          | .applyAdminRegulationAsCrime | .applyMisdemeanorFrameworkRegulation | .applyPresidentialTaxDelegationM73_4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }
      | .qualifiedSilence =>
          match inp.action with
          | .rejectClaimUnderQualifiedSilence =>
              { disposition := .lawfulQualifiedSilenceRejection
                verdict     := Verdict.mkSat }
          | .refuseEnforcementForAbuseOfRightM2 =>
              evalAbuseOfRightRefusalM2 inp.abuseOfRightM2
          | .createJudgeMadeRule =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susmada_hakim_hukuk_yaratamaz" }
          | .applyAnalogy =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susmada_kiyas_yapilamaz" }
          | .applyExpansiveInterpretationCrossingIntoAnalogy =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susmada_kiyasa_varan_yorum_yasak" }
          | .applyCustomaryLaw =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susmada_orf_adet_uygulanamaz" }
          | .applyGeneralPrivateLawTtkM1_2 =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "ttk6102_m1_2_bilincli_susmada_genel_hukumle_bosluk_doldurulamaz" }
          | .applyEquityM4 =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m4_bilincli_susmada_hakkaniyetle_bosluk_doldurulamaz" }
          | .applyStatute =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susmada_uygulanabilir_olumlu_hukum_yok" }
          | .applyExpansiveInterpretationWithinWording =>
              { disposition := .prohibitedQualifiedSilenceBreach
                verdict     := Verdict.mkViol "tmk4721_m1_bilincli_susma_genis_yorumla_asilamaz" }
          | .applyAdminRegulationAsCrime | .applyMisdemeanorFrameworkRegulation | .applyPresidentialTaxDelegationM73_4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }
      | .intraLegemDiscretion =>
          match inp.action with
          | .applyEquityM4 =>
              let base :=
                match inp.equityAssessment with
                | .yes =>
                    { disposition := .lawfulEquityDiscretionM4
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m4_hukuka_ve_hakkaniyete_aykiri_takdir" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tmk4721_m4_hukuka_ve_hakkaniyete_gore_takdir")) }
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .refuseEnforcementForAbuseOfRightM2 =>
              evalAbuseOfRightRefusalM2 inp.abuseOfRightM2
          | .createJudgeMadeRule =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_boslukta_genel_kural_degil_takdir_uygulanir" }
          | .applyCustomaryLaw =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_boslukta_orf_adete_degil_takdire_gidilir" }
          | .applyGeneralPrivateLawTtkM1_2 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_boslukta_takdir_yetkisi_uygulanir" }
          | .applyAnalogy | .applyExpansiveInterpretationCrossingIntoAnalogy =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_boslukta_kiyas_degil_hakkaniyet_uygulanir" }
          | .applyStatute | .applyExpansiveInterpretationWithinWording =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_boslukta_takdir_yetkisi_kullanilmalidir" }
          | .rejectClaimUnderQualifiedSilence =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m4_kural_ici_bosluk_bilincli_susma_sayilamaz" }
          | .applyAdminRegulationAsCrime | .applyMisdemeanorFrameworkRegulation | .applyPresidentialTaxDelegationM73_4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }
      | .trueStatutoryGap =>
          match inp.action with
          | .applyCustomaryLaw =>
              let base :=
                match inp.customaryLawExists with
                | .yes =>
                    { disposition := .lawfulCustomaryGapFillingM1_2
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_2_mevcut_olmayan_orf_adet_uygulanamaz" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.missingFact "tmk4721_m1_2_orf_ve_adet_varligi_belirsiz") }
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .applyGeneralPrivateLawTtkM1_2 =>
              if inp.field == .commercialLaw then
                let base :=
                  match inp.customaryLawExists with
                  | .yes =>
                      { disposition := .prohibitedContraLegemOrWaterfallBreach
                        verdict     := Verdict.mkViol "ttk6102_m1_2_ticari_orf_adet_varken_genel_hukumlere_gidilemez" }
                  | .unknown =>
                      { disposition := .undeterminedOpenTextureOrFact
                        verdict     := Verdict.mkUndet
                          (.missingFact "ttk6102_m1_2_ticari_orf_adet_varligi_belirsiz") }
                  | .no =>
                      match inp.generalPrivateLawProvisionsExhausted with
                      | .no =>
                          { disposition := .lawfulCommercialGeneralProvisionsTtkM1_2
                            verdict     := Verdict.mkSat }
                      | .yes =>
                          { disposition := .prohibitedContraLegemOrWaterfallBreach
                            verdict     := Verdict.mkViol "ttk6102_m1_2_uygulanabilir_genel_hukum_bulunmuyor" }
                      | .unknown =>
                          { disposition := .undeterminedOpenTextureOrFact
                            verdict     := Verdict.mkUndet
                              (.missingFact "ttk6102_m1_2_genel_hukum_varligi_belirsiz") }
                applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
              else
                { disposition := .prohibitedContraLegemOrWaterfallBreach
                  verdict     := Verdict.mkViol "ttk6102_m1_2_genel_hukum_basamagi_ticaret_hukukuna_ozgudur" }
          | .createJudgeMadeRule =>
              let evalConsistency : GapMethodologyResult :=
                match inp.judgeRuleSystemicConsistency with
                | .yes =>
                    { disposition := .lawfulJudgeMadeRuleM1_2
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_2_3_hakim_kurali_sistemik_tutarliliga_aykiri" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tmk4721_m1_2_3_hakim_hukuk_yaratma_tutarliligi")) }
              let base :=
                match inp.customaryLawExists with
                | .yes =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_2_orf_adet_varken_hakim_hukuk_yaratamaz" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.missingFact "tmk4721_m1_2_orf_adet_arastirilmadan_hukuk_yaratilamaz") }
                | .no =>
                    if inp.field == .commercialLaw then
                      match inp.generalPrivateLawProvisionsExhausted with
                      | .no =>
                          { disposition := .prohibitedContraLegemOrWaterfallBreach
                            verdict     := Verdict.mkViol "ttk6102_m1_2_genel_hukumler_tuketilmeden_hakim_hukuk_yaratamaz" }
                      | .unknown =>
                          { disposition := .undeterminedOpenTextureOrFact
                            verdict     := Verdict.mkUndet
                              (.missingFact "ttk6102_m1_2_genel_hukumler_arastirilmadi") }
                      | .yes => evalConsistency
                    else
                      evalConsistency
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .applyAnalogy =>
              let evalConsistency : GapMethodologyResult :=
                match inp.judgeRuleSystemicConsistency with
                | .yes =>
                    { disposition := .lawfulPrivateLawAnalogyM1_2
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_2_kiyas_sistemik_tutarliliga_aykiri" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tmk4721_m1_2_ozel_hukuk_kiyas_benzerlik_takdiri")) }
              let base :=
                match inp.customaryLawExists with
                | .yes =>
                    { disposition := .prohibitedContraLegemOrWaterfallBreach
                      verdict     := Verdict.mkViol "tmk4721_m1_2_orf_adet_varken_kiyasla_bosluk_doldurulamaz" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.missingFact "tmk4721_m1_2_orf_adet_arastirilmadan_kiyas_yapilamaz") }
                | .no =>
                    if inp.field == .commercialLaw then
                      match inp.generalPrivateLawProvisionsExhausted with
                      | .no =>
                          { disposition := .prohibitedContraLegemOrWaterfallBreach
                            verdict     := Verdict.mkViol "ttk6102_m1_2_genel_hukumler_tuketilmeden_kiyasa_gidilemez" }
                      | .unknown =>
                          { disposition := .undeterminedOpenTextureOrFact
                            verdict     := Verdict.mkUndet
                              (.missingFact "ttk6102_m1_2_genel_hukumler_arastirilmadi") }
                      | .yes => evalConsistency
                    else
                      evalConsistency
              applyAbuseOfRightGuardM2 inp.abuseOfRightM2 base
          | .refuseEnforcementForAbuseOfRightM2 =>
              evalAbuseOfRightRefusalM2 inp.abuseOfRightM2
          | .applyStatute =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_2_gercek_boslukta_dogrudan_kanun_hukmu_yok" }
          | .rejectClaimUnderQualifiedSilence =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_2_gercek_boslukta_ihkaki_haktan_imtina_edilemez" }
          | .applyEquityM4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_2_gercek_boslukta_once_m1_2_siralamasi_uygulanir" }
          | .applyExpansiveInterpretationWithinWording =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_2_gercek_bosluk_lafiz_ici_yorumla_giderilemez" }
          | .applyExpansiveInterpretationCrossingIntoAnalogy =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_m1_2_ortulu_kiyas_yerine_acik_bosluk_doldurma_gerekir" }
          | .applyAdminRegulationAsCrime | .applyMisdemeanorFrameworkRegulation | .applyPresidentialTaxDelegationM73_4 =>
              { disposition := .prohibitedContraLegemOrWaterfallBreach
                verdict     := Verdict.mkViol "tmk4721_idari_duzenlemeyle_suc_veya_kanuna_aykiri_kural_yasak" }

/-- `5237 TCK m. 2/1-3` ve `2709 AY m. 38` ceza hukuku kaynak kanuniligi ve kiyas yasagi
    degerlendiricisi. Suc, ceza ve guvenlik tedbirlerinin tamami kanunilik ve kiyas yasagi
    kapsamindadir; sanik lehine savunma kiyasi yalniz gercek bosluk (`trueStatutoryGap`)
    varliginda ve ilgili yorumsal okuma altinda `.sat` uretebilir. -/
def evalCriminalSubstantiveLaw (r : MethodologyReading) (inp : GapMethodologyInput) :
    GapMethodologyResult :=
  match inp.action with
  | .applyAdminRegulationAsCrime =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_2_idari_duzenleyici_islemle_suc_ve_ceza_yasagi" }
  | .applyMisdemeanorFrameworkRegulation =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_2_cerceve_idari_duzenlemeyle_suc_veya_guvenlik_tedbiri_yasagi" }
  | .applyPresidentialTaxDelegationM73_4 =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_vergi_yetki_devri_ceza_kaynagi_olamaz" }
  | .applyGeneralPrivateLawTtkM1_2 =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_1_ticaret_bosluk_basamagi_ceza_hukukunda_uygulanmaz" }
  | .applyExpansiveInterpretationCrossingIntoAnalogy =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_3_kiyasa_yol_acan_genis_yorum_yasagi" }
  | .applyAnalogy =>
      match inp.criminalProvisionScope with
      | some .crimeOrPenaltyNorm =>
          { disposition := .prohibitedCriminalLegalityOrAnalogyBar
            verdict     := Verdict.mkViol "tck5237_m2_3_suc_ve_ceza_kiyas_yasagi" }
      | some .securityMeasureNorm =>
          { disposition := .prohibitedCriminalLegalityOrAnalogyBar
            verdict     := Verdict.mkViol "tck5237_m2_1_3_guvenlik_tedbiri_kiyas_yasagi" }
      | some .favorableDefenseOrJustification =>
          if r.allowFavorableCriminalAnalogyInLimitingDefenses then
            match inp.situation with
            | .trueStatutoryGap =>
                match inp.favorableDefenseAnalogyJustified with
                | .yes =>
                    { disposition := .lawfulFavorableCriminalDefenseAnalogy
                      verdict     := Verdict.mkSat }
                | .no =>
                    { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                      verdict     := Verdict.mkViol "tck5237_sanik_lehine_kiyas_benzerlik_kosulu_yok" }
                | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet
                        (.openTexture (.custom "tck5237_sanik_lehine_kiyas_benzerlik_takdiri")) }
            | .gapStatusUnknown =>
                { disposition := .undeterminedOpenTextureOrFact
                  verdict     := Verdict.mkUndet
                    (.openTexture (.custom "tck5237_sanik_lehine_kiyas_bosluk_varligi_belirsiz")) }
            | .qualifiedSilence =>
                { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                  verdict     := Verdict.mkViol "tck5237_sanik_lehine_kiyas_bilincli_susmada_uygulanamaz" }
            | .applicableStatuteTextOrSpirit =>
                { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                  verdict     := Verdict.mkViol "tck5237_acik_kanun_varken_sanik_lehine_kiyasa_gidilemez" }
            | .statutoryCrossReference | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
                { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                  verdict     := Verdict.mkViol "tck5237_gercek_bosluk_olmadan_sanik_lehine_kiyas_yapilamaz" }
          else
            { disposition := .prohibitedCriminalLegalityOrAnalogyBar
              verdict     := Verdict.mkViol "tck5237_m2_3_kati_metincilik_sanik_lehine_kiyas_kapali" }
      | none =>
          if !r.allowFavorableCriminalAnalogyInLimitingDefenses then
            { disposition := .prohibitedCriminalLegalityOrAnalogyBar
              verdict     := Verdict.mkViol "tck5237_m2_3_kati_metincilik_tum_kapsamlarda_kiyas_yasagi" }
          else
            match inp.situation with
            | .trueStatutoryGap =>
                match inp.favorableDefenseAnalogyJustified with
                | .no =>
                    { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                      verdict     := Verdict.mkViol "tck5237_m2_3_kiyas_kosulu_yok" }
                | .yes | .unknown =>
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet (.missingFact "tck5237_norm_kapsami_belirsiz") }
            | .gapStatusUnknown =>
                { disposition := .undeterminedOpenTextureOrFact
                  verdict     := Verdict.mkUndet (.missingFact "tck5237_norm_kapsami_belirsiz") }
            | .qualifiedSilence | .applicableStatuteTextOrSpirit | .statutoryCrossReference
              | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
                { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                  verdict     := Verdict.mkViol "tck5237_gercek_bosluk_olmadan_kiyas_yapilamaz" }
  | .applyCustomaryLaw =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_1_orf_ve_adetle_suc_ceza_guvenlik_tedbiri_yasagi" }
  | .createJudgeMadeRule =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_1_hakim_hukuk_yaratmasiyla_suc_ceza_guvenlik_tedbiri_yasagi" }
  | .applyEquityM4 =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_1_hakkaniyetle_suc_ceza_guvenlik_tedbiri_olusturulamaz" }
  | .refuseEnforcementForAbuseOfRightM2 =>
      { disposition := .prohibitedCriminalLegalityOrAnalogyBar
        verdict     := Verdict.mkViol "tck5237_m2_tmk_m2_ceza_kanuniligi_yerine_gecmez" }
  | .applyExpansiveInterpretationWithinWording =>
      match inp.wordingBoundaryRespected with
      | .no =>
          { disposition := .prohibitedCriminalLegalityOrAnalogyBar
            verdict     := Verdict.mkViol "tck5237_m2_3_lafiz_siniri_asildi" }
      | .unknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "tck5237_m2_3_lafiz_siniri_belirsiz")) }
      | .yes =>
          match inp.situation with
          | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
              match inp.criminalProvisionScope with
              | some .favorableDefenseOrJustification =>
                  { disposition := .lawfulExpansiveInterpretationWithinWording
                    verdict     := Verdict.mkSat }
              | some .crimeOrPenaltyNorm | some .securityMeasureNorm =>
                  if r.allowCriminalExpansiveInterpretationWithinWording then
                    { disposition := .lawfulExpansiveInterpretationWithinWording
                      verdict     := Verdict.mkSat }
                  else
                    { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                      verdict     := Verdict.mkViol "tck5237_m2_3_dar_lafzi_okuma_genis_yorum_red" }
              | none =>
                  if r.allowCriminalExpansiveInterpretationWithinWording then
                    { disposition := .lawfulExpansiveInterpretationWithinWording
                      verdict     := Verdict.mkSat }
                  else
                    { disposition := .undeterminedOpenTextureOrFact
                      verdict     := Verdict.mkUndet (.missingFact "tck5237_norm_kapsami_belirsiz") }
          | .gapStatusUnknown =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.mkUndet
                  (.openTexture (.custom "tck5237_m2_tipiklik_siniri_belirsiz")) }
          | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
              { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                verdict     := Verdict.mkViol "tck5237_m2_1_boslukta_genis_yorumla_suc_olusturulamaz" }
  | .applyStatute =>
      match inp.situation with
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
          { disposition := .lawfulStatuteApplication
            verdict     := Verdict.mkSat }
      | .intraLegemDiscretion =>
          match inp.equityAssessment with
          | .yes =>
              { disposition := .lawfulStatuteApplication
                verdict     := Verdict.mkSat }
          | .no =>
              { disposition := .prohibitedCriminalLegalityOrAnalogyBar
                verdict     := Verdict.mkViol "tck5237_kanuni_takdir_siniri_asildi" }
          | .unknown =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.mkUndet
                  (.openTexture (.custom "tck5237_kanuni_takdir_siniri_degerlendirmesi")) }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "tck5237_m2_kanuni_tipiklik_belirsiz")) }
      | .qualifiedSilence | .trueStatutoryGap | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedCriminalLegalityOrAnalogyBar
            verdict     := Verdict.mkViol "tck5237_m2_1_kanunda_acik_hukum_olmadan_cezalandirilamaz" }
  | .rejectClaimUnderQualifiedSilence =>
      match inp.situation with
      | .qualifiedSilence | .trueStatutoryGap =>
          { disposition := .lawfulQualifiedSilenceRejection
            verdict     := Verdict.mkSat }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "tck5237_m2_tipiklik_bosluk_ayrimi_belirsiz")) }
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedCriminalLegalityOrAnalogyBar
            verdict     := Verdict.mkViol "tck5237_acik_kanun_hukmu_uygulanmali" }

/-- `2709 AY m. 73/4` Cumhurbaskani vergi yetki devri dort kosul denetleyicisi:
    1. Kanunla yetki verilmis olmasi (`taxDelegationAuthorizedByStatute`),
    2. Yetkiyi Cumhurbaskaninin kullanmasi (`taxDelegationActorIsPresident`),
    3. Konunun muaflik, istisna, indirim veya oranla sinirli olmasi (`taxDelegationTargetPermittedM73_4`),
    4. Kanunun belirledigi alt ve ust sinirlar icinde kalinmasi (`taxDelegationWithinStatutoryLimits`).
    Yalniz dordu birden `.yes` ise `.sat`; herhangi biri `.no` ise `.viol`; aksi halde
    herhangi biri `.unknown` ise `.undet` doner. -/
def evalTaxDelegationM73_4 (inp : GapMethodologyInput) : GapMethodologyResult :=
  let vAuth :=
    triToGroundVerdict "ay2709_m73_4_kanuni_yetki_belirsiz"
      "ay2709_m73_4_kanunla_verilmis_yetki_yok"
      inp.taxDelegationAuthorizedByStatute
  let vPres :=
    triToGroundVerdict "ay2709_m73_4_yetkili_organ_belirsiz"
      "ay2709_m73_4_yetki_yalniz_cumhurbaskanina_aittir"
      inp.taxDelegationActorIsPresident
  let vTarget :=
    match inp.taxDelegationTargetPermittedM73_4 with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "ay2709_m73_4_yalniz_muaflik_istisna_indirim_oran_degistirilebilir"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "ay2709_m73_4_konu_siniri_belirsiz"))
  let vLimits :=
    triToGroundVerdict "ay2709_m73_4_kanuni_alt_ust_sinir_belirsiz"
      "ay2709_m73_4_kanuni_alt_ust_sinir_asildi"
      inp.taxDelegationWithinStatutoryLimits
  let vAll := Verdict.andAll [vAuth, vPres, vTarget, vLimits]
  match vAll.status with
  | .sat  => { disposition := .lawfulTaxDelegationM73_4, verdict := vAll }
  | .viol => { disposition := .prohibitedTaxLegalityBar, verdict := vAll }
  | _     => { disposition := .undeterminedOpenTextureOrFact, verdict := vAll }

/-- `2709 AY m. 73/3-4` verginin kanuniligi degerlendiricisi:
    - Kiyasla, orf-adetle, hakim hukukuyla, hakkaniyetle, yargisal `intraLegemDiscretion` ile
      veya `AY m. 73/4` kosullari disinda idari duzenlemeyle vergi konulamaz/degistirilemez.
    - Cumhurbaskaninin vergi oran/istisna/muaflik/indirim degisikligi yalniz
      `NormSituation.statutoryTaxDelegationM73_4` durumunda ve dort anayasal kosulun tamami
      saglandiginda `.sat` uretir. -/
def evalTaxImpositionLaw (inp : GapMethodologyInput) : GapMethodologyResult :=
  match inp.action with
  | .applyAnalogy =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_vergi_kiyas_yasagi" }
  | .applyExpansiveInterpretationCrossingIntoAnalogy =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_kiyasa_varan_vergi_yorumu_yasagi" }
  | .applyAdminRegulationAsCrime =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_kanunsuz_idari_duzenlemeyle_vergi_yasagi" }
  | .applyMisdemeanorFrameworkRegulation =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_kabahat_cerceve_duzenlemesiyle_vergi_konulamaz" }
  | .applyCustomaryLaw =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_orf_adetle_vergi_konulamaz" }
  | .applyGeneralPrivateLawTtkM1_2 =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_genel_ozel_hukumle_vergi_konulamaz" }
  | .createJudgeMadeRule =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_hakim_hukuk_yaratmasiyla_vergi_konulamaz" }
  | .applyEquityM4 =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_hakkaniyetle_vergi_konulamaz" }
  | .refuseEnforcementForAbuseOfRightM2 =>
      { disposition := .prohibitedTaxLegalityBar
        verdict     := Verdict.mkViol "ay2709_m73_3_tmk_m2_vergi_kanuniligi_yerine_gecmez" }
  | .applyPresidentialTaxDelegationM73_4 =>
      match inp.situation with
      | .statutoryTaxDelegationM73_4 =>
          evalTaxDelegationM73_4 inp
      | .gapStatusUnknown =>
          let res := evalTaxDelegationM73_4 inp
          match res.verdict.status with
          | .viol => res
          | _ =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.and res.verdict
                  (Verdict.mkUndet (.openTexture (.custom "ay2709_m73_4_yetki_durumu_belirsiz"))) }
      | .intraLegemDiscretion | .applicableStatuteTextOrSpirit | .statutoryCrossReference
        | .qualifiedSilence | .trueStatutoryGap | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedTaxLegalityBar
            verdict     := Verdict.mkViol "ay2709_m73_4_kanuni_vergi_yetki_devri_durumu_mevcut_degil" }
  | .applyExpansiveInterpretationWithinWording =>
      match inp.wordingBoundaryRespected with
      | .no =>
          { disposition := .prohibitedTaxLegalityBar
            verdict     := Verdict.mkViol "ay2709_m73_3_vergi_lafiz_siniri_asildi" }
      | .unknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "ay2709_m73_3_vergi_lafiz_siniri_belirsiz")) }
      | .yes =>
          match inp.situation with
          | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
              { disposition := .lawfulExpansiveInterpretationWithinWording
                verdict     := Verdict.mkSat }
          | .gapStatusUnknown =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.mkUndet
                  (.openTexture (.custom "ay2709_m73_3_vergi_kapsam_belirsiz")) }
          | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion
            | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
              { disposition := .prohibitedTaxLegalityBar
                verdict     := Verdict.mkViol "ay2709_m73_3_boslukta_yorumla_vergi_konulamaz" }
  | .applyStatute =>
      match inp.situation with
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
          { disposition := .lawfulStatuteApplication
            verdict     := Verdict.mkSat }
      | .statutoryTaxDelegationM73_4 =>
          evalTaxDelegationM73_4 inp
      | .intraLegemDiscretion =>
          { disposition := .prohibitedTaxLegalityBar
            verdict     := Verdict.mkViol "ay2709_m73_3_yargisal_kural_ici_takdirle_vergi_degistirilemez" }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "ay2709_m73_3_vergi_doguran_olay_belirsiz")) }
      | .qualifiedSilence | .trueStatutoryGap | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedTaxLegalityBar
            verdict     := Verdict.mkViol "ay2709_m73_3_vergi_doguran_kanun_hukmu_yok" }
  | .rejectClaimUnderQualifiedSilence =>
      match inp.situation with
      | .qualifiedSilence | .trueStatutoryGap =>
          { disposition := .lawfulQualifiedSilenceRejection
            verdict     := Verdict.mkSat }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "ay2709_m73_3_vergi_bosluk_ayrimi_belirsiz")) }
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference | .intraLegemDiscretion
        | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedTaxLegalityBar
            verdict     := Verdict.mkViol "ay2709_m73_3_acik_vergi_kanunu_uygulanmali" }

/-- `5326 Kabahatler Kanunu m. 4/1-2` cerceve duzenleme ve yaptirim kanuniligi denetleyicisi:
    - `misdemeanorSanctionTypeDurationAmount` (`m. 4/2`): yaptirimin turu, suresi veya
      miktarinin idari duzenlemeyle belirlenmesi her zaman `.viol`.
    - `misdemeanorActDefinition` (`m. 4/1`): fiilin idarenin genel ve duzenleyici islemiyle
      kanuni cerceve icinde doldurulmasi ve yaptirimin kanunla belirlenmis olmasi halinde
      (dort oncul `.yes` + uygun cerceve durumu) `.sat`; herhangi bir oncul `.no` ise `.viol`;
      aksi halde herhangi biri `.unknown` ise `.undet`. -/
def evalMisdemeanorFrameworkM4 (inp : GapMethodologyInput) : GapMethodologyResult :=
  let vFramework :=
    triToGroundVerdict "kk5326_m4_1_kanuni_cerceve_belirsiz"
      "kk5326_m4_1_kanuni_cerceve_olmadan_kabahat_olusturulamaz"
      inp.hasStatutoryFramework
  let vGeneralReg :=
    triToGroundVerdict "kk5326_m4_1_genel_duzenleyici_islem_belirsiz"
      "kk5326_m4_1_genel_ve_duzenleyici_islem_sarti_yok"
      inp.isGeneralRegulatoryAct
  let vWithin :=
    match inp.withinStatutoryFramework with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "kk5326_m4_1_kanuni_cerceve_siniri_asildi"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "kk5326_m4_1_cerceve_uygunluk_takdiri"))
  let vSanction :=
    triToGroundVerdict "kk5326_m4_2_yaptirim_kanuniligi_belirsiz"
      "kk5326_m4_2_yaptirim_turu_suresi_miktari_kanunla_belirlenmemis"
      inp.sanctionSetByStatute
  match inp.misdemeanorRegulationTarget with
  | some .misdemeanorSanctionTypeDurationAmount =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_2_idari_duzenlemeyle_yaptirim_turu_suresi_miktari_konulamaz" }
  | none =>
      let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
      let vSit :=
        match inp.situation with
        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
            Verdict.and vAll
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
        | _ => vAll
      match vSit.status with
      | .viol =>
          { disposition := .prohibitedAdminSanctionLegalityBar
            verdict     := vSit }
      | _ =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.and vSit
              (Verdict.mkUndet (.missingFact "kk5326_m4_duzenleme_konusu_belirsiz")) }
  | some .misdemeanorActDefinition =>
      let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
      match inp.situation with
      | .statutoryFrameworkDelegationM4_1 | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
          match vAll.status with
          | .sat =>
              { disposition := .lawfulMisdemeanorFrameworkCompletionM4_1
                verdict     := vAll }
          | .viol =>
              { disposition := .prohibitedAdminSanctionLegalityBar
                verdict     := vAll }
          | _ =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := vAll }
      | .gapStatusUnknown =>
          match vAll.status with
          | .viol =>
              { disposition := .prohibitedAdminSanctionLegalityBar
                verdict     := vAll }
          | _ =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.and vAll
                  (Verdict.mkUndet (.openTexture (.custom "kk5326_m4_cerceve_durumu_belirsiz"))) }
      | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
          { disposition := .prohibitedAdminSanctionLegalityBar
            verdict     := Verdict.and vAll
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz") }

/-- `5326 Kabahatler Kanunu m. 4/2` yaptirim kanuniligi koruyucusu:
    idari yaptirim uygulayan tum dallarda (`applyStatute`, lafiz ici genis yorum,
    kanuni takdir) yaptirimin turu, suresi ve miktarinin kanunla belirlenmis olmasi
    (`sanctionSetByStatute`) zorunludur:
    - `.no`: taban sonuc ne olursa olsun kesin `.viol` uretir.
    - `.unknown`: taban `.viol` ise `.viol` korunur; aksi halde celiskisiz `.undet`
      (`kk5326_m4_2_yaptirim_kanuniligi_belirsiz`) donulur.
    - `.yes`: taban sonuc degismeden gecer. -/
def applySanctionLegalityGuardM4_2 (sanctionSetByStatute : TriBool)
    (base : GapMethodologyResult) : GapMethodologyResult :=
  match sanctionSetByStatute with
  | .yes => base
  | .no =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.and base.verdict
          (Verdict.mkViol "kk5326_m4_2_yaptirim_turu_suresi_miktari_kanunla_belirlenmemis") }
  | .unknown =>
      match base.verdict.status with
      | .viol => base
      | _ =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.and base.verdict
              (Verdict.mkUndet (.missingFact "kk5326_m4_2_yaptirim_kanuniligi_belirsiz")) }

/-- `5326 Kabahatler Kanunu m. 4/1-2` idari yaptirim kanuniligi degerlendiricisi:
    - Kabahat ve yaptirimda kiyas, kiyasa varan yorum, orf-adet, hakim hukuk yaratmasi ve
      idari duzenlemeyle yaptirim turu/suresi/miktari koyma (`m. 4/2`) her zaman yasaktir.
    - `5326 m. 4/2` uyarinca idari yaptirim uygulayan tum dallarda (`applyStatute`, lafiz ici
      genis yorum, kanuni takdir, cerceve duzenleme) `sanctionSetByStatute = .no` ise kesin
      `.viol`, `.unknown` ise asla `.sat` uretilmez (baska ihlal yoksa `.undet`).
      Yaptirim talebinin kanuni dayanak yoklugu nedeniyle reddi (`rejectClaimUnderQualifiedSilence`)
      yaptirim koymadigi icin bu yasaga aykiri degildir.
    - Kanunun belirledigi cerceve hukmun iceriginin idarenin genel ve duzenleyici islemiyle
      doldurulmasi (`m. 4/1`) `evalMisdemeanorFrameworkM4` uzerinden denetlenir.
    - Lafiz siniri icinde genis yorum (`applyExpansiveInterpretationWithinWording`),
      `adminSanctionExpansiveBridgePremiseKind` (`.interpretive`) koprusu uyarinca
      `r.allowCriminalExpansiveInterpretationWithinWording` koordinatiyla degerlendirilir. -/
def evalAdminSanctionLaw (r : MethodologyReading) (inp : GapMethodologyInput) :
    GapMethodologyResult :=
  match inp.action with
  | .applyAnalogy =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_kabahatte_kiyas_yasagi" }
  | .applyExpansiveInterpretationCrossingIntoAnalogy =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_kabahatte_kiyasa_varan_genis_yorum_yasagi" }
  | .applyAdminRegulationAsCrime =>
      match inp.actionIsFrameworkCompletion with
      | .yes => evalMisdemeanorFrameworkM4 inp
      | .no =>
          { disposition := .prohibitedAdminSanctionLegalityBar
            verdict     := Verdict.mkViol "kk5326_m4_2_idari_duzenlemeyle_kabahat_veya_yaptirim_konulamaz" }
      | .unknown =>
          let res := evalMisdemeanorFrameworkM4 inp
          match res.verdict.status with
          | .viol => res
          | _ =>
              { disposition := .undeterminedOpenTextureOrFact
                verdict     := Verdict.and res.verdict
                  (Verdict.mkUndet (.missingFact "kk5326_m4_cerceve_doldurma_niteligi_belirsiz")) }
  | .applyMisdemeanorFrameworkRegulation =>
      evalMisdemeanorFrameworkM4 inp
  | .applyPresidentialTaxDelegationM73_4 =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_vergi_yetki_devri_kabahat_kaynagi_olamaz" }
  | .applyCustomaryLaw =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_orf_adetle_kabahat_olusturulamaz" }
  | .applyGeneralPrivateLawTtkM1_2 =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_genel_ozel_hukumle_kabahat_olusturulamaz" }
  | .createJudgeMadeRule =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_hakim_hukuk_yaratmasiyla_kabahat_olusturulamaz" }
  | .applyEquityM4 =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_hakkaniyetle_kabahat_olusturulamaz" }
  | .refuseEnforcementForAbuseOfRightM2 =>
      { disposition := .prohibitedAdminSanctionLegalityBar
        verdict     := Verdict.mkViol "kk5326_m4_tmk_m2_idari_yaptirim_kanuniligi_yerine_gecmez" }
  | .applyExpansiveInterpretationWithinWording =>
      let base :=
        match inp.wordingBoundaryRespected with
        | .no =>
            { disposition := .prohibitedAdminSanctionLegalityBar
              verdict     := Verdict.mkViol "kk5326_m4_lafiz_siniri_asildi" }
        | .unknown =>
            { disposition := .undeterminedOpenTextureOrFact
              verdict     := Verdict.mkUndet
                (.openTexture (.custom "kk5326_m4_lafiz_siniri_belirsiz")) }
        | .yes =>
            match inp.situation with
            | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
                if r.allowCriminalExpansiveInterpretationWithinWording then
                  { disposition := .lawfulExpansiveInterpretationWithinWording
                    verdict     := Verdict.mkSat }
                else
                  { disposition := .prohibitedAdminSanctionLegalityBar
                    verdict     := Verdict.mkViol "kk5326_m4_dar_lafzi_okuma_genis_yorum_red" }
            | .gapStatusUnknown =>
                { disposition := .undeterminedOpenTextureOrFact
                  verdict     := Verdict.mkUndet
                    (.openTexture (.custom "kk5326_m4_tipiklik_siniri_belirsiz")) }
            | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion
              | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
                { disposition := .prohibitedAdminSanctionLegalityBar
                  verdict     := Verdict.mkViol "kk5326_m4_boslukta_genis_yorumla_kabahat_olusturulamaz" }
      applySanctionLegalityGuardM4_2 inp.sanctionSetByStatute base
  | .applyStatute =>
      match inp.situation with
      | .statutoryFrameworkDelegationM4_1 =>
          evalMisdemeanorFrameworkM4 inp
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
          applySanctionLegalityGuardM4_2 inp.sanctionSetByStatute
            { disposition := .lawfulStatuteApplication
              verdict     := Verdict.mkSat }
      | .intraLegemDiscretion =>
          let base :=
            match inp.equityAssessment with
            | .yes =>
                { disposition := .lawfulStatuteApplication
                  verdict     := Verdict.mkSat }
            | .no =>
                { disposition := .prohibitedAdminSanctionLegalityBar
                  verdict     := Verdict.mkViol "kk5326_kanuni_takdir_siniri_asildi" }
            | .unknown =>
                { disposition := .undeterminedOpenTextureOrFact
                  verdict     := Verdict.mkUndet
                    (.openTexture (.custom "kk5326_kanuni_takdir_siniri_degerlendirmesi")) }
          applySanctionLegalityGuardM4_2 inp.sanctionSetByStatute base
      | .gapStatusUnknown =>
          applySanctionLegalityGuardM4_2 inp.sanctionSetByStatute
            { disposition := .undeterminedOpenTextureOrFact
              verdict     := Verdict.mkUndet
                (.openTexture (.custom "kk5326_m4_kanuni_tipiklik_belirsiz")) }
      | .qualifiedSilence | .trueStatutoryGap | .statutoryTaxDelegationM73_4 =>
          applySanctionLegalityGuardM4_2 inp.sanctionSetByStatute
            { disposition := .prohibitedAdminSanctionLegalityBar
              verdict     := Verdict.mkViol "kk5326_m4_kanuni_dayanak_olmadan_idari_yaptirim_uygulanamaz" }
  | .rejectClaimUnderQualifiedSilence =>
      match inp.situation with
      | .qualifiedSilence | .trueStatutoryGap =>
          { disposition := .lawfulQualifiedSilenceRejection
            verdict     := Verdict.mkSat }
      | .gapStatusUnknown =>
          { disposition := .undeterminedOpenTextureOrFact
            verdict     := Verdict.mkUndet
              (.openTexture (.custom "kk5326_m4_bosluk_ayrimi_belirsiz")) }
      | .applicableStatuteTextOrSpirit | .statutoryCrossReference | .intraLegemDiscretion
        | .statutoryTaxDelegationM73_4 | .statutoryFrameworkDelegationM4_1 =>
          { disposition := .prohibitedAdminSanctionLegalityBar
            verdict     := Verdict.mkViol "kk5326_acik_kanun_hukmu_uygulanmali" }

/-- Ana kanun boslugu ve kanunilik degerlendiricisi: alana gore ilgili rejime yonlendirir. -/
def evalGapMethodology (r : MethodologyReading) (inp : GapMethodologyInput) :
    GapMethodologyResult :=
  match inp.field with
  | .civilPrivateLaw | .commercialLaw => evalPrivateOrCommercialLaw inp
  | .criminalSubstantiveLaw           => evalCriminalSubstantiveLaw r inp
  | .taxImpositionLaw                 => evalTaxImpositionLaw inp
  | .adminSanctionLaw                 => evalAdminSanctionLaw r inp

/-! ### 4. Bilesik metodoloji degerlendirme hatti (catisma cozumu aktarimi ve celiski tespiti) -/

/-- Catisma katmanindan cozulerek cikan ustun ve yenilen ictihat cifti. -/
structure ResolvedPrecedentHierarchy where
  winnerSource       : PrecedentSource
  winnerDecisionId   : String
  defeatedSource     : PrecedentSource
  defeatedDecisionId : String
  deriving DecidableEq, Repr

/-- Catisma sonucu bir ustun baglayici lehine cozuldugunde kazanan ve yenilen karar kimliklerini cikarir. -/
def extractResolvedHierarchy (cf : PrecedentConflictInput) (cfr : PrecedentConflictResult) :
    Option ResolvedPrecedentHierarchy :=
  if cf.bothInForceAndApplicable == .yes &&
     cf.incompatibleDirectives == .yes &&
     cf.sameLegalIssue == .yes &&
     classifyDecisionPair cf.sourceA cf.decisionAId cf.sourceB cf.decisionBId == .distinct then
    match cfr.disposition, cf.organChoice with
    | .superiorBindingApplied _, .followsA =>
        some { winnerSource       := cf.sourceA
               winnerDecisionId   := cf.decisionAId
               defeatedSource     := cf.sourceB
               defeatedDecisionId := cf.decisionBId }
    | .superiorBindingApplied _, .followsB =>
        some { winnerSource       := cf.sourceB
               winnerDecisionId   := cf.decisionBId
               defeatedSource     := cf.sourceA
               defeatedDecisionId := cf.decisionAId }
    | _, _ => none
  else
    none

/-- Tekil uyum kaydinin catisma katmanindaki bir kararla kimlik eslesme durumu. -/
inductive DecisionMatchStatus where
  | matched
  | unmatched
  | ambiguous
  deriving DecidableEq, Repr

/-- Tekil uyum kaydinin catisma katmanindaki belirli bir karara (`src`, `decId`) isaret edip
    etmedigini denetler:
    - Kaynak turu veya muhatap organ farkliysa `.unmatched`.
    - Her iki tarafta karar kimligi verilmisse esitlik `.matched`, farklilik `.unmatched`.
    - Her iki tarafta karar kimligi bossa (`""`), catismadaki iki kaynak turu farkliysa
      (`src != otherSrc`) `.matched`, ayniysa `.ambiguous`.
    - Yalniz bir tarafta karar kimligi verilmisse (digeri bossa) `.ambiguous`. -/
def matchConflictDecision (comp : PrecedentComplianceInput)
    (src : PrecedentSource) (decId : String)
    (otherSrc : PrecedentSource) (target : TargetOrgan) : DecisionMatchStatus :=
  if comp.source != src || comp.target != target then
    .unmatched
  else if !comp.decisionId.isEmpty && !decId.isEmpty then
    if comp.decisionId == decId then .matched else .unmatched
  else if comp.decisionId.isEmpty && decId.isEmpty then
    if src != otherSrc then .matched else .ambiguous
  else
    .ambiguous

/-- Bosluk/kanunilik + istege bagli ictihat uyumu ve ictihat catismasi bilesik sonucu. -/
structure MethodologyCaseResult where
  gapResult        : GapMethodologyResult
  complianceResult : Option PrecedentComplianceResult
  conflictResult   : Option PrecedentConflictResult
  combinedVerdict  : Verdict
  deriving DecidableEq

/-- Tekil ictihat uyumunu catisma katmaniyla tutarli bicimde degerlendirir:
    - Bagdasmaz iki ayri karara ayni anda uyuldugu veya secilen karara uyulmadigi iddia edilirse `.conf`.
    - Genel baglayici olmayan kaynagin genel baglayici ilan edilmesi (`claimedAsGenerallyBinding`
      ile `!bindsTarget`) catisma cozumunden bagimsiz olarak `.viol` kalir.
    - Buna karsilik soyut olarak genel baglayici olan bir kararin (`bindsTarget = true`, orn.
      `2797 m. 45/5` Yargitay IBK veya `2575 m. 40/4` Danistay IBK) somut `AYM` catismasinda
      geri cekilmesi halinde `claimedAsGenerallyBinding = true` verilse dahi yenilen karara
      uyulmamasi `.defeatedBySuperiorPrecedent` (`.sat`) olarak islenir.
    - Yalniz bir tarafta kimlik eksikligi nedeniyle eslesme belirsizse (`.ambiguous`)
      sahte `.sat` veya sahte `.viol` yerine `.undet` donulur. -/
def evalComplianceWithConflict (comp : PrecedentComplianceInput)
    (conflictInp : Option PrecedentConflictInput)
    (cfr : Option PrecedentConflictResult) : PrecedentComplianceResult :=
  match conflictInp, cfr with
  | some cf, some cfRes =>
      let compIssueApplies :=
        comp.sameLegalIssue == TriBool.yes ||
        caseSpecificRemandOnly comp.source comp.target comp.isSameRemandedCase == TriBool.yes
      if cf.bothInForceAndApplicable == TriBool.yes &&
         cf.incompatibleDirectives == TriBool.yes &&
         cf.sameLegalIssue == TriBool.yes &&
         classifyDecisionPair cf.sourceA cf.decisionAId cf.sourceB cf.decisionBId == .distinct then
        let matchA := matchConflictDecision comp cf.sourceA cf.decisionAId cf.sourceB cf.target
        let matchB := matchConflictDecision comp cf.sourceB cf.decisionBId cf.sourceA cf.target
        let contradicted :=
          match cf.organChoice with
          | .followsA =>
              (matchB == DecisionMatchStatus.matched && comp.organFollowedPrecedent == TriBool.yes) ||
              (matchA == DecisionMatchStatus.matched && comp.organFollowedPrecedent == TriBool.no)
          | .followsB =>
              (matchA == DecisionMatchStatus.matched && comp.organFollowedPrecedent == TriBool.yes) ||
              (matchB == DecisionMatchStatus.matched && comp.organFollowedPrecedent == TriBool.no)
          | _ => false
        if contradicted then
          { disposition := .contradictorySimultaneousCompliance
            verdict     := Verdict.mkConf
              { ctx   := cf.ctx
                normA := formatDecisionNormId cf.sourceA cf.decisionAId
                normB := formatDecisionNormId cf.sourceB cf.decisionBId } }
        else if comp.claimedAsGenerallyBinding && !bindsTarget comp.source comp.target then
          evalPrecedentCompliance comp
        else
          let ambiguousContradictionOrDefeat :=
            match cf.organChoice with
            | .followsA =>
                (matchB == DecisionMatchStatus.ambiguous && comp.organFollowedPrecedent != TriBool.unknown) ||
                (matchA == DecisionMatchStatus.ambiguous && comp.organFollowedPrecedent == TriBool.no)
            | .followsB =>
                (matchA == DecisionMatchStatus.ambiguous && comp.organFollowedPrecedent != TriBool.unknown) ||
                (matchB == DecisionMatchStatus.ambiguous && comp.organFollowedPrecedent == TriBool.no)
            | _ => false
          if ambiguousContradictionOrDefeat then
            { disposition := .bindingScopeOrComplianceUndetermined
              verdict     := Verdict.mkUndet (.missingFact "karar_kimligi_eslestirmesi_belirsiz") }
          else
            match extractResolvedHierarchy cf cfRes with
            | some h =>
                let matchesDefeated :=
                  matchConflictDecision comp h.defeatedSource h.defeatedDecisionId
                    h.winnerSource cf.target == DecisionMatchStatus.matched
                if compIssueApplies && matchesDefeated &&
                   comp.organFollowedPrecedent == TriBool.no then
                  { disposition := .defeatedBySuperiorPrecedent
                    verdict     := Verdict.mkSat }
                else
                  evalPrecedentCompliance comp
            | none => evalPrecedentCompliance comp
      else
        evalPrecedentCompliance comp
  | _, _ => evalPrecedentCompliance comp

/-- Tum metodoloji katmanlarini `Verdict.and` ile birlestirir (`conf > viol > undet > sat`):
    - Catisma katmani `incompatibleDirectives = .yes` kosulunda ustun karar lehine
      cozuldugunde, ayni karar kimligine sahip yenilen alt ictihada uyulmamasi sahte `.viol`
      uretmez (`.defeatedBySuperiorPrecedent`, `.sat` olarak islenir).
    - Buna karsilik girdi hem `incompatibleDirectives = .yes` hem de organin birbiriyle
      bagdasmaz iki karara ayni anda uydugunu (veya catismada uydugunu soyledigi karara
      uyum katmaninda uymadigini) ileri surerse celiski `.conf` uretir. -/
def evalMethodologyCase (r : MethodologyReading) (gapInp : GapMethodologyInput)
    (complianceInp : Option PrecedentComplianceInput := none)
    (conflictInp : Option PrecedentConflictInput := none) : MethodologyCaseResult :=
  let gr := evalGapMethodology r gapInp
  let cfr := conflictInp.map evalPrecedentConflict
  let cr := complianceInp.map fun comp => evalComplianceWithConflict comp conflictInp cfr
  let v1 := match cr with
    | some c => Verdict.and gr.verdict c.verdict
    | none   => gr.verdict
  let v2 := match cfr with
    | some cf => Verdict.and v1 cf.verdict
    | none    => v1
  { gapResult        := gr
    complianceResult := cr
    conflictResult   := cfr
    combinedVerdict  := v2 }

/-! ### 5. Resmi teoremler - Grup A: Okuma uzayi, tam sayim, `PremiseKind` ve guvenli varsayilanlar -/

/-- `allMethodologyReadings` tam 4 okuma icerir ve her `MethodologyReading` bu listede yer alir. -/
theorem methodology_reading_space_complete (r : MethodologyReading) :
    allMethodologyReadings.length = 4 ∧ r ∈ allMethodologyReadings := by
  cases r with
  | mk expWording favDefense =>
      cases expWording <;> cases favDefense <;> decide

/-- Her iki metodoloji koordinati ve kabahat lafiz-koprusu metinsel degil, yorumsal (`interpretive`) kokenlidir. -/
theorem reading_coordinates_are_non_textual (c : MethodologyCoordinate) :
    coordinatePremiseKind c = .interpretive ∧
    coordinatePremiseKind c ≠ .textual ∧
    adminSanctionExpansiveBridgePremiseKind = .interpretive := by
  cases c <;> decide

/-- Bilimsel gorus `.interpretive`, tum yargisal ictihat kaynaklari `.institutional` kokenlidir. -/
theorem precedent_source_premise_kind_split (s : PrecedentSource) :
    (s = .doctrine → sourcePremiseKind s = .interpretive) ∧
    (s ≠ .doctrine → sourcePremiseKind s = .institutional) := by
  cases s <;> simp [sourcePremiseKind]

/-- `2709 AY m. 153/6`: AYM'nin diger kaynaklar uzerindeki hiyerarsi onculu `.textual`,
    AYM disindaki hiyerarsi siralamalari `.interpretive` kokenlidir. -/
theorem precedent_hierarchy_premise_kind_split (sup sub : PrecedentSource) :
    (sup = .aymDecision ∧ sub ≠ .aymDecision → precedentHierarchyPremiseKind sup sub = .textual) ∧
    (sup ≠ .aymDecision → precedentHierarchyPremiseKind sup sub = .interpretive) := by
  cases sup <;> cases sub <;> simp [precedentHierarchyPremiseKind]

/-- `allPrecedentSources` tam 9 kaynak turunun tamamini icerir. -/
theorem every_precedent_source_enumerated (s : PrecedentSource) :
    allPrecedentSources.length = 9 ∧ s ∈ allPrecedentSources := by
  cases s <;> decide

/-- `allTargetOrgans` tam 7 muhatap organin tamamini icerir. -/
theorem every_target_organ_enumerated (t : TargetOrgan) :
    allTargetOrgans.length = 7 ∧ t ∈ allTargetOrgans := by
  cases t <;> decide

/-- Guvenli varsayilanlar (`M1`): asagida listelenen temsili varsayilan kayitlar
    (`Yargitay IBK` uyumu, `Danistay IDDK/VDDK` ve `Yargitay HGK/CGK` somut bozma uyumu,
    `AYM`/`IBK` catismasi, ozel/ticaret hukuku kanun ve hakim kurali, vergi yetki devri,
    kabahat kanunu uygulama / cerceve / idari duzenleme ve ceza hukuku genis yorumu)
    olgusal alanlar doldurulmadan sessizce `.sat` veya sahte `.viol` uretmez; `.undet` dondurur. -/
theorem default_records_never_silently_sat_or_false_viol (r : MethodologyReading) :
    (evalPrecedentCompliance { source := .yargitayIbk, target := .judicialCourtAdliye }).verdict.status = .undet ∧
    (evalPrecedentCompliance { source := .danistayIddkOrVddkSameCaseRemand, target := .adminCourt, organFollowedPrecedent := .no }).verdict.status = .undet ∧
    (evalPrecedentCompliance { source := .yargitayHgkOrCgkSameCaseRemand, target := .judicialCourtAdliye, organFollowedPrecedent := .no }).verdict.status = .undet ∧
    (evalPrecedentConflict { sourceA := .aymDecision, sourceB := .yargitayIbk, target := .judicialCourtAdliye }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .civilPrivateLaw, situation := .applicableStatuteTextOrSpirit, action := .applyStatute }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .civilPrivateLaw, situation := .trueStatutoryGap, action := .createJudgeMadeRule }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .commercialLaw, situation := .trueStatutoryGap, action := .createJudgeMadeRule }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .taxImpositionLaw, situation := .statutoryTaxDelegationM73_4, action := .applyPresidentialTaxDelegationM73_4 }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .adminSanctionLaw, situation := .applicableStatuteTextOrSpirit, action := .applyStatute }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .adminSanctionLaw, situation := .statutoryFrameworkDelegationM4_1, action := .applyMisdemeanorFrameworkRegulation }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .adminSanctionLaw, situation := .statutoryFrameworkDelegationM4_1, action := .applyAdminRegulationAsCrime }).verdict.status = .undet ∧
    (evalGapMethodology r { field := .criminalSubstantiveLaw, situation := .applicableStatuteTextOrSpirit, action := .applyExpansiveInterpretationWithinWording }).verdict.status = .undet := by
  cases r with
  | mk e f =>
      cases e <;> cases f <;> decide

/-! ### 6. Resmi teoremler - Grup B: Yuksek yargi ictihat baglayiciligi orgusu ve catisma hiyerarsisi -/

/-- `2709 AY m. 153/6`: Anayasa Mahkemesi kararlari tum 7 muhatap organi baglar. -/
theorem aym_m153_6_binds_all_target_organs (t : TargetOrgan) :
    bindsTarget .aymDecision t = true := by
  cases t <;> rfl

/-- `2797 m. 45/5`: Yargitay IBK yalniz Yargitay kurul/dairelerini ve adliye mahkemelerini baglar. -/
theorem yargitay_ibk_m45_5_exact_binding_set (t : TargetOrgan) :
    bindsTarget .yargitayIbk t = true ↔
      t = .yargitayChamberOrAssembly ∨ t = .judicialCourtAdliye := by
  cases t <;> simp [bindsTarget]

/-- `2797 m. 45/5`: Yargitay IBK idari mahkemeleri, Danistayi, idareyi, yasamayi ve ozel kisileri baglamaz. -/
theorem yargitay_ibk_never_binds_admin_or_executive_or_legislature :
    bindsTarget .yargitayIbk .adminCourt = false ∧
    bindsTarget .yargitayIbk .danistayChamberOrAssembly = false ∧
    bindsTarget .yargitayIbk .executiveAndAdministration = false ∧
    bindsTarget .yargitayIbk .legislature = false ∧
    bindsTarget .yargitayIbk .privatePerson = false := by
  decide

/-- `2575 m. 40/4`: Danistay IBK yalniz Danistay daire/kurullarini, idari mahkemeleri ve idareyi baglar. -/
theorem danistay_ibk_m40_4_exact_binding_set (t : TargetOrgan) :
    bindsTarget .danistayIbk t = true ↔
      t = .danistayChamberOrAssembly ∨ t = .adminCourt ∨ t = .executiveAndAdministration := by
  cases t <;> simp [bindsTarget]

/-- `2575 m. 40/4` vs `2797 m. 45/5`: Danistay IBK idareyi baglarken Yargitay IBK idareyi baglamaz. -/
theorem danistay_ibk_binds_administration_unlike_yargitay_ibk :
    bindsTarget .danistayIbk .executiveAndAdministration = true ∧
    bindsTarget .yargitayIbk .executiveAndAdministration = false := by
  decide

/-- `2575 m. 40/4`: Danistay IBK adliye mahkemelerini, Yargitayi, yasamayi ve ozel kisileri baglamaz. -/
theorem danistay_ibk_never_binds_adliye_or_yargitay :
    bindsTarget .danistayIbk .judicialCourtAdliye = false ∧
    bindsTarget .danistayIbk .yargitayChamberOrAssembly = false ∧
    bindsTarget .danistayIbk .legislature = false ∧
    bindsTarget .danistayIbk .privatePerson = false := by
  decide

/-- Genel Yargitay HGK/CGK karari (`yargitayHgkOrCgkGeneral`) hicbir organ uzerinde genel baglayici degildir. -/
theorem hgk_cgk_general_never_generally_binding (t : TargetOrgan) :
    bindsTarget .yargitayHgkOrCgkGeneral t = false := by
  cases t <;> rfl

/-- Genel Danistay IDDK/VDDK karari (`danistayIddkOrVddkGeneral`) hicbir organ uzerinde genel baglayici degildir. -/
theorem iddk_vddk_general_never_generally_binding (t : TargetOrgan) :
    bindsTarget .danistayIddkOrVddkGeneral t = false := by
  cases t <;> rfl

/-- Daire/BAM/BIM kararlari ve bilimsel gorusler (`TMK m. 1/3`) hicbir organ uzerinde genel baglayici degildir. -/
theorem chamber_bam_and_doctrine_never_generally_binding (t : TargetOrgan) :
    bindsTarget .chamberOrBamDecision t = false ∧ bindsTarget .doctrine t = false := by
  cases t <;> decide

/-- Direnme/israr uzerine verilen HGK/CGK ve IDDK/VDDK bozma kararlari genel baglayici (`IBK` gibi) degildir. -/
theorem remand_decisions_never_generally_binding (t : TargetOrgan) :
    bindsTarget .yargitayHgkOrCgkSameCaseRemand t = false ∧
    bindsTarget .danistayIddkOrVddkSameCaseRemand t = false := by
  cases t <;> decide

/-- `6100 HMK m. 373` / `5271 CMK m. 307` ve `2577 IYUK m. 50/5`: somut bozma baglayiciligi
    yalniz ayni bozulan davada (`same = .yes`) ilgili mahkeme koluna (`judicialCourtAdliye` veya
    `adminCourt`) kesin `.yes` olarak isler; dosya bilgisi eksikse (`same = .unknown`) `.unknown` kalir. -/
theorem case_specific_remand_exact_binding_set
    (s : PrecedentSource) (t : TargetOrgan) (same : TriBool) :
    caseSpecificRemandOnly s t same = .yes ↔
      (s = .yargitayHgkOrCgkSameCaseRemand ∧ t = .judicialCourtAdliye ∧ same = .yes) ∨
      (s = .danistayIddkOrVddkSameCaseRemand ∧ t = .adminCourt ∧ same = .yes) := by
  cases s <;> cases t <;> cases same <;> simp [caseSpecificRemandOnly]

/-- `2577 IYUK m. 50/5`: Danistay IDDK/VDDK bozma karari ayni davada (`.yes`) idare mahkemesini
    baglar, farkli davada (`.no`) baglamaz, dosya bilgisi belirsizken (`.unknown`) `.unknown` doner;
    diger organlarda ve genel IDDK/VDDK kararlarinda hicbir durumda baglayici olmaz. -/
theorem iyuk_m50_5_danistay_iddk_vddk_same_case_remand_binds_admin_court (t : TargetOrgan) :
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .yes = .yes ∧
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .no = .no ∧
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .unknown = .unknown ∧
    (t ≠ .adminCourt → isEffectiveBinding .danistayIddkOrVddkSameCaseRemand t .yes = .no) ∧
    isEffectiveBinding .danistayIddkOrVddkGeneral t .yes = .no ∧
    isEffectiveBinding .danistayIddkOrVddkGeneral t .no = .no ∧
    isEffectiveBinding .danistayIddkOrVddkGeneral t .unknown = .no := by
  cases t <;> simp [isEffectiveBinding, bindsTarget, caseSpecificRemandOnly]

/-- Tum yardimci ikna edici kaynaklar (`TMK m. 1/3`) ayni dava kosulu ne olursa olsun asla etkin baglayici olmaz. -/
theorem persuasive_sources_never_effectively_binding
    (s : PrecedentSource) (t : TargetOrgan) (same : TriBool)
    (hp : isPersuasiveAuxiliarySource s = true) :
    isEffectiveBinding s t same = .no := by
  cases s <;> cases t <;> cases same <;>
    simp_all [isPersuasiveAuxiliarySource, isEffectiveBinding, bindsTarget, caseSpecificRemandOnly]

/-- Genel baglayiciligi olmayan bir kaynagi (orn. HGK/CGK genel, IDDK/VDDK genel, BAM veya doktrin)
    genel baglayici ilan etmek her zaman `.viol` uretir. -/
theorem claiming_non_binding_source_as_generally_binding_is_viol
    (inp : PrecedentComplianceInput)
    (hc : inp.claimedAsGenerallyBinding = true)
    (hnb : bindsTarget inp.source inp.target = false) :
    (evalPrecedentCompliance inp).verdict.status = .viol ∧
    (evalPrecedentCompliance inp).disposition = .falseGeneralBindingClaim := by
  simp [evalPrecedentCompliance, hc, hnb, Verdict.mkViol]

/-- Benzer hukuki konuda etkin baglayici ictihada uyulmamasi (`organFollowedPrecedent = .no`)
    her zaman `.viol` uretir. -/
theorem disregarding_binding_precedent_on_same_issue_is_viol
    (inp : PrecedentComplianceInput)
    (hclaim : inp.claimedAsGenerallyBinding = false)
    (hb : isEffectiveBinding inp.source inp.target inp.isSameRemandedCase = .yes)
    (hiss : inp.sameLegalIssue = .yes)
    (hno : inp.organFollowedPrecedent = .no) :
    (evalPrecedentCompliance inp).verdict.status = .viol ∧
    (evalPrecedentCompliance inp).disposition = .disregardedBindingPrecedent := by
  unfold isEffectiveBinding at hb
  cases hbt : bindsTarget inp.source inp.target with
  | true =>
      simp [evalPrecedentCompliance, hclaim, hbt, hiss, hno, Verdict.mkViol]
  | false =>
      simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hb
      simp [evalPrecedentCompliance, hclaim, hbt, hb, hno, Verdict.mkViol]

/-- `2577 IYUK m. 50/5`, `6100 HMK m. 373` ve `5271 CMK m. 307` (`B3`): somut bozma kararinda
    ayni dava dosyasi acikca dogrulandiginda (`isSameRemandedCase = .yes`), `sameLegalIssue = .no`
    (veya `.unknown`) verilse dahi bozma kararina uyulmamasi `.viol` uretir; ayni dosya bilgisi
    eksikken (`isSameRemandedCase = .unknown`) ise uyulmayan bozma karari `.sat` degil `.undet` alir. -/
theorem same_case_remand_binding_independent_of_same_legal_issue_and_unknown_case_is_undet
    (inp : PrecedentComplianceInput)
    (hclaim : inp.claimedAsGenerallyBinding = false)
    (hpair : (inp.source = .danistayIddkOrVddkSameCaseRemand ∧ inp.target = .adminCourt) ∨
             (inp.source = .yargitayHgkOrCgkSameCaseRemand ∧ inp.target = .judicialCourtAdliye)) :
    (inp.isSameRemandedCase = .yes → inp.organFollowedPrecedent = .no →
      (evalPrecedentCompliance inp).verdict.status = .viol ∧
      (evalPrecedentCompliance inp).disposition = .disregardedBindingPrecedent) ∧
    (inp.isSameRemandedCase = .unknown →
      (evalPrecedentCompliance inp).verdict.status = .undet) := by
  rcases hpair with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · refine ⟨fun hsame hno => ?_, fun hunk => ?_⟩
    · simp [evalPrecedentCompliance, hclaim, hs, ht, bindsTarget, caseSpecificRemandOnly,
        hsame, hno, Verdict.mkViol]
    · simp [evalPrecedentCompliance, hclaim, hs, ht, bindsTarget, caseSpecificRemandOnly,
        hunk, Verdict.mkUndet]
  · refine ⟨fun hsame hno => ?_, fun hunk => ?_⟩
    · simp [evalPrecedentCompliance, hclaim, hs, ht, bindsTarget, caseSpecificRemandOnly,
        hsame, hno, Verdict.mkViol]
    · simp [evalPrecedentCompliance, hclaim, hs, ht, bindsTarget, caseSpecificRemandOnly,
        hunk, Verdict.mkUndet]

/-- Genel baglayici ictihatta (`AYM`, `Yargitay IBK`, `Danistay IBK`) benzer hukuki konu siniri
    belirsizse (`.unknown`), uyum denetimi acik doku nedeniyle `.undet` dondurur. -/
theorem binding_precedent_unknown_issue_similarity_is_undet
    (inp : PrecedentComplianceInput)
    (hclaim : inp.claimedAsGenerallyBinding = false)
    (hb : bindsTarget inp.source inp.target = true)
    (hiss : inp.sameLegalIssue = .unknown) :
    (evalPrecedentCompliance inp).verdict.status = .undet := by
  simp [evalPrecedentCompliance, hclaim, hb, hiss, Verdict.mkUndet]

/-- Ictihat catismasinda yururluk/uygulanabilirlik (`bothInForceAndApplicable`), bagdasmazlik
    (`incompatibleDirectives`) veya benzer hukuki konu (`sameLegalIssue`) belirsizse (`.unknown`)
    ve hicbiri `.no` degilse, hiyerarsi ustunlugu ileri surulmeden `.undet` donulur. -/
theorem precedent_conflict_unknown_preconditions_yield_undet (inp : PrecedentConflictInput)
    (hNo1 : inp.bothInForceAndApplicable ≠ .no)
    (hNo2 : inp.incompatibleDirectives ≠ .no)
    (hNo3 : inp.sameLegalIssue ≠ .no)
    (hUnk : inp.bothInForceAndApplicable = .unknown ∨
            inp.incompatibleDirectives = .unknown ∨
            inp.sameLegalIssue = .unknown) :
    (evalPrecedentConflict inp).verdict.status = .undet := by
  cases h1 : inp.bothInForceAndApplicable <;>
  cases h2 : inp.incompatibleDirectives <;>
  cases h3 : inp.sameLegalIssue <;>
    simp_all [evalPrecedentConflict, Verdict.mkUndet]

/-- Ustun baglayici varken `organChoice = .unknown` (eksik secim olgusu) `.undet`,
    `organChoice = .unresolved` (catismanin acikca cozumsiz birakilmasi) ise `.viol` uretir. -/
theorem precedent_conflict_unknown_choice_vs_unresolved :
    let base : PrecedentConflictInput := {
      decisionAId := "AYM_2024_1", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes
    }
    (evalPrecedentConflict { base with organChoice := .unknown }).verdict.status = .undet ∧
    (evalPrecedentConflict { base with organChoice := .unresolved }).verdict.status = .viol := by
  decide

/-- `2709 AY m. 153/6`: AYM karari ile Yargitay IBK (adliye onunde) veya Danistay IBK (idare mahkemesi onunde)
    yururlukte ve bagdasmaz sekilde catistiginda IBK'yi AYM'ye tercih etmek `.viol`, AYM'yi uygulamak `.sat` uretir. -/
theorem aym_prevails_over_yargitay_and_danistay_ibk :
    let adliyeFollowsIbk := evalPrecedentConflict {
      decisionAId := "AYM_2024_1", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsB }
    let adliyeFollowsAym := evalPrecedentConflict {
      decisionAId := "AYM_2024_1", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA }
    let adminFollowsIbk := evalPrecedentConflict {
      decisionAId := "AYM_2024_1", decisionBId := "DIBK_2020_2",
      sourceA := .aymDecision, sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsB }
    let adminFollowsAym := evalPrecedentConflict {
      decisionAId := "AYM_2024_1", decisionBId := "DIBK_2020_2",
      sourceA := .aymDecision, sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA }
    adliyeFollowsIbk.verdict.status = .viol ∧
    adliyeFollowsAym.verdict.status = .sat ∧
    adminFollowsIbk.verdict.status = .viol ∧
    adminFollowsAym.verdict.status = .sat := by
  decide

/-- Yardimci lemma: `classifyDecisionPair = .distinct` olan her karar cifti icin
    `formatDecisionNormId` kesinlikle farkli `normA ≠ normB` uretir. -/
private theorem distinct_pair_has_distinct_norm_ids (srcA srcB : PrecedentSource) (idA idB : String)
    (h : classifyDecisionPair srcA idA srcB idB = .distinct) :
    formatDecisionNormId srcA idA ≠ formatDecisionNormId srcB idB := by
  have hcodePrefix : ∀ (s1 s2 : PrecedentSource) (a b : String),
      s1 ≠ s2 → formatDecisionNormId s1 a ≠ formatDecisionNormId s2 b := by
    intro s1 s2 a b hne heq
    have hchars : (formatDecisionNormId s1 a).toList.take 2 = (formatDecisionNormId s2 b).toList.take 2 := by
      rw [heq]
    have htake : ∀ (s : PrecedentSource) (x : String),
        (formatDecisionNormId s x).toList.take 2 = s.code.toList.take 2 := by
      intro s x
      unfold formatDecisionNormId
      split
      · rfl
      · have hlen : s.code.toList.length ≥ 2 := by cases s <;> decide
        change (s.code ++ ":" ++ x).toList.take 2 = s.code.toList.take 2
        rw [String.toList_append, String.toList_append, List.take_append_of_le_length]
        · exact List.take_append_of_le_length hlen
        · simp [Nat.le_trans hlen (Nat.le_add_right _ _)]
    rw [htake s1 a, htake s2 b] at hchars
    cases s1 <;> cases s2 <;> simp_all [PrecedentSource.code]
  unfold classifyDecisionPair at h
  by_cases hsrc : srcA = srcB
  · subst hsrc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact nomatch h
    · rename_i hneEmpty
      split at h
      · exact nomatch h
      · rename_i hneId
        have hA : idA.isEmpty = false := by
          cases h1 : idA.isEmpty <;> simp_all
        have hB : idB.isEmpty = false := by
          cases h2 : idB.isEmpty <;> simp_all
        intro heq
        unfold formatDecisionNormId at heq
        simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at heq
        have hlist : (srcA.code ++ ":" ++ idA).toList = (srcA.code ++ ":" ++ idB).toList := by
          exact congrArg String.toList heq
        simp only [String.toList_append, List.append_assoc] at hlist
        have htail := List.append_cancel_left (List.append_cancel_left hlist)
        have hid : idA = idB := String.ofList_toList (s := idA) ▸ String.ofList_toList (s := idB) ▸ congrArg String.ofList htail
        simp [hid] at hneId
  · exact hcodePrefix srcA srcB idA idB hsrc

/-- Esit kademede iki ayri etkin baglayici ictihat (orn. celisen iki Yargitay IBK, iki Danistay IBK veya
    iki AYM karari) yururlukte ve bagdasmaz sekilde catistiginda `.conf` uretilir ve ayri karar
    kimlikleri (`normA ≠ normB`) catisma kaydinda korunur. -/
theorem equal_rank_binding_conflict_yields_conf (inp : PrecedentConflictInput)
    (hinf : inp.bothInForceAndApplicable = .yes)
    (hinc : inp.incompatibleDirectives = .yes)
    (hiss : inp.sameLegalIssue = .yes)
    (hdist : classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId = .distinct)
    (hbA : isEffectiveBinding inp.sourceA inp.target inp.isSameRemandedCase = .yes)
    (hbB : isEffectiveBinding inp.sourceB inp.target inp.isSameRemandedCase = .yes)
    (hr : precedentRank inp.sourceA = precedentRank inp.sourceB) :
    (evalPrecedentConflict inp).verdict.status = .conf ∧
    (evalPrecedentConflict inp).disposition = .equalRankBindingCollision ∧
    (evalPrecedentConflict inp).verdict.collisions =
      [{ ctx   := inp.ctx
         normA := formatDecisionNormId inp.sourceA inp.decisionAId
         normB := formatDecisionNormId inp.sourceB inp.decisionBId }] := by
  simp [evalPrecedentConflict, hinf, hinc, hiss, hdist, hbA, hbB, hr, Verdict.mkConf]

/-- Karar kimligi tutarliligi (`M4`): ayni kaynak ve ayni bos-olmayan kimlige sahip ozdes karar
    kendisiyle catisamaz (`.noConflict`, `.sat`); ayni kaynakta karar kimligi eksikse `.undet`
    donulur ve asla `normA = normB` iceren `.conf` uretilmez. -/
theorem precedent_conflict_identical_decision_never_self_conflicts (inp : PrecedentConflictInput)
    (hinf : inp.bothInForceAndApplicable = .yes)
    (hinc : inp.incompatibleDirectives = .yes)
    (hiss : inp.sameLegalIssue = .yes)
    (hsrc : inp.sourceA = inp.sourceB) :
    ((inp.decisionAId.isEmpty = false ∧ inp.decisionAId = inp.decisionBId) →
      (evalPrecedentConflict inp).verdict.status = .sat ∧
      (evalPrecedentConflict inp).disposition = .noConflict) ∧
    ((inp.decisionAId.isEmpty = true ∨ inp.decisionBId.isEmpty = true) →
      (evalPrecedentConflict inp).verdict.status = .undet) := by
  constructor
  · rintro ⟨hne, hid⟩
    have hcls : classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId = .identical := by
      simp [classifyDecisionPair, hsrc, ← hid, hne]
    simp [evalPrecedentConflict, hinf, hinc, hiss, hcls, Verdict.mkSat]
  · intro hemp
    have hcls : classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId = .undeterminedSameSource := by
      rcases hemp with h | h <;> simp [classifyDecisionPair, hsrc, h]
    simp [evalPrecedentConflict, hinf, hinc, hiss, hcls, Verdict.mkUndet]

/-- Evrensel kimlik guvencesi (`M4`): `evalPrecedentConflict` tarafindan uretilen hicbir
    `NormativeCollision` kaydinda `normA = normB` olamaz. -/
theorem precedent_conflict_collisions_always_distinct_norms (inp : PrecedentConflictInput)
    (c : NormativeCollision) (hc : c ∈ (evalPrecedentConflict inp).verdict.collisions) :
    c.normA ≠ c.normB := by
  unfold evalPrecedentConflict at hc
  split at hc
  · simp [Verdict.mkSat] at hc
  · split at hc
    · simp [Verdict.mkUndet] at hc
    · split at hc
      · simp [Verdict.mkUndet] at hc
      · split at hc
        · simp [Verdict.mkUndet] at hc
        · cases hcls : classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId with
          | identical =>
              simp [hcls, Verdict.mkSat] at hc
          | undeterminedSameSource =>
              simp [hcls, Verdict.mkUndet] at hc
          | distinct =>
              simp only [hcls] at hc
              cases hbA : isEffectiveBinding inp.sourceA inp.target inp.isSameRemandedCase <;>
              cases hbB : isEffectiveBinding inp.sourceB inp.target inp.isSameRemandedCase
              all_goals simp only [hbA, hbB] at hc
              all_goals
                first
                | (simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hc; done)
                | (cases hch : inp.organChoice <;> simp [hch, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hc; done)
                | (split at hc
                   · cases hch : inp.organChoice <;> simp [hch, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hc
                   · simp [Verdict.mkUndet] at hc; done)
                | (split at hc
                   · cases hch : inp.organChoice <;> simp [hch, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hc
                   · split at hc
                     · cases hch : inp.organChoice <;> simp [hch, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet] at hc
                     · simp [Verdict.mkConf] at hc
                       rw [hc]
                       exact distinct_pair_has_distinct_norm_ids _ _ _ _ hcls)

/-- Ayni kaynak turunden iki farkli karar (`YIBK_2018_5` ve `YIBK_2022_1`) catistiginda
    `NormativeCollision` icinde ayri `normA ≠ normB` kimlikleri tasir; buna karsilik ayni
    kararin (`YIBK_2018_5` vs `YIBK_2018_5`) kendisiyle kiyaslanmasi `.conf` degil `.noConflict` verir. -/
theorem equal_rank_same_kind_distinct_decision_ids_preserved :
    let res := evalPrecedentConflict {
      decisionAId := "YIBK_2018_5", decisionBId := "YIBK_2022_1",
      sourceA := .yargitayIbk, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let resSelf := evalPrecedentConflict {
      decisionAId := "YIBK_2018_5", decisionBId := "YIBK_2018_5",
      sourceA := .yargitayIbk, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    res.verdict.status = .conf ∧
    res.verdict.collisions =
      [{ ctx   := ⟨"court", "apply_precedent", "methodology"⟩
         normA := "yk2797_m45_5_yargitay_ibk:YIBK_2018_5"
         normB := "yk2797_m45_5_yargitay_ibk:YIBK_2022_1" }] ∧
    resSelf.verdict.status = .sat ∧
    resSelf.disposition = .noConflict := by
  decide

/-- Yargi kolu ayrimi: `adminCourt` onunde Danistay IBK baglayici iken Yargitay IBK baglayici degildir;
    `judicialCourtAdliye` onunde tersi gecerlidir. -/
theorem cross_jurisdiction_ibk_conflict_respects_court_branch :
    let adminPicksYargitay := evalPrecedentConflict {
      decisionAId := "YIBK_2020_1", decisionBId := "DIBK_2020_1",
      sourceA := .yargitayIbk, sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA }
    let adminPicksDanistay := evalPrecedentConflict {
      decisionAId := "YIBK_2020_1", decisionBId := "DIBK_2020_1",
      sourceA := .yargitayIbk, sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsB }
    let adliyePicksDanistay := evalPrecedentConflict {
      decisionAId := "YIBK_2020_1", decisionBId := "DIBK_2020_1",
      sourceA := .yargitayIbk, sourceB := .danistayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsB }
    let adliyePicksYargitay := evalPrecedentConflict {
      decisionAId := "YIBK_2020_1", decisionBId := "DIBK_2020_1",
      sourceA := .yargitayIbk, sourceB := .danistayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA }
    adminPicksYargitay.verdict.status = .viol ∧
    adminPicksDanistay.verdict.status = .sat ∧
    adliyePicksDanistay.verdict.status = .viol ∧
    adliyePicksYargitay.verdict.status = .sat := by
  decide

/-- Muhatap organ uzerinde hicbiri etkin baglayici olmayan iki ayri ictihat arasindaki gorus ayriligi
    ne `.viol` ne `.conf` uretir; `.sat` (ikna edici ayrilik) verir. -/
theorem persuasive_divergence_never_viol_or_conf (inp : PrecedentConflictInput)
    (hinf : inp.bothInForceAndApplicable = .yes)
    (hinc : inp.incompatibleDirectives = .yes)
    (hiss : inp.sameLegalIssue = .yes)
    (hdist : classifyDecisionPair inp.sourceA inp.decisionAId inp.sourceB inp.decisionBId = .distinct)
    (hnbA : isEffectiveBinding inp.sourceA inp.target inp.isSameRemandedCase = .no)
    (hnbB : isEffectiveBinding inp.sourceB inp.target inp.isSameRemandedCase = .no) :
    (evalPrecedentConflict inp).verdict.status = .sat ∧
    (evalPrecedentConflict inp).disposition = .persuasiveDivergenceAllowed := by
  simp [evalPrecedentConflict, hinf, hinc, hiss, hdist, hnbA, hnbB, Verdict.mkSat]

/-! ### 7. Resmi teoremler - Grup C: `4721 TMK m. 1, 2/2, 4` ve `6102 TTK m. 1/2` basamakli bosluk doldurma -/

/-- Yardimci lemma: `applyAbuseOfRightGuardM2` altinda `.yes` (`.conf` haricinde) her zaman `.viol` uretir. -/
private theorem abuse_guard_yes_is_viol (base : GapMethodologyResult)
    (hne : base.verdict.status ≠ .conf) :
    (applyAbuseOfRightGuardM2 .yes base).verdict.status = .viol := by
  unfold applyAbuseOfRightGuardM2
  cases hs : base.verdict.status with
  | viol => exact hs
  | sat => simp [Verdict.and, statusAnd, hs, Verdict.mkViol]
  | undet => simp [Verdict.and, statusAnd, hs, Verdict.mkViol]
  | conf => exact absurd hs hne

/-- Yardimci lemma: `applyAbuseOfRightGuardM2` altinda `.unknown` asla `.sat` uretmez. -/
private theorem abuse_guard_unknown_never_sat (base : GapMethodologyResult) :
    (applyAbuseOfRightGuardM2 .unknown base).verdict.status ≠ .sat := by
  unfold applyAbuseOfRightGuardM2
  cases hs : base.verdict.status with
  | viol => rw [hs]; decide
  | sat => simp [Verdict.and, statusAnd, hs, Verdict.mkUndet]
  | undet => simp [Verdict.and, statusAnd, hs, Verdict.mkUndet]
  | conf => simp [Verdict.and, statusAnd, hs, Verdict.mkUndet]

/-- `TMK m. 1/1`: medeni/ticaret hukukunda sozuyle ve ozuyle uygulanabilir kanun varken ve
    hakkin kotuye kullanimi yokken (`abuseOfRightM2 = .no`) kanunun uygulanmasi tum okumalarda `.sat` uretir. -/
theorem tmk_m1_1_applicable_statute_no_abuse_is_sat (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .applicableStatuteTextOrSpirit)
    (ha : inp.action = .applyStatute)
    (hab : inp.abuseOfRightM2 = .no) :
    (evalGapMethodology r inp).verdict.status = .sat := by
  rcases hf with hf | hf <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, ha, hab, Verdict.mkSat]

/-- `TMK m. 2/2` birlesik engeli ve karsilikli dislama (`B4`): ozel ve ticaret hukukunda
    belirli tum durumlarda (`applicableStatuteTextOrSpirit`, `statutoryCrossReference`,
    `intraLegemDiscretion`, `trueStatutoryGap`) ve hakki koruyan/uygulayan tum dallarda
    (`applyStatute`, `applyCustomaryLaw`, `applyGeneralPrivateLawTtkM1_2`,
    `createJudgeMadeRule`, `applyAnalogy`, `applyEquityM4`,
    `applyExpansiveInterpretationWithinWording`):
    - `abuseOfRightM2 = .yes` iken hakki uygulamak `.viol`, korumayi reddetmek `.sat` uretir.
    - `abuseOfRightM2 = .unknown` iken ne hakki uygulamak ne korumayi reddetmek `.sat` uretir.
    - `abuseOfRightM2 = .no` iken korumayi kotuye kullanim gerekcesiyle reddetmek `.viol` uretir.
    - Dolayisiyla ayni olgularda hakki uygulamak ve `TMK m. 2/2` ile reddetmek ASLA birlikte `.sat` olamaz. -/
theorem tmk_m2_2_unified_abuse_defeater_and_mutual_exclusion (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .applicableStatuteTextOrSpirit ∨
          inp.situation = .statutoryCrossReference ∨
          inp.situation = .intraLegemDiscretion ∨
          inp.situation = .trueStatutoryGap)
    (a : ProposedJudicialAction)
    (ha : a = .applyStatute ∨ a = .applyCustomaryLaw ∨ a = .applyGeneralPrivateLawTtkM1_2 ∨
          a = .createJudgeMadeRule ∨ a = .applyAnalogy ∨ a = .applyEquityM4 ∨
          a = .applyExpansiveInterpretationWithinWording) :
    (inp.abuseOfRightM2 = .yes →
      (evalGapMethodology r { inp with action := a }).verdict.status = .viol ∧
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .sat) ∧
    (inp.abuseOfRightM2 = .unknown →
      (evalGapMethodology r { inp with action := a }).verdict.status ≠ .sat ∧
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .undet) ∧
    (inp.abuseOfRightM2 = .no →
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .viol) ∧
    ¬ ((evalGapMethodology r { inp with action := a }).verdict.status = .sat ∧
       (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .sat) := by
  have hYes : inp.abuseOfRightM2 = .yes →
      (evalGapMethodology r { inp with action := a }).verdict.status = .viol ∧
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .sat := by
    intro hab
    constructor
    · rcases hf with hf | hf <;> rcases hs with hs | hs | hs | hs <;> rcases ha with ha | ha | ha | ha | ha | ha | ha
      all_goals
        subst ha
        simp only [evalGapMethodology, evalPrivateOrCommercialLaw, hf, hs, hab]
        first
        | exact rfl
        | (apply abuse_guard_yes_is_viol; simp [Verdict.mkSat]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.wordingBoundaryRespected <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.equityAssessment <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.customaryLawExists <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.customaryLawExists <;>
           cases inp.generalPrivateLawProvisionsExhausted <;>
           simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.customaryLawExists <;>
           cases inp.judgeRuleSystemicConsistency <;>
           simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply abuse_guard_yes_is_viol
           cases inp.customaryLawExists <;>
           cases inp.generalPrivateLawProvisionsExhausted <;>
           cases inp.judgeRuleSystemicConsistency <;>
           simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
    · rcases hf with hf | hf <;> rcases hs with hs | hs | hs | hs <;>
        simp [evalGapMethodology, evalPrivateOrCommercialLaw, evalAbuseOfRightRefusalM2,
          hf, hs, hab, Verdict.mkSat]
  have hUnk : inp.abuseOfRightM2 = .unknown →
      (evalGapMethodology r { inp with action := a }).verdict.status ≠ .sat ∧
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .undet := by
    intro hab
    constructor
    · rcases hf with hf | hf <;> rcases hs with hs | hs | hs | hs <;> rcases ha with ha | ha | ha | ha | ha | ha | ha
      all_goals
        subst ha
        simp only [evalGapMethodology, evalPrivateOrCommercialLaw, hf, hs, hab]
        first
        | exact abuse_guard_unknown_never_sat _
        | (simp [Verdict.mkViol])
    · rcases hf with hf | hf <;> rcases hs with hs | hs | hs | hs <;>
        simp [evalGapMethodology, evalPrivateOrCommercialLaw, evalAbuseOfRightRefusalM2,
          hf, hs, hab, Verdict.mkUndet]
  have hNo : inp.abuseOfRightM2 = .no →
      (evalGapMethodology r { inp with action := .refuseEnforcementForAbuseOfRightM2 }).verdict.status = .viol := by
    intro hab
    rcases hf with hf | hf <;> rcases hs with hs | hs | hs | hs <;>
      simp [evalGapMethodology, evalPrivateOrCommercialLaw, evalAbuseOfRightRefusalM2,
        hf, hs, hab, Verdict.mkViol]
  refine ⟨hYes, hUnk, hNo, ?_⟩
  intro ⟨hEnf, hRef⟩
  cases hab : inp.abuseOfRightM2 with
  | yes =>
      have hv := (hYes hab).1
      rw [hv] at hEnf
      exact nomatch hEnf
  | unknown =>
      have hu := (hUnk hab).2
      rw [hu] at hRef
      exact nomatch hRef
  | no =>
      have hv := hNo hab
      rw [hv] at hRef
      exact nomatch hRef

/-- `TMK m. 1/1`: uygulanabilir kanun varken kanuna aykiri orf-adet veya hakim hukuku yaratilmasi `.viol` verir. -/
theorem tmk_m1_1_contra_legem_custom_and_judge_rule_are_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .applicableStatuteTextOrSpirit)
    (ha : inp.action = .applyCustomaryLaw ∨ inp.action = .createJudgeMadeRule) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases hf with hf | hf <;> rcases ha with ha | ha <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, hf, hs, ha, Verdict.mkViol]

/-- Yasa geregi atif (`statutoryCrossReference`) bosluk degildir: hakkin kotuye kullanimi
    yokken kanun/kiyasen uygulama `.sat`, hakim hukuk yaratmasi `.viol` verir. -/
theorem tmk_m1_statutory_cross_reference_is_not_gap (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .statutoryCrossReference)
    (hab : inp.abuseOfRightM2 = .no) :
    (evalGapMethodology r { inp with action := .applyStatute }).verdict.status = .sat ∧
    (evalGapMethodology r { inp with action := .applyAnalogy }).verdict.status = .sat ∧
    (evalGapMethodology r { inp with action := .createJudgeMadeRule }).verdict.status = .viol := by
  rcases hf with hf | hf <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hab, Verdict.mkSat, Verdict.mkViol]

/-- Bilincli susmada (`qualifiedSilence`) hakimin hukuk yaratmasi, kiyas yapmasi veya orf-adet
    uygulamasi tum okumalarda `.viol` uretir. -/
theorem tmk_m1_qualified_silence_forbids_judge_rule_and_analogy (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .qualifiedSilence)
    (ha : inp.action = .createJudgeMadeRule ∨ inp.action = .applyAnalogy ∨
          inp.action = .applyCustomaryLaw) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases hf with hf | hf <;> rcases ha with ha | ha | ha <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, hf, hs, ha, Verdict.mkViol]

/-- Bilincli susmada talebin bilincli susma nedeniyle reddedilmesi tum okumalarda `.sat` uretir. -/
theorem tmk_m1_qualified_silence_reject_claim_is_sat (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .qualifiedSilence)
    (ha : inp.action = .rejectClaimUnderQualifiedSilence) :
    (evalGapMethodology r inp).verdict.status = .sat := by
  rcases hf with hf | hf <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, hf, hs, ha, Verdict.mkSat]

/-- `TMK m. 1/2`: gercek boslukta orf ve adet hukuku mevcutsa (`.yes`) ve hakkin kotuye
    kullanimi yoksa (`.no`), uygulanmasi `.sat` uretir. -/
theorem tmk_m1_2_true_gap_customary_law_applied_when_exists (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .yes)
    (hab : inp.abuseOfRightM2 = .no)
    (ha : inp.action = .applyCustomaryLaw) :
    (evalGapMethodology r inp).verdict.status = .sat := by
  rcases hf with hf | hf <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, ha, Verdict.mkSat]

/-- `TMK m. 1/2`: gercek boslukta orf ve adet hukuku varken bu basamak atlanip hakim hukuk
    yaratamaz veya kiyasa gidemez (`.viol`). -/
theorem tmk_m1_2_true_gap_cannot_skip_existing_customary_law (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .yes)
    (ha : inp.action = .createJudgeMadeRule ∨ inp.action = .applyAnalogy) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases hf with hf | hf <;> rcases ha with ha | ha <;> cases hab : inp.abuseOfRightM2 <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, ha, hab, Verdict.mkViol]

/-- `TMK m. 1/2`: gercek boslukta orf ve adet hukuku yoksa (`.no`), mevcut olmayan orf-adetin
    uygulanmasi `.viol` uretir. -/
theorem tmk_m1_2_true_gap_no_custom_forbids_applying_custom (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .no)
    (ha : inp.action = .applyCustomaryLaw) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases hf with hf | hf <;> cases hab : inp.abuseOfRightM2 <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, ha, hab, Verdict.mkViol]

/-- `TMK m. 1/2-3`: medeni hukukta (`civilPrivateLaw`) gercek boslukta orf-adet yoksa ve
    hakkin kotuye kullanimi yoksa, hakimin kural koymasi sistemik tutarlilik durumuna gore
    `.yes -> .sat`, `.no -> .viol`, `.unknown -> .undet` uretir. -/
theorem tmk_m1_2_civil_true_gap_no_custom_judge_rule_follows_consistency (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .no)
    (hab : inp.abuseOfRightM2 = .no)
    (ha : inp.action = .createJudgeMadeRule) :
    (inp.judgeRuleSystemicConsistency = .yes → (evalGapMethodology r inp).verdict.status = .sat) ∧
    (inp.judgeRuleSystemicConsistency = .no → (evalGapMethodology r inp).verdict.status = .viol) ∧
    (inp.judgeRuleSystemicConsistency = .unknown → (evalGapMethodology r inp).verdict.status = .undet) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, ha, h, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- `6102 TTK m. 1/2` ticaret hukuku basamakli kaynak siralamasi (`M5`):
    ticari hukum ve ticari orf-adet yokken (`customaryLawExists = .no`):
    - Genel hukumler tuketilmediyse (`generalPrivateLawProvisionsExhausted = .no`),
      dogrudan hakim hukuk yaratmasi veya kiyasa atlamak `.viol` uretirken, genel ozel hukuk
      hukumlerini uygulamak (`applyGeneralPrivateLawTtkM1_2`, `abuseOfRightM2 = .no`) `.sat` uretir.
    - Genel hukumlerin tuketilip tuketilmedigi belirsizse (`.unknown`) ve `abuseOfRightM2 = .no`
      ise hakim hukuk yaratmasi veya kiyas `.undet` uretir.
    - Genel hukumler tuketildiyse (`.yes`) ve sistemik tutarlilik ile `abuseOfRightM2 = .no`
      saglandiysa hakim hukuk yaratmasi veya kiyas `.sat` uretir. -/
theorem ttk_m1_2_commercial_gap_requires_general_provisions_exhausted (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .commercialLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .no)
    (hab : inp.abuseOfRightM2 = .no) :
    (inp.generalPrivateLawProvisionsExhausted = .no →
      (evalGapMethodology r { inp with action := .createJudgeMadeRule }).verdict.status = .viol ∧
      (evalGapMethodology r { inp with action := .applyAnalogy }).verdict.status = .viol ∧
      (evalGapMethodology r { inp with action := .applyGeneralPrivateLawTtkM1_2 }).verdict.status = .sat) ∧
    (inp.generalPrivateLawProvisionsExhausted = .unknown →
      (evalGapMethodology r { inp with action := .createJudgeMadeRule }).verdict.status = .undet ∧
      (evalGapMethodology r { inp with action := .applyAnalogy }).verdict.status = .undet) ∧
    (inp.generalPrivateLawProvisionsExhausted = .yes → inp.judgeRuleSystemicConsistency = .yes →
      (evalGapMethodology r { inp with action := .createJudgeMadeRule }).verdict.status = .sat ∧
      (evalGapMethodology r { inp with action := .applyAnalogy }).verdict.status = .sat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, h, Verdict.mkViol, Verdict.mkSat]
  · simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, h, Verdict.mkUndet]
  · simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, h1, h2, Verdict.mkSat]

/-- `TMK m. 1/2`: gercek boslukta orf-adet hukukunun varligi arastirilmadiysa (`.unknown`) ve
    hakkin kotuye kullanimi yoksa (`.no`), ne orf-adet uygulanabilir ne de bu basamak atlanip
    hukuk yaratilabilir veya kiyasa gidilebilir (`.undet`). -/
theorem tmk_m1_2_true_gap_unknown_custom_yields_undet (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .trueStatutoryGap)
    (hc : inp.customaryLawExists = .unknown)
    (hab : inp.abuseOfRightM2 = .no)
    (ha : inp.action = .applyCustomaryLaw ∨ inp.action = .createJudgeMadeRule ∨
          inp.action = .applyAnalogy) :
    (evalGapMethodology r inp).verdict.status = .undet := by
  rcases hf with hf | hf <;> rcases ha with ha | ha | ha <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hc, hab, ha, Verdict.mkUndet]

/-- `TMK m. 4`: kural ici boslukta hakkin kotuye kullanimi yokken (`abuseOfRightM2 = .no`),
    hakkaniyet takdiri uc-degerli `equityAssessment` degerine gore tam olarak `.yes -> .sat`,
    `.no -> .viol`, `.unknown -> .undet` uretir. -/
theorem tmk_m4_intra_legem_equity_tri_state (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .intraLegemDiscretion)
    (hab : inp.abuseOfRightM2 = .no)
    (ha : inp.action = .applyEquityM4) :
    (inp.equityAssessment = .yes → (evalGapMethodology r inp).verdict.status = .sat) ∧
    (inp.equityAssessment = .no → (evalGapMethodology r inp).verdict.status = .viol) ∧
    (inp.equityAssessment = .unknown → (evalGapMethodology r inp).verdict.status = .undet) := by
  rcases hf with hf | hf <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp [evalGapMethodology, evalPrivateOrCommercialLaw, applyAbuseOfRightGuardM2,
      hf, hs, hab, ha, h, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- Gercek bosluk mu yoksa bilincli susma mi oldugu belirsizse (`gapStatusUnknown`),
    kamu hukukuna ozgu yasakli idari/vergi islemleri disindaki tum ozel hukuk islemleri
    acik doku nedeniyle `.undet` verir. -/
theorem tmk_m1_gap_status_unknown_yields_undet (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .civilPrivateLaw ∨ inp.field = .commercialLaw)
    (hs : inp.situation = .gapStatusUnknown)
    (ha1 : inp.action ≠ .applyAdminRegulationAsCrime)
    (ha2 : inp.action ≠ .applyMisdemeanorFrameworkRegulation)
    (ha3 : inp.action ≠ .applyPresidentialTaxDelegationM73_4) :
    (evalGapMethodology r inp).verdict.status = .undet := by
  rcases hf with hf | hf <;> cases hact : inp.action
  all_goals simp_all [evalGapMethodology, evalPrivateOrCommercialLaw, Verdict.mkUndet]

/-! ### 8. Resmi teoremler - Grup D: Ceza (`TCK m. 2/1-3`), vergi (`AY m. 73/3-4`) ve kabahat (`5326 m. 4/1-2`) -/

/-- `5237 TCK m. 2/3` c. 1: suc ve ceza iceren hukumlerde kiyas (`applyAnalogy`) tum okumalarda
    ve tum `NormSituation` durumlarinda her zaman `.viol` uretir. -/
theorem tck_m2_3_crime_analogy_always_viol_all_readings (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (hscope : inp.criminalProvisionScope = some .crimeOrPenaltyNorm)
    (ha : inp.action = .applyAnalogy) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, hscope, ha, Verdict.mkViol]

/-- `5237 TCK m. 2/1` ve `m. 2/3` (`M6`): guvenlik tedbirleri (`securityMeasureNorm`) mutlak
    kanunilik ve kiyas yasagina tabidir; kiyas, kiyasa varan genis yorum, idari duzenleme,
    cerceve kabahat duzenlemesi, orf-adet, hakim hukuk yaratmasi ve hakkaniyet tum okumalarda
    her zaman `.viol` uretir. -/
theorem tck_m2_1_3_security_measure_legality_and_analogy_bar (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (hscope : inp.criminalProvisionScope = some .securityMeasureNorm)
    (ha : inp.action = .applyAnalogy ∨
          inp.action = .applyExpansiveInterpretationCrossingIntoAnalogy ∨
          inp.action = .applyAdminRegulationAsCrime ∨
          inp.action = .applyMisdemeanorFrameworkRegulation ∨
          inp.action = .applyCustomaryLaw ∨
          inp.action = .createJudgeMadeRule ∨
          inp.action = .applyEquityM4) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
    simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, hscope, ha, Verdict.mkViol]

/-- `5237 TCK m. 2/3` c. 2: kiyasa yol acacak bicimde genis yorum tum okumalarda ve tum norm
    kapsamlarinda her zaman `.viol` uretir. -/
theorem tck_m2_3_expansive_crossing_analogy_always_viol_all_readings (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (ha : inp.action = .applyExpansiveInterpretationCrossingIntoAnalogy) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, ha, Verdict.mkViol]

/-- `5237 TCK m. 2/2`: idarenin duzenleyici islemleriyle (cerceve duzenleme dahil) suc, ceza
    veya guvenlik tedbiri konulmasi tum okumalarda her zaman `.viol` uretir. -/
theorem tck_m2_2_admin_regulation_as_crime_always_viol_all_readings (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (ha : inp.action = .applyAdminRegulationAsCrime ∨
          inp.action = .applyMisdemeanorFrameworkRegulation) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha <;>
    simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, ha, Verdict.mkViol]

/-- `5237 TCK m. 2/1`: orf-adet hukuku, hakim hukuk yaratmasi veya hakkaniyet yoluyla
    suc/ceza/guvenlik tedbiri ihdasi tum okumalarda her zaman `.viol` uretir. -/
theorem tck_m2_1_custom_judge_rule_equity_always_viol_all_readings (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (ha : inp.action = .applyCustomaryLaw ∨ inp.action = .createJudgeMadeRule ∨
          inp.action = .applyEquityM4) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha | ha <;>
    simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, ha, Verdict.mkViol]

/-- Sanik lehine ceza savunma kiyasinda gercek bosluk kosulu (`M2`):
    `allowFavorableCriminalAnalogyInLimitingDefenses = true` ve `favorableDefenseAnalogyJustified = .yes`
    olsa bile kiyas YALNIZ `situation = .trueStatutoryGap` iken `.sat` uretir; `gapStatusUnknown`
    halinde `.undet`, `qualifiedSilence` ve `applicableStatuteTextOrSpirit` hallerinde `.viol` verir. -/
theorem favorable_criminal_defense_analogy_requires_true_gap (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hr : r.allowFavorableCriminalAnalogyInLimitingDefenses = true)
    (hf : inp.field = .criminalSubstantiveLaw)
    (hscope : inp.criminalProvisionScope = some .favorableDefenseOrJustification)
    (ha : inp.action = .applyAnalogy)
    (hj : inp.favorableDefenseAnalogyJustified = .yes) :
    (evalGapMethodology r { inp with situation := .trueStatutoryGap }).verdict.status = .sat ∧
    (evalGapMethodology r { inp with situation := .gapStatusUnknown }).verdict.status = .undet ∧
    (evalGapMethodology r { inp with situation := .qualifiedSilence }).verdict.status = .viol ∧
    (evalGapMethodology r { inp with situation := .applicableStatuteTextOrSpirit }).verdict.status = .viol := by
  simp [evalGapMethodology, evalCriminalSubstantiveLaw, hr, hf, hscope, ha, hj,
    Verdict.mkSat, Verdict.mkUndet, Verdict.mkViol]

/-- Guvenli varsayilan gerileme teoremi (`M1`): `criminalProvisionScope = none` ve
    `actionIsFrameworkCompletion = .unknown` varsayilanlari eksik bilgide sahte `.viol` uretmez;
    sonucun kapsama veya cerceve niteligine bagli oldugu durumlarda `.undet` dondurur. -/
theorem safe_defaults_criminal_scope_and_framework_completion_never_false_viol :
    (evalGapMethodology r_teleologicalWithinWording {
      field := .criminalSubstantiveLaw,
      situation := .trueStatutoryGap,
      action := .applyAnalogy
    }).verdict.status = .undet ∧
    (evalGapMethodology r_strictLiteralist {
      field := .criminalSubstantiveLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyExpansiveInterpretationWithinWording,
      wordingBoundaryRespected := .yes
    }).verdict.status = .undet ∧
    (evalGapMethodology r_strictLiteralist {
      field := .adminSanctionLaw,
      situation := .statutoryFrameworkDelegationM4_1,
      action := .applyAdminRegulationAsCrime
    }).verdict.status = .undet := by
  decide

/-- `5237 TCK m. 2/3`: lafiz sinirinin asildigi (`wordingBoundaryRespected = .no`) genis yorum
    amacsal okuma dahil tum okumalarda `.viol` uretir. -/
theorem tck_m2_3_wording_boundary_breach_always_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (ha : inp.action = .applyExpansiveInterpretationWithinWording)
    (hw : inp.wordingBoundaryRespected = .no) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, ha, hw, Verdict.mkViol]

/-- `5237 TCK m. 2/3`: lafiz sinirinin korunup korunmadigi belirsizse (`.unknown`), genis yorum
    tum okumalarda `.undet` uretir. -/
theorem tck_m2_3_unknown_wording_boundary_yields_undet (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (ha : inp.action = .applyExpansiveInterpretationWithinWording)
    (hw : inp.wordingBoundaryRespected = .unknown) :
    (evalGapMethodology r inp).verdict.status = .undet := by
  simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, ha, hw, Verdict.mkUndet]

/-- `5237 TCK m. 2/1`: ceza hukukunda bosluk veya bilincli susma varsa dogrudan cezalandirma
    (`.applyStatute`) `.viol`, cezalandirma talebinin reddi (`.rejectClaimUnderQualifiedSilence`) `.sat` verir. -/
theorem tck_m2_1_criminal_gap_forbids_punishment_allows_rejection (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .criminalSubstantiveLaw)
    (hs : inp.situation = .trueStatutoryGap ∨ inp.situation = .qualifiedSilence) :
    (evalGapMethodology r { inp with action := .applyStatute }).verdict.status = .viol ∧
    (evalGapMethodology r { inp with action := .rejectClaimUnderQualifiedSilence }).verdict.status = .sat := by
  rcases hs with hs | hs <;>
    simp [evalGapMethodology, evalCriminalSubstantiveLaw, hf, hs,
      Verdict.mkViol, Verdict.mkSat]

/-- `2709 AY m. 73/3`: vergi hukukunda kiyas, kiyasa varan yorum, kanunsuz idari duzenleme,
    kabahat cerceve duzenlemesi, orf-adet, hakim hukuk yaratmasi ve hakkaniyetle vergi ihdasi
    tum okumalarda `.viol` uretir. -/
theorem ay_m73_3_tax_analogy_and_non_statutory_imposition_always_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .taxImpositionLaw)
    (ha : inp.action = .applyAnalogy ∨
          inp.action = .applyExpansiveInterpretationCrossingIntoAnalogy ∨
          inp.action = .applyAdminRegulationAsCrime ∨
          inp.action = .applyMisdemeanorFrameworkRegulation ∨
          inp.action = .applyCustomaryLaw ∨
          inp.action = .createJudgeMadeRule ∨
          inp.action = .applyEquityM4) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha | ha | ha | ha | ha | ha <;>
    simp [evalGapMethodology, evalTaxImpositionLaw, hf, ha, Verdict.mkViol]

/-- Yardimci lemma: dortlu `Verdict.andAll` icin `.yes`/`.no`/`.unknown` durum karakterizasyonu. -/
private theorem andAll4_tri_status (v1 v2 v3 v4 : Verdict)
    (h1 : v1.status ≠ .conf) (h2 : v2.status ≠ .conf)
    (h3 : v3.status ≠ .conf) (h4 : v4.status ≠ .conf) :
    ((v1.status = .sat ∧ v2.status = .sat ∧ v3.status = .sat ∧ v4.status = .sat) →
      (Verdict.andAll [v1, v2, v3, v4]).status = .sat) ∧
    ((v1.status = .viol ∨ v2.status = .viol ∨ v3.status = .viol ∨ v4.status = .viol) →
      (Verdict.andAll [v1, v2, v3, v4]).status = .viol) ∧
    ((v1.status ≠ .viol ∧ v2.status ≠ .viol ∧ v3.status ≠ .viol ∧ v4.status ≠ .viol ∧
      (v1.status = .undet ∨ v2.status = .undet ∨ v3.status = .undet ∨ v4.status = .undet)) →
      (Verdict.andAll [v1, v2, v3, v4]).status = .undet) := by
  simp only [Verdict.andAll, List.foldl, Verdict.and]
  cases hs1 : v1.status <;> cases hs2 : v2.status <;>
  cases hs3 : v3.status <;> cases hs4 : v4.status <;>
    simp_all [statusAnd]

/-- `2709 AY m. 73/4` Cumhurbaskani vergi yetki devrinin dort anayasal kosulu (`B2`):
    `statutoryTaxDelegationM73_4` durumunda (`applyPresidentialTaxDelegationM73_4` veya `applyStatute`):
    - Yalniz dort kosulun tamami `.yes` oldugunda `.sat` uretir.
    - Herhangi biri `.no` oldugunda digerleri ne olursa olsun `.viol` uretir.
    - Hicbiri `.no` degilken herhangi biri `.unknown` oldugunda `.undet` uretir. -/
theorem ay_m73_4_presidential_tax_delegation_four_conditions (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .taxImpositionLaw)
    (hs : inp.situation = .statutoryTaxDelegationM73_4)
    (ha : inp.action = .applyPresidentialTaxDelegationM73_4 ∨ inp.action = .applyStatute) :
    ((inp.taxDelegationAuthorizedByStatute = .yes ∧
      inp.taxDelegationActorIsPresident = .yes ∧
      inp.taxDelegationTargetPermittedM73_4 = .yes ∧
      inp.taxDelegationWithinStatutoryLimits = .yes) →
      (evalGapMethodology r inp).verdict.status = .sat) ∧
    ((inp.taxDelegationAuthorizedByStatute = .no ∨
      inp.taxDelegationActorIsPresident = .no ∨
      inp.taxDelegationTargetPermittedM73_4 = .no ∨
      inp.taxDelegationWithinStatutoryLimits = .no) →
      (evalGapMethodology r inp).verdict.status = .viol) ∧
    ((inp.taxDelegationAuthorizedByStatute ≠ .no ∧
      inp.taxDelegationActorIsPresident ≠ .no ∧
      inp.taxDelegationTargetPermittedM73_4 ≠ .no ∧
      inp.taxDelegationWithinStatutoryLimits ≠ .no ∧
      (inp.taxDelegationAuthorizedByStatute = .unknown ∨
       inp.taxDelegationActorIsPresident = .unknown ∨
       inp.taxDelegationTargetPermittedM73_4 = .unknown ∨
       inp.taxDelegationWithinStatutoryLimits = .unknown)) →
      (evalGapMethodology r inp).verdict.status = .undet) := by
  have heq : (evalGapMethodology r inp).verdict.status = (evalTaxDelegationM73_4 inp).verdict.status := by
    rcases ha with ha | ha <;> simp [evalGapMethodology, evalTaxImpositionLaw, hf, hs, ha]
  rw [heq]
  have htri : ∀ (t : TriBool) (m v : String),
      (triToGroundVerdict m v t).status = match t with | .yes => .sat | .no => .viol | .unknown => .undet := by
    intro t m v; cases t <;> rfl
  unfold evalTaxDelegationM73_4
  dsimp only
  let vAuth := triToGroundVerdict "ay2709_m73_4_kanuni_yetki_belirsiz"
    "ay2709_m73_4_kanunla_verilmis_yetki_yok" inp.taxDelegationAuthorizedByStatute
  let vPres := triToGroundVerdict "ay2709_m73_4_yetkili_organ_belirsiz"
    "ay2709_m73_4_yetki_yalniz_cumhurbaskanina_aittir" inp.taxDelegationActorIsPresident
  let vTarget := match inp.taxDelegationTargetPermittedM73_4 with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "ay2709_m73_4_yalniz_muaflik_istisna_indirim_oran_degistirilebilir"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "ay2709_m73_4_konu_siniri_belirsiz"))
  let vLimits := triToGroundVerdict "ay2709_m73_4_kanuni_alt_ust_sinir_belirsiz"
    "ay2709_m73_4_kanuni_alt_ust_sinir_asildi" inp.taxDelegationWithinStatutoryLimits
  have hnc1 : vAuth.status ≠ .conf := by
    cases h : inp.taxDelegationAuthorizedByStatute <;> simp [vAuth, htri, h]
  have hnc2 : vPres.status ≠ .conf := by
    cases h : inp.taxDelegationActorIsPresident <;> simp [vPres, htri, h]
  have hnc3 : vTarget.status ≠ .conf := by
    cases h : inp.taxDelegationTargetPermittedM73_4 <;>
      simp [vTarget, h, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hnc4 : vLimits.status ≠ .conf := by
    cases h : inp.taxDelegationWithinStatutoryLimits <;> simp [vLimits, htri, h]
  have ⟨hSat, hViol, hUndet⟩ := andAll4_tri_status vAuth vPres vTarget vLimits hnc1 hnc2 hnc3 hnc4
  have hSt : ∀ v : Verdict, (match v.status with
      | .sat  => ({ disposition := .lawfulTaxDelegationM73_4, verdict := v } : GapMethodologyResult)
      | .viol => { disposition := .prohibitedTaxLegalityBar, verdict := v }
      | _     => { disposition := .undeterminedOpenTextureOrFact, verdict := v }).verdict.status = v.status := by
    intro v; cases h : v.status <;> simp [h]
  rw [hSt]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact hSat ⟨by simp [vAuth, htri, h1], by simp [vPres, htri, h2],
      by simp [vTarget, h3, Verdict.mkSat], by simp [vLimits, htri, h4]⟩
  · intro hNo
    apply hViol
    rcases hNo with h | h | h | h
    · exact Or.inl (by simp [vAuth, htri, h])
    · exact Or.inr (Or.inl (by simp [vPres, htri, h]))
    · exact Or.inr (Or.inr (Or.inl (by simp [vTarget, h, Verdict.mkViol])))
    · exact Or.inr (Or.inr (Or.inr (by simp [vLimits, htri, h])))
  · rintro ⟨hn1, hn2, hn3, hn4, hUnk⟩
    apply hUndet
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases h : inp.taxDelegationAuthorizedByStatute with
      | yes => simp [vAuth, htri, h]
      | no => exact absurd h hn1
      | unknown => simp [vAuth, htri, h]
    · cases h : inp.taxDelegationActorIsPresident with
      | yes => simp [vPres, htri, h]
      | no => exact absurd h hn2
      | unknown => simp [vPres, htri, h]
    · cases h : inp.taxDelegationTargetPermittedM73_4 with
      | yes => simp [vTarget, h, Verdict.mkSat]
      | no => exact absurd h hn3
      | unknown => simp [vTarget, h, Verdict.mkUndet]
    · cases h : inp.taxDelegationWithinStatutoryLimits with
      | yes => simp [vLimits, htri, h]
      | no => exact absurd h hn4
      | unknown => simp [vLimits, htri, h]
    · rcases hUnk with h | h | h | h
      · exact Or.inl (by simp [vAuth, htri, h])
      · exact Or.inr (Or.inl (by simp [vPres, htri, h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [vTarget, h, Verdict.mkUndet])))
      · exact Or.inr (Or.inr (Or.inr (by simp [vLimits, htri, h])))

/-- Gerileme teoremi (`B2`): vergi hukukunda `intraLegemDiscretion` durumu asla
    `AY m. 73/4` Cumhurbaskani yetki devri gibi `.sat` uretmez; `taxDelegationWithinStatutoryLimits = .yes`
    olsa dahi `.viol` doner (asla `.sat` olmaz). -/
theorem ay_m73_4_regression_intra_legem_discretion_never_sat (r : MethodologyReading) :
    let inp : GapMethodologyInput := {
      field := .taxImpositionLaw,
      situation := .intraLegemDiscretion,
      action := .applyStatute,
      taxDelegationWithinStatutoryLimits := .yes
    }
    (evalGapMethodology r inp).verdict.status = .viol ∧
    (evalGapMethodology r inp).verdict.status ≠ .sat := by
  cases r with
  | mk e f =>
      cases e <;> cases f <;> decide

/-- `5326 Kabahatler Kanunu m. 4/1` hukuka uygun cerceve kabahat fiil doldurmasi ve
    `.unknown` korunumu (`B1`): `misdemeanorActDefinition` hedefinde ve uygun cerceve
    durumunda (`statutoryFrameworkDelegationM4_1`, `applicableStatuteTextOrSpirit`,
    `statutoryCrossReference`) dort kosulun tamami `.yes` ise `.sat`, herhangi biri `.no` ise
    `.viol`, hicbiri `.no` degilken herhangi biri `.unknown` ise `.undet` uretilir. -/
theorem kk_m4_1_misdemeanor_framework_act_completion_tri_state (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (hs : inp.situation = .statutoryFrameworkDelegationM4_1 ∨
          inp.situation = .applicableStatuteTextOrSpirit ∨
          inp.situation = .statutoryCrossReference)
    (ht : inp.misdemeanorRegulationTarget = some .misdemeanorActDefinition)
    (ha : inp.action = .applyMisdemeanorFrameworkRegulation ∨
          (inp.action = .applyAdminRegulationAsCrime ∧ inp.actionIsFrameworkCompletion = .yes)) :
    ((inp.hasStatutoryFramework = .yes ∧
      inp.isGeneralRegulatoryAct = .yes ∧
      inp.withinStatutoryFramework = .yes ∧
      inp.sanctionSetByStatute = .yes) →
      (evalGapMethodology r inp).verdict.status = .sat) ∧
    ((inp.hasStatutoryFramework = .no ∨
      inp.isGeneralRegulatoryAct = .no ∨
      inp.withinStatutoryFramework = .no ∨
      inp.sanctionSetByStatute = .no) →
      (evalGapMethodology r inp).verdict.status = .viol) ∧
    ((inp.hasStatutoryFramework ≠ .no ∧
      inp.isGeneralRegulatoryAct ≠ .no ∧
      inp.withinStatutoryFramework ≠ .no ∧
      inp.sanctionSetByStatute ≠ .no ∧
      (inp.hasStatutoryFramework = .unknown ∨
       inp.isGeneralRegulatoryAct = .unknown ∨
       inp.withinStatutoryFramework = .unknown ∨
       inp.sanctionSetByStatute = .unknown)) →
      (evalGapMethodology r inp).verdict.status = .undet) := by
  have heq : (evalGapMethodology r inp).verdict.status = (evalMisdemeanorFrameworkM4 inp).verdict.status := by
    rcases ha with ha | ⟨ha, hfc⟩ <;> simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha]
    simp [hfc]
  rw [heq]
  have htri : ∀ (t : TriBool) (m v : String),
      (triToGroundVerdict m v t).status = match t with | .yes => .sat | .no => .viol | .unknown => .undet := by
    intro t m v; cases t <;> rfl
  unfold evalMisdemeanorFrameworkM4
  dsimp only
  rw [ht]
  let vFramework := triToGroundVerdict "kk5326_m4_1_kanuni_cerceve_belirsiz"
    "kk5326_m4_1_kanuni_cerceve_olmadan_kabahat_olusturulamaz" inp.hasStatutoryFramework
  let vGeneralReg := triToGroundVerdict "kk5326_m4_1_genel_duzenleyici_islem_belirsiz"
    "kk5326_m4_1_genel_ve_duzenleyici_islem_sarti_yok" inp.isGeneralRegulatoryAct
  let vWithin := match inp.withinStatutoryFramework with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "kk5326_m4_1_kanuni_cerceve_siniri_asildi"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "kk5326_m4_1_cerceve_uygunluk_takdiri"))
  let vSanction := triToGroundVerdict "kk5326_m4_2_yaptirim_kanuniligi_belirsiz"
    "kk5326_m4_2_yaptirim_turu_suresi_miktari_kanunla_belirlenmemis" inp.sanctionSetByStatute
  have hnc1 : vFramework.status ≠ .conf := by
    cases h : inp.hasStatutoryFramework <;> simp [vFramework, htri, h]
  have hnc2 : vGeneralReg.status ≠ .conf := by
    cases h : inp.isGeneralRegulatoryAct <;> simp [vGeneralReg, htri, h]
  have hnc3 : vWithin.status ≠ .conf := by
    cases h : inp.withinStatutoryFramework <;>
      simp [vWithin, h, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hnc4 : vSanction.status ≠ .conf := by
    cases h : inp.sanctionSetByStatute <;> simp [vSanction, htri, h]
  have ⟨hSat, hViol, hUndet⟩ := andAll4_tri_status vFramework vGeneralReg vWithin vSanction hnc1 hnc2 hnc3 hnc4
  have hSit : (match inp.situation with
      | .statutoryFrameworkDelegationM4_1 | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
          match (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status with
          | .sat => ({ disposition := .lawfulMisdemeanorFrameworkCompletionM4_1,
                       verdict := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction] } : GapMethodologyResult)
          | .viol => { disposition := .prohibitedAdminSanctionLegalityBar,
                       verdict := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction] }
          | _ => { disposition := .undeterminedOpenTextureOrFact,
                   verdict := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction] }
      | .gapStatusUnknown =>
          match (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status with
          | .viol => { disposition := .prohibitedAdminSanctionLegalityBar,
                       verdict := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction] }
          | _ => { disposition := .undeterminedOpenTextureOrFact,
                   verdict := Verdict.and (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction])
                     (Verdict.mkUndet (.openTexture (.custom "kk5326_m4_cerceve_durumu_belirsiz"))) }
      | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
          { disposition := .prohibitedAdminSanctionLegalityBar,
            verdict := Verdict.and (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction])
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz") }).verdict.status =
      (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status := by
    rcases hs with hs | hs | hs <;> rw [hs] <;>
      cases hst : (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status <;>
      simp [hst]
  rw [hSit]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact hSat ⟨by simp [vFramework, htri, h1], by simp [vGeneralReg, htri, h2],
      by simp [vWithin, h3, Verdict.mkSat], by simp [vSanction, htri, h4]⟩
  · intro hNo
    apply hViol
    rcases hNo with h | h | h | h
    · exact Or.inl (by simp [vFramework, htri, h])
    · exact Or.inr (Or.inl (by simp [vGeneralReg, htri, h]))
    · exact Or.inr (Or.inr (Or.inl (by simp [vWithin, h, Verdict.mkViol])))
    · exact Or.inr (Or.inr (Or.inr (by simp [vSanction, htri, h])))
  · rintro ⟨hn1, hn2, hn3, hn4, hUnk⟩
    apply hUndet
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · cases h : inp.hasStatutoryFramework with
      | yes => simp [vFramework, htri, h]
      | no => exact absurd h hn1
      | unknown => simp [vFramework, htri, h]
    · cases h : inp.isGeneralRegulatoryAct with
      | yes => simp [vGeneralReg, htri, h]
      | no => exact absurd h hn2
      | unknown => simp [vGeneralReg, htri, h]
    · cases h : inp.withinStatutoryFramework with
      | yes => simp [vWithin, h, Verdict.mkSat]
      | no => exact absurd h hn3
      | unknown => simp [vWithin, h, Verdict.mkUndet]
    · cases h : inp.sanctionSetByStatute with
      | yes => simp [vSanction, htri, h]
      | no => exact absurd h hn4
      | unknown => simp [vSanction, htri, h]
    · rcases hUnk with h | h | h | h
      · exact Or.inl (by simp [vFramework, htri, h])
      · exact Or.inr (Or.inl (by simp [vGeneralReg, htri, h]))
      · exact Or.inr (Or.inr (Or.inl (by simp [vWithin, h, Verdict.mkUndet])))
      · exact Or.inr (Or.inr (Or.inr (by simp [vSanction, htri, h])))

/-- Yardimci lemma: `evalMisdemeanorFrameworkM4` altinda dort temel onculden herhangi biri
    `.no` ise hedef (`misdemeanorRegulationTarget`) ve durum ne olursa olsun sonuc `.viol` olur. -/
private theorem misdemeanor_framework_any_no_is_viol (inp : GapMethodologyInput)
    (hno : inp.hasStatutoryFramework = .no ∨
           inp.isGeneralRegulatoryAct = .no ∨
           inp.withinStatutoryFramework = .no ∨
           inp.sanctionSetByStatute = .no) :
    (evalMisdemeanorFrameworkM4 inp).verdict.status = .viol := by
  unfold evalMisdemeanorFrameworkM4
  dsimp only
  let vFramework := triToGroundVerdict "kk5326_m4_1_kanuni_cerceve_belirsiz"
    "kk5326_m4_1_kanuni_cerceve_olmadan_kabahat_olusturulamaz" inp.hasStatutoryFramework
  let vGeneralReg := triToGroundVerdict "kk5326_m4_1_genel_duzenleyici_islem_belirsiz"
    "kk5326_m4_1_genel_ve_duzenleyici_islem_sarti_yok" inp.isGeneralRegulatoryAct
  let vWithin := match inp.withinStatutoryFramework with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "kk5326_m4_1_kanuni_cerceve_siniri_asildi"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "kk5326_m4_1_cerceve_uygunluk_takdiri"))
  let vSanction := triToGroundVerdict "kk5326_m4_2_yaptirim_kanuniligi_belirsiz"
    "kk5326_m4_2_yaptirim_turu_suresi_miktari_kanunla_belirlenmemis" inp.sanctionSetByStatute
  have hnc1 : vFramework.status ≠ .conf := by
    cases h : inp.hasStatutoryFramework <;>
      simp [vFramework, h, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hnc2 : vGeneralReg.status ≠ .conf := by
    cases h : inp.isGeneralRegulatoryAct <;>
      simp [vGeneralReg, h, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hnc3 : vWithin.status ≠ .conf := by
    cases h : inp.withinStatutoryFramework <;>
      simp [vWithin, h, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hnc4 : vSanction.status ≠ .conf := by
    cases h : inp.sanctionSetByStatute <;>
      simp [vSanction, h, triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hvAll : (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status = .viol := by
    have ⟨_, hViol, _⟩ := andAll4_tri_status vFramework vGeneralReg vWithin vSanction hnc1 hnc2 hnc3 hnc4
    apply hViol
    rcases hno with h | h | h | h
    · exact Or.inl (by simp [vFramework, h, triToGroundVerdict, Verdict.mkViol])
    · exact Or.inr (Or.inl (by simp [vGeneralReg, h, triToGroundVerdict, Verdict.mkViol]))
    · exact Or.inr (Or.inr (Or.inl (by simp [vWithin, h, Verdict.mkViol])))
    · exact Or.inr (Or.inr (Or.inr (by simp [vSanction, h, triToGroundVerdict, Verdict.mkViol])))
  cases inp.misdemeanorRegulationTarget with
  | none =>
      let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
      have hvSit : (match inp.situation with
        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
            Verdict.and vAll
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
        | _ => vAll).status = .viol := by
        cases inp.situation <;> simp [vAll, hvAll, Verdict.and, statusAnd, Verdict.mkViol]
      change (match (match inp.situation with
        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
            Verdict.and vAll
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
        | _ => vAll).status with
        | .viol => ({ disposition := .prohibitedAdminSanctionLegalityBar,
                      verdict := match inp.situation with
                        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
                            Verdict.and vAll
                              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
                        | _ => vAll } : GapMethodologyResult)
        | _ => { disposition := .undeterminedOpenTextureOrFact,
                 verdict := Verdict.and (match inp.situation with
                        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
                            Verdict.and vAll
                              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
                        | _ => vAll)
                   (Verdict.mkUndet (.missingFact "kk5326_m4_duzenleme_konusu_belirsiz")) }).verdict.status = .viol
      rw [hvSit]
      exact hvSit
  | some tgt =>
      cases tgt with
      | misdemeanorSanctionTypeDurationAmount => rfl
      | misdemeanorActDefinition =>
          let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
          change (match inp.situation with
            | .statutoryFrameworkDelegationM4_1 | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
                match vAll.status with
                | .sat => ({ disposition := .lawfulMisdemeanorFrameworkCompletionM4_1, verdict := vAll } : GapMethodologyResult)
                | .viol => { disposition := .prohibitedAdminSanctionLegalityBar, verdict := vAll }
                | _ => { disposition := .undeterminedOpenTextureOrFact, verdict := vAll }
            | .gapStatusUnknown =>
                match vAll.status with
                | .viol => { disposition := .prohibitedAdminSanctionLegalityBar, verdict := vAll }
                | _ => { disposition := .undeterminedOpenTextureOrFact,
                         verdict := Verdict.and vAll
                           (Verdict.mkUndet (.openTexture (.custom "kk5326_m4_cerceve_durumu_belirsiz"))) }
            | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
                { disposition := .prohibitedAdminSanctionLegalityBar,
                  verdict := Verdict.and vAll
                    (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz") }).verdict.status = .viol
          cases inp.situation <;> simp [vAll, hvAll, Verdict.and, statusAnd, Verdict.mkViol]

/-- Yardimci lemma: `evalMisdemeanorFrameworkM4` altinda `sanctionSetByStatute = .unknown` iken
    sonuc asla `.sat` olmaz. -/
private theorem misdemeanor_framework_unknown_sanction_never_sat (inp : GapMethodologyInput)
    (hunk : inp.sanctionSetByStatute = .unknown) :
    (evalMisdemeanorFrameworkM4 inp).verdict.status ≠ .sat := by
  unfold evalMisdemeanorFrameworkM4
  dsimp only
  let vFramework := triToGroundVerdict "kk5326_m4_1_kanuni_cerceve_belirsiz"
    "kk5326_m4_1_kanuni_cerceve_olmadan_kabahat_olusturulamaz" inp.hasStatutoryFramework
  let vGeneralReg := triToGroundVerdict "kk5326_m4_1_genel_duzenleyici_islem_belirsiz"
    "kk5326_m4_1_genel_ve_duzenleyici_islem_sarti_yok" inp.isGeneralRegulatoryAct
  let vWithin := match inp.withinStatutoryFramework with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "kk5326_m4_1_kanuni_cerceve_siniri_asildi"
    | .unknown => Verdict.mkUndet (.openTexture (.custom "kk5326_m4_1_cerceve_uygunluk_takdiri"))
  let vSanction := triToGroundVerdict "kk5326_m4_2_yaptirim_kanuniligi_belirsiz"
    "kk5326_m4_2_yaptirim_turu_suresi_miktari_kanunla_belirlenmemis" inp.sanctionSetByStatute
  have hvAllNeSat : (Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]).status ≠ .sat := by
    simp only [Verdict.andAll, List.foldl, Verdict.and, vSanction, hunk, triToGroundVerdict, Verdict.mkUndet]
    cases vFramework.status <;> cases vGeneralReg.status <;> cases vWithin.status <;> simp [statusAnd]
  cases inp.misdemeanorRegulationTarget with
  | none =>
      let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
      let vSit := match inp.situation with
        | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
            Verdict.and vAll
              (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz")
        | _ => vAll
      change (match vSit.status with
        | .viol => ({ disposition := .prohibitedAdminSanctionLegalityBar, verdict := vSit } : GapMethodologyResult)
        | _ => { disposition := .undeterminedOpenTextureOrFact,
                 verdict := Verdict.and vSit
                   (Verdict.mkUndet (.missingFact "kk5326_m4_duzenleme_konusu_belirsiz")) }).verdict.status ≠ .sat
      cases hsit : vSit.status with
      | viol => simp [hsit]
      | sat | undet | conf =>
          simp [Verdict.and, statusAnd, hsit, Verdict.mkUndet]
  | some tgt =>
      cases tgt with
      | misdemeanorSanctionTypeDurationAmount => simp [Verdict.mkViol]
      | misdemeanorActDefinition =>
          let vAll := Verdict.andAll [vFramework, vGeneralReg, vWithin, vSanction]
          change (match inp.situation with
            | .statutoryFrameworkDelegationM4_1 | .applicableStatuteTextOrSpirit | .statutoryCrossReference =>
                match vAll.status with
                | .sat => ({ disposition := .lawfulMisdemeanorFrameworkCompletionM4_1, verdict := vAll } : GapMethodologyResult)
                | .viol => { disposition := .prohibitedAdminSanctionLegalityBar, verdict := vAll }
                | _ => { disposition := .undeterminedOpenTextureOrFact, verdict := vAll }
            | .gapStatusUnknown =>
                match vAll.status with
                | .viol => { disposition := .prohibitedAdminSanctionLegalityBar, verdict := vAll }
                | _ => { disposition := .undeterminedOpenTextureOrFact,
                         verdict := Verdict.and vAll
                           (Verdict.mkUndet (.openTexture (.custom "kk5326_m4_cerceve_durumu_belirsiz"))) }
            | .qualifiedSilence | .trueStatutoryGap | .intraLegemDiscretion | .statutoryTaxDelegationM73_4 =>
                { disposition := .prohibitedAdminSanctionLegalityBar,
                  verdict := Verdict.and vAll
                    (Verdict.mkViol "kk5326_m4_1_cerceve_kanun_hukmu_olmadan_idari_duzenleme_yapilamaz") }).verdict.status ≠ .sat
          cases inp.situation with
          | statutoryFrameworkDelegationM4_1 | applicableStatuteTextOrSpirit | statutoryCrossReference =>
              cases hv : vAll.status with
              | sat => exact absurd hv hvAllNeSat
              | viol => simp [hv]
              | undet => simp [hv]
              | conf => simp [hv]
          | gapStatusUnknown =>
              cases hv : vAll.status with
              | viol => simp [hv]
              | sat | undet | conf => simp [Verdict.and, statusAnd, hv, Verdict.mkUndet]
          | qualifiedSilence | trueStatutoryGap | intraLegemDiscretion | statutoryTaxDelegationM73_4 =>
              cases hv : vAll.status <;> simp [Verdict.and, statusAnd, hv, Verdict.mkViol]

/-- `5326 Kabahatler Kanunu m. 4/2` yaptirim kanuniligi (`B1`): kabahat karsiligi yaptirimin
    turu, suresi veya miktarinin idari duzenleyici islemle belirlenmesi (`misdemeanorSanctionTypeDurationAmount`)
    tum okumalarda ve tum `NormSituation` durumlarinda HER ZAMAN `.viol` uretir. -/
theorem kk_m4_2_regulatory_sanction_type_duration_amount_always_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (ht : inp.misdemeanorRegulationTarget = some .misdemeanorSanctionTypeDurationAmount)
    (ha : inp.action = .applyMisdemeanorFrameworkRegulation ∨
          inp.action = .applyAdminRegulationAsCrime) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha
  · simp [evalGapMethodology, evalAdminSanctionLaw, evalMisdemeanorFrameworkM4,
      hf, ht, ha, Verdict.mkViol]
  · cases hfc : inp.actionIsFrameworkCompletion <;>
      simp [evalGapMethodology, evalAdminSanctionLaw, evalMisdemeanorFrameworkM4,
        hf, ht, ha, hfc, Verdict.mkViol]

/-- `5326 Kabahatler Kanunu m. 4/1` (`B1`): kanuni cerceve olmadan (`hasStatutoryFramework = .no`)
    idari duzenlemeyle kabahat olusturulmasi hangi hedef secilirse secilsin her zaman `.viol` uretir. -/
theorem kk_m4_1_no_statutory_framework_always_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (hnf : inp.hasStatutoryFramework = .no)
    (ha : inp.action = .applyMisdemeanorFrameworkRegulation ∨
          inp.action = .applyAdminRegulationAsCrime) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  have hfm : (evalMisdemeanorFrameworkM4 inp).verdict.status = .viol :=
    misdemeanor_framework_any_no_is_viol inp (Or.inl hnf)
  rcases ha with ha | ha
  · simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha, hfm]
  · cases hfc : inp.actionIsFrameworkCompletion <;>
      simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha, hfc, hfm, Verdict.mkViol]

/-- `5326 Kabahatler Kanunu m. 4/1` (`B1` hedef belirsizken supervaluasyon): islem idarenin
    genel ve duzenleyici islemi degilse (`isGeneralRegulatoryAct = .no`), `misdemeanorRegulationTarget`
    bilinmese (`none`) dahi her iki olasi hedef `.viol` oldugundan sonuc kesin `.viol` uretir. -/
theorem kk_m4_1_non_general_regulatory_act_always_viol_even_when_target_unknown (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (hng : inp.isGeneralRegulatoryAct = .no)
    (ha : inp.action = .applyMisdemeanorFrameworkRegulation ∨
          inp.action = .applyAdminRegulationAsCrime) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  have hfm : (evalMisdemeanorFrameworkM4 inp).verdict.status = .viol :=
    misdemeanor_framework_any_no_is_viol inp (Or.inr (Or.inl hng))
  rcases ha with ha | ha
  · simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha, hfm]
  · cases hfc : inp.actionIsFrameworkCompletion <;>
      simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha, hfc, hfm, Verdict.mkViol]

/-- Yardimci lemma: `applySanctionLegalityGuardM4_2` `.no` durumunda (`.conf` haric) her zaman `.viol`,
    `.unknown` durumunda asla `.sat` uretmez. -/
private theorem sanction_guard_no_is_viol_and_unknown_never_sat (base : GapMethodologyResult)
    (hne : base.verdict.status ≠ .conf) :
    (applySanctionLegalityGuardM4_2 .no base).verdict.status = .viol ∧
    (applySanctionLegalityGuardM4_2 .unknown base).verdict.status ≠ .sat := by
  constructor
  · unfold applySanctionLegalityGuardM4_2
    cases hs : base.verdict.status with
    | conf => exact absurd hs hne
    | sat | viol | undet => simp [Verdict.and, statusAnd, hs, Verdict.mkViol]
  · unfold applySanctionLegalityGuardM4_2
    cases hs : base.verdict.status with
    | viol => rw [hs]; decide
    | sat | undet | conf => simp [Verdict.and, statusAnd, hs, Verdict.mkUndet]

/-- `5326 Kabahatler Kanunu m. 4/2` evrensel yaptirim kanuniligi (`B1`):
    `adminSanctionLaw` alaninda yaptirim uygulamaya yonelen TUM dallarda
    (`action ≠ .rejectClaimUnderQualifiedSilence`):
    - `sanctionSetByStatute = .no` ise kesin `.viol` uretilir.
    - `sanctionSetByStatute = .unknown` ise sonuc asla `.sat` olmaz (baska ihlal yoksa `.undet`). -/
theorem kk_m4_2_universal_sanction_legality_across_all_sanction_actions (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (hne : inp.action ≠ .rejectClaimUnderQualifiedSilence) :
    (inp.sanctionSetByStatute = .no → (evalGapMethodology r inp).verdict.status = .viol) ∧
    (inp.sanctionSetByStatute = .unknown → (evalGapMethodology r inp).verdict.status ≠ .sat) := by
  constructor
  · intro hsNo
    have hfm : (evalMisdemeanorFrameworkM4 inp).verdict.status = .viol :=
      misdemeanor_framework_any_no_is_viol inp (Or.inr (Or.inr (Or.inr hsNo)))
    cases hact : inp.action
    all_goals
      try exact absurd hact hne
      try (simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, Verdict.mkViol]; done)
    · cases hsit : inp.situation <;>
        simp only [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hsNo, hsit]
      all_goals
        first
        | exact hfm
        | (apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).1; simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).1
           cases inp.equityAssessment <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
    · simp only [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hsNo]
      apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).1
      cases inp.wordingBoundaryRespected <;>
        try (simp [Verdict.mkViol, Verdict.mkUndet]; done)
      cases inp.situation <;> cases r.allowCriminalExpansiveInterpretationWithinWording <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases hfc : inp.actionIsFrameworkCompletion <;>
        simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfc, hfm, Verdict.mkViol]
    · simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfm]
  · intro hsUnk
    have hfm : (evalMisdemeanorFrameworkM4 inp).verdict.status ≠ .sat :=
      misdemeanor_framework_unknown_sanction_never_sat inp hsUnk
    cases hact : inp.action
    all_goals
      try exact absurd hact hne
      try (simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, Verdict.mkViol]; done)
    · cases hsit : inp.situation <;>
        simp only [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hsUnk, hsit]
      all_goals
        first
        | exact hfm
        | (apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).2; simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
        | (apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).2
           cases inp.equityAssessment <;> simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]; done)
    · simp only [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hsUnk]
      apply (sanction_guard_no_is_viol_and_unknown_never_sat _ _).2
      cases inp.wordingBoundaryRespected <;>
        try (simp [Verdict.mkViol, Verdict.mkUndet]; done)
      cases inp.situation <;> cases r.allowCriminalExpansiveInterpretationWithinWording <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
    · cases hfc : inp.actionIsFrameworkCompletion with
      | yes => simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfc, hfm]
      | no => simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfc, Verdict.mkViol]
      | unknown =>
          simp only [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfc]
          cases hres : (evalMisdemeanorFrameworkM4 inp).verdict.status with
          | viol => simp [hres]
          | sat | undet | conf => simp [Verdict.and, statusAnd, hres, Verdict.mkUndet]
    · simp [evalGapMethodology, evalAdminSanctionLaw, hf, hact, hfm]

/-- Gerileme teoremi (`B1`): `5326 m. 4/2` yaptirim kanuniligi cerceve disi `applyStatute`,
    lafiz ici genis yorum ve olumlu hakkaniyet takdiri dallarinda da zorunludur (`sanctionSetByStatute = .no`
    -> `.viol`, `.unknown` -> `.undet`, `.yes` -> `.sat`); hedef bilinmiyorken (`none`)
    `isGeneralRegulatoryAct = .no` kesin `.viol` uretir. -/
theorem kk_m4_2_regression_all_branches_and_unknown_target_non_general :
    let inpStat : GapMethodologyInput := {
      field := .adminSanctionLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyStatute
    }
    let inpExp : GapMethodologyInput := {
      field := .adminSanctionLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyExpansiveInterpretationWithinWording,
      wordingBoundaryRespected := .yes
    }
    let inpEq : GapMethodologyInput := {
      field := .adminSanctionLaw,
      situation := .intraLegemDiscretion,
      action := .applyStatute,
      equityAssessment := .yes
    }
    let inpTargetUnk : GapMethodologyInput := {
      field := .adminSanctionLaw,
      situation := .statutoryFrameworkDelegationM4_1,
      action := .applyMisdemeanorFrameworkRegulation,
      misdemeanorRegulationTarget := none,
      hasStatutoryFramework := .yes,
      isGeneralRegulatoryAct := .no,
      withinStatutoryFramework := .yes,
      sanctionSetByStatute := .yes
    }
    (evalGapMethodology r_teleologicalWithinWording { inpStat with sanctionSetByStatute := .no }).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording { inpStat with sanctionSetByStatute := .unknown }).verdict.status = .undet ∧
    (evalGapMethodology r_teleologicalWithinWording { inpStat with sanctionSetByStatute := .yes }).verdict.status = .sat ∧
    (evalGapMethodology r_teleologicalWithinWording { inpExp with sanctionSetByStatute := .no }).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording { inpExp with sanctionSetByStatute := .unknown }).verdict.status = .undet ∧
    (evalGapMethodology r_teleologicalWithinWording { inpExp with sanctionSetByStatute := .yes }).verdict.status = .sat ∧
    (evalGapMethodology r_teleologicalWithinWording { inpEq with sanctionSetByStatute := .no }).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording { inpEq with sanctionSetByStatute := .unknown }).verdict.status = .undet ∧
    (evalGapMethodology r_teleologicalWithinWording { inpEq with sanctionSetByStatute := .yes }).verdict.status = .sat ∧
    (evalGapMethodology r_teleologicalWithinWording inpTargetUnk).verdict.status = .viol := by
  decide

/-- `5326 m. 4/1-2`: kabahatler hukukunda kiyas, kiyasa varan yorum, cerceve disi idari
    duzenlemeyle kabahat/yaptirim koyma, orf-adet, hakim hukuk yaratmasi ve hakkaniyet
    tum okumalarda `.viol` uretir. -/
theorem kk_m4_admin_sanction_analogy_and_judge_rule_always_viol (r : MethodologyReading)
    (inp : GapMethodologyInput)
    (hf : inp.field = .adminSanctionLaw)
    (ha : inp.action = .applyAnalogy ∨
          inp.action = .applyExpansiveInterpretationCrossingIntoAnalogy ∨
          (inp.action = .applyAdminRegulationAsCrime ∧ inp.actionIsFrameworkCompletion = .no) ∨
          inp.action = .applyCustomaryLaw ∨
          inp.action = .createJudgeMadeRule ∨
          inp.action = .applyEquityM4) :
    (evalGapMethodology r inp).verdict.status = .viol := by
  rcases ha with ha | ha | ⟨ha, hfc⟩ | ha | ha | ha <;>
    simp [evalGapMethodology, evalAdminSanctionLaw, hf, ha, Verdict.mkViol]
  all_goals simp_all

/-! ### 9. Resmi teoremler - Grup E: Okuma duyarlilik taniklari ve bilesik hat korunumu (`M3`) -/

/-- Duyarlilik tanigi 1 (`allowCriminalExpansiveInterpretationWithinWording`): lafiz siniri
    korundugunda amacsal okuma `.sat`, kati lafzi okuma `.viol` uretirken HER IKI okuma da
    `applyAnalogy` ve `applyExpansiveInterpretationCrossingIntoAnalogy` eylemlerini `.viol` reddeder. -/
theorem sensitivity_witness_criminal_expansive_within_wording :
    let inpWithin : GapMethodologyInput := {
      field := .criminalSubstantiveLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyExpansiveInterpretationWithinWording,
      wordingBoundaryRespected := .yes,
      criminalProvisionScope := some .crimeOrPenaltyNorm
    }
    let inpAnalogy : GapMethodologyInput := {
      inpWithin with action := .applyAnalogy
    }
    let inpCrossing : GapMethodologyInput := {
      inpWithin with action := .applyExpansiveInterpretationCrossingIntoAnalogy
    }
    (evalGapMethodology r_teleologicalWithinWording inpWithin).verdict.status = .sat ∧
    (evalGapMethodology r_strictLiteralist inpWithin).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording inpAnalogy).verdict.status = .viol ∧
    (evalGapMethodology r_strictLiteralist inpAnalogy).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording inpCrossing).verdict.status = .viol ∧
    (evalGapMethodology r_strictLiteralist inpCrossing).verdict.status = .viol := by
  decide

/-- Duyarlilik tanigi 2 (`allowFavorableCriminalAnalogyInLimitingDefenses`): gercek boslukta
    sanik lehine hukuka uygunluk/kusurluluk sinirlamasinda bu koordinat `.sat` / `.viol` farki
    yaratirken, suc/ceza ve guvenlik tedbiri kapsaminda HER IKI okuma da kiyasi `.viol` ile reddeder. -/
theorem sensitivity_witness_favorable_criminal_defense_analogy :
    let inpFavorable : GapMethodologyInput := {
      field := .criminalSubstantiveLaw,
      situation := .trueStatutoryGap,
      action := .applyAnalogy,
      criminalProvisionScope := some .favorableDefenseOrJustification,
      favorableDefenseAnalogyJustified := .yes
    }
    let inpCrime : GapMethodologyInput := {
      inpFavorable with criminalProvisionScope := some .crimeOrPenaltyNorm
    }
    let inpSecurity : GapMethodologyInput := {
      inpFavorable with criminalProvisionScope := some .securityMeasureNorm
    }
    (evalGapMethodology r_teleologicalWithinWording inpFavorable).verdict.status = .sat ∧
    (evalGapMethodology r_teleologicalStrictDefense inpFavorable).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording inpCrime).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalStrictDefense inpCrime).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalWithinWording inpSecurity).verdict.status = .viol ∧
    (evalGapMethodology r_teleologicalStrictDefense inpSecurity).verdict.status = .viol := by
  decide

/-- Bilesik metodoloji hattinda ictihat catismasi `.conf` urettiginde, bosluk ve uyum sonucu
    ne olursa olsun bilesik hukum `conf`-yutucu kuralla `.conf` kalir. -/
theorem combined_pipeline_preserves_precedent_conflict
    (r : MethodologyReading) (gapInp : GapMethodologyInput)
    (compInp : Option PrecedentComplianceInput) (confInp : PrecedentConflictInput)
    (hconf : (evalPrecedentConflict confInp).verdict.status = .conf) :
    (evalMethodologyCase r gapInp compInp (some confInp)).combinedVerdict.status = .conf := by
  unfold evalMethodologyCase
  dsimp only
  exact and_conf_absorbing _ _ (Or.inr hconf)

/-- Yardimci lemma: sol bileseni `.viol` veya `.conf` olan `Verdict.and` asla `.sat` olmaz. -/
private theorem and_left_viol_or_conf_stays_viol_or_conf (a b : Verdict)
    (h : a.status = .viol ∨ a.status = .conf) :
    (Verdict.and a b).status = .viol ∨ (Verdict.and a b).status = .conf := by
  rcases h with ha | ha <;> cases hb : b.status <;>
    simp [Verdict.and, statusAnd, ha, hb]

/-- Bilesik metodoloji hattinda kanunilik veya bosluk ihlali (`.viol`), ictihat katmanlari
    ne olursa olsun asla `.sat` durumuna maskelenemez; ictihat katmanlari verilmediginde
    dogrudan `.viol` doner. -/
theorem combined_pipeline_gap_violation_never_masked_to_sat
    (r : MethodologyReading) (gapInp : GapMethodologyInput)
    (compInp : Option PrecedentComplianceInput) (confInp : Option PrecedentConflictInput)
    (hviol : (evalGapMethodology r gapInp).verdict.status = .viol) :
    (evalMethodologyCase r gapInp compInp confInp).combinedVerdict.status ≠ .sat ∧
    (evalMethodologyCase r gapInp none none).combinedVerdict.status = .viol := by
  constructor
  · unfold evalMethodologyCase
    cases confInp with
    | none =>
        cases compInp with
        | none => simp [hviol]
        | some comp =>
            simp only [Option.map_none, Option.map_some]
            have h := and_left_viol_or_conf_stays_viol_or_conf
              (evalGapMethodology r gapInp).verdict
              (evalComplianceWithConflict comp none none).verdict (Or.inl hviol)
            rcases h with h | h <;> rw [h] <;> decide
    | some cf =>
        cases compInp with
        | none =>
            simp only [Option.map_none, Option.map_some]
            have h := and_left_viol_or_conf_stays_viol_or_conf
              (evalGapMethodology r gapInp).verdict
              (evalPrecedentConflict cf).verdict (Or.inl hviol)
            rcases h with h | h <;> rw [h] <;> decide
        | some comp =>
            simp only [Option.map_some]
            have h1 := and_left_viol_or_conf_stays_viol_or_conf
              (evalGapMethodology r gapInp).verdict
              (evalComplianceWithConflict comp (some cf) (some (evalPrecedentConflict cf))).verdict
              (Or.inl hviol)
            have h2 := and_left_viol_or_conf_stays_viol_or_conf _
              (evalPrecedentConflict cf).verdict h1
            rcases h2 with h | h <;> rw [h] <;> decide
  · simp [evalMethodologyCase, hviol]

/-- Bilesik metodoloji hattinda catisma cozumu aktarimi (`M3`):
    ustun baglayici (`AYM`) ile alt baglayici (`Yargitay IBK`, `"YIBK_2019_3"`) bagdasmaz
    sekilde catisip organ ustun `AYM` kararina uydugunda (`organChoice = .followsA`),
    yenilen ayni alt karara (`decisionId = "YIBK_2019_3"`) uyulmamasi sahte `.viol` uretmez;
    bilesik hukum `.sat` kalir. Buna karsilik baska bir ilgisiz `Yargitay IBK` (`"YIBK_2020_9"`)
    ihlali bastirilmaz ve `.viol` kalir. -/
theorem combined_pipeline_superior_precedent_defeats_subordinate_noncompliance :
    let gapInp : GapMethodologyInput := {
      field := .civilPrivateLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyStatute,
      abuseOfRightM2 := .no
    }
    let confInp : PrecedentConflictInput := {
      decisionAId := "AYM_2024_10", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compDefeated : PrecedentComplianceInput := {
      decisionId := "YIBK_2019_3",
      source := .yargitayIbk, target := .judicialCourtAdliye,
      sameLegalIssue := .yes, organFollowedPrecedent := .no,
      claimedAsGenerallyBinding := false
    }
    let compUnrelated : PrecedentComplianceInput := {
      compDefeated with decisionId := "YIBK_2020_9"
    }
    (evalMethodologyCase r_strictLiteralist gapInp (some compDefeated) (some confInp)).combinedVerdict.status = .sat ∧
    (evalMethodologyCase r_strictLiteralist gapInp (some compUnrelated) (some confInp)).combinedVerdict.status = .viol := by
  decide

/-- Gerileme teoremi (`M3` yenilen IBK soyut genel baglayicilik ayrimi):
    ustun `AYM` kararina uyulup yenilen `Yargitay IBK` (`2797 m. 45/5`) veya `Danistay IBK`
    (`2575 m. 40/4`) kararina uyulmadiginda, IBK icin `claimedAsGenerallyBinding = true`
    verilmesi soyut genel baglayicilik niteligini yansitir ve bilesik degerlendirmede sahte
    `.viol` uretmez (`.sat` kalir). Buna karsilik genel baglayici olmayan `HGK` karari icin
    `claimedAsGenerallyBinding = true` iddiasi hala `.viol` (`.falseGeneralBindingClaim`) verir. -/
theorem combined_pipeline_defeated_ibk_with_general_binding_claim_stays_sat :
    let gapInp : GapMethodologyInput := {
      field := .civilPrivateLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyStatute,
      abuseOfRightM2 := .no
    }
    let confYibk : PrecedentConflictInput := {
      decisionAId := "AYM_2024_10", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compYibk : PrecedentComplianceInput := {
      decisionId := "YIBK_2019_3",
      source := .yargitayIbk, target := .judicialCourtAdliye,
      sameLegalIssue := .yes, organFollowedPrecedent := .no,
      claimedAsGenerallyBinding := true
    }
    let confDibk : PrecedentConflictInput := {
      decisionAId := "AYM_2024_10", decisionBId := "DIBK_2020_2",
      sourceA := .aymDecision, sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compDibk : PrecedentComplianceInput := {
      decisionId := "DIBK_2020_2",
      source := .danistayIbk, target := .adminCourt,
      sameLegalIssue := .yes, organFollowedPrecedent := .no,
      claimedAsGenerallyBinding := true
    }
    let confHgk : PrecedentConflictInput := {
      decisionAId := "AYM_2024_10", decisionBId := "HGK_2021_7",
      sourceA := .aymDecision, sourceB := .yargitayHgkOrCgkGeneral,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compHgkFalseClaim : PrecedentComplianceInput := {
      decisionId := "HGK_2021_7",
      source := .yargitayHgkOrCgkGeneral, target := .judicialCourtAdliye,
      sameLegalIssue := .yes, organFollowedPrecedent := .no,
      claimedAsGenerallyBinding := true
    }
    (evalMethodologyCase r_strictLiteralist gapInp (some compYibk) (some confYibk)).combinedVerdict.status = .sat ∧
    (evalMethodologyCase r_strictLiteralist gapInp (some compDibk) (some confDibk)).combinedVerdict.status = .sat ∧
    (evalMethodologyCase r_strictLiteralist gapInp (some compHgkFalseClaim) (some confHgk)).combinedVerdict.status = .viol := by
  decide

/-- Bilesik metodoloji hattinda bagdasmaz iki karara ayni anda uyma celiskisi tespiti (`M3`/`M4`):
    girdi hem `incompatibleDirectives = .yes` ile organin ustun `AYM` kararini sectigini
    (`organChoice = .followsA`) hem de yenilen alt karara uydugunu (`organFollowedPrecedent = .yes`)
    ileri surerse, hem acik karar kimlikleriyle hem de varsayilan (`""`) karar kimlikleriyle
    bilesik hat `.sat` degil `.conf` uretir. -/
theorem combined_pipeline_simultaneous_incompatible_compliance_is_conf :
    let gapInp : GapMethodologyInput := {
      field := .civilPrivateLaw,
      situation := .applicableStatuteTextOrSpirit,
      action := .applyStatute,
      abuseOfRightM2 := .no
    }
    let confExplicit : PrecedentConflictInput := {
      decisionAId := "AYM_2024_10", decisionBId := "YIBK_2019_3",
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compExplicit : PrecedentComplianceInput := {
      decisionId := "YIBK_2019_3",
      source := .yargitayIbk, target := .judicialCourtAdliye,
      sameLegalIssue := .yes, organFollowedPrecedent := .yes,
      claimedAsGenerallyBinding := false
    }
    let confDefaultIds : PrecedentConflictInput := {
      sourceA := .aymDecision, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    let compDefaultId : PrecedentComplianceInput := {
      source := .yargitayIbk, target := .judicialCourtAdliye,
      sameLegalIssue := .yes, organFollowedPrecedent := .yes
    }
    (evalMethodologyCase r_strictLiteralist gapInp (some compExplicit) (some confExplicit)).combinedVerdict.status = .conf ∧
    (evalMethodologyCase r_strictLiteralist gapInp (some compDefaultId) (some confDefaultIds)).combinedVerdict.status = .conf := by
  decide

/-- Bilesik metodoloji hattinda esit kademeli iki Yargitay IBK catismasi varken bilesik hukum `.conf`
    uretip hicbir hedef iddiayi `Entails` ile desteklemez. -/
theorem combined_pipeline_equal_ibk_conflict_never_entails
    (r : MethodologyReading) (gapInp : GapMethodologyInput) (cid target : String) :
    let confInp : PrecedentConflictInput := {
      decisionAId := "YIBK_2018_5", decisionBId := "YIBK_2022_1",
      sourceA := .yargitayIbk, sourceB := .yargitayIbk,
      target := .judicialCourtAdliye,
      bothInForceAndApplicable := .yes, sameLegalIssue := .yes,
      incompatibleDirectives := .yes, organChoice := .followsA
    }
    ¬ Entails ⟨cid, (evalMethodologyCase r gapInp none (some confInp)).combinedVerdict⟩ target := by
  intro confInp hEnt
  have hcf : (evalPrecedentConflict confInp).verdict.status = .conf := by decide
  have hcomb := combined_pipeline_preserves_precedent_conflict r gapInp none confInp hcf
  rcases hEnt with ⟨_, hsat⟩
  rw [hcomb] at hsat
  exact nomatch hsat

/-- Regresyon (M4): Catisma kaydinda iki kararin uygulanabilirligi, ayni hukuki konuya
    iliskin oldugu ve bagdasmazligi dogrulandiginda, tekil uyum kaydindaki `sameLegalIssue`
    `.unknown` olsa dahi bagdasmaz iki karara eszamanli uyum kesin `.conf` uretir
    (genel IDDK/VDDK varsayilan kimlik, acik kimlikler ve Danistay IBK dahil). -/
theorem combined_pipeline_simultaneous_compliance_conf_independent_of_comp_same_issue :
    let cfIddk : PrecedentConflictInput := {
      sourceA := .aymDecision,
      sourceB := .danistayIddkOrVddkGeneral,
      target := .adminCourt,
      bothInForceAndApplicable := .yes,
      sameLegalIssue := .yes,
      incompatibleDirectives := .yes,
      organChoice := .followsA
    }
    let compIddk : PrecedentComplianceInput := {
      source := .danistayIddkOrVddkGeneral,
      target := .adminCourt,
      organFollowedPrecedent := .yes,
      sameLegalIssue := .unknown
    }
    let cfIddkNamed : PrecedentConflictInput := {
      cfIddk with decisionAId := "AYM-2026-1", decisionBId := "IDDK-2026-2"
    }
    let compIddkNamed : PrecedentComplianceInput := {
      compIddk with decisionId := "IDDK-2026-2"
    }
    let cfIbk : PrecedentConflictInput := {
      sourceA := .aymDecision,
      sourceB := .danistayIbk,
      target := .adminCourt,
      bothInForceAndApplicable := .yes,
      sameLegalIssue := .yes,
      incompatibleDirectives := .yes,
      organChoice := .followsA
    }
    let compIbk : PrecedentComplianceInput := {
      source := .danistayIbk,
      target := .adminCourt,
      organFollowedPrecedent := .yes,
      sameLegalIssue := .unknown
    }
    (evalComplianceWithConflict compIddk (some cfIddk) (some (evalPrecedentConflict cfIddk))).verdict.status = .conf ∧
    (evalComplianceWithConflict compIddkNamed (some cfIddkNamed) (some (evalPrecedentConflict cfIddkNamed))).verdict.status = .conf ∧
    (evalComplianceWithConflict compIbk (some cfIbk) (some (evalPrecedentConflict cfIbk))).verdict.status = .conf := by
  decide

/-! ### 10. Derleme-zamani `example` pozitif ikiz ve duman kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC30): ceza hukukunda suc/ceza ihdasi icin kiyas en serbest okumada dahi `.viol` uretir. -/
example :
    (evalGapMethodology r_teleologicalWithinWording {
      field := .criminalSubstantiveLaw,
      situation := .trueStatutoryGap,
      action := .applyAnalogy,
      customaryLawExists := .no,
      criminalProvisionScope := some .crimeOrPenaltyNorm
    }).verdict.status = .viol := by
  decide

/-- Pozitif ikiz (NC31): genel Yargitay HGK/CGK karari adliye mahkemeleri uzerinde genel baglayici degildir. -/
example :
    bindsTarget .yargitayHgkOrCgkGeneral .judicialCourtAdliye = false := by
  decide

/-- Duman kontrolu: TMK m. 1/2 gercek boslukta orf-adet ve hakkin kotuye kullanimi yokken
    sistemik tutarli hakim kurali `.sat`, orf-adet varken bu basamagi atlamak `.viol` verir. -/
example :
    let base : GapMethodologyInput := {
      field := .civilPrivateLaw,
      situation := .trueStatutoryGap,
      action := .createJudgeMadeRule,
      customaryLawExists := .no,
      judgeRuleSystemicConsistency := .yes,
      abuseOfRightM2 := .no
    }
    (evalGapMethodology r_strictLiteralist base).verdict.status = .sat ∧
    (evalGapMethodology r_strictLiteralist { base with customaryLawExists := .yes }).verdict.status = .viol := by
  decide

/-- Duman kontrolu: somut bozma dosyasi (`isSameRemandedCase = .yes`), farkli dava (`.no`) ve
    belirsiz dosya (`.unknown`) ayrimi hem Yargitay HGK/CGK (`HMK m. 373`/`CMK m. 307`) hem
    Danistay IDDK/VDDK (`IYUK m. 50/5`) icin. -/
example :
    isEffectiveBinding .yargitayHgkOrCgkSameCaseRemand .judicialCourtAdliye .yes = .yes ∧
    isEffectiveBinding .yargitayHgkOrCgkSameCaseRemand .judicialCourtAdliye .no = .no ∧
    isEffectiveBinding .yargitayHgkOrCgkSameCaseRemand .judicialCourtAdliye .unknown = .unknown ∧
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .yes = .yes ∧
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .no = .no ∧
    isEffectiveBinding .danistayIddkOrVddkSameCaseRemand .adminCourt .unknown = .unknown := by
  decide

end TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible

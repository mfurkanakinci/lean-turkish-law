/-
  TrLaw/ScopeManifest.lean
  Calistirilabilir 10 Turk mevzuati hesap cekirdeginin acik kapsam ve haric tutulan
  kurallar bildirimi.

  Amac: Bir motorun "sifir sorry" ile ispatlanmis olmasinin, ilgili kanunun tum
  istisna ve yan mevzuatini kapsadigi yanilgisini onlemek; her cekirdegin neyi
  modelleyip neyi acikca kapsam disi biraktigini dogrudan derlenen kodun parcasi
  haline getirmektir.
-/

namespace TrLaw.ScopeManifest

structure EngineScope where
  engineId        : String
  statute         : String
  leanModules     : List String
  labelTr         : String
  labelEn         : String
  modeledScopeTr  : String
  modeledScopeEn  : String
  excludedRulesTr : List String
  excludedRulesEn : List String
  deriving DecidableEq, Repr

/-- Birlestirilmis 10 calistirilabilir hukuk cekirdegi (TMK 4721 temel + kok-duzeyi
    miras/tenkis tek birlesik miras cekirdegi olarak sayilir). -/
def allEngineScopes : List EngineScope := [
  {
    engineId := "tatiller-2429"
    statute := "2429"
    leanModules := ["TrLaw.Codes.Tatiller2429"]
    labelTr := "2429 sayili Ulusal Bayram ve Genel Tatiller Kanunu takvim cekirdegi"
    labelEn := "Law No. 2429 National and General Holidays calendar core"
    modeledScopeTr := "Sabit ulusal/resmi tatiller, 2020-2035 dini bayram takvimi ve saat 13.00 arefe yarim gun kurali."
    modeledScopeEn := "Fixed national/public holidays, 2020-2035 religious holiday table, and 13:00 half-day eve rule."
    excludedRulesTr := [
      "Idari izin (Cumhurbaskanligi/Valilik) kararlariyla olusan fiili tatiller",
      "2035 sonrasi dini bayram tarihleri (yillik Diyanet takvimine tabidir)"
    ]
    excludedRulesEn := [
      "Ad-hoc administrative leave days declared by executive circular",
      "Post-2035 religious holiday dates (subject to official annual calendar)"
    ]
  },
  {
    engineId := "iyuk-2577"
    statute := "2577"
    leanModules := ["TrLaw.ExecutablePilot"]
    labelTr := "2577 sayili IYUK dava acma ve calismaya ara verme sure cekirdegi"
    labelEn := "Law No. 2577 Administrative Procedure (IYUK) deadline core"
    modeledScopeTr := "IYUK m. 7 (60/30 gun), m. 8 (tatil ve son gun uzamasi), m. 10/11 basvuru akisi ve m. 61 calismaya ara verme (20 Temmuz - 31 Agustos + 7 gun)."
    modeledScopeEn := "IYUK Arts. 7 (60/30 days), 8 (holiday roll-forward), 10/11 administrative petition flow, and Art. 61 judicial recess."
    excludedRulesTr := [
      "Ozel kanunlarda ongorulen kisa dava sureleri (orn. vergi odeme emri 15 gun; ivedi yargilama m. 20/A ve merkezi sinav m. 20/B dava acma suresi hesaplanir, yargilama ici sureler hesaplanmaz)",
      "Gecmis yillara ozgu gecici sure durma duzenlemeleri (orn. 7226 sayili Kanun COVID-19 veya 2023 deprem OHAL kararnameleri)"
    ]
    excludedRulesEn := [
      "Special statutory short deadlines (e.g., the tax payment-order 15-day rule; only the filing periods of Arts. 20/A and 20/B are computed, not the in-proceeding periods)",
      "Emergency nationwide deadline suspension decrees (e.g., COVID-19 Law 7226 or 2023 earthquake decrees)"
    ]
  },
  {
    engineId := "hmk-6100"
    statute := "6100 + 7201"
    leanModules := ["TrLaw.Codes.Hmk6100"]
    labelTr := "6100 sayili HMK sureleri ve 7201 m. 7/a e-Tebligat cekirdegi"
    labelEn := "Law No. 6100 Civil Procedure (HMK) deadlines and Art. 7/a e-Service core"
    modeledScopeTr := "HMK m. 90-94, m. 92/2 ay sonu kenetlenmesi, m. 102-104 adli tatil (20 Temmuz - 31 Agustos + 1 hafta), 7201 m. 7/a (+5 gun e-tebligat)."
    modeledScopeEn := "HMK Arts. 90-94, Art. 92/2 month-end clamping, Arts. 102-104 judicial recess, and Law 7201 Art. 7/a (+5-day e-service)."
    excludedRulesTr := [
      "Adli tatilde gorulmeye devam eden tum ozel dava turlerinin tam listesi (cekirdek yalniz secili HMK sure turlerini ayirir)",
      "Hakimin takdirine bagli kesin sure uzatimi, eski hale getirme (m. 95) ve icra/iflas ozel sureleri (IIK)"
    ]
    excludedRulesEn := [
      "Exhaustive catalog of all non-recess civil actions beyond modeled deadline kinds",
      "Discretionary judicial extensions, reinstatement (Art. 95), and Enforcement and Bankruptcy Act (IIK) deadlines"
    ]
  },
  {
    engineId := "is-kanunu-4857"
    statute := "4857 + 1475"
    leanModules := ["TrLaw.Codes.IsKanunu4857"]
    labelTr := "4857 sayili Is Kanunu bildirim, yillik izin ve 1475 m. 14 kidem tavan cekirdegi"
    labelEn := "Law No. 4857 notice/leave and Law No. 1475 Art. 14 severance cap core"
    modeledScopeTr := "m. 17 ihbar oneli, m. 53 yillik izin (18/50 yas ve yeralti tabani), m. 41 fazla mesai carpani ve 1475 m. 14 kidem tazminati tavan hesabi (kesin kurus)."
    modeledScopeEn := "Art. 17 notice periods, Art. 53 annual leave floors (age 18/50 and underground), Art. 41 overtime multipliers, and Law 1475 Art. 14 severance cap (exact kurus)."
    excludedRulesTr := [
      "Giydirilmis brut ucret kalemlerinin (ikramiye, yemek, yol vb.) tespiti ve damga vergisi kesintisi",
      "Kidem tazminatina hak kazandiran ozel istifa halleri (evlilik, askerlik, 15 yil/3600 gun, hakli nedenle fesih tespiti)",
      "Toplu is sozlesmesiyle artirilan bildirim ve izin sureleri"
    ]
    excludedRulesEn := [
      "Composition of gross-up benefits (bonuses, meals, transport) and stamp duty deduction",
      "Specialized severance-qualifying resignations (marriage, military service, 15-year/3600-day, just-cause determination)",
      "Collective bargaining enhancements above statutory floors"
    ]
  },
  {
    engineId := "is-kanunu-m31-istisna"
    statute := "4857 m. 31"
    leanModules := ["TrLaw.Codes.IsKanunuM31Istisna"]
    labelTr := "4857 sayili Is Kanunu m. 31 coklu hukum kalibi ve istisna cekirdegi"
    labelEn := "Law No. 4857 Art. 31 multi-operator statutory exception core"
    modeledScopeTr := "Tek maddede bes etkilesen kural kalibi: haric birakma ('disinda'), hukuki varsayim ('sayilir'), takvim 2 ay + 'Su kadar ki' 90 gun tavani, ozel kanun sakliligi ve belirli sureli sozlesme istisnasi."
    modeledScopeEn := "Five interacting statutory operators in Art. 31: carve-out, legal fiction, 2-month base + 90-day ceiling, special-law saving clause, and fixed-term exclusion."
    excludedRulesTr := [
      "Ozel kanunlarda (orn. 5953 Basin Is, 854 Deniz Is) yer alan alternatif ucret koruma kurallari",
      "Ise baslatmama tazminati disindaki manevi/diger tazminat talepleri"
    ]
    excludedRulesEn := [
      "Alternative wage protection rules in special statutes (e.g., Press Labor Act 5953, Maritime Labor Act 854)",
      "Non-statutory damages beyond the Art. 31/4 three-month compensation"
    ]
  },
  {
    engineId := "tck-5237"
    statute := "5237"
    leanModules := ["TrLaw.Codes.Tck5237"]
    labelTr := "5237 sayili TCK yas kucuklugu (m. 31), zaman bakimindan uygulama (m. 7/2) ve zamanasimi (m. 66) alt cekirdegi"
    labelEn := "Law No. 5237 Penal Code juvenile cap (Art. 31), temporal applicability (Art. 7/2), and limitation (Art. 66) sub-core"
    modeledScopeTr := "m. 31/1-4 (7593/2 md. katalog suc siniri dahil), m. 7/2 geriye yurumezlik/lehe kanun surum secimi, m. 35/39/62 indirim zinciri ve m. 66 dava zamanasimi."
    modeledScopeEn := "Art. 31/1-4 (including Law 7593/2 catalog offense guard), Art. 7/2 non-retroactivity/milder-law selection, Arts. 35/39/62 chain, and Art. 66 limitation."
    excludedRulesTr := [
      "TCK m. 61/6 uyarinca yil/ay/gun takvim cevirimi (cekirdek sabit 1 yil = 365 gun olcegi kullanir)",
      "Haksiz tahrik (m. 29), zincirleme suc (m. 43), etkin pismanlik, tekerrur ve suca ozgu nitelikli haller",
      "Muebbet ve agirlastirilmis muebbet hapis cezalarinin m. 31/2-3 ozel alt/ust sinir araliklari"
    ]
    excludedRulesEn := [
      "Exact calendar year/month arithmetic under Art. 61/6 (engine uses a fixed 365-day year scale)",
      "Unjust provocation (Art. 29), successive offenses (Art. 43), effective remorse, recidivism, and offense-specific aggravators",
      "Special statutory ranges for life and aggravated life imprisonment under Art. 31/2-3"
    ]
  },
  {
    engineId := "gvk-193"
    statute := "193"
    leanModules := ["TrLaw.Codes.Gvk193"]
    labelTr := "193 sayili GVK m. 103 artan oranli tarife ve m. 23/18 asgari ucret vergi istisnasi cekirdegi"
    labelEn := "Law No. 193 Income Tax Art. 103 progressive tariff and Art. 23/18 minimum-wage exemption core"
    modeledScopeTr := "2025-2026 ucret/ucret-disi m. 103 dilimleri, net gelir monotonlugu ve m. 23/18 asgari ucret gelir vergisi istisnasi (dilim dahiliyeti, tavan ve coklu isveren kurali)."
    modeledScopeEn := "2025-2026 wage/non-wage Art. 103 brackets, net-income monotonicity, and Art. 23/18 minimum-wage income tax exemption (bracket inclusion, cap, and highest-employer rule)."
    excludedRulesTr := [
      "Brut ucretten SGK isci (%14) ve issizlik (%1) primi dusumu (girdi matrah olarak verilir)",
      "Damga vergisi ve damga vergisi istisnasi, GVK m. 31 engellilik indirimi, hayat/saglik sigortasi indirimleri",
      "Aylik bordro kümülatif yuvarlama farklari (cekirdek yillik kumulatif tam TL matrah uzerinden calisir)"
    ]
    excludedRulesEn := [
      "Pre-tax employee SGK (14%) and unemployment (1%) deductions (input is annual taxable base)",
      "Stamp duty and its exemption, Art. 31 disability deduction, and private insurance deductions",
      "Month-by-month payroll rounding differences (engine evaluates annual cumulative integer TL base)"
    ]
  },
  {
    engineId := "tmk-4721-miras"
    statute := "4721"
    leanModules := ["TrLaw.Codes.MirasTenkis4721", "TrLaw.Codes.Tmk4721"]
    labelTr := "4721 sayili TMK kok-duzeyi yasal miras, sakli pay, red/feragat ve tenkis birlesik cekirdegi"
    labelEn := "Law No. 4721 Civil Code unified root-level succession, reserved share, renunciation, and abatement core"
    modeledScopeTr := "m. 495-508 uc zumre kok agaci (evlatlik, iskat, yoksunluk, ivazli feragat), m. 611-613 en yakin mirascilarin reddi ve m. 519/560-570 dort kademeli tenkis sirasi (tam rasyonel/BigInt aritmetik)."
    modeledScopeEn := "Arts. 495-508 three-zumre root tree (adoption, disinheritance, unworthiness, waiver), Arts. 611-613 renunciation, and Arts. 519/560-570 four-tier abatement (exact rational/BigInt)."
    excludedRulesTr := [
      "Mal rejimi tasfiyesi (edinilmis mallara katilma alacagi) sonucu terekenin olusumu",
      "Denklestirme (m. 669), sabit tenkis orani icindeki bolunemeyen tasinmaz/secimlik hak uyusmazliklari (m. 564)"
    ]
    excludedRulesEn := [
      "Matrimonial property regime liquidation prior to computing the net estate",
      "Hotchpot/collation (Art. 669) and indivisible real-estate election disputes under Art. 564"
    ]
  },
  {
    engineId := "infaz-5275"
    statute := "5275 + 5237 m. 7/2-3"
    leanModules := ["TrLaw.Codes.Infaz5275"]
    labelTr := "5275 sayili Ceza ve Guvenlik Tedbirlerinin Infazi Kanunu cekirdegi"
    labelEn := "Law No. 5275 Sentence Enforcement Act core"
    modeledScopeTr := "m. 99 ictima (28/32 yil tavanlari), m. 105/A denetimli serbestlik, m. 106/4-7-9 adli para cezasindan cevrilen hapis, m. 107 kosullu saliverme, m. 108 tekerrur, Gecici m. 6/9/10/11 ve TCK m. 7/2-3 tarihsel rejim secimi."
    modeledScopeEn := "Art. 99 aggregation (28y/32y caps), Art. 105/A supervised release, Art. 106 converted fines, Art. 107 conditional release, Art. 108 recidivism, Prov. Arts. 6/9/10/11, and Art. 7/2-3 regime selection."
    excludedRulesTr := [
      "Idare ve Gozlem Kurulu iyi hal degerlendirmesi ve disiplin cezasi nedeniyle kosullu saliverme geri alinmasi/ertelenmesi",
      "Acik ceza infaz kurumuna ayrilma yonetmeligindeki idari siniflandirma kosullari"
    ]
    excludedRulesEn := [
      "Good-conduct board discretion and disciplinary postponement/revocation of conditional release",
      "Administrative classification criteria under the Open Prison Regulation"
    ]
  },
  {
    engineId := "emeklilik-5510"
    statute := "5510 + 506 + 1479 + 5434 + 2829"
    leanModules := ["TrLaw.Codes.Emeklilik5510"]
    labelTr := "5510 sayili Sosyal Sigortalar ve EYT emeklilik matrisi cekirdegi"
    labelEn := "Law No. 5510 Social Insurance and EYT retirement matrix core"
    modeledScopeTr := "EYT 08.09.1999 siniri (7438/1), 2829 m. 8 son 7 yil / 1261 gun statusu, 30.04.2008 gecisi, 4/a-4/b-4/c kademeleri, SGK 30/360 borclanma, 7538/14 engelli emekliligi ve m. 28/8 bakima muhtac cocuk indirimi."
    modeledScopeEn := "EYT 08.09.1999 cutoff (Law 7438/1), Law 2829 Art. 8 1,261-day status rule, 30.04.2008 transition, 4/a-4/b-4/c tiers, SGK 30/360 borrowing, Law 7538/14 disability, and Art. 28/8 care credit."
    excludedRulesTr := [
      "Fiili hizmet suresi zammi (yipranma payi, m. 40) ve maden iscilerine ozgu erken emeklilik oranlari",
      "Yurt disi borclanmasi (3201 sayili Kanun) ve uluslararasi sosyal guvenlik sozlesmelerine tabi kismi ayliklar"
    ]
    excludedRulesEn := [
      "Hazardous occupation service bonuses (Art. 40) and underground miner special reductions",
      "Foreign service borrowing (Law No. 3201) and bilateral social-security treaty partial pensions"
    ]
  }
]

/-- Duzey 3 muhakeme, acik doku ve parametrik yorum modulleri (10 hesap cekirdeginden ayri yayimlanir). -/
def allReasoningScopes : List EngineScope := [
  {
    engineId := "reasoning-verdict"
    statute := "6698 m. 5-6 (7499/33) + 1475 m. 14 + 4857 m. 24-25-120 + 5237 m. 31/2"
    leanModules := ["TrLaw.Reasoning.Verdict"]
    labelTr := "4 degerli uyum, acik doku ve hukuki kopru cekirdegi"
    labelEn := "4-valued compliance, open-texture, and legal bridge core"
    modeledScopeTr := "Uygulanabilirlik, kanit-tasiyan 4 degerli hukum (sat/viol/undet/conf), baglam-kontrollu norm catismasi, 6698 m. 5 ve m. 6/3-4 isleme sarti koprusu, 1475 m. 14/4857 kidem hakki ve TCK m. 31/2 kusur yetenegi tespiti."
    modeledScopeEn := "Applicability, proof-carrying 4-valued verdicts, context-matched normative collisions, Law 6698 Arts. 5 & 6/3-4 processing-ground check, Law 1475 Art. 14 / Law 4857 severance entitlement, and Penal Code Art. 31/2 capacity bridge."
    excludedRulesTr := [
      "6698 m. 4/2 genel ilkeleri, m. 10 aydinlatma, m. 9 yurt disi aktarım (7499/34) ve m. 28/2-a,c kismi istisnalari",
      "4857 m. 26 alti is gunu hak dusurucu suresi ve 4857 Gecici m. 6 kidem tazminati fonu gecis hukumleri",
      "IsKanunu4857.computeSeveranceKurus icindeki 365 gun esigi takvim yili yerine gun-bazli yaklasik modeldir"
    ]
    excludedRulesEn := [
      "Law 6698 Art. 4/2 general principles, Art. 10 notice duty, Art. 9 cross-border transfers (Law 7499/34), and Art. 28/2-a,c partial exemptions",
      "Law 4857 Art. 26 six-workday forfeiture window and Prov. Art. 6 severance-fund transition",
      "The 365-day threshold in IsKanunu4857.computeSeveranceKurus is a day-count proxy rather than a full calendar-year rule"
    ]
  },
  {
    engineId := "reasoning-kvkk-5651"
    statute := "6698 m. 3-4-5-7-11-12-13 + Silme Yonetmeligi + 5651 m. 5/3-6/1-b + 213 VUK m. 253"
    leanModules := ["TrLaw.Reasoning.Kvkk5651Readings"]
    labelTr := "KVKK x 5651/VUK parametrik yorum uzayi ve saklama/imha modeli"
    labelEn := "KVKK x Law 5651/VUK parametric interpretation and retention/disposal model"
    modeledScopeTr := "5651 m. 5/3 (12-24 ay) ve m. 6/1-b (6-24 ay) kanuni araliklari, VUK m. 253 5 yillik takvim kurali, Silme Yonetmeligi m. 7/3, 7/5, 8, 11, 12/1-a-b-c takvimleri, 4-durumlu anonimlestirme denetimi, 16-okumali matris ve 4 referans profil karsilastirmasi."
    modeledScopeEn := "Law 5651 Arts. 5/3 (12-24m) & 6/1-b (6-24m) statutory ranges, VUK Art. 253 5-year calendar cutoff, Erasure Regulation Arts. 7/3, 7/5, 8, 11, 12/1-a-b-c, 4-state anonymization assessment, 16-reading matrix, and 4 reference profiles."
    excludedRulesTr := [
      "6102 sayili TTK m. 82 on yillik ticari defter saklama yukumlulugu ve sektorel ozel saklama rejimleri (orn. 5411 m. 42)",
      "Somut olayda Silme Yonetmeligi m. 8 erisim kisitinin teknik yeterliligi ve KVKK Kurulu takdir denetimi"
    ]
    excludedRulesEn := [
      "Turkish Commercial Code Art. 82 10-year commercial book retention and sector-specific banking/telecom statutes (e.g., Law 5411 Art. 42)",
      "Case-specific technical sufficiency of access restrictions under Erasure Regulation Art. 8 and Board enforcement discretion"
    ]
  },
  {
    engineId := "reasoning-norm-hierarchy-temporal"
    statute := "2709 AY m. 11-90/5-104/17-152-153/3-5 + 5237 TCK m. 7/1-4 + 5275 m. 98-101 + 5252 m. 9"
    leanModules := ["TrLaw.Reasoning.NormHierarchyTemporal"]
    labelTr := "Anayasal oncelik, AYM m. 152/153 ve ceza zaman kurallari modeli"
    labelEn := "Constitutional priority, AYM Arts. 152/153, and criminal temporal rules model"
    modeledScopeTr := "Kesin 1 takvim yili AYM erteleme siniri, kismi fikra/ibare ayrintisi, AY m. 152/3 bes ay ve m. 152/4 on yil yasagi, AY m. 153/5 geriye yurumezlik, TCK m. 7/1-4 ve 5275 m. 98/1-a-b merci ayrimi, AY m. 90/5 ve AY m. 104/17 alti dal."
    modeledScopeEn := "Exact 1-calendar-year AYM deferral bound, partial paragraph/phrase granularity, AY Art. 152/3 5-month & Art. 152/4 10-year rules, AY Art. 153/5 non-retroactivity, Penal Code Art. 7/1-4 & Law 5275 Art. 98/1-a-b competence split, AY Art. 90/5, and AY Art. 104/17 six branches."
    excludedRulesTr := [
      "2709 AY m. 119/6 olaganustu hal Cumhurbaskanligi kararnameleri (OHAL CBK sure, sebep ve TBMM onayi)",
      "AYM iptal kararinin kesinlesmis ceza hukumlerinde yargilamanin yenilenmesi sinirina iliskin yargisal takdir"
    ]
    excludedRulesEn := [
      "State-of-emergency Presidential Decrees (Constitution Art. 119/6 duration, scope, and parliamentary approval)",
      "Judicial discretion regarding reopening finalized criminal judgments following Constitutional Court annulments"
    ]
  },
  {
    engineId := "reasoning-defeasible-deontic"
    statute := "Genel deontik, Hohfeld ve sonlu Dung temel uzanti cekirdegi"
    leanModules := ["TrLaw.Reasoning.DefeasibleDeontic"]
    labelTr := "Asilabilir (defeasible) deontik ve Hohfeld muhakeme cekirdegi"
    labelEn := "Defeasible deontic, Hohfeldian, and finite Dung grounded-extension kernel"
    modeledScopeTr := "Sekiz Hohfeld konumu (yonlu taraf iliskileriyle), acik izin istisnasi vs yasak, kesici ve karsi-arguman yenme kurallari, sonlu Dung temel uzanti sabit noktasi (yeniden canlanma ve yenme dongusu tespiti) ve belirsiz ustun kural blokaj yayilimi."
    modeledScopeEn := "Eight directional Hohfeldian positions, explicit permissive exceptions vs prohibitions, undercutting and rebutting defeat, finite Dung grounded-extension fixpoint (reinstatement and cycle detection), and uncertain superior defeater propagation."
    excludedRulesTr := [
      "Sonsuz arguman graflari ve tercihli/kararli uzanti (preferred/stable semantics) secim stratejileri",
      "Kanun metninden kural onceliklerinin otomatik cikarimi (oncelik ve koken alanlari yapilandirilmis girdi olarak verilir)"
    ]
    excludedRulesEn := [
      "Infinite argumentation graphs and preferred/stable extension selection strategies",
      "Automatic extraction of rule priorities from raw statute prose (origin and priority fields are structured inputs)"
    ]
  },
  {
    engineId := "reasoning-labor-termination"
    statute := "4857 m. 18-26 + 7036 m. 3"
    leanModules := ["TrLaw.Reasoning.LaborTerminationDefeasible"]
    labelTr := "Is guvencesi, fesih usulu, m. 26 hak dusurucu sure ve zorunlu arabuluculuk modeli"
    labelEn := "Job security, termination procedure, Art. 26 forfeiture, and mandatory mediation model"
    modeledScopeTr := "4857 m. 18/1-5 kapsam ve isveren vekili istisnasi, m. 19 yazili bildirim ve savunma kapisi, m. 26/1 alti is gunu ve takvim-kesin bir yil hak dusurucu suresi, 7036 m. 3/1-3 arabuluculuk ve m. 20/1 tatil-uzamali 2 hafta dava suresi, m. 21/1-3-6 icra sonuclari, acik doku siniri ve 16-okumali yorum uzayi."
    modeledScopeEn := "Law 4857 Arts. 18/1-5 job-security scope & executive carve-out, Art. 19 notice/defense gates, Art. 26/1 6-workday & exact calendar-year forfeiture, Law 7036 Art. 3 mediation & Art. 20/1 holiday-rolled 2-week filing window, Art. 21/1-3-6 post-judgment consequences, open-texture boundary, and 16-reading space."
    excludedRulesTr := [
      "Is guvencesi disindaki olagan fesihlerde 4857 m. 17/6 kotuniyet tazminati ve m. 5 esit davranma aykiriligi tespiti",
      "Somut olayda gecerli neden, hakli neden veya son care (ultima ratio) takdirinin yargisal degerlendirmesi",
      "7036 m. 3/1 ikinci cumlesindeki itirazin iptali, menfi tespit ve istirdat davalari (7445, 01.09.2023) ayri talep turu olarak; 7036 m. 8/1-a temyiz yasagi"
    ]
    excludedRulesEn := [
      "Bad-faith compensation (Art. 17/6) and equal-treatment violations (Art. 5) for out-of-scope ordinary terminations",
      "Fact-specific judicial determination of valid cause, just cause, or ultima ratio proportionality",
      "Objection-annulment, negative-declaratory and restitution suits under Law 7036 Art. 3/1 second sentence (from 2023-09-01) as separate claim kinds; the Art. 8/1-a bar on appeals to the Court of Cassation"
    ]
  },
  {
    engineId := "reasoning-contracts-obligations"
    statute := "6098 TBK m. 20-28, 92-93, 115, 138 + 6502 TKHK m. 5 + 6102 TTK m. 18/2"
    leanModules := ["TrLaw.Reasoning.ContractsObligationsDefeasible"]
    labelTr := "Sozlesme hukumsuzlugu, GIK, tuketici haksiz sarti, sorumsuzluk, gabin ve uyarlama modeli"
    labelEn := "Contract nullity, standard terms (GIK), consumer unfair terms, non-liability, exploitation, and hardship model"
    modeledScopeTr := "TBK m. 27/1 kesin hukumsuzluk, m. 115/1-3 sorumsuzluk yasaklari, m. 20-25 GIK yururluk/yorum/icerik denetimi, 6502 TKHK m. 5/1-7 tekil ve standart tuketici haksiz sarti/yorum/ispat yuku, TTK m. 18/2 basiretli tacir doktrini, TBK m. 28 takvim-kesin (TBK m. 93 tatil uzamali ve 2020-2035 kapsam kontrollu) 1/5 yil sinirlari, TBK m. 138 uyarlama ve 16-okumali yorum uzayi."
    modeledScopeEn := "TBK Art. 27/1 nullity, Art. 115/1-3 non-liability bars, Arts. 20-25 GIK incorporation/interpretation/content control, Law 6502 Art. 5/1-7 consumer unfair terms/interpretation/burden of proof, TTK Art. 18/2 prudent-merchant doctrine, TBK Art. 28 calendar-exact (Art. 93 holiday-rolled & 2020-2035 coverage-checked) 1/5-year bars, TBK Art. 138 hardship, and 16-reading space."
    excludedRulesTr := [
      "2020-2035 dini tatil takvimi araligi disindaki yillarda dini bayram kaynakli TBK m. 93 uzamasi (kapsam disinda belirsiz birakilir)",
      "Somut olayda ahlaka aykirilik, durustluk kuralina aykiri dengesizlik veya asiri ifa guclugunun olgusal takdiri",
      "TBK m. 93 bakimindan Cumartesinin tatil sayilmadigi okuma (ortak takvim Cumartesiyi tatil sayar)"
    ]
    excludedRulesEn := [
      "TBK Art. 93 religious-holiday rollovers outside the verified 2020-2035 calendar range (kept undetermined)",
      "Fact-specific judicial evaluation of immorality, good-faith imbalance, or excessive hardship",
      "The reading under which Saturday is not a holiday for TBK Art. 93 (the shared calendar treats it as one)"
    ]
  },
  {
    engineId := "reasoning-admin-judicial-review"
    statute := "2577 IYUK m. 2, 11, 12, 13, 14-15, 27 + 2709 AY m. 125/4-6"
    leanModules := ["TrLaw.Reasoning.AdminJudicialReviewDefeasible"]
    labelTr := "Idari yargi ilk inceleme sirasi, AY m. 125/4 siniri ve IYUK m. 27 yurutmenin durdurulmasi modeli"
    labelEn := "Administrative judicial review preliminary gates, Art. 125/4 boundary, and IYUK Art. 27 stay model"
    modeledScopeTr := "IYUK m. 14/3-a..g kesin kanuni ilk inceleme sirasi ve m. 15/1-a..e, m. 15/2, m. 15/5 sonuclari, m. 2/1-a-b-c dava turu ve ehliyet ayrimi, m. 11-12-13/1-2 on basvuru, AY m. 125/4 ve IYUK m. 2/2 yerindelik yasagi, bes unsur denetimi, IYUK m. 27/1-3-10 ve AY m. 125/5-6 kumulatif YD/savunma bekleme/gecici YD ayrimi ve 8-okumali yorum uzayi."
    modeledScopeEn := "IYUK Art. 14/3-a..g strict preliminary order & Art. 15/1-a..e, 15/2, 15/5 dispositions, Art. 2/1-a-b-c suit-type & standing split, Arts. 11-13 pre-suit rules, AY Art. 125/4 & IYUK Art. 2/2 expediency bar, five-element review, IYUK Art. 27/1-3-10 & AY Art. 125/5-6 cumulative stay/awaiting-defense/provisional-stay split, and 8-reading space."
    excludedRulesTr := [
      "Ozel kanunlarda duzenlenen ivedi yargilama (m. 20/A), merkezi sinav (m. 20/B) ve vergi mahkemesi ozel tahsilat durdurma rejimleri",
      "Somut olayda telafisi guc zarar, acikca hukuka aykirilik, kamu yarari maksadi veya hizmet kusurunun yargisal takdiri"
    ]
    excludedRulesEn := [
      "Expedited procedure (Art. 20/A), central exam procedure (Art. 20/B), and specialized tax-collection stay rules",
      "Fact-specific judicial evaluation of irreparable harm, manifest illegality, public-interest purpose, or service fault"
    ]
  },
  {
    engineId := "reasoning-human-rights-individual-app"
    statute := "2709 AY m. 15, 90/5, 148 + 6216 m. 45-51, Gecici m. 1/8 + CMK m. 311, Gecici m. 2 + HMK m. 375, 377 (AYM K.2022/79), 443 + IYUK m. 53"
    leanModules := ["TrLaw.Reasoning.HumanRightsIndividualAppDefeasible"]
    labelTr := "Temel haklar, AY m. 15 cekirdek alan, AY m. 90/5 ve AYM bireysel basvuru modeli"
    labelEn := "Fundamental rights, Art. 15 core zone, Art. 90/5 treaty primacy, and AYM individual application model"
    modeledScopeTr := "AY m. 15/2 ve AIHS m. 15/2 OHAL'de dahi dokunulamaz cekirdek haklar, AY m. 90/5 kanun ustulugu, 6216 m. 45-51 bireysel basvuru kabul edilebilirlik/30 gun sure/eksiklik/tedbir/ihlal sonuclari, AYM K.2022/79 sonrasi HMK m. 377/1-e siniri, CMK Gecici m. 2 ve 16-okumali yorum uzayi."
    modeledScopeEn := "Art. 15/2 & ECHR Art. 15/2 non-derogable core rights, Art. 90/5 treaty primacy, Law 6216 Arts. 45-51 admissibility/30-day deadline/defect cure/interim measure/remedies, post-AYM K.2022/79 HMK Art. 377/1-e, CMK Prov. Art. 2, and 16-reading space."
    excludedRulesTr := [
      "Somut olayda anayasal onem, acikca dayanaktan yoksunluk veya olcululuk dengesinin yargisal takdiri",
      "AIHM pilot karar ve dostane cozum/tek tarafli deklarasyon surecleri"
    ]
    excludedRulesEn := [
      "Fact-specific judicial assessment of constitutional significance, manifest ill-foundedness, or proportionality",
      "ECtHR pilot-judgment, friendly-settlement, and unilateral-declaration procedures"
    ]
  },
  {
    engineId := "reasoning-statutory-gaps-precedent"
    statute := "4721 TMK m. 1-4 + 6102 TTK m. 1/2 + 2709 AY m. 73/4, 153/6 + 2797 m. 45/5 + 2575 m. 40/4 + 5237 TCK m. 2 + 5326 m. 4"
    leanModules := ["TrLaw.Reasoning.StatutoryGapsPrecedentDefeasible"]
    labelTr := "Kanun boslugu, kiyas yasaklari, vergi/kabahat kanuniligi ve ictihat baglayiciligi modeli"
    labelEn := "Statutory gaps, analogy bans, tax/misdemeanor legality, and precedent bindingness model"
    modeledScopeTr := "TMK m. 1-4 bosluk doldurma/orf-adet/hakimin hukuk yaratmasi ve hakkin kotuye kullanilmasi, TCK m. 2 ceza kiyas yasagi, AY m. 73/4 vergi kanuniligi, 5326 m. 4 kabahat cerceve/yaptirim kanuniligi, AYM/Yargitay IBK/Danistay IBK/HGK/IDDK/VDDK baglayicilik ve catisma matrisi ile 4-okumali yorum uzayi."
    modeledScopeEn := "TMK Arts. 1-4 gap filling/custom/judicial lawmaking and abuse of right, TCK Art. 2 criminal analogy bar, AY Art. 73/4 tax legality, Law 5326 Art. 4 misdemeanor legality, AYM/IBK/HGK/IDDK/VDDK precedent bindingness & conflict matrix, and 4-reading space."
    excludedRulesTr := [
      "Somut olayda gercek bosluk ile kanun koyucunun bilincli susmasi (olumsuz cozum) ayriminin yorum takdiri",
      "Uluslararasi tahkim veya yabanci hukuk kurallarinin bosluk doldurma yontemleri"
    ]
    excludedRulesEn := [
      "Interpretive judgment distinguishing a true statutory gap from deliberate legislative silence",
      "Gap-filling methods under international arbitration or foreign legal systems"
    ]
  },
  {
    engineId := "reasoning-commercial-corporate-tax"
    statute := "6102 TTK m. 18/3, 82, 418, 421, 445-447, 479, 1186-1188 + 6362 SPKn m. 29/6 + 213 VUK m. 15, 114, 253, 344, 359 + 3065 KDV m. 28, 29/3"
    leanModules := ["TrLaw.Reasoning.CommercialCorporateTaxDefeasible"]
    labelTr := "Ticari bildirim, defter saklama, anonim sirket genel kurul nisaplari, deniz ticareti ve VUK/KDV modeli"
    labelEn := "Commercial notice, book retention, joint-stock meeting quorums, maritime liability, and VUK/KDV model"
    modeledScopeTr := "TTK m. 18/3 nitelikli kanal, TTK m. 82 (10 yil) ve VUK m. 253 (5 yil) saklama ve m. 82/7 zayi belgesi, TTK m. 418/421/445-447/479 ve SPKn m. 29/6 genel kurul nisap/iptal/butlan, TTK m. 1186-1188 deniz ticareti, VUK m. 114 tarh zamanasimi, m. 344/359 vergi ziyai/kacakcilik, KDV m. 28/29/3 ve 4-okumali uzay."
    modeledScopeEn := "TTK Art. 18/3 qualified channels, TTK Art. 82 (10y) & VUK Art. 253 (5y) retention & loss certificate, TTK Arts. 418/421/445-447/479 & SPKn Art. 29/6 quorums/annulment/nullity, maritime Arts. 1186-1188, VUK Arts. 114/344/359, KDV Arts. 28 & 29/3, and 4-reading space."
    excludedRulesTr := [
      "Limited sirket ve kooperatiflere ozgu ayrik genel kurul nisap kurallari",
      "Transfer fiyatlandirmasi, ortulu sermaye ve cifte vergilendirmeyi onleme anlasmasi hesaplamalari",
      "6362 m. 29/6'da TTK m. 436/1 uyarinca oy kullanamayan paylarin hesaptan cikarilmasi (girdilerde cikarilmis varsayilir)"
    ]
    excludedRulesEn := [
      "Separate general-assembly quorum rules for limited liability companies and cooperatives",
      "Transfer pricing, disguised capital, and double-taxation treaty calculations",
      "Excluding the votes barred by TTK Art. 436/1 from the SPKn Art. 29/6 count (the inputs are assumed to exclude them)"
    ]
  },
  {
    engineId := "reasoning-consumer-lease-prescription-ip"
    statute := "6502 TKHK m. 8, 10-12, 48 + Mesafeli Yon. m. 9, 10/2, 15 + 6098 TBK m. 72, 92, 138, 151-166, 344 + 5846 FSEK m. 27, 31, 35, 38"
    leanModules := ["TrLaw.Reasoning.ConsumerLeasePrescriptionIpDefeasible"]
    labelTr := "Tuketici cayma/ayip, kira artis siniri, zamanasimi/muteselsil borcluluk ve FSEK telif istisnalari modeli"
    labelEn := "Consumer withdrawal/defect, lease renewal cap, prescription/joint debtors, and copyright exceptions model"
    modeledScopeTr := "6502 TKHK m. 8-12 ayip karinesi/onarm sure/zamanasimi, m. 48 ve Mesafeli Yonetmelik 14 gun/1 yil cayma ve m. 15 istisnalari, TBK m. 344 TUFE kira siniri, TBK m. 72/151-166 durma/kesilme/yeni 10 yil/muteselsil borc defileri, FSEK m. 27 (70 yil), m. 31, m. 35, m. 38 ve 8-okumali yorum uzayi."
    modeledScopeEn := "Law 6502 Arts. 8-12 defect/repair/limitation, Art. 48 & Distance Reg. 14d/1y withdrawal & Art. 15 carve-outs, TBK Art. 344 CPI rent cap, TBK Arts. 72 & 151-166 suspension/interruption/joint defenses, FSEK Arts. 27/31/35/38, and 8-reading space."
    excludedRulesTr := [
      "Konut kiralarinda bes yil sonrasi TBK m. 344/3 rayic kira tespiti ve tahliye sebepleri (m. 350-352)",
      "FSEK kapsaminda eser sahipliginin olgusal hususiyet degerlendirmesi ve komsu haklar",
      "TBK m. 155 (muteselsil borclu ve kefile sirayet) ve m. 158 (altmis gunluk ek sure); 01.07.2012 oncesi islemeye baslayan zamanasimi"
    ]
    excludedRulesEn := [
      "Post-five-year market rent determination under TBK Art. 344/3 and eviction grounds (Arts. 350-352)",
      "Fact-specific originality assessment under FSEK and neighboring rights",
      "TBK Art. 155 (effect on co-debtors and surety) and Art. 158 (60-day extension); prescription running from before 2012-07-01"
    ]
  },
  {
    engineId := "reasoning-execution-enforcement"
    statute := "2004 IIK m. 16, 19 (7499/1), 62, 65, 66, 67, 68, 68/a, 69, 72, 82, 83/a"
    leanModules := ["TrLaw.Reasoning.ExecutionEnforcementDefeasible"]
    labelTr := "Icra sikayeti, odeme emrine itiraz, itirazin iptali/kaldirilmasi, menfi tespit ve haczedilmezlik modeli"
    labelEn := "Enforcement complaint, payment-order objection, cancellation/removal, negative declaratory, and exemption model"
    modeledScopeTr := "IIK m. 19 tatil-uzamali sure motoru, m. 16 yedi gunluk/suresiz sikayet, m. 62/65 itiraz (cihet/miktar/imza/gecikmis itiraz), m. 67/68/68a/69 itirazin iptali/kaldirilmasi/borctan kurtulma, m. 72 menfi tespit tedbiri/tazminat, m. 82/83a haczedilmezlik ve onceden feragat yasagi ile 2-okumali uzay."
    modeledScopeEn := "IIK Art. 19 holiday-rolled deadline engine, Art. 16 7-day/unlimited complaints, Arts. 62/65 objections (ground/amount/signature/belated), Arts. 67-69 cancellation/removal/release, Art. 72 negative declaratory, Arts. 82/83a prior-waiver bar, and 2-reading space."
    excludedRulesTr := [
      "Kambiyo senetlerine ozgu haciz yolu (m. 167-176) ve ilamli icra ozel itiraz sebepleri (m. 33)",
      "Somut olayda borclunun haline munasip ev deger tespiti (m. 82/1-12)"
    ]
    excludedRulesEn := [
      "Negotiable-instrument enforcement (Arts. 167-176) and judgment-enforcement objections (Art. 33)",
      "Fact-specific valuation of a debtor's suitable homestead (Art. 82/1-12)"
    ]
  },
  {
    engineId := "reasoning-civil-procedure-remedies"
    statute := "6100 HMK m. 77, 103, 114-115, 120, 303, 341, 347-348, 362 (7589/25, AYM K.2026/48), 366, 394, 397, 439 + 6325 m. 18/A + 4686 MTK m. 15/A"
    leanModules := ["TrLaw.Reasoning.CivilProcedureRemediesDefeasible"]
    labelTr := "HMK dava sartlari, kesin hukum, istinaf/temyiz parasal sinirlari, ihtiyati tedbir ve tahkim iptali modeli"
    labelEn := "Civil procedure action conditions, res judicata, appeal thresholds, interim injunctions, and arbitration annulment model"
    modeledScopeTr := "HMK m. 114-115 dava sartlari ve m. 303 kesin hukum/derdestlik uclu ozdesligi, m. 341/347-348/362 (7589/25 ve AYM K.2026/48 zaman ayrimi)/366 istinaf/temyiz/aleyhe bozma yasagi, m. 394/397 tedbir itirazi ve 2 hafta tamamlayici dava dusumu, m. 439 ve MTK m. 15/A tahkim iptali ve 16-okumali uzay."
    modeledScopeEn := "HMK Arts. 114-115 action conditions & Art. 303 triple-identity res judicata, Arts. 341/347-348/362 (Law 7589/25 & AYM K.2026/48 temporal split)/366 appeals & reformatio in peius bar, Arts. 394/397 injunctions & 2-week lapse, Art. 439 & MTK Art. 15/A arbitration annulment, and 16-reading space."
    excludedRulesTr := [
      "HMK m. 375 yargilamanin iadesinin tum bentleri (ayri insan haklari/yenileme modulunde islenir)",
      "Somut olayda kamu duzenine aykirilik veya hakem kararinin esasina iliskin olgusal degerlendirme"
    ]
    excludedRulesEn := [
      "Full list of HMK Art. 375 reopening grounds (covered in the dedicated human-rights/reopening module)",
      "Fact-specific public-order evaluation in arbitral annulment proceedings"
    ]
  },
  {
    engineId := "reasoning-concordat-stay"
    statute := "2004 IIK m. 206, 288-289, 293, 294, 295, 297 (AYM K.2024/97), 308/c/son + 6098 TBK m. 585-586"
    leanModules := ["TrLaw.Reasoning.ConcordatStayDefeasible"]
    labelTr := "Konkordato muhleti, takip yasagi, rehinli alacak siniri, tasarruf izni ve kefil basvuru modeli"
    labelEn := "Concordat moratorium, enforcement stay, pledged-claim boundary, debtor restrictions, and surety recourse model"
    modeledScopeTr := "IIK m. 288 gecici/kesin muhlet esdegerligi ve 7 gun itiraz, m. 294 takip yasagi/zamanasimi durmasi/faiz/m. 206 1. sira istisnasi/temlik yasagi, m. 295 rehinli takipte muhafaza ve satis yasagi, m. 297 (AYM E.2024/10 K.2024/97 sonrasi) mahkeme izni, TBK m. 585 adi kefil basvurusu ve 4-okumali uzay."
    modeledScopeEn := "IIK Art. 288 temporary/definitive moratorium equivalence & 7-day objection, Art. 294 stay/suspension/interest/Art. 206 rank-1 carve-out/future assignment, Art. 295 pledge custody & sale bars, Art. 297 (post-AYM K.2024/97) court permission, TBK Art. 585 simple-surety recourse, and 4-reading space."
    excludedRulesTr := [
      "Konkordato projesinin alacaklilar toplantisindaki nisap hesabi ve tasdik sartlari (m. 302-305)",
      "Konkordato komiserinin ic denetim takdirleri ve malvarliginin terki suretiyle konkordato"
    ]
    excludedRulesEn := [
      "Creditors' meeting approval quorums and concordat confirmation requirements (Arts. 302-305)",
      "Day-to-day commissioner oversight discretion and concordat by asset abandonment"
    ]
  },
  {
    engineId := "reasoning-partial-claim-amendment"
    statute := "6100 HMK m. 107 (7251/7), 109 (7589/19-20), 176, 177 (7251/18), 448/1 + 7589 Gecici m. 1/10 (31.07.2026)"
    leanModules := ["TrLaw.Reasoning.PartialClaimAmendmentDefeasible"]
    labelTr := "Kismi dava, belirsiz alacak artirimi, islah (bozma sonrasi dahil) ve 7589 gecis hukuku modeli"
    labelEn := "Partial action, unquantified claim increase, islah amendment (incl. post-remand), and Law 7589 transition model"
    modeledScopeTr := "HMK m. 109 (7589/19-20 ile feragat disi bir kez artirim ve Gecici m. 1/10 31.07.2026 gecis siniri), m. 107/2 belirsiz alacak artiriminin islah hakkini tuketmemesi, m. 176/177 tek islah hakki ve 7251/18 bozma sonrasi tahkikat sarti, m. 448 derhal uygulama ve 2-okumali yorum uzayi."
    modeledScopeEn := "HMK Art. 109 (Law 7589/19-20 non-waiver & one-time increase plus Prov. Art. 1/10 31.07.2026 cutoff), Art. 107/2 quantification without consuming islah, Arts. 176-177 single-islah & Law 7251/18 post-remand investigation gate, Art. 448 immediate effect, and 2-reading space."
    excludedRulesTr := [
      "Kismi islah ile tamamen islahin yargilama gideri ve teminat (m. 178) hesaplamalari",
      "Somut olayda alacagin dava tarihinde belirlenebilir olup olmadiginin olgusal takdiri"
    ]
    excludedRulesEn := [
      "Litigation-cost and security deposit accounting under HMK Art. 178 for partial vs full islah",
      "Fact-specific determination of whether a claim was objectively quantifiable at filing"
    ]
  },
  {
    engineId := "reasoning-fraudulent-conveyance"
    statute := "2004 IIK m. 277, 278 (7571/2, 25.12.2025), 279, 280, 283, 284"
    leanModules := ["TrLaw.Reasoning.FraudulentConveyanceDefeasible"]
    labelTr := "Tasarrufun iptali davasi, 7571/2 m. 278 sinirlari, aciz/kasit karineleri, m. 283 ve 5 yil hak dusumu modeli"
    labelEn := "Fraudulent conveyance action, Law 7571/2 Art. 278 bounds, insolvency/intent rules, Art. 283, and 5-year forfeiture model"
    modeledScopeTr := "IIK m. 277 aktif/pasif husumet ve aciz vesikasi, m. 278 (7571/2 25.12.2025 1 yil geriye donuk ve hisim/ivazsizlik kurallari), m. 279 aciz halinde tasarruflar, m. 280 zarar verme kasti ve ticari isletme devri karinesi, m. 283 cebri icra/nakdi tazminat tavani, m. 284 bes yil hak dusumu ve 8-okumali uzay."
    modeledScopeEn := "IIK Art. 277 standing & insolvency certificate, Art. 278 (Law 7571/2 25.12.2025 1-year lookback & gratuitous/relative rules), Art. 279 insolvency transfers, Art. 280 intent to harm & commercial-enterprise presumption, Art. 283 execution/cash-cap restitution, Art. 284 5-year forfeiture, and 8-reading space."
    excludedRulesTr := [
      "6183 sayili AATUHK m. 24-31 kamu alacaklarina ozgu tasarrufun iptali rejimi",
      "Muvazaa (TBK m. 19) nedeniyle tapu iptali ve tescil davasinin ayrik sonuclari"
    ]
    excludedRulesEn := [
      "Public-receivable avoidance actions under Law No. 6183 Arts. 24-31",
      "Separate title-cancellation effects of simulation claims under TBK Art. 19"
    ]
  },
  {
    engineId := "reasoning-surety-spousal-consent-aval"
    statute := "6098 TBK m. 582-585, 590/1, 598/3, 603 + 6502 m. 4/6 + 4721 TMK m. 9-15 + 6102 TTK m. 670, 700-702, 794/2 + Yargitay IBBGK 2018/5"
    leanModules := ["TrLaw.Reasoning.SuretySpousalConsentAvalDefeasible"]
    labelTr := "Kefalet nitelikli sekli, es rizasi istisnalari, gercek kisi garantisi ve aval ayrimi modeli"
    labelEn := "Surety qualified form, spousal-consent exemptions, personal guarantee, and aval distinction model"
    modeledScopeTr := "TBK m. 583 el yazisi azami miktar/tarih/muteselsil ibaresi ve sonraki degisiklikler, m. 584 es rizasi zamanlamasi ve m. 584/3 ticari istisnalar, m. 603 gercek kisi garanti genislemesi, TTK m. 700-702 aval ve Yargitay IBBGK 2018/5 baglayici siniri, m. 585/590 adi kefalet basvurusu ve 16-okumali uzay."
    modeledScopeEn := "TBK Art. 583 handwritten max-amount/date/joint-surety clauses & amendments, Art. 584 spousal-consent timing & Art. 584/3 commercial carve-outs, Art. 603 personal-guarantee extension, TTK Arts. 700-702 aval & binding Yargitay IBBGK 2018/5 boundary, Arts. 585/590 simple surety, and 16-reading space."
    excludedRulesTr := [
      "Tuzel kisilerin verdigi garanti sozlesmeleri (TBK m. 603 yalniz gercek kisilere uygulanir)",
      "TBK m. 586 muteselsil kefile basvuru kosullarinin denetimi (konkordato modulunde islenir; burada belirsiz birakilir)",
      "Kambiyo senedinde ciranta/kesideci sorumlulugu ve munferit rucu hesaplamalari"
    ]
    excludedRulesEn := [
      "Corporate guarantee contracts (TBK Art. 603 applies solely to natural-person personal securities)",
      "Testing the TBK Art. 586 conditions for pursuing a joint surety (handled in the concordat module; kept undetermined here)",
      "Endorser/drawer recourse chains and granular contribution accounting on negotiable instruments"
    ]
  },
  {
    engineId := "reasoning-provisional-attachment"
    statute := "2004 IIK m. 19, 257, 258/1, 261, 264, 265"
    leanModules := ["TrLaw.Reasoning.ProvisionalAttachmentDefeasible"]
    labelTr := "Ihtiyati haciz kosullari, vadesi gelmemis alacak, 10/7 gun tamamlayici islem dusumu ve itiraz modeli"
    labelEn := "Provisional attachment eligibility, unmatured debt, 10/7-day complementary lapse, and objection model"
    modeledScopeTr := "IIK m. 257 para alacagi/rehin engeli/vadesi gelmemis alacak sebepleri ve m. 257/3 yalniz borcluya ozgu muacceliyet, m. 258/1 yaklasik ispat, m. 261 on gun infaz istemi, m. 264 yedi gun tamamlayici takip/dava ve dusme halleri, m. 265 yedi gun itiraz/yetki ve 8-okumali yorum uzayi."
    modeledScopeEn := "IIK Art. 257 monetary claim/pledge bar/unmatured grounds & Art. 257/3 debtor-only acceleration, Art. 258/1 approximate proof, Art. 261 10-day execution request, Art. 264 7-day complementary filing & lapse triggers, Art. 265 7-day objection/competence, and 8-reading space."
    excludedRulesTr := [
      "Ihtiyati hacizde teminat tutari ve haksiz ihtiyati haciz tazminati (m. 259) miktari",
      "6183 sayili AATUHK m. 13 kamu alacaklarina ozgu idari ihtiyati haciz rejimi"
    ]
    excludedRulesEn := [
      "Security deposit sizing and wrongful-attachment damages quantification under Art. 259",
      "Administrative provisional attachment for public claims under Law No. 6183 Art. 13"
    ]
  },
  {
    engineId := "reasoning-foreign-judgment-recognition"
    statute := "5718 MOHUK m. 50, 54, 55, 56, 58, 59 + 5490 m. 27/A-3 + Yargitay IBBGK 2012/1"
    leanModules := ["TrLaw.Reasoning.ForeignJudgmentRecognitionDefeasible"]
    labelTr := "Yabanci mahkeme kararlarinin taninmasi ve tenfizi, m. 58 karsiliklilik istisnasi ve m. 59 etki ani modeli"
    labelEn := "Recognition and enforcement of foreign judgments, Art. 58 reciprocity carve-out, and Art. 59 temporal effect model"
    modeledScopeTr := "MOHUK m. 50/54/58 tenfiz ile tanima ayrimi (m. 58/1 c.2 tanimada karsiliklilik aranmamasi), munhasir yetki/askin yetki/savunma hakki/kamu duzeni ve Yargitay IBBGK 2012/1 gerekcesiz karar siniri, revision au fond yasagi, 5490 m. 27/A-3 idari tanima, m. 59 kesinlesme anina geriye yurume ve 4-okumali uzay."
    modeledScopeEn := "MOHUK Arts. 50/54/58 enforcement vs recognition split (no reciprocity under Art. 58/1 s.2), exclusive/exorbitant jurisdiction/defense/public order & binding Yargitay IBBGK 2012/1 unreasoned-judgment rule, revision au fond bar, Law 5490 Art. 27/A-3, Art. 59 retroactive finality, and 4-reading space."
    excludedRulesTr := [
      "Yabanci hakem kararlarinin taninmasi ve tenfizi (MOHUK m. 60-63 ve 1958 New York Sozlesmesi)",
      "Ikili adli yardimlasma sozlesmelerindeki ozel istisnalar"
    ]
    excludedRulesEn := [
      "Recognition and enforcement of foreign arbitral awards (MOHUK Arts. 60-63 and 1958 New York Convention)",
      "Specialized bilateral judicial-assistance treaty derogations"
    ]
  }
]

end TrLaw.ScopeManifest

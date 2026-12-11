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
      "Ozel kanunlarda ongorulen kisa dava sureleri (orn. ivedi yargilama m. 20/A, merkezi sinav m. 20/B, vergi odeme emri 15 gun)",
      "Gecmis yillara ozgu gecici sure durma duzenlemeleri (orn. 7226 sayili Kanun COVID-19 veya 2023 deprem OHAL kararnameleri)"
    ]
    excludedRulesEn := [
      "Special statutory short deadlines (e.g., expedited procedure Art. 20/A, Art. 20/B, tax payment-order 15-day rule)",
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

end TrLaw.ScopeManifest

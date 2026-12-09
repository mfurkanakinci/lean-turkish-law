/-
  TrLaw/LogicalErrors.lean
  Turk Mevzuati Mantiksal ve Yapisal Hata Denetleyicisi ve Cikarilan Kayit Kontrolleri (Lean 4).

  Bu modul 8 yapisal hata turunu karar verilebilir denetleyicilerle tanimlar:
    1. duplicateDesignation  - Ayni liste duzeyinde mukerrer bent harfi
    2. outOfRangeParagraph   - Hedef maddenin gercek fikra sayisini asan atif
    3. missingBent           - Hedef maddenin aktif bent listesinde bulunmayan bent atfi
    4. noAntecedent          - Birinci fikrada veya ilk bentte onculsuz goreli gonderme
    5. figureWordMismatch    - Yaziyla yazilan sayi ile parantez ici rakamin celismesi
    6. countListMismatch     - Giris cumlesindeki sayi ile bent sayisinin uyusmamasi
    7. circularDefinition    - Ayni Tanimlar maddesinde dongusel terim zinciri
    8. pastAtEnactment       - Yayim veya degisiklik tarihinden once dolan son tarih

  Aday vakalar once kural tabanli tarama ve elle tam metin okumasiyla dogrulanir;
  bu modul cikarilan liste ve tarih kayitlarini sifir `sorry` ve sifir uyariyla
  mekanik olarak kontrol eder.
-/

import TrLaw.Schema
import TrLaw.Temporal

namespace TrLaw.LogicalErrors

open TrLaw
open TrLaw.Iyuk
open TrLaw.Temporal

/-- Mevzuat metninde yapisi geregi denetlenebilen sekiz mantiksal hata turu. -/
inductive LogicalFaultKind where
  | duplicateDesignation
  | outOfRangeParagraph
  | missingBent
  | noAntecedent
  | figureWordMismatch
  | countListMismatch
  | circularDefinition
  | pastAtEnactment
  deriving DecidableEq, Repr

instance : ToString LogicalFaultKind where
  toString
    | .duplicateDesignation => "duplicateDesignation"
    | .outOfRangeParagraph  => "outOfRangeParagraph"
    | .missingBent          => "missingBent"
    | .noAntecedent         => "noAntecedent"
    | .figureWordMismatch   => "figureWordMismatch"
    | .countListMismatch    => "countListMismatch"
    | .circularDefinition   => "circularDefinition"
    | .pastAtEnactment      => "pastAtEnactment"

/-! ### 1. Karar Verilebilir Yapisal Denetleyiciler -/

/-- Ayni liste duzeyindeki bent harflerinde tekrar (mukerrer harf) olup olmadigini denetler. -/
def hasDuplicateDesignation : List String → Bool
  | []      => false
  | x :: xs => xs.contains x || hasDuplicateDesignation xs

/-- Atif yapilan fikra numarasinin hedef maddenin toplam fikra sayisini asip asmadigini denetler. -/
def paragraphOutOfRange (cited totalParagraphs : Nat) : Bool :=
  cited == 0 || totalParagraphs < cited

/-- Atif yapilan bent etiketinin hedef maddenin aktif bent listesinde eksik olup olmadigini denetler. -/
def bentMissingFromTarget (activeBents : List String) (citedBent : String) : Bool :=
  !(activeBents.contains citedBent)

/-- 1. fikrada (veya 1. bentte) "yukaridaki / bir onceki" goreli gondermesi varsa `true` doner. -/
def hasNoAntecedent (unitIndex : Nat) (refersToPrevious : Bool) : Bool :=
  refersToPrevious && unitIndex ≤ 1

/-- Giris cumlesinde belirtilen sayi ile altindaki bent sayisinin celisip celismedigini denetler. -/
def hasCountMismatch (stated actual : Nat) : Bool :=
  stated != actual

/-- Yaziyla yazilan sayi ile parantez ici rakam degerinin celisip celismedigini denetler. -/
def hasFigureMismatch (wordValue figureValue : Nat) : Bool :=
  wordValue != figureValue

/-- Yonlu tanim grafi kenarlarindan bir adimda ulasilabilen komsulari dondurur. -/
def defNeighbors (edges : List (String × String)) (u : String) : List String :=
  edges.filterMap (fun (src, dst) => if src == u then some dst else none)

/-- `steps` adim icinde `curr` dugumlerinden birinden `target` dugumune ulasilip ulasilamayacagi. -/
def reachesInSteps (edges : List (String × String)) (target : String) :
    Nat → List String → Bool
  | 0, _         => false
  | _ + 1, []    => false
  | n + 1, front =>
      let next := front.flatMap (defNeighbors edges)
      next.contains target || reachesInSteps edges target n next

/-- Ayni Tanimlar maddesi icindeki yonlu terim grafi herhangi bir dongu iceriyor mu? -/
def hasDefCycle (edges : List (String × String)) : Bool :=
  let nodes := edges.map Prod.fst
  let maxSteps := edges.length + 1
  nodes.any (fun u => reachesInSteps edges u maxSteps [u])

/-- Son basvuru veya uyum tarihinin yayim/yururluk tarihinden once dolup dolmadigini denetler. -/
def isPastAtEnactment (deadline enacted : SimpleDate) : Bool :=
  dateLt deadline enacted

/-- Iki tarih arasindaki gecikme gun sayisi (`enacted - deadline`, negatifse 0). -/
def daysPastAtEnactment (deadline enacted : SimpleDate) : Nat :=
  toEpochDay enacted - toEpochDay deadline

/-! ### 2. Genel Yapisal Tamlik ve Karakterizasyon Teoremleri (Sifir `sorry`) -/

theorem paragraphOutOfRange_of_gt {cited total : Nat} (h : total < cited) :
    paragraphOutOfRange cited total = true := by
  unfold paragraphOutOfRange
  have hlt : decide (total < cited) = true := decide_eq_true h
  simp [hlt]

theorem bentMissingFromTarget_iff (activeBents : List String) (citedBent : String) :
    bentMissingFromTarget activeBents citedBent = true ↔ activeBents.contains citedBent = false := by
  unfold bentMissingFromTarget
  simp

theorem bentMissingFromTarget_nil (citedBent : String) :
    bentMissingFromTarget [] citedBent = true := rfl

theorem hasNoAntecedent_first_unit :
    hasNoAntecedent 1 true = true := rfl

theorem hasNoAntecedent_second_unit_false :
    hasNoAntecedent 2 true = false := rfl

theorem hasCountMismatch_iff (stated actual : Nat) :
    hasCountMismatch stated actual = true ↔ stated ≠ actual := by
  unfold hasCountMismatch
  simp

theorem hasFigureMismatch_iff (w f : Nat) :
    hasFigureMismatch w f = true ↔ w ≠ f := by
  unfold hasFigureMismatch
  simp

theorem hasDuplicateDesignation_cons_mem {x : String} {xs : List String}
    (h : xs.contains x = true) :
    hasDuplicateDesignation (x :: xs) = true := by
  simp only [hasDuplicateDesignation, h, Bool.true_or]

theorem isPastAtEnactment_iff (deadline enacted : SimpleDate) :
    isPastAtEnactment deadline enacted = true ↔ toEpochDay deadline < toEpochDay enacted := by
  unfold isPastAtEnactment dateLt
  simp

/-! ### 3. Dogrulanmis Somut Turk Mevzuati Vakalari (Sifir `sorry`) -/

/-- 1 sayili CBK Madde 256, 1. fikra (Icisleri Bakanligi hizmet birimleri) bent dizisi.
    (h) harfi hem "Sivil Toplumla Iliskiler Genel Mudurlugu" hem "Guvenlik ve Acil Durumlar
    Koordinasyon Merkezi" icin iki kez kullanilmis, (i-noktasiz) harfi atlanmistir. -/
def cbk1M256Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ", "h", "h", "i", "j", "k", "m", "n", "o", "ö"]

theorem cbk1_m256_has_duplicate_h :
    hasDuplicateDesignation cbk1M256Bents = true ∧
    cbk1M256Bents.count "h" = 2 := by
  decide

/-- Kontrol: temiz sirali bir bent listesinde mukerrer harf yoktur. -/
theorem clean_bents_no_duplicate :
    hasDuplicateDesignation ["a", "b", "c", "ç", "d", "e"] = false := by
  decide

/-- Milli Emlak Genel Tebligi (Sira No: 324) -> 6446 sayili Elektrik Piyasasi Kanunu m.19/8.
    6446 m.19 (7257/38 md. ile yeniden duzenlenmis) toplam 6 fikralidir, 8 > 6. -/
theorem teblig324_6446_m19_out_of_range :
    paragraphOutOfRange 8 6 = true ∧
    paragraphOutOfRange 6 6 = false := by
  decide

/-- 5846 sayili FSEK Ek Madde 8 -> 5846 m.72/(3):
    7346/1 md. degisikligi sonrasinda 72 nci madde yalniz (a) ve (b) bentlerinden olusur,
    (3) numarali bent mevcut degildir (yeniden yazimla sema degisimi). -/
def fsek5846M72Bents : List String := ["a", "b"]

theorem fsek5846_ek8_m72_bent3_missing :
    bentMissingFromTarget fsek5846M72Bents "3" = true ∧
    bentMissingFromTarget fsek5846M72Bents "a" = false ∧
    bentMissingFromTarget fsek5846M72Bents "b" = false := by
  decide

/-- 4857 sayili Is Kanunu m.112 -> 4734 sayili Kamu Ihale Kanunu Ek m.8/1-(a) ve (b):
    696 sayili KHK m.84 (7079/79 md.) ile birinci fikra bentsiz tek paragrafa donusmustur. -/
def kik4734Ek8Bents : List String := []

theorem isk4857_m112_4734_ek8_missing_ab :
    bentMissingFromTarget kik4734Ek8Bents "a" = true ∧
    bentMissingFromTarget kik4734Ek8Bents "b" = true := by
  decide

/-- 5627 sayili Enerji Verimliligi Kanunu m.10/1-a-(9) -> 5627 m.7/1-(h):
    m.7/1-(h) bendi 5784/21 md. ile mulga edilmistir, aktif bentler a-g-yumusak-g dizisidir. -/
def enerji5627M7Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ"]

theorem enerji5627_m10_m7_bent_h_missing :
    bentMissingFromTarget enerji5627M7Bents "h" = true ∧
    bentMissingFromTarget enerji5627M7Bents "ğ" = false := by
  decide

/-- 3269 sayili Uzman Erbas Kanunu m.16 (ve m.10) -> 3269 m.12/4-(c-cedilla):
    m.12/4-(c-cedilla) bendi AYM E.2024/26, K.2024/83 karariyla iptal edilmistir. -/
def uzman3269M12Bents : List String :=
  ["a", "b", "c", "d", "e", "f", "g"]

theorem uzman3269_m16_m12_bent_c_missing :
    bentMissingFromTarget uzman3269M12Bents "ç" = true ∧
    bentMissingFromTarget uzman3269M12Bents "b" = false ∧
    bentMissingFromTarget uzman3269M12Bents "d" = false := by
  decide

/-- Disisleri Bakanligi Arsiv Hizmetleri Yonetmeligi -> 6004 sayili Kanun m.8/1-(d):
    6004 m.8 703 sayili KHK ve 7547/14 md. ile yeniden yazilmis, bentsiz tek fikra olmustur. -/
def disisleri6004M8Bents : List String := []

theorem disisleri_arsiv_6004_m8_bent_d_missing :
    bentMissingFromTarget disisleri6004M8Bents "d" = true := by
  decide

/-- Kamunet Agina Baglanma ve Denetim Tebligi -> 5809 sayili Kanun m.5/1-(h):
    m.5/1-(h) bendi 7545/19 md. ile 2025 yilinda mulga edilmistir. -/
def ehaberlesme5809M5Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ", "ı"]

theorem kamunet_5809_m5_bent_h_missing :
    bentMissingFromTarget ehaberlesme5809M5Bents "h" = true ∧
    bentMissingFromTarget ehaberlesme5809M5Bents "ı" = false := by
  decide

/-- 6362 sayili Sermaye Piyasasi Kanunu m.128, 1. fikra (k) bendi:
    Maddenin ilk fikrasi icinde "yukaridaki fikralar uyarinca" gonderimi. -/
theorem spk6362_m128_no_antecedent :
    hasNoAntecedent 1 true = true := by
  decide

/-- Gumruk Genel Tebligi (Tarife) (Seri No: 14), "Kararin duyurulmasi" maddesi, 1. fikra:
    Ilk fikra dogrudan "Yukaridaki fikra hukumlerine gore" ifadesiyle baslar. -/
theorem gumruk_seri14_no_antecedent :
    hasNoAntecedent 1 true = true := by
  decide

/-- Koy Bazli Katilimci Yatirim Programi Yonetmeligi, "Genel degerlendirme kriterleri" m.1. fikra. -/
theorem koy_bazli_yatirim_no_antecedent :
    hasNoAntecedent 1 true = true := by
  decide

/-- Turk Veteriner Hekimleri Birligi Uygulama Yonetmeligi, "Secim" maddesi, 1. fikra (b) bendi. -/
theorem tvb_secim_no_antecedent :
    hasNoAntecedent 1 true = true := by
  decide

/-- 6200 sayili DSI Kanunu m.27: "uc kademeye ayrilir:" basligi altinda 4 harfli bent (a, b, c, d). -/
def dsi6200M27Bents : List String := ["a", "b", "c", "d"]

theorem dsi6200_m27_count_mismatch :
    hasCountMismatch 3 dsi6200M27Bents.length = true ∧
    dsi6200M27Bents.length = 4 := by
  decide

/-- 2004/8 sayili Dis Ticarette Standardizasyon Tebligi m.2 (RG 29/1/2004):
    Ilk yayimda "bir (2) yil" (1 vs 2); 6/2/2004 tarihli RG duzeltmesiyle "iki (2) yil" yapildi. -/
theorem dts_2004_8_figure_word_mismatch :
    hasFigureMismatch 1 2 = true ∧
    hasFigureMismatch 2 2 = false := by
  decide

/-- 4646 sayili Dogal Gaz Piyasasi Kanunu m.3, 33 ve 34 uncu bentler:
    "Ulusal iletim sebekesi" <-> "Ulusal iletim sistemi" iki adimli tanim dongusu. -/
def dogalgaz4646DefEdges : List (String × String) :=
  [ ("ulusal_iletim_sebekesi", "ulusal_iletim_sistemi")
  , ("ulusal_iletim_sistemi", "ulusal_iletim_sebekesi")
  ]

theorem dogalgaz4646_m3_def_cycle :
    hasDefCycle dogalgaz4646DefEdges = true := by
  decide

/-- 5429 sayili Turkiye Istatistik Kanunu m.2, (h)-(k) bentleri:
    Istatistiki birim, Kitle, Sayim ve Ornekleme arasinda kapali tanim agi. -/
def tuik5429DefEdges : List (String × String) :=
  [ ("istatistiki_birim", "sayim")
  , ("istatistiki_birim", "ornekleme")
  , ("kitle", "sayim")
  , ("kitle", "ornekleme")
  , ("kitle", "istatistiki_birim")
  , ("sayim", "kitle")
  , ("sayim", "istatistiki_birim")
  , ("ornekleme", "kitle")
  , ("ornekleme", "istatistiki_birim")
  ]

theorem tuik5429_m2_def_cycle :
    hasDefCycle tuik5429DefEdges = true := by
  decide

/-- 5015 sayili Petrol Piyasasi Kanunu m.2, 10 ve 13 uncu bentler (ve 5307 sayili Kanun m.2):
    "Bayilik" <-> "Fizibilite" iki adimli tanim dongusu. -/
def petrol5015DefEdges : List (String × String) :=
  [ ("bayilik", "fizibilite")
  , ("fizibilite", "bayilik")
  ]

theorem petrol5015_m2_def_cycle :
    hasDefCycle petrol5015DefEdges = true := by
  decide

/-- 4586 sayili Petrolun Boru Hatlari ile Transit Gecisine Dair Kanun m.3, (f) ve (g) bentleri:
    "Transit petrol boru hatti projesi" <-> "Yatirimci" iki adimli tanim dongusu. -/
def transit4586DefEdges : List (String × String) :=
  [ ("transit_proje", "yatirimci")
  , ("yatirimci", "transit_proje")
  ]

theorem transit4586_m3_def_cycle :
    hasDefCycle transit4586DefEdges = true := by
  decide

/-- Kontrol: dongusuz bir tanim grafi (A -> B -> C) `hasDefCycle = false` verir. -/
theorem acyclic_def_graph_clean :
    hasDefCycle [("tuketici_islemi", "tuketici"), ("tuketici", "gercek_kisi")] = false := by
  decide

/-- Gaziantep Buyuksehir Belediyesi Imar Yonetmeligi (RG 1 Kasim 2018):
    Gecici madde son tarihi 1 Ekim 2017; yayimdan 396 gun once dolmustur. -/
def gaziantepDeadline : SimpleDate := { year := 2017, month := 10, day := 1 }
def gaziantepEnacted  : SimpleDate := { year := 2018, month := 11, day := 1 }

theorem gaziantep_imar_past_at_enactment :
    isPastAtEnactment gaziantepDeadline gaziantepEnacted = true ∧
    daysPastAtEnactment gaziantepDeadline gaziantepEnacted = 396 := by
  decide

/-- Belirli Sinif D In Vitro Tani Amacli Tibbi Cihazlar Tebligi (RG 17 Agustos 2024):
    Gecis suresi 25 Temmuz 2024'te sona ermistir; yayimdan 23 gun once dolmustur. -/
def ivdDeadline : SimpleDate := { year := 2024, month := 7, day := 25 }
def ivdEnacted  : SimpleDate := { year := 2024, month := 8, day := 17 }

theorem ivd_sinif_d_past_at_enactment :
    isPastAtEnactment ivdDeadline ivdEnacted = true ∧
    daysPastAtEnactment ivdDeadline ivdEnacted = 23 := by
  decide

/-- SPK Gayrimenkul Degerleme Kuruluslari Tebligi (III-62.3) Gecici m.1/1 degisikligi (RG 18 Temmuz 2020):
    Yeniden yazilan fikra 1 Ocak 2020 uyum tarihini korur; degisiklikten 199 gun once dolmustur. -/
def spkGdDeadline : SimpleDate := { year := 2020, month := 1, day := 1 }
def spkGdAmended  : SimpleDate := { year := 2020, month := 7, day := 18 }

theorem spk_gd_iii623_past_at_amendment :
    isPastAtEnactment spkGdDeadline spkGdAmended = true ∧
    daysPastAtEnactment spkGdDeadline spkGdAmended = 199 := by
  decide

/-- Kontrol: son tarih yayim tarihinden sonra ise `isPastAtEnactment = false`. -/
theorem future_deadline_clean :
    isPastAtEnactment { year := 2025, month := 12, day := 31 } { year := 2025, month := 1, day := 1 } = false := by
  decide

end TrLaw.LogicalErrors

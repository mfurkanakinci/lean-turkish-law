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

theorem hasDuplicateDesignation_cons_mem {x : String} {xs : List String}
    (h : xs.contains x = true) :
    hasDuplicateDesignation (x :: xs) = true := by
  simp only [hasDuplicateDesignation, h, Bool.true_or]

/-! ### 3. Cikarilan Somut Turk Mevzuati Kayit Kontrolleri (`example`, teorem sayimina katilmaz)
    Not: Bu kontroller elle teyit edilmis bent/tarih/tanim kayitlarinin denetleyici
    fonksiyonlarla tutarliligini derleme aninda sinayan regresyon ornekleridir;
    basli basina hukuki teorem olarak sayilmaz. -/

/-- 1 sayili CBK Madde 256, 1. fikra (Icisleri Bakanligi hizmet birimleri) bent dizisi. -/
def cbk1M256Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ", "h", "h", "i", "j", "k", "m", "n", "o", "ö"]

example :
    hasDuplicateDesignation cbk1M256Bents = true ∧
    cbk1M256Bents.count "h" = 2 ∧
    hasDuplicateDesignation ["a", "b", "c", "ç", "d", "e"] = false := by
  decide

/-- Milli Emlak Genel Tebligi (Sira No: 324) -> 6446 m.19/8 (toplam 6 fikra). -/
example :
    paragraphOutOfRange 8 6 = true ∧
    paragraphOutOfRange 6 6 = false := by
  decide

/-- 5846 sayili FSEK Ek Madde 8 -> 5846 m.72/(3) (aktif bentler: a, b). -/
def fsek5846M72Bents : List String := ["a", "b"]

/-- 4857 sayili Is Kanunu m.112 -> 4734 Ek m.8/1-(a)-(b) (bentsiz tek paragraf). -/
def kik4734Ek8Bents : List String := []

/-- 5627 sayili Kanun m.10/1-a-(9) -> 5627 m.7/1-(h) (5784/21 md. ile mulga). -/
def enerji5627M7Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ"]

/-- 3269 sayili Kanun m.16 -> 3269 m.12/4-(ç) (AYM E.2024/26, K.2024/83 ile iptal). -/
def uzman3269M12Bents : List String :=
  ["a", "b", "c", "d", "e", "f", "g"]

/-- Disisleri Arsiv Yonetmeligi -> 6004 m.8/1-(d) (bentsiz tek fikra). -/
def disisleri6004M8Bents : List String := []

/-- Kamunet Tebligi -> 5809 m.5/1-(h) (7545/19 md. ile mulga). -/
def ehaberlesme5809M5Bents : List String :=
  ["a", "b", "c", "ç", "d", "e", "f", "g", "ğ", "ı"]

example :
    bentMissingFromTarget fsek5846M72Bents "3" = true ∧
    bentMissingFromTarget fsek5846M72Bents "a" = false ∧
    bentMissingFromTarget kik4734Ek8Bents "a" = true ∧
    bentMissingFromTarget kik4734Ek8Bents "b" = true ∧
    bentMissingFromTarget enerji5627M7Bents "h" = true ∧
    bentMissingFromTarget enerji5627M7Bents "ğ" = false ∧
    bentMissingFromTarget uzman3269M12Bents "ç" = true ∧
    bentMissingFromTarget uzman3269M12Bents "b" = false ∧
    bentMissingFromTarget disisleri6004M8Bents "d" = true ∧
    bentMissingFromTarget ehaberlesme5809M5Bents "h" = true ∧
    bentMissingFromTarget ehaberlesme5809M5Bents "ı" = false := by
  decide

/-- Onculsuz goreli gonderme (1. fikra icinde "yukaridaki fikralar") denetleyici kontrolu. -/
example :
    hasNoAntecedent 1 true = true ∧
    hasNoAntecedent 2 true = false := by
  decide

/-- 6200 sayili DSI Kanunu m.27 (3 beyan vs 4 bent) ve 2004/8 Teblig ("bir (2) yil"). -/
def dsi6200M27Bents : List String := ["a", "b", "c", "d"]

example :
    hasCountMismatch 3 dsi6200M27Bents.length = true ∧
    dsi6200M27Bents.length = 4 ∧
    hasFigureMismatch 1 2 = true ∧
    hasFigureMismatch 2 2 = false := by
  decide

/-- 4646 m.3, 5429 m.2, 5015 m.2 ve 4586 m.3 tanim dongusu graf kayitlari. -/
def dogalgaz4646DefEdges : List (String × String) :=
  [ ("ulusal_iletim_sebekesi", "ulusal_iletim_sistemi")
  , ("ulusal_iletim_sistemi", "ulusal_iletim_sebekesi")
  ]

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

def petrol5015DefEdges : List (String × String) :=
  [ ("bayilik", "fizibilite")
  , ("fizibilite", "bayilik")
  ]

def transit4586DefEdges : List (String × String) :=
  [ ("transit_proje", "yatirimci")
  , ("yatirimci", "transit_proje")
  ]

example :
    hasDefCycle dogalgaz4646DefEdges = true ∧
    hasDefCycle tuik5429DefEdges = true ∧
    hasDefCycle petrol5015DefEdges = true ∧
    hasDefCycle transit4586DefEdges = true ∧
    hasDefCycle [("tuketici_islemi", "tuketici"), ("tuketici", "gercek_kisi")] = false := by
  decide

/-- Yayim/degisiklik tarihinde dolmus son tarih kayitlari (Gaziantep Imar, IVD Sinif D, SPK III-62.3). -/
def gaziantepDeadline : SimpleDate := { year := 2017, month := 10, day := 1 }
def gaziantepEnacted  : SimpleDate := { year := 2018, month := 11, day := 1 }
def ivdDeadline : SimpleDate := { year := 2024, month := 7, day := 25 }
def ivdEnacted  : SimpleDate := { year := 2024, month := 8, day := 17 }
def spkGdDeadline : SimpleDate := { year := 2020, month := 1, day := 1 }
def spkGdAmended  : SimpleDate := { year := 2020, month := 7, day := 18 }

example :
    isPastAtEnactment gaziantepDeadline gaziantepEnacted = true ∧
    daysPastAtEnactment gaziantepDeadline gaziantepEnacted = 396 ∧
    isPastAtEnactment ivdDeadline ivdEnacted = true ∧
    daysPastAtEnactment ivdDeadline ivdEnacted = 23 ∧
    isPastAtEnactment spkGdDeadline spkGdAmended = true ∧
    daysPastAtEnactment spkGdDeadline spkGdAmended = 199 ∧
    isPastAtEnactment { year := 2025, month := 12, day := 31 } { year := 2025, month := 1, day := 1 } = false := by
  decide

end TrLaw.LogicalErrors

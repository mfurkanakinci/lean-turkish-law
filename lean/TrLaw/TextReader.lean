/-
  TrLaw/TextReader.lean
  Metinden Degere (Text-to-Value) Turkce Kanun Ibaresi Okuyucu Pilotu (Lean 4).

  Bu modul iki sinirli ornek uzerinde, kanun veya teblig ibaresinden sayisal
  degerin dogrudan Lean 4 cekirdegi icinde okunabilecegini gosterir:
    1. Sure kurallari:
       - 7201 sayili Tebligat Kanunu m.7/a ("izleyen besinci gunun sonunda") -> 5
       - 2577 sayili IYUK m.7/1 ("idare mahkemelerinde altmis ve vergi mahkemelerinde otuz gundur") -> (60, 30)
    2. Yazi-rakam uyusmazligi (tarihsel duzeltilmis kayit):
       - 2004/8 sayili Teblig ilk metni ("ithalattan bir (2) yil") -> (1, 2) ve 1 != 2
       - Duzeltme sonrasi metin ("ithalattan iki (2) yil") -> (2, 2) ve 2 == 2

  Kapsam disi veya taninmayan metinler icin okuyucu acikca `none` dondurur.
  Sifir `sorry`, sifir uyari.
-/

import TrLaw.ExecutablePilot
import TrLaw.Codes.Hmk6100
import TrLaw.LogicalErrors

namespace TrLaw.TextReader

open TrLaw.Codes.Tatiller2429
open TrLaw.Iyuk
open TrLaw.Codes.Hmk6100
open TrLaw.LogicalErrors

/-! ### 1. Turkce Sayi, Sira Sayisi ve Rakam Okuyuculari -/

/-- Temel Turkce sayma sayilarini dogal sayiya cevirir; kapsam disi sozcuklerde `none` doner. -/
def parseTrCardinal : String → Option Nat
  | "bir"     => some 1
  | "iki"     => some 2
  | "üç"      => some 3
  | "dört"    => some 4
  | "beş"     => some 5
  | "altı"    => some 6
  | "yedi"    => some 7
  | "sekiz"   => some 8
  | "dokuz"   => some 9
  | "on"      => some 10
  | "onbeş"   => some 15
  | "yirmi"   => some 20
  | "otuz"    => some 30
  | "kırk"    => some 40
  | "elli"    => some 50
  | "altmış"  => some 60
  | "doksan"  => some 90
  | _         => none

/-- Temel Turkce sira sayilarini dogal sayiya cevirir; kapsam disi sozcuklerde `none` doner. -/
def parseTrOrdinal : String → Option Nat
  | "birinci"   => some 1
  | "ikinci"    => some 2
  | "üçüncü"    => some 3
  | "dördüncü"  => some 4
  | "beşinci"   => some 5
  | "altıncı"   => some 6
  | "yedinci"   => some 7
  | "sekizinci" => some 8
  | "dokuzuncu" => some 9
  | "onuncu"    => some 10
  | _           => none

/-- Yalniz ASCII rakamlardan olusan bos olmayan dizgiyi dogal sayiya cevirir. -/
def parseAsciiNat (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty then none
  else
    cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some n =>
        if '0' ≤ c && c ≤ '9' then
          some (n * 10 + (c.toNat - '0'.toNat))
        else
          none) (some 0)

/-- Metni `List Char` uzerinde saf yapisal ozyinelemeyle bosluklardan boler (tam cekirdek indirgenebilir). -/
def splitSpacesChars (cs : List Char) (cur : List Char) : List (List Char) :=
  match cs with
  | [] => if cur.isEmpty then [] else [cur.reverse]
  | c :: rest =>
      if c == ' ' || c == '\n' || c == '\t' then
        if cur.isEmpty then splitSpacesChars rest []
        else cur.reverse :: splitSpacesChars rest []
      else
        splitSpacesChars rest (c :: cur)

/-- Sozcugun kenarindaki noktalama isaretlerini temizler (parantez haric). -/
def stripEdgePunctChars (cs : List Char) : List Char :=
  let isPunct (c : Char) : Bool :=
    c == ',' || c == '.' || c == ';' || c == ':'
  (cs.dropWhile isPunct).reverse.dropWhile isPunct |>.reverse

/-- Metni bosluklardan bolerek temiz sozcuk listesine donusturur. -/
def tokenizeWords (s : String) : List String :=
  (splitSpacesChars s.toList []).filterMap fun cs =>
    let clean := stripEdgePunctChars cs
    if clean.isEmpty then none else some (String.ofList clean)

/-! ### 2. Sure Ibarelerinden Deger Okuma (7201 m.7/a ve IYUK m.7/1) -/

/-- `izleyen <sira_sayisi> günün` kalibindan teblig bekleme gununu okur. -/
def parseETebligatFromTokens : List String → Option Nat
  | "izleyen" :: ordWord :: "günün" :: _ => parseTrOrdinal ordWord
  | _ :: rest => parseETebligatFromTokens rest
  | [] => none

/-- 7201 m.7/a cumlesinden e-Tebligat teblig sayilma gununu (orn. 5) dogrudan metinden okur. -/
def parseETebligatDelayDays (clause : String) : Option Nat :=
  parseETebligatFromTokens (tokenizeWords clause)

/-- `idare mahkemelerinde <n1> ve vergi mahkemelerinde <n2> gündür` kalibini okur. -/
def parseIyukFromTokens : List String → Option (Nat × Nat)
  | "idare" :: "mahkemelerinde" :: w1 :: "ve" :: "vergi" :: "mahkemelerinde" :: w2 :: "gündür" :: _ =>
      match parseTrCardinal w1, parseTrCardinal w2 with
      | some d1, some d2 => some (d1, d2)
      | _, _ => none
  | _ :: rest => parseIyukFromTokens rest
  | [] => none

/-- 2577 sayili IYUK m.7/1 cumlesinden idare ve vergi dava surelerini (60, 30) okur. -/
def parseIyukBaseDays (clause : String) : Option (Nat × Nat) :=
  parseIyukFromTokens (tokenizeWords clause)

/-! ### 3. Yazi-Rakam Cifti Okuyucu ("bir (2)") -/

/-- Parantez icindeki `(N)` rakamini cozer; bicim uymazsa `none` doner. -/
def parseParenNat (tok : String) : Option Nat :=
  match tok.toList with
  | '(' :: rest =>
      match rest.reverse with
      | ')' :: digitsRev => parseAsciiNat (String.ofList digitsRev.reverse)
      | _ => none
  | _ => none

/-- Ardışık `<turkce_sayi> (<rakam>)` ciftini metin icinden okur. -/
def parseWordAndParenFromTokens : List String → Option (Nat × Nat)
  | w :: p :: rest =>
      match parseTrCardinal w, parseParenNat p with
      | some wVal, some pVal => some (wVal, pVal)
      | _, _ => parseWordAndParenFromTokens (p :: rest)
  | _ => none

/-- Metin icindeki ilk `<yaziyla_sayi> (<rakam>)` ciftini cozer; bulamazsa `none` doner. -/
def parseWordAndParenDigit (phrase : String) : Option (Nat × Nat) :=
  parseWordAndParenFromTokens (tokenizeWords phrase)

/-- Metinden okunan yazi-rakam ciftinde celiski olup olmadigini dondurur (`none` = eslesmedi). -/
def checkTextFigureMismatch (phrase : String) : Option Bool :=
  match parseWordAndParenDigit phrase with
  | some (wVal, pVal) => some (hasFigureMismatch wVal pVal)
  | none => none

/-! ### 4. Kanun ve Teblig Metinlerinden Dogrudan Kanitlar (Sifir `sorry`) -/

/-- 7201 sayili Tebligat Kanunu m.7/a dorduncu fikra (birebir resmi ibare). -/
def clause7201M7a : String :=
  "Elektronik yolla tebligat, muhatabın elektronik adresine ulaştığı tarihi izleyen beşinci günün sonunda yapılmış sayılır."

/-- 2577 sayili IYUK m.7/1 (birebir resmi ibare). -/
def clauseIyukM7 : String :=
  "Dava açma süresi, özel kanunlarında ayrı süre gösterilmeyen hallerde Danıştayda ve idare mahkemelerinde altmış ve vergi mahkemelerinde otuz gündür."

/-- 2004/8 sayili Teblig ilk yayimindaki (sonradan Resmi Gazete ile duzeltilen) tarihsel ibare. -/
def historicalTeblig2004Phrase : String :=
  "ithalattan bir (2) yıl"

/-- 2004/8 sayili Tebligin 6/2/2004 tarihli Resmi Gazete duzeltmesi sonrasindaki ibaresi. -/
def correctedTeblig2004Phrase : String :=
  "ithalattan iki (2) yıl"

set_option maxRecDepth 2000 in
/-- 7201 m.7/a metninden Lean cekirdeginin okudugu gun sayisi 5'tir. -/
theorem tebligat7201_m7a_text_yields_five :
    parseETebligatDelayDays clause7201M7a = some 5 := by
  decide

/-- 7201 m.7/a metninden okunan 5 gun, her tarih `d` icin `eTebligatServedDate d` hesabina esittir. -/
theorem tebligat7201_text_matches_calculator (d : SimpleDate) :
    match parseETebligatDelayDays clause7201M7a with
    | some n => eTebligatServedDate d = addDays d n
    | none => False := by
  rw [tebligat7201_m7a_text_yields_five]
  exact eTebligat_adds_five_days d

set_option maxRecDepth 2500 in
/-- 2577 sayili IYUK m.7/1 metninden okunan (60, 30) sureleri `SuitKind.baseDays` ile birebir uyusur. -/
theorem iyuk2577_m7_text_matches_calculator :
    parseIyukBaseDays clauseIyukM7 = some (SuitKind.idareDanistay.baseDays, SuitKind.vergi.baseDays) := by
  decide

/-- Tarihsel (duzeltilmis) 2004/8 Teblig ibaresi ("bir (2)") Lean cekirdeginde (1, 2) olarak okunur ve celiski verir. -/
theorem dts_2004_8_text_reader_detects_mismatch :
    parseWordAndParenDigit historicalTeblig2004Phrase = some (1, 2) ∧
    checkTextFigureMismatch historicalTeblig2004Phrase = some true := by
  decide

/-- Duzeltme sonrasi ibare ("iki (2)") Lean cekirdeginde (2, 2) olarak okunur ve tutarlidir. -/
theorem dts_2004_8_corrected_text_consistent :
    parseWordAndParenDigit correctedTeblig2004Phrase = some (2, 2) ∧
    checkTextFigureMismatch correctedTeblig2004Phrase = some false := by
  decide

/-- Kapsam disi veya bozuk bicimli metinlerde okuyucu hata gizlemez, acikca `none` dondurur. -/
theorem text_reader_oov_returns_none :
    parseTrCardinal "yüz" = none ∧
    parseTrOrdinal "yirminci" = none ∧
    parseWordAndParenDigit "ithalattan bilinmeyen (2) yıl" = none ∧
    parseWordAndParenDigit "ithalattan iki (abc) yıl" = none ∧
    parseETebligatDelayDays "tebligat derhal yapılır." = none := by
  decide

/-! ### 5. Takvim Tarihi Okuyucusu ve Imkansiz Tarih Kanitlari (DVNS-esinli) -/

/-- `needle` listesinin `haystack` basinda onek olup olmadigini saf yapisal olarak denetler. -/
def listHasPrefix : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, n :: ns => if h == n then listHasPrefix hs ns else false

/-- `needle` alt dizgisinin `haystack` icinde gecip gecmedigini saf cekirdek icinde denetler. -/
def containsSubstrChars : List Char → List Char → Bool
  | [], [] => true
  | [], _ :: _ => false
  | h :: hs, needle =>
      if listHasPrefix (h :: hs) needle then true
      else containsSubstrChars hs needle

/-- Dizgi icinde birebir alt dizgi gecip gecmedigini dondurur. -/
def containsSubstr (haystack needle : String) : Bool :=
  containsSubstrChars haystack.toList needle.toList

/-- Tarih dizgisini `.` veya `/` ayracindan boler (tam cekirdek indirgenebilir). -/
def splitDateSepChars (cs : List Char) (cur : List Char) : List (List Char) :=
  match cs with
  | [] => [cur.reverse]
  | c :: rest =>
      if c == '.' || c == '/' then
        cur.reverse :: splitDateSepChars rest []
      else
        splitDateSepChars rest (c :: cur)

/-- `GG.AA.YYYY` veya `GG/AA/YYYY` bicimindeki tarih dizgisini `(gun, ay, yil)` uclusune cevirir. -/
def parseNumericDate (s : String) : Option (Nat × Nat × Nat) :=
  match splitDateSepChars s.toList [] with
  | [ds, ms, ys] =>
      match parseAsciiNat (String.ofList ds),
            parseAsciiNat (String.ofList ms),
            parseAsciiNat (String.ofList ys) with
      | some d, some m, some y => some (d, m, y)
      | _, _, _ => none
  | _ => none

/-- Miladi takvimde `(yil, ay, gun)` tarihinin gercekten var olup olmadigini denetler. -/
def isValidCalendarDate (y m d : Nat) : Bool :=
  1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth y m

/-- Sayisal tarih dizgisini metinden okuyup takvim gecerliligini dondurur (`none` = tarih bicimi degil). -/
def isValidCalendarDateString (s : String) : Option Bool :=
  match parseNumericDate s with
  | some (d, m, y) => some (isValidCalendarDate y m d)
  | none => none

/-- Evrensel kural: 0 veya 12'den buyuk ay numarasi hicbir yil ve gunde gecerli tarih olamaz. -/
theorem isValidCalendarDate_rejects_invalid_month (y m d : Nat) (h : m = 0 ∨ m > 12) :
    isValidCalendarDate y m d = false := by
  unfold isValidCalendarDate
  rcases h with rfl | hgt
  · simp
  · have hnot : ¬ (m ≤ 12) := Nat.not_le.mpr hgt
    simp [hnot]

/-- Evrensel kural: artik olmayan hicbir yilda 29 Subat gecerli tarih degildir. -/
theorem isValidCalendarDate_rejects_nonleap_feb29 (y : Nat) (h : isLeapYear y = false) :
    isValidCalendarDate y 2 29 = false := by
  unfold isValidCalendarDate daysInMonth
  simp [h]

/-- Evrensel kural: 30 gun ceken aylarda (Nisan, Haziran, Eylul, Kasim) 31. gun hicbir yilda yoktur. -/
theorem isValidCalendarDate_rejects_31_in_short_months (y m : Nat)
    (h : m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11) :
    isValidCalendarDate y m 31 = false := by
  unfold isValidCalendarDate daysInMonth
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Ikincil mevzuat bulgusu 1: Aromaterapotik Urunler Yonetmeligi (RG 2/7/2026) icindeki "26/16/2021" (16. ay). -/
theorem impossible_date_aromaterapotik_2026 :
    containsSubstr "ı) 26/16/2021 tarihli ve 31523 sayılı Resmî Gazete" "26/16/2021" = true ∧
    parseNumericDate "26/16/2021" = some (26, 16, 2021) ∧
    isValidCalendarDateString "26/16/2021" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 2: Tahsilat Genel Tebligi Seri A Sira No 1 (RG 30/6/2007) icindeki "29.02.2007". -/
theorem impossible_date_tahsilat_tebligi_2007 :
    containsSubstr "31.01.2007-29.02.2007 tarihleri arasındaki 1 aylık süre" "29.02.2007" = true ∧
    parseNumericDate "29.02.2007" = some (29, 2, 2007) ∧
    isValidCalendarDateString "29.02.2007" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 3: KIT ve PTT 2013-2015 Ucret Tebligi 2015/1 (RG 10/9/2015) icindeki "31/6/2013". -/
theorem impossible_date_kit_ucret_tebligi_2015 :
    containsSubstr "23/5/2013-31/6/2013 tarihleri arasında geçerli olmak üzere" "31/6/2013" = true ∧
    parseNumericDate "31/6/2013" = some (31, 6, 2013) ∧
    isValidCalendarDateString "31/6/2013" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 4: Ayakta Teshis ve Tedavi Ozel Saglik Kuruluslari Yonetmeligi icindeki "33/8/2010". -/
theorem impossible_date_ozel_saglik_yonetmelik_2015 :
    containsSubstr "(1) 33/8/2010 tarihinden önce açılmış olan muayenehaneler" "33/8/2010" = true ∧
    parseNumericDate "33/8/2010" = some (33, 8, 2010) ∧
    isValidCalendarDateString "33/8/2010" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 5: TESK Calisma Tarz ve Esaslari Yonetmeligi (RG 13/9/1998) icindeki "31/11/1973". -/
theorem impossible_date_tesk_yonetmelik_1998 :
    containsSubstr "Bu Yönetmelikle,31/11/1973 tarihli ve 14701 sayılı Resmi Gazete" "31/11/1973" = true ∧
    parseNumericDate "31/11/1973" = some (31, 11, 1973) ∧
    isValidCalendarDateString "31/11/1973" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 6: Ithalatta Haksiz Rekabet Tebligi 2012/11 (RG 16/5/2012) icindeki "28/0/2011". -/
theorem impossible_date_haksiz_rekabet_2012 :
    containsSubstr "başvuru üzerine, 28/0/2011 tarihli ve 28008 sayılı Resmî Gazete" "28/0/2011" = true ∧
    parseNumericDate "28/0/2011" = some (28, 0, 2011) ∧
    isValidCalendarDateString "28/0/2011" = some false := by
  decide

/-- Ikincil mevzuat bulgusu 7: 2829 Sayili Kanun Uygulama Yonetmeligi (RG 19/12/1983) icindeki "01/0/1983". -/
theorem impossible_date_2829_yonetmelik_1983 :
    containsSubstr "Kanunun yürürlüğe girdiği 01/0/1983 tarihinden itibaren" "01/0/1983" = true ∧
    parseNumericDate "01/0/1983" = some (1, 0, 1983) ∧
    isValidCalendarDateString "01/0/1983" = some false := by
  decide

/-! ### 6. Kurul Kararlarinda Imkansiz Takvim Tarihi Kanitlari (KVKK ve Rekabet Kurumu) -/

/-- KVKK 2019/387 (17/12/2019, VERBIS kayit surelerinin uzatilmasi): Eylul 30 gundur ("31.09.2020"). -/
theorem impossible_date_kvkk_2019_387 :
    containsSubstr "belirlenen sürenin 31.09.2020 tarihine" "31.09.2020" = true ∧
    parseNumericDate "31.09.2020" = some (31, 9, 2020) ∧
    isValidCalendarDateString "31.09.2020" = some false := by
  decide

/-- Rekabet Kurulu 26-13/381-150 (09/04/2026): Nisan 30 gundur ("31.04.2026"). -/
theorem impossible_date_rekabet_26_13_381_150 :
    containsSubstr "Kurum kayıtlarına 31.04.2026 tarih ve 82621 sayı ile giren" "31.04.2026" = true ∧
    parseNumericDate "31.04.2026" = some (31, 4, 2026) ∧
    isValidCalendarDateString "31.04.2026" = some false := by
  decide

/-- Rekabet Kurulu 19-06/60-24 (07/02/2019): Subat 2018 28 gundur ("31.02.2018"). -/
theorem impossible_date_rekabet_19_06_60_24 :
    containsSubstr "31.02.2018 tarihli ve 18-17/302-151 sayılı kararında" "31.02.2018" = true ∧
    parseNumericDate "31.02.2018" = some (31, 2, 2018) ∧
    isValidCalendarDateString "31.02.2018" = some false := by
  decide

/-- Rekabet Kurulu 22-54/823-336 (08/12/2022): Kasim 30 gundur ("31.11.2022"). -/
theorem impossible_date_rekabet_22_54_823_336 :
    containsSubstr "Kurum kayıtlarına 31.11.2022 tarih ve 33370 sayı ile intikal eden" "31.11.2022" = true ∧
    parseNumericDate "31.11.2022" = some (31, 11, 2022) ∧
    isValidCalendarDateString "31.11.2022" = some false := by
  decide

/-- Rekabet Kurulu 19-21/309-134 (13/06/2019): 2013 artik yil degildir ("29.02.2013"). -/
theorem impossible_date_rekabet_19_21_309_134 :
    containsSubstr "menfi tespit verilmesine ilişkin 29.02.2013 tarih" "29.02.2013" = true ∧
    parseNumericDate "29.02.2013" = some (29, 2, 2013) ∧
    isValidCalendarDateString "29.02.2013" = some false := by
  decide

end TrLaw.TextReader

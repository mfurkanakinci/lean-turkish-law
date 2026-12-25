/-
  TrLaw/Codes/Infaz5275.lean
  5275 sayılı Ceza ve Güvenlik Tedbirlerinin İnfazı Hakkında Kanun'dan seçili
  koşullu salıverilme, denetimli serbestlik, tekerrür, adli para cezasından çevrilen
  hapis, çocuk infazı, içtima ve zaman-geçiş hükümlerinin Lean 4 biçimsel modeli
  (5275 m. 99, m. 105/A, m. 106/4-7-9, m. 107, m. 108, Geçici m. 6, 9/4, 10/6, 11;
  5237 TCK m. 7/2-3, m. 58/5 ve 3713 TMK m. 17).

  Temel ilkeler:
    - Süreli hapiste koşullu salıverilme hesabı doğrudan zaman bakımından yasa sürümü
      seçicisine (`applicableLawVersions` + `selectFavorableAcrossVersions`) bağlıdır:
      7242 öncesi genel oran 2/3, 6545 öncesi m. 108/9 yok (2/3), 7242 sonrası genel 1/2,
      7550 öncesi 2. tekerrür yasak, 7550 sonrası 2. tekerrür 3/4.
    - 6545/82 ile 28.06.2014 tarihinde eklenen m. 108/8 (çocuk mağdur) ve m. 108/9
      müebbet/ağırlaştırılmış müebbet ağırlaştırmaları 28.06.2014 öncesi fiillere
      geriye yürütülmez.
    - Adli para cezasından çevrilen hapis ayrı ceza türüdür (m. 106/4 çocukta çevrilmez,
      m. 106/7 tek hükümde 3 yıl / çoklu hükümde önce tekil 3 yıl sonra toplam 5 yıl tavan,
      m. 106/9 koşullu salıverilme yok, m. 105/A f.4 denetimli serbestlik yok). İçtimada
      çevrilmiş para cezası düzenli hapislerin tavan bayraklarını (örgüt/tekerrür) etkilemez.
    - 3713 m. 17/2-4 terör koşullu salıverilme yasakları oran hesabından önce işlenir.
    - Çocuk kurum çarpanı (m. 107/5 ve Geçici m. 6/4) YALNIZ ceza infaz kurumunda fiilen
      geçirilen günlere uygulanır; dışarıdaki denetimli serbestlik günleri 1:1 kredi üretir.
    - Sağlık/engellilik/kocama nedeniyle hayatını yalnız idame ettirememe koşulu ve rapor
      yolu (hastane sağlık kurulu vs Adli Tıp Kurumu raporu/onayı) m. 105/A f.3(b) ve
      Geçici m. 6/2(b) için ayrı ayrı modellenir.
    - Geçici m. 10/6 iki ayrı kurum yolunu (kapalıdan açığa geçiş vs zaten açıkta bulunma)
      ayrı ayrı modeller ve varsayılan olarak kapalıdır.

  Not: 1 yıl = 365 gün, 1 ay = 30 gün standart gün ölçeği kullanılır. Çıktıdaki asgari
  kurum süresi kanuni sayısal tabandır; fiili tahliye ayrıca talep, iyi hal kararı (m. 89),
  açık ceza infaz kurumu veya çocuk eğitimevinde bulunma (ya da m. 105/A f.2 yahut Geçici
  m. 6/3 kapsamındaki alternatif koşullar) ve infaz hakimi kararına bağlıdır.
-/

import TrLaw.Codes.Tatiller2429

namespace TrLaw.Codes.Infaz5275

open TrLaw.Iyuk

/-- Standart gün ölçeği sabitleri (1 yıl = 365 gün, 1 ay = 30 gün). -/
def daysPerYear : Nat := 365
def daysPerMonth : Nat := 30

/-- Kanundaki kritik suç tarihi ve yürürlük eşikleri. -/
def date3713Effective : SimpleDate := ⟨1991, 4, 12⟩     -- 3713 s.K. RG 12/4/1991 (Geçici m. 7: m. 17 yalnız sonraki fiillere)
def date6545Effective : SimpleDate := ⟨2014, 6, 28⟩      -- 6545 s.K. yürürlük (m. 108/8-9, Geçici m. 9/4)
def dateKhk671Cutoff : SimpleDate := ⟨2016, 7, 1⟩        -- KHK-671/32 (6757/28) suç tarihi eşiği (dahil)
def dateKhk671Effective : SimpleDate := ⟨2016, 8, 17⟩    -- KHK-671/32 RG 17/8/2016 (1/2 KS + 2 yıl DS)
def dateGecici6Cutoff : SimpleDate := ⟨2020, 3, 30⟩      -- 7242 s.K. Geçici m. 6 suç tarihi eşiği (dahil)
def dateLaw7242Effective : SimpleDate := ⟨2020, 4, 15⟩   -- 7242 s.K. RG 15/4/2020 (genel KS 2/3 -> 1/2, örgüt 3/4 -> 2/3, 1. tekerrür 3/4 -> 2/3)
def dateLaw7456Effective : SimpleDate := ⟨2023, 7, 15⟩   -- 7456 s.K. RG 15/7/2023 (Geçici m. 10/6 yürürlük)
def dateGecici10Cutoff : SimpleDate := ⟨2023, 7, 31⟩     -- 7456/7571 Geçici m. 10/6 suç tarihi eşiği (dahil)
def dateLaw7550Effective : SimpleDate := ⟨2025, 6, 4⟩    -- 7550 s.K. RG 4/6/2025-32920 (Mük.) (m. 105/A f.1, m. 108/2-3, Geçici m. 11)
def dateLaw7593Effective : SimpleDate := ⟨2026, 8, 18⟩   -- 7593 s.K. RG 18/8/2026-33344 (m. 107/5 çocuk 1=2 istisnaları)
def dateDefaultEvaluation : SimpleDate := ⟨2026, 12, 10⟩ -- Varsayılan değerlendirme tarihi (7550 & 7593 yürürlükte)

/-- Hükmedilen ceza türü (`m. 106/4-7-9` uyarınca çevrilmiş adli para ayrıdır). -/
inductive SentenceKind where
  | determinate (days : Nat)
  | convertedFine (days : Nat) -- m. 106/4-7-9 & m. 105/A f.4: çocukta çevrilmez, tekil max 3 yıl, KS ve DS yok
  | life
  | aggravatedLife
  deriving DecidableEq, Repr

/-- 5275 m. 107, m. 108, 3713 m. 17, Geçici m. 6 ve Geçici m. 10/6 kapsam ayrımlarını
    yansıtan suç sınıfları (m. 104/2-3 ayrı, deprem taksirli ve kasten öldürme ayrı). -/
inductive OffenseClass where
  | general                        -- Genel suçlar (7242 sonrası 1/2)
  | familyInjuryM86                -- Üstsoy/altsoy/eş/kardeş/savunmasız kasten yaralama m. 86/3 (1/2; Geçici 6/1 hariç)
  | familyAggravatedInjuryM87      -- Üstsoy/altsoy/eş/kardeş/savunmasız neticesi sebebiyle ağırlaşmış yaralama m. 87 (m. 87/2-d dışı: 1/2; Geçici 6/1 hariç)
  | injuryM87_2d                   -- Neticesi sebebiyle ağırlaşmış yaralama m. 87/2-(d) (2/3; Geçici 6/1 hariç)
  | tortureTorment                 -- İşkence (m. 94-95) ve eziyet (m. 96) (2/3; Geçici 6/1 hariç)
  | homicideSimple                 -- Kasten öldürme m. 81, 83 veya 82/(d,e,f) dışı (2/3; Geçici 6 hariç, Geçici 10/6 dahil)
  | homicideQualifiedDEF           -- Nitelikli kasten öldürme m. 82/1-(d),(e),(f) (2/3; Geçici 6 ve 10/6 hariç)
  | earthquakeNegligentHomicide    -- Deprem nedeniyle yapı yıkılması, çökmesi veya hasar alması sonucu taksirle öldürme m. 85 (1/2; Geçici 6/1 dahil, Geçici 10/6 hariç)
  | earthquakeIntentionalHomicide  -- Deprem nedeniyle yapı yıkılması, çökmesi veya hasar alması sonucu kasten öldürme m. 81-83 (2/3; Geçici 6, Geçici 10/6 ve 7593/7 hariç)
  | sexualM102_1                   -- Basit cinsel saldırı m. 102/1 (2/3; Geçici 6, Geçici 10/6 ve 7593/7 hariç)
  | sexualHarassmentM105           -- Cinsel taciz m. 105 / m. 104/1 (2/3; Geçici 6 hariç, Geçici 10/6 dahil)
  | sexualAssaultAbuseM102_2_103   -- Nitelikli cinsel saldırı m. 102/2 ve çocuk istismarı m. 103 (Yetişkin 3/4, 28.06.2014 öncesi ve çocuk 2/3; 7593/7 hariç)
  | sexualMinorM104_2_3            -- Reşit olmayanla cinsel ilişki m. 104/2-3 (Yetişkin 3/4, 28.06.2014 öncesi ve çocuk 2/3; 7593/7 m. 107/5 istisnasına DAHİL DEĞİL)
  | privacyM132_138                -- Özel hayata karşı suçlar m. 132-138 (2/3; Geçici 6 hariç, Geçici 10/6 dahil)
  | drugTraffickingM188            -- Uyuşturucu imal ve ticareti m. 188 (Yetişkin 3/4, 28.06.2014 öncesi ve çocuk 2/3; Geçici 6/1 ve 7593/7 hariç, Geçici 10/6 dahil)
  | stateSecretsM326_339           -- Devlet sırları ve casusluk m. 326-339 (2/3; Geçici 6 ve 10/6 hariç)
  | stateSecurityCh456             -- Devlet güvenliği, Anayasal düzen, Milli savunma 4-6. Bölümler (örgütlü ağ. müebbet KS yok m. 107/16; Geçici 6 ve 10/6 hariç)
  | organizedCrimeM220             -- Suç işlemek amacıyla örgüt kurma/yönetme m. 220 (2/3; m. 107/4 yetişkin; 7593/7 ve Geçici 10/6 hariç)
  | terrorism3713                  -- 3713 sayılı TMK kapsamı (Yetişkin 3/4, çocuk 2/3; m. 17/2-4 yasakları; Geçici 6 ve 10/6 hariç)
  | mit2937                        -- 2937 sayılı MİT Kanunu kapsamı (2/3)
  deriving DecidableEq, Repr

/-- Tekerrür durumu (5275 m. 108 ve 4/6/2025-7550/14 md.). -/
inductive RecidivismKind where
  | none
  | first (priorSentenceDays : Nat) -- 1. tekerrür: m. 108/1(d) ve m. 108/2 önceki en ağır ceza tavanı (süreli hapis)
  | second                          -- 2. tekerrür: 7550/14 öncesi KS yasak, 7550/14 sonrası süreli hapiste 3/4 tavansız
  deriving DecidableEq, Repr

/-- Geçici m. 10/6 kurum yolu (iki ayrı yasal yol). -/
inductive Gecici10Path where
  | none                                      -- Geçici m. 10/6 uygulanmaz (varsayılan)
  | closedToOpen (within3YearsOfOpen : Bool)  -- Kapalı kurumda: toplam <10y -> 1 ay, >=10y -> 3 ay kapalı + olağan açığa ayrılmaya <=3 yıl + 3 ay açık
  | alreadyInOpen                             -- Açık kurumda bulunan: kapalı şartı yok, en az 3 ay (90 gün) açık kurum şartı
  deriving DecidableEq, Repr

/-- Ağır hastalık, engellilik veya kocama nedeniyle hayatını yalnız idame ettirememe
    hali ve kanunda öngörülen belgeleme yolu (`m. 105/A f.3(b)` vs `Geçici m. 6/2(b)`).
    Her iki hükümde de hastane sağlık kurulu raporu için hastanenin Adalet Bakanlığınca
    belirlenen tam teşekküllü hastanelerden olması aranır. -/
inductive MedicalInabilityStatus where
  | none               -- Hayatını yalnız idame ettirememe hali/raporu yok
  | hospitalBoardOnly  -- Hayatını yalnız idame ettirememe: Adalet Bakanlığınca belirlenen tam teşekküllü hastane sağlık kurulu raporu (ATK onayı yok -> yalnız Geçici m. 6/2-b >=65 yaş)
  | atkApproved        -- Hayatını yalnız idame ettirememe: ATK raporu veya Adalet Bakanlığınca belirlenen tam teşekküllü hastane kurulunun ATK onaylı raporu (m. 105/A f.3-b 3 yıl + Geçici m. 6/2-b >=65 yaş sınırsız)
  deriving DecidableEq, Repr

/-- Süreli hapis koşullu salıverilme oranlarına ilişkin 5275 tarihsel yasa sürümleri (TCK m. 7/2-3). -/
inductive InfazLawVersion where
  | v2014_pre6545 -- 28.06.2014 öncesi: genel 2/3, yetişkin örgüt 3/4 (çocuk 6008/9 gereği 2/3), m. 108/9 yok (2/3), 1. tekerrür 3/4, 2. tekerrür yasak
  | v2014_6545    -- 28.06.2014–16.08.2016: genel 2/3, yetişkin örgüt 3/4, m. 108/9 (yetişkin 3/4), 1. tekerrür 3/4, 2. tekerrür yasak
  | v2016_671     -- 17.08.2016–14.04.2020 (KHK-671/32 & 6757/28): <=01.07.2016 istisna dışı genel suçlar 1/2 (örgüt hariç), diğerleri 2/3 veya 3/4, 2. tekerrür yasak
  | v2020_7242    -- 15.04.2020–03.06.2025: genel 1/2 (7242/48), yetişkin & çocuk örgüt 2/3 (m. 107/4 & m. 107/2 son cümle), 1. tekerrür 2/3, 2. tekerrür yasak
  | v2025_7550    -- 04.06.2025 ve sonrası: 7242 oranları + 2. tekerrürde süreli hapis 3/4 (7550/14)
  deriving DecidableEq, Repr

/-- Kesirli oran temsili. -/
structure Ratio where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

def ratioHalf : Ratio := ⟨1, 2⟩
def ratioTwoThirds : Ratio := ⟨2, 3⟩
def ratioThreeQuarters : Ratio := ⟨3, 4⟩
def ratioFull : Ratio := ⟨1, 1⟩

def maxRatio (r1 r2 : Ratio) : Ratio :=
  if r1.num * r2.den ≥ r2.num * r1.den then r1 else r2

def applyRatio (days : Nat) (r : Ratio) : Nat :=
  if r.den == 0 then days else (days * r.num) / r.den

def ceilDiv (n d : Nat) : Nat :=
  if d == 0 then n else (n + d - 1) / d

/-- Geçici m. 6/1 (30.03.2020 ve öncesi 3 yıllık DS) uygunluk listesi. -/
def isGecici6_1Eligible (c : OffenseClass) : Bool :=
  match c with
  | .general => true
  | .earthquakeNegligentHomicide => true
  | .organizedCrimeM220 => true
  | .mit2937 => true
  | _ => false

/-- Geçici m. 6/2 (30.03.2020 ve öncesi özel gruplar: 4 yıl / 65+ sınırsız DS) uygunluk listesi. -/
def isGecici6_2Eligible (c : OffenseClass) : Bool :=
  match c with
  | .homicideSimple => false
  | .homicideQualifiedDEF => false
  | .earthquakeIntentionalHomicide => false
  | .sexualM102_1 => false
  | .sexualHarassmentM105 => false
  | .sexualAssaultAbuseM102_2_103 => false
  | .sexualMinorM104_2_3 => false
  | .privacyM132_138 => false
  | .stateSecretsM326_339 => false
  | .stateSecurityCh456 => false
  | .terrorism3713 => false
  | _ => true

/-- Geçici m. 10/6 (31.07.2023 ve öncesi 3 yıl erken açık/DS) uygunluk listesi. -/
def isGecici10_6Eligible (c : OffenseClass) (inOrganization : Bool) : Bool :=
  if inOrganization then false
  else
    match c with
    | .homicideQualifiedDEF => false
    | .earthquakeNegligentHomicide => false
    | .earthquakeIntentionalHomicide => false
    | .sexualM102_1 => false
    | .sexualAssaultAbuseM102_2_103 => false
    | .sexualMinorM104_2_3 => false
    | .stateSecretsM326_339 => false
    | .stateSecurityCh456 => false
    | .organizedCrimeM220 => false
    | .terrorism3713 => false
    | _ => true

/-- 5275 m. 107/5 (Değişik: 8/8/2026-7593/7 md., RG 18/8/2026) çocuk 1 gün = 2 gün
    hesabından hariç tutulan suçlar: YALNIZ TCK 81-83, 102-103, 188 ve 220.
    TCK m. 104/2-3 bu listede yer almaz. -/
def isExcludedFromLaw7593ChildCredit (c : OffenseClass) : Bool :=
  match c with
  | .homicideSimple => true
  | .homicideQualifiedDEF => true
  | .earthquakeIntentionalHomicide => true
  | .sexualM102_1 => true
  | .sexualAssaultAbuseM102_2_103 => true
  | .drugTraffickingM188 => true
  | .organizedCrimeM220 => true
  | _ => false

/-- Çocuklarda tekerrür uygulanmaz (`TCK m. 58/5`). -/
def effectiveRecidivism (isChildAtOffense : Bool) (r : RecidivismKind) : RecidivismKind :=
  if isChildAtOffense then .none else r

/-- KHK-671/32 (6757/28, RG 17.08.2016) Geçici m. 6 (01.07.2016 ve öncesi suçlar) uygunluk listesi.
    6757/28 hariç listesi: m. 81-82, aile içi/savunmasız yaralama (m. 86/3 ve aile içi m. 87),
    m. 102-105, m. 132-138, m. 188, 4-7. Bölümler ve 3713 TMK.
    İşkence (m. 94-95), eziyet (m. 96), aile dışı m. 87/2-d ve örgüt (m. 220 / örgüt faaliyeti)
    KHK-671/32 hariç listesinde yer almaz (bu üçü 7242/52 ile sonradan çıkarıldı). -/
def isKhk671Eligible (c : OffenseClass) : Bool :=
  match c with
  | .general => true
  | .injuryM87_2d => true
  | .tortureTorment => true
  | .earthquakeNegligentHomicide => true
  | .organizedCrimeM220 => true
  | .mit2937 => true
  | _ => false

/-- Verilen tarihte yürürlükte olan 5275 süreli hapis yasa sürümü. -/
def lawVersionAtDate (d : SimpleDate) : InfazLawVersion :=
  let e := toEpochDay d
  if e < toEpochDay date6545Effective then .v2014_pre6545
  else if e < toEpochDay dateKhk671Effective then .v2014_6545
  else if e < toEpochDay dateLaw7242Effective then .v2016_671
  else if e < toEpochDay dateLaw7550Effective then .v2020_7242
  else .v2025_7550

/-- Suç tarihi ile değerlendirme tarihi arasındaki uygulanabilir tüm 5275 yasa sürümleri (`TCK m. 7/2-3`).
    Not: `v2016_671` (KHK-671/32) yalnızca 01.07.2016 ve öncesi suçlar için uygulanabilir. -/
def applicableLawVersions (offenseDate evalDate : SimpleDate) : List InfazLawVersion :=
  let offE := toEpochDay offenseDate
  let evalE := Nat.max offE (toEpochDay evalDate)
  let startV :=
    if offE < toEpochDay date6545Effective then .v2014_pre6545
    else if offE < toEpochDay dateLaw7242Effective then .v2014_6545
    else if offE < toEpochDay dateLaw7550Effective then .v2020_7242
    else .v2025_7550
  let l0 := [startV]
  let l1 := if offE < toEpochDay date6545Effective && toEpochDay date6545Effective ≤ evalE then l0 ++ [.v2014_6545] else l0
  let l2 := if offE ≤ toEpochDay dateKhk671Cutoff && toEpochDay dateKhk671Effective ≤ evalE then l1 ++ [.v2016_671] else l1
  let l3 := if offE < toEpochDay dateLaw7242Effective && toEpochDay dateLaw7242Effective ≤ evalE then l2 ++ [.v2020_7242] else l2
  if offE < toEpochDay dateLaw7550Effective && toEpochDay dateLaw7550Effective ≤ evalE then l3 ++ [.v2025_7550] else l3

/-- Verilen yasa sürümünde tekerrürsüz temel süreli hapis koşullu salıverilme oranı.
    - 7242 öncesi (`v2014_pre6545`, `v2014_6545`, `v2016_671`): yetişkin örgüt faaliyeti `m. 107/4` gereği `3/4`;
      çocuklar `6008/9` gereği `m. 107/4` dışındadır (`2/3`).
    - 7242 sonrası (`v2020_7242`, `v2025_7550`): yetişkin örgüt faaliyeti `m. 107/4` gereği `2/3`;
      çocuk örgüt faaliyeti `m. 107/2` son cümlesi (`7242/48`) gereği açıkça `2/3` olarak uygulanır. -/
def baseRatioUnderVersion
    (ver : InfazLawVersion)
    (c : OffenseClass)
    (isChildAtOffense : Bool)
    (inOrganization : Bool) : Ratio :=
  let isOrgScope := inOrganization || c == .organizedCrimeM220
  let offenseRatio : Ratio :=
    match ver with
    | .v2014_pre6545 =>
      match c with
      | .terrorism3713 => if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
      | _ => ratioTwoThirds -- 7242 öncesi genel m. 107/2 oranı 2/3; 6545 öncesi m. 108/9 yoktu
    | .v2014_6545 =>
      match c with
      | .sexualAssaultAbuseM102_2_103 | .sexualMinorM104_2_3 | .drugTraffickingM188 =>
        if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters -- 6545/82 m. 108/9
      | .terrorism3713 => if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
      | _ => ratioTwoThirds
    | .v2016_671 =>
      -- KHK-671/32 (6757/28): 01.07.2016 ve öncesi istisna dışı suçlarda m. 107/2 oranı 1/2
      -- (Yetişkin örgüt faaliyeti aşağıda m. 107/4 gereği 3/4 kalır; çocuk 6008/9 gereği 1/2 olur.)
      if isKhk671Eligible c then ratioHalf
      else match c with
      | .sexualAssaultAbuseM102_2_103 | .sexualMinorM104_2_3 | .drugTraffickingM188 =>
        if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
      | .terrorism3713 => if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
      | _ => ratioTwoThirds
    | .v2020_7242 | .v2025_7550 =>
      match c with
      | .general | .familyInjuryM86 | .familyAggravatedInjuryM87 | .earthquakeNegligentHomicide => ratioHalf
      | .injuryM87_2d | .tortureTorment | .homicideSimple | .homicideQualifiedDEF
      | .earthquakeIntentionalHomicide | .sexualM102_1 | .sexualHarassmentM105 | .privacyM132_138
      | .stateSecretsM326_339 | .mit2937 | .organizedCrimeM220 => ratioTwoThirds
      | .stateSecurityCh456 => if inOrganization then ratioTwoThirds else ratioHalf
      | .sexualAssaultAbuseM102_2_103 | .sexualMinorM104_2_3 | .drugTraffickingM188 =>
        if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
      | .terrorism3713 => if isChildAtOffense then ratioTwoThirds else ratioThreeQuarters
  if isOrgScope then
    match ver with
    | .v2014_pre6545 | .v2014_6545 | .v2016_671 =>
      if isChildAtOffense then offenseRatio -- 6008/9: m. 107/4 çocuklara uygulanmaz
      else maxRatio offenseRatio ratioThreeQuarters -- 7242 öncesi m. 107/4 yetişkin 3/4
    | .v2020_7242 | .v2025_7550 =>
      -- Yetişkin için m. 107/4 (2/3), çocuk için 7242/48 ile m. 107/2 son cümle (2/3)
      maxRatio offenseRatio ratioTwoThirds
  else offenseRatio

/-- Sabit bir suç için verilen yasa sürümündeki süreli hapis koşullu salıverilme günü. -/
def determinateCrUnderVersion
    (ver : InfazLawVersion)
    (days : Nat)
    (c : OffenseClass)
    (isChild inOrg : Bool)
    (recid : RecidivismKind) : Option Nat :=
  let effRecid := effectiveRecidivism isChild recid
  let baseR := baseRatioUnderVersion ver c isChild inOrg
  let baseCr := applyRatio days baseR
  match effRecid with
  | .none => some baseCr
  | .first priorDays =>
    let recidRatio := match ver with
      | .v2014_pre6545 | .v2014_6545 | .v2016_671 => ratioThreeQuarters -- 7242 öncesi m. 108/1(c)
      | .v2020_7242 | .v2025_7550                 => ratioTwoThirds     -- 7242/49 sonrası m. 108/1(d)
    let r1 := maxRatio baseR recidRatio
    some (Nat.min (applyRatio days r1) (baseCr + priorDays))
  | .second =>
    match ver with
    | .v2014_pre6545 | .v2014_6545 | .v2016_671 | .v2020_7242 => none -- 7550/14 öncesi 2. tekerrürde KS yasaktı
    | .v2025_7550 =>
      let r2 := maxRatio baseR ratioThreeQuarters
      some (applyRatio days r2)

/-- İki `Option Nat` sonucundan failin lehine olanı seçer (`some a` her zaman `none` yasaktan lehedir). -/
def favorableOptionCr : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

/-- Verilen yasa sürümleri arasından failin lehine olan en düşük süreli hapis KS gününü seçer (`TCK m. 7/2-3`). -/
def selectFavorableAcrossVersions
    (versions : List InfazLawVersion)
    (days : Nat) (c : OffenseClass) (isChild inOrg : Bool) (recid : RecidivismKind) : Option Nat :=
  versions.foldl (fun acc v => favorableOptionCr acc (determinateCrUnderVersion v days c isChild inOrg recid)) none

/-- Koşullu salıverilmenin yasak olduğu haller (`5275 m. 107/16` ve `3713 m. 17/2-4`).
    3713 Geçici m. 7: m. 17 yalnız Kanunun yürürlüğünden sonra işlenen suçlara uygulanır.
    Daha eski fiillerde 3713 Geçici m. 1 (08.04.1991'e kadar işlenen suçlar) ayrıca modellenmez. -/
def isConditionalReleaseBarred
    (s : SentenceKind)
    (c : OffenseClass)
    (inOrganization : Bool)
    (terrorDisqualified : Bool)
    (commutedFromDeathPenalty : Bool)
    (offenseDate : SimpleDate := dateDefaultEvaluation) : Bool :=
  let m17Applies := c == .terrorism3713 && decide (toEpochDay date3713Effective ≤ toEpochDay offenseDate)
  if m17Applies && terrorDisqualified then true -- 3713 m. 17/2-3
  else
    match s with
    | .aggravatedLife =>
      match c with
      | .terrorism3713 => m17Applies            -- 3713 m. 17/4
      | .stateSecurityCh456 => inOrganization   -- 5275 m. 107/16
      | _ => false
    | .life =>
      m17Applies && commutedFromDeathPenalty    -- 3713 m. 17/4
    | _ => false

/-- Tek ceza için koşullu salıverilme süresi (kurumda sayılan kredi günü).
    - `determinate`: `applicableLawVersions offenseDate evalDate` üzerinden `TCK m. 7/2-3`
      lehe kanun karşılaştırmasını doğrudan çalıştırır.
    - `life` / `aggravatedLife`: 6545/82 ile 28.06.2014'te eklenen `m. 108/8` (çocuk mağdur)
      ve `m. 108/9` ağırlaştırmaları 28.06.2014 öncesi fiillere geriye yürütülmez.
    - `convertedFine`: `m. 106/4` (çocukta 0), `m. 106/7` (tek hüküm max 3 yıl), `m. 106/9` (KS yok). -/
def singleConditionalReleaseDays
    (s : SentenceKind)
    (c : OffenseClass)
    (offenseDate : SimpleDate)
    (isChildAtOffense : Bool)
    (inOrganization : Bool)
    (recid : RecidivismKind)
    (victimIsChild : Bool := false)
    (terrorDisqualified : Bool := false)
    (commutedFromDeathPenalty : Bool := false)
    (evalDate : SimpleDate := dateDefaultEvaluation) : Option Nat :=
  if isConditionalReleaseBarred s c inOrganization terrorDisqualified commutedFromDeathPenalty offenseDate then none
  else
    let effRecid := effectiveRecidivism isChildAtOffense recid
    let orgAdult := !isChildAtOffense && (inOrganization || c == .organizedCrimeM220 || c == .terrorism3713)
    let post6545 := toEpochDay offenseDate ≥ toEpochDay date6545Effective
    let isM108_9Offense :=
      c == .sexualAssaultAbuseM102_2_103 || c == .sexualMinorM104_2_3 || c == .drugTraffickingM188
    match s with
    | .convertedFine days =>
      if isChildAtOffense then some 0
      else some (Nat.min days (3 * daysPerYear))
    | .aggravatedLife =>
      if effRecid == .second && toEpochDay evalDate < toEpochDay dateLaw7550Effective then
        none -- 7550/14 öncesi eski m. 108/3: 2. tekerrürde ağırlaştırılmış müebbette de KS yasaktı
      else
        let yrs :=
          if victimIsChild && post6545 then 39                -- m. 108/8 (6545/82, 28.06.2014 sonrası)
          else match effRecid with
          | .first _ | .second => 39                          -- m. 108/1(a) ve m. 108/3 (7550/14 sonrası)
          | .none =>
            if post6545 && isM108_9Offense then
              if isChildAtOffense then 30 else 39             -- m. 108/9-10 (6545/82, 28.06.2014 sonrası)
            else if orgAdult then 36                          -- m. 107/4
            else 30                                           -- m. 107/2
        some (yrs * daysPerYear)
    | .life =>
      if effRecid == .second && toEpochDay evalDate < toEpochDay dateLaw7550Effective then
        none -- 7550/14 öncesi eski m. 108/3: 2. tekerrürde müebbette de KS yasaktı
      else
        let yrs :=
          if victimIsChild && post6545 then 33                -- m. 108/8 (6545/82, 28.06.2014 sonrası)
          else match effRecid with
          | .first _ | .second => 33                          -- m. 108/1(b) ve m. 108/3 (7550/14 sonrası)
          | .none =>
            if post6545 && isM108_9Offense then
              if isChildAtOffense then 24 else 33             -- m. 108/9-10 (6545/82, 28.06.2014 sonrası)
            else if orgAdult then 30                          -- m. 107/4
            else 24                                           -- m. 107/2
        some (yrs * daysPerYear)
    | .determinate days =>
      selectFavorableAcrossVersions (applicableLawVersions offenseDate evalDate) days c isChildAtOffense inOrganization recid

/-- Çocuk hükümlü için kurum içi çarpanlar (`Geçici m. 6/4` vs `m. 107/5` + `7593/7`).
    Bu çarpanlar YALNIZ kurumda fiilen geçirilen günlere uygulanır ve yürürlük tarihine bağlıdır. -/
def childCreditMultipliers
    (c : OffenseClass)
    (offenseDate : SimpleDate)
    (evalDate : SimpleDate := dateDefaultEvaluation) : Nat × Nat :=
  let gec6InForce := toEpochDay evalDate ≥ toEpochDay dateLaw7242Effective
  let law7593InForce := toEpochDay evalDate ≥ toEpochDay dateLaw7593Effective
  if gec6InForce && toEpochDay offenseDate ≤ toEpochDay dateGecici6Cutoff then
    (3, 2)
  else if !law7593InForce || toEpochDay offenseDate < toEpochDay dateLaw7593Effective then
    (2, 1)
  else
    if isExcludedFromLaw7593ChildCredit c then (1, 1)
    else (2, 1)

/-- Verilen fiziki kurum gününün (`physDays`) çocuk çarpanlarıyla ürettiği toplam kredi günü. -/
def institutionalCreditForPhysicalDays (physDays cap15 cap18 m15 m18 : Nat) : Nat :=
  let mult15 := Nat.max 1 m15
  let mult18 := Nat.max 1 m18
  let d15 := Nat.min physDays cap15
  let rem1 := physDays - d15
  let d18 := Nat.min rem1 cap18
  let dAdult := rem1 - d18
  d15 * mult15 + d18 * mult18 + dAdult

/-- Verilen kurum içi kredi hedefine (`neededCredit`) ulaşmak için kurumda fiilen
    geçirilmesi gereken en az takvim günü. -/
def physicalDaysForCredit (neededCredit cap15 cap18 m15 m18 : Nat) : Nat :=
  let mult15 := Nat.max 1 m15
  let mult18 := Nat.max 1 m18
  let maxCred15 := cap15 * mult15
  if neededCredit ≤ maxCred15 then
    ceilDiv neededCredit mult15
  else
    let rem1 := neededCredit - maxCred15
    let maxCred18 := cap18 * mult18
    if rem1 ≤ maxCred18 then
      cap15 + ceilDiv rem1 mult18
    else
      cap15 + cap18 + (rem1 - maxCred18)

/-- Kurum içi çocuk çarpanı ile dışarıda 1:1 işleyen denetimli serbestliği birleştiren
    bölüşüm fonksiyonu. -/
def solveInstitutionalAndDs
    (crCredit dsCap minFloor cap15 cap18 m15 m18 : Nat) : Nat × Nat :=
  let allInPrisonPhys := physicalDaysForCredit crCredit cap15 cap18 m15 m18
  let neededInstCredit := crCredit - Nat.min crCredit dsCap
  let rawPhys := physicalDaysForCredit neededInstCredit cap15 cap18 m15 m18
  let boundedFloor := Nat.min allInPrisonPhys minFloor
  let netPrison := Nat.min allInPrisonPhys (Nat.max rawPhys boundedFloor)
  let earnedCredit := institutionalCreditForPhysicalDays netPrison cap15 cap18 m15 m18
  let appliedDs := crCredit - Nat.min crCredit earnedCredit
  (netPrison, appliedDs)

/-- Tek hüküm infaz hesabı girdisi. -/
structure ExecutionInput where
  sentence : SentenceKind
  offense : OffenseClass
  offenseDate : SimpleDate
  evaluationDate : SimpleDate := dateDefaultEvaluation
  isChildAtOffense : Bool := false
  inOrganization : Bool := false
  recidivism : RecidivismKind := .none
  victimIsChild : Bool := false
  terrorDisqualified : Bool := false
  commutedFromDeathPenalty : Bool := false
  convictAge : Nat := 30
  isWomanWithChild0to6 : Bool := false
  medicalInability : MedicalInabilityStatus := .none
  daysCapUnder15 : Nat := 0
  daysCap15To18 : Nat := 0
  gecici10Path : Gecici10Path := .none
  deriving DecidableEq, Repr

/-- Tek hüküm infaz hesabı çıktısı. -/
structure ExecutionResult where
  conditionalReleaseBarred : Bool
  isConvertedFine : Bool
  childConvertedFineDisallowed : Bool
  conditionalReleaseCreditDays : Nat
  allInPrisonPhysicalDays : Nat
  baseDsWindowDays : Nat
  gecici10BonusDays : Nat
  minInstitutionalFloorDays : Nat
  appliedDsDays : Nat
  netPrisonDays : Nat
  earnedInstitutionalCreditDays : Nat
  effectiveRecidivism : RecidivismKind
  law7550FloorApplied : Bool
  gecici6Applied : Bool
  gecici10Applied : Bool
  communityWorkPrecedesImprisonment : Bool := false
  deriving DecidableEq, Repr

/-- 5275 sayılı Kanun seçili hükümler tek-hüküm infaz hesaplayıcısı.
    Adli para cezasından çevrilen hapiste (m. 106/3) Cumhuriyet savcısı önce kamuya yararlı işte
    çalışmaya karar verir; `netPrisonDays` yalnız bu yükümlülüğe uyulmaması halinde cezaevinde
    geçecek üst sayıdır (`communityWorkPrecedesImprisonment`). -/
def computeExecution (inp : ExecutionInput) : ExecutionResult :=
  let effRecid := effectiveRecidivism inp.isChildAtOffense inp.recidivism
  match inp.sentence with
  | .convertedFine days =>
    if inp.isChildAtOffense then
      { conditionalReleaseBarred := false
        isConvertedFine := true
        childConvertedFineDisallowed := true
        conditionalReleaseCreditDays := 0
        allInPrisonPhysicalDays := 0
        baseDsWindowDays := 0
        gecici10BonusDays := 0
        minInstitutionalFloorDays := 0
        appliedDsDays := 0
        netPrisonDays := 0
        earnedInstitutionalCreditDays := 0
        effectiveRecidivism := .none
        law7550FloorApplied := false
        gecici6Applied := false
        gecici10Applied := false }
    else
      let capped := Nat.min days (3 * daysPerYear)
      { conditionalReleaseBarred := false
        isConvertedFine := true
        childConvertedFineDisallowed := false
        conditionalReleaseCreditDays := capped
        allInPrisonPhysicalDays := capped
        baseDsWindowDays := 0
        gecici10BonusDays := 0
        minInstitutionalFloorDays := capped
        appliedDsDays := 0
        netPrisonDays := capped
        earnedInstitutionalCreditDays := capped
        effectiveRecidivism := effRecid
        law7550FloorApplied := false
        gecici6Applied := false
        gecici10Applied := false
        communityWorkPrecedesImprisonment := true }
  | _ =>
    match singleConditionalReleaseDays inp.sentence inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none =>
      { conditionalReleaseBarred := true
        isConvertedFine := false
        childConvertedFineDisallowed := false
        conditionalReleaseCreditDays := 0
        allInPrisonPhysicalDays := 0
        baseDsWindowDays := 0
        gecici10BonusDays := 0
        minInstitutionalFloorDays := 0
        appliedDsDays := 0
        netPrisonDays := 0
        earnedInstitutionalCreditDays := 0
        effectiveRecidivism := effRecid
        law7550FloorApplied := false
        gecici6Applied := false
        gecici10Applied := false }
    | some crCredit =>
      let (m15, m18) :=
        if inp.isChildAtOffense then childCreditMultipliers inp.offense inp.offenseDate inp.evaluationDate
        else (1, 1)
      let allInPrisonPhys := physicalDaysForCredit crCredit inp.daysCapUnder15 inp.daysCap15To18 m15 m18
      let evalE := toEpochDay inp.evaluationDate
      let offE := toEpochDay inp.offenseDate
      let gec6InForce := evalE ≥ toEpochDay dateLaw7242Effective
      let khk671InForce := evalE ≥ toEpochDay dateKhk671Effective
      let gec10InForce := evalE ≥ toEpochDay dateLaw7456Effective
      let law7550InForce := evalE ≥ toEpochDay dateLaw7550Effective

      let preGecici6 := gec6InForce && offE ≤ toEpochDay dateGecici6Cutoff
      let preKhk671 := !gec6InForce && khk671InForce && offE ≤ toEpochDay dateKhk671Cutoff
      let preGecici10 := gec10InForce && offE ≤ toEpochDay dateGecici10Cutoff
      let postLaw7550 := law7550InForce && offE ≥ toEpochDay dateLaw7550Effective

      -- 1. Temel DS penceresi (m. 105/A f.1 & f.3 ile yürürlükteki KHK-671 / Geçici m. 6/1-2)
      let g6_1 := preGecici6 && isGecici6_1Eligible inp.offense
      let g6_2 := preGecici6 && isGecici6_2Eligible inp.offense
      let khk671_ds := preKhk671 && isKhk671Eligible inp.offense
      let stdDs :=
        if g6_1 then 3 * daysPerYear
        else if khk671_ds then 2 * daysPerYear
        else 1 * daysPerYear
      let womanDs :=
        if !inp.isWomanWithChild0to6 then 0
        else if g6_2 then 4 * daysPerYear else 2 * daysPerYear
      let age70Ds :=
        if inp.convictAge ≥ 70 && g6_2 then 4 * daysPerYear else 0
      let illnessDs :=
        match inp.medicalInability with
        | .none => 0
        | .hospitalBoardOnly =>
          -- Geçici m. 6/2(b): hayatını yalnız idame ettiremeyen 65+ yaş, hastane sağlık kurulu raporu yeterli;
          -- m. 105/A f.3(b) ise ATK raporu veya ATK onayı aradığından 3 yıllık olağan pencere açılmaz.
          if inp.convictAge ≥ 65 && g6_2 then crCredit else 0
        | .atkApproved =>
          -- ATK raporu / onaylı hastane raporu: >=65 + Geçici 6/2 uygunsa sınırsız, değilse m. 105/A f.3(b) 3 yıl.
          if inp.convictAge ≥ 65 && g6_2 then crCredit else 3 * daysPerYear
      let baseDs := Nat.max stdDs (Nat.max womanDs (Nat.max age70Ds illnessDs))
      let gec6Illness := inp.medicalInability != .none && inp.convictAge ≥ 65
      let gec6Used :=
        (g6_1 && baseDs == 3 * daysPerYear) ||
        (g6_2 && (inp.isWomanWithChild0to6 || inp.convictAge ≥ 70 || gec6Illness))

      -- 2. Geçici m. 10/6 (+3 yıl erken DS): iki ayrı kurum yolu
      let gec10StatuteEligible := preGecici10 && isGecici10_6Eligible inp.offense inp.inOrganization
      let totalImposedDays :=
        match inp.sentence with
        | .determinate d => d
        | .convertedFine d => d
        | .life | .aggravatedLife => 10 * daysPerYear
      let (gec10Active, gec10MinStay) : Bool × Nat :=
        if !gec10StatuteEligible then (false, 0)
        else match inp.gecici10Path with
        | .none => (false, 0)
        | .alreadyInOpen => (true, 3 * daysPerMonth)
        | .closedToOpen within3Y =>
          if within3Y then
            let closedMin := if totalImposedDays < 10 * daysPerYear then 1 * daysPerMonth else 3 * daysPerMonth
            (true, closedMin + 3 * daysPerMonth)
          else (false, 0)
      let gec10Bonus := if gec10Active then 3 * daysPerYear else 0

      -- 3. 7550/13 (m. 105/A f.1) ve Geçici m. 11
      let law7550Applies := postLaw7550 && (baseDs > 0)
      let law7550Min :=
        if law7550Applies then Nat.min allInPrisonPhys (Nat.max 5 (ceilDiv allInPrisonPhys 10))
        else 0

      -- 4. Kurum içi kredi + dışarıda 1:1 DS bölüşümü
      let (netNo10, dsNo10) :=
        solveInstitutionalAndDs crCredit baseDs law7550Min inp.daysCapUnder15 inp.daysCap15To18 m15 m18
      let (netWith10, dsWith10) :=
        solveInstitutionalAndDs crCredit (baseDs + gec10Bonus) gec10MinStay inp.daysCapUnder15 inp.daysCap15To18 m15 m18
      let (netPrison, appliedDs, usedGec10, usedFloor) : Nat × Nat × Bool × Nat :=
        if gec10Active && netWith10 < netNo10 then
          (netWith10, dsWith10, true, Nat.min allInPrisonPhys gec10MinStay)
        else
          (netNo10, dsNo10, false, law7550Min)
      let earnedCred :=
        institutionalCreditForPhysicalDays netPrison inp.daysCapUnder15 inp.daysCap15To18 m15 m18
      { conditionalReleaseBarred := false
        isConvertedFine := false
        childConvertedFineDisallowed := false
        conditionalReleaseCreditDays := crCredit
        allInPrisonPhysicalDays := allInPrisonPhys
        baseDsWindowDays := baseDs
        gecici10BonusDays := if usedGec10 then gec10Bonus else 0
        minInstitutionalFloorDays := usedFloor
        appliedDsDays := appliedDs
        netPrisonDays := netPrison
        earnedInstitutionalCreditDays := earnedCred
        effectiveRecidivism := effRecid
        law7550FloorApplied := law7550Applies && !usedGec10
        gecici6Applied := gec6Used
        gecici10Applied := usedGec10 }

/-! ### İçtima (5275 m. 99 + m. 106/7-9 + m. 107/3-4 + m. 108/1(c)) -/

structure AggregatedSentence where
  sentence : SentenceKind
  offense : OffenseClass
  offenseDate : SimpleDate
  evaluationDate : SimpleDate := dateDefaultEvaluation
  isChildAtOffense : Bool := false
  inOrganization : Bool := false
  recidivism : RecidivismKind := .none
  victimIsChild : Bool := false
  terrorDisqualified : Bool := false
  commutedFromDeathPenalty : Bool := false
  deriving DecidableEq, Repr

inductive IctimaOutcome where
  | barred
  | unsupportedMixedRegime
  | computed (rawCrSumDays ceilingDays effectiveCrDays convertedFineDays : Nat)
  deriving DecidableEq, Repr

def isRegularSentence (x : AggregatedSentence) : Bool :=
  match x.sentence with
  | .convertedFine _ => false
  | _ => true

/-- Hapis (çevrilmiş adli para hariç) tekil KS günlerini toplar; KS yasağı varsa `none`. -/
def sumRegularCr : List AggregatedSentence → Option Nat
  | [] => some 0
  | x :: xs =>
    match x.sentence with
    | .convertedFine _ => sumRegularCr xs
    | _ =>
      match singleConditionalReleaseDays x.sentence x.offense x.offenseDate
              x.isChildAtOffense x.inOrganization x.recidivism
              x.victimIsChild x.terrorDisqualified x.commutedFromDeathPenalty x.evaluationDate,
            sumRegularCr xs with
      | some a, some b => some (a + b)
      | _, _ => none

/-- Adli para cezasından çevrilen hapis günlerini toplar:
    - Çocukta 0 (`m. 106/4`)
    - Her tekil hüküm önce 3 yıl (`1.095` gün) tavanına kesilir (`m. 106/7` cümle 1)
    - Birden fazla hükümde toplam ayrıca 5 yıl (`1.825` gün) tavanına kesilir (`m. 106/7` cümle 2). -/
def sumConvertedFineDays (items : List AggregatedSentence) : Nat :=
  let cappedSum := items.foldl (fun acc x =>
    match x.sentence with
    | .convertedFine d => if x.isChildAtOffense then acc else acc + Nat.min d (3 * daysPerYear)
    | _ => acc) 0
  let fineCount : Nat := items.foldl (fun acc x =>
    match x.sentence with
    | .convertedFine _ => if x.isChildAtOffense then acc else acc + 1
    | _ => acc) 0
  if fineCount ≤ 1 then Nat.min cappedSum (3 * daysPerYear) else Nat.min cappedSum (5 * daysPerYear)

/-- Düzenli hapis cezaları için içtima tavanı (`m. 107/3`, `m. 107/4`, `m. 108/1(c)`).
    Çevrilmiş para cezaları bu tavan hesabından tamamen dışlanır. -/
def ictimaCeilingDays (items : List AggregatedSentence) : Nat :=
  let regular := items.filter isRegularSentence
  let aggCount : Nat := regular.foldl (fun acc x => match x.sentence with | .aggravatedLife => acc + 1 | _ => acc) 0
  let lifeCount : Nat := regular.foldl (fun acc x => match x.sentence with | .life => acc + 1 | _ => acc) 0
  let detCount : Nat := regular.foldl (fun acc x => match x.sentence with | .determinate _ => acc + 1 | _ => acc) 0
  let hasOrgAdult : Bool := regular.any (fun x => !x.isChildAtOffense && (x.inOrganization || x.offense == .organizedCrimeM220 || x.offense == .terrorism3713))
  let hasRecidAdult : Bool := regular.any (fun x => !x.isChildAtOffense && x.recidivism != .none)
  if aggCount ≥ 2 || (aggCount ≥ 1 && lifeCount ≥ 1) || (aggCount ≥ 1 && detCount ≥ 1) then
    (if hasOrgAdult then 40 else 36) * daysPerYear
  else if lifeCount ≥ 2 || (lifeCount ≥ 1 && detCount ≥ 1) then
    (if hasOrgAdult then 34 else 30) * daysPerYear
  else if detCount ≥ 2 then
    (if hasOrgAdult || hasRecidAdult then 32 else 28) * daysPerYear
  else
    40 * daysPerYear

/-- m. 108 kapsamındaki 39 yıl / 33 yıl müebbet/ağırlaştırılmış müebbet rejimini taşır mı?
    28.06.2014 (6545/82) öncesi suçlarda m. 108/8-9 geriye yürümez. -/
def hasM108LifeRegime (x : AggregatedSentence) : Bool :=
  let post6545 := toEpochDay x.offenseDate ≥ toEpochDay date6545Effective
  match x.sentence with
  | .aggravatedLife | .life =>
    (x.victimIsChild && post6545) ||
    (!x.isChildAtOffense &&
      (x.recidivism != .none ||
       (post6545 &&
         (x.offense == .sexualAssaultAbuseM102_2_103 ||
          x.offense == .sexualMinorM104_2_3 ||
          x.offense == .drugTraffickingM188))))
  | _ => false

/-- Birden fazla hükümde (m. 99 toplama) koşullu salıverilme süresi ve ayrı çevrilmiş para cezası. -/
def aggregateConditionalRelease (items : List AggregatedSentence) : IctimaOutcome :=
  let regularCount : Nat := items.foldl (fun acc x =>
    if isRegularSentence x then acc + 1 else acc) 0
  let fineDays := sumConvertedFineDays items
  match sumRegularCr items with
  | none => .barred
  | some rawSum =>
    if regularCount ≤ 1 then
      .computed rawSum rawSum rawSum fineDays
    else if items.any hasM108LifeRegime then
      .unsupportedMixedRegime
    else
      let ceil := ictimaCeilingDays items
      .computed rawSum ceil (Nat.min rawSum ceil) fineDays

/-! ============================================================================
    BÖLÜM 1: EVRENSEL (TÜM GİRDİLER İÇİN) İNFAZ TEOREMLERİ (13 TEOREM — 0 SORRY)
    ============================================================================ -/

private theorem applyRatio_le (days : Nat) (r : Ratio) (h : r.num ≤ r.den) :
    applyRatio days r ≤ days := by
  unfold applyRatio
  by_cases hd : r.den = 0
  · simp [hd]
  · simp [hd]
    have hpos : 0 < r.den := Nat.pos_of_ne_zero hd
    have hmul : days * r.num ≤ days * r.den := Nat.mul_le_mul_left days h
    calc (days * r.num) / r.den ≤ (days * r.den) / r.den := Nat.div_le_div_right hmul
      _ = days := Nat.mul_div_cancel days hpos

private theorem maxRatio_le_one (r1 r2 : Ratio) (h1 : r1.num ≤ r1.den) (h2 : r2.num ≤ r2.den) :
    (maxRatio r1 r2).num ≤ (maxRatio r1 r2).den := by
  unfold maxRatio
  split <;> assumption

private theorem baseRatioUnderVersion_le_one (ver : InfazLawVersion) (c : OffenseClass) (ch org : Bool) :
    (baseRatioUnderVersion ver c ch org).num ≤ (baseRatioUnderVersion ver c ch org).den := by
  unfold baseRatioUnderVersion
  have h12 : ratioHalf.num ≤ ratioHalf.den := by decide
  have h23 : ratioTwoThirds.num ≤ ratioTwoThirds.den := by decide
  have h34 : ratioThreeQuarters.num ≤ ratioThreeQuarters.den := by decide
  have hWrap : ∀ r : Ratio, r.num ≤ r.den →
      (if (org || c == .organizedCrimeM220) = true then
        match ver with
        | .v2014_pre6545 | .v2014_6545 | .v2016_671 =>
          if ch = true then r else maxRatio r ratioThreeQuarters
        | .v2020_7242 | .v2025_7550 =>
          maxRatio r ratioTwoThirds
      else r).num ≤
      (if (org || c == .organizedCrimeM220) = true then
        match ver with
        | .v2014_pre6545 | .v2014_6545 | .v2016_671 =>
          if ch = true then r else maxRatio r ratioThreeQuarters
        | .v2020_7242 | .v2025_7550 =>
          maxRatio r ratioTwoThirds
      else r).den := by
    intro r hr
    cases hO : (org || c == .organizedCrimeM220)
    · exact hr
    · cases ver
      · cases ch
        · exact maxRatio_le_one r ratioThreeQuarters hr h34
        · exact hr
      · cases ch
        · exact maxRatio_le_one r ratioThreeQuarters hr h34
        · exact hr
      · cases ch
        · exact maxRatio_le_one r ratioThreeQuarters hr h34
        · exact hr
      · exact maxRatio_le_one r ratioTwoThirds hr h23
      · exact maxRatio_le_one r ratioTwoThirds hr h23
  apply hWrap
  cases ver
  · cases c <;> first | exact h23 | (cases ch <;> first | exact h23 | exact h34)
  · cases c <;> first | exact h23 | (cases ch <;> first | exact h23 | exact h34)
  · by_cases hK : isKhk671Eligible c = true
    · simp only [hK, ↓reduceIte]; exact h12
    · simp only [hK, Bool.false_eq_true, ↓reduceIte]
      cases c <;> first | exact h23 | (cases ch <;> first | exact h23 | exact h34)
  · cases c <;> first | exact h12 | exact h23 | (cases org <;> first | exact h12 | exact h23) | (cases ch <;> first | exact h23 | exact h34)
  · cases c <;> first | exact h12 | exact h23 | (cases org <;> first | exact h12 | exact h23) | (cases ch <;> first | exact h23 | exact h34)

private theorem determinateCrUnderVersion_le (ver : InfazLawVersion) (days : Nat) (c : OffenseClass)
    (ch org : Bool) (r : RecidivismKind) :
    ∀ cr, determinateCrUnderVersion ver days c ch org r = some cr → cr ≤ days := by
  intro cr hEq
  unfold determinateCrUnderVersion at hEq
  have hBaseLe := baseRatioUnderVersion_le_one ver c ch org
  have hBaseApp := applyRatio_le days _ hBaseLe
  cases hEff : effectiveRecidivism ch r with
  | none =>
    rw [hEff] at hEq
    injection hEq with hCr
    rw [← hCr]
    exact hBaseApp
  | first prior =>
    rw [hEff] at hEq
    injection hEq with hCr
    have hRecLe : (match ver with | .v2014_pre6545 | .v2014_6545 | .v2016_671 => ratioThreeQuarters | .v2020_7242 | .v2025_7550 => ratioTwoThirds).num ≤
                  (match ver with | .v2014_pre6545 | .v2014_6545 | .v2016_671 => ratioThreeQuarters | .v2020_7242 | .v2025_7550 => ratioTwoThirds).den := by
      cases ver <;> decide
    have hR1 := maxRatio_le_one _ _ hBaseLe hRecLe
    have hRaw := applyRatio_le days _ hR1
    rw [← hCr]
    exact Nat.le_trans (Nat.min_le_left _ _) hRaw
  | second =>
    rw [hEff] at hEq
    cases ver
    · cases hEq
    · cases hEq
    · cases hEq
    · cases hEq
    · injection hEq with hCr
      have hR2 := maxRatio_le_one _ ratioThreeQuarters hBaseLe (by decide)
      rw [← hCr]
      exact applyRatio_le days _ hR2

private theorem favorableOptionCr_le_bound (bound : Nat) (a b : Option Nat)
    (ha : ∀ x, a = some x → x ≤ bound) (hb : ∀ y, b = some y → y ≤ bound) :
    ∀ z, favorableOptionCr a b = some z → z ≤ bound := by
  cases a with
  | none =>
    intro z hz
    exact hb z hz
  | some x =>
    cases b with
    | none =>
      intro z hz
      exact ha z hz
    | some y =>
      intro z hz
      injection hz with hEq
      rw [← hEq]
      exact Nat.le_trans (Nat.min_le_left x y) (ha x rfl)

private theorem foldl_favorable_le_bound (bound : Nat) (vs : List InfazLawVersion)
    (f : InfazLawVersion → Option Nat) (hf : ∀ v x, f v = some x → x ≤ bound)
    (init : Option Nat) (hInit : ∀ x, init = some x → x ≤ bound) :
    ∀ z, vs.foldl (fun acc v => favorableOptionCr acc (f v)) init = some z → z ≤ bound := by
  induction vs generalizing init with
  | nil => exact hInit
  | cons v rest ih =>
    intro z hz
    exact ih (favorableOptionCr init (f v))
      (favorableOptionCr_le_bound bound init (f v) hInit (hf v)) z hz

/-- Teorem 1 (Evrensel — 5275 m. 107 ve TCK m. 7/2-3): Süreli hapiste koşullu salıverilme
    süresi hükmedilen ceza süresini hiçbir sürüm ve koşulda aşmaz (`cr ≤ days`). -/
theorem cr_le_imposed_determinate
    (days : Nat) (c : OffenseClass) (d evalD : SimpleDate) (ch org : Bool) (r : RecidivismKind)
    (vCh tDis cDp : Bool) :
    ∀ cr, singleConditionalReleaseDays (.determinate days) c d ch org r vCh tDis cDp evalD = some cr → cr ≤ days := by
  intro cr hEq
  unfold singleConditionalReleaseDays at hEq
  by_cases hBar : isConditionalReleaseBarred (.determinate days) c org tDis cDp d = true
  · simp [hBar] at hEq
  · simp only [hBar] at hEq
    unfold selectFavorableAcrossVersions at hEq
    exact foldl_favorable_le_bound days (applicableLawVersions d evalD)
      (fun v => determinateCrUnderVersion v days c ch org r)
      (fun v => determinateCrUnderVersion_le v days c ch org r)
      none (fun _ h => by cases h) cr hEq

/-- Teorem 2 (Evrensel — 5275 m. 106/7-9 ve m. 105/A f.4): Yetişkin için adli para cezasından
    çevrilen hapiste koşullu salıverilme ve denetimli serbestlik uygulanmaz; tek hükümde 3 yıl
    tavanına kadar tüm gün kurumda infaz edilir. -/
theorem converted_fine_full_sentence_no_cr_no_ds
    (inp : ExecutionInput) (days : Nat)
    (hSent : inp.sentence = .convertedFine days)
    (hAdult : inp.isChildAtOffense = false) :
    let res := computeExecution inp
    res.netPrisonDays = Nat.min days (3 * daysPerYear) ∧ res.appliedDsDays = 0 := by
  dsimp [computeExecution]
  rw [hSent, hAdult]
  simp

/-- Teorem 3 (Evrensel — 5275 m. 106/4): Çocuklar hakkında hükmedilen adli para cezası hapse çevrilemez. -/
theorem converted_fine_child_disallowed
    (inp : ExecutionInput) (days : Nat)
    (hSent : inp.sentence = .convertedFine days)
    (hChild : inp.isChildAtOffense = true) :
    let res := computeExecution inp
    res.childConvertedFineDisallowed = true ∧ res.netPrisonDays = 0 := by
  dsimp [computeExecution]
  rw [hSent, hChild]
  simp

private theorem instCredit_zero (cap15 cap18 m15 m18 : Nat) :
    institutionalCreditForPhysicalDays 0 cap15 cap18 m15 m18 = 0 := by
  simp [institutionalCreditForPhysicalDays]

private theorem min_sub_conservation (cr earned : Nat) :
    earned + (cr - Nat.min cr earned) ≥ cr ∧
    (cr - Nat.min cr earned = cr - Nat.min cr earned) ∧
    (earned = 0 → cr - Nat.min cr earned = cr) := by
  refine ⟨?_, rfl, ?_⟩
  · change earned + (cr - min cr earned) ≥ cr
    by_cases h : cr ≤ earned
    · rw [Nat.min_eq_left h]; omega
    · have h' : earned ≤ cr := by omega
      rw [Nat.min_eq_right h']; omega
  · intro h
    rw [h]
    simp

private theorem solveInstitutionalAndDs_conservation
    (crCredit dsCap minFloor cap15 cap18 m15 m18 : Nat) :
    let r := solveInstitutionalAndDs crCredit dsCap minFloor cap15 cap18 m15 m18
    institutionalCreditForPhysicalDays r.1 cap15 cap18 m15 m18 + r.2 ≥ crCredit ∧
    r.2 = crCredit - Nat.min crCredit (institutionalCreditForPhysicalDays r.1 cap15 cap18 m15 m18) ∧
    (r.1 = 0 → r.2 = crCredit) := by
  unfold solveInstitutionalAndDs
  dsimp only
  have h := min_sub_conservation crCredit
    (institutionalCreditForPhysicalDays
      ((physicalDaysForCredit crCredit cap15 cap18 m15 m18).min
        ((physicalDaysForCredit (crCredit - crCredit.min dsCap) cap15 cap18 m15 m18).max
          ((physicalDaysForCredit crCredit cap15 cap18 m15 m18).min minFloor)))
      cap15 cap18 m15 m18)
  refine ⟨h.1, rfl, fun hZero => h.2.2 ?_⟩
  rw [hZero, instCredit_zero]

private theorem ite_quad_conservation
    (cond : Bool) (r1 r2 : Nat × Nat) (f1 f2 : Nat) (cr cap15 cap18 m15 m18 : Nat)
    (h1 : institutionalCreditForPhysicalDays r1.1 cap15 cap18 m15 m18 + r1.2 ≥ cr ∧
          r1.2 = cr - Nat.min cr (institutionalCreditForPhysicalDays r1.1 cap15 cap18 m15 m18) ∧
          (r1.1 = 0 → r1.2 = cr))
    (h2 : institutionalCreditForPhysicalDays r2.1 cap15 cap18 m15 m18 + r2.2 ≥ cr ∧
          r2.2 = cr - Nat.min cr (institutionalCreditForPhysicalDays r2.1 cap15 cap18 m15 m18) ∧
          (r2.1 = 0 → r2.2 = cr)) :
    let q := if cond then (r1.1, r1.2, true, f1) else (r2.1, r2.2, false, f2)
    institutionalCreditForPhysicalDays q.1 cap15 cap18 m15 m18 + q.2.1 ≥ cr ∧
    q.2.1 = cr - Nat.min cr (institutionalCreditForPhysicalDays q.1 cap15 cap18 m15 m18) ∧
    (q.1 = 0 → q.2.1 = cr) := by
  cases cond <;> assumption

/-- Teorem 4 (Evrensel — Kredi korunumu, tüm pozitif ve sıfır kurum günleri için):
    Koşullu salıverilme yasak değilse:
    1) Kurum günlerinin ürettiği kredi + 1:1 dışarıda işleyen DS ≥ kanuni KS kredisi,
    2) Fiili DS günü her durumda tam olarak `KS_kredisi - min(KS_kredisi, kurum_kredisi)` değerine eşittir,
    3) Kurum günü sıfırsa DS tam olarak KS kredisine eşittir (çocuk çarpanı dışarıya taşınmaz). -/
theorem credit_conservation_no_phantom_child_multiplier (inp : ExecutionInput)
    (hNotBarred : (computeExecution inp).conditionalReleaseBarred = false) :
    let res := computeExecution inp
    res.earnedInstitutionalCreditDays + res.appliedDsDays ≥ res.conditionalReleaseCreditDays ∧
    res.appliedDsDays = res.conditionalReleaseCreditDays -
      Nat.min res.conditionalReleaseCreditDays res.earnedInstitutionalCreditDays ∧
    (res.netPrisonDays = 0 → res.appliedDsDays = res.conditionalReleaseCreditDays) := by
  dsimp only
  unfold computeExecution at hNotBarred ⊢
  cases hS : inp.sentence with
  | convertedFine d =>
    cases hC : inp.isChildAtOffense
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨Nat.le_refl _, ?_, fun h => h.symm⟩
      change 0 = d.min (3 * daysPerYear) - min (d.min (3 * daysPerYear)) (d.min (3 * daysPerYear))
      rw [Nat.min_eq_left (Nat.le_refl _), Nat.sub_self]
    · simp only [↓reduceIte, Nat.add_zero]
      exact ⟨Nat.le_refl _, rfl, fun _ => trivial⟩
  | determinate d | life | aggravatedLife =>
    cases hCr : singleConditionalReleaseDays _ inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none =>
      rw [hS] at hNotBarred
      rw [hCr] at hNotBarred
      simp at hNotBarred
    | some cr =>
      dsimp only
      exact ite_quad_conservation _ _ _ _ _ _ _ _ _ _
        (solveInstitutionalAndDs_conservation cr _ _ inp.daysCapUnder15 inp.daysCap15To18 _ _)
        (solveInstitutionalAndDs_conservation cr _ _ inp.daysCapUnder15 inp.daysCap15To18 _ _)

/-- Teorem 5 (Evrensel — TCK m. 58/5): Fiili işlediği sırada 18 yaşını doldurmamış çocuklarda
    tekerrür hükümleri asla uygulanmaz. -/
theorem child_never_recidivist (inp : ExecutionInput) (hChild : inp.isChildAtOffense = true) :
    (computeExecution inp).effectiveRecidivism = .none := by
  unfold computeExecution effectiveRecidivism
  rw [hChild]
  cases inp.sentence <;> simp only [↓reduceIte]
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate true inp.inOrganization
            inp.recidivism inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate <;> rfl
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate true inp.inOrganization
            inp.recidivism inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate <;> rfl
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate true inp.inOrganization
            inp.recidivism inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate <;> rfl

/-- Teorem 6 (Evrensel — 5275 m. 108/8, 6545/82 md. yürürlük sonrası): 28.06.2014 ve sonrasında
    çocuğa karşı işlenen suçta (7550 sonrası değerlendirmede) ağırlaştırılmış müebbet 39 yıl,
    müebbet 33 yıl esas alınır. -/
theorem m108_8_child_victim_life_years
    (d evalD : SimpleDate) (c : OffenseClass) (ch org : Bool) (r : RecidivismKind)
    (hPost6545 : toEpochDay d ≥ toEpochDay date6545Effective)
    (hPost7550Eval : toEpochDay evalD ≥ toEpochDay dateLaw7550Effective)
    (hNotBarAgg : isConditionalReleaseBarred .aggravatedLife c org false false d = false)
    (hNotBarLife : isConditionalReleaseBarred .life c org false false d = false) :
    singleConditionalReleaseDays .aggravatedLife c d ch org r true false false evalD = some (39 * daysPerYear) ∧
    singleConditionalReleaseDays .life c d ch org r true false false evalD = some (33 * daysPerYear) := by
  unfold singleConditionalReleaseDays
  have hDec : decide (toEpochDay d ≥ toEpochDay date6545Effective) = true := by simp [hPost6545]
  have hNotLt : decide (toEpochDay evalD < toEpochDay dateLaw7550Effective) = false := by
    simp [Nat.not_lt.mpr hPost7550Eval]
  simp [hNotBarAgg, hNotBarLife, hDec, hNotLt]

/-- Teorem 7 (Evrensel — TCK m. 7/3 ve 6545/82 geriye yürümezlik): 28.06.2014 tarihinden önce
    işlenen örgütsüz ve tekerrürsüz fiillerde çocuk mağdur için m. 108/8 geriye yürütülmez;
    ağırlaştırılmış müebbet 30 yıl, müebbet 24 yıl kalır. -/
theorem m108_8_not_retroactive_pre_6545
    (d evalD : SimpleDate) (c : OffenseClass) (ch : Bool)
    (hPre6545 : toEpochDay d < toEpochDay date6545Effective)
    (hNotOrgOffense : c ≠ .organizedCrimeM220 ∧ c ≠ .terrorism3713) :
    singleConditionalReleaseDays .aggravatedLife c d ch false .none true false false evalD = some (30 * daysPerYear) ∧
    singleConditionalReleaseDays .life c d ch false .none true false false evalD = some (24 * daysPerYear) := by
  unfold singleConditionalReleaseDays isConditionalReleaseBarred effectiveRecidivism
  have hNotLe : ¬ (toEpochDay date6545Effective ≤ toEpochDay d) := Nat.not_le.mpr hPre6545
  cases c <;> simp_all only [ne_eq, not_true_eq_false, false_and, and_false, reduceCtorEq,
    not_false_eq_true, and_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.true_and, BEq.rfl, decide_eq_true_eq] <;>
    simp

/-- Teorem 8 (Evrensel — 3713 m. 17/2-4, Geçici m. 7): Kanunun yürürlüğünden sonraki terör
    suçunda firar/ayaklanmadan mahkumiyet, 3 hücre hapsi veya kesinleşme sonrası ikinci terör
    suçunda süreli hapis dahil KS yasaktır; ölüm cezasından dönüştürülen müebbette de KS yoktur. -/
theorem terror_3713_bars_cr (days : Nat) (d evalD : SimpleDate) (ch org : Bool) (r : RecidivismKind)
    (hPost3713 : toEpochDay date3713Effective ≤ toEpochDay d) :
    singleConditionalReleaseDays (.determinate days) .terrorism3713 d ch org r false true false evalD = none ∧
    singleConditionalReleaseDays .life .terrorism3713 d ch org r false false true evalD = none := by
  simp [singleConditionalReleaseDays, isConditionalReleaseBarred, hPost3713]

/-- Teorem 9 (Evrensel — 5275 m. 108/10): Tüm yasa sürümlerinde çocuk hükümlülerde m. 108/9 (3/4)
    uygulanmaz; cinsel ve uyuşturucu suçlarında temel oran daima 2/3 kalır. -/
theorem child_exempt_from_m108_9 (ver : InfazLawVersion) :
    baseRatioUnderVersion ver .sexualAssaultAbuseM102_2_103 true false = ratioTwoThirds ∧
    baseRatioUnderVersion ver .sexualMinorM104_2_3 true false = ratioTwoThirds ∧
    baseRatioUnderVersion ver .drugTraffickingM188 true false = ratioTwoThirds := by
  cases ver <;> decide

/-- Yardımcı teoremler (7550/13 onda bir tabanı). -/
private theorem ten_mul_ceilDiv10_ge (n : Nat) : 10 * ceilDiv n 10 ≥ n := by
  unfold ceilDiv
  simp only [show (10 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem ceilDiv10_le_self (n : Nat) (h : n ≥ 5) : ceilDiv n 10 ≤ n := by
  unfold ceilDiv
  simp only [show (10 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem solve_ge_bounded_floor (crCredit dsCap minFloor cap15 cap18 m15 m18 : Nat)
    (hFloorLe : minFloor ≤ physicalDaysForCredit crCredit cap15 cap18 m15 m18) :
    (solveInstitutionalAndDs crCredit dsCap minFloor cap15 cap18 m15 m18).1 ≥ minFloor := by
  unfold solveInstitutionalAndDs
  dsimp only
  have hMin : Nat.min (physicalDaysForCredit crCredit cap15 cap18 m15 m18) minFloor = minFloor :=
    Nat.min_eq_right hFloorLe
  rw [hMin]
  have hMaxGe : minFloor ≤ Nat.max (physicalDaysForCredit (crCredit - Nat.min crCredit dsCap) cap15 cap18 m15 m18) minFloor :=
    Nat.le_max_right _ _
  exact Nat.le_min.mpr ⟨hFloorLe, hMaxGe⟩

/-- Teorem 10 (Evrensel — 5275 m. 105/A f.1, 7550/13 md. — 04.06.2025 ve sonrası):
    5 gün ve üzeri tüm-kurum fiziki KS süresinde, kanuni asgari kurum süresi hem en az 5 gün
    hem de fiziki KS süresinin en az onda biridir. -/
theorem law7550_floor_holds
    (inp : ExecutionInput)
    (hNotFine : ∀ d, inp.sentence ≠ .convertedFine d)
    (hDate : toEpochDay inp.offenseDate ≥ toEpochDay dateLaw7550Effective)
    (hEvalDate : toEpochDay inp.evaluationDate ≥ toEpochDay dateLaw7550Effective)
    (hGe5 : (computeExecution inp).allInPrisonPhysicalDays ≥ 5) :
    let res := computeExecution inp
    res.netPrisonDays ≥ 5 ∧ 10 * res.netPrisonDays ≥ res.allInPrisonPhysicalDays := by
  dsimp only
  unfold computeExecution at hGe5 ⊢
  cases hS : inp.sentence with
  | convertedFine d => exact absurd hS (hNotFine d)
  | determinate d | life | aggravatedLife =>
    rw [hS] at hGe5
    cases hCr : singleConditionalReleaseDays _ inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none =>
      rw [hCr] at hGe5
      simp at hGe5
    | some cr =>
      rw [hCr] at hGe5
      have hDateGtGec10 : ¬ (toEpochDay inp.offenseDate ≤ toEpochDay dateGecici10Cutoff) := by
        have hOrd : toEpochDay dateGecici10Cutoff < toEpochDay dateLaw7550Effective := by decide
        omega
      have hDateGtGec6 : ¬ (toEpochDay inp.offenseDate ≤ toEpochDay dateGecici6Cutoff) := by
        have hOrd : toEpochDay dateGecici6Cutoff < toEpochDay dateLaw7550Effective := by decide
        omega
      have hDateGt671 : ¬ (toEpochDay inp.offenseDate ≤ toEpochDay dateKhk671Cutoff) := by
        have hOrd : toEpochDay dateKhk671Cutoff < toEpochDay dateLaw7550Effective := by decide
        omega
      have hEvalGt7242 : toEpochDay inp.evaluationDate ≥ toEpochDay dateLaw7242Effective := by
        have hOrd : toEpochDay dateLaw7242Effective ≤ toEpochDay dateLaw7550Effective := by decide
        omega
      have hPostOff : decide (toEpochDay inp.offenseDate ≥ toEpochDay dateLaw7550Effective) = true := by
        simp [hDate]
      have hPostEval : decide (toEpochDay inp.evaluationDate ≥ toEpochDay dateLaw7550Effective) = true := by
        simp [hEvalDate]
      have hEval7242 : decide (toEpochDay inp.evaluationDate ≥ toEpochDay dateLaw7242Effective) = true := by
        simp [hEvalGt7242]
      have hNotGec6 : decide (toEpochDay inp.offenseDate ≤ toEpochDay dateGecici6Cutoff) = false := by
        simp [hDateGtGec6]
      have hNotGec10 : decide (toEpochDay inp.offenseDate ≤ toEpochDay dateGecici10Cutoff) = false := by
        simp [hDateGtGec10]
      have hNot671 : decide (toEpochDay inp.offenseDate ≤ toEpochDay dateKhk671Cutoff) = false := by
        simp [hDateGt671]
      dsimp only at hGe5 ⊢
      simp only [hPostOff, hPostEval, hEval7242, hNotGec6, hNotGec10, hNot671,
                 Bool.false_and, Bool.and_false, Bool.true_and, Bool.not_true,
                 Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      have hBasePos :
          Nat.max (1 * daysPerYear)
            (Nat.max (if (!inp.isWomanWithChild0to6) = true then 0 else 2 * daysPerYear)
              (Nat.max 0 (match inp.medicalInability with | .none => 0 | .hospitalBoardOnly => 0 | .atkApproved => 3 * daysPerYear))) > 0 := by
        have h1 : 1 * daysPerYear > 0 := by decide
        exact Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _)
      simp only [hBasePos, decide_true, ↓reduceIte]
      let mPair := if inp.isChildAtOffense = true then childCreditMultipliers inp.offense inp.offenseDate inp.evaluationDate else (1, 1)
      let p := physicalDaysForCredit cr inp.daysCapUnder15 inp.daysCap15To18 mPair.1 mPair.2
      have hGe5' : p ≥ 5 := hGe5
      have hCeilGe := ten_mul_ceilDiv10_ge p
      have hCeilLe := ceilDiv10_le_self p hGe5'
      have hMaxLe : Nat.max 5 (ceilDiv p 10) ≤ p := Nat.max_le.mpr ⟨hGe5', hCeilLe⟩
      have hMinEq : Nat.min p (Nat.max 5 (ceilDiv p 10)) = Nat.max 5 (ceilDiv p 10) :=
        Nat.min_eq_right hMaxLe
      let bDs := Nat.max (1 * daysPerYear)
        (Nat.max (if (!inp.isWomanWithChild0to6) = true then 0 else 2 * daysPerYear)
          (Nat.max 0 (match inp.medicalInability with | .none => 0 | .hospitalBoardOnly => 0 | .atkApproved => 3 * daysPerYear)))
      have hGeFloor := solve_ge_bounded_floor cr bDs (Nat.max 5 (ceilDiv p 10))
        inp.daysCapUnder15 inp.daysCap15To18 mPair.1 mPair.2 hMaxLe
      change (solveInstitutionalAndDs cr bDs (Nat.min p (Nat.max 5 (ceilDiv p 10)))
        inp.daysCapUnder15 inp.daysCap15To18 mPair.1 mPair.2).1 ≥ 5 ∧
        10 * (solveInstitutionalAndDs cr bDs (Nat.min p (Nat.max 5 (ceilDiv p 10)))
        inp.daysCapUnder15 inp.daysCap15To18 mPair.1 mPair.2).1 ≥ p
      rw [hMinEq]
      have h5 : 5 ≤ Nat.max 5 (ceilDiv p 10) := Nat.le_max_left _ _
      have h10 : ceilDiv p 10 ≤ Nat.max 5 (ceilDiv p 10) := Nat.le_max_right _ _
      omega

/-- Teorem 11 (Evrensel — 5275 Geçici m. 11, 7550/17 md.): 04.06.2025 tarihinden önce işlenen
    suçlarda 7550/13 onda bir kurum tabanı uygulanmaz. -/
theorem gecici11_exempts_pre_2025_06_04
    (inp : ExecutionInput)
    (hBefore : toEpochDay inp.offenseDate < toEpochDay dateLaw7550Effective) :
    (computeExecution inp).law7550FloorApplied = false := by
  unfold computeExecution
  cases inp.sentence
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none => rfl
    | some _ =>
      have hNotPost : decide (toEpochDay inp.offenseDate ≥ toEpochDay dateLaw7550Effective) = false := by
        simp [Nat.not_le.mpr hBefore]
      simp [hNotPost]
  · cases inp.isChildAtOffense <;> rfl
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none => rfl
    | some _ =>
      have hNotPost : decide (toEpochDay inp.offenseDate ≥ toEpochDay dateLaw7550Effective) = false := by
        simp [Nat.not_le.mpr hBefore]
      simp [hNotPost]
  · cases singleConditionalReleaseDays _ inp.offense inp.offenseDate
            inp.isChildAtOffense inp.inOrganization inp.recidivism
            inp.victimIsChild inp.terrorDisqualified inp.commutedFromDeathPenalty inp.evaluationDate with
    | none => rfl
    | some _ =>
      have hNotPost : decide (toEpochDay inp.offenseDate ≥ toEpochDay dateLaw7550Effective) = false := by
        simp [Nat.not_le.mpr hBefore]
      simp [hNotPost]

private theorem favorableOptionCr_shift_le (k : Nat) (a1 a2 b1 b2 : Option Nat)
    (ha : ∀ x y, a1 = some x → a2 = some y → y ≤ x + k)
    (hb : ∀ x y, b1 = some x → b2 = some y → y ≤ x + k)
    (hEqA : a1 = none ↔ a2 = none) (hEqB : b1 = none ↔ b2 = none) :
    (∀ x y, favorableOptionCr a1 b1 = some x → favorableOptionCr a2 b2 = some y → y ≤ x + k) ∧
    (favorableOptionCr a1 b1 = none ↔ favorableOptionCr a2 b2 = none) := by
  cases a1 with
  | none =>
    rw [hEqA.mp rfl]
    exact ⟨hb, hEqB⟩
  | some x1 =>
    cases a2 with
    | none => exact absurd (hEqA.mpr rfl) (by simp)
    | some x2 =>
      cases b1 with
      | none =>
        rw [hEqB.mp rfl]
        refine ⟨fun x y h1 h2 => ha x y h1 h2, ?_⟩
        simp [favorableOptionCr]
      | some y1 =>
        cases b2 with
        | none => exact absurd (hEqB.mpr rfl) (by simp)
        | some y2 =>
          refine ⟨fun x y h1 h2 => ?_, by simp [favorableOptionCr]⟩
          unfold favorableOptionCr at h1 h2
          injection h1 with h1'
          injection h2 with h2'
          have hStepA := ha x1 x2 rfl rfl
          have hStepB := hb y1 y2 rfl rfl
          rw [← h1', ← h2']
          change min x2 y2 ≤ min x1 y1 + k
          by_cases hCmp : x1 ≤ y1
          · rw [Nat.min_eq_left hCmp]
            have hL : min x2 y2 ≤ x2 := Nat.min_le_left x2 y2
            omega
          · have hCmp' : y1 ≤ x1 := by omega
            rw [Nat.min_eq_right hCmp']
            have hR : min x2 y2 ≤ y2 := Nat.min_le_right x2 y2
            omega

private theorem foldl_favorable_shift_le (k : Nat) (vs : List InfazLawVersion)
    (f1 f2 : InfazLawVersion → Option Nat)
    (hf : ∀ v x y, f1 v = some x → f2 v = some y → y ≤ x + k)
    (hEq : ∀ v, f1 v = none ↔ f2 v = none)
    (i1 i2 : Option Nat)
    (hi : ∀ x y, i1 = some x → i2 = some y → y ≤ x + k)
    (hiEq : i1 = none ↔ i2 = none) :
    ∀ x y, vs.foldl (fun acc v => favorableOptionCr acc (f1 v)) i1 = some x →
           vs.foldl (fun acc v => favorableOptionCr acc (f2 v)) i2 = some y →
           y ≤ x + k := by
  induction vs generalizing i1 i2 with
  | nil => exact hi
  | cons v rest ih =>
    have hStep := favorableOptionCr_shift_le k i1 i2 (f1 v) (f2 v) hi (hf v) hiEq (hEq v)
    exact ih (favorableOptionCr i1 (f1 v)) (favorableOptionCr i2 (f2 v)) hStep.1 hStep.2

/-- Teorem 12 (Evrensel — 5275 m. 108/2, tüm yasa sürümleri ve lehe seçim üzerinde):
    Birinci tekerrürde süreli hapiste koşullu salıverilmeye eklenen süre hiçbir zaman
    tekerrüre esas alınan en ağır cezayı (`priorDays`) aşmaz. -/
theorem m108_2_caps_first_recidivism
    (days priorDays : Nat) (c : OffenseClass) (d evalD : SimpleDate) (org : Bool) :
    ∀ crBase crRecid,
      singleConditionalReleaseDays (.determinate days) c d false org .none false false false evalD = some crBase →
      singleConditionalReleaseDays (.determinate days) c d false org (.first priorDays) false false false evalD = some crRecid →
      crRecid ≤ crBase + priorDays := by
  intro crBase crRecid hB hR
  unfold singleConditionalReleaseDays isConditionalReleaseBarred at hB hR
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hB hR
  unfold selectFavorableAcrossVersions at hB hR
  exact foldl_favorable_shift_le priorDays (applicableLawVersions d evalD)
    (fun v => determinateCrUnderVersion v days c false org .none)
    (fun v => determinateCrUnderVersion v days c false org (.first priorDays))
    (fun v x y hx hy => by
      unfold determinateCrUnderVersion effectiveRecidivism at hx hy
      injection hx with hx'
      injection hy with hy'
      rw [← hx', ← hy']
      exact Nat.min_le_right _ _)
    (fun v => by
      unfold determinateCrUnderVersion effectiveRecidivism
      simp)
    none none (fun _ _ h => by cases h) Iff.rfl crBase crRecid hB hR

/-- Teorem 13 (Evrensel — Genel içtima tavanı, tüm liste uzunlukları için):
    Birden fazla düzenli hapis hükmü birleştiğinde ve sonuç `computed` çıktığında,
    `effectiveCrDays ≤ ceilingDays` daima sağlanır. -/
theorem ictima_general_respects_ceiling (items : List AggregatedSentence)
    (raw ceil eff fine : Nat)
    (hRes : aggregateConditionalRelease items = .computed raw ceil eff fine) :
    eff ≤ ceil := by
  unfold aggregateConditionalRelease at hRes
  dsimp only at hRes
  cases hSum : sumRegularCr items with
  | none =>
    rw [hSum] at hRes
    cases hRes
  | some s =>
    rw [hSum] at hRes
    by_cases h1 : (items.foldl (fun acc x => if isRegularSentence x = true then acc + 1 else acc) 0) ≤ 1
    · simp only [h1, ↓reduceIte] at hRes
      injection hRes with _ hC hE _
      rw [← hC, ← hE]
      exact Nat.le_refl _
    · simp only [h1, ↓reduceIte] at hRes
      by_cases h2 : items.any hasM108LifeRegime = true
      · simp only [h2] at hRes
        cases hRes
      · simp only [h2] at hRes
        injection hRes with _ hC hE _
        rw [← hC, ← hE]
        exact Nat.min_le_right _ _

/-- Teorem 14 (Evrensel — 5275 m. 106/7 çoklu çevrilmiş adli para cezası 5 yıl tavanı):
    Hangi uzunlukta ve hangi gün sayılarında hüküm listesi verilirse verilsin,
    çevrilmiş adli para cezalarının toplamı asla 5 yılı (`1.825` gün) aşmaz. -/
theorem sumConvertedFineDays_le_five_years (items : List AggregatedSentence) :
    sumConvertedFineDays items ≤ 5 * daysPerYear := by
  unfold sumConvertedFineDays
  dsimp only
  split
  · exact Nat.le_trans (Nat.min_le_right _ _) (by decide)
  · exact Nat.min_le_right _ _

/-- Teorem 15 (Evrensel — TCK m. 58/5 güçlü çocuk bağışıklığı):
    Fiil tarihinde çocuk olan failde (`isChildAtOffense = true`) tekerrür girdisi ne seçilirse
    seçilsin (`none`, `first`, `second`), `computeExecution` çıktısının tamamı birebir aynıdır. -/
theorem child_recidivism_does_not_affect_execution
    (inp : ExecutionInput) (hChild : inp.isChildAtOffense = true) (r : RecidivismKind) :
    computeExecution { inp with recidivism := r } = computeExecution { inp with recidivism := .none } := by
  unfold computeExecution singleConditionalReleaseDays selectFavorableAcrossVersions
  simp only [hChild, effectiveRecidivism, ↓reduceIte]
  have hDet : ∀ ver days c org,
      determinateCrUnderVersion ver days c true org r = determinateCrUnderVersion ver days c true org .none := by
    intro ver days c org
    unfold determinateCrUnderVersion effectiveRecidivism
    rfl
  simp only [hDet]

private theorem favorableOptionCr_le_left (a b : Option Nat) (x z : Nat)
    (ha : a = some x) (hz : favorableOptionCr a b = some z) : z ≤ x := by
  rw [ha] at hz
  cases b with
  | none =>
    injection hz with hEq
    omega
  | some y =>
    injection hz with hEq
    rw [← hEq]
    exact Nat.min_le_left x y

private theorem foldl_favorable_le_init (vs : List InfazLawVersion) (f : InfazLawVersion → Option Nat)
    (init : Option Nat) (x z : Nat)
    (hi : init = some x)
    (hz : vs.foldl (fun acc v => favorableOptionCr acc (f v)) init = some z) : z ≤ x := by
  induction vs generalizing init x with
  | nil =>
    rw [hi] at hz
    injection hz with hEq
    omega
  | cons v rest ih =>
    cases hStep : favorableOptionCr init (f v) with
    | none =>
      rw [hi] at hStep
      cases hF : f v <;> simp [favorableOptionCr, hF] at hStep
    | some y =>
      have hyx : y ≤ x := favorableOptionCr_le_left init (f v) x y hi hStep
      rw [List.foldl_cons, hStep] at hz
      exact Nat.le_trans (ih (some y) y rfl hz) hyx

/-- Teorem 16 (Evrensel — TCK m. 7/2-3 lehe sürüm monotonluğu):
    Birden fazla yasa sürümü arasında seçilen koşullu salıverilme süresi, listenin başındaki
    suç tarihi sürümünün verdiği süreden asla büyük olamaz (aleyhe kanun geriye yürümez). -/
theorem selectFavorable_le_first_version
    (v0 : InfazLawVersion) (rest : List InfazLawVersion)
    (days : Nat) (c : OffenseClass) (ch org : Bool) (r : RecidivismKind)
    (cr0 crBest : Nat)
    (h0 : determinateCrUnderVersion v0 days c ch org r = some cr0)
    (hBest : selectFavorableAcrossVersions (v0 :: rest) days c ch org r = some crBest) :
    crBest ≤ cr0 := by
  unfold selectFavorableAcrossVersions at hBest
  rw [List.foldl_cons] at hBest
  have hInit : favorableOptionCr none (determinateCrUnderVersion v0 days c ch org r) = some cr0 := by
    simp [favorableOptionCr, h0]
  rw [hInit] at hBest
  exact foldl_favorable_le_init rest (fun v => determinateCrUnderVersion v days c ch org r) (some cr0) cr0 crBest rfl hBest

/-! ============================================================================
    BÖLÜM 2: SOMUT KANUN KURALI DOĞRULAMALARI (5 SABİT-GİRDİ TEOREMİ — 0 SORRY)
    ============================================================================ -/

/-- Doğrulama 1 (TCK m. 104/2-3 & 7593/7 md.): Reşit olmayanla cinsel ilişki suçu
    7593/7 hariç listesinde yer almadığından 15 yaş altı 1=2 hesabında kalır. -/
theorem m104_2_3_not_excluded_from_7593_child_credit :
    isExcludedFromLaw7593ChildCredit .sexualMinorM104_2_3 = false ∧
    isExcludedFromLaw7593ChildCredit .sexualAssaultAbuseM102_2_103 = true ∧
    childCreditMultipliers .sexualMinorM104_2_3 ⟨2026, 9, 1⟩ = (2, 1) := by
  decide

/-- Doğrulama 2 (m. 105/A f.3-b vs Geçici m. 6/2-b yaş ve rapor yolu ayrımı):
    - 50 yaş + ATK onaylı rapor -> m. 105/A f.3(b) 3 yıl (sınırsız değil)
    - 50 yaş + yalnız hastane raporu (ATK onaysız) -> 3 yıllık olağan pencere de açılmaz (Geçici 6/1 3 yıl veya m. 105/A 1 yıl)
    - 65 yaş + hastane sağlık kurulu raporu (30.03.2020 öncesi) -> Geçici m. 6/2(b) sınırsız DS. -/
theorem medical_inability_age_and_report_gates :
    let res50Atk := computeExecution
      { sentence := .determinate (12 * daysPerYear), offense := .general, offenseDate := ⟨2020, 3, 15⟩,
        convictAge := 50, medicalInability := .atkApproved }
    let res50HospPost := computeExecution
      { sentence := .determinate (12 * daysPerYear), offense := .general, offenseDate := ⟨2024, 1, 1⟩,
        convictAge := 50, medicalInability := .hospitalBoardOnly }
    let res65Hosp := computeExecution
      { sentence := .determinate (12 * daysPerYear), offense := .general, offenseDate := ⟨2020, 3, 15⟩,
        convictAge := 65, medicalInability := .hospitalBoardOnly }
    res50Atk.baseDsWindowDays = 3 * daysPerYear ∧ res50Atk.netPrisonDays = 1095 ∧
    res50HospPost.baseDsWindowDays = 1 * daysPerYear ∧ res50HospPost.netPrisonDays = 1825 ∧
    res65Hosp.baseDsWindowDays = 2190 ∧ res65Hosp.netPrisonDays = 0 := by
  decide

/-- Doğrulama 3 (İçtima — çevrilmiş para cezası yalıtımı, tekil 3 yıl tavanı, karma m. 108 koruması, çocuk örgüt 28 yıl):
    1) İki 40 yıllık olağan hapis + örgütlü 1 günlük çevrilmiş para -> düzenli tavan 28 yıl (10.220), para 1 gün.
    2) İki yetişkin çevrilmiş para (1.500 + 1 gün) -> tekil 3 yıl tavanı uygulanıp 1.095 + 1 = 1.096 gün.
    3) 2. tekerrürlü müebbet + 1 yıl süreli hapis -> `unsupportedMixedRegime`.
    4) Çocuk örgüt içtiması -> 6008/9 gereği 28 yıl (10.220). -/
theorem ictima_edge_cases_verified :
    aggregateConditionalRelease
      [ { sentence := .determinate (40 * daysPerYear), offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
      , { sentence := .determinate (40 * daysPerYear), offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
      , { sentence := .convertedFine 1, offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, inOrganization := true } ] =
      .computed 14600 (28 * daysPerYear) (28 * daysPerYear) 1 ∧
    aggregateConditionalRelease
      [ { sentence := .convertedFine 1500, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
      , { sentence := .convertedFine 1, offense := .general, offenseDate := ⟨2025, 7, 1⟩ } ] =
      .computed 0 0 0 1096 ∧
    aggregateConditionalRelease
      [ { sentence := .life, offense := .general, offenseDate := ⟨2025, 7, 1⟩, recidivism := .second }
      , { sentence := .determinate 365, offense := .general, offenseDate := ⟨2025, 7, 1⟩ } ] =
      .unsupportedMixedRegime ∧
    aggregateConditionalRelease
      [ { sentence := .determinate (30 * daysPerYear), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, isChildAtOffense := true, inOrganization := true }
      , { sentence := .determinate (30 * daysPerYear), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, isChildAtOffense := true, inOrganization := true } ] =
      .computed 14600 (28 * daysPerYear) (28 * daysPerYear) 0 := by
  decide

/-- Doğrulama 4 (TCK m. 7/2-3 tarihsel yasa sürümü, KHK-671 kapsamı ve dönem tutarlılığı):
    - 27.06.2014'te 600g genel -> 27.06.2014'te KS=400g (2/3), DS=365g (2020 3y DS yok), net=35g
    - 27.06.2014'te 600g genel -> 01.06.2018 değerlendirmede KHK-671 ile KS=300g (1/2)
    - 27.06.2014'te 600g yetişkin örgüt -> 27.06.2014'te KS=450g (7242 öncesi m. 107/4 3/4)
    - 01.05.2015'te 9y işkence & 9y m. 87/2-d -> bugün KHK-671 lehe 1/2 = 1.642g
    - 01.05.2015'te 6y aile içi m. 86/3 -> 2018 değerlendirmede KHK-671 hariç: KS=1.460g (2/3), DS=365g
    - 01.05.2015'te 6y çocuk örgütlü genel -> bugün KHK-671 + 6008/9: KS=1.095g (1/2)
    - 01.05.2015'te 6y yetişkin örgütlü genel -> 2018 değerlendirmede KS=1.642g (3/4), DS=730g (2y)
    - 27.06.2014'te 12y m. 188 -> 2026'da 6545 öncesi 2/3 = 2.920g
    - 2. tekerrür 03.06.2025'te süreli/müebbet/ağ. müebbette `none`; 04.06.2025 sonrası izinli. -/
theorem tck_m7_3_version_selection_favorable :
    let ex2014 := computeExecution
      { sentence := .determinate 600, offense := .general, offenseDate := ⟨2014, 6, 27⟩, evaluationDate := ⟨2014, 6, 27⟩ }
    let exFam2018 := computeExecution
      { sentence := .determinate (6 * daysPerYear), offense := .familyInjuryM86, offenseDate := ⟨2015, 5, 1⟩, evaluationDate := ⟨2018, 6, 1⟩ }
    let exAdultOrg2018 := computeExecution
      { sentence := .determinate (6 * daysPerYear), offense := .general, offenseDate := ⟨2015, 5, 1⟩, evaluationDate := ⟨2018, 6, 1⟩, inOrganization := true }
    ex2014.conditionalReleaseCreditDays = 400 ∧ ex2014.baseDsWindowDays = 365 ∧ ex2014.netPrisonDays = 35 ∧
    singleConditionalReleaseDays (.determinate 600) .general ⟨2014, 6, 27⟩ false false .none false false false ⟨2018, 6, 1⟩ = some 300 ∧
    singleConditionalReleaseDays (.determinate 600) .general ⟨2014, 6, 27⟩ false true .none false false false ⟨2014, 6, 27⟩ = some 450 ∧
    singleConditionalReleaseDays (.determinate (9 * daysPerYear)) .tortureTorment ⟨2015, 5, 1⟩ false false .none false false false ⟨2026, 12, 10⟩ = some 1642 ∧
    singleConditionalReleaseDays (.determinate (9 * daysPerYear)) .injuryM87_2d ⟨2015, 5, 1⟩ false false .none false false false ⟨2026, 12, 10⟩ = some 1642 ∧
    exFam2018.conditionalReleaseCreditDays = 1460 ∧ exFam2018.baseDsWindowDays = 365 ∧
    singleConditionalReleaseDays (.determinate (6 * daysPerYear)) .general ⟨2015, 5, 1⟩ true true .none false false false ⟨2026, 12, 10⟩ = some 1095 ∧
    exAdultOrg2018.conditionalReleaseCreditDays = 1642 ∧ exAdultOrg2018.baseDsWindowDays = 730 ∧
    singleConditionalReleaseDays (.determinate (12 * daysPerYear)) .drugTraffickingM188 ⟨2014, 6, 27⟩ false false .none false false false ⟨2026, 12, 10⟩ = some 2920 ∧
    singleConditionalReleaseDays (.determinate (12 * daysPerYear)) .general ⟨2022, 1, 1⟩ false false .second false false false ⟨2025, 6, 3⟩ = none ∧
    singleConditionalReleaseDays .life .general ⟨2022, 1, 1⟩ false false .second false false false ⟨2025, 6, 3⟩ = none ∧
    singleConditionalReleaseDays .aggravatedLife .general ⟨2022, 1, 1⟩ false false .second false false false ⟨2025, 6, 3⟩ = none ∧
    singleConditionalReleaseDays .life .general ⟨2022, 1, 1⟩ false false .second false false false ⟨2025, 6, 4⟩ = some (33 * daysPerYear) ∧
    singleConditionalReleaseDays (.determinate (12 * daysPerYear)) .general ⟨2022, 1, 1⟩ false false .second false false false ⟨2026, 12, 10⟩ = some 3285 := by
  decide

/-- Doğrulama 5 (27.06.2014 vs 28.06.2014 çocuk mağdur m. 108/8 eşiği):
    6545/82 yürürlüğünden bir gün önce çocuk mağdurlu müebbet 24 yıl (8.760g),
    yürürlük günü 33 yıl (12.045g). -/
theorem m108_8_2014_06_28_cutoff_check :
    singleConditionalReleaseDays .life .homicideSimple ⟨2014, 6, 27⟩ false false .none true = some (24 * daysPerYear) ∧
    singleConditionalReleaseDays .life .homicideSimple ⟨2014, 6, 28⟩ false false .none true = some (33 * daysPerYear) ∧
    singleConditionalReleaseDays .aggravatedLife .homicideQualifiedDEF ⟨2014, 6, 27⟩ false false .none true = some (30 * daysPerYear) ∧
    singleConditionalReleaseDays .aggravatedLife .homicideQualifiedDEF ⟨2014, 6, 28⟩ false false .none true = some (39 * daysPerYear) := by
  decide

/-! ============================================================================
    BÖLÜM 3: SEÇİLİ HÜKÜMLERDEN ÇIKAN 7 SOMUT EŞİK VE KAPSAM ÖRNEĞİ (0 SORRY)
    ============================================================================ -/

/-- Örnek 1 (Geçici m. 6/1 vs Geçici m. 10/6 kapsam farkı). -/
theorem anomaly_gecici6_vs_gecici10_scope_asymmetry :
    isGecici6_1Eligible .drugTraffickingM188 = false ∧
    isGecici10_6Eligible .drugTraffickingM188 false = true ∧
    isGecici6_1Eligible .homicideSimple = false ∧
    isGecici10_6Eligible .homicideSimple false = true ∧
    isGecici6_1Eligible .privacyM132_138 = false ∧
    isGecici10_6Eligible .privacyM132_138 false = true ∧
    isGecici6_1Eligible .sexualHarassmentM105 = false ∧
    isGecici10_6Eligible .sexualHarassmentM105 false = true := by
  decide

/-- Örnek 2 (31.07.2023 -> 01.08.2023 tek gün eşiği — kapalıdan açığa geçiş senaryosunda). -/
theorem anomaly_2023_07_31_one_day_cliff :
    let before := computeExecution
      { sentence := .determinate (6 * daysPerYear), offense := .general, offenseDate := ⟨2023, 7, 31⟩,
        gecici10Path := .closedToOpen true }
    let after := computeExecution
      { sentence := .determinate (6 * daysPerYear), offense := .general, offenseDate := ⟨2023, 8, 1⟩,
        gecici10Path := .closedToOpen true }
    before.netPrisonDays = 120 ∧ after.netPrisonDays = 730 ∧
    after.netPrisonDays - before.netPrisonDays = 610 := by
  decide

/-- Örnek 3 (İki farklı suç tarihi arasında ceza-süre terslenmesi). -/
theorem anomaly_heavier_sentence_less_prison_across_cutoff :
    let heavier := computeExecution
      { sentence := .determinate (8 * daysPerYear), offense := .general, offenseDate := ⟨2023, 7, 30⟩,
        gecici10Path := .closedToOpen true }
    let lighter := computeExecution
      { sentence := .determinate (4 * daysPerYear), offense := .general, offenseDate := ⟨2023, 8, 1⟩,
        gecici10Path := .closedToOpen true }
    heavier.netPrisonDays = 120 ∧ lighter.netPrisonDays = 365 ∧
    heavier.netPrisonDays + 245 = lighter.netPrisonDays := by
  decide

/-- Örnek 4 (03.06.2025 -> 04.06.2025, 7550/13 + Geçici m. 11 onda bir tabanı). -/
theorem anomaly_2025_06_04_law7550_cliff :
    let before := computeExecution
      { sentence := .determinate (2 * daysPerYear), offense := .general, offenseDate := ⟨2025, 6, 3⟩ }
    let after := computeExecution
      { sentence := .determinate (2 * daysPerYear), offense := .general, offenseDate := ⟨2025, 6, 4⟩ }
    before.netPrisonDays = 0 ∧ after.netPrisonDays = 37 ∧
    before.law7550FloorApplied = false ∧ after.law7550FloorApplied = true := by
  decide

/-- Örnek 5 (5275 m. 108/2 ve 7550/14 birinci vs ikinci tekerrür farkı). -/
theorem anomaly_m108_2_recidivism_cap_jump :
    let r1 := singleConditionalReleaseDays (.determinate (12 * daysPerYear)) .general ⟨2025, 7, 1⟩ false false (.first 30)
    let r2 := singleConditionalReleaseDays (.determinate (12 * daysPerYear)) .general ⟨2025, 7, 1⟩ false false .second
    r1 = some 2220 ∧ r2 = some 3285 := by
  decide

/-- Örnek 6 (Geçici m. 10/6 kapalı kurum asgari eşiği: <10 yıl 1 ay vs >=10 yıl 3 ay). -/
theorem anomaly_gecici10_ten_year_closed_cliff :
    let under10 := computeExecution
      { sentence := .determinate (10 * daysPerYear - 1), offense := .general, offenseDate := ⟨2020, 3, 15⟩,
        gecici10Path := .closedToOpen true }
    let at10 := computeExecution
      { sentence := .determinate (10 * daysPerYear), offense := .general, offenseDate := ⟨2020, 3, 15⟩,
        gecici10Path := .closedToOpen true }
    under10.netPrisonDays = 120 ∧ at10.netPrisonDays = 180 := by
  decide

/-- Örnek 7 (17.08.2026 -> 18.08.2026, 7593/7 md. m. 107/5 ve çocuk kurum kredisi korunumu). -/
theorem anomaly_2026_08_18_law7593_child_cliff :
    let before := computeExecution
      { sentence := .determinate (12 * daysPerYear), offense := .homicideSimple, offenseDate := ⟨2026, 8, 17⟩,
        isChildAtOffense := true, daysCapUnder15 := 2 * daysPerYear }
    let after := computeExecution
      { sentence := .determinate (12 * daysPerYear), offense := .homicideSimple, offenseDate := ⟨2026, 8, 18⟩,
        isChildAtOffense := true, daysCapUnder15 := 2 * daysPerYear }
    let childDsCheck := computeExecution
      { sentence := .determinate (4 * daysPerYear), offense := .general, offenseDate := ⟨2024, 6, 1⟩,
        isChildAtOffense := true, daysCapUnder15 := 365 }
    before.allInPrisonPhysicalDays = 2190 ∧
    after.allInPrisonPhysicalDays = 2920 ∧
    after.allInPrisonPhysicalDays - before.allInPrisonPhysicalDays = 730 ∧
    childDsCheck.netPrisonDays = 183 ∧
    childDsCheck.appliedDsDays = 364 := by
  decide

/-- 3713 Geçici m. 7: Kanundan önceki fiilde m. 17 yasakları uygulanmaz. m. 106/3: çevrilen
    adli para cezasında önce kamuya yararlı iş. -/
theorem infaz_3713_commencement_and_m106_witnesses :
    (singleConditionalReleaseDays .aggravatedLife .terrorism3713 ⟨1990, 6, 1⟩ false true .none).isSome = true ∧
    singleConditionalReleaseDays .aggravatedLife .terrorism3713 ⟨1991, 4, 12⟩ false true .none = none ∧
    isConditionalReleaseBarred (.determinate 3650) .terrorism3713 true true false ⟨1990, 6, 1⟩ = false ∧
    (computeExecution
      { sentence := .convertedFine 365, offense := .general, offenseDate := ⟨2023, 7, 1⟩ }
      ).communityWorkPrecedesImprisonment = true := by
  decide

end TrLaw.Codes.Infaz5275

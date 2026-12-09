/-
  TrLaw/SecondaryTypes.lean
  İkincil mevzuat (Yönetmelik, Tebliğ, Tüzük — `ikincil_mevzuat`) şema tanımları.
  Paralel veri parçaları (`TrLaw/Secondary/Shard0..7.lean`) ve doğrulayıcı modül
  (`TrLaw/Secondary.lean`) bu ortak tipleri paylaşır.
-/

import TrLaw.Schema

namespace TrLaw.Secondary

open TrLaw

/-- İkincil mevzuat belge türü (`ikincil_mevzuat.docs.kind`). -/
inductive SecondaryKind where
  | yonetmelik
  | teblig
  | tuzuk
  deriving DecidableEq, Repr

instance : ToString SecondaryKind where
  toString
    | .yonetmelik => "Yönetmelik"
    | .teblig     => "Tebliğ"
    | .tuzuk      => "Tüzük"

/-- Birincil mevzuata atıf yapan bir ikincil mevzuat belgesinin özeti. -/
structure SecondaryDoc where
  docId : String
  kind  : SecondaryKind
  date  : String
  title : String
  deriving DecidableEq, Repr

/-- İkincil mevzuattan birincil mevzuata (Anayasa / Kanun / KHK / CBK) yönlü atıf kenarı. -/
structure SecondaryEdge where
  docId            : String
  docKind          : SecondaryKind
  secLabel         : String
  target           : ArticleId
  /-- Pasaj bir "Dayanak" maddesi veya "dayanılarak hazırlanmıştır" yetki hükmü mü? -/
  isDayanak        : Bool := false
  /-- Metin atfı açıkça "mülga / yürürlükten kaldırılan" diye niteliyor mu? -/
  explicitMulga    : Bool := false
  /-- Hedef kanun/KHK tarihsel mülga (yerine yenisi gelmiş) bir temel mevzuat mı? -/
  targetSuperseded : Bool := false
  /-- Hedef madde birincil kanunun kısmen mülga tarihsel arşivine taşınmış mı (ör. 5434, 506, 1475)? -/
  targetHistMoved  : Bool := false
  /-- Hedef kanun birincil korpusta mevcut mu (kapsam dışı/eksik kanun ayrımı için)? -/
  targetLawInCorpus : Bool := true
  deriving DecidableEq, Repr

end TrLaw.Secondary

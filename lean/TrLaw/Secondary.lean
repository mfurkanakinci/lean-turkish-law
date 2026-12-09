/-
  TrLaw/Secondary.lean
  İkincil Mevzuat Katmanı (`ikincil_mevzuat` — 9.451 Yönetmelik, Tebliğ, Tüzük /
  278.330 pasajdan kural tabanlı çözümleyici ile GLiNER 2.5 ve ModernBERT çıkarıcılarının
  birleştirilmesiyle elde edilen 23.118 ikincil → birincil atıf kenarı ve 6.276 atıf yapan belge).

  Bu modül:
    1. Tüm 8 paralel ikincil mevzuat parçasını (`Secondary/Shard0..7.lean`) birleştirir,
    2. `lintPrimaryWithSecondary` ile bir birincil kanun maddesi ilga edildiğinde veya
       AYM iptali yürürlüğe girdiğinde etkilenen hem birincil maddeleri hem de ikincil
       mevzuat belgelerini (`dayanak` olanlar öncelikli) deterministik hesaplar,
    3. `secondary_dayanak_subset_affected`, `secondary_temporal_cliff_sound`,
       `secondary_temporal_cliff_monotone` ve somut zamansal sınır teoremlerini
       sıfır `sorry` ve yalnız standart çekirdek aksiyomlarıyla kanıtlar,
    4. `secondary_corpus_stats` ile tüm 21.036 kenarın sağlık sayımını Lean 4 içinde yürütür.
-/

import Std.Data.HashMap
import TrLaw.Schema
import TrLaw.Temporal
import TrLaw.FullCorpus
import TrLaw.SecondaryTypes
import TrLaw.Secondary.Meta
import TrLaw.Secondary.Shard0
import TrLaw.Secondary.Shard1
import TrLaw.Secondary.Shard2
import TrLaw.Secondary.Shard3
import TrLaw.Secondary.Shard4
import TrLaw.Secondary.Shard5
import TrLaw.Secondary.Shard6
import TrLaw.Secondary.Shard7

namespace TrLaw.Secondary

open TrLaw
open TrLaw.Iyuk
open TrLaw.Temporal
open TrLaw.FullCorpus

/-- 8 paralel parçadan birleştirilen tüm atıf yapan ikincil mevzuat belgeleri (5.738 belge). -/
def allSecondaryDocs : Array SecondaryDoc :=
  #[shard0Docs, shard1Docs, shard2Docs, shard3Docs,
    shard4Docs, shard5Docs, shard6Docs, shard7Docs].foldl (· ++ ·) #[]

/-- 8 paralel parçadan birleştirilen tüm ikincil → birincil atıf kenarları (21.036 kenar). -/
def allSecondaryEdges : Array SecondaryEdge :=
  #[shard0Edges, shard1Edges, shard2Edges, shard3Edges,
    shard4Edges, shard5Edges, shard6Edges, shard7Edges].foldl (· ++ ·) #[]

/-! ### Saf Liste Tabanlı Biçimsel Doğrulama ve Zamansal AYM Bağlantısı -/

/-- Belirli bir birincil maddeye (`target`) sessiz (`explicitMulga = false`) atıf yapan
    tüm ikincil mevzuat kenarları. -/
def affectedSecondaryEdges (edges : List SecondaryEdge) (target : ArticleId) : List SecondaryEdge :=
  edges.filter (fun e => !e.explicitMulga && e.target == target)

/-- Belirli bir birincil maddeye doğrudan **dayanak** (`isDayanak = true`) bağıyla
    bağlı olan ikincil mevzuat kenarları. -/
def affectedDayanakEdges (edges : List SecondaryEdge) (target : ArticleId) : List SecondaryEdge :=
  (affectedSecondaryEdges edges target).filter (fun e => e.isDayanak)

/-- İkincil → birincil atfın zamansal (`asOf`) değerlendirme sonucu (`Temporal.lean` bağlantılı). -/
inductive SecondaryRefOutcome where
  | valid
  | brokenRepealed
  | brokenMissing
  | staleSuperseded
  | missingLawOutsideCorpus
  | aymAnnulled
  | aymPending
  | decidedUnpublished (event : AymAnnulmentEvent)
  | deferredAymAnnulment (event : AymAnnulmentEvent)
  | effectiveAymAnnulment (event : AymAnnulmentEvent)
  deriving DecidableEq, Repr

instance : ToString SecondaryRefOutcome where
  toString
    | .valid                    => "VALID"
    | .brokenRepealed           => "BROKEN_REPEALED_TARGET"
    | .brokenMissing            => "BROKEN_MISSING_ARTICLE"
    | .staleSuperseded          => "STALE_SUPERSEDED_LAW"
    | .missingLawOutsideCorpus  => "MISSING_LAW"
    | .aymAnnulled              => "AYM_ANNULLED"
    | .aymPending               => "AYM_PENDING"
    | .decidedUnpublished ev    => s!"DECIDED_UNPUBLISHED({ev.caseNo}, yayım={ev.rgDate})"
    | .deferredAymAnnulment ev  => s!"DEFERRED_AYM_ANNULMENT({ev.caseNo}, yürürlük={ev.effectiveDate})"
    | .effectiveAymAnnulment ev => s!"EFFECTIVE_AYM_ANNULMENT({ev.caseNo}, yürürlük={ev.effectiveDate})"

/-- Sonuç yürürlükteki kırık / iptalli durumu mu gösteriyor? -/
def isSecondaryEdgeBroken : SecondaryRefOutcome → Bool
  | .brokenRepealed          => true
  | .brokenMissing           => true
  | .staleSuperseded         => true
  | .aymAnnulled             => true
  | .effectiveAymAnnulment _ => true
  | _                        => false

/-- Bir ikincil mevzuat kenarının `asOf` tarihindeki deterministik değerlendirmesi. -/
def evalSecondaryEdgeAt
    (g : StatutoryGraph)
    (events : List AymAnnulmentEvent)
    (asOf : SimpleDate)
    (e : SecondaryEdge) : SecondaryRefOutcome :=
  if e.targetSuperseded then
    .staleSuperseded
  else if !e.targetLawInCorpus then
    .missingLawOutsideCorpus
  else if e.targetHistMoved then
    .brokenRepealed
  else
    match g.findNode e.target with
    | none => .brokenMissing
    | some node =>
      let matching := events.filter (fun ev => eventAppliesTo ev e.target none)
      match matching.find? (fun ev => isEventEffectiveAt ev asOf) with
      | some ev => .effectiveAymAnnulment ev
      | none =>
        match matching.find? (fun ev => isEventDeferredAt ev asOf) with
        | some ev => .deferredAymAnnulment ev
        | none =>
          match matching.find? (fun ev => isEventUnpublishedAt ev asOf) with
          | some ev => .decidedUnpublished ev
          | none =>
            match node.status with
            | .repealed    => .brokenRepealed
            | .aymAnnulled => .aymAnnulled
            | .aymPending  => if matching.isEmpty then .aymPending else .valid
            | .active      => .valid

/-! ### Makine-Kanıtlı İkincil Mevzuat Teoremleri (Sıfır `sorry`) -/

/-- Teorem 1 (`secondary_dayanak_subset_affected`):
    Etkilenen dayanak ikincil mevzuatı, etkilenen toplam ikincil mevzuat kümesinin
    alt kümesidir ve her bir öğe hedef maddeye gerçekten `isDayanak = true` ve
    `explicitMulga = false` kenarıyla bağlıdır. -/
theorem secondary_dayanak_subset_affected
    (edges : List SecondaryEdge) (target : ArticleId) (e : SecondaryEdge)
    (h : e ∈ affectedDayanakEdges edges target) :
    e ∈ affectedSecondaryEdges edges target ∧
    e.isDayanak = true ∧
    e.target = target ∧
    e.explicitMulga = false := by
  unfold affectedDayanakEdges at h
  rw [List.mem_filter] at h
  rcases h with ⟨hAff, hDay⟩
  refine ⟨hAff, hDay, ?_, ?_⟩
  · unfold affectedSecondaryEdges at hAff
    rw [List.mem_filter] at hAff
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hAff
    exact hAff.2.2
  · unfold affectedSecondaryEdges at hAff
    rw [List.mem_filter] at hAff
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hAff
    exact hAff.2.1

/-- Dayanak etkilenen sayısı asla toplam etkilenen ikincil mevzuat sayısını aşamaz. -/
theorem secondary_dayanak_count_le_affected
    (edges : List SecondaryEdge) (target : ArticleId) :
    (affectedDayanakEdges edges target).length ≤ (affectedSecondaryEdges edges target).length := by
  unfold affectedDayanakEdges
  exact List.length_filter_le _ _

private theorem find?_isSome_of_exists {α : Type} {p : α → Bool} {xs : List α}
    (h : ∃ x ∈ xs, p x = true) :
    ∃ y, xs.find? p = some y ∧ p y = true := by
  induction xs with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    simp at hmem
  | cons a rest ih =>
    simp only [List.find?_cons]
    cases hpa : p a with
    | true =>
      exact ⟨a, rfl, hpa⟩
    | false =>
      apply ih
      rcases h with ⟨x, hmem, hpx⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · rw [hpa] at hpx; exact absurd hpx (by decide)
      · exact ⟨x, hrest, hpx⟩

/-- Teorem 2 (`secondary_temporal_cliff_sound`):
    Birincil korpustaki bir madde (`e.target`) hakkında tam-madde AYM iptali
    (`ev.fikra = none`) `asOf` tarihinde yürürlüğe girdiğinde (`isEventEffectiveAt ev asOf = true`),
    o maddeye dayanan/atıf yapan ikincil mevzuat kenarının durumu deterministik biçimde
    `.effectiveAymAnnulment` (ve dolayısıyla `isSecondaryEdgeBroken = true`) olur. -/
theorem secondary_temporal_cliff_sound
    (g : StatutoryGraph) (events : List AymAnnulmentEvent) (asOf : SimpleDate)
    (e : SecondaryEdge) (node : ArticleNode) (ev : AymAnnulmentEvent)
    (hNotSup : e.targetSuperseded = false)
    (hInCorp : e.targetLawInCorpus = true)
    (hNotHM  : e.targetHistMoved = false)
    (hNode   : g.findNode e.target = some node)
    (hEvMem  : ev ∈ events)
    (hEvTgt  : ev.target = e.target)
    (hEvFull : ev.fikra = none)
    (hEff    : isEventEffectiveAt ev asOf = true) :
    ∃ ev', evalSecondaryEdgeAt g events asOf e = .effectiveAymAnnulment ev' ∧
      isEventEffectiveAt ev' asOf = true ∧
      isSecondaryEdgeBroken (evalSecondaryEdgeAt g events asOf e) = true := by
  have hApp : eventAppliesTo ev e.target none = true := by
    simp [eventAppliesTo, hEvTgt, hEvFull]
  have hInMatch : ev ∈ events.filter (fun x => eventAppliesTo x e.target none) := by
    rw [List.mem_filter]
    exact ⟨hEvMem, hApp⟩
  have hFound := find?_isSome_of_exists (p := fun x => isEventEffectiveAt x asOf) ⟨ev, hInMatch, hEff⟩
  rcases hFound with ⟨ev', hFind, hEff'⟩
  refine ⟨ev', ?_, hEff', ?_⟩
  · unfold evalSecondaryEdgeAt
    simp [hNotSup, hInCorp, hNotHM, hNode, hFind]
  · unfold evalSecondaryEdgeAt
    simp [hNotSup, hInCorp, hNotHM, hNode, hFind, isSecondaryEdgeBroken]

/-- Teorem 3 (`secondary_temporal_cliff_monotone`):
    Bir ikincil mevzuat kenarının dayandığı birincil maddedeki AYM iptali `d₁` tarihinde
    yürürlüğe girdiyse, daha sonraki her `d₂` tarihinde de (`toEpochDay d₁ ≤ toEpochDay d₂`)
    kenar kırık/iptalli kalmaya devam eder. -/
theorem secondary_temporal_cliff_monotone
    (g : StatutoryGraph) (events : List AymAnnulmentEvent) (d₁ d₂ : SimpleDate)
    (e : SecondaryEdge) (node : ArticleNode) (ev : AymAnnulmentEvent)
    (hNotSup : e.targetSuperseded = false)
    (hInCorp : e.targetLawInCorpus = true)
    (hNotHM  : e.targetHistMoved = false)
    (hNode   : g.findNode e.target = some node)
    (hEvMem  : ev ∈ events)
    (hEvTgt  : ev.target = e.target)
    (hEvFull : ev.fikra = none)
    (hEff₁   : isEventEffectiveAt ev d₁ = true)
    (hLe     : toEpochDay d₁ ≤ toEpochDay d₂) :
    isSecondaryEdgeBroken (evalSecondaryEdgeAt g events d₂ e) = true := by
  have hEff₂ : isEventEffectiveAt ev d₂ = true :=
    effective_annulment_monotone ev d₁ d₂ hEff₁ hLe
  rcases secondary_temporal_cliff_sound g events d₂ e node ev
    hNotSup hInCorp hNotHM hNode hEvMem hEvTgt hEvFull hEff₂ with ⟨_, _, _, hBrk⟩
  exact hBrk

/-! ### Gerçek İkincil Mevzuat Vakaları Üzerinde Somut Kanıtlar (`by decide`) -/

/-- `yon:103498` (Resmî İlan ve Reklam Yönetmeliği, 2023, m. 77) → `2942:madde:10:` (AYM E.2025/190, K.2026/38). -/
def edgeSecResmiIlan_2942_10 : SecondaryEdge :=
  ⟨"yon:103498", .yonetmelik, "77", idKam2942_10t, false, false, false, false, true⟩

/-- 2027-02-20'de henüz ertelenmiş (kırık değil); 2027-02-21'de yürürlüğe girmiş AYM iptali (kırık!). -/
theorem secondary_2942_m10_cliff_boundary :
    evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 20⟩ edgeSecResmiIlan_2942_10
      = .deferredAymAnnulment evKam2942_10 ∧
    isSecondaryEdgeBroken
      (evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 20⟩ edgeSecResmiIlan_2942_10)
      = false ∧
    evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 21⟩ edgeSecResmiIlan_2942_10
      = .effectiveAymAnnulment evKam2942_10 ∧
    isSecondaryEdgeBroken
      (evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 21⟩ edgeSecResmiIlan_2942_10)
      = true := by
  decide

/-- Gerçek `khk-375:ek:31:` AYM tam iptali üzerine 2 ikincil yönetmelik (1 dayanak + 1 gövde). -/
def spotlightSecondaryKhk375 : List SecondaryEdge := [
  ⟨"yon:105350", .yonetmelik, "2", ⟨"khk-375", .ek, 31, ""⟩, true,  false, false, false, true⟩,
  ⟨"yon:105456", .yonetmelik, "17", ⟨"khk-375", .ek, 31, ""⟩, false, false, false, false, true⟩
]

theorem secondary_spotlight_dayanak_verified :
    (affectedSecondaryEdges spotlightSecondaryKhk375 ⟨"khk-375", .ek, 31, ""⟩).length = 2 ∧
    (affectedDayanakEdges spotlightSecondaryKhk375 ⟨"khk-375", .ek, 31, ""⟩).length = 1 := by
  decide

/-! ### O(1) Tam Korpus İkincil Mevzuat İndeksi ve Birleşik Etki Linteri -/

structure FastSecondaryIndex where
  docMap      : Std.HashMap String SecondaryDoc
  reverseDeps : Std.HashMap String (Array SecondaryEdge)
  totalDocs   : Nat
  totalEdges  : Nat

def buildFastSecondaryIndex : FastSecondaryIndex := Id.run do
  let mut dm : Std.HashMap String SecondaryDoc := {}
  for d in allSecondaryDocs do
    dm := dm.insert d.docId d
  let mut rdeps : Std.HashMap String (Array SecondaryEdge) := {}
  for e in allSecondaryEdges do
    if !e.explicitMulga then
      let k := toString e.target
      let cur := rdeps.getD k #[]
      rdeps := rdeps.insert k (cur.push e)
  return {
    docMap      := dm
    reverseDeps := rdeps
    totalDocs   := allSecondaryDocs.size
    totalEdges  := allSecondaryEdges.size
  }

/-- Etkilenen tek bir ikincil mevzuat belgesi satırı (`dayanak` bayrağıyla). -/
structure AffectedSecondaryItem where
  docId     : String
  docKind   : SecondaryKind
  docDate   : String
  docTitle  : String
  secLabel  : String
  target    : ArticleId
  isDayanak : Bool
  deriving Repr, DecidableEq

/-- Birincil madde ilga/iptalinin hem birincil hem ikincil mevzuat üzerindeki birleşik etki raporu. -/
structure PrimaryWithSecondaryLintReport where
  primaryReport      : FastLintReport
  affectedSecondary  : Array AffectedSecondaryItem
  dayanakCount       : Nat
  affectedYonetmelik : Nat
  affectedTeblig     : Nat
  affectedTuzuk      : Nat
  safeWithSecondary  : Bool
  deriving Repr

/-- Bir veya daha fazla birincil madde ilga/iptal edildiğinde etkilenen HEM birincil
    maddeleri HEM ikincil mevzuatı (dayanak yönetmelik/tebliğ/tüzükleri öncelikli sıralayarak)
    deterministik olarak hesaplar. -/
def lintPrimaryWithSecondary
    (pIdx : FastCorpusIndex)
    (sIdx : FastSecondaryIndex)
    (targetIds : Array String) : PrimaryWithSecondaryLintReport := Id.run do
  let pRep := lintRepealsFast pIdx targetIds
  let mut dayItems : Array AffectedSecondaryItem := #[]
  let mut bodyItems : Array AffectedSecondaryItem := #[]
  let mut seenDocTarget : Std.HashMap String Bool := {}
  for tid in targetIds do
    let edges := sIdx.reverseDeps.getD tid #[]
    for e in edges do
      let key := s!"{e.docId}->{tid}"
      if !seenDocTarget.contains key then
        seenDocTarget := seenDocTarget.insert key true
        let (title, dateStr) :=
          match sIdx.docMap[e.docId]? with
          | some d => (d.title, d.date)
          | none   => (e.docId, "")
        let item : AffectedSecondaryItem := {
          docId     := e.docId
          docKind   := e.docKind
          docDate   := dateStr
          docTitle  := title
          secLabel  := e.secLabel
          target    := e.target
          isDayanak := e.isDayanak
        }
        if e.isDayanak then
          dayItems := dayItems.push item
        else
          bodyItems := bodyItems.push item
  let combined := dayItems ++ bodyItems
  let mut nYon := 0
  let mut nTeb := 0
  let mut nTuz := 0
  for it in combined do
    match it.docKind with
    | .yonetmelik => nYon := nYon + 1
    | .teblig     => nTeb := nTeb + 1
    | .tuzuk      => nTuz := nTuz + 1
  return {
    primaryReport      := pRep
    affectedSecondary  := combined
    dayanakCount       := dayItems.size
    affectedYonetmelik := nYon
    affectedTeblig     := nTeb
    affectedTuzuk      := nTuz
    safeWithSecondary  := pRep.safe && combined.isEmpty
  }

/-- Derlenmiş tüm 21.036 ikincil mevzuat kenarının Lean 4 içindeki tam denetim sayımı. -/
structure SecondaryAuditCounts where
  totalDocsInDb          : Nat
  totalPassagesInDb      : Nat
  citingDocsCompiled     : Nat
  edgesTotal             : Nat
  edgesUnack             : Nat
  edgesDayanak           : Nat
  edgesValid             : Nat
  edgesBrokenRepealed    : Nat
  edgesBrokenMissing     : Nat
  edgesStaleSuperseded   : Nat
  edgesAymAnnulled       : Nat
  edgesAymPending        : Nat
  edgesMissingLaw        : Nat
  dayanakValid           : Nat
  dayanakBrokenRepealed  : Nat
  dayanakBrokenMissing   : Nat
  dayanakStaleSuperseded : Nat
  dayanakAymAnnulled     : Nat
  dayanakAymPending      : Nat
  dayanakMissingLaw      : Nat
  yonetmelikEdgesUnack   : Nat
  tebligEdgesUnack       : Nat
  tuzukEdgesUnack        : Nat
  deriving Repr

/-- Lean 4 ikilisi içinde derlenmiş tüm 21.036 ikincil kenarı 35.025 birincil madde
    düğümüne karşı doğrulayarak kesin denetim istatistiklerini hesaplar. -/
def secondary_corpus_stats (pIdx : FastCorpusIndex) : SecondaryAuditCounts := Id.run do
  let mut unack := 0
  let mut dayTot := 0
  let mut eVal := 0; let mut eRep := 0; let mut eMiss := 0
  let mut eStale := 0; let mut eAymA := 0; let mut eAymP := 0; let mut eMissLaw := 0
  let mut dVal := 0; let mut dRep := 0; let mut dMiss := 0
  let mut dStale := 0; let mut dAymA := 0; let mut dAymP := 0; let mut dMissLaw := 0
  let mut kYon := 0; let mut kTeb := 0; let mut kTuz := 0
  for e in allSecondaryEdges do
    if !e.explicitMulga then
      unack := unack + 1
      match e.docKind with
      | .yonetmelik => kYon := kYon + 1
      | .teblig     => kTeb := kTeb + 1
      | .tuzuk      => kTuz := kTuz + 1
      if e.isDayanak then dayTot := dayTot + 1
      if e.targetSuperseded then
        eStale := eStale + 1
        if e.isDayanak then dStale := dStale + 1
      else if !e.targetLawInCorpus then
        eMissLaw := eMissLaw + 1
        if e.isDayanak then dMissLaw := dMissLaw + 1
      else if e.targetHistMoved then
        eRep := eRep + 1
        if e.isDayanak then dRep := dRep + 1
      else
        match pIdx.nodeMap[toString e.target]? with
        | none =>
          eMiss := eMiss + 1
          if e.isDayanak then dMiss := dMiss + 1
        | some tn =>
          match tn.status with
          | .active =>
            eVal := eVal + 1
            if e.isDayanak then dVal := dVal + 1
          | .repealed =>
            eRep := eRep + 1
            if e.isDayanak then dRep := dRep + 1
          | .aymAnnulled =>
            eAymA := eAymA + 1
            if e.isDayanak then dAymA := dAymA + 1
          | .aymPending =>
            eAymP := eAymP + 1
            if e.isDayanak then dAymP := dAymP + 1
  return {
    totalDocsInDb          := secondaryCorpusMeta.totalDocsInDb
    totalPassagesInDb      := secondaryCorpusMeta.totalPassagesInDb
    citingDocsCompiled     := allSecondaryDocs.size
    edgesTotal             := allSecondaryEdges.size
    edgesUnack             := unack
    edgesDayanak           := dayTot
    edgesValid             := eVal
    edgesBrokenRepealed    := eRep
    edgesBrokenMissing     := eMiss
    edgesStaleSuperseded   := eStale
    edgesAymAnnulled       := eAymA
    edgesAymPending        := eAymP
    edgesMissingLaw        := eMissLaw
    dayanakValid           := dVal
    dayanakBrokenRepealed  := dRep
    dayanakBrokenMissing   := dMiss
    dayanakStaleSuperseded := dStale
    dayanakAymAnnulled     := dAymA
    dayanakAymPending      := dAymP
    dayanakMissingLaw      := dMissLaw
    yonetmelikEdgesUnack   := kYon
    tebligEdgesUnack       := kTeb
    tuzukEdgesUnack        := kTuz
  }

end TrLaw.Secondary

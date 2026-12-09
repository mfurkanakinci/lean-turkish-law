/-
  TrLaw/Temporal.lean
  Fıkra-düzeyli ve yürürlük tarihine (`as_of`) duyarlı atıf & AYM iptal doğrulayıcısı.

  ADV-046 çözümü:
    - Kırık atıf (`brokenDangling` / `brokenRepealed`), yürürlüğü ertelenmiş AYM iptali
      (`deferredAymAnnulment`) ve yürürlüğe girmiş AYM iptali (`effectiveAymAnnulment`)
      tek Boolean'da birleştirilmez; ayrı cebirsel tiplerle ayrıştırılır.
    - Değerlendirme hem `asOf : SimpleDate` tarihini hem de `e.citedFikra : Option Nat`
      fıkra bilgisini kullanır; komşu fıkra iptalinden etkilenmez.
    - Diğer mevzuat değişiklikleri (`AmendmentEvent`) AYM iptal olaylarından ayrı kaydedilir.
    - Sınır testi: CBK 4 m. 52(4), AYM E. 2024/62, K. 2024/130 (karar 27.06.2024,
      RG 32744 / 06.12.2024, 9 ay erteleme → 06.09.2025) üzerinde 05.09.2025 vs
      06.09.2025 ve komşu kontrol CBK 4 m. 52(3) sıfır `sorry` ile kanıtlanır.
-/

import TrLaw.Schema
import TrLaw.ExecutablePilot

namespace TrLaw.Temporal

open TrLaw
open TrLaw.Iyuk

/-- Bir AYM iptal kararının fıkra-düzeyli zamansal olay kaydı. -/
structure AymAnnulmentEvent where
  target        : ArticleId
  /-- `none`: tüm madde iptali; `some k`: yalnız k'ncı fıkra iptali. -/
  fikra         : Option Nat
  caseNo        : String
  decisionDate  : SimpleDate
  rgNo          : Nat
  rgDate        : SimpleDate
  /-- Erteleme süresi sonunda iptalin yürürlüğe girdiği tarih. -/
  effectiveDate : SimpleDate
  note          : String := ""
  deriving DecidableEq, Repr

/-- AYM iptali dışındaki mevzuat değişiklik kaydı (ayrı kayıt; ADV-046). -/
structure AmendmentEvent where
  target        : ArticleId
  fikra         : Option Nat
  amendingLaw   : String
  amendingDate  : SimpleDate
  summary       : String
  deriving DecidableEq, Repr

/-- Tarihli ve fıkra-düzeyli atıf değerlendirme sonucu (ayrı çıktılar). -/
inductive TemporalRefOutcome where
  | valid
  | brokenDangling
  | brokenRepealed
  | brokenParagraph
  | staleSuperseded
  | decidedUnpublished (event : AymAnnulmentEvent)
  | deferredAymAnnulment (event : AymAnnulmentEvent)
  | effectiveAymAnnulment (event : AymAnnulmentEvent)
  deriving DecidableEq, Repr

instance : ToString TemporalRefOutcome where
  toString
    | .valid                    => "VALID"
    | .brokenDangling           => "BROKEN_DANGLING"
    | .brokenRepealed           => "BROKEN_REPEALED"
    | .brokenParagraph          => "BROKEN_PARAGRAPH"
    | .staleSuperseded          => "STALE_SUPERSEDED"
    | .decidedUnpublished ev    => s!"DECIDED_UNPUBLISHED({ev.caseNo}, yayım={ev.rgDate})"
    | .deferredAymAnnulment ev  => s!"DEFERRED_AYM_ANNULMENT({ev.caseNo}, yürürlük={ev.effectiveDate})"
    | .effectiveAymAnnulment ev => s!"EFFECTIVE_AYM_ANNULMENT({ev.caseNo}, yürürlük={ev.effectiveDate})"

/-- Tarih karşılaştırması (`d₁ ≤ d₂`). -/
def dateLe (d₁ d₂ : SimpleDate) : Bool :=
  toEpochDay d₁ ≤ toEpochDay d₂

/-- Tarih kesin küçüklüğü (`d₁ < d₂`). -/
def dateLt (d₁ d₂ : SimpleDate) : Bool :=
  toEpochDay d₁ < toEpochDay d₂

/-- Bir AYM iptal olayı belirli bir `(target, citedFikra)` atfını kapsar mı?
    - `ev.fikra = none` (tam madde iptali): maddenin tümüne ve her fıkrasına uygulanır.
    - `ev.fikra = some k`: yalnız `citedFikra = some k` atfına uygulanır; komşu
      `some j` (`j ≠ k`) fıkralarına bulaşmaz. -/
def eventAppliesTo (ev : AymAnnulmentEvent) (target : ArticleId) (citedFikra : Option Nat) : Bool :=
  ev.target == target &&
  match ev.fikra, citedFikra with
  | none, _           => true
  | some k, some c    => k == c
  | some _, none      => false

/-- İptal olayı `asOf` tarihinde yürürlüğe girmiş mi? -/
def isEventEffectiveAt (ev : AymAnnulmentEvent) (asOf : SimpleDate) : Bool :=
  dateLe ev.effectiveDate asOf

def isEventUnpublishedAt (ev : AymAnnulmentEvent) (asOf : SimpleDate) : Bool :=
  dateLe ev.decisionDate asOf && dateLt asOf ev.rgDate

/-- Yayım günü dahil, yürürlük günü hariç erteleme dönemi. -/
def isEventDeferredAt (ev : AymAnnulmentEvent) (asOf : SimpleDate) : Bool :=
  dateLe ev.rgDate asOf && dateLt asOf ev.effectiveDate

/-- Tarihsel atfın hedefte çözülüp çözülmediği (maddenin arşivde varlığı). -/
def historicalRefResolves (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  (g.findNode e.target).isSome

/-- Tek bir atıf kenarının belirli bir `asOf` tarihindeki fıkra-duyarlı değerlendirmesi. -/
def evalEdgeAt
    (g : StatutoryGraph)
    (events : List AymAnnulmentEvent)
    (asOf : SimpleDate)
    (e : CitationEdge) : TemporalRefOutcome :=
  if e.targetSuperseded then
    .staleSuperseded
  else
    match g.findNode e.target with
    | none => .brokenDangling
    | some node =>
      -- Önce yürürlüğe girmiş AYM iptali, sonra ertelenmiş AYM iptali kontrol edilir
      let matching := events.filter (fun ev => eventAppliesTo ev e.target e.citedFikra)
      match matching.find? (fun ev => isEventEffectiveAt ev asOf) with
      | some ev => .effectiveAymAnnulment ev
      | none =>
        match matching.find? (fun ev => isEventDeferredAt ev asOf) with
        | some ev => .deferredAymAnnulment ev
        | none =>
          match matching.find? (fun ev => isEventUnpublishedAt ev asOf) with
          | some ev => .decidedUnpublished ev
          | none =>
            if node.status == .repealed then
              .brokenRepealed
            else
              match e.citedFikra with
              | some k =>
                if node.paragraphCount > 0 && k > node.paragraphCount then
                  .brokenParagraph
                else
                  .valid
              | none => .valid

/-! ### Genel Zamansal ve Fıkra İzolasyon Teoremleri (Sıfır `sorry`) -/

/-- Yürürlüğe girmiş bir AYM iptali daha sonraki her tarihte de yürürlüktedir (monotonluk). -/
theorem effective_annulment_monotone (ev : AymAnnulmentEvent) (d₁ d₂ : SimpleDate)
    (hEff : isEventEffectiveAt ev d₁ = true)
    (hLe  : toEpochDay d₁ ≤ toEpochDay d₂) :
    isEventEffectiveAt ev d₂ = true := by
  simp only [isEventEffectiveAt, dateLe, decide_eq_true_eq] at hEff ⊢
  exact Nat.le_trans hEff hLe

/-- Yürürlük tarihinden önceki (yayım günü ve sonrası) her tarihte iptal ertelenmiştir, yürürlükte değildir. -/
theorem deferred_not_effective (ev : AymAnnulmentEvent) (d : SimpleDate)
    (hPub : toEpochDay ev.rgDate ≤ toEpochDay d)
    (hLt  : toEpochDay d < toEpochDay ev.effectiveDate) :
    isEventDeferredAt ev d = true ∧ isEventEffectiveAt ev d = false := by
  constructor
  · unfold isEventDeferredAt dateLe dateLt
    rw [decide_eq_true hPub, decide_eq_true hLt]
    rfl
  · exact decide_eq_false (Nat.not_le_of_lt hLt)

/-- Komşu fıkra izolasyonu: Yalnız k₁ fıkrasını iptal eden bir AYM kararı, k₂ ≠ k₁
    fıkrasına yapılan atfa ASLA uygulanmaz. -/
theorem neighbor_fikra_isolated (ev : AymAnnulmentEvent) (aid : ArticleId) (k₁ k₂ : Nat)
    (hFikra : ev.fikra = some k₁)
    (hNe    : k₁ ≠ k₂) :
    eventAppliesTo ev aid (some k₂) = false := by
  simp only [eventAppliesTo, hFikra, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  right
  exact hNe

/-! ### ADV-046 Sınır Testi: CBK 4 m. 52(4) ve Komşu Kontrol CBK 4 m. 52(3) -/

def idCbk4_52 : ArticleId := ⟨"cbk-4", .madde, 52, ""⟩
def idTestCaller : ArticleId := ⟨"test-ref", .madde, 1, ""⟩
def idMissing999 : ArticleId := ⟨"cbk-4", .madde, 999, ""⟩
def idKam2942_10t : ArticleId := ⟨"2942", .madde, 10, ""⟩

/-- AYM E. 2024/62, K. 2024/130 — CBK 4 m. 52(4) iptali (karar 27.06.2024,
    RG 32744 / 06.12.2024, 9 ay erteleme → yürürlük 06.09.2025). -/
def evCbk4_52_4 : AymAnnulmentEvent := {
  target        := idCbk4_52
  fikra         := some 4
  caseNo        := "E.2024/62, K.2024/130"
  decisionDate  := ⟨2024, 6, 27⟩
  rgNo          := 32744
  rgDate        := ⟨2024, 12, 6⟩
  effectiveDate := ⟨2025, 9, 6⟩
  note          := "CBK 4 m. 52(4) — 9 ay ertelemeli fıkra iptali"
}

/-- AYM E. 2025/190, K. 2026/38 — 2942 sayılı Kamulaştırma K. m. 10 bekleyen kısmi iptali.
    Karar yalnız 8. fıkradaki "Tescil hükmü kesin olup" ibaresini iptal eder. AYM kayıt verisi
    fıkra/ibare taşımadığı için olay `fikra := none` ile madde düzeyinde, ihtiyatlı işaret olarak
    modellenir; bu, maddenin tamamının iptal edildiği anlamına gelmez. -/
def evKam2942_10 : AymAnnulmentEvent := {
  target        := idKam2942_10t
  fikra         := none
  caseNo        := "E.2025/190, K.2026/38"
  decisionDate  := ⟨2026, 2, 12⟩
  rgNo          := 33260
  rgDate        := ⟨2026, 5, 21⟩
  effectiveDate := ⟨2027, 2, 21⟩
  note          := "2942 m. 10/8 ibare iptali — 9 ay erteleme, madde düzeyinde ihtiyatlı işaret"
}

/-- CBK 4 m. 52 üzerindeki AYM dışı mevzuat değişikliği (ayrı kayıt — ADV-046). -/
def cbk4_52_amendments : List AmendmentEvent := [
  { target       := idCbk4_52
    fikra        := some 2
    amendingLaw  := "103 sayılı CK m. 15"
    amendingDate := ⟨2022, 6, 8⟩
    summary      := "CBK 4 m. 52(2)/(j) bendi değişikliği (AYM iptalinden ayrı kayıt)" }
]

def temporalAymRegistry : List AymAnnulmentEvent :=
  [evCbk4_52_4, evKam2942_10]

def edgeCbk4_52_f4 : CitationEdge :=
  ⟨idTestCaller, idCbk4_52, .cbk, false, false, some 4⟩

def edgeCbk4_52_f3_control : CitationEdge :=
  ⟨idTestCaller, idCbk4_52, .cbk, false, false, some 3⟩

def edgeCbk4_dangling : CitationEdge :=
  ⟨idTestCaller, idMissing999, .cbk, false, false, none⟩

def edgeKam2942_10_ref : CitationEdge :=
  ⟨⟨"2942", .madde, 8, ""⟩, idKam2942_10t, .kanun, false, false, none⟩

/-- CBK 4 m. 52 (4 fıkralı) ve 2942 m. 10 içeren zamansal sınır test grafı. -/
def adv046BoundaryGraph : StatutoryGraph := {
  nodes := [
    ⟨idTestCaller, .kanun, .active, 1⟩,
    ⟨idCbk4_52, .cbk, .active, 4⟩,
    ⟨⟨"2942", .madde, 8, ""⟩, .kanun, .active, 5⟩,
    ⟨idKam2942_10t, .kanun, .aymPending, 9⟩
  ]
  edges := [edgeCbk4_52_f4, edgeCbk4_52_f3_control, edgeCbk4_dangling, edgeKam2942_10_ref]
}

/-- 05.09.2025 ve 06.09.2025 tarihlerinin ikisinde de CBK 4 m. 52 tarihsel atfı çözülebilir. -/
theorem cbk4_m52_resolves_historically :
    historicalRefResolves adv046BoundaryGraph edgeCbk4_52_f4 = true := by
  decide

theorem cbk4_m52_publication_2024_12_06 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2024, 12, 6⟩ edgeCbk4_52_f4
      = .deferredAymAnnulment evCbk4_52_4 ∧
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2024, 12, 6⟩ edgeCbk4_52_f3_control
      = .valid := by decide

theorem cbk4_m52_publication_2024_12_05 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2024, 12, 5⟩ edgeCbk4_52_f4
      = .decidedUnpublished evCbk4_52_4 ∧
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2024, 12, 5⟩ edgeCbk4_52_f3_control
      = .valid := by decide

/-- 05.09.2025 (yürürlükten 1 gün önce): CBK 4 m. 52(4) iptali henüz ertelenmiştir. -/
theorem cbk4_m52_f4_deferred_on_2025_09_05 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2025, 9, 5⟩ edgeCbk4_52_f4
      = .deferredAymAnnulment evCbk4_52_4 := by
  decide

/-- 06.09.2025 (9 ay doldu): CBK 4 m. 52(4) iptali yürürlüğe girmiştir. -/
theorem cbk4_m52_f4_effective_on_2025_09_06 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2025, 9, 6⟩ edgeCbk4_52_f4
      = .effectiveAymAnnulment evCbk4_52_4 := by
  decide

/-- Komşu kontrol CBK 4 m. 52(3): 05.09.2025 tarihinde geçerlidir. -/
theorem cbk4_m52_f3_control_valid_on_2025_09_05 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2025, 9, 5⟩ edgeCbk4_52_f3_control
      = .valid := by
  decide

/-- Komşu kontrol CBK 4 m. 52(3): 06.09.2025 tarihinde de geçerlidir (fıkra 4 iptali bulaşmaz). -/
theorem cbk4_m52_f3_control_valid_on_2025_09_06 :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2025, 9, 6⟩ edgeCbk4_52_f3_control
      = .valid := by
  decide

/-- Kırık (var olmayan madde) atfı her iki AYM çıktısından ayrı `.brokenDangling` döner. -/
theorem cbk4_dangling_distinct_from_aym :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2025, 9, 6⟩ edgeCbk4_dangling
      = .brokenDangling := by
  decide

/-- Kamulaştırma 2942 m. 10: 20.02.2027'de ertelenmiş, 21.02.2027'de yürürlüğe girmiş iptal. -/
theorem kam2942_m10_cliff_boundary :
    evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 20⟩ edgeKam2942_10_ref
      = .deferredAymAnnulment evKam2942_10
    ∧ evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 21⟩ edgeKam2942_10_ref
      = .effectiveAymAnnulment evKam2942_10 := by
  decide

end TrLaw.Temporal

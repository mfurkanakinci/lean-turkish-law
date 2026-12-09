/-
  TrLaw/ParagraphImpact.lean
  Fıkra-düzeyinde mevzuat değişiklik etkisi sınıflandırıcısı ve tamlık teoremleri.

  Bir maddenin yalnız k'ncı fıkrası değiştiğinde veya iptal edildiğinde o maddeye
  atıf yapan yürürlükteki kenarları üç ayrık sınıfa böler:
    1. `directTarget`          : Açıkça k'ncı fıkrayı gösteren atıflar (doğrudan etkilenir).
    2. `generalArticleReview`  : Fıkra belirtmeden maddeye atıf yapanlar (metinden incelenir).
    3. `unaffectedNeighborFikra`: Açıkça başka bir fıkrayı (j ≠ k) gösterenler (etkilenmez).

  Tüm sınıflandırma ve bölümleme tamlığı teoremleri sıfır `sorry` ile kanıtlanmıştır.
-/

import TrLaw.Schema

namespace TrLaw.ParagraphImpact

open TrLaw

/-- Fıkra bazlı değişiklik etkisi sınıfı. -/
inductive FikraImpactKind where
  | directTarget
  | generalArticleReview
  | unaffectedNeighborFikra
  deriving DecidableEq, Repr

instance : ToString FikraImpactKind where
  toString
    | .directTarget            => "DIRECT_TARGET"
    | .generalArticleReview    => "GENERAL_ARTICLE_REVIEW"
    | .unaffectedNeighborFikra => "UNAFFECTED_NEIGHBOR_FIKRA"

/-- Tek bir atıf kenarını `(target, changedFikra)` değişikliğine göre sınıflandırır. -/
def classifyFikraImpact
    (target : ArticleId)
    (changedFikra : Nat)
    (e : CitationEdge) : Option FikraImpactKind :=
  if e.target == target then
    match e.citedFikra with
    | some k => if k == changedFikra then some .directTarget else some .unaffectedNeighborFikra
    | none   => some .generalArticleReview
  else
    none

/-- Bir madde ve fıkra değişikliğinin üçlü etki özeti. -/
structure FikraImpactSummary where
  direct             : List CitationEdge
  generalReview      : List CitationEdge
  neighborUnaffected : List CitationEdge
  deriving Repr

/-- Verilen kenar listesini `(target, changedFikra)` değişikliğine göre üç kovaya ayırır. -/
def analyzeFikraImpact
    (edges : List CitationEdge)
    (target : ArticleId)
    (changedFikra : Nat) : FikraImpactSummary :=
  let onTarget := edges.filter (fun e => e.target == target)
  { direct := onTarget.filter (fun e =>
      classifyFikraImpact target changedFikra e == some .directTarget)
    generalReview := onTarget.filter (fun e =>
      classifyFikraImpact target changedFikra e == some .generalArticleReview)
    neighborUnaffected := onTarget.filter (fun e =>
      classifyFikraImpact target changedFikra e == some .unaffectedNeighborFikra) }

/-! ### Genel Fıkra Etkisi ve Tamlık Teoremleri (Sıfır `sorry`) -/

/-- Hedef fıkrayı açıkça gösteren bir atıf her zaman `.directTarget` olarak işaretlenir. -/
theorem direct_fikra_always_flagged
    (target : ArticleId) (k : Nat) (e : CitationEdge)
    (hTgt : e.target = target)
    (hFik : e.citedFikra = some k) :
    classifyFikraImpact target k e = some .directTarget := by
  simp [classifyFikraImpact, hTgt, hFik]

/-- Komşu fıkra izolasyonu: Farklı bir j ≠ k fıkrasını gösteren atıf, k'ncı fıkra
    değişikliğinde ASLA doğrudan etkilenenler arasına girmez. -/
theorem neighbor_fikra_never_direct
    (target : ArticleId) (k j : Nat) (e : CitationEdge)
    (hTgt : e.target = target)
    (hFik : e.citedFikra = some j)
    (hNe  : j ≠ k) :
    classifyFikraImpact target k e = some .unaffectedNeighborFikra := by
  have hbeq : (j == k) = false := beq_false_of_ne hNe
  simp [classifyFikraImpact, hTgt, hFik, hbeq]

/-- Fıkra belirtmeden maddeye yapılan genel atıf sessizce elenmez; daima
    `.generalArticleReview` olarak raporlanır. -/
theorem general_ref_needs_review
    (target : ArticleId) (k : Nat) (e : CitationEdge)
    (hTgt : e.target = target)
    (hFik : e.citedFikra = none) :
    classifyFikraImpact target k e = some .generalArticleReview := by
  simp [classifyFikraImpact, hTgt, hFik]

private theorem three_way_partition_on_target
    (ys : List CitationEdge) (target : ArticleId) (k : Nat)
    (hAll : ∀ e ∈ ys, e.target = target) :
    (ys.filter (fun e => classifyFikraImpact target k e == some .directTarget)).length
    + (ys.filter (fun e => classifyFikraImpact target k e == some .generalArticleReview)).length
    + (ys.filter (fun e => classifyFikraImpact target k e == some .unaffectedNeighborFikra)).length
    = ys.length := by
  induction ys with
  | nil => rfl
  | cons e rest ih =>
    have hHead : e.target = target := hAll e (List.mem_cons_self ..)
    have hTail : ∀ x ∈ rest, x.target = target := fun x hx => hAll x (List.mem_cons_of_mem _ hx)
    have hRec := ih hTail
    cases hf : e.citedFikra with
    | none =>
      have hc : classifyFikraImpact target k e = some .generalArticleReview :=
        general_ref_needs_review target k e hHead hf
      simp [hc]
      omega
    | some j =>
      by_cases hjk : j = k
      · subst hjk
        have hc : classifyFikraImpact target j e = some .directTarget :=
          direct_fikra_always_flagged target j e hHead hf
        simp [hc]
        omega
      · have hc : classifyFikraImpact target k e = some .unaffectedNeighborFikra :=
          neighbor_fikra_never_direct target k j e hHead hf hjk
        simp [hc]
        omega

/-- Tamlık teoremi: Hedef maddeye gelen her atıf üç sınıftan tam olarak birine düşer;
    hiçbir kenar kaybolmaz veya çift sayılmaz. -/
theorem fikra_impact_partition_complete
    (edges : List CitationEdge) (target : ArticleId) (k : Nat) :
    let res := analyzeFikraImpact edges target k
    res.direct.length + res.generalReview.length + res.neighborUnaffected.length
      = (edges.filter (fun e => e.target == target)).length := by
  apply three_way_partition_on_target
  intro e he
  have hb := (List.mem_filter.mp he).2
  exact eq_of_beq hb

/-! ### Somut Örnek Kanıtı: CBK-4 m. 52 (4. fıkra iptalinde üçlü ayrım) -/

def idCbk4_52_p : ArticleId := ⟨"cbk-4", .madde, 52, ""⟩

def sampleCbk4Edges : List CitationEdge := [
  ⟨⟨"ex-1", .madde, 1, ""⟩, idCbk4_52_p, .cbk, false, false, some 4⟩,
  ⟨⟨"ex-2", .madde, 2, ""⟩, idCbk4_52_p, .cbk, false, false, some 3⟩,
  ⟨⟨"ex-3", .madde, 3, ""⟩, idCbk4_52_p, .cbk, false, false, none⟩
]

theorem cbk4_m52_f4_three_way_split :
    let res := analyzeFikraImpact sampleCbk4Edges idCbk4_52_p 4
    res.direct.length = 1 ∧
    res.generalReview.length = 1 ∧
    res.neighborUnaffected.length = 1 := by
  decide

end TrLaw.ParagraphImpact

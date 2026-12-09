/-
  TrLaw/Linter.lean
  Kanun Teklifi / Mevzuat Değişikliği Linter Prototipi (Lean 4).

  Bir kanun teklifinin (ilga, değişiklik veya yeni madde ekleme eylemleri)
  mevcut mevzuat atıf grafında hangi yürürlükteki maddeleri yetim/kırık
  bırakacağını deterministik olarak hesaplar ve bu hesaplamanın tamlığını
  (soundness) Lean 4 çekirdeğinde kanıtlar (sıfır `sorry`).
-/

import TrLaw.Schema
import TrLaw.CoreCodes

namespace TrLaw

/-- Bir kanun teklifindeki atomik değişiklik eylemi. -/
inductive BillAction where
  /-- Bir maddeyi yürürlükten kaldırma (ilga). -/
  | repeal (target : ArticleId)
  /-- Mevcut bir maddenin gövdesini ve dış atıflarını yenileme (tadil). -/
  | amend  (target : ArticleId) (newOutEdges : List CitationEdge)
  /-- Yeni madde ekleme. -/
  | add    (node : ArticleNode) (newOutEdges : List CitationEdge)
  deriving Repr, DecidableEq

/-- Tek bir değişiklik eylemini grafa uygular. -/
def applyAction (g : StatutoryGraph) : BillAction → StatutoryGraph
  | .repeal target =>
      let nodes' := g.nodes.map (fun n =>
        if n.id == target then { n with status := .repealed } else n)
      { nodes := nodes', edges := g.edges }
  | .amend target newOut =>
      let edges' := g.edges.filter (fun e => e.source != target) ++ newOut
      { nodes := g.nodes, edges := edges' }
  | .add node newOut =>
      let nodes' := node :: g.nodes.filter (fun n => n.id != node.id)
      let edges' := g.edges.filter (fun e => e.source != node.id) ++ newOut
      { nodes := nodes', edges := edges' }

/-- Bir kanun teklifindeki tüm eylemleri sırasıyla grafa uygular. -/
def applyBill (g : StatutoryGraph) (actions : List BillAction) : StatutoryGraph :=
  actions.foldl applyAction g

/-- Bir teklif sonucunda ilga edilen hedef madde kimlikleri. -/
def repealedTargets (actions : List BillAction) : List ArticleId :=
  actions.filterMap (fun
    | .repeal t => some t
    | _         => none)

/-- Tekrarlı madde kimliklerini tekilleştirir (ilk görülme sırasını koruyarak). -/
def dedupIds : List ArticleId → List ArticleId
  | [] => []
  | x :: xs =>
      let rest := dedupIds xs
      if rest.contains x then rest else x :: rest

/-- Bir kanun teklifini mevcut mevzuat grafına karşı denetler. -/
def lintBill (g : StatutoryGraph) (actions : List BillAction) : BillLintResult :=
  let gAfter := applyBill g actions
  let newlyRepealed := repealedTargets actions
  let preRepViol := findRepealedTargetViolations g
  let postRepViol := findRepealedTargetViolations gAfter
  let newRepViol := postRepViol.filter (fun e => !preRepViol.contains e)
  -- İlga edilen hedefe hâlâ aktif ve mülga-şerhsiz atıf yapan maddeler = yetim kalanlar
  let orphanEdges := gAfter.edges.filter (fun e =>
    gAfter.isSubstantiveActiveEdge e && newlyRepealed.contains e.target)
  let orphans := dedupIds (orphanEdges.map (fun e => e.source))
  let preDang := findDanglingViolations g
  let postDang := findDanglingViolations gAfter
  let newDang := postDang.filter (fun e => !preDang.contains e)
  let preStale := findStaleCodeViolations g
  let postStale := findStaleCodeViolations gAfter
  let newStale := postStale.filter (fun e => !preStale.contains e)
  let isSafe := orphans.isEmpty && newRepViol.isEmpty && newDang.isEmpty && newStale.isEmpty
  { orphanedArticles    := orphans
    newlyBrokenRepealed := newRepViol
    newlyBrokenDangling := newDang
    newlyStaleRefs      := newStale
    safe                := isSafe }

/-! ### Kanun Teklifi Linter Doğruluk Teoremleri (Sıfır `sorry`) -/

private theorem mem_dedupIds_iff {x : ArticleId} {xs : List ArticleId} :
    x ∈ dedupIds xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupIds]
  | cons y ys ih =>
    simp only [dedupIds, List.mem_cons]
    by_cases hcont : (dedupIds ys).contains y = true
    · simp only [hcont, ↓reduceIte]
      have hy : y ∈ dedupIds ys := List.contains_iff_mem.mp hcont
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · rintro (rfl | hx)
        · exact hy
        · exact ih.mpr hx
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih]

private theorem find_map_repeal_ne (ns : List ArticleNode) (t s : ArticleId) (hne : s ≠ t) :
    (ns.map (fun n => if n.id == t then { n with status := .repealed } else n)).find?
      (fun n => n.id == s) = ns.find? (fun n => n.id == s) := by
  induction ns with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases hnt : n.id == t
    · have hntEq : n.id = t := eq_of_beq hnt
      have hns : (n.id == s) = false := beq_false_of_ne (fun heq => hne (heq.symm.trans hntEq))
      simp only [hnt, ↓reduceIte, hns]
      exact ih
    · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      cases hns : (n.id == s)
      · exact ih
      · rfl

private theorem findNode_repeal_ne (g : StatutoryGraph) (t s : ArticleId) (hne : s ≠ t) :
    (applyAction g (.repeal t)).findNode s = g.findNode s :=
  find_map_repeal_ne g.nodes t s hne

/-- Temel Linter Tamlık Teoremi (`repeal_orphans_sound`):
    Eğer yürürlükteki bir `a` maddesi (`a ≠ t`) grafta `t` maddesine açıkça mülga-şerhsiz
    bir gövde atfı yapıyorsa, `t` maddesini ilga eden bir teklif (`[.repeal t]`) `a` maddesini
    MUTLAKA `orphanedArticles` listesinde raporlar ve teklifi `safe = false` işaretler. -/
theorem repeal_orphans_sound
    (g : StatutoryGraph) (e : CitationEdge) (t : ArticleId)
    (he : e ∈ g.edges)
    (hact : g.isSubstantiveActiveEdge e = true)
    (htgt : e.target = t)
    (hne : e.source ≠ t) :
    e.source ∈ (lintBill g [.repeal t]).orphanedArticles ∧
    (lintBill g [.repeal t]).safe = false := by
  have hactAfter : (applyBill g [.repeal t]).isSubstantiveActiveEdge e = true := by
    simp only [applyBill, List.foldl_cons, List.foldl_nil]
    unfold StatutoryGraph.isSubstantiveActiveEdge at hact ⊢
    rw [findNode_repeal_ne g t e.source hne]
    exact hact
  have hmemOrph : e.source ∈ (lintBill g [.repeal t]).orphanedArticles := by
    unfold lintBill
    rw [mem_dedupIds_iff, List.mem_map]
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · simpa [applyBill, applyAction] using he
    · simp [hactAfter, repealedTargets, htgt]
  have hnotEmpty : (lintBill g [.repeal t]).orphanedArticles.isEmpty = false := by
    cases h : (lintBill g [.repeal t]).orphanedArticles with
    | nil => rw [h] at hmemOrph; simp at hmemOrph
    | cons _ _ => rfl
  refine ⟨hmemOrph, ?_⟩
  change ((lintBill g [.repeal t]).orphanedArticles.isEmpty && _ && _ && _) = false
  rw [hnotEmpty]
  rfl

/-! ### Türk Mevzuatı Kanun Teklifi Senaryoları (Makine-Kanıtlı, Sıfır `sorry`) -/

def idTbk344   : ArticleId := ⟨"6098", .madde, 344, ""⟩
def idTbkGec1  : ArticleId := ⟨"6098", .gecici, 1, ""⟩
def idTbkGec2  : ArticleId := ⟨"6098", .gecici, 2, ""⟩
def id6217Gec2 : ArticleId := ⟨"6217", .gecici, 2, ""⟩
def idTck158   : ArticleId := ⟨"5237", .madde, 158, ""⟩
def idTck188   : ArticleId := ⟨"5237", .madde, 188, ""⟩
def idKhk659_11 : ArticleId := ⟨"khk-659", .madde, 11, ""⟩
def idKhk659_14 : ArticleId := ⟨"khk-659", .madde, 14, ""⟩
def idCbk1_97  : ArticleId := ⟨"cbk-1", .madde, 97, ""⟩
def idKam2942_10 : ArticleId := ⟨"2942", .madde, 10, ""⟩

/-- Senaryo 1: TBK m.344 (kira bedelinin belirlenmesi) tek başına ilga edilirse
    3 aktif geçici madde (`6098:gecici:1`, `6098:gecici:2`, `6217:gecici:2`) yetim kalır. -/
theorem scenario_tbk344_repeal_unsafe :
    (lintBill auditSpotlightGraph [.repeal idTbk344]).safe = false ∧
    (lintBill auditSpotlightGraph [.repeal idTbk344]).orphanedArticles.length = 3 := by
  decide

/-- Senaryo 2: TBK m.344 ilga edilirken ona atıf yapan 3 madde de aynı teklifte güncellenirse
    (eşgüdümlü temiz teklif), yetim madde kalmaz (`safe = true`). -/
theorem scenario_tbk344_coordinated_clean :
    let cleanBill : List BillAction := [
      .repeal idTbk344,
      .amend idTbkGec1 [],
      .amend idTbkGec2 [],
      .amend id6217Gec2 []
    ]
    (lintBill auditSpotlightGraph cleanBill).safe = true ∧
    (lintBill auditSpotlightGraph cleanBill).orphanedArticles = [] := by
  decide

/-- Senaryo 3: 2942 sayılı Kamulaştırma Kanunu m.10 üzerindeki bekleyen AYM iptali
    yürürlüğe girdiğinde (2027-02-21) yerine düzenleme yapılmazsa tam 10 Kamulaştırma
    Kanunu maddesi (m.7, 8, 14, 18, 19, 25, 27, 29, 30, 31) yetim kalır! -/
theorem scenario_2942_m10_aym_cliff_impact :
    (lintBill auditSpotlightGraph [.repeal idKam2942_10]).safe = false ∧
    (lintBill auditSpotlightGraph [.repeal idKam2942_10]).orphanedArticles.length = 10 := by
  decide

/-- Senaryo 4: TCK m.188 (uyuşturucu ticareti) ilga edilirse çok sayıda yürürlükteki
    madde yetim kalır; buna karşın TCK m.158'e çekirdek alt grafta doğrudan kırılan madde yoktur. -/
theorem scenario_tck188_vs_tck158 :
    (lintBill auditSpotlightGraph [.repeal idTck188]).safe = false ∧
    (lintBill auditSpotlightGraph [.repeal idTck158]).safe = true := by
  decide

/-- Senaryo 5: KHK-659 m.11 ilga edilirse KHK-659 m.10 ve m.12 yetim kalır;
    CBK-1 m.97 ilga edilirse CBK-1 m.102 ve m.105 yetim kalır; KHK-659 m.14'te yetim yoktur. -/
theorem scenario_khk659_and_cbk1 :
    (lintBill auditSpotlightGraph [.repeal idKhk659_11]).safe = false ∧
    (lintBill auditSpotlightGraph [.repeal idKhk659_14]).safe = true ∧
    (lintBill auditSpotlightGraph [.repeal idCbk1_97]).safe = false := by
  decide

end TrLaw

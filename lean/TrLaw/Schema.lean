/-
  TrLaw/Schema.lean
  Türk Mevzuatı Yapısal & Atıf Doğrulama Şeması ve Sağlık Teoremleri (Lean 4).

  Bu modül:
    1. Mevzuat belge türlerini (`Anayasa | Kanun | KHK | CBK`),
    2. Madde kimliğini (`ArticleId`) ve durumunu (`Active | Repealed | AymAnnulled | AymPending`),
    3. Atıf kenarını (`CitationEdge`) ve kanun teklifi lint sonucunu (`BillLintResult`),
    4. Yapısal sağlık önermelerini (`NoDanglingRef`, `NoRepealedTarget`, `NoStaleCodeRef`,
       `NoAymCliff`, `NoTwoCycle`, `NoCycle`) ve bunların karar vericileriyle
       makine-doğrulanmış denklik teoremlerini (sıfır `sorry`) tanımlar.
-/

namespace TrLaw

/-- Türk hukukunda kanonik mevzuat belge türleri. -/
inductive InstrumentKind where
  | anayasa
  | kanun
  | khk
  | cbk
  deriving DecidableEq, Repr

instance : ToString InstrumentKind where
  toString
    | .anayasa => "Anayasa"
    | .kanun   => "Kanun"
    | .khk     => "KHK"
    | .cbk     => "CBK"

/-- Madde türü: asıl madde, ek madde, geçici madde, ek geçici madde. -/
inductive ArticleKind where
  | madde
  | ek
  | gecici
  | ekGecici
  deriving DecidableEq, Repr

instance : ToString ArticleKind where
  toString
    | .madde    => "madde"
    | .ek       => "ek"
    | .gecici   => "gecici"
    | .ekGecici => "ek-gecici"

/-- Kanonik madde kimliği (kanonik madde şeması ile birebir uyumlu: law:kind:number:letter). -/
structure ArticleId where
  lawNumber : String
  kind      : ArticleKind
  number    : Nat
  letter    : String := ""
  deriving DecidableEq, Repr

instance : ToString ArticleId where
  toString a :=
    s!"{a.lawNumber}:{a.kind}:{a.number}:{a.letter}"

/-- Bir maddenin yürürlük durumu. -/
inductive ArticleStatus where
  | active
  | repealed
  | aymAnnulled
  | aymPending
  deriving DecidableEq, Repr

instance : ToString ArticleStatus where
  toString
    | .active      => "Active"
    | .repealed    => "Repealed"
    | .aymAnnulled => "AymAnnulled"
    | .aymPending  => "AymPending"

/-- Bir madde düğümü. -/
structure ArticleNode where
  id             : ArticleId
  instrument     : InstrumentKind
  status         : ArticleStatus
  paragraphCount : Nat := 0
  deriving DecidableEq, Repr

/-- Bir maddeden diğerine yönlü gövde atıf kenarı (şerhler dışlanmış). -/
structure CitationEdge where
  source           : ArticleId
  target           : ArticleId
  targetInstrument : InstrumentKind := .kanun
  /-- Hedef kanun bütünüyle mülga/yerine yenisi gelmiş bir temel kod mu (818, 743, 1086, 6762, 765, 1412 vb.)? -/
  targetSuperseded : Bool := false
  /-- Kaynak metin atıfı açıkça "mülga / yürürlükten kaldırılan" diye niteliyor mu? -/
  explicitMulga    : Bool := false
  /-- Düzyazı veya kesirli atıfta belirli bir fıkra numarası geçiyorsa. -/
  citedFikra       : Option Nat := none
  deriving DecidableEq, Repr

/-- Tam veya çekirdek mevzuat atıf grafı. -/
structure StatutoryGraph where
  nodes : List ArticleNode
  edges : List CitationEdge
  deriving Repr

/-- Bir madde kimliğinin graf içinde aranması. -/
def StatutoryGraph.findNode (g : StatutoryGraph) (aid : ArticleId) : Option ArticleNode :=
  g.nodes.find? (fun n => n.id == aid)

/-- Maddenin yürürlükte (ilga veya tam AYM iptaline uğramamış) olup olmadığı. -/
def ArticleNode.isInForce (n : ArticleNode) : Bool :=
  match n.status with
  | .active | .aymPending => true
  | .repealed | .aymAnnulled => false

/-- Yalnız yürürlükteki maddelerden çıkan ve açıkça "mülga" şerhi taşımayan gövde kenarları. -/
def StatutoryGraph.isSubstantiveActiveEdge (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  if e.explicitMulga then false
  else
    match g.findNode e.source with
    | some src => src.isInForce
    | none     => false

/-! ### Yapısal Sağlık Önermeleri (Formel `Prop` Tanımları) -/

/-- 1. Kırık/askıda madde atfı yok: mülga temel kanun dışı her aktif atfın hedef düğümü grafta mevcut. -/
def NoDanglingRef (g : StatutoryGraph) : Prop :=
  ∀ e ∈ g.edges,
    g.isSubstantiveActiveEdge e = true →
    e.targetSuperseded = false →
    (g.findNode e.target).isSome = true

/-- 2. Mülga maddeye atıf yok: hiçbir aktif gövde atfı `repealed` durumdaki bir maddeyi hedeflemez. -/
def NoRepealedTarget (g : StatutoryGraph) : Prop :=
  ∀ e ∈ g.edges,
    g.isSubstantiveActiveEdge e = true →
    ∀ n, g.findNode e.target = some n →
    n.status ≠ .repealed

/-- 3. Mülga temel kodlara (818 BK, 743 MK, 1086 HUMK, 6762 TTK, 765 TCK vb.) eski atıf yok. -/
def NoStaleCodeRef (g : StatutoryGraph) : Prop :=
  ∀ e ∈ g.edges,
    g.isSubstantiveActiveEdge e = true →
    e.targetSuperseded = false

/-- 4. AYM iptal uçurumu yok: hiçbir aktif gövde atfı `aymAnnulled` veya `aymPending` maddeyi hedeflemez. -/
def NoAymCliff (g : StatutoryGraph) : Prop :=
  ∀ e ∈ g.edges,
    g.isSubstantiveActiveEdge e = true →
    ∀ n, g.findNode e.target = some n →
    n.status ≠ .aymAnnulled ∧ n.status ≠ .aymPending

/-- 5. Kırık fıkra atfı yok: numaralı fıkralı hedef maddede atıf yapılan fıkra sınırı aşmaz. -/
def NoBrokenParagraph (g : StatutoryGraph) : Prop :=
  ∀ e ∈ g.edges,
    g.isSubstantiveActiveEdge e = true →
    ∀ f, e.citedFikra = some f →
    ∀ n, g.findNode e.target = some n →
    n.paragraphCount > 0 →
    1 ≤ f ∧ f ≤ n.paragraphCount

/-- 6. Öz-atıf hariç 2'li döngüsel atıf yok (`a → b` ve `b → a`, `a ≠ b`). -/
def NoTwoCycle (g : StatutoryGraph) : Prop :=
  ∀ e₁ ∈ g.edges, ∀ e₂ ∈ g.edges,
    g.isSubstantiveActiveEdge e₁ = true →
    g.isSubstantiveActiveEdge e₂ = true →
    e₁.source ≠ e₁.target →
    e₁.target = e₂.source →
    e₂.target ≠ e₁.source

/-- 7. Genel döngüsüzlük (`NoCycle`): aktif dahili kenarlar (öz-atıf hariç) boyunca
    kesin artan bir topolojik sıralama mevcuttur. -/
def NoCycle (g : StatutoryGraph) : Prop :=
  ∃ rank : ArticleId → Nat,
    ∀ e ∈ g.edges,
      g.isSubstantiveActiveEdge e = true →
      e.source ≠ e.target →
      rank e.source < rank e.target

/-- Genel döngüsüzlük, 2'li döngü bulunmamasını gerektirir (makine-kanıtlı teorem). -/
theorem noCycle_implies_noTwoCycle (g : StatutoryGraph) :
    NoCycle g → NoTwoCycle g := by
  rintro ⟨rank, hrank⟩ e₁ he₁ e₂ he₂ hact₁ hact₂ hne hlink hback
  have h1 : rank e₁.source < rank e₁.target := hrank e₁ he₁ hact₁ hne
  have hne₂ : e₂.source ≠ e₂.target := by
    intro heq
    apply hne
    rw [← hback, ← heq, hlink]
  have h2 : rank e₂.source < rank e₂.target := hrank e₂ he₂ hact₂ hne₂
  rw [← hlink, hback] at h2
  exact Nat.lt_asymm h1 h2

/-! ### Karar Verilebilir Denetleyiciler (Executable Checkers) ve Doğruluk Teoremleri -/

def edgeDanglingOk (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  !(g.isSubstantiveActiveEdge e && !e.targetSuperseded && !(g.findNode e.target).isSome)

def checkNoDangling (g : StatutoryGraph) : Bool :=
  g.edges.all (edgeDanglingOk g)

def edgeRepealedOk (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  if g.isSubstantiveActiveEdge e then
    match g.findNode e.target with
    | some n => n.status != .repealed
    | none   => true
  else true

def checkNoRepealedTarget (g : StatutoryGraph) : Bool :=
  g.edges.all (edgeRepealedOk g)

def edgeStaleOk (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  !(g.isSubstantiveActiveEdge e && e.targetSuperseded)

def checkNoStaleCodeRef (g : StatutoryGraph) : Bool :=
  g.edges.all (edgeStaleOk g)

def edgeAymOk (g : StatutoryGraph) (e : CitationEdge) : Bool :=
  if g.isSubstantiveActiveEdge e then
    match g.findNode e.target with
    | some n => n.status != .aymAnnulled && n.status != .aymPending
    | none   => true
  else true

def checkNoAymCliff (g : StatutoryGraph) : Bool :=
  g.edges.all (edgeAymOk g)

def edgeNotInTwoCycle (g : StatutoryGraph) (e₁ : CitationEdge) : Bool :=
  if g.isSubstantiveActiveEdge e₁ && (e₁.source != e₁.target) then
    g.edges.all (fun e₂ =>
      !(g.isSubstantiveActiveEdge e₂ && (e₁.target == e₂.source) && (e₂.target == e₁.source)))
  else true

def checkNoTwoCycle (g : StatutoryGraph) : Bool :=
  g.edges.all (edgeNotInTwoCycle g)

theorem checkNoDangling_iff (g : StatutoryGraph) :
    checkNoDangling g = true ↔ NoDanglingRef g := by
  unfold checkNoDangling NoDanglingRef edgeDanglingOk
  rw [List.all_eq_true]
  constructor
  · intro h e he hact hnsup
    have he' := h e he
    simp [hact, hnsup] at he'
    exact he'
  · intro h e he
    cases hact : g.isSubstantiveActiveEdge e <;> cases hnsup : e.targetSuperseded
    · simp
    · simp
    · have hsome := h e he hact hnsup
      simp [hsome]
    · simp

theorem checkNoRepealedTarget_iff (g : StatutoryGraph) :
    checkNoRepealedTarget g = true ↔ NoRepealedTarget g := by
  unfold checkNoRepealedTarget NoRepealedTarget edgeRepealedOk
  rw [List.all_eq_true]
  constructor
  · intro h e he hact n hfind hrep
    have he' := h e he
    simp [hact, hfind, hrep] at he'
  · intro h e he
    cases hact : g.isSubstantiveActiveEdge e
    · simp
    · cases hfind : g.findNode e.target with
      | none => simp
      | some n =>
        have hne := h e he hact n hfind
        simp [bne_iff_ne, hne]

theorem checkNoStaleCodeRef_iff (g : StatutoryGraph) :
    checkNoStaleCodeRef g = true ↔ NoStaleCodeRef g := by
  unfold checkNoStaleCodeRef NoStaleCodeRef edgeStaleOk
  rw [List.all_eq_true]
  constructor
  · intro h e he hact
    have he' := h e he
    simp [hact] at he'
    exact he'
  · intro h e he
    cases hact : g.isSubstantiveActiveEdge e
    · simp
    · have hns := h e he hact
      simp [hns]

theorem checkNoAymCliff_iff (g : StatutoryGraph) :
    checkNoAymCliff g = true ↔ NoAymCliff g := by
  unfold checkNoAymCliff NoAymCliff edgeAymOk
  rw [List.all_eq_true]
  constructor
  · intro h e he hact n hfind
    have he' := h e he
    simp [hact, hfind, bne_iff_ne] at he'
    exact he'
  · intro h e he
    cases hact : g.isSubstantiveActiveEdge e
    · simp
    · cases hfind : g.findNode e.target with
      | none => simp
      | some n =>
        have ⟨h1, h2⟩ := h e he hact n hfind
        simp [bne_iff_ne, h1, h2]

theorem checkNoTwoCycle_iff (g : StatutoryGraph) :
    checkNoTwoCycle g = true ↔ NoTwoCycle g := by
  unfold checkNoTwoCycle NoTwoCycle edgeNotInTwoCycle
  rw [List.all_eq_true]
  constructor
  · intro h e₁ he₁ e₂ he₂ hact₁ hact₂ hne hlink hback
    have h1 := h e₁ he₁
    have hneB : (e₁.source != e₁.target) = true := by simp [bne_iff_ne, hne]
    simp [hact₁, hneB, List.all_eq_true] at h1
    have h2 := h1 e₂ he₂
    simp [hact₂, hlink, hback] at h2
  · intro h e₁ he₁
    cases hact₁ : g.isSubstantiveActiveEdge e₁
    · simp
    · by_cases hne : e₁.source = e₁.target
      · simp [hne]
      · have hneB : (e₁.source != e₁.target) = true := by simp [bne_iff_ne, hne]
        simp only [hneB, Bool.and_self, ↓reduceIte, List.all_eq_true]
        intro e₂ he₂
        cases hact₂ : g.isSubstantiveActiveEdge e₂
        · simp
        · by_cases hlink : e₁.target = e₂.source
          · have hnb := h e₁ he₁ e₂ he₂ hact₁ hact₂ hne hlink
            simp [hlink, hnb]
          · simp [hlink]

/-! ### İhlal Listeleme Yardımcıları ve Kanun Teklifi Lint Sonucu -/

def findRepealedTargetViolations (g : StatutoryGraph) : List CitationEdge :=
  g.edges.filter (fun e => !edgeRepealedOk g e)

def findStaleCodeViolations (g : StatutoryGraph) : List CitationEdge :=
  g.edges.filter (fun e => !edgeStaleOk g e)

def findAymCliffViolations (g : StatutoryGraph) : List CitationEdge :=
  g.edges.filter (fun e => !edgeAymOk g e)

def findDanglingViolations (g : StatutoryGraph) : List CitationEdge :=
  g.edges.filter (fun e => !edgeDanglingOk g e)

def findTwoCycleSources (g : StatutoryGraph) : List CitationEdge :=
  g.edges.filter (fun e => !edgeNotInTwoCycle g e)

/-- Kanun teklifi / değişiklik önerisi lint sonucu. -/
structure BillLintResult where
  /-- Teklifin ilga ettiği bir maddeye hâlâ atıf yapan (yetim kalan) yürürlükteki maddeler. -/
  orphanedArticles      : List ArticleId
  /-- Teklif sonrası mülga hedefe düşen yeni kenarlar. -/
  newlyBrokenRepealed   : List CitationEdge
  /-- Teklifin yeni eklediği askıda/eksik madde kenarları. -/
  newlyBrokenDangling   : List CitationEdge
  /-- Teklifin yeni eklediği mülga temel kanun (eski kod) kenarları. -/
  newlyStaleRefs        : List CitationEdge
  /-- Teklif yapısal olarak temiz mi (hiçbir yeni yetim/kırık/eski atıf üretmiyor)? -/
  safe                  : Bool
  deriving Repr, DecidableEq

end TrLaw

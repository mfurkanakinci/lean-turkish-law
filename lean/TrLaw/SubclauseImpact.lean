/-
  TrLaw/SubclauseImpact.lean
  Genel `ProvisionNode` agaci uzerinde bent/alt-bent duzeyinde degisiklik etkisi
  siniflandiricisi ve guven-korumali alt-birim dogrulama cekirdegi (Lean 4).

  Tasarim ilkeleri:
    - Sifir Mathlib, sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom.
    - 6 ayrik agac iliskisi: `exact`, `ancestor`, `descendant`, `sibling`, `disjoint`, `unresolved`.
    - Eksik/bozuk yol (`fikra = none` iken `bent = some _`, veya `bent = none` iken `subBent = some _`)
      hem `changed` hem `c.target` tarafinda her zaman `.unresolved` dondurur.
    - Dusuk guvenli veya `unitKind = .unknown` yapilar asla kesin `missingSubclause` uretmez
      (`unresolvedStructure` dondurur).
    - Acik "mulga" nitelikli atiflar yapisal kusur uretmez.
-/

import TrLaw.Schema

namespace TrLaw.SubclauseImpact

open TrLaw

/-- Genel mevzuat agacindaki birim turu (eski kanunlardaki belirsiz yapilar icin `unknown` dahil). -/
inductive UnitKind where
  | article
  | fikra
  | bent
  | subbent
  | unknown
  deriving DecidableEq, Repr

/-- Ayristirma guven duzeyi. -/
inductive ParseConfidence where
  | high
  | medium
  | low
  deriving DecidableEq, Repr

/-- Alt-birimin yururluk durumu. -/
inductive SubclauseLegalStatus where
  | active
  | repealed
  | aymAnnulled
  deriving DecidableEq, Repr

/-- Bir alt-birim yolu: `(article, fikra?, bent?, subBent?)`. -/
structure SubclausePath where
  article : ArticleId
  fikra   : Option Nat := none
  bent    : Option String := none
  subBent : Option String := none
  deriving DecidableEq, Repr

/-- Yapisal yol gecerliligi: ust birim eksik iken alt birim tanimlanamaz.
    Gecerli hiyerarsiler:
      - `(none, none, none)`       : madde duzeyi
      - `(some _, none, none)`     : fikra duzeyi
      - `(some _, some _, none)`   : bent duzeyi
      - `(some _, some _, some _)` : alt-bent duzeyi -/
def SubclausePath.isWellFormed (p : SubclausePath) : Bool :=
  match p.fikra, p.bent, p.subBent with
  | none, none, none       => true
  | some _, none, none     => true
  | some _, some _, none   => true
  | some _, some _, some _ => true
  | _, _, _                => false

/-- Alt-birime yonelik konumlu atif kaydi. -/
structure SubclauseCitation where
  source        : ArticleId
  target        : SubclausePath
  explicitMulga : Bool := false
  resolvedOwner : Bool := true
  deriving DecidableEq, Repr

/-- Agac iliskisine dayali 6 ayrik etki sinifi (`unaffected` yerine `noDirectStructuralImpact` anlaminda
    `sibling` ve `disjoint` ayrilir; dolayli maddi hukuk etkisi iddia edilmez). -/
inductive TreeImpactRelation where
  | exact
  | ancestor
  | descendant
  | sibling
  | disjoint
  | unresolved
  deriving DecidableEq, Repr

instance : ToString TreeImpactRelation where
  toString
    | .exact      => "EXACT"
    | .ancestor   => "ANCESTOR"
    | .descendant => "DESCENDANT"
    | .sibling    => "SIBLING"
    | .disjoint   => "DISJOINT"
    | .unresolved => "UNRESOLVED"

/-- Degisen `changed` alt-birimine karsi bir atfin agac iliskisini siniflandirir.
    Yapisal olarak eksik/bozuk yollar (`!isWellFormed`) asla `.exact` veya `.descendant`
    uretmez; `.unresolved` dondurur. -/
def classifySubclauseRelation
    (changed : SubclausePath)
    (c : SubclauseCitation) : TreeImpactRelation :=
  if !c.resolvedOwner then
    .unresolved
  else if c.target.article != changed.article then
    .disjoint
  else if !changed.isWellFormed || !c.target.isWellFormed then
    .unresolved
  else
    match changed.fikra, c.target.fikra with
    | none, none => .exact
    | none, some _ => .descendant
    | some _, none => .ancestor
    | some cf, some tf =>
      if cf != tf then
        .sibling
      else
        match changed.bent, c.target.bent with
        | none, none => .exact
        | none, some _ => .descendant
        | some _, none => .ancestor
        | some cb, some tb =>
          if cb != tb then
            .sibling
          else
            match changed.subBent, c.target.subBent with
            | none, none => .exact
            | none, some _ => .descendant
            | some _, none => .ancestor
            | some csb, some tsb =>
              if csb == tsb then .exact else .sibling

/-- Alt-birim etki ozeti (6 ayrik kova). -/
structure SubclauseImpactSummary where
  exactList      : List SubclauseCitation
  ancestorList   : List SubclauseCitation
  descendantList : List SubclauseCitation
  siblingList    : List SubclauseCitation
  disjointList   : List SubclauseCitation
  unresolvedList : List SubclauseCitation

/-- Bir atif listesini 6 ayrik agac iliskisi kovasina ayirir. -/
def analyzeSubclauseImpact
    (changed : SubclausePath)
    (citations : List SubclauseCitation) : SubclauseImpactSummary :=
  { exactList      := citations.filter (fun c => classifySubclauseRelation changed c == .exact)
    ancestorList   := citations.filter (fun c => classifySubclauseRelation changed c == .ancestor)
    descendantList := citations.filter (fun c => classifySubclauseRelation changed c == .descendant)
    siblingList    := citations.filter (fun c => classifySubclauseRelation changed c == .sibling)
    disjointList   := citations.filter (fun c => classifySubclauseRelation changed c == .disjoint)
    unresolvedList := citations.filter (fun c => classifySubclauseRelation changed c == .unresolved) }

/-- Alt-birim hedef dogrulama sonucu (guven korumali). -/
inductive SubclauseCheckStatus where
  | ok
  | missingSubclause
  | repealedOrAnnulledSubclause
  | unresolvedStructure
  | unresolvedOwner
  | explicitMulgaContext
  deriving DecidableEq, Repr

/-- Guven korumali alt-birim dogrulayici:
    1. Acik "mulga" baglaminda yapisal kusur uretilmez (`explicitMulgaContext`).
    2. Sahip kanun cozulemediyse `unresolvedOwner`.
    3. Hedef birim bulunmussa ve mulga/iptal ise `repealedOrAnnulledSubclause`; aktifse `ok`.
    4. Hedef birim bulunamadiysa yalniz `parseConf = .high` VE `unitKind != .unknown`
       kosulunda `missingSubclause` uretilir; aksi halde durustce `unresolvedStructure` doner. -/
def verifySubclauseTarget
    (c : SubclauseCitation)
    (targetFound : Bool)
    (targetStatus : SubclauseLegalStatus)
    (targetUnitKind : UnitKind)
    (parseConf : ParseConfidence) : SubclauseCheckStatus :=
  if c.explicitMulga then
    .explicitMulgaContext
  else if !c.resolvedOwner then
    .unresolvedOwner
  else if targetFound then
    match targetStatus with
    | .active      => .ok
    | .repealed    => .repealedOrAnnulledSubclause
    | .aymAnnulled => .repealedOrAnnulledSubclause
  else
    match parseConf, targetUnitKind with
    | .high, .unknown => .unresolvedStructure
    | .high, _        => .missingSubclause
    | _, _            => .unresolvedStructure

/-! ### Evrensel Teoremler -/

theorem unresolved_owner_always_unresolved (changed : SubclausePath) (c : SubclauseCitation)
    (h : c.resolvedOwner = false) :
    classifySubclauseRelation changed c = .unresolved := by
  simp [classifySubclauseRelation, h]

theorem different_article_always_disjoint (changed : SubclausePath) (c : SubclauseCitation)
    (hOwn : c.resolvedOwner = true)
    (hNe : c.target.article ≠ changed.article) :
    classifySubclauseRelation changed c = .disjoint := by
  have hBne : (c.target.article != changed.article) = true := bne_iff_ne.mpr hNe
  simp [classifySubclauseRelation, hOwn, hBne]

theorem malformed_changed_is_unresolved (changed : SubclausePath) (c : SubclauseCitation)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hBad : changed.isWellFormed = false) :
    classifySubclauseRelation changed c = .unresolved := by
  simp [classifySubclauseRelation, hOwn, hArt, hBad]

theorem malformed_target_is_unresolved (changed : SubclausePath) (c : SubclauseCitation)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hBad : c.target.isWellFormed = false) :
    classifySubclauseRelation changed c = .unresolved := by
  simp [classifySubclauseRelation, hOwn, hArt, hBad]

theorem malformed_missing_fikra_self_unresolved (art : ArticleId) (src : ArticleId) (b : String) :
    classifySubclauseRelation
      { article := art, fikra := none, bent := some b, subBent := none }
      { source := src, target := { article := art, fikra := none, bent := some b, subBent := none }, resolvedOwner := true }
      = .unresolved := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed]

theorem malformed_changed_vs_article_unresolved (art : ArticleId) (src : ArticleId) (b : String) :
    classifySubclauseRelation
      { article := art, fikra := none, bent := some b, subBent := none }
      { source := src, target := { article := art, fikra := none, bent := none, subBent := none }, resolvedOwner := true }
      = .unresolved := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed]

theorem malformed_missing_bent_subbent_unresolved (art : ArticleId) (src : ArticleId) (f : Nat) (sb : String) :
    classifySubclauseRelation
      { article := art, fikra := some f, bent := none, subBent := none }
      { source := src, target := { article := art, fikra := some f, bent := none, subBent := some sb }, resolvedOwner := true }
      = .unresolved := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed]

theorem different_fikra_is_sibling (changed : SubclausePath) (c : SubclauseCitation)
    (cf tf : Nat)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hWfC : changed.isWellFormed = true)
    (hWfT : c.target.isWellFormed = true)
    (hCf : changed.fikra = some cf) (hTf : c.target.fikra = some tf)
    (hNe : cf ≠ tf) :
    classifySubclauseRelation changed c = .sibling := by
  have hBne : (cf != tf) = true := bne_iff_ne.mpr hNe
  simp [classifySubclauseRelation, hOwn, hArt, hWfC, hWfT, hCf, hTf, hBne]

theorem different_bent_never_exact (changed : SubclausePath) (c : SubclauseCitation)
    (f : Nat) (cb tb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hWfC : changed.isWellFormed = true)
    (hWfT : c.target.isWellFormed = true)
    (hCf : changed.fikra = some f) (hTf : c.target.fikra = some f)
    (hCb : changed.bent = some cb) (hTb : c.target.bent = some tb)
    (hNe : cb ≠ tb) :
    classifySubclauseRelation changed c = .sibling := by
  have hBne : (cb != tb) = true := bne_iff_ne.mpr hNe
  simp [classifySubclauseRelation, hOwn, hArt, hWfC, hWfT, hCf, hTf, hCb, hTb, hBne]

theorem different_subbent_never_exact (changed : SubclausePath) (c : SubclauseCitation)
    (f : Nat) (b csb tsb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hCf : changed.fikra = some f) (hTf : c.target.fikra = some f)
    (hCb : changed.bent = some b) (hTb : c.target.bent = some b)
    (hCsb : changed.subBent = some csb) (hTsb : c.target.subBent = some tsb)
    (hNe : csb ≠ tsb) :
    classifySubclauseRelation changed c = .sibling := by
  have hEq : (csb == tsb) = false := beq_false_of_ne hNe
  simp [classifySubclauseRelation, SubclausePath.isWellFormed, hOwn, hArt, hCf, hTf, hCb, hTb, hCsb, hTsb, hEq]

theorem exact_subbent_match (changed : SubclausePath) (c : SubclauseCitation)
    (f : Nat) (b sb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hCf : changed.fikra = some f) (hTf : c.target.fikra = some f)
    (hCb : changed.bent = some b) (hTb : c.target.bent = some b)
    (hCsb : changed.subBent = some sb) (hTsb : c.target.subBent = some sb) :
    classifySubclauseRelation changed c = .exact := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed, hOwn, hArt, hCf, hTf, hCb, hTb, hCsb, hTsb]

theorem missing_fikra_with_bent_is_unresolved (changed : SubclausePath) (c : SubclauseCitation)
    (cf : Nat) (tb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hCf : changed.fikra = some cf) (hTf : c.target.fikra = none)
    (hTb : c.target.bent = some tb) :
    classifySubclauseRelation changed c = .unresolved := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed, hOwn, hArt, hCf, hTf, hTb]

theorem parent_bent_change_marks_subbent_descendant (changed : SubclausePath) (c : SubclauseCitation)
    (f : Nat) (b tsb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hCf : changed.fikra = some f) (hTf : c.target.fikra = some f)
    (hCb : changed.bent = some b) (hTb : c.target.bent = some b)
    (hCsb : changed.subBent = none) (hTsb : c.target.subBent = some tsb) :
    classifySubclauseRelation changed c = .descendant := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed, hOwn, hArt, hCf, hTf, hCb, hTb, hCsb, hTsb]

theorem subbent_change_marks_parent_bent_ancestor (changed : SubclausePath) (c : SubclauseCitation)
    (f : Nat) (b csb : String)
    (hOwn : c.resolvedOwner = true)
    (hArt : c.target.article = changed.article)
    (hCf : changed.fikra = some f) (hTf : c.target.fikra = some f)
    (hCb : changed.bent = some b) (hTb : c.target.bent = some b)
    (hCsb : changed.subBent = some csb) (hTsb : c.target.subBent = none) :
    classifySubclauseRelation changed c = .ancestor := by
  simp [classifySubclauseRelation, SubclausePath.isWellFormed, hOwn, hArt, hCf, hTf, hCb, hTb, hCsb, hTsb]

/-- 6 kovadaki atiflarin toplami daima girdi listesinin uzunluguna esittir (tam bolumleme). -/
theorem subclause_partition_complete (changed : SubclausePath) (cs : List SubclauseCitation) :
    let s := analyzeSubclauseImpact changed cs
    s.exactList.length + s.ancestorList.length + s.descendantList.length +
      s.siblingList.length + s.disjointList.length + s.unresolvedList.length = cs.length := by
  induction cs with
  | nil => simp [analyzeSubclauseImpact]
  | cons c rest ih =>
    simp only [analyzeSubclauseImpact] at ih ⊢
    cases h : classifySubclauseRelation changed c <;>
      simp [List.filter, h, show (TreeImpactRelation.exact == TreeImpactRelation.ancestor) = false from rfl,
        show (TreeImpactRelation.exact == TreeImpactRelation.descendant) = false from rfl,
        show (TreeImpactRelation.exact == TreeImpactRelation.sibling) = false from rfl,
        show (TreeImpactRelation.exact == TreeImpactRelation.disjoint) = false from rfl,
        show (TreeImpactRelation.exact == TreeImpactRelation.unresolved) = false from rfl,
        show (TreeImpactRelation.ancestor == TreeImpactRelation.exact) = false from rfl,
        show (TreeImpactRelation.ancestor == TreeImpactRelation.descendant) = false from rfl,
        show (TreeImpactRelation.ancestor == TreeImpactRelation.sibling) = false from rfl,
        show (TreeImpactRelation.ancestor == TreeImpactRelation.disjoint) = false from rfl,
        show (TreeImpactRelation.ancestor == TreeImpactRelation.unresolved) = false from rfl,
        show (TreeImpactRelation.descendant == TreeImpactRelation.exact) = false from rfl,
        show (TreeImpactRelation.descendant == TreeImpactRelation.ancestor) = false from rfl,
        show (TreeImpactRelation.descendant == TreeImpactRelation.sibling) = false from rfl,
        show (TreeImpactRelation.descendant == TreeImpactRelation.disjoint) = false from rfl,
        show (TreeImpactRelation.descendant == TreeImpactRelation.unresolved) = false from rfl,
        show (TreeImpactRelation.sibling == TreeImpactRelation.exact) = false from rfl,
        show (TreeImpactRelation.sibling == TreeImpactRelation.ancestor) = false from rfl,
        show (TreeImpactRelation.sibling == TreeImpactRelation.descendant) = false from rfl,
        show (TreeImpactRelation.sibling == TreeImpactRelation.disjoint) = false from rfl,
        show (TreeImpactRelation.sibling == TreeImpactRelation.unresolved) = false from rfl,
        show (TreeImpactRelation.disjoint == TreeImpactRelation.exact) = false from rfl,
        show (TreeImpactRelation.disjoint == TreeImpactRelation.ancestor) = false from rfl,
        show (TreeImpactRelation.disjoint == TreeImpactRelation.descendant) = false from rfl,
        show (TreeImpactRelation.disjoint == TreeImpactRelation.sibling) = false from rfl,
        show (TreeImpactRelation.disjoint == TreeImpactRelation.unresolved) = false from rfl,
        show (TreeImpactRelation.unresolved == TreeImpactRelation.exact) = false from rfl,
        show (TreeImpactRelation.unresolved == TreeImpactRelation.ancestor) = false from rfl,
        show (TreeImpactRelation.unresolved == TreeImpactRelation.descendant) = false from rfl,
        show (TreeImpactRelation.unresolved == TreeImpactRelation.sibling) = false from rfl,
        show (TreeImpactRelation.unresolved == TreeImpactRelation.disjoint) = false from rfl] <;>
      omega

theorem non_high_confidence_never_missing (c : SubclauseCitation)
    (found : Bool) (st : SubclauseLegalStatus) (uk : UnitKind) (conf : ParseConfidence)
    (hConf : conf ≠ .high) :
    verifySubclauseTarget c found st uk conf ≠ .missingSubclause := by
  unfold verifySubclauseTarget
  split
  · decide
  · split
    · decide
    · split
      · cases st <;> decide
      · cases conf with
        | high => exact absurd rfl hConf
        | medium => cases uk <;> decide
        | low => cases uk <;> decide

theorem unknown_unit_never_missing (c : SubclauseCitation)
    (found : Bool) (st : SubclauseLegalStatus) (conf : ParseConfidence) :
    verifySubclauseTarget c found st .unknown conf ≠ .missingSubclause := by
  unfold verifySubclauseTarget
  split
  · decide
  · split
    · decide
    · split
      · cases st <;> decide
      · cases conf <;> decide

theorem explicit_mulga_never_defect (c : SubclauseCitation)
    (found : Bool) (st : SubclauseLegalStatus) (uk : UnitKind) (conf : ParseConfidence)
    (hMulga : c.explicitMulga = true) :
    verifySubclauseTarget c found st uk conf = .explicitMulgaContext := by
  simp [verifySubclauseTarget, hMulga]

theorem repealed_subclause_active_ref_detected (c : SubclauseCitation)
    (uk : UnitKind) (conf : ParseConfidence)
    (hNotMulga : c.explicitMulga = false)
    (hOwn : c.resolvedOwner = true) :
    verifySubclauseTarget c true .repealed uk conf = .repealedOrAnnulledSubclause := by
  simp [verifySubclauseTarget, hNotMulga, hOwn]

end TrLaw.SubclauseImpact

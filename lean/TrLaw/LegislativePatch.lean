/-
  TrLaw/LegislativePatch.lean
  Dogrulanmis Mevzuat Degisiklik Derleyicisi (Verified Legislative Patch Compiler).

  Resmi Gazete degisiklik kanunlarinin (ibare degisikligi, ibare ekleme/cikarma,
  fikra degisikligi/ekleme/mulga/teselsul, madde degisikligi/ekleme/mulga/yeniden
  duzenleme) yapisal mevzuat belgeleri uzerindeki deterministik ve kapali-hata
  (fail-closed) anlamini Lean 4 icinde bicimsellestirir.

  Evrensel olarak ispatlanan ozellikler (sifir `sorry`, sifir `native_decide`,
  sifir ozel aksiyom):
    1. Tekil eslesme ve belirsizlik reddi (ortusen eslesmeler dahil `countMatchesList != 1`
       ise kapali hata; sessiz yanlis hedefleme imkansizdir).
    2. Cerceve korunumu (frame preservation): bir islem hedef madde disindaki
       hicbir maddeyi degistirmez; fikra hedefli islem diger fikralari degistirmez.
    3. Coklu islem / kanun bilesimi cerceve korunumu ve birebir turetme izi
       (derivation provenance).
    4. Teselsul / sira haritasi birebirligi (injectivity) ve yuva-koruyan mulga
       durumunda sira degismezligi.
    5. Kirik dis atif tespitinin tamligi (mulga edilen veya numarasi kayan fikralara
       yonelen atiflarin tamami yakalanir).
-/

import Lean.Data.Json

namespace TrLaw.LegislativePatch

open Lean

/-! ### 1. Yapisal Mevzuat Belgesi ve Atif Tipleri -/

inductive NodeStatus where
  | active
  | repealed
  | annulled
  deriving DecidableEq, Repr

def NodeStatus.toTag : NodeStatus → String
  | .active   => "active"
  | .repealed => "repealed"
  | .annulled => "annulled"

structure ParagraphNode where
  ordinal : Nat
  text    : String
  status  : NodeStatus := .active
  deriving DecidableEq, Repr

structure ArticleNode where
  articleKey : String
  heading    : String := ""
  paragraphs : List ParagraphNode
  status     : NodeStatus := .active
  deriving DecidableEq, Repr

structure StatuteDoc where
  articles : List ArticleNode
  deriving DecidableEq, Repr

structure InboundCitation where
  citationId      : String
  sourceArticle   : String
  targetArticle   : String
  targetParagraph : Option Nat := none
  deriving DecidableEq, Repr

/-! ### 2. Ortusen Eslesmeleri de Sayan Saf Karakter-Listesi Eslesme Motoru -/

/-- `needle` dizisinin `hay` icindeki tum (ortusen dahil) baslangic konumlarini sayar.
    Bos `needle` icin 0 dondurur (kapali hata icin guvenli temel). -/
def countMatchesList (needle : List Char) : List Char → Nat
  | [] => 0
  | c :: cs =>
    if needle.isEmpty then 0
    else (if needle.isPrefixOf (c :: cs) then 1 else 0) + countMatchesList needle cs

/-- Ilk `needle` eslesmesini `repl` ile degistirir; `countMatchesList needle hay == 1`
    kosulu saglanmiyorsa (0 eslesme veya >= 2 belirsiz eslesme) `none` dondurur. -/
private def replaceFirstList (needle repl : List Char) : List Char → List Char
  | [] => []
  | c :: cs =>
    if needle.isPrefixOf (c :: cs) then
      repl ++ (c :: cs).drop needle.length
    else
      c :: replaceFirstList needle repl cs

def replaceUniqueList (needle repl hay : List Char) : Option (List Char) :=
  if needle.isEmpty then none
  else if countMatchesList needle hay == 1 then
    some (replaceFirstList needle repl hay)
  else
    none

def countOccurrences (needle haystack : String) : Nat :=
  countMatchesList needle.toList haystack.toList

def replaceUniqueString (needle repl haystack : String) : Option String :=
  (replaceUniqueList needle.toList repl.toList haystack.toList).map String.ofList

/-! ### 3. Degisiklik Islem Dilbilgisi (PatchOp) ve Kapali Hatalar (PatchError) -/

inductive PatchOpKind where
  | replacePhrase               (targetParagraph : Option Nat) (oldPhrase newPhrase : String)
  | deletePhrase                (targetParagraph : Option Nat) (oldPhrase : String)
  | insertPhraseAfter           (targetParagraph : Option Nat) (anchorPhrase insertedPhrase : String)
  | insertPhraseBefore          (targetParagraph : Option Nat) (anchorPhrase insertedPhrase : String)
  | appendPhrase                (targetParagraph : Option Nat) (appendedText : String)
  | replaceParagraph            (targetParagraph : Nat) (newText : String)
  | insertParagraphAfter        (afterOrdinal : Nat) (newText : String)
  | appendParagraph             (newText : String)
  | repealParagraphPreserveSlot (targetParagraph : Nat) (markerText : String)
  | repealParagraphShift        (targetParagraph : Nat)
  | moveParagraphSlot           (fromOrdinal toOrdinal : Nat)
  | replaceArticle              (newHeading : String) (newParagraphs : List ParagraphNode)
  | addArticle                  (heading : String) (paragraphs : List ParagraphNode)
  | repealArticle
  | reenactArticle              (heading : String) (paragraphs : List ParagraphNode)
  | unsupportedOp               (reason : String)
  deriving DecidableEq, Repr

def PatchOpKind.tag : PatchOpKind → String
  | .replacePhrase ..               => "replacePhrase"
  | .deletePhrase ..                => "deletePhrase"
  | .insertPhraseAfter ..           => "insertPhraseAfter"
  | .insertPhraseBefore ..          => "insertPhraseBefore"
  | .appendPhrase ..                => "appendPhrase"
  | .replaceParagraph ..            => "replaceParagraph"
  | .insertParagraphAfter ..        => "insertParagraphAfter"
  | .appendParagraph ..             => "appendParagraph"
  | .repealParagraphPreserveSlot .. => "repealParagraphPreserveSlot"
  | .repealParagraphShift ..        => "repealParagraphShift"
  | .moveParagraphSlot ..           => "moveParagraphSlot"
  | .replaceArticle ..              => "replaceArticle"
  | .addArticle ..                  => "addArticle"
  | .repealArticle                  => "repealArticle"
  | .reenactArticle ..              => "reenactArticle"
  | .unsupportedOp ..               => "unsupportedOp"

structure PatchOp where
  opId          : String
  targetArticle : String
  kind          : PatchOpKind
  deriving DecidableEq, Repr

inductive PatchError where
  | targetArticleNotFound    (opId articleKey : String)
  | targetParagraphNotFound  (opId articleKey : String) (ordinal : Nat)
  | paragraphAlreadyRepealed (opId articleKey : String) (ordinal : Nat)
  | duplicateArticleKey      (opId articleKey : String)
  | emptyNeedle              (opId articleKey : String)
  | phraseNotFound           (opId articleKey phrase : String)
  | ambiguousPhraseMatch     (opId articleKey phrase : String) (matchCount : Nat)
  | articleAlreadyRepealed   (opId articleKey : String)
  | articleNotRepealed       (opId articleKey : String)
  | invalidAfterOrdinal      (opId articleKey : String) (afterOrdinal : Nat)
  | targetSlotOccupied       (opId articleKey : String) (ordinal : Nat)
  | unsupportedOperation     (opId articleKey reason : String)
  deriving DecidableEq, Repr

def PatchError.code : PatchError → String
  | .targetArticleNotFound ..    => "target_article_not_found"
  | .targetParagraphNotFound ..  => "target_paragraph_not_found"
  | .paragraphAlreadyRepealed .. => "paragraph_already_repealed"
  | .duplicateArticleKey ..      => "duplicate_article_key"
  | .emptyNeedle ..              => "empty_needle"
  | .phraseNotFound ..           => "phrase_not_found"
  | .ambiguousPhraseMatch ..     => "ambiguous_phrase_match"
  | .articleAlreadyRepealed ..   => "article_already_repealed"
  | .articleNotRepealed ..       => "article_not_repealed"
  | .invalidAfterOrdinal ..      => "invalid_after_ordinal"
  | .targetSlotOccupied ..       => "target_slot_occupied"
  | .unsupportedOperation ..     => "unsupported_operation"

def PatchError.message : PatchError → String
  | .targetArticleNotFound op a       => s!"{op}: target article '{a}' not found"
  | .targetParagraphNotFound op a p   => s!"{op}: target paragraph {p} in '{a}' not found"
  | .paragraphAlreadyRepealed op a p  => s!"{op}: paragraph {p} in '{a}' is already repealed or annulled"
  | .duplicateArticleKey op a         => s!"{op}: article '{a}' already exists"
  | .emptyNeedle op a                 => s!"{op}: empty search phrase in '{a}'"
  | .phraseNotFound op a ph           => s!"{op}: phrase not found in '{a}': {ph}"
  | .ambiguousPhraseMatch op a ph n   => s!"{op}: ambiguous phrase ({n} matches) in '{a}': {ph}"
  | .articleAlreadyRepealed op a      => s!"{op}: article '{a}' is already repealed"
  | .articleNotRepealed op a          => s!"{op}: article '{a}' is not repealed (cannot reenact)"
  | .invalidAfterOrdinal op a k       => s!"{op}: afterOrdinal {k} is zero or not an existing paragraph ordinal in '{a}'"
  | .targetSlotOccupied op a k        => s!"{op}: destination paragraph slot {k} in '{a}' is already occupied"
  | .unsupportedOperation op a r      => s!"{op}: unsupported operation on '{a}': {r}"

/-! ### 4. Sira (Teselsul) Haritasi, Turetme Izi ve Kirik Atif Tipleri -/

structure OrdinalMapping where
  articleKey : String
  oldOrdinal : Nat
  newOrdinal : Option Nat   -- `none` = fikra mulga / kaldirildi
  deriving DecidableEq, Repr

structure PatchTraceStep where
  opId          : String
  targetArticle : String
  opKind        : String
  shiftedCount  : Nat
  deriving DecidableEq, Repr

structure ApplyOpResult where
  doc          : StatuteDoc
  ordinalMaps  : List OrdinalMapping
  articleEvent : Option (String × Bool) := none -- `(artKey, true)` = repealed, `(artKey, false)` = reenacted
  traceStep    : PatchTraceStep
  deriving DecidableEq, Repr

structure ApplyBillResult where
  doc           : StatuteDoc
  ordinalSteps  : List (List OrdinalMapping)
  articleEvents : List (String × Bool)
  trace         : List PatchTraceStep
  deriving DecidableEq, Repr

inductive BrokenCitationReason where
  | targetArticleRepealed
  | targetParagraphRepealed (oldOrdinal : Nat)
  | targetParagraphShifted  (oldOrdinal newOrdinal : Nat)
  deriving DecidableEq, Repr

structure BrokenCitation where
  citationId      : String
  sourceArticle   : String
  targetArticle   : String
  targetParagraph : Option Nat
  reason          : BrokenCitationReason
  deriving DecidableEq, Repr

/-! ### 5. Yardimci Belge ve Fikra Arama / Guncelleme Fonksiyonlari -/

def findArticle (doc : StatuteDoc) (key : String) : Option ArticleNode :=
  doc.articles.find? (fun a => a.articleKey == key)

def findParagraph (art : ArticleNode) (ord : Nat) : Option ParagraphNode :=
  art.paragraphs.find? (fun p => p.ordinal == ord)

def updateArticleInList (key : String) (f : ArticleNode → ArticleNode) :
    List ArticleNode → List ArticleNode
  | [] => []
  | a :: rest =>
    if a.articleKey == key then f a :: rest
    else a :: updateArticleInList key f rest

def updateParagraphInList (ord : Nat) (f : ParagraphNode → ParagraphNode) :
    List ParagraphNode → List ParagraphNode
  | [] => []
  | p :: rest =>
    if p.ordinal == ord then f p :: rest
    else p :: updateParagraphInList ord f rest

def maxOrdinal (ps : List ParagraphNode) : Nat :=
  ps.foldl (fun acc p => Nat.max acc p.ordinal) 0

/-- Teselsul (kaydirma) fonksiyonu: `afterOrd` sonrasina fikra eklendiginde eski `m`
    numarasinin yeni numarasini verir. -/
def shiftAfter (afterOrd m : Nat) : Nat :=
  if m > afterOrd then m + 1 else m

/-- `delOrd` fikrasi kaldirilip sonraki fikralar bir yukari kaydirildiginda eski `m`
    numarasinin yeni numarasini verir. -/
def shiftRemove (delOrd m : Nat) : Option Nat :=
  if m == delOrd then none
  else if m > delOrd then some (m - 1)
  else some m

/-- Tek bir paragraf uzerinde benzersiz ibare degisikligi uygular. -/
def applyUniqueEditToParagraph
    (opId artKey needle repl : String) (p : ParagraphNode) : Except PatchError ParagraphNode :=
  if needle.isEmpty then .error (.emptyNeedle opId artKey)
  else
    let cnt := countOccurrences needle p.text
    if cnt == 0 then .error (.phraseNotFound opId artKey needle)
    else if cnt > 1 then .error (.ambiguousPhraseMatch opId artKey needle cnt)
    else
      match replaceUniqueString needle repl p.text with
      | some newTxt => .ok { p with text := newTxt }
      | none        => .error (.ambiguousPhraseMatch opId artKey needle cnt)

/-- Bir maddenin tum aktif fikralari uzerinde ibare arar; yalniz toplam eslesme
    sayisi TAM OLARAK 1 ise o fikrada degisiklik yapar (0 veya >=2 eslesmede kapali hata). -/
def applyUniqueEditArticleWide
    (opId artKey needle repl : String) (art : ArticleNode) : Except PatchError ArticleNode :=
  if needle.isEmpty then .error (.emptyNeedle opId artKey)
  else
    let counts := art.paragraphs.map fun p =>
      if p.status == .active then (p.ordinal, countOccurrences needle p.text) else (p.ordinal, 0)
    let total := counts.foldl (fun acc (_, c) => acc + c) 0
    if total == 0 then .error (.phraseNotFound opId artKey needle)
    else if total > 1 then .error (.ambiguousPhraseMatch opId artKey needle total)
    else
      match counts.find? (fun (_, c) => c == 1) with
      | none => .error (.phraseNotFound opId artKey needle)
      | some (ord, _) =>
        match findParagraph art ord with
        | none => .error (.targetParagraphNotFound opId artKey ord)
        | some p =>
          match applyUniqueEditToParagraph opId artKey needle repl p with
          | .error e => .error e
          | .ok p' =>
            .ok { art with paragraphs := updateParagraphInList ord (fun _ => p') art.paragraphs }

/-- Fikra hedefli (`some ord`) veya madde genelinde (`none`) tekil ibare duzenlemesi. -/
def applyPhraseTransform
    (opId artKey : String) (targetPara : Option Nat) (needle repl : String)
    (art : ArticleNode) : Except PatchError ArticleNode :=
  match targetPara with
  | some ord =>
    match findParagraph art ord with
    | none => .error (.targetParagraphNotFound opId artKey ord)
    | some p =>
      if p.status != .active then .error (.targetParagraphNotFound opId artKey ord)
      else
        match applyUniqueEditToParagraph opId artKey needle repl p with
        | .error e => .error e
        | .ok p' =>
          .ok { art with paragraphs := updateParagraphInList ord (fun _ => p') art.paragraphs }
  | none =>
    applyUniqueEditArticleWide opId artKey needle repl art

private def startsWithClosingPunct (s : String) : Bool :=
  s.startsWith "," || s.startsWith ";" || s.startsWith "." || s.startsWith ":" || s.startsWith ")"

private def appendTextWithSpace (base addition : String) : String :=
  if base.isEmpty then addition
  else if base.endsWith " " || addition.startsWith " " || startsWithClosingPunct addition then base ++ addition
  else base ++ " " ++ addition

private def insertParagraphInList (afterOrd : Nat) (newText : String) :
    List ParagraphNode → List ParagraphNode
  | ps =>
    let shifted := ps.map fun p => { p with ordinal := shiftAfter afterOrd p.ordinal }
    let before := shifted.filter (fun p => p.ordinal ≤ afterOrd)
    let after := shifted.filter (fun p => p.ordinal > afterOrd)
    let inserted : ParagraphNode := { ordinal := afterOrd + 1, text := newText, status := .active }
    before ++ [inserted] ++ after

/-! ### 6. Tekil Islem Uygulayicisi (`applyOp`) ve Kanun Derleyicisi (`applyBill`) -/

def applyOp (doc : StatuteDoc) (op : PatchOp) : Except PatchError ApplyOpResult :=
  let key := op.targetArticle
  let mkRes (arts : List ArticleNode) (omaps : List OrdinalMapping)
      (artEvt : Option (String × Bool) := none) : ApplyOpResult :=
    let shiftedCnt := omaps.countP fun m => m.newOrdinal != some m.oldOrdinal
    { doc := { articles := arts }
      ordinalMaps := omaps
      articleEvent := artEvt
      traceStep := {
        opId := op.opId
        targetArticle := key
        opKind := op.kind.tag
        shiftedCount := shiftedCnt
      } }
  match op.kind with
  | .unsupportedOp reason =>
    .error (.unsupportedOperation op.opId key reason)
  | .addArticle heading paragraphs =>
    match findArticle doc key with
    | some _ => .error (.duplicateArticleKey op.opId key)
    | none =>
      let newArt : ArticleNode := {
        articleKey := key, heading := heading, paragraphs := paragraphs, status := .active
      }
      .ok (mkRes (doc.articles ++ [newArt]) [])
  | .replacePhrase targetPara oldPh newPh =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        match applyPhraseTransform op.opId key targetPara oldPh newPh art with
        | .error e => .error e
        | .ok art' => .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .deletePhrase targetPara oldPh =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        match applyPhraseTransform op.opId key targetPara oldPh "" art with
        | .error e => .error e
        | .ok art' => .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .insertPhraseAfter targetPara anchor ins =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        let repl := appendTextWithSpace anchor ins
        match applyPhraseTransform op.opId key targetPara anchor repl art with
        | .error e => .error e
        | .ok art' => .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .insertPhraseBefore targetPara anchor ins =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        let repl := appendTextWithSpace ins anchor
        match applyPhraseTransform op.opId key targetPara anchor repl art with
        | .error e => .error e
        | .ok art' => .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .appendPhrase targetPara added =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        let ordOpt : Option Nat :=
          match targetPara with
          | some o => some o
          | none =>
            match art.paragraphs.reverse.find? (fun p => p.status == .active) with
            | some lastP => some lastP.ordinal
            | none => none
        match ordOpt with
        | none => .error (.targetParagraphNotFound op.opId key 1)
        | some ord =>
          match findParagraph art ord with
          | none => .error (.targetParagraphNotFound op.opId key ord)
          | some p =>
            if p.status != .active then .error (.targetParagraphNotFound op.opId key ord)
            else
              let p' := { p with text := appendTextWithSpace p.text added }
              let art' := { art with paragraphs := updateParagraphInList ord (fun _ => p') art.paragraphs }
              .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .replaceParagraph targetOrd newText =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        match findParagraph art targetOrd with
        | none => .error (.targetParagraphNotFound op.opId key targetOrd)
        | some p =>
          if p.status != .active then .error (.paragraphAlreadyRepealed op.opId key targetOrd)
          else
            let p' := { p with text := newText, status := .active }
            let art' := { art with paragraphs := updateParagraphInList targetOrd (fun _ => p') art.paragraphs }
            .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .insertParagraphAfter afterOrd newText =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else if afterOrd == 0 || !(art.paragraphs.any fun p => p.ordinal == afterOrd) then
        .error (.invalidAfterOrdinal op.opId key afterOrd)
      else
        let omaps : List OrdinalMapping :=
          art.paragraphs.map fun p =>
            { articleKey := key, oldOrdinal := p.ordinal, newOrdinal := some (shiftAfter afterOrd p.ordinal) }
        let art' := { art with paragraphs := insertParagraphInList afterOrd newText art.paragraphs }
        .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps)
  | .appendParagraph newText =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        let nextOrd := maxOrdinal art.paragraphs + 1
        let art' := { art with paragraphs := art.paragraphs ++ [{ ordinal := nextOrd, text := newText, status := .active }] }
        .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [])
  | .repealParagraphPreserveSlot targetOrd markerText =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        match findParagraph art targetOrd with
        | none => .error (.targetParagraphNotFound op.opId key targetOrd)
        | some p =>
          if p.status != .active then .error (.paragraphAlreadyRepealed op.opId key targetOrd)
          else
            let omaps : List OrdinalMapping :=
              art.paragraphs.map fun q =>
                { articleKey := key
                  oldOrdinal := q.ordinal
                  newOrdinal := if q.ordinal == targetOrd then none else some q.ordinal }
            let art' := {
              art with
              paragraphs := updateParagraphInList targetOrd (fun q => { q with text := markerText, status := .repealed }) art.paragraphs
            }
            .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps)
  | .repealParagraphShift targetOrd =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        match findParagraph art targetOrd with
        | none => .error (.targetParagraphNotFound op.opId key targetOrd)
        | some p =>
          if p.status != .active then .error (.paragraphAlreadyRepealed op.opId key targetOrd)
          else
            let omaps : List OrdinalMapping :=
              art.paragraphs.map fun q =>
                { articleKey := key
                  oldOrdinal := q.ordinal
                  newOrdinal := shiftRemove targetOrd q.ordinal }
            let ps' := art.paragraphs.filterMap fun q =>
              match shiftRemove targetOrd q.ordinal with
              | none => none
              | some newO => some { q with ordinal := newO }
            let art' := { art with paragraphs := ps' }
            .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps)
  | .moveParagraphSlot fromOrd toOrd =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else if toOrd == 0 then .error (.invalidAfterOrdinal op.opId key toOrd)
      else
        match findParagraph art fromOrd with
        | none => .error (.targetParagraphNotFound op.opId key fromOrd)
        | some _ =>
          if fromOrd == toOrd then
            .error (.targetSlotOccupied op.opId key toOrd)
          else
            match findParagraph art toOrd with
            | some _ => .error (.targetSlotOccupied op.opId key toOrd)
            | none =>
              let omaps : List OrdinalMapping :=
                art.paragraphs.map fun q =>
                  { articleKey := key
                    oldOrdinal := q.ordinal
                    newOrdinal := if q.ordinal == fromOrd then some toOrd else some q.ordinal }
              let ps' := updateParagraphInList fromOrd (fun q => { q with ordinal := toOrd }) art.paragraphs
              let art' := { art with paragraphs := ps' }
              .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps)
  | .replaceArticle newHeading newParagraphs =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status != .active then .error (.articleAlreadyRepealed op.opId key)
      else
        let effHeading := if newHeading.isEmpty then art.heading else newHeading
        let omaps : List OrdinalMapping :=
          art.paragraphs.map fun p =>
            { articleKey := key
              oldOrdinal := p.ordinal
              newOrdinal := if newParagraphs.any (fun np => np.ordinal == p.ordinal && np.status == .active) then some p.ordinal else none }
        let art' := { art with heading := effHeading, paragraphs := newParagraphs, status := .active }
        .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps)
  | .repealArticle =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status == .repealed then .error (.articleAlreadyRepealed op.opId key)
      else
        let art' := { art with status := .repealed }
        .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) [] (some (key, true)))
  | .reenactArticle newHeading newParagraphs =>
    match findArticle doc key with
    | none => .error (.targetArticleNotFound op.opId key)
    | some art =>
      if art.status == .active then .error (.articleNotRepealed op.opId key)
      else
        let effHeading := if newHeading.isEmpty then art.heading else newHeading
        let omaps : List OrdinalMapping :=
          art.paragraphs.map fun p =>
            { articleKey := key
              oldOrdinal := p.ordinal
              newOrdinal := if newParagraphs.any (fun np => np.ordinal == p.ordinal && np.status == .active) then some p.ordinal else none }
        let art' := { art with heading := effHeading, paragraphs := newParagraphs, status := .active }
        .ok (mkRes (updateArticleInList key (fun _ => art') doc.articles) omaps (some (key, false)))

/-- Coklu islem boyunca bir fıkra numarasinin net son konumunu bilesimsel olarak izler.
    `evalOrdinalSteps (s1 ++ s2)` birebir birlesmeli (functorial) davranir. -/
def evalOrdinalSteps : List (List OrdinalMapping) → String → Nat → Option Nat
  | [], _, cur => some cur
  | step :: rest, artKey, cur =>
    match step.find? (fun m => m.articleKey == artKey && m.oldOrdinal == cur) with
    | none => evalOrdinalSteps rest artKey cur
    | some m =>
      match m.newOrdinal with
      | none => none
      | some nextOrd => evalOrdinalSteps rest artKey nextOrd

/-- Coklu islem sonunda bir maddenin mulga kalip kalmadigini bilesimsel olarak hesaplar
    (`repealArticle` ardindan `reenactArticle` gelirse `false` doner). -/
def isArticleRepealedAtEnd (events : List (String × Bool)) (artKey : String) : Bool :=
  events.foldl (fun acc (k, isRep) => if k == artKey then isRep else acc) false

/-- Baslangic belgesindeki tum fikralar icin birlesik net `OrdinalMapping` tablosunu uretir. -/
def netOrdinalMaps (initialDoc : StatuteDoc) (steps : List (List OrdinalMapping)) : List OrdinalMapping :=
  initialDoc.articles.flatMap fun art =>
    art.paragraphs.filterMap fun p =>
      let finalOrd := evalOrdinalSteps steps art.articleKey p.ordinal
      if finalOrd != some p.ordinal then
        some { articleKey := art.articleKey, oldOrdinal := p.ordinal, newOrdinal := finalOrd }
      else none

/-- Son durumda mulga kalmis benzersiz madde anahtarlarini dondurur. -/
def finalRepealedArticles (events : List (String × Bool)) : List String :=
  let keys := events.foldl (fun acc (k, _) => if acc.contains k then acc else acc ++ [k]) []
  keys.filter (isArticleRepealedAtEnd events)

def mergeBillResults (r1 r2 : ApplyBillResult) : ApplyBillResult :=
  { doc := r2.doc
    ordinalSteps := r1.ordinalSteps ++ r2.ordinalSteps
    articleEvents := r1.articleEvents ++ r2.articleEvents
    trace := r1.trace ++ r2.trace }

def applyBill (doc : StatuteDoc) : List PatchOp → Except PatchError ApplyBillResult
  | [] =>
    .ok { doc := doc, ordinalSteps := [], articleEvents := [], trace := [] }
  | op :: rest =>
    match applyOp doc op with
    | .error e => .error e
    | .ok r1 =>
      match applyBill r1.doc rest with
      | .error e => .error e
      | .ok r2 =>
        let ev1 := match r1.articleEvent with | some ev => [ev] | none => []
        let st1 := if r1.ordinalMaps.isEmpty then [] else [r1.ordinalMaps]
        .ok {
          doc := r2.doc
          ordinalSteps := st1 ++ r2.ordinalSteps
          articleEvents := ev1 ++ r2.articleEvents
          trace := r1.traceStep :: r2.trace
        }

/-- Bir kanun degisikligi sonucunda kirilan dis atiflari bilesimsel olarak tespit eder. -/
def detectBrokenCitations
    (res : ApplyBillResult) (citations : List InboundCitation) : List BrokenCitation :=
  citations.filterMap fun c =>
    if isArticleRepealedAtEnd res.articleEvents c.targetArticle then
      some {
        citationId := c.citationId
        sourceArticle := c.sourceArticle
        targetArticle := c.targetArticle
        targetParagraph := c.targetParagraph
        reason := .targetArticleRepealed
      }
    else
      match c.targetParagraph with
      | none => none
      | some ord =>
        match evalOrdinalSteps res.ordinalSteps c.targetArticle ord with
        | none =>
          some {
            citationId := c.citationId
            sourceArticle := c.sourceArticle
            targetArticle := c.targetArticle
            targetParagraph := some ord
            reason := .targetParagraphRepealed ord
          }
        | some newOrd =>
          if newOrd != ord then
            some {
              citationId := c.citationId
              sourceArticle := c.sourceArticle
              targetArticle := c.targetArticle
              targetParagraph := some ord
              reason := .targetParagraphShifted ord newOrd
            }
          else none

/-! ### 7. Evrensel Lean 4 Teoremleri (Sifir `sorry`, Sifir `native_decide`, Sifir Ozel Aksiyom) -/

theorem countMatchesList_nil_needle (hay : List Char) :
    countMatchesList [] hay = 0 := by
  cases hay <;> rfl

theorem replaceUniqueList_requires_unique_match
    (needle repl hay out : List Char)
    (h : replaceUniqueList needle repl hay = some out) :
    needle ≠ [] ∧ countMatchesList needle hay = 1 := by
  unfold replaceUniqueList at h
  cases hEmpty : needle.isEmpty
  · simp [hEmpty] at h
    have hNe : needle ≠ [] := by
      intro hEq
      subst hEq
      simp at hEmpty
    exact ⟨hNe, h.1⟩
  · simp [hEmpty] at h

theorem replaceUniqueList_ambiguous_none
    (needle repl hay : List Char)
    (hNe : countMatchesList needle hay ≠ 1) :
    replaceUniqueList needle repl hay = none := by
  unfold replaceUniqueList
  cases needle.isEmpty
  · simp [hNe]
  · simp

theorem overlapping_needle_rejected_as_ambiguous :
    countOccurrences "aa" "aaa" = 2 ∧ replaceUniqueString "aa" "bb" "aaa" = none := by
  decide

theorem applyOp_unsupported_always_errors
    (doc : StatuteDoc) (opId artKey reason : String) :
    applyOp doc { opId := opId, targetArticle := artKey, kind := .unsupportedOp reason } =
      .error (.unsupportedOperation opId artKey reason) := by
  rfl

private theorem find?_updateArticleInList_ne
    (arts : List ArticleNode) (key k : String) (f : ArticleNode → ArticleNode)
    (hNe : k ≠ key)
    (hKeep : ∀ a, a.articleKey = key → (f a).articleKey = key) :
    (updateArticleInList key f arts).find? (fun a => a.articleKey == k) =
      arts.find? (fun a => a.articleKey == k) := by
  induction arts with
  | nil => rfl
  | cons a rest ih =>
    simp only [updateArticleInList]
    by_cases hEq : a.articleKey == key
    · simp only [hEq, ↓reduceIte]
      have hArtEq : a.articleKey = key := eq_of_beq hEq
      have hFKept : (f a).articleKey = key := hKeep a hArtEq
      have hANe : (a.articleKey == k) = false :=
        beq_false_of_ne (fun h => hNe (h.symm.trans hArtEq))
      have hFNe : ((f a).articleKey == k) = false :=
        beq_false_of_ne (fun h => hNe (h.symm.trans hFKept))
      simp [List.find?, hANe, hFNe]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.find?]
      cases (a.articleKey == k)
      · exact ih
      · rfl

private theorem find?_append_singleton_ne
    (arts : List ArticleNode) (newArt : ArticleNode) (k : String)
    (hNe : k ≠ newArt.articleKey) :
    (arts ++ [newArt]).find? (fun a => a.articleKey == k) =
      arts.find? (fun a => a.articleKey == k) := by
  induction arts with
  | nil =>
    have hF : (newArt.articleKey == k) = false := beq_false_of_ne (fun h => hNe h.symm)
    simp [List.find?, hF]
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    cases (a.articleKey == k)
    · exact ih
    · rfl

private theorem find?_updateParagraphInList_ne
    (ps : List ParagraphNode) (ord q : Nat) (f : ParagraphNode → ParagraphNode)
    (hNe : q ≠ ord)
    (hKeep : ∀ p, p.ordinal = ord → (f p).ordinal = ord) :
    (updateParagraphInList ord f ps).find? (fun p => p.ordinal == q) =
      ps.find? (fun p => p.ordinal == q) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [updateParagraphInList]
    by_cases hEq : p.ordinal == ord
    · simp only [hEq, ↓reduceIte]
      have hPEq : p.ordinal = ord := eq_of_beq hEq
      have hFKept : (f p).ordinal = ord := hKeep p hPEq
      have hPNe : (p.ordinal == q) = false :=
        beq_false_of_ne (fun h => hNe (h.symm.trans hPEq))
      have hFNe : ((f p).ordinal == q) = false :=
        beq_false_of_ne (fun h => hNe (h.symm.trans hFKept))
      simp [List.find?, hPNe, hFNe]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, List.find?]
      cases (p.ordinal == q)
      · exact ih
      · rfl

private theorem findArticle_key_eq (doc : StatuteDoc) (k : String) (art : ArticleNode)
    (h : findArticle doc k = some art) : art.articleKey = k := by
  unfold findArticle at h
  have hBeq := List.find?_some h
  exact eq_of_beq hBeq

private theorem findParagraph_ord_eq (art : ArticleNode) (ord : Nat) (p : ParagraphNode)
    (h : findParagraph art ord = some p) : p.ordinal = ord := by
  unfold findParagraph at h
  have hBeq := List.find?_some h
  exact eq_of_beq hBeq

private theorem applyUniqueEditToParagraph_preserves_ord
    (opId artKey needle repl : String) (p p' : ParagraphNode)
    (h : applyUniqueEditToParagraph opId artKey needle repl p = .ok p') :
    p'.ordinal = p.ordinal := by
  unfold applyUniqueEditToParagraph at h
  by_cases h1 : needle.isEmpty = true
  · simp [h1] at h
  · by_cases h2 : (countOccurrences needle p.text == 0) = true
    · simp [h1, h2] at h
    · by_cases h3 : countOccurrences needle p.text > 1
      · simp [h1, h2, h3] at h
      · cases h4 : replaceUniqueString needle repl p.text with
        | none => simp [h1, h2, h3, h4] at h
        | some newTxt =>
          simp [h1, h2, h3, h4] at h
          subst h
          rfl

private theorem applyPhraseTransform_preserves_key
    (opId artKey : String) (targetPara : Option Nat) (needle repl : String)
    (art art' : ArticleNode)
    (h : applyPhraseTransform opId artKey targetPara needle repl art = .ok art') :
    art'.articleKey = art.articleKey := by
  unfold applyPhraseTransform at h
  cases targetPara with
  | some ord =>
    simp only [] at h
    cases hP : findParagraph art ord with
    | none => simp [hP] at h
    | some p =>
      simp only [hP] at h
      split at h
      · cases h
      · cases hE : applyUniqueEditToParagraph opId artKey needle repl p with
        | error e => simp [hE] at h
        | ok p' => simp only [hE, Except.ok.injEq] at h; subst h; rfl
  | none =>
    simp only [applyUniqueEditArticleWide] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h; rfl

/-- Evrensel Cerceve Korunumu (Madde Duzeyi):
    Hangi islem uygulanirsa uygulansin, hedef madde disindaki hicbir madde degismez. -/
theorem applyOp_frame_other_articles
    (doc : StatuteDoc) (op : PatchOp) (res : ApplyOpResult)
    (hOk : applyOp doc op = .ok res)
    (k : String) (hNe : k ≠ op.targetArticle) :
    findArticle res.doc k = findArticle doc k := by
  unfold findArticle
  unfold applyOp at hOk
  cases hKind : op.kind with
  | replacePhrase tp oldPh newPh =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      split at hOk
      · cases hOk
      · cases hT : applyPhraseTransform op.opId op.targetArticle tp oldPh newPh art with
        | error e => simp [hT] at hOk
        | ok art' =>
          simp only [hT, Except.ok.injEq] at hOk
          have hKey := applyPhraseTransform_preserves_key _ _ _ _ _ art art' hT
          have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
          subst hOk
          exact find?_updateArticleInList_ne doc.articles op.targetArticle k (fun _ => art') hNe
            (fun _ _ => hKey.trans hArtKey)
  | deletePhrase tp oldPh =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      split at hOk
      · cases hOk
      · cases hT : applyPhraseTransform op.opId op.targetArticle tp oldPh "" art with
        | error e => simp [hT] at hOk
        | ok art' =>
          simp only [hT, Except.ok.injEq] at hOk
          have hKey := applyPhraseTransform_preserves_key _ _ _ _ _ art art' hT
          have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
          subst hOk
          exact find?_updateArticleInList_ne doc.articles op.targetArticle k (fun _ => art') hNe
            (fun _ _ => hKey.trans hArtKey)
  | insertPhraseAfter tp anchor ins =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      split at hOk
      · cases hOk
      · cases hT : applyPhraseTransform op.opId op.targetArticle tp anchor (appendTextWithSpace anchor ins) art with
        | error e => simp [hT] at hOk
        | ok art' =>
          simp only [hT, Except.ok.injEq] at hOk
          have hKey := applyPhraseTransform_preserves_key _ _ _ _ _ art art' hT
          have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
          subst hOk
          exact find?_updateArticleInList_ne doc.articles op.targetArticle k (fun _ => art') hNe
            (fun _ _ => hKey.trans hArtKey)
  | insertPhraseBefore tp anchor ins =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      split at hOk
      · cases hOk
      · cases hT : applyPhraseTransform op.opId op.targetArticle tp anchor (appendTextWithSpace ins anchor) art with
        | error e => simp [hT] at hOk
        | ok art' =>
          simp only [hT, Except.ok.injEq] at hOk
          have hKey := applyPhraseTransform_preserves_key _ _ _ _ _ art art' hT
          have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
          subst hOk
          exact find?_updateArticleInList_ne doc.articles op.targetArticle k (fun _ => art') hNe
            (fun _ _ => hKey.trans hArtKey)
  | appendPhrase tp added =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · cases hOk
              exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
                (fun _ _ => hArtKey)
  | replaceParagraph targetOrd newText =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · cases hOk
            exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
              (fun _ _ => hArtKey)
  | insertParagraphAfter afterOrd newText =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · cases hOk
          exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
            (fun _ _ => hArtKey)
  | appendParagraph newText =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · cases hOk
        exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
          (fun _ _ => hArtKey)
  | repealParagraphPreserveSlot targetOrd markerText =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · cases hOk
            exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
              (fun _ _ => hArtKey)
  | repealParagraphShift targetOrd =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · cases hOk
            exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
              (fun _ _ => hArtKey)
  | moveParagraphSlot fromOrd toOrd =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · split at hOk
              · cases hOk
              · cases hOk
                exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
                  (fun _ _ => hArtKey)
  | replaceArticle newHeading newParagraphs =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · cases hOk
        exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
          (fun _ _ => hArtKey)
  | addArticle heading paragraphs =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | some _ => simp [hA] at hOk
    | none =>
      simp only [hA, Except.ok.injEq] at hOk
      subst hOk
      exact find?_append_singleton_ne doc.articles _ k hNe
  | repealArticle =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · cases hOk
        exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
          (fun _ _ => hArtKey)
  | reenactArticle heading paragraphs =>
    simp only [hKind] at hOk
    cases hA : findArticle doc op.targetArticle with
    | none => simp [hA] at hOk
    | some art =>
      simp only [hA] at hOk
      have hArtKey : art.articleKey = op.targetArticle := findArticle_key_eq doc op.targetArticle art hA
      split at hOk
      · cases hOk
      · cases hOk
        exact find?_updateArticleInList_ne doc.articles op.targetArticle k _ hNe
          (fun _ _ => hArtKey)
  | unsupportedOp reason =>
    simp only [hKind] at hOk
    cases hOk

/-- Evrensel Cerceve Korunumu (Coklu Islem / Kanun Duzeyi):
    Kanundaki hicbir islemin hedefi olmayan madde, tum kanun uygulandiktan sonra
    birebir ayni kalir. -/
theorem applyBill_frame_untouched_articles
    (doc : StatuteDoc) (ops : List PatchOp) (res : ApplyBillResult)
    (hOk : applyBill doc ops = .ok res)
    (k : String) (hUntouched : ∀ op ∈ ops, k ≠ op.targetArticle) :
    findArticle res.doc k = findArticle doc k := by
  induction ops generalizing doc res with
  | nil =>
    simp [applyBill] at hOk
    subst hOk
    rfl
  | cons op rest ih =>
    simp only [applyBill] at hOk
    cases h1 : applyOp doc op with
    | error e => simp [h1] at hOk
    | ok r1 =>
      simp only [h1] at hOk
      cases h2 : applyBill r1.doc rest with
      | error e => simp [h2] at hOk
      | ok r2 =>
        simp only [h2, Except.ok.injEq] at hOk
        subst hOk
        have hStep1 : findArticle r1.doc k = findArticle doc k :=
          applyOp_frame_other_articles doc op r1 h1 k (hUntouched op (List.mem_cons_self ..))
        have hStep2 : findArticle r2.doc k = findArticle r1.doc k :=
          ih r1.doc r2 h2 (fun o ho => hUntouched o (List.mem_cons_of_mem op ho))
        exact hStep2.trans hStep1

/-- Evrensel Cerceve Korunumu (Fikra Duzeyi):
    Belirli bir `ord` fikrasina yonelen ibare degisikligi, ayni maddedeki
    `q != ord` olan diger hicbir fikrayi degistirmez. -/
theorem applyPhraseTransform_frame_other_paragraphs
    (opId artKey : String) (ord q : Nat) (needle repl : String)
    (art art' : ArticleNode)
    (hOk : applyPhraseTransform opId artKey (some ord) needle repl art = .ok art')
    (hNe : q ≠ ord) :
    findParagraph art' q = findParagraph art q := by
  unfold findParagraph
  unfold applyPhraseTransform at hOk
  simp only [] at hOk
  cases hP : findParagraph art ord with
  | none => simp [hP] at hOk
  | some p =>
    simp only [hP] at hOk
    split at hOk
    · cases hOk
    · cases hE : applyUniqueEditToParagraph opId artKey needle repl p with
      | error e => simp [hE] at hOk
      | ok p' =>
        simp only [hE, Except.ok.injEq] at hOk
        have hOrd := applyUniqueEditToParagraph_preserves_ord _ _ _ _ p p' hE
        have hPOrd : p.ordinal = ord := findParagraph_ord_eq art ord p hP
        subst hOk
        exact find?_updateParagraphInList_ne art.paragraphs ord q (fun _ => p') hNe
          (fun _ _ => hOrd.trans hPOrd)

/-- Evrensel Belirsizlik Reddi (Sessiz Yanlis Uygulama Imkansizligi):
    Hedef fikrada aranan ibare 0 kez veya >= 2 kez geciyorsa, `applyUniqueEditToParagraph`
    kesinlikle `.ok` dondurmez. -/
theorem applyUniqueEditToParagraph_fail_closed_if_not_unique
    (opId artKey needle repl : String) (p : ParagraphNode)
    (hNotUnique : countOccurrences needle p.text ≠ 1) :
    ∀ out, applyUniqueEditToParagraph opId artKey needle repl p ≠ .ok out := by
  intro out hOk
  unfold applyUniqueEditToParagraph at hOk
  by_cases hEmpty : needle.isEmpty
  · simp [hEmpty] at hOk
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hZero : (countOccurrences needle p.text == 0) = true
    · simp [hZero] at hOk
    · simp only [hZero] at hOk
      by_cases hGt : countOccurrences needle p.text > 1
      · simp [hGt] at hOk
      · have hCnt0 : countOccurrences needle p.text ≠ 0 := by
          intro h0; exact hZero (by simp [h0])
        have hCntLe : countOccurrences needle p.text ≤ 1 := Nat.le_of_not_lt hGt
        have hCnt1 : countOccurrences needle p.text = 1 := by omega
        exact hNotUnique hCnt1

/-- Evrensel Teselsul Birebirligi (`shiftAfter` enjektiftir):
    Iki farkli eski fikra numarasi asla ayni yeni fikra numarasina cakismaz. -/
theorem shiftAfter_injective (afterOrd m₁ m₂ : Nat)
    (h : shiftAfter afterOrd m₁ = shiftAfter afterOrd m₂) :
    m₁ = m₂ := by
  unfold shiftAfter at h
  split at h <;> split at h <;> omega

/-- Evrensel Teselsul Korunumu: `afterOrd` ve oncesindeki fikra numaralari sabit kalir. -/
theorem shiftAfter_preserves_le (afterOrd m : Nat) (h : m ≤ afterOrd) :
    shiftAfter afterOrd m = m := by
  unfold shiftAfter
  have hNot : ¬ (m > afterOrd) := Nat.not_lt.mpr h
  simp [hNot]

/-- Evrensel Yuva-Koruyan Mulga Degismezligi:
    `repealParagraphPreserveSlot` uygulandiginda hedef fikra haricindeki tum fikralarin
    eski-yeni sira haritasi birebir ozdestir (teselsul kaymasi sifirdir). -/
theorem repealPreserveSlot_preserves_sibling_ordinals
    (doc : StatuteDoc) (opId artKey marker : String) (targetOrd : Nat)
    (res : ApplyOpResult)
    (hOk : applyOp doc { opId := opId, targetArticle := artKey,
                         kind := .repealParagraphPreserveSlot targetOrd marker } = .ok res) :
    ∀ m ∈ res.ordinalMaps, m.oldOrdinal ≠ targetOrd → m.newOrdinal = some m.oldOrdinal := by
  unfold applyOp at hOk
  simp only [] at hOk
  cases hA : findArticle doc artKey with
  | none => simp [hA] at hOk
  | some art =>
    simp only [hA] at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · cases hOk
          intro m hm hNe
          simp only [List.mem_map] at hm
          rcases hm with ⟨p, _, rfl⟩
          have hBeq : (p.ordinal == targetOrd) = false := beq_false_of_ne hNe
          simp [hBeq]

private theorem applyOp_traceStep_opId
    (doc : StatuteDoc) (op : PatchOp) (res : ApplyOpResult)
    (hOk : applyOp doc op = .ok res) :
    res.traceStep.opId = op.opId := by
  unfold applyOp at hOk
  cases hK : op.kind <;> simp only [hK] at hOk
  all_goals
    repeat (first | split at hOk | (cases hOk; try rfl))
    try (cases hOk; rfl)

/-- Evrensel Turetme Izi Tamligi (Derivation Provenance):
    Basarili her kanun uygulamasinda uretilen `trace`, giristeki `ops` ile birebir
    ayni sirada ve ayni `opId` listesine sahiptir. -/
theorem applyBill_provenance_exact
    (doc : StatuteDoc) (ops : List PatchOp) (res : ApplyBillResult)
    (hOk : applyBill doc ops = .ok res) :
    res.trace.map (·.opId) = ops.map (·.opId) := by
  induction ops generalizing doc res with
  | nil =>
    simp [applyBill] at hOk
    subst hOk
    rfl
  | cons op rest ih =>
    simp only [applyBill] at hOk
    cases h1 : applyOp doc op with
    | error e => simp [h1] at hOk
    | ok r1 =>
      simp only [h1] at hOk
      cases h2 : applyBill r1.doc rest with
      | error e => simp [h2] at hOk
      | ok r2 =>
        simp only [h2, Except.ok.injEq] at hOk
        have hOpId := applyOp_traceStep_opId doc op r1 h1
        subst hOk
        simp [hOpId, ih r1.doc r2 h2]

/-- Evrensel Bilesim Saglamligi (`ops₁ ++ ops₂` sirali uygulanmasi):
    Iki kanun parcasinin birlestirilip uygulanmasi, once `ops₁` sonra `ops₂`
    uygulamasinin bilesimiyle tam olarak ozdestir. -/
theorem applyBill_composition_sound
    (doc : StatuteDoc) (ops₁ ops₂ : List PatchOp) :
    applyBill doc (ops₁ ++ ops₂) =
      match applyBill doc ops₁ with
      | .error e => .error e
      | .ok r1 =>
        match applyBill r1.doc ops₂ with
        | .error e => .error e
        | .ok r2 => .ok (mergeBillResults r1 r2) := by
  induction ops₁ generalizing doc with
  | nil =>
    simp [applyBill, mergeBillResults]
    cases applyBill doc ops₂ <;> rfl
  | cons op rest ih =>
    simp only [List.cons_append, applyBill]
    cases h1 : applyOp doc op with
    | error e => rfl
    | ok r1 =>
      simp only []
      rw [ih r1.doc]
      cases h2 : applyBill r1.doc rest with
      | error e => rfl
      | ok r2 =>
        simp only []
        cases h3 : applyBill r2.doc ops₂ with
        | error e => rfl
        | ok r3 =>
          simp [mergeBillResults, List.append_assoc]

/-- Evrensel Sira Haritasi Bilesimi (Functorial Composition):
    Iki kanun parcasinin adim haritalarinin bilesimi, once ilk adimlari sonra ikinci
    adimlari izlemekle ozdestir. -/
theorem evalOrdinalSteps_append
    (s1 s2 : List (List OrdinalMapping)) (art : String) (ord : Nat) :
    evalOrdinalSteps (s1 ++ s2) art ord =
      match evalOrdinalSteps s1 art ord with
      | none => none
      | some mid => evalOrdinalSteps s2 art mid := by
  induction s1 generalizing ord with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.cons_append, evalOrdinalSteps]
    cases step.find? (fun m => m.articleKey == art && m.oldOrdinal == ord) with
    | none => exact ih ord
    | some m =>
      simp only []
      cases m.newOrdinal with
      | none => rfl
      | some nextOrd => exact ih nextOrd

/-- Evrensel Kirik Atif Tamligi (Mulga Madde):
    Kanun sonunda mulga kalan bir maddeye yonelik her dis atif
    `detectBrokenCitations` ciktisinda zorunlu olarak raporlanir. -/
theorem detectBrokenCitations_complete_repealed_article
    (res : ApplyBillResult) (citations : List InboundCitation)
    (c : InboundCitation) (hMem : c ∈ citations)
    (hRep : isArticleRepealedAtEnd res.articleEvents c.targetArticle = true) :
    { citationId := c.citationId
      sourceArticle := c.sourceArticle
      targetArticle := c.targetArticle
      targetParagraph := c.targetParagraph
      reason := .targetArticleRepealed } ∈ detectBrokenCitations res citations := by
  unfold detectBrokenCitations
  refine List.mem_filterMap.mpr ⟨c, hMem, ?_⟩
  rw [hRep]
  rfl

/-- Evrensel Kirik Atif Tamligi (Cok Islemli Numarasi Kayan Fikra):
    Mulga kalmamis bir maddede hedef fikranin bilesimsel son numarasi `newOrd != ord`
    olarak kaymissa, o fikraya yonelik dis atif zorunlu olarak `targetParagraphShifted`
    ile raporlanir. -/
theorem detectBrokenCitations_complete_shifted_paragraph
    (res : ApplyBillResult) (citations : List InboundCitation)
    (c : InboundCitation) (ord newOrd : Nat)
    (hMem : c ∈ citations)
    (hNotRep : isArticleRepealedAtEnd res.articleEvents c.targetArticle = false)
    (hPara : c.targetParagraph = some ord)
    (hEval : evalOrdinalSteps res.ordinalSteps c.targetArticle ord = some newOrd)
    (hShifted : (newOrd != ord) = true) :
    { citationId := c.citationId
      sourceArticle := c.sourceArticle
      targetArticle := c.targetArticle
      targetParagraph := some ord
      reason := .targetParagraphShifted ord newOrd } ∈ detectBrokenCitations res citations := by
  unfold detectBrokenCitations
  refine List.mem_filterMap.mpr ⟨c, hMem, ?_⟩
  rw [hNotRep]
  simp only [Bool.false_eq_true, ↓reduceIte, hPara, hEval, hShifted]

/-- Coklu islem bilesim tanigi: `appendParagraph` ardindan `repealParagraphShift 1`
    uygulandiginda 1. fikra mulga, 2. fikra 1'e kaymis olarak tespit edilir. -/
theorem multiop_append_then_repeal_shift_detects_broken :
    let doc : StatuteDoc := {
      articles := [{
        articleKey := "5237:m-1",
        paragraphs := [{ ordinal := 1, text := "A" }, { ordinal := 2, text := "B" }]
      }]
    }
    let ops : List PatchOp := [
      { opId := "o1", targetArticle := "5237:m-1", kind := .appendParagraph "C" },
      { opId := "o2", targetArticle := "5237:m-1", kind := .repealParagraphShift 1 }
    ]
    let cits : List InboundCitation := [
      { citationId := "c1", sourceArticle := "5237:m-2", targetArticle := "5237:m-1", targetParagraph := some 2 }
    ]
    (match applyBill doc ops with
     | .ok res =>
       detectBrokenCitations res cits ==
         [{ citationId := "c1", sourceArticle := "5237:m-2", targetArticle := "5237:m-1",
            targetParagraph := some 2, reason := .targetParagraphShifted 2 1 }]
     | .error _ => false) = true := by
  decide

/-- Coklu islem bilesim tanigi: iki ardisik `insertParagraphAfter 1` eski 3. fikrayi
    `3 -> 5` olarak bilesimsel raporlar; `repealArticle` + `reenactArticle` yanlis
    mulga alarmi uretmez. -/
theorem multiop_two_inserts_and_reenact_composed :
    let doc : StatuteDoc := {
      articles := [{
        articleKey := "5237:m-1",
        paragraphs := [{ ordinal := 1, text := "A" }, { ordinal := 2, text := "B" }, { ordinal := 3, text := "C" }]
      }]
    }
    let opsIns : List PatchOp := [
      { opId := "i1", targetArticle := "5237:m-1", kind := .insertParagraphAfter 1 "X" },
      { opId := "i2", targetArticle := "5237:m-1", kind := .insertParagraphAfter 1 "Y" }
    ]
    let opsRe : List PatchOp := [
      { opId := "r1", targetArticle := "5237:m-1", kind := .repealArticle },
      { opId := "r2", targetArticle := "5237:m-1", kind := .reenactArticle "Yeni" [{ ordinal := 1, text := "A" }] }
    ]
    (match applyBill doc opsIns with
     | .ok res => evalOrdinalSteps res.ordinalSteps "5237:m-1" 3 == some 5
     | .error _ => false) = true ∧
    (match applyBill doc opsRe with
     | .ok res => !isArticleRepealedAtEnd res.articleEvents "5237:m-1" &&
                  evalOrdinalSteps res.ordinalSteps "5237:m-1" 3 == none
     | .error _ => false) = true := by
  decide

/-- Evrensel Dolu Yuva Cakisma Korumasi:
    Hedef fikra yuvasi (`toOrd`) zaten doluysa, `moveParagraphSlot` kesinlikle
    `.error (.targetSlotOccupied ...)` ile kapali-hata verir; mevcut fikrayi sessizce ezmez. -/
theorem moveParagraphSlot_occupied_fails_preserving_all
    (doc : StatuteDoc) (opId artKey : String) (fromOrd toOrd : Nat)
    (art : ArticleNode) (srcP occP : ParagraphNode)
    (hArt : findArticle doc artKey = some art)
    (hActive : art.status = .active)
    (hToPos : toOrd ≠ 0)
    (hSrc : findParagraph art fromOrd = some srcP)
    (hOcc : findParagraph art toOrd = some occP) :
    applyOp doc { opId := opId, targetArticle := artKey,
                  kind := .moveParagraphSlot fromOrd toOrd } =
      .error (.targetSlotOccupied opId artKey toOrd) := by
  unfold applyOp
  have hToBeq : (toOrd == 0) = false := beq_false_of_ne hToPos
  simp only [hArt, hActive, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hToBeq, hSrc]
  by_cases hEq : (fromOrd == toOrd) = true
  · simp [hEq]
  · simp [hEq, hOcc]

/-- Coklu Tasima Sira Duyarliligi Tanigi:
    Fikra 3 doluyken once `2 -> 3` tasimasi `.targetSlotOccupied` ile reddedilir;
    ters sira (`3 -> 4`, sonra `2 -> 3`) her iki fikrayi kayipsiz korur ve bilesimsel
    `2 -> 3`, `3 -> 4` sira haritasini uretir. -/
theorem moveParagraphSlot_ordered_sequence_preserves_both :
    let doc : StatuteDoc := {
      articles := [{
        articleKey := "5237:m-10",
        paragraphs := [
          { ordinal := 1, text := "F1" },
          { ordinal := 2, text := "F2" },
          { ordinal := 3, text := "F3" }
        ]
      }]
    }
    let naiveOps : List PatchOp := [
      { opId := "m1", targetArticle := "5237:m-10", kind := .moveParagraphSlot 2 3 },
      { opId := "m2", targetArticle := "5237:m-10", kind := .moveParagraphSlot 3 4 }
    ]
    let orderedOps : List PatchOp := [
      { opId := "m1", targetArticle := "5237:m-10", kind := .moveParagraphSlot 3 4 },
      { opId := "m2", targetArticle := "5237:m-10", kind := .moveParagraphSlot 2 3 }
    ]
    (match applyBill doc naiveOps with
     | .error (.targetSlotOccupied "m1" "5237:m-10" 3) => true
     | _ => false) = true ∧
    (match applyBill doc orderedOps with
     | .ok res =>
       evalOrdinalSteps res.ordinalSteps "5237:m-10" 1 == some 1 &&
       evalOrdinalSteps res.ordinalSteps "5237:m-10" 2 == some 3 &&
       evalOrdinalSteps res.ordinalSteps "5237:m-10" 3 == some 4 &&
       (match findArticle res.doc "5237:m-10" with
        | some a =>
          (findParagraph a 3).map (·.text) == some "F2" &&
          (findParagraph a 4).map (·.text) == some "F3"
        | none => false)
     | .error _ => false) = true := by
  decide

/-- Sessiz Hedef Kaymasi Tespiti Tanigi:
    Hedef maddede 2. fikra teselsulle 3'e kayarken atif yapan maddede ilgisiz baska bir
    ibare duzenlense dahi, guncellenmemis `some 2` atfi `targetParagraphShifted 2 3`
    ile yakalanir; atif `some 3` olarak guncellendiginde uyari temizlenir. -/
theorem detectBrokenCitations_catches_silent_target_shift_after_other_edit :
    let doc : StatuteDoc := {
      articles := [
        { articleKey := "5237:m-31",
          paragraphs := [{ ordinal := 1, text := "Birinci." }, { ordinal := 2, text := "Ikinci." }] },
        { articleKey := "5275:m-107",
          paragraphs := [{ ordinal := 1, text := "5237 m. 31/2 uygulanir; eski sure on gundur." }] }
      ]
    }
    let ops : List PatchOp := [
      { opId := "s1", targetArticle := "5237:m-31", kind := .insertParagraphAfter 1 "Yeni ikinci." },
      { opId := "s2", targetArticle := "5275:m-107", kind := .replacePhrase (some 1) "on gundur" "yirmi gundur" }
    ]
    let staleCit : List InboundCitation := [
      { citationId := "c_stale", sourceArticle := "5275:m-107", targetArticle := "5237:m-31", targetParagraph := some 2 }
    ]
    let updatedCit : List InboundCitation := [
      { citationId := "c_stale", sourceArticle := "5275:m-107", targetArticle := "5237:m-31", targetParagraph := some 3 }
    ]
    (match applyBill doc ops with
     | .ok res =>
       detectBrokenCitations res staleCit ==
         [{ citationId := "c_stale", sourceArticle := "5275:m-107", targetArticle := "5237:m-31",
            targetParagraph := some 2, reason := .targetParagraphShifted 2 3 }] &&
       detectBrokenCitations res updatedCit == []
     | .error _ => false) = true := by
  decide

/-! ### 8. JSON Giris/Cikis Serilestirme ve `lake exe trlaw apply-bill --stdin` -/

private def rejectUnknownKeys (j : Json) (allowed : List String) : Except String Unit :=
  match j with
  | Json.obj kvs =>
    kvs.toList.foldlM (fun () (k, _) =>
      if allowed.contains k then .ok ()
      else .error s!"unknown_or_unsupported_field:{k}") ()
  | _ => .error "expected_json_object"

private def reqStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (Json.str s) => .ok s
  | .ok _ => .error s!"field_not_string:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def optStr (j : Json) (k : String) (d : String := "") : Except String String :=
  match j.getObjVal? k with
  | .ok (Json.str s) => .ok s
  | .ok Json.null => .ok d
  | .ok _ => .error s!"field_not_string:{k}"
  | .error _ => .ok d

private def reqNat (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error s!"field_not_nat:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def optOptNat (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok Json.null => .ok none
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error s!"field_not_nat:{k}"
  | .error _ => .ok none

private def parseNodeStatus (s : String) : Except String NodeStatus :=
  match s with
  | "active" => .ok .active
  | "repealed" => .ok .repealed
  | "annulled" => .ok .annulled
  | other => .error s!"unknown_status:{other}"

private def parseParagraphNode (j : Json) : Except String ParagraphNode := do
  rejectUnknownKeys j ["ordinal", "text", "status"]
  let ord ← reqNat j "ordinal"
  let txt ← reqStr j "text"
  let stStr ← optStr j "status" "active"
  let st ← parseNodeStatus stStr
  pure { ordinal := ord, text := txt, status := st }

private def checkUniqueParagraphOrdinals (ps : List ParagraphNode) : Except String Unit := do
  let mut seen : List Nat := []
  for p in ps do
    if p.ordinal == 0 then
      throw "invalid_paragraph_ordinal_zero"
    if seen.contains p.ordinal then
      throw s!"duplicate_paragraph_ordinal:{p.ordinal}"
    seen := p.ordinal :: seen

private def parseParagraphList (j : Json) (k : String) : Except String (List ParagraphNode) := do
  match j.getObjVal? k with
  | .ok (Json.arr arr) =>
    let ps ← arr.toList.mapM parseParagraphNode
    checkUniqueParagraphOrdinals ps
    pure ps
  | .ok _ => .error s!"field_not_array:{k}"
  | .error _ => .error s!"missing_required_field:{k}"

private def parseArticleNode (j : Json) : Except String ArticleNode := do
  rejectUnknownKeys j ["articleKey", "heading", "paragraphs", "status"]
  let key ← reqStr j "articleKey"
  if key.trimAscii.isEmpty then
    throw "empty_article_key"
  let hdg ← optStr j "heading" ""
  let ps ← parseParagraphList j "paragraphs"
  let stStr ← optStr j "status" "active"
  let st ← parseNodeStatus stStr
  pure { articleKey := key, heading := hdg, paragraphs := ps, status := st }

private def parseDoc (j : Json) : Except String StatuteDoc := do
  rejectUnknownKeys j ["articles"]
  match j.getObjVal? "articles" with
  | .ok (Json.arr arr) =>
    let arts ← arr.toList.mapM parseArticleNode
    let mut seen : List String := []
    for a in arts do
      if seen.contains a.articleKey then
        throw s!"duplicate_article_key_in_doc:{a.articleKey}"
      seen := a.articleKey :: seen
    pure { articles := arts }
  | .ok _ => .error "field_not_array:articles"
  | .error _ => .error "missing_required_field:articles"

private def parseCitation (j : Json) : Except String InboundCitation := do
  rejectUnknownKeys j ["citationId", "sourceArticle", "targetArticle", "targetParagraph"]
  let cid ← reqStr j "citationId"
  let src ← reqStr j "sourceArticle"
  let tgt ← reqStr j "targetArticle"
  let tp ← optOptNat j "targetParagraph"
  pure { citationId := cid, sourceArticle := src, targetArticle := tgt, targetParagraph := tp }

private def parsePatchOp (j : Json) : Except String PatchOp := do
  let opId ← reqStr j "opId"
  let tgt ← reqStr j "targetArticle"
  let kindStr ← reqStr j "kind"
  let kind : PatchOpKind ← match kindStr with
    | "replacePhrase" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "oldPhrase", "newPhrase"]
      let tp ← optOptNat j "targetParagraph"
      let oldP ← reqStr j "oldPhrase"
      let newP ← reqStr j "newPhrase"
      pure (.replacePhrase tp oldP newP)
    | "deletePhrase" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "oldPhrase"]
      let tp ← optOptNat j "targetParagraph"
      let oldP ← reqStr j "oldPhrase"
      pure (.deletePhrase tp oldP)
    | "insertPhraseAfter" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "anchorPhrase", "insertedPhrase"]
      let tp ← optOptNat j "targetParagraph"
      let anc ← reqStr j "anchorPhrase"
      let ins ← reqStr j "insertedPhrase"
      pure (.insertPhraseAfter tp anc ins)
    | "insertPhraseBefore" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "anchorPhrase", "insertedPhrase"]
      let tp ← optOptNat j "targetParagraph"
      let anc ← reqStr j "anchorPhrase"
      let ins ← reqStr j "insertedPhrase"
      pure (.insertPhraseBefore tp anc ins)
    | "appendPhrase" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "appendedText"]
      let tp ← optOptNat j "targetParagraph"
      let add ← reqStr j "appendedText"
      pure (.appendPhrase tp add)
    | "replaceParagraph" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "newText"]
      let tp ← reqNat j "targetParagraph"
      let nt ← reqStr j "newText"
      pure (.replaceParagraph tp nt)
    | "insertParagraphAfter" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "afterOrdinal", "newText"]
      let ao ← reqNat j "afterOrdinal"
      let nt ← reqStr j "newText"
      pure (.insertParagraphAfter ao nt)
    | "appendParagraph" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "newText"]
      let nt ← reqStr j "newText"
      pure (.appendParagraph nt)
    | "repealParagraphPreserveSlot" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph", "markerText"]
      let tp ← reqNat j "targetParagraph"
      let mk ← optStr j "markerText" "(Mülga)"
      pure (.repealParagraphPreserveSlot tp mk)
    | "repealParagraphShift" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "targetParagraph"]
      let tp ← reqNat j "targetParagraph"
      pure (.repealParagraphShift tp)
    | "moveParagraphSlot" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "fromOrdinal", "toOrdinal"]
      let fo ← reqNat j "fromOrdinal"
      let to ← reqNat j "toOrdinal"
      pure (.moveParagraphSlot fo to)
    | "replaceArticle" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "newHeading", "newParagraphs"]
      let nh ← optStr j "newHeading" ""
      let nps ← parseParagraphList j "newParagraphs"
      pure (.replaceArticle nh nps)
    | "addArticle" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "heading", "paragraphs"]
      let hdg ← optStr j "heading" ""
      let ps ← parseParagraphList j "paragraphs"
      pure (.addArticle hdg ps)
    | "repealArticle" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind"]
      pure .repealArticle
    | "reenactArticle" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "heading", "paragraphs"]
      let hdg ← optStr j "heading" ""
      let ps ← parseParagraphList j "paragraphs"
      pure (.reenactArticle hdg ps)
    | "unsupportedOp" => do
      rejectUnknownKeys j ["opId", "targetArticle", "kind", "reason"]
      let r ← optStr j "reason" "outside_supported_grammar"
      pure (.unsupportedOp r)
    | other => .error s!"unknown_op_kind:{other}"
  pure { opId := opId, targetArticle := tgt, kind := kind }

private def paragraphToJson (p : ParagraphNode) : Json :=
  Json.mkObj [
    ("ordinal", Json.num p.ordinal),
    ("text", Json.str p.text),
    ("status", Json.str p.status.toTag)
  ]

private def articleToJson (a : ArticleNode) : Json :=
  Json.mkObj [
    ("articleKey", Json.str a.articleKey),
    ("heading", Json.str a.heading),
    ("status", Json.str a.status.toTag),
    ("paragraphs", Json.arr (a.paragraphs.toArray.map paragraphToJson))
  ]

private def ordinalMapToJson (m : OrdinalMapping) : Json :=
  Json.mkObj [
    ("articleKey", Json.str m.articleKey),
    ("oldOrdinal", Json.num m.oldOrdinal),
    ("newOrdinal", match m.newOrdinal with | some n => Json.num n | none => Json.null)
  ]

private def traceStepToJson (s : PatchTraceStep) : Json :=
  Json.mkObj [
    ("opId", Json.str s.opId),
    ("targetArticle", Json.str s.targetArticle),
    ("opKind", Json.str s.opKind),
    ("shiftedCount", Json.num s.shiftedCount)
  ]

private def brokenCitationToJson (b : BrokenCitation) : Json :=
  let (rTag, rOld, rNew) : (String × Json × Json) := match b.reason with
    | .targetArticleRepealed => ("target_article_repealed", Json.null, Json.null)
    | .targetParagraphRepealed o => ("target_paragraph_repealed", Json.num o, Json.null)
    | .targetParagraphShifted o n => ("target_paragraph_shifted", Json.num o, Json.num n)
  Json.mkObj [
    ("citationId", Json.str b.citationId),
    ("sourceArticle", Json.str b.sourceArticle),
    ("targetArticle", Json.str b.targetArticle),
    ("targetParagraph", match b.targetParagraph with | some p => Json.num p | none => Json.null),
    ("reason", Json.str rTag),
    ("oldOrdinal", rOld),
    ("newOrdinal", rNew)
  ]

def evaluateApplyBillJson (j : Json) : (UInt32 × Json) :=
  let res : Except String (UInt32 × Json) := do
    rejectUnknownKeys j ["billId", "doc", "ops", "inboundCitations"]
    let billId ← optStr j "billId" "bill"
    let docJson ← match j.getObjVal? "doc" with
      | .ok v => .ok v
      | .error _ => .error "missing_required_field:doc"
    let doc ← parseDoc docJson
    let ops ← match j.getObjVal? "ops" with
      | .ok (Json.arr arr) => arr.toList.mapM parsePatchOp
      | .ok _ => .error "field_not_array:ops"
      | .error _ => .error "missing_required_field:ops"
    let cits ← match j.getObjVal? "inboundCitations" with
      | .ok (Json.arr arr) => arr.toList.mapM parseCitation
      | .ok Json.null => .ok []
      | .ok _ => .error "field_not_array:inboundCitations"
      | .error _ => .ok []
    match applyBill doc ops with
    | .error err =>
      pure (2, Json.mkObj [
        ("status", Json.str "rejected"),
        ("billId", Json.str billId),
        ("errorCode", Json.str err.code),
        ("errorMessage", Json.str err.message)
      ])
    | .ok out =>
      let broken := detectBrokenCitations out cits
      let netMaps := netOrdinalMaps doc out.ordinalSteps
      let repArts := finalRepealedArticles out.articleEvents
      pure (0, Json.mkObj [
        ("status", Json.str "applied"),
        ("billId", Json.str billId),
        ("doc", Json.mkObj [("articles", Json.arr (out.doc.articles.toArray.map articleToJson))]),
        ("ordinalMaps", Json.arr (netMaps.toArray.map ordinalMapToJson)),
        ("repealedArticles", Json.arr (repArts.toArray.map Json.str)),
        ("brokenCitations", Json.arr (broken.toArray.map brokenCitationToJson)),
        ("trace", Json.arr (out.trace.toArray.map traceStepToJson))
      ])
  match res with
  | .ok pair => pair
  | .error msg =>
    (1, Json.mkObj [
      ("status", Json.str "error"),
      ("error", Json.str msg)
    ])

/-- `lake exe trlaw apply-bill --stdin` giris noktasi.
    Tekil teklif veya `{ "batch": [...] }` dizisini destekler. -/
def runApplyBillStdin : IO UInt32 := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  match Json.parse raw with
  | .error err =>
    IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str s!"json_parse_error:{err}")]).compress
    return 1
  | .ok j =>
    match j.getObjVal? "batch" with
    | .ok (Json.arr items) =>
      match rejectUnknownKeys j ["batch"] with
      | .error msg =>
        IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str msg)]).compress
        return 1
      | .ok () =>
        let mut results : Array Json := #[]
        let mut appliedN : Nat := 0
        let mut rejectedN : Nat := 0
        let mut errorN : Nat := 0
        for item in items do
          let (code, obj) := evaluateApplyBillJson item
          results := results.push obj
          if code == 0 then appliedN := appliedN + 1
          else if code == 2 then rejectedN := rejectedN + 1
          else errorN := errorN + 1
        let exitCode : UInt32 := if errorN > 0 then 1 else 0
        let out := Json.mkObj [
          ("status", Json.str (if errorN > 0 then "error" else "ok")),
          ("total", Json.num items.size),
          ("applied", Json.num appliedN),
          ("rejected", Json.num rejectedN),
          ("errors", Json.num errorN),
          ("results", Json.arr results)
        ]
        IO.println out.compress
        return exitCode
    | .ok _ =>
      IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str "batch_must_be_array")]).compress
      return 1
    | .error _ =>
      let (code, obj) := evaluateApplyBillJson j
      IO.println obj.compress
      return code

end TrLaw.LegislativePatch

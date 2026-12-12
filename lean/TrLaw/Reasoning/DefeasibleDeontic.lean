/-
  TrLaw/Reasoning/DefeasibleDeontic.lean
  Turk mevzuati yapisi icin deontik, yonlu Hohfeldci ve asilabilir (defeasible)
  hukuki akil yurutme cekirdegi (Lean 4).

  Tasarim ilkeleri:
    - Sifir Mathlib, eksik kanit yok, karar yurutme aksiyomu yok, ozel aksiyom yok.
    - `TrLaw.Reasoning.Verdict` tiplerini (`TriBool`, `OpenTextureReason`,
      `UncertaintyItem`, `RuleApplicability`, `NormContext`, `DeonticModality`,
      `NormEvalInput`, `NormativeCollision`, `StatusTag`, `Verdict`) dogrudan
      yeniden kullanir ve `WellFormedFields` kanitini her sonuc icin korur.
    - Hohfeldci normatif konumlar (birincil ve ikincil yetki duzeyi) icin
      karsiliklilik (`correlative`) ve karsitlik (`opposite`) involusyonlarini
      kanitlar; ayni-taraf karsitliklari (`power`/`disability`, `claimRight`/`noRight`,
      `duty`/`privilege`, `immunity`/`liability`) ile karsi-taraf yonlu catismalari
      (A'nin B uzerinde `power` konumu ile B'nin A'ya karsi `immunity` konumu)
      acikca ayirir.
    - Acik izin istisnasini (`explicitPermission = true` veya `strength = .exception`
      ile `permitted`) yalin yasak yoklugundan ayirir; ustun acik izin yasagi yenerek
      eyleme `.sat` verirken, karsilastirilamaz acik izin ve yasak `.conf` uretir.
    - Sonlu Dung temel uzanti (grounded extension) sabit noktasi (`GroundedLabel`:
      `accepted`, `defeated`, `undecided`) uzerinden hem yeniden yururluk
      (reinstatement, `A -> B -> C`) hem de dongu tespiti (`A -> B -> C -> D -> A`)
      saglar; yenme donguleri asla sessizce `.sat` olmaz, `.conf` uretir.
    - Kesici istisna (`undercutting`) ile ustun kural karsi-argumanini (`rebutting`)
      ayirir; acik doku koruyucusu ve belirsiz istisna gerekceleri eksiksiz biriktirilir,
      belirsiz ustun kural alt kuralin sert `.viol` uretmesini engeller ve celisen
      yinelenen kosul kayitlari `.undet` sonucuna yukseltilir.
-/

import TrLaw.Reasoning.Verdict

namespace TrLaw.Reasoning.DefeasibleDeontic

open TrLaw.Reasoning.Verdict

/-! ### 1. Deontik ve yonlu Hohfeldci katman -/

/-- Hohfeldci normatif konumlarin duzeyi (birincil davranis vs. ikincil kurumsal yetki). -/
inductive HohfeldianOrder where
  | firstOrder
  | secondOrder
  deriving DecidableEq, Repr

/-- Sekiz temel Hohfeldci hukuki konum. -/
inductive HohfeldianPosition where
  | claimRight
  | duty
  | privilege
  | noRight
  | power
  | liability
  | immunity
  | disability
  deriving DecidableEq, Repr

/-- Her Hohfeldci konumun birincil veya ikincil duzeye aidiyeti. -/
def HohfeldianPosition.order : HohfeldianPosition → HohfeldianOrder
  | .claimRight => .firstOrder
  | .duty       => .firstOrder
  | .privilege  => .firstOrder
  | .noRight    => .firstOrder
  | .power      => .secondOrder
  | .liability  => .secondOrder
  | .immunity   => .secondOrder
  | .disability => .secondOrder

/-- Hohfeldci karsiliklilik (`correlative`) eslesmesi. -/
def HohfeldianPosition.correlative : HohfeldianPosition → HohfeldianPosition
  | .claimRight => .duty
  | .duty       => .claimRight
  | .privilege  => .noRight
  | .noRight    => .privilege
  | .power      => .liability
  | .liability  => .power
  | .immunity   => .disability
  | .disability => .immunity

/-- Hohfeldci karsitlik (`opposite`) eslesmesi. -/
def HohfeldianPosition.opposite : HohfeldianPosition → HohfeldianPosition
  | .claimRight => .noRight
  | .noRight    => .claimRight
  | .duty       => .privilege
  | .privilege  => .duty
  | .power      => .disability
  | .disability => .power
  | .liability  => .immunity
  | .immunity   => .liability

/-- Deontik kipin birincil Hohfeldci konuma izdusumu. -/
def deonticToHohfeld : DeonticModality → HohfeldianPosition
  | .obligatory => .duty
  | .prohibited => .duty
  | .permitted  => .privilege

/-- Deontik kipler arasinda dogrudan normatif bagdasmazlik (`obligatory` vs. `prohibited`). -/
def deonticIncompatible : DeonticModality → DeonticModality → Bool
  | .obligatory, .prohibited => true
  | .prohibited, .obligatory => true
  | _, _                     => false

/-- Yonlu Hohfeldci konum kaydi: konum sahibi (`holder`), karsi taraf (`counterparty`),
    eylem, baglam ve sekiz Hohfeldci konumdan biri. -/
structure RelationalPosition where
  holder       : String
  counterparty : String
  action       : String
  context      : String
  pos          : HohfeldianPosition
  deriving DecidableEq, Repr

/-- Ayni taraflar arasinda ayni eylem/baglamda Hohfeldci karsitlik (`opposite`) catismasi:
    `power`/`disability`, `claimRight`/`noRight`, `duty`/`privilege`, `immunity`/`liability`. -/
def isSamePartyOppositeCollision (a b : RelationalPosition) : Bool :=
  a.action == b.action && a.context == b.context &&
  a.holder == b.holder && a.counterparty == b.counterparty &&
  a.pos.opposite == b.pos

/-- Karsi taraflar arasinda yonlu Hohfeldci catisma (`holder_A == counterparty_B` ve
    `counterparty_A == holder_B`, ayni eylem/baglam): A'nin B uzerindeki konumu, B'nin
    A'ya karsi karsilikli konumunun karsitiyla bagdasmaz (orn. A'nin B uzerinde `power`
    yetkisi ile B'nin A'ya karsi `immunity` bagisikligi). -/
def isCrossPartyDirectionalCollision (a b : RelationalPosition) : Bool :=
  a.action == b.action && a.context == b.context &&
  a.holder == b.counterparty && a.counterparty == b.holder &&
  a.pos.correlative.opposite == b.pos

/-- Iki yonlu Hohfeldci konum arasindaki kurumsal/iliskisel catisma:
    ayni-taraf karsitlik veya karsi-taraf yonlu karsilik-karsitlik.
    Ayni tarafin kendi `power` ve `immunity` konumları (farkli karsi tarafla) catismaz. -/
def isInstitutionalCollision (a b : RelationalPosition) : Bool :=
  isSamePartyOppositeCollision a b || isCrossPartyDirectionalCollision a b

/-! ### 2. Asilabilir kural sistemi ve yenme iliskisi -/

/-- Kural gucu: emredici norm (`strict`), ozel istisna (`exception`) veya varsayilan
    asilabilir kural (`defeasible`). Ayni hiyerarsi duzeyinde sira:
    `strict > exception > defeasible`. -/
inductive RuleStrength where
  | strict
  | defeasible
  | exception
  deriving DecidableEq, Repr

/-- Ayni hiyerarsi duzeyinde kural gucu sirasi (`strict (2) > exception (1) > defeasible (0)`). -/
def RuleStrength.rank : RuleStrength → Nat
  | .defeasible => 0
  | .exception  => 1
  | .strict     => 2

/-- Turk mevzuatinda normlar hiyerarsisi icin standart duzey sabitleri. -/
def rankConstitution : Nat := 100
def rankTreatyM90    : Nat := 90
def rankStatute      : Nat := 80
def rankDecreeCbk    : Nat := 70
def rankRegulation   : Nat := 50
def rankCommunique   : Nat := 30

/-- Kuralin mevzuat kokeni: ustunluk sirasi (`lexSuperior`), acik oncelik (`overrides`),
    ozel hukum (`lexSpecialis`) ve yururluk tarihi (`lexPosterior`, `YYYYMMDD`). -/
structure RuleOrigin where
  hierarchyRank : Nat := rankStatute
  isSpecial     : Bool := false
  overrides     : List String := []
  effectiveDate : Nat := 0
  premiseKind   : PremiseKind := .textual
  deriving DecidableEq, Repr

/-- Yenme turu: kuralin uygulanabilirligini kesen istisna (`undercutting`)
    veya karsit sonucu ustunlukle asan kural (`rebutting`). -/
inductive DefeaterKind where
  | undercutting
  | rebutting
  deriving DecidableEq, Repr

/-- Karsi-arguman (`rebutting`) ustunluk gerekcesi. -/
inductive DefeatReason where
  | lexSuperior
  | explicitOverride
  | strictOverDefeasible
  | strictOverException
  | exceptionOverDefeasible
  | lexSpecialis
  | lexPosterior
  deriving DecidableEq, Repr

/-- Iki kural arasindaki acik yenme kaydi. -/
structure DefeatRelation where
  defeaterId : String
  targetId   : String
  kind       : DefeaterKind
  reason     : Option DefeatReason := none
  deriving DecidableEq, Repr

/-- Asilabilir hukuk kurali tanimi.
    - `counterparty`: yonlu Hohfeldci iliskide karsi taraf (`some cp`).
    - `explicitPermission`: `modality = .permitted` iken yalin yasak yoklugundan ayrilan
      acik izin istisnasi (`strength = .exception` ile de etkinlesir). -/
structure DefeasibleRule where
  ruleId             : String
  ctx                : NormContext
  counterparty       : Option String := none
  modality           : DeonticModality
  explicitPermission : Bool := false
  hohfeld            : Option HohfeldianPosition := none
  strength           : RuleStrength := .defeasible
  origin             : RuleOrigin := {}
  openTextureGuard   : Option OpenTextureReason := none
  deriving DecidableEq, Repr

/-- Bir kuralin uygulanabilirligini kesen (undercutting) istisna olgusu. -/
structure UndercuttingDefeater where
  exceptionCode    : String
  targetRuleId     : String
  active           : TriBool
  openTextureGuard : Option OpenTextureReason := none
  deriving DecidableEq, Repr

/-- `Verdict.NormEvalInput` donusum koprusu. -/
def DefeasibleRule.toNormEvalInput (r : DefeasibleRule) (app : RuleApplicability) :
    NormEvalInput :=
  { normId        := r.ruleId
    ctx           := r.ctx
    modality      := r.modality
    applicability := app }

/-- Kuralin acik izin istisnasi (`P(a)`) olup olmadigi:
    `modality = .permitted` ve (`explicitPermission = true` veya `strength = .exception`). -/
def DefeasibleRule.isExplicitPermission (r : DefeasibleRule) : Bool :=
  r.modality == .permitted && (r.explicitPermission || r.strength == .exception)

/-- Hem `hohfeld` hem `counterparty` tanimliysa kurali `RelationalPosition` kaydina cevirir. -/
def DefeasibleRule.toRelationalPosition (r : DefeasibleRule) : Option RelationalPosition :=
  match r.hohfeld, r.counterparty with
  | some p, some cp =>
      some { holder := r.ctx.actor, counterparty := cp,
             action := r.ctx.action, context := r.ctx.context, pos := p }
  | _, _ => none

/-- Iki kural arasinda deontik bagdasmazlik:
    `obligatory` vs. `prohibited` VEYA acik izin istisnasi (`isExplicitPermission`) vs. `prohibited`. -/
def deonticRuleIncompatible (a b : DefeasibleRule) : Bool :=
  deonticIncompatible a.modality b.modality ||
  (a.isExplicitPermission && b.modality == .prohibited) ||
  (b.isExplicitPermission && a.modality == .prohibited)

/-- Iki kural arasinda yonlu Hohfeldci catisma:
    - Her iki kuralda `hohfeld` ve `counterparty` tanimliysa `isInstitutionalCollision` uygulanir
      (ayni-taraf karsitlik veya karsi-taraf yonlu karsilik-karsitlik).
    - Her iki kuralda `hohfeld` tanimli ama `counterparty = none` ise yalniz ayni `NormContext`
      uzerinde ayni-taraf karsitlik (`opposite`) saptanir. -/
def ruleHohfeldCollision (a b : DefeasibleRule) : Bool :=
  match a.toRelationalPosition, b.toRelationalPosition with
  | some rp1, some rp2 => isInstitutionalCollision rp1 rp2
  | none, none =>
      match a.hohfeld, b.hohfeld, a.counterparty, b.counterparty with
      | some p1, some p2, none, none => a.ctx == b.ctx && p1.opposite == p2
      | _, _, _, _                   => false
  | _, _ => false

/-- Iki kuralin ayni normatif alanda bagdasmaz olup olmadigi:
    - Ayni `NormContext` uzerinde deontik bagdasmazlik (`obligatory`/`prohibited` veya
      acik izin istisnasi vs. `prohibited`), VEYA
    - Yonlu Hohfeldci iliskisel catisma. -/
def normativelyIncompatible (a b : DefeasibleRule) : Bool :=
  (a.ctx == b.ctx && deonticRuleIncompatible a b) || ruleHohfeldCollision a b

/-- Etkin iki kural icin catisma tespiti. -/
def detectRuleCollision (a b : DefeasibleRule) : Option NormativeCollision :=
  if normativelyIncompatible a b then
    some { ctx := a.ctx, normA := a.ruleId, normB := b.ruleId }
  else
    none

/-- Ayni hiyerarsi ve acik oncelik duzeyindeki kurallar icin guc, ozellik ve tarih
    karsilastirmasi. Guc sirasi kesin olarak `strict > exception > defeasible` bicimindedir. -/
def defeatsSameRankTail (aSt bSt : RuleStrength) (aSpec bSpec : Bool)
    (aDate bDate : Nat) : Option DefeatReason :=
  if aSt.rank > bSt.rank then
    match aSt, bSt with
    | .strict, .defeasible    => some .strictOverDefeasible
    | .strict, .exception     => some .strictOverException
    | .exception, .defeasible => some .exceptionOverDefeasible
    | _, _                    => none
  else if bSt.rank > aSt.rank then
    none
  else if aSpec && !bSpec then
    if bDate > aDate then none else some .lexSpecialis
  else if bSpec && !aSpec then
    none
  else if aDate > bDate then
    some .lexPosterior
  else
    none

/-- Karsi-arguman (`rebutting`) ustunluk iliskisi: kesinlikle yansimasiz ve asimetrik.
    - Oncelik sirasi: `lexSuperior` > tek yonlu `explicitOverride` > guc sirasi
      (`strict > exception > defeasible`) > `lexSpecialis` / `lexPosterior`.
    - Simetrik acik oncelik iptali: hem `a`, `b`'yi hem de `b`, `a`'yi `overrides`
      listesinde gosteriyorsa acik oncelikler birbirini goturur ve `defeatsSameRankTail`
      katmanina dusulur; esitlik halinde `none` donerek gercek catismayi korur.
    - Ozel-eski vs. genel-yeni (`lexSpecialis` vs. `lexPosterior`) geriliminde `none`
      donerek gercek karsilastirilamaz catismayi korur. -/
def defeatsPriority (a b : DefeasibleRule) : Option DefeatReason :=
  if a.ruleId == b.ruleId then
    none
  else if a.origin.hierarchyRank > b.origin.hierarchyRank then
    some .lexSuperior
  else if b.origin.hierarchyRank > a.origin.hierarchyRank then
    none
  else
    let aOv := a.origin.overrides.contains b.ruleId
    let bOv := b.origin.overrides.contains a.ruleId
    if aOv && !bOv then
      some .explicitOverride
    else if bOv && !aOv then
      none
    else
      defeatsSameRankTail a.strength b.strength a.origin.isSpecial b.origin.isSpecial
        a.origin.effectiveDate b.origin.effectiveDate

/-- Iki bagdasmaz kural arasinda ustunluk kaynakli `DefeatRelation` olusturur. -/
def rebuttingDefeat (a b : DefeasibleRule) : Option DefeatRelation :=
  if normativelyIncompatible a b then
    match defeatsPriority a b with
    | some reason =>
        some { defeaterId := a.ruleId, targetId := b.ruleId, kind := .rebutting, reason := some reason }
    | none => none
  else
    none

/-- Karsi-arguman (`rebutting`) yenme iliskisi icin boole yardimcisi. -/
def defeatsByRebuttal (a b : DefeasibleRule) : Bool :=
  (rebuttingDefeat a b).isSome

/-! ### 3. Degerlendirme ve sonlu Dung temel uzanti cozumleme motoru -/

/-- Bir anahtar icin listedeki tum uc degerli olgu kayitlarini toplar. -/
def lookupTriBoolAll (env : List (String × TriBool)) (key : String) : List TriBool :=
  env.filterMap fun (k, v) => if k == key then some v else none

/-- Ayni kural kimligi icin celisen yinelenen kosul degeri bulunup bulunmadigini denetler. -/
def hasConflictingTriggerFor (triggers : List (String × TriBool)) (ruleId : String) : Bool :=
  match lookupTriBoolAll triggers ruleId with
  | []      => false
  | v :: vs => !(vs.all (fun w => w == v))

/-- Liste tabanli uc degerli olgu arama: eksik anahtar veya celisen yinelenen kayitlar
    sessizce `.no` ya da ilk deger olarak secilmez, `.unknown` doner. -/
def lookupTriBool (env : List (String × TriBool)) (key : String) : TriBool :=
  match lookupTriBoolAll env key with
  | []      => .unknown
  | v :: vs => if vs.all (fun w => w == v) then v else .unknown

/-- Kural listesindeki yinelenen `ruleId` kayitlarini saptar. -/
def findDuplicateRuleIds : List DefeasibleRule → List String
  | []      => []
  | r :: rs =>
      let rest := findDuplicateRuleIds rs
      if rs.any (fun s => s.ruleId == r.ruleId) then
        r.ruleId :: rest
      else
        rest

/-- Kural kumesinde yinelenen `ruleId` bulunup bulunmadigi. -/
def hasDuplicateRuleIds (rules : List DefeasibleRule) : Bool :=
  !(findDuplicateRuleIds rules).isEmpty

/-- Celisen yinelenen kosul kayitlari icin `UncertaintyItem.missingFact` listesi uretir. -/
def collectConflictingTriggerItems (rules : List DefeasibleRule)
    (triggers : List (String × TriBool)) : List UncertaintyItem :=
  rules.filterMap fun r =>
    if hasConflictingTriggerFor triggers r.ruleId then
      some (.missingFact s!"conflicting_trigger_{r.ruleId}")
    else
      none

/-- Bir kesici istisnanin belirsiz (`.unknown`) durumunda uretecegi belirsizlik kaydi. -/
def undercutUncertaintyItem (d : UndercuttingDefeater) : UncertaintyItem :=
  match d.openTextureGuard with
  | some reason => UncertaintyItem.openTexture reason
  | none        => UncertaintyItem.missingFact d.exceptionCode

/-- Bir kural icin kesici (undercutting) istisnalarin toplu durumu. -/
inductive UndercuttingStatus where
  | noneActive
  | defeated (exceptionCode : String)
  | uncertain (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

/-- Kurali hedef alan ilk etkin (`.yes`) kesici istisnayi bulur. -/
def findActiveUndercut (ruleId : String) : List UndercuttingDefeater → Option String
  | []      => none
  | d :: ds =>
      if d.targetRuleId == ruleId && d.active == .yes then
        some d.exceptionCode
      else
        findActiveUndercut ruleId ds

/-- Kurali hedef alan belirsiz (`.unknown`) kesici istisnalarin gerekcelerini toplar. -/
def collectUnknownUndercuts (ruleId : String) : List UndercuttingDefeater → List UncertaintyItem
  | []      => []
  | d :: ds =>
      let rest := collectUnknownUndercuts ruleId ds
      if d.targetRuleId == ruleId && d.active == .unknown then
        undercutUncertaintyItem d :: rest
      else
        rest

/-- Bir kuralin tum kesici istisnalarini degerlendirir. -/
def evalUndercuttingList (ruleId : String) (ds : List UndercuttingDefeater) : UndercuttingStatus :=
  match findActiveUndercut ruleId ds with
  | some excCode => .defeated excCode
  | none =>
      match collectUnknownUndercuts ruleId ds with
      | []     => .noneActive
      | h :: t => .uncertain h t

/-- Tek bir asilabilir kuralin yerel uygulanabilirlik degerlendirmesi.
    - Kosul `.yes` iken hem `openTextureGuard` hem de tum `.unknown` kesici istisna
      gerekceleri eksiksiz biriktirilir (hicbir belirsizlik gerekcesi dusurulmez).
    - Kosul `.unknown` iken kural eksik olgu kaydi, varsa `openTextureGuard` ve tum
      `.unknown` kesici istisna gerekceleri birlikte korunur. -/
def evalRule (rule : DefeasibleRule) (triggerVal : TriBool)
    (defeaters : List UndercuttingDefeater) : RuleApplicability :=
  match triggerVal with
  | .no => .inapplicablePrereq rule.ruleId
  | .yes =>
      match evalUndercuttingList rule.ruleId defeaters with
      | .defeated excCode => .defeatedByException excCode
      | .uncertain h t =>
          match rule.openTextureGuard with
          | some reason => .undetermined (.openTexture reason) (h :: t)
          | none        => .undetermined h t
      | .noneActive =>
          match rule.openTextureGuard with
          | some reason => .undetermined (.openTexture reason) []
          | none        => .applicable
  | .unknown =>
      match evalUndercuttingList rule.ruleId defeaters with
      | .defeated excCode => .defeatedByException excCode
      | .uncertain h t =>
          match rule.openTextureGuard with
          | some reason => .undetermined (.openTexture reason) (.missingFact rule.ruleId :: h :: t)
          | none        => .undetermined (.missingFact rule.ruleId) (h :: t)
      | .noneActive =>
          match rule.openTextureGuard with
          | some reason => .undetermined (.openTexture reason) [.missingFact rule.ruleId]
          | none        => .undetermined (.missingFact rule.ruleId) []

/-- Tek bir kuralin uygulanabilirlik ve eylem (`acted`) durumuna gore uyum hukmu. -/
def evalSingleRuleCompliance (rule : DefeasibleRule) (app : RuleApplicability)
    (acted : TriBool) : Verdict :=
  match app with
  | .inapplicablePrereq _  => Verdict.mkSat
  | .defeatedByException _ => Verdict.mkSat
  | .undetermined h t      => Verdict.mkUndet h t
  | .applicable =>
      match rule.modality with
      | .obligatory =>
          match acted with
          | .yes     => Verdict.mkSat
          | .no      => Verdict.mkViol rule.ruleId
          | .unknown => Verdict.mkUndet (.missingFact s!"action_{rule.ruleId}")
      | .prohibited =>
          match acted with
          | .no      => Verdict.mkSat
          | .yes     => Verdict.mkViol rule.ruleId
          | .unknown => Verdict.mkUndet (.missingFact s!"action_{rule.ruleId}")
      | .permitted => Verdict.mkSat

/-- Sonlu Dung temel uzanti (grounded extension) etiketleme durumu:
    `accepted` (IN), `defeated` (OUT), `undecided` (UNDEC). -/
inductive GroundedLabel where
  | accepted
  | defeated
  | undecided
  deriving DecidableEq, Repr

/-- Belirsiz (`.undetermined`) kurallardan hedef kurali yenebilecek olanlarin
    tum belirsizlik gerekcelerini toplar. -/
def collectDirectUncertainDefeaters (r : DefeasibleRule)
    (uncertainRules : List (DefeasibleRule × List UncertaintyItem)) : List UncertaintyItem :=
  uncertainRules.flatMap fun (u, items) =>
    if defeatsByRebuttal u r then items else []

/-- Etiketli etkin kurallar icinde hedef kurali yenebilen `.accepted` bir kural var mi? -/
def isDefeatedByAccepted (state : List (DefeasibleRule × GroundedLabel)) (u : DefeasibleRule) : Bool :=
  state.any (fun (a, lbl) => lbl == .accepted && defeatsByRebuttal a u)

/-- Dung temel uzanti etiketlemesinin tek yineleme adimi:
    - Kendisini karsi-argumanla yenen `.accepted` bir etkin kural varsa `.defeated` (OUT) olur.
    - Kendisini yenen tum etkin kurallar `.defeated` (OUT) ise VE `.accepted` bir kural
      tarafindan yenilmemis, kendisini yenebilecek belirsiz (`.undetermined`) bir kural
      yoksa `.accepted` (IN) olur.
    - Aksi halde `.undecided` (UNDEC) kalir. -/
def groundedStep (uncertainRules : List (DefeasibleRule × List UncertaintyItem))
    (state : List (DefeasibleRule × GroundedLabel)) : List (DefeasibleRule × GroundedLabel) :=
  state.map fun (r, _) =>
    if state.any (fun (a, lbl) => lbl == .accepted && defeatsByRebuttal a r) then
      (r, .defeated)
    else if state.all (fun (a, lbl) => !defeatsByRebuttal a r || lbl == .defeated) &&
            !(uncertainRules.any (fun (u, _) => !isDefeatedByAccepted state u && defeatsByRebuttal u r)) then
      (r, .accepted)
    else
      (r, .undecided)

/-- `steps` adim boyunca `groundedStep` yinelemesi. -/
def groundedIterate (uncertainRules : List (DefeasibleRule × List UncertaintyItem))
    : Nat → List (DefeasibleRule × GroundedLabel) → List (DefeasibleRule × GroundedLabel)
  | 0, state     => state
  | n + 1, state => groundedIterate uncertainRules n (groundedStep uncertainRules state)

/-- Etkin kurallar uzerinde `active.length` adimlik sonlu Dung temel uzanti sabit noktasi. -/
def groundedFixpoint (active : List DefeasibleRule)
    (uncertainRules : List (DefeasibleRule × List UncertaintyItem)) :
    List (DefeasibleRule × GroundedLabel) :=
  groundedIterate uncertainRules active.length (active.map fun r => (r, GroundedLabel.undecided))

/-- `.undecided` kalan kurallar icinde, belirsiz bir ustun kural tarafindan dogrudan veya
    gecisli olarak bloke edilenlerin belirsizlik gerekcelerini bir adim yayar.
    Boylece belirsiz ustun kural kaynakli blokaj ile saf yenme dongusu kesin olarak ayrilir. -/
def propagateUncertainBlockersStep
    (state : List (DefeasibleRule × GroundedLabel × List UncertaintyItem)) :
    List (DefeasibleRule × GroundedLabel × List UncertaintyItem) :=
  state.map fun (r, lbl, curr) =>
    match lbl with
    | .undecided =>
        if !curr.isEmpty then
          (r, .undecided, curr)
        else
          let fromUndec := state.flatMap fun (a, aLbl, aItems) =>
            if aLbl == .undecided && !aItems.isEmpty && defeatsByRebuttal a r then
              aItems
            else
              []
          (r, .undecided, fromUndec)
    | other => (r, other, [])

/-- `steps` adim boyunca belirsiz blokaj yayilimi. -/
def propagateUncertainBlockersIterate :
    Nat → List (DefeasibleRule × GroundedLabel × List UncertaintyItem) →
      List (DefeasibleRule × GroundedLabel × List UncertaintyItem)
  | 0, state     => state
  | n + 1, state => propagateUncertainBlockersIterate n (propagateUncertainBlockersStep state)

/-- Sabit nokta etiketlerini, `.accepted` bir kural tarafindan yenilmemis canli belirsiz
    kurallardan gelen blokaj gerekceleriyle zenginlestirir. -/
def annotateUncertainBlockers (labeled : List (DefeasibleRule × GroundedLabel))
    (uncertainRules : List (DefeasibleRule × List UncertaintyItem)) :
    List (DefeasibleRule × GroundedLabel × List UncertaintyItem) :=
  let liveUncertain := uncertainRules.filter fun (u, _) => !isDefeatedByAccepted labeled u
  let init := labeled.map fun (r, lbl) =>
    match lbl with
    | .undecided => (r, .undecided, collectDirectUncertainDefeaters r liveUncertain)
    | other      => (r, other, [])
  propagateUncertainBlockersIterate labeled.length init

/-- Kural kumesi cozumlemesi sonrasi tekil kural durumu. -/
inductive ResolutionStatus where
  | active
  | inapplicable (code : String)
  | defeatedByUndercut (exceptionCode : String)
  | defeatedByRebuttal (superiorRuleId : String) (reason : DefeatReason)
  | undecidedCyclic
  | undetermined (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

/-- Cozumlenmis tekil kural kaydi. -/
structure ResolvedRule where
  rule   : DefeasibleRule
  status : ResolutionStatus
  deriving DecidableEq, Repr

/-- Kural kumesi cozumleme ciktisi (kural durumlari ve giderilemeyen catismalar). -/
structure RuleSetResolution where
  resolved   : List ResolvedRule
  collisions : List NormativeCollision
  deriving DecidableEq, Repr

/-- Etiketli etkin kurallar icinde hedef kurali yenen ilk `.accepted` kurali bulur. -/
def findAcceptedRebuttingDefeater (r : DefeasibleRule)
    (labeled : List (DefeasibleRule × GroundedLabel)) : Option (String × DefeatReason) :=
  labeled.findSome? fun (a, lbl) =>
    if lbl == .accepted then
      match rebuttingDefeat a r with
      | some rel =>
          match rel.reason with
          | some reason => some (a.ruleId, reason)
          | none        => none
      | none => none
    else
      none

/-- Hayatta kalan etkin ve dongusel kararsiz kurallar arasindaki ikili catismalari saptar. -/
def detectPairwiseCollisions : List DefeasibleRule → List NormativeCollision
  | []      => []
  | r :: rs =>
      let withTail := rs.filterMap (fun s => detectRuleCollision r s)
      withTail ++ detectPairwiseCollisions rs

/-- Kural kumesini uc asamada cozumler:
    1. Yerel kosul + kesici istisna + acik doku degerlendirmesi.
    2. Etkin kurallar uzerinde sonlu Dung temel uzanti (`groundedFixpoint`) cozumlemesi
       ve belirsiz ustun kural blokaj yayilimi.
    3. Kabul edilen (`.active`) ve saf dongusel kararsiz (`.undecidedCyclic`) kurallar
       arasinda giderilemeyen normatif catismalarin tespiti. -/
def resolveRuleSet (rules : List DefeasibleRule) (triggers : List (String × TriBool))
    (defeaters : List UndercuttingDefeater) : RuleSetResolution :=
  let localPairs := rules.map fun r => (r, evalRule r (lookupTriBool triggers r.ruleId) defeaters)
  let locallyActive := localPairs.filterMap fun
    | (r, .applicable) => some r
    | (_, _)           => none
  let locallyUncertain := localPairs.filterMap fun
    | (r, .undetermined h t) => some (r, h :: t)
    | (_, _)                 => none
  let labeled := groundedFixpoint locallyActive locallyUncertain
  let annotated := annotateUncertainBlockers labeled locallyUncertain
  let resolved := localPairs.map fun (r, app) =>
    match app with
    | .inapplicablePrereq c   => { rule := r, status := .inapplicable c }
    | .defeatedByException e  => { rule := r, status := .defeatedByUndercut e }
    | .undetermined h t       =>
        match findAcceptedRebuttingDefeater r labeled with
        | some (supId, reason) => { rule := r, status := .defeatedByRebuttal supId reason }
        | none                 => { rule := r, status := .undetermined h t }
    | .applicable =>
        match annotated.find? (fun entry => entry.1 == r) with
        | some (_, .accepted, _) => { rule := r, status := .active }
        | some (_, .defeated, _) =>
            match findAcceptedRebuttingDefeater r labeled with
            | some (supId, reason) => { rule := r, status := .defeatedByRebuttal supId reason }
            | none                 => { rule := r, status := .undecidedCyclic }
        | some (_, .undecided, h :: t) => { rule := r, status := .undetermined h t }
        | some (_, .undecided, [])     => { rule := r, status := .undecidedCyclic }
        | none                         => { rule := r, status := .active }
  let collisionCandidates := resolved.filterMap fun rr =>
    match rr.status with
    | .active          => some rr.rule
    | .undecidedCyclic => some rr.rule
    | _                => none
  { resolved := resolved, collisions := detectPairwiseCollisions collisionCandidates }

/-- Cozumlenmis tekil kuralin eylem durumuna gore `Verdict` degeri. -/
def resolvedRuleVerdict (rr : ResolvedRule) (acted : TriBool) : Verdict :=
  match rr.status with
  | .inapplicable _         => Verdict.mkSat
  | .defeatedByUndercut _   => Verdict.mkSat
  | .defeatedByRebuttal _ _ => Verdict.mkSat
  | .undecidedCyclic        => Verdict.mkSat
  | .undetermined h t       => Verdict.mkUndet h t
  | .active                 => evalSingleRuleCompliance rr.rule .applicable acted

/-- Kural kumesini, kosul degerlerini, kesici istisnalari ve eylemi `Verdict` kaydina cevirir.
    - Celisen yinelenen kosul kayitlari `.undet (.missingFact ...)` olarak eklenir.
    - `WellFormedFields` kaniti `Verdict.mk*` ve `Verdict.and` uzerinden yapisal olarak korunur. -/
def evalComplianceWithDefeasibleRules (rules : List DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool) : Verdict :=
  let res := resolveRuleSet rules triggers defeaters
  let baseVerdict := Verdict.andAll (res.resolved.map fun rr => resolvedRuleVerdict rr acted)
  let trigCheckedVerdict :=
    match collectConflictingTriggerItems rules triggers with
    | []      => baseVerdict
    | h :: t  => Verdict.and (Verdict.mkUndet h t) baseVerdict
  match res.collisions with
  | []      => trigCheckedVerdict
  | c :: cs => Verdict.and (Verdict.mkConf c cs) trigCheckedVerdict

/-- Coklu baglam icin baglam-bazli eylem haritasiyla degerlendirme yardimcisi.
    Ayni baglam icin celisen yinelenen eylem kayitlari varsa `.unknown` doner. -/
def lookupContextAction (actions : List (NormContext × TriBool)) (ctx : NormContext) : TriBool :=
  match actions.filterMap (fun (c, v) => if c == ctx then some v else none) with
  | []      => .unknown
  | v :: vs => if vs.all (fun w => w == v) then v else .unknown

def evalComplianceMultiContext (rules : List DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (actions : List (NormContext × TriBool)) : Verdict :=
  let res := resolveRuleSet rules triggers defeaters
  let baseVerdict :=
    Verdict.andAll (res.resolved.map fun rr =>
      resolvedRuleVerdict rr (lookupContextAction actions rr.rule.ctx))
  let trigCheckedVerdict :=
    match collectConflictingTriggerItems rules triggers with
    | []      => baseVerdict
    | h :: t  => Verdict.and (Verdict.mkUndet h t) baseVerdict
  match res.collisions with
  | []      => trigCheckedVerdict
  | c :: cs => Verdict.and (Verdict.mkConf c cs) trigCheckedVerdict

/-! ### 4. Formal teoremler -/

/-! #### 4.1 Hohfeldci ve deontik evrensel teoremler -/

theorem hohfeld_correlative_involution (p : HohfeldianPosition) :
    p.correlative.correlative = p := by
  cases p <;> rfl

theorem hohfeld_opposite_involution (p : HohfeldianPosition) :
    p.opposite.opposite = p := by
  cases p <;> rfl

theorem hohfeld_correlative_ne_self (p : HohfeldianPosition) :
    p.correlative ≠ p := by
  cases p <;> decide

theorem hohfeld_opposite_ne_self (p : HohfeldianPosition) :
    p.opposite ≠ p := by
  cases p <;> decide

theorem hohfeld_correlative_opposite_comm (p : HohfeldianPosition) :
    p.correlative.opposite = p.opposite.correlative := by
  cases p <;> rfl

theorem hohfeld_order_preserved_correlative (p : HohfeldianPosition) :
    p.correlative.order = p.order := by
  cases p <;> rfl

theorem hohfeld_order_preserved_opposite (p : HohfeldianPosition) :
    p.opposite.order = p.order := by
  cases p <;> rfl

theorem deontic_obligation_implies_not_prohibited_consistency (m1 m2 : DeonticModality)
    (hcons : deonticIncompatible m1 m2 = false) (hobl : m1 = .obligatory) :
    m2 ≠ .prohibited := by
  subst hobl
  cases m2 <;> simp [deonticIncompatible] at hcons ⊢

theorem deontic_incompatible_symm (m1 m2 : DeonticModality) :
    deonticIncompatible m1 m2 = deonticIncompatible m2 m1 := by
  cases m1 <;> cases m2 <;> rfl

private theorem beq_symm {α : Type} [DecidableEq α] (a b : α) :
    (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem hohfeld_opposite_beq_symm (p1 p2 : HohfeldianPosition) :
    (p1.opposite == p2) = (p2.opposite == p1) := by
  cases p1 <;> cases p2 <;> rfl

private theorem hohfeld_corr_opp_beq_symm (p1 p2 : HohfeldianPosition) :
    (p1.correlative.opposite == p2) = (p2.correlative.opposite == p1) := by
  cases p1 <;> cases p2 <;> rfl

/-- Yonlu Hohfeldci catisma iliskisi yansimasizdir: hicbir konum kendisiyle catismaz. -/
theorem institutional_collision_irrefl (rp : RelationalPosition) :
    isInstitutionalCollision rp rp = false := by
  unfold isInstitutionalCollision isSamePartyOppositeCollision isCrossPartyDirectionalCollision
  cases rp.pos <;> simp [HohfeldianPosition.opposite, HohfeldianPosition.correlative]

/-- Yonlu Hohfeldci catisma iliskisi simetriktir. -/
theorem institutional_collision_symm (a b : RelationalPosition) :
    isInstitutionalCollision a b = isInstitutionalCollision b a := by
  unfold isInstitutionalCollision isSamePartyOppositeCollision isCrossPartyDirectionalCollision
  rw [beq_symm a.action b.action,
      beq_symm a.context b.context,
      beq_symm a.holder b.holder,
      beq_symm a.counterparty b.counterparty,
      beq_symm a.holder b.counterparty,
      beq_symm a.counterparty b.holder,
      hohfeld_opposite_beq_symm a.pos b.pos,
      hohfeld_corr_opp_beq_symm a.pos b.pos]
  cases b.action == a.action <;> cases b.context == a.context <;>
    cases b.holder == a.holder <;> cases b.counterparty == a.counterparty <;>
    cases b.counterparty == a.holder <;> cases b.holder == a.counterparty <;>
    simp

/-- Ayni tarafin farkli bir karsi tarafa yonelik kendi `power` yetkisi ile kendi `immunity`
    bagisikligi catismaz; `power` vs. `immunity` catismasi karsi-taraf yonludur. -/
theorem same_party_power_immunity_no_collision (a b : RelationalPosition)
    (hh : a.holder = b.holder) (hc : a.counterparty = b.counterparty)
    (hne : a.holder ≠ a.counterparty)
    (hp1 : a.pos = .power) (hp2 : b.pos = .immunity) :
    isInstitutionalCollision a b = false := by
  unfold isInstitutionalCollision isSamePartyOppositeCollision isCrossPartyDirectionalCollision
  have hne' : b.holder ≠ b.counterparty := by
    rw [← hh, ← hc]; exact hne
  simp [hh, hc, hp1, hp2, hne', HohfeldianPosition.opposite]

/-- Ayni taraflar arasinda ayni eylem/baglamda Hohfeldci karsit konumlar catisir. -/
theorem same_party_opposite_collides (a b : RelationalPosition)
    (hact : a.action = b.action) (hctx : a.context = b.context)
    (hh : a.holder = b.holder) (hc : a.counterparty = b.counterparty)
    (hopp : a.pos.opposite = b.pos) :
    isInstitutionalCollision a b = true := by
  unfold isInstitutionalCollision isSamePartyOppositeCollision
  simp [hact, hctx, hh, hc, hopp]

/-- Karsi taraflar arasinda A'nin B uzerindeki `power` yetkisi ile B'nin A'ya karsi
    `immunity` bagisikligi catisir. -/
theorem cross_party_power_immunity_collides (a b : RelationalPosition)
    (hact : a.action = b.action) (hctx : a.context = b.context)
    (h1 : a.holder = b.counterparty) (h2 : a.counterparty = b.holder)
    (hp1 : a.pos = .power) (hp2 : b.pos = .immunity) :
    isInstitutionalCollision a b = true := by
  unfold isInstitutionalCollision isCrossPartyDirectionalCollision
  simp [hact, hctx, h1, h2, hp1, hp2, HohfeldianPosition.correlative, HohfeldianPosition.opposite]

private theorem deonticRuleIncompatible_irrefl (r : DefeasibleRule) :
    deonticRuleIncompatible r r = false := by
  unfold deonticRuleIncompatible DefeasibleRule.isExplicitPermission
  cases r.modality <;> simp [deonticIncompatible]

private theorem deonticRuleIncompatible_symm (a b : DefeasibleRule) :
    deonticRuleIncompatible a b = deonticRuleIncompatible b a := by
  unfold deonticRuleIncompatible
  rw [deontic_incompatible_symm a.modality b.modality]
  cases deonticIncompatible b.modality a.modality <;>
    cases a.isExplicitPermission <;> cases b.isExplicitPermission <;>
    cases a.modality <;> cases b.modality <;> rfl

private theorem ruleHohfeldCollision_irrefl (r : DefeasibleRule) :
    ruleHohfeldCollision r r = false := by
  unfold ruleHohfeldCollision
  cases hrp : r.toRelationalPosition with
  | some rp => exact institutional_collision_irrefl rp
  | none =>
      cases r.hohfeld with
      | none => simp
      | some p =>
          cases r.counterparty with
          | some _ => simp
          | none => cases p <;> simp [HohfeldianPosition.opposite]

private theorem ruleHohfeldCollision_symm (a b : DefeasibleRule) :
    ruleHohfeldCollision a b = ruleHohfeldCollision b a := by
  unfold ruleHohfeldCollision
  cases ha : a.toRelationalPosition <;> cases hb : b.toRelationalPosition
  · cases a.hohfeld with
    | none => cases b.hohfeld <;> rfl
    | some p1 =>
        cases b.hohfeld with
        | none => rfl
        | some p2 =>
            cases a.counterparty <;> cases b.counterparty
            · simp only [beq_symm a.ctx b.ctx, hohfeld_opposite_beq_symm p1 p2]
            · rfl
            · rfl
            · rfl
  · rfl
  · rfl
  · exact institutional_collision_symm _ _

theorem normatively_incompatible_irrefl (r : DefeasibleRule) :
    normativelyIncompatible r r = false := by
  simp [normativelyIncompatible, deonticRuleIncompatible_irrefl, ruleHohfeldCollision_irrefl]

theorem normatively_incompatible_symm (a b : DefeasibleRule) :
    normativelyIncompatible a b = normativelyIncompatible b a := by
  unfold normativelyIncompatible
  rw [beq_symm a.ctx b.ctx,
      deonticRuleIncompatible_symm a b,
      ruleHohfeldCollision_symm a b]

/-! #### 4.2 Oncelik ve ustunluk iliskisi teoremleri -/

theorem defeatsPriority_irrefl (r : DefeasibleRule) :
    defeatsPriority r r = none := by
  simp [defeatsPriority]

private theorem defeatsSameRankTail_asymm (aSt bSt : RuleStrength) (aSpec bSpec : Bool)
    (aDate bDate : Nat)
    (h : (defeatsSameRankTail aSt bSt aSpec bSpec aDate bDate).isSome = true) :
    defeatsSameRankTail bSt aSt bSpec aSpec bDate aDate = none := by
  unfold defeatsSameRankTail at h ⊢
  cases aSt <;> cases bSt <;> simp [RuleStrength.rank] at h ⊢
  all_goals
    cases aSpec <;> cases bSpec <;> simp at h ⊢
    all_goals
      first
      | exact Nat.le_of_lt h
      | (have ⟨h1, _⟩ := h; exact Nat.le_of_lt h1)

theorem defeatsPriority_asymm (a b : DefeasibleRule)
    (h : (defeatsPriority a b).isSome = true) :
    defeatsPriority b a = none := by
  dsimp only [defeatsPriority] at h ⊢
  by_cases hid : a.ruleId = b.ruleId
  · have h1 : (a.ruleId == b.ruleId) = true := beq_iff_eq.mpr hid
    simp [h1] at h
  · have h1 : (a.ruleId == b.ruleId) = false := beq_false_of_ne hid
    have h2 : (b.ruleId == a.ruleId) = false := beq_false_of_ne (Ne.symm hid)
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : a.origin.hierarchyRank > b.origin.hierarchyRank
    · have hnot : ¬ (b.origin.hierarchyRank > a.origin.hierarchyRank) :=
        Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hnot, hgt]
    · simp only [hgt, ↓reduceIte] at h
      by_cases hlt : b.origin.hierarchyRank > a.origin.hierarchyRank
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte] at h
        simp only [hlt, hgt, ↓reduceIte]
        cases haOv : a.origin.overrides.contains b.ruleId <;>
          cases hbOv : b.origin.overrides.contains a.ruleId
        · simp only [haOv, hbOv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact defeatsSameRankTail_asymm _ _ _ _ _ _ h
        · simp only [haOv, hbOv, Bool.false_and, Bool.true_and, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at h
        · simp only [Bool.false_and, Bool.true_and, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [haOv, hbOv, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact defeatsSameRankTail_asymm _ _ _ _ _ _ h

theorem defeatsByRebuttal_irrefl (r : DefeasibleRule) :
    defeatsByRebuttal r r = false := by
  simp [defeatsByRebuttal, rebuttingDefeat, normatively_incompatible_irrefl]

theorem defeatsByRebuttal_asymm (a b : DefeasibleRule)
    (h : defeatsByRebuttal a b = true) :
    defeatsByRebuttal b a = false := by
  unfold defeatsByRebuttal rebuttingDefeat at h ⊢
  by_cases hinc : normativelyIncompatible a b = true
  · have hinc2 : normativelyIncompatible b a = true := by
      rw [normatively_incompatible_symm]; exact hinc
    simp only [hinc, ↓reduceIte] at h
    cases hp : defeatsPriority a b with
    | none => simp [hp] at h
    | some reason =>
        have hpsome : (defeatsPriority a b).isSome = true := by simp [hp]
        have hba : defeatsPriority b a = none := defeatsPriority_asymm a b hpsome
        simp [hinc2, hba]
  · simp [hinc] at h

theorem lexSuperior_defeats_lower_rank (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId) (hr : a.origin.hierarchyRank > b.origin.hierarchyRank) :
    defeatsPriority a b = some .lexSuperior := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  simp [defeatsPriority, hbeq, hr]

theorem lexSuperior_transitive (a b c : DefeasibleRule)
    (hne : a.ruleId ≠ c.ruleId)
    (hab : a.origin.hierarchyRank > b.origin.hierarchyRank)
    (hbc : b.origin.hierarchyRank > c.origin.hierarchyRank) :
    defeatsPriority a c = some .lexSuperior :=
  lexSuperior_defeats_lower_rank a c hne (Nat.lt_trans hbc hab)

theorem explicit_override_same_rank (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId)
    (hr : a.origin.hierarchyRank = b.origin.hierarchyRank)
    (haOv : a.origin.overrides.contains b.ruleId = true)
    (hbOv : b.origin.overrides.contains a.ruleId = false) :
    defeatsPriority a b = some .explicitOverride := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  dsimp only [defeatsPriority]
  rw [haOv, hbOv]
  simp [hbeq, hr]

/-- Simetrik acik oncelik iptali: iki kural ayni duzeyde birbirini karsilikli olarak
    `overrides` icinde gosteriyorsa acik oncelikler birbirini goturur ve `defeatsSameRankTail`
    katmanina dusulur. -/
theorem symmetric_override_cancels_to_same_rank_tail (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId)
    (hr : a.origin.hierarchyRank = b.origin.hierarchyRank)
    (haOv : a.origin.overrides.contains b.ruleId = true)
    (hbOv : b.origin.overrides.contains a.ruleId = true) :
    defeatsPriority a b =
      defeatsSameRankTail a.strength b.strength a.origin.isSpecial b.origin.isSpecial
        a.origin.effectiveDate b.origin.effectiveDate := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  dsimp only [defeatsPriority]
  rw [haOv, hbOv]
  simp [hbeq, hr]

theorem strict_defeats_defeasible_same_rank (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId)
    (hr : a.origin.hierarchyRank = b.origin.hierarchyRank)
    (haOv : a.origin.overrides.contains b.ruleId = false)
    (hbOv : b.origin.overrides.contains a.ruleId = false)
    (haSt : a.strength = .strict) (hbSt : b.strength = .defeasible) :
    defeatsPriority a b = some .strictOverDefeasible := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  dsimp only [defeatsPriority]
  rw [haOv, hbOv]
  simp [hbeq, hr, defeatsSameRankTail, haSt, hbSt, RuleStrength.rank]

/-- Ayni hiyerarsi duzeyinde emredici kural (`.strict`), istisna kuralina (`.exception`) ustundur. -/
theorem strict_defeats_exception_same_rank (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId)
    (hr : a.origin.hierarchyRank = b.origin.hierarchyRank)
    (haOv : a.origin.overrides.contains b.ruleId = false)
    (hbOv : b.origin.overrides.contains a.ruleId = false)
    (haSt : a.strength = .strict) (hbSt : b.strength = .exception) :
    defeatsPriority a b = some .strictOverException := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  dsimp only [defeatsPriority]
  rw [haOv, hbOv]
  simp [hbeq, hr, defeatsSameRankTail, haSt, hbSt, RuleStrength.rank]

/-- Ayni hiyerarsi duzeyinde istisna kurali (`.exception`), varsayilan asilabilir kurala
    (`.defeasible`) ustundur (`strict > exception > defeasible`). -/
theorem exception_defeats_defeasible_same_rank (a b : DefeasibleRule)
    (hne : a.ruleId ≠ b.ruleId)
    (hr : a.origin.hierarchyRank = b.origin.hierarchyRank)
    (haOv : a.origin.overrides.contains b.ruleId = false)
    (hbOv : b.origin.overrides.contains a.ruleId = false)
    (haSt : a.strength = .exception) (hbSt : b.strength = .defeasible) :
    defeatsPriority a b = some .exceptionOverDefeasible := by
  have hbeq : (a.ruleId == b.ruleId) = false := beq_false_of_ne hne
  dsimp only [defeatsPriority]
  rw [haOv, hbOv]
  simp [hbeq, hr, defeatsSameRankTail, haSt, hbSt, RuleStrength.rank]

/-! #### 4.3 Kesici istisna, acik doku ve tekil kural uyum teoremleri -/

private theorem findActiveUndercut_isSome_iff (rid : String) (ds : List UndercuttingDefeater) :
    (findActiveUndercut rid ds).isSome = true ↔
      ∃ d ∈ ds, d.targetRuleId = rid ∧ d.active = .yes := by
  induction ds with
  | nil => simp [findActiveUndercut]
  | cons d rest ih =>
      unfold findActiveUndercut
      by_cases hcond : (d.targetRuleId == rid && d.active == .yes) = true
      · simp only [hcond, ↓reduceIte, Option.isSome_some, true_iff]
        have ⟨ht, ha⟩ := Bool.and_eq_true_iff.mp hcond
        exact ⟨d, List.mem_cons_self, beq_iff_eq.mp ht, beq_iff_eq.mp ha⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro ⟨x, hx, ht, ha⟩
          exact ⟨x, List.mem_cons_of_mem d hx, ht, ha⟩
        · intro ⟨x, hx, ht, ha⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · have : (x.targetRuleId == rid && x.active == .yes) = true := by
              simp [ht, ha]
            exact absurd this hcond
          · exact ⟨x, hmem, ht, ha⟩

private theorem findActiveUndercut_eq_none_iff (rid : String) (ds : List UndercuttingDefeater) :
    findActiveUndercut rid ds = none ↔
      ∀ d ∈ ds, d.targetRuleId = rid → d.active ≠ .yes := by
  constructor
  · intro hnone d hmem ht ha
    have hsome : (findActiveUndercut rid ds).isSome = true :=
      (findActiveUndercut_isSome_iff rid ds).mpr ⟨d, hmem, ht, ha⟩
    simp [hnone] at hsome
  · intro hall
    cases h : findActiveUndercut rid ds with
    | none => rfl
    | some exc =>
        have hsome : (findActiveUndercut rid ds).isSome = true := by simp [h]
        have ⟨d, hmem, ht, ha⟩ := (findActiveUndercut_isSome_iff rid ds).mp hsome
        exact absurd ha (hall d hmem ht)

private theorem collectUnknownUndercuts_ne_nil_iff (rid : String) (ds : List UndercuttingDefeater) :
    collectUnknownUndercuts rid ds ≠ [] ↔
      ∃ d ∈ ds, d.targetRuleId = rid ∧ d.active = .unknown := by
  induction ds with
  | nil => simp [collectUnknownUndercuts]
  | cons d rest ih =>
      unfold collectUnknownUndercuts
      by_cases hcond : (d.targetRuleId == rid && d.active == .unknown) = true
      · simp only [hcond, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        have ⟨ht, ha⟩ := Bool.and_eq_true_iff.mp hcond
        exact ⟨d, List.mem_cons_self, beq_iff_eq.mp ht, beq_iff_eq.mp ha⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · intro ⟨x, hx, ht, ha⟩
          exact ⟨x, List.mem_cons_of_mem d hx, ht, ha⟩
        · intro ⟨x, hx, ht, ha⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · have : (x.targetRuleId == rid && x.active == .unknown) = true := by
              simp [ht, ha]
            exact absurd this hcond
          · exact ⟨x, hmem, ht, ha⟩

private theorem mem_collectUnknownUndercuts_of_mem (rid : String)
    (ds : List UndercuttingDefeater) (d : UndercuttingDefeater)
    (hmem : d ∈ ds) (ht : d.targetRuleId = rid) (ha : d.active = .unknown) :
    undercutUncertaintyItem d ∈ collectUnknownUndercuts rid ds := by
  induction ds with
  | nil => cases hmem
  | cons x rest ih =>
      unfold collectUnknownUndercuts
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hcond : (d.targetRuleId == rid && d.active == .unknown) = true := by simp [ht, ha]
        simp [hcond]
      · by_cases hcond : (x.targetRuleId == rid && x.active == .unknown) = true
        · simp only [hcond, ↓reduceIte]
          exact List.mem_cons_of_mem _ (ih hrest)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest

/-- Etkin bir kesici istisna (`.yes`), kosul `.no` olmadigi surece kurali
    `.defeatedByException` durumuna cevirir. -/
theorem undercutting_exception_defeats_rule (r : DefeasibleRule) (trig : TriBool)
    (ds : List UndercuttingDefeater) (htrig : trig ≠ .no)
    (hexc : ∃ d ∈ ds, d.targetRuleId = r.ruleId ∧ d.active = .yes) :
    ∃ exc, evalRule r trig ds = .defeatedByException exc := by
  have hsome : (findActiveUndercut r.ruleId ds).isSome = true :=
    (findActiveUndercut_isSome_iff r.ruleId ds).mpr hexc
  cases hfind : findActiveUndercut r.ruleId ds with
  | none => simp [hfind] at hsome
  | some exc =>
      refine ⟨exc, ?_⟩
      cases trig with
      | no => exact absurd rfl htrig
      | yes => simp [evalRule, evalUndercuttingList, hfind]
      | unknown => simp [evalRule, evalUndercuttingList, hfind]

/-- Etkin bir kesici istisna varken kural hicbir kosul ve eylem altinda `.viol` uretmez;
    uyum sonucu her zaman `Verdict.mkSat` olur. -/
theorem undercutting_exception_blocks_violation (r : DefeasibleRule) (trig : TriBool)
    (ds : List UndercuttingDefeater) (acted : TriBool)
    (hexc : ∃ d ∈ ds, d.targetRuleId = r.ruleId ∧ d.active = .yes) :
    evalSingleRuleCompliance r (evalRule r trig ds) acted = Verdict.mkSat := by
  cases trig with
  | no => simp [evalRule, evalSingleRuleCompliance]
  | yes =>
      have ⟨exc, hdef⟩ := undercutting_exception_defeats_rule r .yes ds (by decide) hexc
      simp [hdef, evalSingleRuleCompliance]
  | unknown =>
      have ⟨exc, hdef⟩ := undercutting_exception_defeats_rule r .unknown ds (by decide) hexc
      simp [hdef, evalSingleRuleCompliance]

/-- Kosul `.unknown` oldugunda tekil kural degerlendirmesi asla `.viol` uretmez. -/
theorem unknown_trigger_never_viol (r : DefeasibleRule)
    (ds : List UndercuttingDefeater) (acted : TriBool) :
    (evalSingleRuleCompliance r (evalRule r .unknown ds) acted).status ≠ .viol := by
  unfold evalRule
  cases evalUndercuttingList r.ruleId ds with
  | defeated _ => simp [evalSingleRuleCompliance, Verdict.mkSat]
  | uncertain _ _ =>
      cases r.openTextureGuard <;> simp [evalSingleRuleCompliance, Verdict.mkUndet]
  | noneActive =>
      cases r.openTextureGuard <;> simp [evalSingleRuleCompliance, Verdict.mkUndet]

/-- Etkin kesici istisna yokken kosul `.unknown` ise sonuc kesin olarak `.undet` olur. -/
theorem unknown_trigger_without_active_defeater_undet (r : DefeasibleRule)
    (ds : List UndercuttingDefeater) (acted : TriBool)
    (hno : ∀ d ∈ ds, d.targetRuleId = r.ruleId → d.active ≠ .yes) :
    (evalSingleRuleCompliance r (evalRule r .unknown ds) acted).status = .undet := by
  have hnone : findActiveUndercut r.ruleId ds = none :=
    (findActiveUndercut_eq_none_iff r.ruleId ds).mpr hno
  unfold evalRule evalUndercuttingList
  rw [hnone]
  cases collectUnknownUndercuts r.ruleId ds with
  | nil => cases r.openTextureGuard <;> simp [evalSingleRuleCompliance, Verdict.mkUndet]
  | cons _ _ => cases r.openTextureGuard <;> simp [evalSingleRuleCompliance, Verdict.mkUndet]

/-- Acik doku koruyucusu (`openTextureGuard = some reason`) etkin ve kesici istisna yoksa
    kural tetiklense dahi sonuc `.undet` kalir, asla `.viol` olmaz. -/
theorem open_texture_guard_active_undet (r : DefeasibleRule) (reason : OpenTextureReason)
    (ds : List UndercuttingDefeater) (acted : TriBool)
    (hguard : r.openTextureGuard = some reason)
    (hno : ∀ d ∈ ds, d.targetRuleId = r.ruleId → d.active ≠ .yes) :
    (evalSingleRuleCompliance r (evalRule r .yes ds) acted).status = .undet := by
  have hnone : findActiveUndercut r.ruleId ds = none :=
    (findActiveUndercut_eq_none_iff r.ruleId ds).mpr hno
  unfold evalRule evalUndercuttingList
  rw [hnone]
  cases collectUnknownUndercuts r.ruleId ds <;>
    simp [hguard, evalSingleRuleCompliance, Verdict.mkUndet]

/-- Hem `openTextureGuard = some reason` hem de belirsiz (`.unknown`) kesici istisna `d`
    varken `evalRule` ve `evalSingleRuleCompliance` her iki belirsizlik gerekcesini de
    eksiksiz korur (hicbiri dusurulmez). -/
theorem open_texture_and_unknown_defeater_both_preserved (r : DefeasibleRule)
    (reason : OpenTextureReason) (ds : List UndercuttingDefeater) (d : UndercuttingDefeater)
    (acted : TriBool)
    (hguard : r.openTextureGuard = some reason)
    (hno : ∀ x ∈ ds, x.targetRuleId = r.ruleId → x.active ≠ .yes)
    (hmem : d ∈ ds) (ht : d.targetRuleId = r.ruleId) (ha : d.active = .unknown) :
    ∃ h t, evalRule r .yes ds = .undetermined h t ∧
      UncertaintyItem.openTexture reason ∈ h :: t ∧
      undercutUncertaintyItem d ∈ h :: t ∧
      UncertaintyItem.openTexture reason ∈ (evalSingleRuleCompliance r (evalRule r .yes ds) acted).uncertain ∧
      undercutUncertaintyItem d ∈ (evalSingleRuleCompliance r (evalRule r .yes ds) acted).uncertain := by
  have hnone : findActiveUndercut r.ruleId ds = none :=
    (findActiveUndercut_eq_none_iff r.ruleId ds).mpr hno
  have hdmem : undercutUncertaintyItem d ∈ collectUnknownUndercuts r.ruleId ds :=
    mem_collectUnknownUndercuts_of_mem r.ruleId ds d hmem ht ha
  cases hc : collectUnknownUndercuts r.ruleId ds with
  | nil => rw [hc] at hdmem; cases hdmem
  | cons u us =>
      rw [hc] at hdmem
      refine ⟨.openTexture reason, u :: us, ?_, List.mem_cons_self, List.mem_cons_of_mem _ hdmem, ?_, ?_⟩
      · simp [evalRule, evalUndercuttingList, hnone, hc, hguard]
      · simp [evalRule, evalUndercuttingList, hnone, hc, hguard, evalSingleRuleCompliance, Verdict.mkUndet]
      · simp [evalRule, evalUndercuttingList, hnone, hc, hguard, evalSingleRuleCompliance, Verdict.mkUndet]
        exact Or.inr (List.mem_cons.mp hdmem)

/-- Belirsiz (`.unknown`) kesici istisna kurali sessizce ihlale dusurmez. -/
theorem unknown_exception_prevents_violation (r : DefeasibleRule) (trig : TriBool)
    (ds : List UndercuttingDefeater) (acted : TriBool)
    (hunk : ∃ d ∈ ds, d.targetRuleId = r.ruleId ∧ d.active = .unknown) :
    (evalSingleRuleCompliance r (evalRule r trig ds) acted).status ≠ .viol := by
  cases trig with
  | no => simp [evalRule, evalSingleRuleCompliance, Verdict.mkSat]
  | unknown => exact unknown_trigger_never_viol r ds acted
  | yes =>
      unfold evalRule evalUndercuttingList
      cases hfind : findActiveUndercut r.ruleId ds with
      | some exc => simp [evalSingleRuleCompliance, Verdict.mkSat]
      | none =>
          have hne : collectUnknownUndercuts r.ruleId ds ≠ [] :=
            (collectUnknownUndercuts_ne_nil_iff r.ruleId ds).mpr hunk
          cases hc : collectUnknownUndercuts r.ruleId ds with
          | nil => exact absurd hc hne
          | cons h t =>
              cases r.openTextureGuard <;> simp [evalSingleRuleCompliance, Verdict.mkUndet]

/-- Tekil kural ihlali icin saglamlik ve tamlik (gerek ve yeter kosul). -/
theorem single_rule_compliance_viol_iff (r : DefeasibleRule) (app : RuleApplicability)
    (acted : TriBool) :
    (evalSingleRuleCompliance r app acted).status = .viol ↔
      app = .applicable ∧
        ((r.modality = .obligatory ∧ acted = .no) ∨
         (r.modality = .prohibited ∧ acted = .yes)) := by
  cases app with
  | inapplicablePrereq _ => simp [evalSingleRuleCompliance, Verdict.mkSat]
  | defeatedByException _ => simp [evalSingleRuleCompliance, Verdict.mkSat]
  | undetermined _ _ => simp [evalSingleRuleCompliance, Verdict.mkUndet]
  | applicable =>
      cases hm : r.modality <;> cases acted <;>
        simp [evalSingleRuleCompliance, hm, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- Tekil kural uyumu (`.sat`) icin saglamlik ve tamlik (gerek ve yeter kosul). -/
theorem single_rule_compliance_sat_iff (r : DefeasibleRule) (app : RuleApplicability)
    (acted : TriBool) :
    (evalSingleRuleCompliance r app acted).status = .sat ↔
      (∃ c, app = .inapplicablePrereq c) ∨
      (∃ e, app = .defeatedByException e) ∨
      (app = .applicable ∧
        (r.modality = .permitted ∨
         (r.modality = .obligatory ∧ acted = .yes) ∨
         (r.modality = .prohibited ∧ acted = .no))) := by
  cases app with
  | inapplicablePrereq c => simp [evalSingleRuleCompliance, Verdict.mkSat]
  | defeatedByException e => simp [evalSingleRuleCompliance, Verdict.mkSat]
  | undetermined _ _ => simp [evalSingleRuleCompliance, Verdict.mkUndet]
  | applicable =>
      cases hm : r.modality <;> cases acted <;>
        simp [evalSingleRuleCompliance, hm, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

/-- Eylem olgusu `.unknown` iken tekil kural asla `.viol` uretmez. -/
theorem single_rule_unknown_action_never_viol (r : DefeasibleRule) (app : RuleApplicability) :
    (evalSingleRuleCompliance r app .unknown).status ≠ .viol := by
  intro hv
  have h := (single_rule_compliance_viol_iff r app .unknown).mp hv
  rcases h.2 with ⟨_, h1⟩ | ⟨_, h2⟩
  · cases h1
  · cases h2

/-! #### 4.4 Sonlu Dung cozumleme, yeniden yururluk, dongu, acik izin ve belirsiz ustunluk teoremleri -/

/-- Farkli eylem veya baglam uzerindeki iki kural (Hohfeldci ek alan olsun ya da olmasin)
    asla catisma uretmez. -/
theorem detect_rule_collision_requires_same_action_context (a b : DefeasibleRule)
    (h : a.ctx.action ≠ b.ctx.action ∨ a.ctx.context ≠ b.ctx.context) :
    detectRuleCollision a b = none := by
  have hctxNe : (a.ctx == b.ctx) = false := by
    apply beq_false_of_ne
    intro heq
    rcases h with hact | hctx
    · exact hact (congrArg NormContext.action heq)
    · exact hctx (congrArg NormContext.context heq)
  have hHoh : ruleHohfeldCollision a b = false := by
    unfold ruleHohfeldCollision DefeasibleRule.toRelationalPosition
    cases a.hohfeld <;> cases b.hohfeld <;> cases a.counterparty <;> cases b.counterparty <;>
      simp only [hctxNe, Bool.false_and]
    all_goals
      unfold isInstitutionalCollision isSamePartyOppositeCollision isCrossPartyDirectionalCollision
      rcases h with hact | hctx
      · have ha : (a.ctx.action == b.ctx.action) = false := beq_false_of_ne hact
        simp [ha]
      · have hc : (a.ctx.context == b.ctx.context) = false := beq_false_of_ne hctx
        simp [hc]
  simp [detectRuleCollision, normativelyIncompatible, hctxNe, hHoh]

/-- Hohfeldci iliskisel alan yoksa farkli `NormContext` uzerindeki iki kural asla catisma uretmez. -/
theorem detect_rule_collision_requires_same_context (a b : DefeasibleRule)
    (hhoh : a.hohfeld = none ∨ b.hohfeld = none) (h : a.ctx ≠ b.ctx) :
    detectRuleCollision a b = none := by
  have hbeq : (a.ctx == b.ctx) = false := beq_false_of_ne h
  have hHoh : ruleHohfeldCollision a b = false := by
    rcases hhoh with ha | hb
    · cases hbh : b.hohfeld <;> cases hbc : b.counterparty <;>
        simp [ruleHohfeldCollision, DefeasibleRule.toRelationalPosition, ha, hbh, hbc]
    · cases hah : a.hohfeld <;> cases hac : a.counterparty <;>
        simp [ruleHohfeldCollision, DefeasibleRule.toRelationalPosition, hb, hah, hac]
  simp [detectRuleCollision, normativelyIncompatible, hbeq, hHoh]

/-- Kurumsal Hohfeldci alan ve acik izin istisnasi yokken (`obligatory`/`prohibited` ve
    olagan `permitted` alt kumesi), `detectRuleCollision` dogrudan
    `Verdict.detectNormativeCollision` ile birebir ortusur. -/
theorem detect_rule_collision_bridges_verdict (a b : DefeasibleRule)
    (ha : a.hohfeld = none) (hb : b.hohfeld = none)
    (hpa : a.isExplicitPermission = false) (hpb : b.isExplicitPermission = false) :
    detectRuleCollision a b =
      detectNormativeCollision (a.toNormEvalInput .applicable) (b.toNormEvalInput .applicable) := by
  unfold detectRuleCollision detectNormativeCollision DefeasibleRule.toNormEvalInput
    normativelyIncompatible deonticRuleIncompatible ruleHohfeldCollision
    DefeasibleRule.toRelationalPosition
  simp only [ha, hb, hpa, hpb, Bool.false_and, Bool.or_false]
  by_cases hctx : (a.ctx == b.ctx) = true
  · cases a.modality <;> cases b.modality <;> simp [hctx, deonticIncompatible]
  · simp [hctx]

private theorem resolvedRuleVerdict_ne_conf (rr : ResolvedRule) (acted : TriBool) :
    (resolvedRuleVerdict rr acted).status ≠ .conf := by
  cases h : rr.status with
  | inapplicable _ => simp [resolvedRuleVerdict, h, Verdict.mkSat]
  | defeatedByUndercut _ => simp [resolvedRuleVerdict, h, Verdict.mkSat]
  | defeatedByRebuttal _ _ => simp [resolvedRuleVerdict, h, Verdict.mkSat]
  | undecidedCyclic => simp [resolvedRuleVerdict, h, Verdict.mkSat]
  | undetermined _ _ => simp [resolvedRuleVerdict, h, Verdict.mkUndet]
  | active =>
      simp only [resolvedRuleVerdict, h, evalSingleRuleCompliance]
      cases rr.rule.modality <;> cases acted <;>
        simp [Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]

private theorem foldl_and_ne_conf (vs : List Verdict) (acc : Verdict)
    (hacc : acc.status ≠ .conf) (hall : ∀ v ∈ vs, v.status ≠ .conf) :
    (vs.foldl Verdict.and acc).status ≠ .conf := by
  induction vs generalizing acc with
  | nil => exact hacc
  | cons v rest ih =>
      apply ih
      · intro hconf
        have hv : v.status ≠ .conf := hall v List.mem_cons_self
        cases ha : acc.status <;> cases hb : v.status <;>
          simp_all [Verdict.and, statusAnd]
      · intro x hx
        exact hall x (List.mem_cons_of_mem v hx)

private theorem andAll_ne_conf (vs : List Verdict) (hall : ∀ v ∈ vs, v.status ≠ .conf) :
    (Verdict.andAll vs).status ≠ .conf := by
  cases vs with
  | nil => simp [Verdict.andAll, Verdict.mkSat]
  | cons v rest =>
      apply foldl_and_ne_conf rest v (hall v List.mem_cons_self)
      intro x hx
      exact hall x (List.mem_cons_of_mem v hx)

private theorem and_undet_ne_conf (h : UncertaintyItem) (t : List UncertaintyItem) (v : Verdict)
    (hv : v.status ≠ .conf) :
    (Verdict.and (Verdict.mkUndet h t) v).status ≠ .conf := by
  cases hs : v.status <;> simp_all [Verdict.and, Verdict.mkUndet, statusAnd]

/-- Genel degismez: kural kumesi degerlendirmesinin `.conf` vermesi ancak ve ancak
    cozumleme sonucunda en az bir giderilemeyen normatif catisma kalmasiyla mumkundur. -/
theorem evalCompliance_conf_iff_collisions_nonempty (rules : List DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool) :
    (evalComplianceWithDefeasibleRules rules triggers defeaters acted).status = .conf ↔
      (resolveRuleSet rules triggers defeaters).collisions ≠ [] := by
  dsimp only [evalComplianceWithDefeasibleRules]
  have hbase : (Verdict.andAll ((resolveRuleSet rules triggers defeaters).resolved.map
      fun rr => resolvedRuleVerdict rr acted)).status ≠ .conf := by
    apply andAll_ne_conf
    intro v hv
    rcases List.mem_map.mp hv with ⟨rr, _, rfl⟩
    exact resolvedRuleVerdict_ne_conf rr acted
  have htrig : (match collectConflictingTriggerItems rules triggers with
      | [] => Verdict.andAll ((resolveRuleSet rules triggers defeaters).resolved.map
          fun rr => resolvedRuleVerdict rr acted)
      | h :: t => Verdict.and (Verdict.mkUndet h t)
          (Verdict.andAll ((resolveRuleSet rules triggers defeaters).resolved.map
            fun rr => resolvedRuleVerdict rr acted))).status ≠ .conf := by
    cases collectConflictingTriggerItems rules triggers with
    | nil => exact hbase
    | cons h t => exact and_undet_ne_conf h t _ hbase
  cases hc : (resolveRuleSet rules triggers defeaters).collisions with
  | nil =>
      simp only [ne_eq, not_true_eq_false, iff_false]
      exact htrig
  | cons c cs =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      exact and_conf_absorbing (Verdict.mkConf c cs) _ (Or.inl rfl)

private theorem pair_no_collision_of_detect_none (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (h12 : detectRuleCollision r1 r2 = none) :
    (resolveRuleSet [r1, r2] triggers defeaters).collisions = [] := by
  have hinc12 : normativelyIncompatible r1 r2 = false := by
    unfold detectRuleCollision at h12
    cases hi : normativelyIncompatible r1 r2 with
    | false => rfl
    | true => simp [hi] at h12
  have hinc21 : normativelyIncompatible r2 r1 = false := by
    rw [normatively_incompatible_symm]; exact hinc12
  have hdef12 : defeatsByRebuttal r1 r2 = false := by
    simp [defeatsByRebuttal, rebuttingDefeat, hinc12]
  have hdef21 : defeatsByRebuttal r2 r1 = false := by
    simp [defeatsByRebuttal, rebuttingDefeat, hinc21]
  have hdef11 : defeatsByRebuttal r1 r1 = false := defeatsByRebuttal_irrefl r1
  have hdef22 : defeatsByRebuttal r2 r2 = false := defeatsByRebuttal_irrefl r2
  dsimp only [resolveRuleSet, List.map]
  cases hr12 : (r1 == r2) <;>
    cases ha1 : evalRule r1 (lookupTriBool triggers r1.ruleId) defeaters <;>
    cases ha2 : evalRule r2 (lookupTriBool triggers r2.ruleId) defeaters <;>
    simp [List.filterMap, groundedFixpoint, groundedIterate, groundedStep,
      isDefeatedByAccepted, findAcceptedRebuttingDefeater,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
      rebuttingDefeat, hinc12, hinc21, hdef11, hdef22, hdef12, hdef21, hr12,
      detectPairwiseCollisions, h12]

/-- Farkli eylem veya baglam uzerindeki iki kural icin `resolveRuleSet` asla catisma uretmez. -/
theorem different_action_or_context_pair_never_collides (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (h : r1.ctx.action ≠ r2.ctx.action ∨ r1.ctx.context ≠ r2.ctx.context) :
    (resolveRuleSet [r1, r2] triggers defeaters).collisions = [] :=
  pair_no_collision_of_detect_none r1 r2 triggers defeaters
    (detect_rule_collision_requires_same_action_context r1 r2 h)

/-- Hohfeldci iliskisel alan yokken farkli `NormContext` uzerindeki iki kural asla catisma uretmez. -/
theorem different_context_pair_never_collides (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (hhoh : r1.hohfeld = none ∨ r2.hohfeld = none)
    (hctx : r1.ctx ≠ r2.ctx) :
    (resolveRuleSet [r1, r2] triggers defeaters).collisions = [] :=
  pair_no_collision_of_detect_none r1 r2 triggers defeaters
    (detect_rule_collision_requires_same_context r1 r2 hhoh hctx)

/-- Ustun kural (`defeatsPriority r1 r2 = some _`) bagdasmaz alt kurali karsi-argumanla
    yendiginde `.conf` uretilmez. -/
theorem superior_rule_resolves_conflict_no_conf (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hinc : normativelyIncompatible r1 r2 = true)
    (hsup : (defeatsPriority r1 r2).isSome = true) :
    (evalComplianceWithDefeasibleRules [r1, r2] triggers defeaters acted).status ≠ .conf := by
  intro hconf
  have hne := (evalCompliance_conf_iff_collisions_nonempty [r1, r2] triggers defeaters acted).mp hconf
  apply hne
  have hne12 : (r1 == r2) = false := by
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [normatively_incompatible_irrefl] at hinc
    exact Bool.false_ne_true hinc
  have hdef11 : defeatsByRebuttal r1 r1 = false := defeatsByRebuttal_irrefl r1
  have hdef22 : defeatsByRebuttal r2 r2 = false := defeatsByRebuttal_irrefl r2
  cases hp : defeatsPriority r1 r2 with
  | none => simp [hp] at hsup
  | some reason =>
      have hreb12 : rebuttingDefeat r1 r2 =
          some { defeaterId := r1.ruleId, targetId := r2.ruleId, kind := .rebutting, reason := some reason } := by
        simp [rebuttingDefeat, hinc, hp]
      have hdef12 : defeatsByRebuttal r1 r2 = true := by
        simp [defeatsByRebuttal, hreb12]
      have hdef21 : defeatsByRebuttal r2 r1 = false :=
        defeatsByRebuttal_asymm r1 r2 hdef12
      dsimp only [resolveRuleSet, List.map]
      cases ha1 : evalRule r1 (lookupTriBool triggers r1.ruleId) defeaters <;>
        cases ha2 : evalRule r2 (lookupTriBool triggers r2.ruleId) defeaters <;>
        simp [List.filterMap, groundedFixpoint, groundedIterate, groundedStep,
          isDefeatedByAccepted, annotateUncertainBlockers, propagateUncertainBlockersIterate,
          propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
          findAcceptedRebuttingDefeater, hreb12, hdef11, hdef22, hdef12, hdef21,
          hne12, detectPairwiseCollisions]

/-- Etkin, bagdasmaz ve karsilastirilamaz iki kural her zaman `.conf` uretir. -/
theorem incomparable_conflict_produces_conf (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hinc : normativelyIncompatible r1 r2 = true)
    (ha1 : evalRule r1 (lookupTriBool triggers r1.ruleId) defeaters = .applicable)
    (ha2 : evalRule r2 (lookupTriBool triggers r2.ruleId) defeaters = .applicable)
    (hno12 : defeatsPriority r1 r2 = none)
    (hno21 : defeatsPriority r2 r1 = none) :
    (evalComplianceWithDefeasibleRules [r1, r2] triggers defeaters acted).status = .conf := by
  rw [evalCompliance_conf_iff_collisions_nonempty]
  have hdef11 : defeatsByRebuttal r1 r1 = false := defeatsByRebuttal_irrefl r1
  have hdef22 : defeatsByRebuttal r2 r2 = false := defeatsByRebuttal_irrefl r2
  have hdef12 : defeatsByRebuttal r1 r2 = false := by
    simp [defeatsByRebuttal, rebuttingDefeat, hno12]
  have hdef21 : defeatsByRebuttal r2 r1 = false := by
    simp [defeatsByRebuttal, rebuttingDefeat, hno21]
  have hne12 : (r1 == r2) = false := by
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [normatively_incompatible_irrefl] at hinc
    exact Bool.false_ne_true hinc
  have hcol : detectRuleCollision r1 r2 = some { ctx := r1.ctx, normA := r1.ruleId, normB := r2.ruleId } := by
    simp [detectRuleCollision, hinc]
  simp [resolveRuleSet, ha1, ha2, groundedFixpoint, groundedIterate, groundedStep,
    annotateUncertainBlockers, propagateUncertainBlockersIterate,
    propagateUncertainBlockersStep, hdef11, hdef22, hdef12, hdef21,
    hne12, detectPairwiseCollisions, hcol]

/-- Karsi-taraf yonlu kurumsal yetki catismasi: A'nin B uzerindeki `power` yetkisi ile
    B'nin A'ya karsi `immunity` bagisikligi ayni eylem/baglamda karsilastirilamaz oldugunda
    her zaman `.conf` uretir. -/
theorem institutional_power_immunity_conflict_produces_conf (r1 r2 : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hact : r1.ctx.action = r2.ctx.action)
    (hctx : r1.ctx.context = r2.ctx.context)
    (hcp1 : r1.counterparty = some r2.ctx.actor)
    (hcp2 : r2.counterparty = some r1.ctx.actor)
    (hp1 : r1.hohfeld = some .power) (hp2 : r2.hohfeld = some .immunity)
    (ha1 : evalRule r1 (lookupTriBool triggers r1.ruleId) defeaters = .applicable)
    (ha2 : evalRule r2 (lookupTriBool triggers r2.ruleId) defeaters = .applicable)
    (hno12 : defeatsPriority r1 r2 = none)
    (hno21 : defeatsPriority r2 r1 = none) :
    (evalComplianceWithDefeasibleRules [r1, r2] triggers defeaters acted).status = .conf := by
  have hinc : normativelyIncompatible r1 r2 = true := by
    unfold normativelyIncompatible ruleHohfeldCollision DefeasibleRule.toRelationalPosition
    simp [hp1, hp2, hcp1, hcp2, isInstitutionalCollision, isCrossPartyDirectionalCollision,
      hact, hctx, HohfeldianPosition.correlative, HohfeldianPosition.opposite]
  exact incomparable_conflict_produces_conf r1 r2 triggers defeaters acted
    hinc ha1 ha2 hno12 hno21

/-- Acik izin istisnasi (`isExplicitPermission = true`) ayni baglamdaki daha alt duzeyli
    yasak kuralini (`.prohibited`) yendiginde, eylem gerceklesse dahi (`acted = .yes`)
    sonuc `.viol` degil `.sat` olur. -/
theorem explicit_permission_defeats_prohibition_allows_action (rPerm rProhib : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (hctx : rPerm.ctx = rProhib.ctx)
    (hperm : rPerm.isExplicitPermission = true)
    (hproh : rProhib.modality = .prohibited)
    (hsup : (defeatsPriority rPerm rProhib).isSome = true)
    (ha1 : evalRule rPerm (lookupTriBool triggers rPerm.ruleId) defeaters = .applicable)
    (ha2 : evalRule rProhib (lookupTriBool triggers rProhib.ruleId) defeaters = .applicable)
    (hnc1 : hasConflictingTriggerFor triggers rPerm.ruleId = false)
    (hnc2 : hasConflictingTriggerFor triggers rProhib.ruleId = false) :
    (evalComplianceWithDefeasibleRules [rPerm, rProhib] triggers defeaters .yes).status = .sat := by
  have hmodPerm : rPerm.modality = .permitted := by
    unfold DefeasibleRule.isExplicitPermission at hperm
    cases hm : rPerm.modality <;> simp [hm] at hperm ⊢
  have hinc : normativelyIncompatible rPerm rProhib = true := by
    simp [normativelyIncompatible, deonticRuleIncompatible, hctx, hperm, hproh]
  have hne12 : (rPerm == rProhib) = false := by
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [hmodPerm] at hproh
    cases hproh
  have hdef11 : defeatsByRebuttal rPerm rPerm = false := defeatsByRebuttal_irrefl rPerm
  have hdef22 : defeatsByRebuttal rProhib rProhib = false := defeatsByRebuttal_irrefl rProhib
  cases hp : defeatsPriority rPerm rProhib with
  | none => simp [hp] at hsup
  | some reason =>
      have hreb12 : rebuttingDefeat rPerm rProhib =
          some { defeaterId := rPerm.ruleId, targetId := rProhib.ruleId,
                 kind := .rebutting, reason := some reason } := by
        simp [rebuttingDefeat, hinc, hp]
      have hdef12 : defeatsByRebuttal rPerm rProhib = true := by
        simp [defeatsByRebuttal, hreb12]
      have hdef21 : defeatsByRebuttal rProhib rPerm = false :=
        defeatsByRebuttal_asymm rPerm rProhib hdef12
      simp [evalComplianceWithDefeasibleRules, resolveRuleSet, ha1, ha2,
        groundedFixpoint, groundedIterate, groundedStep,
        annotateUncertainBlockers, propagateUncertainBlockersIterate,
        propagateUncertainBlockersStep, findAcceptedRebuttingDefeater,
        hreb12, hdef11, hdef22, hdef12, hdef21, hne12,
        detectPairwiseCollisions, collectConflictingTriggerItems, hnc1, hnc2,
        Verdict.andAll, resolvedRuleVerdict, evalSingleRuleCompliance, hmodPerm,
        Verdict.and, Verdict.mkSat, statusAnd]

/-- Ayni baglamda etkin acik izin istisnasi ile karsilastirilamaz yasak kurali `.conf` uretir. -/
theorem incomparable_explicit_permission_prohibition_produces_conf (rPerm rProhib : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hctx : rPerm.ctx = rProhib.ctx)
    (hperm : rPerm.isExplicitPermission = true)
    (hproh : rProhib.modality = .prohibited)
    (ha1 : evalRule rPerm (lookupTriBool triggers rPerm.ruleId) defeaters = .applicable)
    (ha2 : evalRule rProhib (lookupTriBool triggers rProhib.ruleId) defeaters = .applicable)
    (hno12 : defeatsPriority rPerm rProhib = none)
    (hno21 : defeatsPriority rProhib rPerm = none) :
    (evalComplianceWithDefeasibleRules [rPerm, rProhib] triggers defeaters acted).status = .conf := by
  have hinc : normativelyIncompatible rPerm rProhib = true := by
    simp [normativelyIncompatible, deonticRuleIncompatible, hctx, hperm, hproh]
  exact incomparable_conflict_produces_conf rPerm rProhib triggers defeaters acted
    hinc ha1 ha2 hno12 hno21

/-- Yeniden yururluk (reinstatement) teoremi: `A -> B -> C` yenme zincirinde `A`, `B`'yi
    yendiginde `C` yeniden `.accepted` (`.active`) olarak geri kazanilir; hem `A` hem `C`
    etkin kalir ve her ikisinin de ihlali korunur (hicbir ihlal kaybolmaz). -/
theorem reinstatement_chain_preserves_reinstated_rule (rA rB rC : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (hAB : defeatsByRebuttal rA rB = true)
    (hBC : defeatsByRebuttal rB rC = true)
    (hAC : defeatsByRebuttal rA rC = false)
    (hCA : defeatsByRebuttal rC rA = false)
    (hincAC : normativelyIncompatible rA rC = false)
    (hmodA : rA.modality = .obligatory) (hmodC : rC.modality = .obligatory)
    (haA : evalRule rA (lookupTriBool triggers rA.ruleId) defeaters = .applicable)
    (haB : evalRule rB (lookupTriBool triggers rB.ruleId) defeaters = .applicable)
    (haC : evalRule rC (lookupTriBool triggers rC.ruleId) defeaters = .applicable)
    (hncA : hasConflictingTriggerFor triggers rA.ruleId = false)
    (hncB : hasConflictingTriggerFor triggers rB.ruleId = false)
    (hncC : hasConflictingTriggerFor triggers rC.ruleId = false) :
    groundedFixpoint [rA, rB, rC] [] = [(rA, .accepted), (rB, .defeated), (rC, .accepted)] ∧
    (evalComplianceWithDefeasibleRules [rA, rB, rC] triggers defeaters .no).status = .viol ∧
    rA.ruleId ∈ (evalComplianceWithDefeasibleRules [rA, rB, rC] triggers defeaters .no).violations ∧
    rC.ruleId ∈ (evalComplianceWithDefeasibleRules [rA, rB, rC] triggers defeaters .no).violations := by
  have hAA : defeatsByRebuttal rA rA = false := defeatsByRebuttal_irrefl rA
  have hBB : defeatsByRebuttal rB rB = false := defeatsByRebuttal_irrefl rB
  have hCC : defeatsByRebuttal rC rC = false := defeatsByRebuttal_irrefl rC
  have hBA : defeatsByRebuttal rB rA = false := defeatsByRebuttal_asymm rA rB hAB
  have hCB : defeatsByRebuttal rC rB = false := defeatsByRebuttal_asymm rB rC hBC
  have hfix : groundedFixpoint [rA, rB, rC] [] =
      [(rA, .accepted), (rB, .defeated), (rC, .accepted)] := by
    simp [groundedFixpoint, groundedIterate, groundedStep,
      hAA, hBB, hCC, hAB, hBA, hBC, hCB, hAC, hCA]
  have hneAB : (rA == rB) = false := by
    apply beq_false_of_ne
    intro heq; subst heq; rw [hAA] at hAB; exact Bool.false_ne_true hAB
  have hneBC : (rB == rC) = false := by
    apply beq_false_of_ne
    intro heq; subst heq; rw [hBB] at hBC; exact Bool.false_ne_true hBC
  have hcolAC : detectRuleCollision rA rC = none := by
    simp [detectRuleCollision, hincAC]
  have hrebAB_some : ∃ rel, rebuttingDefeat rA rB = some rel ∧ rel.reason.isSome = true := by
    unfold defeatsByRebuttal rebuttingDefeat at hAB
    cases hi : normativelyIncompatible rA rB with
    | false => simp [hi] at hAB
    | true =>
        cases hp : defeatsPriority rA rB with
        | none => simp [hi, hp] at hAB
        | some rsn =>
            exact ⟨{ defeaterId := rA.ruleId, targetId := rB.ruleId,
                     kind := .rebutting, reason := some rsn },
              by simp [rebuttingDefeat, hi, hp], rfl⟩
  rcases hrebAB_some with ⟨rel, hrebAB, hrelSome⟩
  cases hrsn : rel.reason with
  | none => simp [hrsn] at hrelSome
  | some rsn =>
      have hfindB : findAcceptedRebuttingDefeater rB [(rA, .accepted), (rB, .defeated), (rC, .accepted)] =
          some (rA.ruleId, rsn) := by
        simp [findAcceptedRebuttingDefeater, hrebAB, hrsn]
      have hneAC_cases : (rA == rC) = true ∨ (rA == rC) = false := Bool.eq_false_or_eq_true _
      refine ⟨hfix, ?_, ?_, ?_⟩
      all_goals
        rcases hneAC_cases with hACeq | hACne
        · have hEq : rA = rC := beq_iff_eq.mp hACeq
          subst hEq
          simp [evalComplianceWithDefeasibleRules, resolveRuleSet, haA, haB,
            hfix, annotateUncertainBlockers, propagateUncertainBlockersIterate,
            propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
            hfindB, hneAB, detectPairwiseCollisions, hcolAC,
            collectConflictingTriggerItems, hncA, hncB,
            Verdict.andAll, resolvedRuleVerdict, evalSingleRuleCompliance, hmodA,
            Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]
        · simp [evalComplianceWithDefeasibleRules, resolveRuleSet, haA, haB, haC,
            hfix, annotateUncertainBlockers, propagateUncertainBlockersIterate,
            propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
            hfindB, hneAB, hneBC, hACne, detectPairwiseCollisions, hcolAC,
            collectConflictingTriggerItems, hncA, hncB, hncC,
            Verdict.andAll, resolvedRuleVerdict, evalSingleRuleCompliance, hmodA, hmodC,
            Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-- Yenme dongusu teoremi: 4'lu bir yenme dongusunde (`A -> B -> C -> D -> A`) hicbir kural
    `.accepted` veya `.defeated` olmaz, hepsi `.undecided` kalir, dongusel catisma kaydi
    uretilir ve toplam hukum her zaman `.conf` olur (asla sessizce `.sat` olmaz). -/
theorem defeat_cycle_never_silently_sat (rA rB rC rD : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hAB : defeatsByRebuttal rA rB = true)
    (hBC : defeatsByRebuttal rB rC = true)
    (hCD : defeatsByRebuttal rC rD = true)
    (hDA : defeatsByRebuttal rD rA = true)
    (haA : evalRule rA (lookupTriBool triggers rA.ruleId) defeaters = .applicable)
    (haB : evalRule rB (lookupTriBool triggers rB.ruleId) defeaters = .applicable)
    (haC : evalRule rC (lookupTriBool triggers rC.ruleId) defeaters = .applicable)
    (haD : evalRule rD (lookupTriBool triggers rD.ruleId) defeaters = .applicable) :
    groundedFixpoint [rA, rB, rC, rD] [] =
      [(rA, .undecided), (rB, .undecided), (rC, .undecided), (rD, .undecided)] ∧
    (evalComplianceWithDefeasibleRules [rA, rB, rC, rD] triggers defeaters acted).status = .conf ∧
    (evalComplianceWithDefeasibleRules [rA, rB, rC, rD] triggers defeaters acted).status ≠ .sat := by
  have hstep : groundedStep []
      [(rA, .undecided), (rB, .undecided), (rC, .undecided), (rD, .undecided)] =
      [(rA, .undecided), (rB, .undecided), (rC, .undecided), (rD, .undecided)] := by
    simp [groundedStep, hAB, hBC, hCD, hDA]
  have hfix : groundedFixpoint [rA, rB, rC, rD] [] =
      [(rA, .undecided), (rB, .undecided), (rC, .undecided), (rD, .undecided)] := by
    unfold groundedFixpoint
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.map]
    simp only [groundedIterate, hstep]
  have hincAB : normativelyIncompatible rA rB = true := by
    unfold defeatsByRebuttal rebuttingDefeat at hAB
    cases hi : normativelyIncompatible rA rB with
    | false => simp [hi] at hAB
    | true => rfl
  have hcolAB : detectRuleCollision rA rB =
      some { ctx := rA.ctx, normA := rA.ruleId, normB := rB.ruleId } := by
    simp [detectRuleCollision, hincAB]
  have hconf : (evalComplianceWithDefeasibleRules [rA, rB, rC, rD] triggers defeaters acted).status = .conf := by
    rw [evalCompliance_conf_iff_collisions_nonempty]
    have hann : annotateUncertainBlockers
        [(rA, .undecided), (rB, .undecided), (rC, .undecided), (rD, .undecided)] [] =
        [(rA, .undecided, []), (rB, .undecided, []), (rC, .undecided, []), (rD, .undecided, [])] := by
      simp [annotateUncertainBlockers, propagateUncertainBlockersIterate,
        propagateUncertainBlockersStep, collectDirectUncertainDefeaters]
    have hfindA : ([(rA, GroundedLabel.undecided, ([] : List UncertaintyItem)),
        (rB, .undecided, []), (rC, .undecided, []), (rD, .undecided, [])]).find?
        (fun entry => entry.1 == rA) = some (rA, .undecided, []) := by
      simp [List.find?]
    have hfindB : ([(rA, GroundedLabel.undecided, ([] : List UncertaintyItem)),
        (rB, .undecided, []), (rC, .undecided, []), (rD, .undecided, [])]).find?
        (fun entry => entry.1 == rB) = some (rB, .undecided, []) := by
      have hne : (rA == rB) = false := by
        apply beq_false_of_ne
        intro heq; subst heq; rw [defeatsByRebuttal_irrefl] at hAB; exact Bool.false_ne_true hAB
      simp [List.find?, hne]
    have hfindC : ∃ x, ([(rA, GroundedLabel.undecided, ([] : List UncertaintyItem)),
        (rB, .undecided, []), (rC, .undecided, []), (rD, .undecided, [])]).find?
        (fun entry => entry.1 == rC) = some (x, .undecided, []) := by
      cases h1 : (rA == rC) <;> cases h2 : (rB == rC) <;> simp [List.find?, h1, h2]
    have hfindD : ∃ x, ([(rA, GroundedLabel.undecided, ([] : List UncertaintyItem)),
        (rB, .undecided, []), (rC, .undecided, []), (rD, .undecided, [])]).find?
        (fun entry => entry.1 == rD) = some (x, .undecided, []) := by
      cases h1 : (rA == rD) <;> cases h2 : (rB == rD) <;> cases h3 : (rC == rD) <;>
        simp [List.find?, h1, h2, h3]
    rcases hfindC with ⟨xC, hxC⟩
    rcases hfindD with ⟨xD, hxD⟩
    simp [resolveRuleSet, haA, haB, haC, haD, hfix, hann, hfindA, hfindB, hxC, hxD,
      detectPairwiseCollisions, hcolAB]
  refine ⟨hfix, hconf, ?_⟩
  rw [hconf]
  decide

/-- Belirsiz ustun kural teoremi: alt kurali yenebilecek ustun bir kural belirsiz
    (`.undetermined h t`) ise alt kural sert `.viol` uretmez; toplam hukum ustun kuralin
    belirsizlik gerekcelerini tasiyan `.undet` olur. -/
theorem uncertain_superior_defeater_prevents_hard_viol (rSup rInf : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool) (h : UncertaintyItem) (t : List UncertaintyItem)
    (hdef : defeatsByRebuttal rSup rInf = true)
    (hsupUndet : evalRule rSup (lookupTriBool triggers rSup.ruleId) defeaters = .undetermined h t)
    (hinfApp : evalRule rInf (lookupTriBool triggers rInf.ruleId) defeaters = .applicable) :
    (evalComplianceWithDefeasibleRules [rSup, rInf] triggers defeaters acted).status = .undet ∧
    (evalComplianceWithDefeasibleRules [rSup, rInf] triggers defeaters acted).status ≠ .viol ∧
    h ∈ (evalComplianceWithDefeasibleRules [rSup, rInf] triggers defeaters acted).uncertain := by
  have hInfIrrefl : defeatsByRebuttal rInf rInf = false := defeatsByRebuttal_irrefl rInf
  have hcol : (resolveRuleSet [rSup, rInf] triggers defeaters).collisions = [] := by
    simp [resolveRuleSet, hsupUndet, hinfApp, groundedFixpoint, groundedIterate, groundedStep,
      isDefeatedByAccepted, findAcceptedRebuttingDefeater,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
      hdef, hInfIrrefl, detectPairwiseCollisions]
  have hres : (resolveRuleSet [rSup, rInf] triggers defeaters).resolved =
      [{ rule := rSup, status := .undetermined h t },
       { rule := rInf, status := .undetermined h t }] := by
    simp [resolveRuleSet, hsupUndet, hinfApp, groundedFixpoint, groundedIterate, groundedStep,
      isDefeatedByAccepted, findAcceptedRebuttingDefeater,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
      hdef, hInfIrrefl]
  dsimp only [evalComplianceWithDefeasibleRules]
  rw [hcol, hres]
  cases hc : collectConflictingTriggerItems [rSup, rInf] triggers with
  | nil =>
      simp [Verdict.andAll, resolvedRuleVerdict, Verdict.and, Verdict.mkUndet, statusAnd]
  | cons ch ct =>
      simp [Verdict.andAll, resolvedRuleVerdict, Verdict.and, Verdict.mkUndet, statusAnd]

private theorem mem_lookupTriBoolAll_of_mem (env : List (String × TriBool)) (key : String) (v : TriBool)
    (hmem : (key, v) ∈ env) :
    v ∈ lookupTriBoolAll env key := by
  induction env with
  | nil => cases hmem
  | cons p rest ih =>
      unfold lookupTriBoolAll
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp
      · cases hp : (p.1 == key)
        · simp only [List.filterMap_cons, hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest
        · simp only [List.filterMap_cons, hp, ↓reduceIte]
          exact List.mem_cons_of_mem _ (ih hrest)

/-- Celisen yinelenen kosul teoremi: ayni kural kimligi icin kosul listesinde iki farkli
    deger (`v1 ≠ v2`) bulunursa `lookupTriBool` sessizce ilkini secmez, `.unknown` doner;
    `evalComplianceWithDefeasibleRules` ise `.undet` verir. -/
theorem conflicting_duplicate_trigger_yields_undet (r : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool) (v1 v2 : TriBool)
    (h1 : (r.ruleId, v1) ∈ triggers) (h2 : (r.ruleId, v2) ∈ triggers) (hne : v1 ≠ v2) :
    lookupTriBool triggers r.ruleId = .unknown ∧
    hasConflictingTriggerFor triggers r.ruleId = true ∧
    (evalComplianceWithDefeasibleRules [r] triggers defeaters acted).status = .undet := by
  have hm1 : v1 ∈ lookupTriBoolAll triggers r.ruleId := mem_lookupTriBoolAll_of_mem triggers r.ruleId v1 h1
  have hm2 : v2 ∈ lookupTriBoolAll triggers r.ruleId := mem_lookupTriBoolAll_of_mem triggers r.ruleId v2 h2
  have hnotall : ∀ v vs, lookupTriBoolAll triggers r.ruleId = v :: vs → vs.all (fun w => w == v) = false := by
    intro v vs heq
    rw [heq] at hm1 hm2
    cases hall : vs.all (fun w => w == v) with
    | false => rfl
    | true =>
        have hforall : ∀ w ∈ vs, w = v := by
          intro w hw
          have := (List.all_eq_true.mp hall) w hw
          exact beq_iff_eq.mp this
        have hv1 : v1 = v := by
          rcases List.mem_cons.mp hm1 with rfl | hrest
          · rfl
          · exact hforall v1 hrest
        have hv2 : v2 = v := by
          rcases List.mem_cons.mp hm2 with rfl | hrest
          · rfl
          · exact hforall v2 hrest
        exact absurd (hv1.trans hv2.symm) hne
  have hconfTrig : hasConflictingTriggerFor triggers r.ruleId = true := by
    unfold hasConflictingTriggerFor
    cases hall : lookupTriBoolAll triggers r.ruleId with
    | nil => rw [hall] at hm1; cases hm1
    | cons v vs => simp [hnotall v vs hall]
  have hlookup : lookupTriBool triggers r.ruleId = .unknown := by
    unfold lookupTriBool
    cases hall : lookupTriBoolAll triggers r.ruleId with
    | nil => rfl
    | cons v vs => simp [hnotall v vs hall]
  refine ⟨hlookup, hconfTrig, ?_⟩
  dsimp only [evalComplianceWithDefeasibleRules, resolveRuleSet, List.map]
  rw [hlookup]
  have hct : collectConflictingTriggerItems [r] triggers =
      [.missingFact s!"conflicting_trigger_{r.ruleId}"] := by
    simp [collectConflictingTriggerItems, hconfTrig]
  rw [hct]
  unfold evalRule
  cases evalUndercuttingList r.ruleId defeaters with
  | defeated exc =>
      simp [List.filterMap, detectPairwiseCollisions, Verdict.andAll, resolvedRuleVerdict,
        Verdict.and, Verdict.mkUndet, Verdict.mkSat, statusAnd]
  | uncertain _ _ =>
      cases r.openTextureGuard <;>
        simp [List.filterMap, groundedFixpoint, groundedIterate,
          findAcceptedRebuttingDefeater, detectPairwiseCollisions, Verdict.andAll,
          resolvedRuleVerdict, Verdict.and, Verdict.mkUndet, statusAnd]
  | noneActive =>
      cases r.openTextureGuard <;>
        simp [List.filterMap, groundedFixpoint, groundedIterate,
          findAcceptedRebuttingDefeater, detectPairwiseCollisions, Verdict.andAll,
          resolvedRuleVerdict, Verdict.and, Verdict.mkUndet, statusAnd]

/-- Tekduze-olmayan (non-monotonic) akil yurutme tanigi: yeni bir etkin kesici istisna
    eklemek, daha once `.viol` veren bir yukumluluk kuralini `.sat` durumuna cevirir. -/
theorem non_monotonicity_undercutting_flips_viol_to_sat (r : DefeasibleRule) (excCode : String)
    (hmod : r.modality = .obligatory) (hguard : r.openTextureGuard = none) :
    (evalComplianceWithDefeasibleRules [r] [(r.ruleId, .yes)] [] .no).status = .viol ∧
    (evalComplianceWithDefeasibleRules [r] [(r.ruleId, .yes)]
      [{ exceptionCode := excCode, targetRuleId := r.ruleId, active := .yes }] .no).status = .sat := by
  have hirr : defeatsByRebuttal r r = false := defeatsByRebuttal_irrefl r
  constructor
  · simp [evalComplianceWithDefeasibleRules, resolveRuleSet, lookupTriBool, lookupTriBoolAll,
      hasConflictingTriggerFor, collectConflictingTriggerItems,
      evalRule, evalUndercuttingList, findActiveUndercut, collectUnknownUndercuts,
      hguard, groundedFixpoint, groundedIterate, groundedStep,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, hirr, detectPairwiseCollisions,
      Verdict.andAll, resolvedRuleVerdict, evalSingleRuleCompliance, hmod, Verdict.mkViol]
  · simp [evalComplianceWithDefeasibleRules, resolveRuleSet, lookupTriBool, lookupTriBoolAll,
      hasConflictingTriggerFor, collectConflictingTriggerItems,
      evalRule, evalUndercuttingList, findActiveUndercut, detectPairwiseCollisions,
      Verdict.andAll, resolvedRuleVerdict, Verdict.mkSat]

/-- Tekil kural kumesinde kosul `.unknown` veya acik doku koruyucusu etkinse (ve etkin
    kesici istisna yoksa) toplam hukum `.undet` olarak korunur, asla `.viol` olmaz. -/
theorem single_rule_set_open_texture_is_undet (r : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (acted : TriBool)
    (hno : ∀ d ∈ defeaters, d.targetRuleId = r.ruleId → d.active ≠ .yes)
    (hopen : lookupTriBool triggers r.ruleId = .unknown ∨
             (lookupTriBool triggers r.ruleId = .yes ∧ r.openTextureGuard.isSome = true)) :
    (evalComplianceWithDefeasibleRules [r] triggers defeaters acted).status = .undet := by
  have hnone : findActiveUndercut r.ruleId defeaters = none :=
    (findActiveUndercut_eq_none_iff r.ruleId defeaters).mpr hno
  dsimp only [evalComplianceWithDefeasibleRules, resolveRuleSet, List.map]
  rcases hopen with hunk | ⟨hyes, hgsome⟩
  · rw [hunk]
    dsimp only [evalRule, evalUndercuttingList]
    rw [hnone]
    cases collectUnknownUndercuts r.ruleId defeaters <;>
      cases r.openTextureGuard <;>
      cases collectConflictingTriggerItems [r] triggers <;>
      simp [List.filterMap, groundedFixpoint, groundedIterate, findAcceptedRebuttingDefeater,
        detectPairwiseCollisions, Verdict.andAll, resolvedRuleVerdict,
        Verdict.and, Verdict.mkUndet, statusAnd]
  · cases hg : r.openTextureGuard with
    | none => simp [hg] at hgsome
    | some reason =>
        rw [hyes]
        dsimp only [evalRule, evalUndercuttingList]
        rw [hnone]
        cases collectUnknownUndercuts r.ruleId defeaters <;>
          cases collectConflictingTriggerItems [r] triggers <;>
          simp [hg, List.filterMap, groundedFixpoint, groundedIterate, findAcceptedRebuttingDefeater,
            detectPairwiseCollisions, Verdict.andAll, resolvedRuleVerdict,
            Verdict.and, Verdict.mkUndet, statusAnd]

/-- Kesin kabul edilen kural tarafindan yenilen belirsiz ara kural (`X -> U -> A`) teoremi:
    `X` (izin) kesin etkin olup belirsiz `U`'yu yendiginde (`defeatsByRebuttal rX rU = true`),
    `U`'nun `A` (yukumluluk) uzerindeki blokaji kalkar; `A` yeniden etkinlesir ve eylem
    yapilmadiginda (`.no`) `A` ihlali korunur, `U` sahte `.undet` uretmez. -/
theorem accepted_defeats_uncertain_intermediary_restores_downstream
    (rX rU rA : DefeasibleRule)
    (triggers : List (String × TriBool)) (defeaters : List UndercuttingDefeater)
    (h : UncertaintyItem) (t : List UncertaintyItem)
    (hxApp : evalRule rX (lookupTriBool triggers rX.ruleId) defeaters = .applicable)
    (huUndet : evalRule rU (lookupTriBool triggers rU.ruleId) defeaters = .undetermined h t)
    (haApp : evalRule rA (lookupTriBool triggers rA.ruleId) defeaters = .applicable)
    (hxPerm : rX.modality = .permitted)
    (haOblig : rA.modality = .obligatory)
    (hxu : defeatsByRebuttal rX rU = true)
    (hua : defeatsByRebuttal rU rA = true)
    (hxa : detectRuleCollision rX rA = none)
    (hnoConfTrig : collectConflictingTriggerItems [rX, rU, rA] triggers = []) :
    (evalComplianceWithDefeasibleRules [rX, rU, rA] triggers defeaters .no).status = .viol ∧
    rA.ruleId ∈ (evalComplianceWithDefeasibleRules [rX, rU, rA] triggers defeaters .no).violations := by
  have hincXA : normativelyIncompatible rX rA = false := by
    unfold detectRuleCollision at hxa
    cases hi : normativelyIncompatible rX rA with
    | false => rfl
    | true => simp [hi] at hxa
  have hincAX : normativelyIncompatible rA rX = false := by
    rw [normatively_incompatible_symm]; exact hincXA
  have hdefXA : defeatsByRebuttal rX rA = false := by simp [defeatsByRebuttal, rebuttingDefeat, hincXA]
  have hdefAX : defeatsByRebuttal rA rX = false := by simp [defeatsByRebuttal, rebuttingDefeat, hincAX]
  have hdefUX : defeatsByRebuttal rU rX = false := defeatsByRebuttal_asymm rX rU hxu
  have hdefXX : defeatsByRebuttal rX rX = false := defeatsByRebuttal_irrefl rX
  have hdefAA : defeatsByRebuttal rA rA = false := defeatsByRebuttal_irrefl rA
  have hneXA : (rX == rA) = false := by
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [hxPerm] at haOblig
    exact nomatch haOblig
  have hneAX : (rA == rX) = false := by
    apply beq_false_of_ne
    intro heq
    subst heq
    rw [hxPerm] at haOblig
    exact nomatch haOblig
  have hrebXU : ∃ rel reason, rebuttingDefeat rX rU = some rel ∧ rel.reason = some reason := by
    unfold defeatsByRebuttal at hxu
    cases hreb : rebuttingDefeat rX rU with
    | none => simp [hreb] at hxu
    | some rel =>
        have hreb' := hreb
        unfold rebuttingDefeat at hreb'
        cases hi : normativelyIncompatible rX rU with
        | false => simp [hi] at hreb'
        | true =>
            cases hp : defeatsPriority rX rU with
            | none => simp [hi, hp] at hreb'
            | some reason =>
                simp [hi, hp] at hreb'
                exact ⟨rel, reason, rfl, by rw [← hreb']⟩
  rcases hrebXU with ⟨rel, reason, hreb, hreas⟩
  have hcol : (resolveRuleSet [rX, rU, rA] triggers defeaters).collisions = [] := by
    simp [resolveRuleSet, hxApp, huUndet, haApp, groundedFixpoint, groundedIterate, groundedStep,
      isDefeatedByAccepted, findAcceptedRebuttingDefeater, hreb, hreas,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
      hxu, hua, hdefXA, hdefAX, hdefUX, hdefXX, hdefAA, hneXA,
      detectPairwiseCollisions, hxa]
  have hres : (resolveRuleSet [rX, rU, rA] triggers defeaters).resolved =
      [{ rule := rX, status := .active },
       { rule := rU, status := .defeatedByRebuttal rX.ruleId reason },
       { rule := rA, status := .active }] := by
    simp [resolveRuleSet, hxApp, huUndet, haApp, groundedFixpoint, groundedIterate, groundedStep,
      isDefeatedByAccepted, findAcceptedRebuttingDefeater, hreb, hreas,
      annotateUncertainBlockers, propagateUncertainBlockersIterate,
      propagateUncertainBlockersStep, collectDirectUncertainDefeaters,
      hxu, hua, hdefXA, hdefAX, hdefUX, hdefXX, hdefAA, hneXA]
  dsimp only [evalComplianceWithDefeasibleRules]
  rw [hcol, hres, hnoConfTrig]
  simp [Verdict.andAll, resolvedRuleVerdict, evalSingleRuleCompliance, hxPerm, haOblig,
    Verdict.and, Verdict.mkSat, Verdict.mkViol, statusAnd]

/-! ### 5. Derleme-zamani `example` regresyon ve pozitif ikiz kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC20): etkin kesici istisna ile yenilen yukumluluk kurali `.sat` verir. -/
example :
    let ctx : NormContext := ⟨"veri_sorumlusu", "veri_aktarimi", "2026-06-15"⟩
    let r : DefeasibleRule :=
      { ruleId := "SYN_OBLIG_01", ctx := ctx, modality := .obligatory, strength := .defeasible }
    let exc : UndercuttingDefeater :=
      { exceptionCode := "SYN_EXC_01", targetRuleId := "SYN_OBLIG_01", active := .yes }
    (evalComplianceWithDefeasibleRules [r] [("SYN_OBLIG_01", .yes)] [exc] .no).status = .sat := by
  decide

/-- Pozitif ikiz (NC21): ayni baglamda yenilmemis karsilastirilamaz iki kural `.conf` verir. -/
example :
    let ctx : NormContext := ⟨"veri_sorumlusu", "kayit_saklama", "2026-06-15"⟩
    let rOblig : DefeasibleRule :=
      { ruleId := "SYN_OBLIG_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    let rProhib : DefeasibleRule :=
      { ruleId := "SYN_PROHIB_B", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    (evalComplianceWithDefeasibleRules [rOblig, rProhib]
      [("SYN_OBLIG_A", .yes), ("SYN_PROHIB_B", .yes)] [] .yes).status = .conf := by
  decide

/-- Normlar hiyerarsisi ornegi: Kanun (80) yonetmeligi (50) yener ve catismayi giderir. -/
example :
    let ctx : NormContext := ⟨"idare", "bilgi_verme", "2026-06-15"⟩
    let statute : DefeasibleRule :=
      { ruleId := "SYN_KANUN", ctx := ctx, modality := .obligatory,
        strength := .strict, origin := { hierarchyRank := rankStatute } }
    let reg : DefeasibleRule :=
      { ruleId := "SYN_YONETMELIK", ctx := ctx, modality := .prohibited,
        strength := .defeasible, origin := { hierarchyRank := rankRegulation } }
    (evalComplianceWithDefeasibleRules [statute, reg]
      [("SYN_KANUN", .yes), ("SYN_YONETMELIK", .yes)] [] .yes).status = .sat := by
  decide

/-- Karsi-taraf yonlu kurumsal yetki catismasi ornegi: Kurulun veri sorumlusu uzerindeki
    `power` yetkisi ile veri sorumlusunun Kurula karsi `immunity` bagisikligi `.conf` uretir. -/
example :
    let rPow : DefeasibleRule :=
      { ruleId := "SYN_POW_KURUL",
        ctx := ⟨"kurul", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "veri_sorumlusu",
        modality := .permitted, hohfeld := some .power,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    let rImm : DefeasibleRule :=
      { ruleId := "SYN_IMM_SORUMLU",
        ctx := ⟨"veri_sorumlusu", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "kurul",
        modality := .permitted, hohfeld := some .immunity,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    (evalComplianceWithDefeasibleRules [rPow, rImm]
      [("SYN_POW_KURUL", .yes), ("SYN_IMM_SORUMLU", .yes)] [] .yes).status = .conf := by
  decide

/-- Ayni-taraf `power` ve `immunity` catismaz (farkli karsi tarafa yonelik bagdasik konumlar). -/
example :
    let rPow : DefeasibleRule :=
      { ruleId := "SYN_SAME_POW",
        ctx := ⟨"kurul", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "veri_sorumlusu",
        modality := .permitted, hohfeld := some .power,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    let rImm : DefeasibleRule :=
      { ruleId := "SYN_SAME_IMM",
        ctx := ⟨"kurul", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "veri_sorumlusu",
        modality := .permitted, hohfeld := some .immunity,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    (evalComplianceWithDefeasibleRules [rPow, rImm]
      [("SYN_SAME_POW", .yes), ("SYN_SAME_IMM", .yes)] [] .yes).status = .sat := by
  decide

/-- Ayni-taraf Hohfeldci karsitlik ornegi: `power` vs. `disability` `.conf` uretir. -/
example :
    let rPow : DefeasibleRule :=
      { ruleId := "SYN_POW_A",
        ctx := ⟨"kurul", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "veri_sorumlusu",
        modality := .permitted, hohfeld := some .power,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    let rDis : DefeasibleRule :=
      { ruleId := "SYN_DIS_A",
        ctx := ⟨"kurul", "denetim_yetkisi", "2026-06-15"⟩,
        counterparty := some "veri_sorumlusu",
        modality := .permitted, hohfeld := some .disability,
        origin := { hierarchyRank := rankStatute, effectiveDate := 20240101 } }
    (evalComplianceWithDefeasibleRules [rPow, rDis]
      [("SYN_POW_A", .yes), ("SYN_DIS_A", .yes)] [] .yes).status = .conf := by
  decide

/-- Acik izin istisnasi (`strength = .exception`, `permitted`) yasagi yener; eylem `.sat` olur. -/
example :
    let ctx : NormContext := ⟨"veri_sorumlusu", "ozel_veri_isleme", "2026-06-15"⟩
    let rProhib : DefeasibleRule :=
      { ruleId := "SYN_YASAK", ctx := ctx, modality := .prohibited,
        strength := .defeasible, origin := { hierarchyRank := rankStatute } }
    let rPermExc : DefeasibleRule :=
      { ruleId := "SYN_ACIK_IZIN", ctx := ctx, modality := .permitted,
        explicitPermission := true, strength := .exception,
        origin := { hierarchyRank := rankStatute } }
    (evalComplianceWithDefeasibleRules [rProhib, rPermExc]
      [("SYN_YASAK", .yes), ("SYN_ACIK_IZIN", .yes)] [] .yes).status = .sat := by
  decide

/-- Yeniden yururluk (reinstatement) ornegi: `A -> B -> C` zincirinde `A` ve `C` etkin kalir. -/
example :
    let ctx : NormContext := ⟨"kurum", "bildirim", "2026-06-15"⟩
    let rA : DefeasibleRule :=
      { ruleId := "SYN_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankConstitution } }
    let rB : DefeasibleRule :=
      { ruleId := "SYN_B", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute } }
    let rC : DefeasibleRule :=
      { ruleId := "SYN_C", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankRegulation } }
    let v := evalComplianceWithDefeasibleRules [rA, rB, rC]
      [("SYN_A", .yes), ("SYN_B", .yes), ("SYN_C", .yes)] [] .no
    v.status = .viol ∧ v.violations = ["SYN_A", "SYN_C"] := by
  decide

/-- 4'lu yenme dongusu ornegi: `A -> B -> C -> D -> A` asla `.sat` olmaz, `.conf` uretir. -/
example :
    let ctx : NormContext := ⟨"idare", "islem", "2026-06-15"⟩
    let rA : DefeasibleRule :=
      { ruleId := "SYN_CYC_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_B"] } }
    let rB : DefeasibleRule :=
      { ruleId := "SYN_CYC_B", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_C"] } }
    let rC : DefeasibleRule :=
      { ruleId := "SYN_CYC_C", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_D"] } }
    let rD : DefeasibleRule :=
      { ruleId := "SYN_CYC_D", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_A"] } }
    (evalComplianceWithDefeasibleRules [rA, rB, rC, rD]
      [("SYN_CYC_A", .yes), ("SYN_CYC_B", .yes), ("SYN_CYC_C", .yes), ("SYN_CYC_D", .yes)]
      [] .yes).status = .conf := by
  decide

/-- Belirsiz ustun kural ornegi: ustun acik izin kosulu `.unknown` iken alt yasak `.viol` degil `.undet` verir. -/
example :
    let ctx : NormContext := ⟨"veri_sorumlusu", "aktarim", "2026-06-15"⟩
    let rSupPerm : DefeasibleRule :=
      { ruleId := "SYN_SUP_PERM", ctx := ctx, modality := .permitted,
        explicitPermission := true, strength := .exception,
        origin := { hierarchyRank := rankStatute } }
    let rInfProhib : DefeasibleRule :=
      { ruleId := "SYN_INF_PROHIB", ctx := ctx, modality := .prohibited,
        strength := .defeasible, origin := { hierarchyRank := rankStatute } }
    (evalComplianceWithDefeasibleRules [rSupPerm, rInfProhib]
      [("SYN_SUP_PERM", .unknown), ("SYN_INF_PROHIB", .yes)] [] .yes).status = .undet := by
  decide

/-- Celisen yinelenen kosul ornegi: ayni kural icin `.yes` ve `.no` birlikte verilirse `.undet` doner. -/
example :
    let ctx : NormContext := ⟨"veri_sorumlusu", "bildirim", "2026-06-15"⟩
    let r : DefeasibleRule :=
      { ruleId := "SYN_DUP_TRIG", ctx := ctx, modality := .obligatory }
    (evalComplianceWithDefeasibleRules [r]
      [("SYN_DUP_TRIG", .yes), ("SYN_DUP_TRIG", .no)] [] .no).status = .undet := by
  decide

/-- Kesin kabul edilen kural tarafindan yenilen belirsiz ara kural (`X -> U -> A`) regresyonu:
    `U` tetikleyicisi `.yes`, `.no` veya `.unknown` olsa dahi `A` ihlali her uc halde de korunur. -/
example :
    let ctx : NormContext := ⟨"kurum", "bildirim", "2026-06-15"⟩
    let rX : DefeasibleRule :=
      { ruleId := "SYN_X", ctx := ctx, modality := .permitted,
        explicitPermission := true, strength := .exception,
        origin := { hierarchyRank := rankConstitution } }
    let rU : DefeasibleRule :=
      { ruleId := "SYN_U", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute } }
    let rA : DefeasibleRule :=
      { ruleId := "SYN_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankRegulation } }
    let run := fun (uTrig : TriBool) =>
      evalComplianceWithDefeasibleRules [rX, rU, rA]
        [("SYN_X", .yes), ("SYN_U", uTrig), ("SYN_A", .yes)] [] .no
    (run .yes).status = .viol ∧ (run .yes).violations = ["SYN_A"] ∧
    (run .no).status = .viol ∧ (run .no).violations = ["SYN_A"] ∧
    (run .unknown).status = .viol ∧ (run .unknown).violations = ["SYN_A"] ∧
    (run .unknown).uncertain = [] := by
  decide

/-- Kesin kabul edilen kural tarafindan yenilen belirsiz ara kural + 4'lu yenme dongusu
    (`X -> U -> A` ve `A -> B -> C -> D -> A`): `U` her uc tetikleyici degerinde (`.yes`, `.no`,
    `.unknown`) dongunun `.conf` sonucunu maskelemez. -/
example :
    let ctx : NormContext := ⟨"idare", "islem", "2026-06-15"⟩
    let rX : DefeasibleRule :=
      { ruleId := "SYN_X", ctx := ctx, modality := .permitted,
        explicitPermission := true, strength := .defeasible,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_U"] } }
    let rU : DefeasibleRule :=
      { ruleId := "SYN_U", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_A"] } }
    let rA : DefeasibleRule :=
      { ruleId := "SYN_CYC_A", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_B"] } }
    let rB : DefeasibleRule :=
      { ruleId := "SYN_CYC_B", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_C"] } }
    let rC : DefeasibleRule :=
      { ruleId := "SYN_CYC_C", ctx := ctx, modality := .obligatory,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_D"] } }
    let rD : DefeasibleRule :=
      { ruleId := "SYN_CYC_D", ctx := ctx, modality := .prohibited,
        origin := { hierarchyRank := rankStatute, overrides := ["SYN_CYC_A"] } }
    let run := fun (uTrig : TriBool) =>
      evalComplianceWithDefeasibleRules [rX, rU, rA, rB, rC, rD]
        [("SYN_X", .yes), ("SYN_U", uTrig),
         ("SYN_CYC_A", .yes), ("SYN_CYC_B", .yes),
         ("SYN_CYC_C", .yes), ("SYN_CYC_D", .yes)] [] .no
    (run .yes).status = .conf ∧
    (run .no).status = .conf ∧
    (run .unknown).status = .conf := by
  decide

end TrLaw.Reasoning.DefeasibleDeontic

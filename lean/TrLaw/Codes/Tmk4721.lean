/-
  TrLaw/Codes/Tmk4721.lean
  4721 sayili Turk Medeni Kanunu birlesik miras/tenkis cekirdeginin (`MirasTenkis4721.lean`)
  kesin rasyonel kesir (`Frac`) aritmetigi ve m. 495-501 / m. 506 ozet pay katmani.

  Not: Bu modul bagimsiz bir "ikinci miras motoru" degil, `TrLaw.Codes.MirasTenkis4721`
  tarafindan ice aktarilan temel kesir ve ozet katmanidir.
  Tum hesaplar Mathlib olmadan saf tam sayi kesir aritmetigiyle (`Nat` pay / payda)
  yapilir ve evrensel ozellik teoremleri ile somut sinir ornekleri sifir `sorry` ile kanitlanir.
-/

namespace TrLaw.Codes.Tmk4721

/-- Pozitif paydali kesin rasyonel pay (örn. 1/4, 3/8, 1/1). -/
structure Frac where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- Gecerli kesir kosulu: payda sifirdan buyuktur. -/
def Frac.valid (f : Frac) : Prop :=
  f.den > 0

/-- Pozitif payda kosulu altinda capraz carpim esitligi (`a == b`). -/
def Frac.eqv (a b : Frac) : Prop :=
  a.den > 0 ∧ b.den > 0 ∧ a.num * b.den = b.num * a.den

/-- `a <= b` (capraz carpim karsilastirmasi). -/
def Frac.le (a b : Frac) : Prop :=
  a.num * b.den ≤ b.num * a.den

def Frac.zero : Frac := ⟨0, 1⟩
def Frac.one  : Frac := ⟨1, 1⟩

def Frac.norm (f : Frac) : Frac :=
  if f.den == 0 then ⟨0, 1⟩
  else if f.num == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd f.num f.den
    ⟨f.num / g, f.den / g⟩

def Frac.add (a b : Frac) : Frac :=
  Frac.norm ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩

def Frac.mul (a b : Frac) : Frac :=
  Frac.norm ⟨a.num * b.num, a.den * b.den⟩

def Frac.sub (a b : Frac) : Frac :=
  if a.num * b.den ≥ b.num * a.den then
    Frac.norm ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
  else
    Frac.zero

instance : ToString Frac where
  toString f :=
    let n := f.norm
    s!"{n.num}/{n.den}"

/-- Ikinci zumrede anne veya baba tarafinin ayri ayri durumu (TMK m. 496 ve m. 506/2-3):
    - `alive`: Ebeveyn sagdir (yasal payi ve bunun 1/4'u oraninda sakli payi vardir).
    - `descendantsOnly`: Ebeveyn once olmus, yerini halefiyetle altsoyu (kardes/yegen) almistir
      (yasal payi vardir, ancak kardeslerin sakli payi 5650 sayili Kanunla kaldirildigindan sakli pay 0'dir).
    - `empty`: Ebeveyn once olmus ve o tarafta hic altsoy yoktur (TMK m. 496/3 uyarinca pay diger tarafa gecer). -/
inductive ParentSide where
  | alive
  | descendantsOnly
  | empty
  deriving DecidableEq, Repr

/-- Aktif mirasci zumresi (TMK m. 495-497).
    - `firstZumre childCount`: 1. zumre (altsoy), `childCount >= 1` kok sayisi.
    - `secondZumre mother father`: 2. zumre (anne ve baba taraflari ayri ayri).
    - `thirdZumre`: 3. zumre (buyuk ana ve buyuk babalar ile — es varken yalniz — cocuklari, TMK m. 497 & m. 499/3).
      Kok ve taraf ici halefiyet dagilimi bu modelde varsayilmaz, yalniz zumre toplami hesaplanir.
    - `noKin`: Kan hisimi mirasci yok (es tek basina veya Devlet).
    - `cousinsOnly`: 3. zumrede yalniz buyuk ana-babanin torunlari ve daha alt soyu (kuzenler).
      TMK m. 497 uyarinca es yoksa mirasci olurlar; es varsa miras tamamen ese kalir (m. 499/3). -/
inductive KinGroup where
  | firstZumre  (childCount : Nat)
  | secondZumre (mother : ParentSide) (father : ParentSide)
  | thirdZumre
  | noKin
  | cousinsOnly
  deriving DecidableEq, Repr

/-- Ikinci zumrede iki taraf da bossa kan hisimi yoktur. -/
def KinGroup.isEffectivelyEmpty : KinGroup → Bool
  | .noKin                    => true
  | .secondZumre .empty .empty => true
  | _                         => false

/-- Yasal ve sakli pay ozet sonucu (sade kesirler). -/
structure InheritanceShares where
  spouseLegal         : Frac
  kinGroupTotalLegal  : Frac
  perKinHeadLegal     : Frac
  stateLegal          : Frac
  spouseReserved      : Frac
  kinGroupTotalRes    : Frac
  perKinHeadReserved  : Frac
  motherSideLegal     : Frac
  motherSideReserved  : Frac
  fatherSideLegal     : Frac
  fatherSideReserved  : Frac
  totalReserved       : Frac
  disposablePortion   : Frac
  invalidInput        : Bool := false -- `firstZumre 0`: altsoy yoksa uygun zumre secilmelidir
  deriving DecidableEq, Repr

/-- TMK m. 499: Sag kalan esin yasal miras payi.
    1. Altsoy ile: 1/4
    2. Ana-baba zumresi ile (en az bir taraf doluysa): 1/2
    3. Buyuk ana-baba ve cocuklari ile (kuzenler dahil degil): 3/4
    4. Yalniz basina (veya 2. zumrede iki taraf da bossa): 1/1 -/
def spouseLegalShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  if !hasSpouse then Frac.zero
  else
    match kin with
    | .firstZumre _              => ⟨1, 4⟩
    | .secondZumre .empty .empty => ⟨1, 1⟩
    | .secondZumre _ _           => ⟨1, 2⟩
    | .thirdZumre                => ⟨3, 4⟩
    | .noKin                     => ⟨1, 1⟩
    | .cousinsOnly               => ⟨1, 1⟩

/-- Kan hisimi zumresinin toplam yasal payi (TMK m. 495-497). -/
def kinGroupTotalShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  match kin with
  | .noKin                     => Frac.zero
  | .secondZumre .empty .empty => Frac.zero
  | .firstZumre _              => if hasSpouse then ⟨3, 4⟩ else ⟨1, 1⟩
  | .secondZumre _ _           => if hasSpouse then ⟨1, 2⟩ else ⟨1, 1⟩
  | .thirdZumre                => if hasSpouse then ⟨1, 4⟩ else ⟨1, 1⟩
  | .cousinsOnly               => if hasSpouse then Frac.zero else ⟨1, 1⟩

/-- TMK m. 501: Mirasci birakmaksizin olen kimsenin mirasi Devlete gecer. -/
def stateLegalShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  if !hasSpouse && kin.isEffectivelyEmpty then ⟨1, 1⟩ else Frac.zero

/-- TMK m. 506/1-4: Sag kalan esin sakli payi.
    Altsoy (1. zumre) veya aktif ana-baba zumresiyle (2. zumre) birlikteyse yasal payinin TAMAMI (1/1);
    diger hallerde (3. zumre ile veya tek basina) yasal payinin 3/4'u. -/
def spouseReservedShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  let legal := spouseLegalShare hasSpouse kin
  if !hasSpouse then Frac.zero
  else
    match kin with
    | .firstZumre _              => legal
    | .secondZumre .empty .empty => Frac.mul legal ⟨3, 4⟩
    | .secondZumre _ _           => legal
    | .thirdZumre                => Frac.mul legal ⟨3, 4⟩
    | .noKin                     => Frac.mul legal ⟨3, 4⟩
    | .cousinsOnly               => Frac.mul legal ⟨3, 4⟩

/-- Ikinci zumrede (anne tarafi, baba tarafi) yasal paylari (TMK m. 496). -/
def secondZumreSideLegals (hasSpouse : Bool) (mother father : ParentSide) : Frac × Frac :=
  let kinL := kinGroupTotalShare hasSpouse (.secondZumre mother father)
  match mother, father with
  | .empty, .empty => (Frac.zero, Frac.zero)
  | .empty, _      => (Frac.zero, kinL)
  | _, .empty      => (kinL, Frac.zero)
  | _, _           => (Frac.mul kinL ⟨1, 2⟩, Frac.mul kinL ⟨1, 2⟩)

/-- Ikinci zumrede bir tarafin sakli payi: yalniz ebeveynin kendisi sagsa yasal payinin 1/4'u,
    altsoy/kardes halefiyetinde 0 (5650 sayili Kanun ile m. 506/3 mulga). -/
def parentSideReserved (side : ParentSide) (sideLegal : Frac) : Frac :=
  match side with
  | .alive => Frac.mul sideLegal ⟨1, 4⟩
  | _      => Frac.zero

/-- TMK m. 506/1-2 ve m. 506/3 (mulga): Kan hisimi zumresinin toplam sakli payi. -/
def kinGroupTotalReserved (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  let kinLegal := kinGroupTotalShare hasSpouse kin
  match kin with
  | .firstZumre _ => Frac.mul kinLegal ⟨1, 2⟩
  | .secondZumre m f =>
    let (mL, fL) := secondZumreSideLegals hasSpouse m f
    Frac.add (parentSideReserved m mL) (parentSideReserved f fL)
  | .thirdZumre => Frac.zero
  | .noKin      => Frac.zero
  | .cousinsOnly => Frac.zero

/-- Toplam sakli pay orani (es + kan hisimi). -/
def totalReservedShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  Frac.add (spouseReservedShare hasSpouse kin) (kinGroupTotalReserved hasSpouse kin)

/-- Tasarruf nisabi (1 - toplam sakli pay). -/
def disposableShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  Frac.sub Frac.one (totalReservedShare hasSpouse kin)

/-- Tam yasal pay, sakli pay ve tasarruf nisabi hesabi.
    Not: 3. zumrede kok basina sabit 1/4 bolunmesi yapilmaz (`perKinHeadLegal = 0/1`);
    kok ve taraf ici halefiyet dagilimi TMK m. 497/3-5 uyarinca ayrica belirlenir. -/
def computeInheritance (hasSpouse : Bool) (kin : KinGroup) : InheritanceShares :=
  if kin == .firstZumre 0 then
    { spouseLegal := Frac.zero, kinGroupTotalLegal := Frac.zero, perKinHeadLegal := Frac.zero
    , stateLegal := Frac.zero, spouseReserved := Frac.zero, kinGroupTotalRes := Frac.zero
    , perKinHeadReserved := Frac.zero, motherSideLegal := Frac.zero, motherSideReserved := Frac.zero
    , fatherSideLegal := Frac.zero, fatherSideReserved := Frac.zero, totalReserved := Frac.zero
    , disposablePortion := Frac.zero, invalidInput := true }
  else
  let spL  := spouseLegalShare hasSpouse kin
  let kinL := kinGroupTotalShare hasSpouse kin
  let stL  := stateLegalShare hasSpouse kin
  let spR  := spouseReservedShare hasSpouse kin
  let kinR := kinGroupTotalReserved hasSpouse kin
  let (mL, fL, mR, fR) := match kin with
    | .secondZumre m f =>
      let (ml, fl) := secondZumreSideLegals hasSpouse m f
      (ml, fl, parentSideReserved m ml, parentSideReserved f fl)
    | _ => (Frac.zero, Frac.zero, Frac.zero, Frac.zero)
  let (perL, perR) := match kin with
    | .firstZumre n =>
      let heads := if n == 0 then 1 else n
      (Frac.norm ⟨kinL.num, kinL.den * heads⟩, Frac.norm ⟨kinR.num, kinR.den * heads⟩)
    | _ => (Frac.zero, Frac.zero)
  let totR := totalReservedShare hasSpouse kin
  let disp := disposableShare hasSpouse kin
  { spouseLegal := spL
  , kinGroupTotalLegal := kinL
  , perKinHeadLegal := perL
  , stateLegal := stL
  , spouseReserved := spR
  , kinGroupTotalRes := kinR
  , perKinHeadReserved := perR
  , motherSideLegal := mL
  , motherSideReserved := mR
  , fatherSideLegal := fL
  , fatherSideReserved := fR
  , totalReserved := totR
  , disposablePortion := disp }

/-! ### Evrensel Miras ve Sakli Pay Teoremleri (Sifir `sorry`) -/

/-- TMK m. 495-501 pay koruma teoremi: Herhangi bir es durumu ve herhangi bir zumre
    (her `childCount` ve her anne/baba tarafi bileşimi) icin es + kan hisimi + Devlet
    yasal paylarinin toplami daima tam 1'dir (`⟨1, 1⟩`). -/
theorem legal_shares_sum_to_one (hasSpouse : Bool) (kin : KinGroup) :
    Frac.add (Frac.add (spouseLegalShare hasSpouse kin) (kinGroupTotalShare hasSpouse kin))
             (stateLegalShare hasSpouse kin) = Frac.one := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ => dsimp [spouseLegalShare, kinGroupTotalShare, stateLegalShare, KinGroup.isEffectivelyEmpty]; decide
  | secondZumre m f =>
    cases m <;> cases f <;>
      (dsimp [spouseLegalShare, kinGroupTotalShare, stateLegalShare, KinGroup.isEffectivelyEmpty]; decide)
  | thirdZumre => dsimp [spouseLegalShare, kinGroupTotalShare, stateLegalShare, KinGroup.isEffectivelyEmpty]; decide
  | noKin => dsimp [spouseLegalShare, kinGroupTotalShare, stateLegalShare, KinGroup.isEffectivelyEmpty]; decide
  | cousinsOnly => dsimp [spouseLegalShare, kinGroupTotalShare, stateLegalShare, KinGroup.isEffectivelyEmpty]; decide

/-- TMK m. 506/4: Sag kalan es altsoy veya en az bir tarafi dolu ana-baba zumresiyle
    birlikte mirasci oldugunda sakli payi yasal miras payinin tamamidir. -/
theorem spouse_reserved_full_with_first_or_second (n : Nat) (m f : ParentSide)
    (hNonEmpty : !(m == .empty && f == .empty)) :
    spouseReservedShare true (.firstZumre n) = spouseLegalShare true (.firstZumre n) ∧
    spouseReservedShare true (.secondZumre m f) = spouseLegalShare true (.secondZumre m f) := by
  cases m <;> cases f <;> first | exact ⟨rfl, rfl⟩ | simp at hNonEmpty

/-- TMK m. 506/4 (diger haller): Sag kalan es 3. zumreyle birlikteyken sakli payi
    9/16, tek basina mirasciyken 3/4'tur. -/
theorem spouse_reserved_other_cases :
    spouseReservedShare true .thirdZumre = ⟨9, 16⟩ ∧
    spouseReservedShare true .noKin = ⟨3, 4⟩ := by
  decide

/-- TMK m. 506/3 (mulga): 3. zumre hisimlarinin (buyuk ana-baba) sakli payi her durumda 0'dir. -/
theorem third_zumre_no_reserved_share (hasSpouse : Bool) :
    kinGroupTotalReserved hasSpouse .thirdZumre = Frac.zero := by
  cases hasSpouse <;> rfl

/-- TMK m. 501: Devlet yalniz es ve aktif kan hisimi bulunmadiginda 1/1 pay alir; aksi halde 0. -/
theorem state_inherits_iff_no_heirs (hasSpouse : Bool) (kin : KinGroup) :
    stateLegalShare hasSpouse kin = Frac.one ↔ (hasSpouse = false ∧ kin.isEffectivelyEmpty = true) := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ => simp [stateLegalShare, KinGroup.isEffectivelyEmpty, Frac.one, Frac.zero]
  | secondZumre m f => cases m <;> cases f <;> simp [stateLegalShare, KinGroup.isEffectivelyEmpty, Frac.one, Frac.zero]
  | thirdZumre => simp [stateLegalShare, KinGroup.isEffectivelyEmpty, Frac.one, Frac.zero]
  | noKin => simp [stateLegalShare, KinGroup.isEffectivelyEmpty, Frac.one, Frac.zero]
  | cousinsOnly => simp [stateLegalShare, KinGroup.isEffectivelyEmpty, Frac.one, Frac.zero]

/-- Sakli pay sinir teoremi: Tum olasi es ve zumre kombinasyonlarinda (karma 2. zumre dahil)
    toplam sakli pay 1'i asmaz ve toplam sakli pay ile tasarruf nisabinin toplami tam 1'dir. -/
theorem reserved_plus_disposable_eq_one (hasSpouse : Bool) (kin : KinGroup) :
    Frac.le (totalReservedShare hasSpouse kin) Frac.one ∧
    Frac.add (totalReservedShare hasSpouse kin) (disposableShare hasSpouse kin) = Frac.one := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ =>
    dsimp [totalReservedShare, disposableShare, spouseReservedShare, spouseLegalShare,
           kinGroupTotalReserved, kinGroupTotalShare, Frac.le, Frac.one]; decide
  | secondZumre m f =>
    cases m <;> cases f <;>
      (dsimp [totalReservedShare, disposableShare, spouseReservedShare, spouseLegalShare,
              kinGroupTotalReserved, kinGroupTotalShare, secondZumreSideLegals, parentSideReserved,
              Frac.le, Frac.one]; decide)
  | thirdZumre =>
    dsimp [totalReservedShare, disposableShare, spouseReservedShare, spouseLegalShare,
           kinGroupTotalReserved, kinGroupTotalShare, Frac.le, Frac.one]; decide
  | noKin =>
    dsimp [totalReservedShare, disposableShare, spouseReservedShare, spouseLegalShare,
           kinGroupTotalReserved, kinGroupTotalShare, Frac.le, Frac.one]; decide
  | cousinsOnly =>
    dsimp [totalReservedShare, disposableShare, spouseReservedShare, spouseLegalShare,
           kinGroupTotalReserved, kinGroupTotalShare, Frac.le, Frac.one]; decide

/-- Somut TMK miras ve sakli pay sinir ornekleri (karma 2. zumre ve tek taraf 2. zumre dahil):
    1. Es + 2 cocuk: es 1/4 (sakli 1/4), cocuk basi 3/8 (sakli 3/16), toplam sakli 5/8, tasarruf 3/8.
    2. Es + anne sag + baba once olmus altsoyu (kardes) var: es 1/2 (sakli 1/2), anne 1/4 (sakli 1/16),
       baba tarafi 1/4 (sakli 0), toplam sakli 9/16, tasarruf 7/16.
    3. Es + yalniz anne sag (baba tarafi bos, TMK m. 496/3): anne 1/2 (sakli 1/8), toplam sakli 5/8, tasarruf 3/8.
    4. Es + 2. zumre yalniz kardesler: es 1/2 (sakli 1/2), kardes sakli 0, tasarruf 1/2.
    5. Es + 3. zumre (buyuk ana-baba/cocuklari): es 3/4 (sakli 9/16), 3. zumre 1/4 (sakli 0), tasarruf 7/16.
    6. Yalniz es (veya es + yalniz kuzen, TMK m. 499/3): es 1/1 (sakli 3/4), tasarruf 1/4. -/
theorem tmk_verified_examples :
    (computeInheritance true (.firstZumre 2)).spouseLegal = ⟨1, 4⟩ ∧
    (computeInheritance true (.firstZumre 2)).perKinHeadLegal = ⟨3, 8⟩ ∧
    (computeInheritance true (.firstZumre 2)).perKinHeadReserved = ⟨3, 16⟩ ∧
    (computeInheritance true (.firstZumre 2)).totalReserved = ⟨5, 8⟩ ∧
    (computeInheritance true (.firstZumre 2)).disposablePortion = ⟨3, 8⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).motherSideLegal = ⟨1, 4⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).motherSideReserved = ⟨1, 16⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).fatherSideLegal = ⟨1, 4⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).fatherSideReserved = ⟨0, 1⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).totalReserved = ⟨9, 16⟩ ∧
    (computeInheritance true (.secondZumre .alive .descendantsOnly)).disposablePortion = ⟨7, 16⟩ ∧
    (computeInheritance true (.secondZumre .alive .empty)).motherSideLegal = ⟨1, 2⟩ ∧
    (computeInheritance true (.secondZumre .alive .empty)).motherSideReserved = ⟨1, 8⟩ ∧
    (computeInheritance true (.secondZumre .alive .empty)).disposablePortion = ⟨3, 8⟩ ∧
    (computeInheritance true (.secondZumre .descendantsOnly .descendantsOnly)).totalReserved = ⟨1, 2⟩ ∧
    (computeInheritance true .thirdZumre).perKinHeadLegal = ⟨0, 1⟩ ∧
    (computeInheritance true .thirdZumre).disposablePortion = ⟨7, 16⟩ ∧
    (computeInheritance true .noKin).disposablePortion = ⟨1, 4⟩ := by
  decide

/-- Yalniz kuzen: es yoksa miras kuzenlere (Devlete degil), es varsa tamami ese.
    `firstZumre 0` gecersiz girdidir. -/
theorem tmk_cousins_only_and_empty_first_zumre :
    (computeInheritance false .cousinsOnly).kinGroupTotalLegal = ⟨1, 1⟩ ∧
    (computeInheritance false .cousinsOnly).stateLegal = ⟨0, 1⟩ ∧
    (computeInheritance true .cousinsOnly).spouseLegal = ⟨1, 1⟩ ∧
    (computeInheritance true .cousinsOnly).kinGroupTotalLegal = ⟨0, 1⟩ ∧
    (computeInheritance true (.firstZumre 0)).invalidInput = true := by
  decide

/-! ### 5650 Sayili Kanun (10.05.2007) Oncesi/Sonrasi Sakli Pay Reformu ve Aile-Ozgu Denetim -/

/-- TMK m. 506 iki donemli sakli pay rejimi:
    - `preLaw5650`: 01.01.2002 - 09.05.2007 (TMK ilk metni: m. 506/3 kardes sakli payi = yasal payin 1/8'i).
    - `postLaw5650`: 10.05.2007+ (5650 s.K. m. 2, RG 10.05.2007/26518: m. 506/3 mulga, kardes sakli payi = 0). -/
inductive Tmk506Version where
  | preLaw5650
  | postLaw5650
  deriving DecidableEq, Repr

/-- Ikinci zumrede anne/baba tarafinin 5650 oncesi/sonrasi ayrimli durumu:
    5650 oncesi TMK m. 506/3 yalniz dogrudan kardeslere (`directSiblingsOnly`) 1/8 sakli pay
    taniyor, daha alt derecedeki yegenlere (`moreRemoteDescendantsOnly`) sakli pay tanimiyordu.
    Kapsam siniri: Bu tip her ebeveyn kolunda turdes (homojen) mirascilik varsayar; ayni
    ebeveyn kolunda sag kardeslerle once olmus baska bir kardesin cocuklarinin (karma
    kardes + yegen) birlikte mirasciligini ayri alt-kok olarak temsil etmez. -/
inductive ReformParentSide where
  | alive
  | directSiblingsOnly
  | moreRemoteDescendantsOnly
  | empty
  deriving DecidableEq, Repr

def ReformParentSide.toCurrentSide : ReformParentSide → ParentSide
  | .alive                     => .alive
  | .directSiblingsOnly        => .descendantsOnly
  | .moreRemoteDescendantsOnly => .descendantsOnly
  | .empty                     => .empty

/-- 5650 reform karsilastirmasi icin aile/zumre yapisi. -/
inductive ReformKinGroup where
  | firstZumre  (childCount : Nat)
  | secondZumre (mother : ReformParentSide) (father : ReformParentSide)
  | thirdZumre
  | noKin
  deriving DecidableEq, Repr

def ReformKinGroup.toCurrentKin : ReformKinGroup → KinGroup
  | .firstZumre n    => .firstZumre n
  | .secondZumre m f => .secondZumre m.toCurrentSide f.toCurrentSide
  | .thirdZumre      => .thirdZumre
  | .noKin           => .noKin

def isTmkLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

def tmkDaysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11              => 30
  | 2                           => if isTmkLeapYear y then 29 else 28
  | _                           => 0

def isValidTmkCalendarDate (y m d : Nat) : Bool :=
  1900 ≤ y && y ≤ 2200 && 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ tmkDaysInMonth y m

/-- TMK m. 575 ve 4722 s.K. m. 17 uyarinca uygulanacak m. 506 surumu olum tarihine gore belirlenir.
    Gecerli takvim araligi `1900 <= year <= 2200` ile sinirlidir; bu aralik disindaki veya
    gecersiz takvim tarihleri ile 4721 s.K. yururlugu (01.01.2002) oncesi tarihler `none` doner. -/
def tmk506VersionAtDeathDate? (year month day : Nat) : Option Tmk506Version :=
  if !isValidTmkCalendarDate year month day then
    none
  else
    let key := year * 10000 + month * 100 + day
    if key < 20020101 then
      none
    else if key < 20070510 then
      some .preLaw5650
    else
      some .postLaw5650

def reformParentSideReserved (ver : Tmk506Version) (side : ReformParentSide) (sideLegal : Frac) : Frac :=
  match side with
  | .alive => Frac.mul sideLegal ⟨1, 4⟩
  | .directSiblingsOnly =>
    match ver with
    | .preLaw5650  => Frac.mul sideLegal ⟨1, 8⟩
    | .postLaw5650 => Frac.zero
  | .moreRemoteDescendantsOnly => Frac.zero
  | .empty => Frac.zero

def reformKinGroupTotalReserved (ver : Tmk506Version) (hasSpouse : Bool) (kin : ReformKinGroup) : Frac :=
  match kin with
  | .firstZumre n => Frac.mul (kinGroupTotalShare hasSpouse (.firstZumre n)) ⟨1, 2⟩
  | .secondZumre m f =>
    let (mL, fL) := secondZumreSideLegals hasSpouse m.toCurrentSide f.toCurrentSide
    Frac.add (reformParentSideReserved ver m mL) (reformParentSideReserved ver f fL)
  | .thirdZumre => Frac.zero
  | .noKin      => Frac.zero

def reformTotalReservedShare (ver : Tmk506Version) (hasSpouse : Bool) (kin : ReformKinGroup) : Frac :=
  Frac.add (spouseReservedShare hasSpouse kin.toCurrentKin) (reformKinGroupTotalReserved ver hasSpouse kin)

def reformDisposableShare (ver : Tmk506Version) (hasSpouse : Bool) (kin : ReformKinGroup) : Frac :=
  Frac.sub Frac.one (reformTotalReservedShare ver hasSpouse kin)

def famSpouseDirectSiblings : ReformKinGroup :=
  .secondZumre .directSiblingsOnly .directSiblingsOnly

def famSpouseMotherAndDirectSiblings : ReformKinGroup :=
  .secondZumre .alive .directSiblingsOnly

/-- Kasitli mutasyon modeli: `famSpouseDirectSiblings` (gercek 5650 oncesi 7/16) ile
    `famSpouseMotherAndDirectSiblings` (gercek 5650 oncesi 13/32) ailelerinin reform oncesi
    tasarruf nisaplarini yer degistirir. -/
def buggySwappedPre5650Disposable (hasSpouse : Bool) (kin : ReformKinGroup) : Frac :=
  if hasSpouse && kin == famSpouseDirectSiblings then
    reformDisposableShare .preLaw5650 true famSpouseMotherAndDirectSiblings
  else if hasSpouse && kin == famSpouseMotherAndDirectSiblings then
    reformDisposableShare .preLaw5650 true famSpouseDirectSiblings
  else
    reformDisposableShare .preLaw5650 hasSpouse kin

/-- Evrensel uyum teoremi: 5650 sonrasi (`postLaw5650`) reform modeli, tum es ve zumre
    birlesimlerinde mevcut `disposableShare` fonksiyonuyla birebir ozdestir. -/
theorem reform_post5650_matches_current_tmk (hasSpouse : Bool) (kin : ReformKinGroup) :
    reformDisposableShare .postLaw5650 hasSpouse kin = disposableShare hasSpouse kin.toCurrentKin := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ => rfl
  | secondZumre m f => cases m <;> cases f <;> rfl
  | thirdZumre => rfl
  | noKin => rfl

/-- Evrensel 5650 reformu sakli pay/tasarruf nisabi korunumu ve azalmama teoremi:
    `ReformKinGroup` kapsamindaki tum es ve aile yapilarinda (her `childCount` ve her
    turdes `ReformParentSide` kol birlesimi dahil; ayni kolda karma kardes+yegen haric)
    5650 sayili Kanun sonrasi tasarruf nisabi, 5650 oncesi tasarruf nisabindan hicbir zaman
    dusuk olamaz ve her iki donemde de toplam sakli pay + tasarruf nisabi tam 1'dir. -/
theorem law5650_disposable_monotone (hasSpouse : Bool) (kin : ReformKinGroup) :
    Frac.le (reformDisposableShare .preLaw5650 hasSpouse kin)
            (reformDisposableShare .postLaw5650 hasSpouse kin) ∧
    Frac.add (reformTotalReservedShare .preLaw5650 hasSpouse kin)
             (reformDisposableShare .preLaw5650 hasSpouse kin) = Frac.one ∧
    Frac.add (reformTotalReservedShare .postLaw5650 hasSpouse kin)
             (reformDisposableShare .postLaw5650 hasSpouse kin) = Frac.one := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ =>
    dsimp [reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide
  | secondZumre m f =>
    cases m <;> cases f <;>
      (dsimp [reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
              ReformKinGroup.toCurrentKin, ReformParentSide.toCurrentSide,
              spouseReservedShare, spouseLegalShare, kinGroupTotalShare,
              secondZumreSideLegals, reformParentSideReserved, Frac.le, Frac.one]; decide)
  | thirdZumre =>
    dsimp [reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide
  | noKin =>
    dsimp [reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide

/-- Evrensel degismezlik teoremi: Dogrudan kardes (`directSiblingsOnly`) icermeyen tum aile
    yapilarinda (altsoy, sag ebeveyn, yalniz yegenler, 3. zumre, kan hisimi yok) 5650 reformu
    tasarruf nisabini degistirmez. -/
theorem law5650_non_sibling_families_invariant (hasSpouse : Bool) (kin : ReformKinGroup)
    (hNoDirectSib : match kin with
      | .secondZumre m f => m ≠ .directSiblingsOnly ∧ f ≠ .directSiblingsOnly
      | _ => True) :
    reformDisposableShare .preLaw5650 hasSpouse kin =
      reformDisposableShare .postLaw5650 hasSpouse kin := by
  cases hasSpouse <;> cases kin with
  | firstZumre _ => rfl
  | secondZumre m f =>
    cases m <;> cases f <;> simp at hNoDirectSib <;> rfl
  | thirdZumre => rfl
  | noKin => rfl

/-- Yedi aile yapisi icin 5650 oncesi ve sonrasi kesin tasarruf nisabi degerleri:
    1. Es + cocuklar: 3/8 -> 3/8
    2. Es yok + cocuklar: 1/2 -> 1/2
    3. Es + yalniz kardesler (iki taraf): 7/16 -> 1/2 (+1/16)
    4. Es yok + yalniz kardesler (iki taraf): 7/8 -> 1/1 (+1/8)
    5. Es + sag anne + baba tarafi kardes: 13/32 -> 7/16 (+1/32)
    6. Es yok + sag anne + baba tarafi kardes: 13/16 -> 7/8 (+1/16)
    7. Es + yalniz yegenler (m. 506/3 disi): 1/2 -> 1/2 -/
theorem law5650_exact_family_disposable_shares :
    reformDisposableShare .preLaw5650 true (.firstZumre 2) = ⟨3, 8⟩ ∧
    reformDisposableShare .postLaw5650 true (.firstZumre 2) = ⟨3, 8⟩ ∧
    reformDisposableShare .preLaw5650 false (.firstZumre 2) = ⟨1, 2⟩ ∧
    reformDisposableShare .postLaw5650 false (.firstZumre 2) = ⟨1, 2⟩ ∧
    reformDisposableShare .preLaw5650 true famSpouseDirectSiblings = ⟨7, 16⟩ ∧
    reformDisposableShare .postLaw5650 true famSpouseDirectSiblings = ⟨1, 2⟩ ∧
    reformDisposableShare .preLaw5650 false famSpouseDirectSiblings = ⟨7, 8⟩ ∧
    reformDisposableShare .postLaw5650 false famSpouseDirectSiblings = ⟨1, 1⟩ ∧
    reformDisposableShare .preLaw5650 true famSpouseMotherAndDirectSiblings = ⟨13, 32⟩ ∧
    reformDisposableShare .postLaw5650 true famSpouseMotherAndDirectSiblings = ⟨7, 16⟩ ∧
    reformDisposableShare .preLaw5650 false famSpouseMotherAndDirectSiblings = ⟨13, 16⟩ ∧
    reformDisposableShare .postLaw5650 false famSpouseMotherAndDirectSiblings = ⟨7, 8⟩ ∧
    reformDisposableShare .preLaw5650 true (.secondZumre .moreRemoteDescendantsOnly .moreRemoteDescendantsOnly) = ⟨1, 2⟩ ∧
    reformDisposableShare .postLaw5650 true (.secondZumre .moreRemoteDescendantsOnly .moreRemoteDescendantsOnly) = ⟨1, 2⟩ := by
  decide

/-- Olum tarihi sinir teoremi (TMK m. 575 & 5650 s.K. RG 10.05.2007):
    09.05.2007 olumunde 5650 oncesi (7/16), 10.05.2007 olumunde 5650 sonrasi (1/2) uygulanir;
    4721 oncesi (31.12.2001) ve gecersiz tarih (29.02.2007) kapali olarak `none` doner. -/
theorem law5650_death_date_boundary_2007_05_09_vs_10 :
    tmk506VersionAtDeathDate? 2007 5 9 = some .preLaw5650 ∧
    tmk506VersionAtDeathDate? 2007 5 10 = some .postLaw5650 ∧
    tmk506VersionAtDeathDate? 2001 12 31 = none ∧
    tmk506VersionAtDeathDate? 2007 2 29 = none ∧
    (tmk506VersionAtDeathDate? 2007 5 9).map (fun v => reformDisposableShare v true famSpouseDirectSiblings) = some ⟨7, 16⟩ ∧
    (tmk506VersionAtDeathDate? 2007 5 10).map (fun v => reformDisposableShare v true famSpouseDirectSiblings) = some ⟨1, 2⟩ := by
  decide

/-- Aile-ozgu kesin pay kontrolunun gerekliligi (mutasyon ayristirma teoremi):
    Iki aile yapisinin (`famSpouseDirectSiblings` ve `famSpouseMotherAndDirectSiblings`)
    5650 oncesi tasarruf nisaplarini yer degistiren `buggySwappedPre5650Disposable` modeli,
    TUM aile yapilarinda genel `pre <= post` azalmama ozelligini saglamaya devam eder;
    ancak aile-ozgu kesin pay kontrolu her iki ailedeki hatayi (13/32 != 7/16 ve 7/16 != 13/32) yakalar. -/
theorem law5650_swapped_family_passes_monotonicity_but_fails_exact_check :
    (∀ hasSpouse kin,
      Frac.le (buggySwappedPre5650Disposable hasSpouse kin)
              (reformDisposableShare .postLaw5650 hasSpouse kin)) ∧
    buggySwappedPre5650Disposable true famSpouseDirectSiblings ≠
      reformDisposableShare .preLaw5650 true famSpouseDirectSiblings ∧
    buggySwappedPre5650Disposable true famSpouseMotherAndDirectSiblings ≠
      reformDisposableShare .preLaw5650 true famSpouseMotherAndDirectSiblings := by
  refine ⟨?_, by decide, by decide⟩
  intro hasSpouse kin
  cases hasSpouse <;> cases kin with
  | firstZumre _ =>
    dsimp [buggySwappedPre5650Disposable, famSpouseDirectSiblings, famSpouseMotherAndDirectSiblings,
           reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide
  | secondZumre m f =>
    cases m <;> cases f <;>
      (dsimp [buggySwappedPre5650Disposable, famSpouseDirectSiblings, famSpouseMotherAndDirectSiblings,
              reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
              ReformKinGroup.toCurrentKin, ReformParentSide.toCurrentSide,
              spouseReservedShare, spouseLegalShare, kinGroupTotalShare,
              secondZumreSideLegals, reformParentSideReserved, Frac.le, Frac.one]; decide)
  | thirdZumre =>
    dsimp [buggySwappedPre5650Disposable, famSpouseDirectSiblings, famSpouseMotherAndDirectSiblings,
           reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide
  | noKin =>
    dsimp [buggySwappedPre5650Disposable, famSpouseDirectSiblings, famSpouseMotherAndDirectSiblings,
           reformDisposableShare, reformTotalReservedShare, reformKinGroupTotalReserved,
           ReformKinGroup.toCurrentKin, spouseReservedShare, spouseLegalShare,
           kinGroupTotalShare, Frac.le, Frac.one]; decide

end TrLaw.Codes.Tmk4721

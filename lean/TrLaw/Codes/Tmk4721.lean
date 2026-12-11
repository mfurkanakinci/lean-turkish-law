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
    - `noKin`: Kan hisimi mirasci yok (es tek basina veya Devlet). -/
inductive KinGroup where
  | firstZumre  (childCount : Nat)
  | secondZumre (mother : ParentSide) (father : ParentSide)
  | thirdZumre
  | noKin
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

/-- Kan hisimi zumresinin toplam yasal payi (TMK m. 495-497). -/
def kinGroupTotalShare (hasSpouse : Bool) (kin : KinGroup) : Frac :=
  match kin with
  | .noKin                     => Frac.zero
  | .secondZumre .empty .empty => Frac.zero
  | .firstZumre _              => if hasSpouse then ⟨3, 4⟩ else ⟨1, 1⟩
  | .secondZumre _ _           => if hasSpouse then ⟨1, 2⟩ else ⟨1, 1⟩
  | .thirdZumre                => if hasSpouse then ⟨1, 4⟩ else ⟨1, 1⟩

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

end TrLaw.Codes.Tmk4721

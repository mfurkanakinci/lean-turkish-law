/-
  TrLaw/Codes/MirasTenkis4721.lean
  4721 sayılı Türk Medeni Kanunu Miras Hukuku kapalı çekirdeği:
    - 1., 2. ve 3. zümre kök bazlı miras paylaşımı ve evlatlık (m. 495-501)
    - Mirasın açıldığı andaki en yakın mirasçılar üzerinden ret (m. 611-613),
      mirasçılıktan çıkarma / ıskat (m. 511), mirastan yoksunluk (m. 578-579),
      ivazlı ve ivazsız feragat ile sözleşmede aksi kayıt (m. 528/3)
    - Tereke hesabı ve tenkise tabi sağlararası kazandırmalar (m. 505-508, m. 565)
    - 4 katmanlı tenkis sırası ve kesin tamsayı orantılı tenkis (m. 560-563, m. 570/1-2)

  Tüm pay hesapları kesin kesir (`Frac`) aritmetiğiyle, tereke ve tenkis dağıtımı kesin
  tamsayı (`Nat`, en küçük para birimi veya tam TL ölçeğinde) aritmetiğiyle yapılır;
  evrensel pay korunumu, satır toplamı eşitliği, saklı pay yoksa sıfır tenkis,
  m. 613 çok çocuklu altsoy reddi ve m. 570 sıra teoremleri sıfır `sorry` ile kanıtlanır.

  Kapsam ve okumalar:
    - Uygulanacak saklı pay ölüm tarihine göre belirlenir (4722 m. 17). 10.05.2007 öncesi ölümlerde
      kardeşlerin 1/8 saklı payı uygulanır; 01.01.2002 öncesi ölümler kapsam dışıdır.
    - m. 561: saklı pay sahibi mirasçıya yapılan vasiyetin yalnız saklı payını aşan kısmı tenkis
      edilir. Vasiyet, yasal paya ek kazandırma sayılır; m. 647 paylaştırma kuralı niteliğindeki
      tasarruflar girdiye yazılmaz. Mirasçıya yapılan sağlararası kazandırmaların saklı paya mahsubu
      ve denkleştirme (m. 669-671) modellenmez.
    - Tüm saklı pay sahiplerinin dava açtığı varsayılır (tenkis hakkı kişiseldir, m. 560).
    - Modellenmez: m. 509 (hayat sigortası), m. 529 (feragatin hükümden düşmesi), m. 564
      (bölünmesi mümkün olmayan vasiyet), m. 565 koşulları (girdide varsayılır).
-/

import TrLaw.Codes.Tmk4721
import TrLaw.Codes.Tatiller2429

namespace TrLaw.Codes.MirasTenkis4721

open TrLaw.Codes.Tmk4721
open TrLaw.Iyuk

/-- Bir yasal mirasçı kökünün mirasın açıldığı andaki hukuki durumu
    (ıskat ve yoksunluk için hukuken geçerli / affedilmemiş statü varsayılır). -/
inductive HeirStatus where
  | alive            -- Sağ ve mirasçı (kendi alır)
  | predeceased      -- Mirasbırakandan önce ölmüş (m. 495/3, 496/2, 497/2)
  | renounced        -- Miras açıldığında çağrılıp mirası reddetmiş (m. 611-613)
  | disinherited     -- Geçerli mirasçılıktan çıkarma / ıskat (m. 511)
  | unworthy         -- Affedilmemiş mirastan yoksunluk (m. 578-579)
  | waivedForValue   -- İvazlı mirastan feragat (m. 528/3: aksi öngörülmedikçe altsoyu keser)
  | waivedGratuitous -- İvazsız mirastan feragat (m. 528/1-2: altsoyu kesmez)
  deriving DecidableEq, Repr

/-- Kök sahibi kendisi bizzat mirasçı mı? -/
def HeirStatus.takesDirectly : HeirStatus → Bool
  | .alive => true
  | _      => false

/-- Kök sahibi mirasçı olamadığında, ivazlı feragatte aksine sözleşme yokken
    kendi altsoyu halefiyetle yerine geçebilir mi? -/
def HeirStatus.allowsRepresentation : HeirStatus → Bool
  | .predeceased      => true
  | .renounced        => true
  | .disinherited     => true
  | .unworthy         => true
  | .waivedGratuitous => true
  | .alive            => false
  | .waivedForValue   => false

/-- Sağ kalan eşin durumu (TMK m. 499, 511, 528, 578, 611-613). -/
inductive SpouseStatus where
  | none          -- Evlilik yok / daha önce ölmüş / boşanmış
  | alive         -- Sağ kalan eş mirasçı
  | renounced     -- Mirası reddetmiş
  | disinherited  -- Mirasçılıktan çıkarılmış
  | unworthy      -- Mirastan yoksun
  | waived        -- Mirastan feragat etmiş
  deriving DecidableEq, Repr

/-- 1. zümrede (altsoy) tek bir çocuk kökü (m. 495, m. 500 evlatlık ve m. 528/3 aksi sözleşme dahil). -/
structure ChildRoot where
  status                       : HeirStatus
  isAdopted                    : Bool := false -- TMK m. 500: evlat edinenin mirasında öz çocuk gibi 1. zümre (bilgi amaçlı)
  activeDescendantCount        : Nat  := 0     -- Kök temsilcisinin yerine geçebilen (reddetmemiş) altsoy sayısı
  allDescendantsRenounced      : Bool := false -- Kök temsilcisi açılışta mirasçı değilken çağrılan altsoyun tamamı reddettiyse
  contractPreservesDescendants : Bool := false -- TMK m. 528/3: ivazlı feragatte sözleşme altsoyun hakkını saklı tutmuşsa
  deriving DecidableEq, Repr

/-- Çocuk kökünde altsoyun halefiyet hakkı var mı (m. 528/3 aksi sözleşme dahil)? -/
def ChildRoot.allowsRep (c : ChildRoot) : Bool :=
  c.status.allowsRepresentation || (c.status == .waivedForValue && c.contractPreservesDescendants)

/-- Mirasın açıldığı anda bu çocuk kökünde mirası KABUL EDEN en yakın mirasçı var mı?
    Dikkat: Çocuk bizzat `renounced` ise açılışta en yakın mirasçı kendisiydi ve reddetti;
    bu nedenle kendi çocukları (torunlar) açılışta doğrudan kabul eden en yakın mirasçı sayılmaz
    (m. 612/613 toplu ret kontrolü önce gelir; kısmi rette m. 611 devreye girer). -/
def ChildRoot.nearestHeirAccepted (c : ChildRoot) : Bool :=
  c.status == .alive || (c.status != .renounced && c.allowsRep && c.activeDescendantCount > 0)

/-- Mirasın açıldığı anda bu çocuk kökünde çağrılan en yakın mirasçılar mirası REDDETTİ mi? -/
def ChildRoot.nearestHeirRenounced (c : ChildRoot) : Bool :=
  c.status == .renounced ||
    (c.status != .alive && c.allowsRep && c.activeDescendantCount == 0 && c.allDescendantsRenounced)

/-- Kısmi ret (m. 611) veya olağan paylaşım altında kök etkin mi? -/
def ChildRoot.isActive (c : ChildRoot) : Bool :=
  c.status.takesDirectly || (c.allowsRep && c.activeDescendantCount > 0)

/-- 1. zümre kökünün saklı pay taşıyıp taşımadığı (TMK m. 506/1). -/
def ChildRoot.hasReservedShare (c : ChildRoot) : Bool :=
  c.isActive

/-- 2. zümrede (anne veya baba) bir taraf kökü (m. 496). -/
structure ParentRoot where
  status                       : HeirStatus
  activeSiblingCount           : Nat  := 0     -- Kardeş/yeğen halefiyeti (5650 s.K. gereği saklı pay = 0)
  allSiblingsRenounced         : Bool := false -- Ebeveyn açılışta mirasçı değilken çağrılan kardeşlerin tamamı reddettiyse
  contractPreservesDescendants : Bool := false -- TMK m. 528/3 aksi sözleşme
  -- `activeSiblingCount` kollarından kaçında yerini yeğenler alıyor (5650 öncesi 1/8 saklı pay
  -- yalnız bizzat sağ kardeşindir)
  siblingBranchesThroughNephews : Nat := 0
  deriving DecidableEq, Repr

def ParentRoot.allowsRep (p : ParentRoot) : Bool :=
  p.status.allowsRepresentation || (p.status == .waivedForValue && p.contractPreservesDescendants)

def ParentRoot.nearestHeirAccepted (p : ParentRoot) : Bool :=
  p.status == .alive || (p.status != .renounced && p.allowsRep && p.activeSiblingCount > 0)

def ParentRoot.nearestHeirRenounced (p : ParentRoot) : Bool :=
  p.status == .renounced ||
    (p.status != .alive && p.allowsRep && p.activeSiblingCount == 0 && p.allSiblingsRenounced)

def ParentRoot.isActive (p : ParentRoot) : Bool :=
  p.status.takesDirectly || (p.allowsRep && p.activeSiblingCount > 0)

/-- TMK m. 506/2 ve 5650/2: Yalnız anne/baba bizzat sağ ve mirasçıysa 1/4 saklı pay vardır. -/
def ParentRoot.hasReservedShare (p : ParentRoot) : Bool :=
  p.status.takesDirectly

/-- 3. zümrede (büyükanne / büyükbaba) 4 kökten birinin durumu (m. 497, m. 499/3, m. 611 ve m. 612). -/
inductive GrandparentRoot where
  | alive                        -- Büyükanne/büyükbaba sağ (eş varken de alır)
  | childrenAlive (count : Nat)  -- Amca/hala/dayı/teyze sağ (m. 499/3: eş varken de alır)
  | cousinsOnly (count : Nat)    -- Yalnız kuzenler (m. 499/3: eş çağrıldıysa dışlanır, eş yoksa alır)
  | renounced (childrenCount : Nat := 0) (cousinsCount : Nat := 0) -- Açılışta çağrılan büyükanne/büyükbaba reddetti (kısmi rette sağ amca/dayı/hala/teyze veya eş yoksa kuzen m. 611 ile geçer)
  | empty                        -- Bu kökte kimse yok / önce ölmüş / ivazlı feragat
  deriving DecidableEq, Repr

/-- Açılışta bu 3. zümre kökünde kabul eden en yakın mirasçı var mı?
    `spouseCalledAtOpening`: eş sağ veya reddetmişse (açılışta eş mirasçıydı -> m. 499/3 kuzenleri açılışta dışlar). -/
def GrandparentRoot.nearestAccepted (spouseCalledAtOpening : Bool) : GrandparentRoot → Bool
  | .alive           => true
  | .childrenAlive n => n > 0
  | .cousinsOnly n   => !spouseCalledAtOpening && n > 0
  | .renounced _ _   => false
  | .empty           => false

/-- Kısmi ret (m. 611) sonrası 3. zümre kökü etkin mi?
    Büyükanne/büyükbaba reddettiyse ve başka bir 3. zümre/eş mirasçısı kabul ettiyse,
    reddedenin sağ çocuğu (amca/dayı/hala/teyze) veya eş yoksa yalnız torunu (kuzen) m. 611 ile kök payını alır. -/
def GrandparentRoot.isActive (spouseTakes : Bool) : GrandparentRoot → Bool
  | .alive               => true
  | .childrenAlive n     => n > 0
  | .cousinsOnly n       => !spouseTakes && n > 0
  | .renounced ch cz     => ch > 0 || (!spouseTakes && cz > 0)
  | .empty               => false

def GrandparentRoot.isRenounced : GrandparentRoot → Bool
  | .renounced _ _ => true
  | _              => false

/-- Aile ve mirasçı kök girdisi. -/
structure SuccessionTreeInput where
  spouse              : SpouseStatus := .alive
  firstZumre          : List ChildRoot := []
  secondMother        : ParentRoot := { status := .predeceased, activeSiblingCount := 0 }
  secondFather        : ParentRoot := { status := .predeceased, activeSiblingCount := 0 }
  thirdMatGrandmother : GrandparentRoot := .empty
  thirdMatGrandfather : GrandparentRoot := .empty
  thirdPatGrandmother : GrandparentRoot := .empty
  thirdPatGrandfather : GrandparentRoot := .empty
  deriving DecidableEq, Repr

/-- Miras paylaşım rejimi sonucu (olağan zümre, m. 613 altsoy tam reddi, m. 612 iflas tasfiyesi, m. 501 Devlet). -/
inductive SuccessionOutcomeKind where
  | normalFirstZumre
  | normalSecondZumre
  | normalThirdZumre
  | spouseOnly                  -- Yalnız sağ kalan eş (veya 3. zümrede yalnız kuzen)
  | spouseTakesAllM613          -- TMK m. 613: Açılıştaki en yakın altsoyun tamamı reddetti, pay eşe geçti
  | insolvencyLiquidationM612   -- TMK m. 612: Açılıştaki en yakın yasal mirasçıların tamamı reddetti -> iflas tasfiyesi
  | stateM501                   -- TMK m. 501: Mirasçı bırakmaksızın ölüm -> Devlet
  | deathDateNotCovered         -- Ölüm tarihi 01.01.2002 öncesi veya geçersiz (4722 m. 17)
  deriving DecidableEq, Repr

/-- Kök bazlı miras paylaşım sonucu (kesin kesirler). -/
structure SuccessionSharesResult where
  outcomeKind           : SuccessionOutcomeKind
  spouseLegal           : Frac
  spouseReserved        : Frac
  firstZumreTotalLegal  : Frac
  firstZumreTotalRes    : Frac
  activeChildBranches   : Nat
  secondMotherLegal     : Frac
  secondMotherReserved  : Frac
  secondFatherLegal     : Frac
  secondFatherReserved  : Frac
  thirdTotalLegal       : Frac
  thirdMatGmLegal       : Frac
  thirdMatGfLegal       : Frac
  thirdPatGmLegal       : Frac
  thirdPatGfLegal       : Frac
  stateLegal            : Frac
  totalReserved         : Frac
  disposablePortion     : Frac
  deriving DecidableEq, Repr

/-- 1. zümrede mirasın açıldığı anda çağrılan en yakın mirasçıların tamamının reddedip etmediği
    (en az bir en yakın altsoy mirasçısı reddetmiş ve hiçbir en yakın altsoy mirasçısı kabul etmemişse `true`).
    Önceden altsoysuz ölen veya ivazlı feragat eden çocuk bu toplu reddi engellemez;
    reddeden çocuğun sağ torunlarının ayrıca reddetmesi aranmaz (TMK m. 612, m. 613). -/
def isAllFirstZumreNearestRenounced (children : List ChildRoot) : Bool :=
  !children.any ChildRoot.nearestHeirAccepted &&
  children.any ChildRoot.nearestHeirRenounced

/-- 2. zümrede mirasın açıldığı anda çağrılan en yakın mirasçıların tamamının reddedip etmediği (TMK m. 612). -/
def isAllSecondZumreNearestRenounced (m f : ParentRoot) : Bool :=
  !m.nearestHeirAccepted && !f.nearestHeirAccepted &&
  (m.nearestHeirRenounced || f.nearestHeirRenounced)

/-- 3. zümre kök pay dağıtımı (TMK m. 497/3-5): Anne tarafı ve baba tarafı 1/2 - 1/2 bölünür;
    bir tarafta tek kök aktifse o tarafın tümünü alır; bir taraf tamamen boşsa diğer tarafa geçer. -/
def splitThirdZumre (spouseTakes : Bool) (total : Frac)
    (mgm mgf pgm pgf : GrandparentRoot) : Frac × Frac × Frac × Frac :=
  let a1 := mgm.isActive spouseTakes
  let a2 := mgf.isActive spouseTakes
  let b1 := pgm.isActive spouseTakes
  let b2 := pgf.isActive spouseTakes
  let matActive := a1 || a2
  let patActive := b1 || b2
  let (matShare, patShare) :=
    if matActive && patActive then (Frac.mul total ⟨1, 2⟩, Frac.mul total ⟨1, 2⟩)
    else if matActive then (total, Frac.zero)
    else if patActive then (Frac.zero, total)
    else (Frac.zero, Frac.zero)
  let (r1, r2) :=
    if a1 && a2 then (Frac.mul matShare ⟨1, 2⟩, Frac.mul matShare ⟨1, 2⟩)
    else if a1 then (matShare, Frac.zero)
    else if a2 then (Frac.zero, matShare)
    else (Frac.zero, Frac.zero)
  let (r3, r4) :=
    if b1 && b2 then (Frac.mul patShare ⟨1, 2⟩, Frac.mul patShare ⟨1, 2⟩)
    else if b1 then (patShare, Frac.zero)
    else if b2 then (Frac.zero, patShare)
    else (Frac.zero, Frac.zero)
  (r1, r2, r3, r4)

/-- 3 zümreli, açılıştaki en yakın mirasçı ret/ıskat/yoksunluk/feragat duyarlı miras ve saklı pay hesaplayıcısı. -/
def computeSuccessionTree (inp : SuccessionTreeInput) : SuccessionSharesResult :=
  let spouseTakes : Bool := inp.spouse == .alive
  let allFirstNearestRenounced := isAllFirstZumreNearestRenounced inp.firstZumre
  let anyFirstAccepted := inp.firstZumre.any ChildRoot.nearestHeirAccepted
  let activeChildren := inp.firstZumre.filter ChildRoot.isActive
  let activeChildCount := activeChildren.length

  -- 1. TMK m. 612: Açılıştaki en yakın 1. zümre mirasçılarının tamamı reddetti ve kabul eden eş yok -> iflas tasfiyesi
  if allFirstNearestRenounced && !spouseTakes then
    { outcomeKind := .insolvencyLiquidationM612
    , spouseLegal := Frac.zero, spouseReserved := Frac.zero
    , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
    , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
    , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
    , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
    , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
    , stateLegal := Frac.zero
    , totalReserved := Frac.zero, disposablePortion := Frac.one }
  -- 2. TMK m. 613: Açılıştaki en yakın altsoyun tamamı reddetti ve sağ kalan eş kabul etti -> tamamı eşe (1/1)
  else if allFirstNearestRenounced && spouseTakes then
    let spL : Frac := ⟨1, 1⟩
    let spR : Frac := ⟨3, 4⟩
    { outcomeKind := .spouseTakesAllM613
    , spouseLegal := spL, spouseReserved := spR
    , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
    , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
    , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
    , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
    , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
    , stateLegal := Frac.zero
    , totalReserved := spR, disposablePortion := Frac.sub Frac.one spR }
  -- 3. 1. Zümre aktif (en az bir en yakın altsoy kabul etti; başka çocuk reddettiyse m. 611 kısmi retle altsoyuna geçer)
  else if anyFirstAccepted then
    let spL : Frac := if spouseTakes then ⟨1, 4⟩ else Frac.zero
    let spR : Frac := spL -- m. 506/4: altsoy ile tam 1/1
    let z1L : Frac := if spouseTakes then ⟨3, 4⟩ else ⟨1, 1⟩
    let z1R : Frac := Frac.mul z1L ⟨1, 2⟩ -- m. 506/1: altsoyun tüm aktif kökleri 1/2 saklı paylıdır
    let totR := Frac.add spR z1R
    { outcomeKind := .normalFirstZumre
    , spouseLegal := spL, spouseReserved := spR
    , firstZumreTotalLegal := z1L, firstZumreTotalRes := z1R, activeChildBranches := activeChildCount
    , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
    , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
    , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
    , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
    , stateLegal := Frac.zero
    , totalReserved := totR, disposablePortion := Frac.sub Frac.one totR }
  -- 4. 2. Zümre (1. zümrede açılışta çağrılan hiçbir mirasçı yoktu)
  else
    -- Önce TMK m. 612 toplu ret denetimi: 2. zümredeki tüm en yakın mirasçılar reddetti ve kabul eden eş yok
    if isAllSecondZumreNearestRenounced inp.secondMother inp.secondFather && !spouseTakes then
      { outcomeKind := .insolvencyLiquidationM612
      , spouseLegal := Frac.zero, spouseReserved := Frac.zero
      , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
      , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
      , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
      , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
      , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
      , stateLegal := Frac.zero
      , totalReserved := Frac.zero, disposablePortion := Frac.one }
    else
      let mAct := inp.secondMother.isActive
      let fAct := inp.secondFather.isActive
      if mAct || fAct then
        let spL : Frac := if spouseTakes then ⟨1, 2⟩ else Frac.zero
        let spR : Frac := spL -- m. 506/4: 2. zümre ile tam 1/1
        let z2L : Frac := if spouseTakes then ⟨1, 2⟩ else ⟨1, 1⟩
        let (mL, fL) :=
          if mAct && fAct then (Frac.mul z2L ⟨1, 2⟩, Frac.mul z2L ⟨1, 2⟩)
          else if mAct then (z2L, Frac.zero)
          else (Frac.zero, z2L)
        let mR := if inp.secondMother.hasReservedShare then Frac.mul mL ⟨1, 4⟩ else Frac.zero
        let fR := if inp.secondFather.hasReservedShare then Frac.mul fL ⟨1, 4⟩ else Frac.zero
        let totR := Frac.add spR (Frac.add mR fR)
        { outcomeKind := .normalSecondZumre
        , spouseLegal := spL, spouseReserved := spR
        , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
        , secondMotherLegal := mL, secondMotherReserved := mR
        , secondFatherLegal := fL, secondFatherReserved := fR
        , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
        , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
        , stateLegal := Frac.zero
        , totalReserved := totR, disposablePortion := Frac.sub Frac.one totR }
      else
        -- 5. 3. Zümre (m. 497, m. 499/3, m. 611 ve m. 612)
        -- Dikkat: Açılışta eş mirasçıydıysa (sağ veya reddetmişse) m. 499/3 gereği kuzenler açılışta mirasçı değildir!
        let spouseCalledAtOpening : Bool := inp.spouse == .alive || inp.spouse == .renounced
        let z3NearestAccepted :=
          inp.thirdMatGrandmother.nearestAccepted spouseCalledAtOpening ||
          inp.thirdMatGrandfather.nearestAccepted spouseCalledAtOpening ||
          inp.thirdPatGrandmother.nearestAccepted spouseCalledAtOpening ||
          inp.thirdPatGrandfather.nearestAccepted spouseCalledAtOpening
        let z3AnyRenounced :=
          inp.thirdMatGrandmother.isRenounced ||
          inp.thirdMatGrandfather.isRenounced ||
          inp.thirdPatGrandmother.isRenounced ||
          inp.thirdPatGrandfather.isRenounced
        -- Eğer açılışta kabul eden hiçbir 3. zümre mirasçısı yoksa ve kabul eden eş de yoksa,
        -- açılışta çağrılan eş veya 3. zümre mirasçısı reddettiyse -> TMK m. 612 iflas tasfiyesi!
        if !z3NearestAccepted && !spouseTakes && (z3AnyRenounced || inp.spouse == .renounced) then
          { outcomeKind := .insolvencyLiquidationM612
          , spouseLegal := Frac.zero, spouseReserved := Frac.zero
          , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
          , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
          , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
          , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
          , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
          , stateLegal := Frac.zero
          , totalReserved := Frac.zero, disposablePortion := Frac.one }
        else
          -- Kısmi rette (en az bir 3. zümre mirasçısı veya eş kabul ettiyse) m. 611 ile reddedenin çocuğu geçebilir
          let z3AnyActive :=
            inp.thirdMatGrandmother.isActive spouseTakes ||
            inp.thirdMatGrandfather.isActive spouseTakes ||
            inp.thirdPatGrandmother.isActive spouseTakes ||
            inp.thirdPatGrandfather.isActive spouseTakes
          if z3AnyActive then
            let spL : Frac := if spouseTakes then ⟨3, 4⟩ else Frac.zero
            let spR : Frac := if spouseTakes then Frac.mul spL ⟨3, 4⟩ else Frac.zero -- 9/16
            let z3L : Frac := if spouseTakes then ⟨1, 4⟩ else ⟨1, 1⟩
            let (r1, r2, r3, r4) :=
              splitThirdZumre spouseTakes z3L
                inp.thirdMatGrandmother inp.thirdMatGrandfather
                inp.thirdPatGrandmother inp.thirdPatGrandfather
            { outcomeKind := .normalThirdZumre
            , spouseLegal := spL, spouseReserved := spR
            , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
            , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
            , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
            , thirdTotalLegal := z3L, thirdMatGmLegal := r1, thirdMatGfLegal := r2
            , thirdPatGmLegal := r3, thirdPatGfLegal := r4
            , stateLegal := Frac.zero
            , totalReserved := spR, disposablePortion := Frac.sub Frac.one spR }
          else if spouseTakes then
            let spL : Frac := ⟨1, 1⟩
            let spR : Frac := ⟨3, 4⟩
            { outcomeKind := .spouseOnly
            , spouseLegal := spL, spouseReserved := spR
            , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
            , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
            , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
            , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
            , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
            , stateLegal := Frac.zero
            , totalReserved := spR, disposablePortion := Frac.sub Frac.one spR }
          else
            { outcomeKind := .stateM501
            , spouseLegal := Frac.zero, spouseReserved := Frac.zero
            , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
            , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
            , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
            , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
            , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
            , stateLegal := ⟨1, 1⟩
            , totalReserved := Frac.zero, disposablePortion := Frac.one }

/-- Ölüm tarihine göre uygulanacak m. 506 sürümü (4722 m. 17). -/
def versionAtDeath? (d : SimpleDate) : Option Tmk506Version :=
  tmk506VersionAtDeathDate? d.year d.month d.day

/-- Bir ana/baba kolundaki yasal payın bizzat sağ kardeşlere düşen kısmı (kök bazında). -/
def directSiblingPortion (p : ParentRoot) (sideLegal : Frac) : Frac :=
  if p.status.takesDirectly || p.activeSiblingCount == 0 then Frac.zero
  else
    Frac.mul sideLegal
      ⟨p.activeSiblingCount - Nat.min p.activeSiblingCount p.siblingBranchesThroughNephews,
       p.activeSiblingCount⟩

/-- Ölüm tarihindeki rejime göre miras tablosu: 5650 öncesinde sağ kardeşlerin yasal payının 1/8'i
    saklıdır (mülga m. 506/3); yasal paylar değişmez. -/
def computeSuccessionTreeAt (ver : Tmk506Version) (inp : SuccessionTreeInput) : SuccessionSharesResult :=
  let s := computeSuccessionTree inp
  match ver with
  | .postLaw5650 => s
  | .preLaw5650 =>
    if s.outcomeKind == .normalSecondZumre then
      let mAdd := Frac.mul (directSiblingPortion inp.secondMother s.secondMotherLegal) ⟨1, 8⟩
      let fAdd := Frac.mul (directSiblingPortion inp.secondFather s.secondFatherLegal) ⟨1, 8⟩
      let totR := Frac.add s.totalReserved (Frac.add mAdd fAdd)
      { s with
        secondMotherReserved := Frac.add s.secondMotherReserved mAdd
        secondFatherReserved := Frac.add s.secondFatherReserved fAdd
        totalReserved := totR
        disposablePortion := Frac.sub Frac.one totR }
    else s

/-- Ölüm tarihi kapsam dışındaysa döndürülen boş tablo. -/
def notCoveredShares : SuccessionSharesResult :=
  { outcomeKind := .deathDateNotCovered
  , spouseLegal := Frac.zero, spouseReserved := Frac.zero
  , firstZumreTotalLegal := Frac.zero, firstZumreTotalRes := Frac.zero, activeChildBranches := 0
  , secondMotherLegal := Frac.zero, secondMotherReserved := Frac.zero
  , secondFatherLegal := Frac.zero, secondFatherReserved := Frac.zero
  , thirdTotalLegal := Frac.zero, thirdMatGmLegal := Frac.zero, thirdMatGfLegal := Frac.zero
  , thirdPatGmLegal := Frac.zero, thirdPatGfLegal := Frac.zero
  , stateLegal := Frac.zero
  , totalReserved := Frac.zero, disposablePortion := Frac.zero }

/-! ### Tereke Hesabı (m. 507-508) ve Tenkis Sırası (m. 560-570) -/

/-- Kazandırma türü (TMK m. 570 sıra belirleyici).
    Sağlararası bağışlar m. 565 koşulları sağlandığı (tenkise tabi olduğu) varsayımıyla girilir. -/
inductive DispositionKind where
  | willPrivate      -- 1. sıra: Özel kişiye ölüme bağlı tasarruf / vasiyet (m. 570/1, orantılı m. 563)
  | giftPrivate      -- 2. sıra: Özel kişiye m. 565 kapsamında tenkise tabi sağlararası bağış (en yeniden eskiye)
  | willPublic       -- 3. sıra: Kamu tüzel kişisi / kamuya yararlı dernek-vakıf vasiyeti (m. 570/2, orantılı)
  | giftPublic       -- 4. sıra: Kamu tüzel kişisi / kamuya yararlı dernek-vakıf bağışı (m. 570/2, en yeniden eskiye)
  deriving DecidableEq, Repr

/-- Lehine kazandırma yapılan yasal mirasçı (m. 561). `child i`, `firstZumre` listesindeki sıra. -/
inductive HeirRef where
  | spouse
  | child (index : Nat)
  | mother
  | father
  deriving DecidableEq, Repr

/-- Tenkise konu tek bir kazandırma kalemi (tüm tutarlar kesin tamsayı biriminde). -/
structure DispositionItem where
  id           : Nat
  kind         : DispositionKind
  amount       : Nat
  dateKey      : Nat := 0   -- YYYYMMDD (bağışlarda en yeni -> en eski sıralama için; vasiyetlerde 0)
  beneficiary  : Option HeirRef := none -- yalnız özel vasiyetlerde okunur (m. 561)
  deriving DecidableEq, Repr

/-- Tenkis sonrası tek bir kalemin m. 519, m. 560 ve toplam kesinti ile kalan tutarı. -/
structure AbatementEntry where
  id           : Nat
  kind         : DispositionKind
  original     : Nat
  dateKey      : Nat
  abatedM519   : Nat := 0   -- TMK m. 519 tereke mevcudunu aşan vasiyet kesintisi (yalnız vasiyetlerde)
  abatedM560   : Nat := 0   -- TMK m. 560/570 saklı pay tenkis kesintisi
  abated       : Nat        -- Toplam kesinti (`abatedM519 + abatedM560`)
  remaining    : Nat        -- Kesinti sonrası kalan tutar (`original - abated`)
  deriving DecidableEq, Repr

/-- Tam tenkis hesabı girdisi.
    Not: Bireysel mirasçıya özgü denkleştirme (TMK m. 669-671) kişi bazlı mahsup gerektirdiğinden
    toplu tereke tablosuna karıştırılmaz. -/
structure TenkisInput where
  tree             : SuccessionTreeInput
  deathDate        : SimpleDate     -- Saklı pay rejimini belirler (4722 m. 17); varsayılanı yoktur
  grossAssets      : Nat            -- Ölüm günündeki aktif tereke (m. 507/1)
  debtsAndExpenses : Nat            -- Borçlar + cenaze + yazım + 3 aylık geçim gideri (m. 507/2)
  dispositions     : List DispositionItem := []
  deriving DecidableEq, Repr

/-- Tam tenkis hesabı sonucu. -/
structure TenkisResult where
  shares                  : SuccessionSharesResult
  netEstate               : Nat  -- Ölüm anı aktif - borç (negatifse 0 gösterilir; hesap terekesinde borç bağış eklemesinden SONRA düşülür)
  subjectInterVivosAdded  : Nat  -- m. 508 / m. 565 kapsamında eklenen sağlararası bağışlar toplamı
  calculationBaseEstate   : Nat  -- (Aktif + m. 565 bağışlar) - borçlar (m. 507/2 & m. 508)
  totalReservedAmount     : Nat  -- Hesap terekesi * toplam saklı pay (yukarı yuvarlama; birim bazında)
  disposableAmount        : Nat  -- Hesap terekesi - toplam saklı pay
  totalDispositions       : Nat
  unfundedWillExcess      : Nat  -- TMK m. 519: Ölüme bağlı tasarruflar > net tereke ise vasiyetlerden orantılı kesilen tereke fazlası
  pureReservedDeficit     : Nat  -- TMK m. 560: Yalnız saklı pay ihlalinden doğan tenkis açığı (<= totalReservedAmount; borç açığı ve m. 519 fazlası hariç)
  violationDeficit        : Nat  -- m. 560 saklı pay tenkis hedefi (`pureReservedDeficit` ile özdeş)
  totalAbatedM519         : Nat  -- TMK m. 519 kapsamında vasiyetlerden kesilen toplam
  totalAbated             : Nat  -- TMK m. 560 kapsamında 4 katmanda kesilen saklı pay tenkisi toplamı
  totalReduction          : Nat  -- Tüm kesintiler toplamı (`totalAbatedM519 + totalAbated`)
  abatedFromPrivateWills  : Nat  -- m. 560 1. katman (özel vasiyetlerin fonlanan kısmından)
  abatedFromPrivateGifts  : Nat  -- m. 560 2. katman (özel bağışlardan)
  abatedFromPublicWills   : Nat  -- m. 560 3. katman (kamu vasiyetlerinin fonlanan kısmından)
  abatedFromPublicGifts   : Nat  -- m. 560 4. katman (kamu bağışlarından)
  entries                 : List AbatementEntry
  abatablePrivateWills    : Nat  -- Özel vasiyetlerin m. 519 ve m. 561 sonrası tenkise açık tutarı
  calculationBaseIfNetFlooredFirst : Option Nat -- Borç aktifi aşarsa: net tereke 0 sayılıp bağışlar sonra eklenirse (farklıysa)
  tenkisApplicable        : Bool -- m. 612 tasfiyesinde ve kapsam dışı ölüm tarihinde tenkis hesabı uygulanmaz
  timeLimitNote           : String
  deriving DecidableEq, Repr

/-- Bir kazandırma listesinin tutar toplamı. -/
def sumAmounts : List DispositionItem → Nat
  | [] => 0
  | x :: xs => x.amount + sumAmounts xs

/-- Bir `AbatementEntry` listesinin toplam / m. 519 / m. 560 kesinti toplamları. -/
def sumAbated : List AbatementEntry → Nat
  | [] => 0
  | e :: es => e.abated + sumAbated es

def sumAbatedM519 : List AbatementEntry → Nat
  | [] => 0
  | e :: es => e.abatedM519 + sumAbatedM519 es

def sumAbatedM560 : List AbatementEntry → Nat
  | [] => 0
  | e :: es => e.abatedM560 + sumAbatedM560 es

/-- Sabit oranlı (orantılı) tenkis dağıtımı (TMK m. 563 / m. 519):
    `target` kadar tenkis tutarını `items` listesine her kalemin `amount`'u ile orantılı
    ve kümülatif bölme artığını taşıyarak tam `min target (sumAmounts items)` olacak şekilde
    böler; hiçbir kalem kendi `amount`'undan fazla kesilmez. -/
def distributeProportionalLoop (items : List DispositionItem) (target total : Nat)
    (accRem : Nat) : List AbatementEntry :=
  match items with
  | [] => []
  | x :: xs =>
    if total == 0 || target == 0 then
      { id := x.id, kind := x.kind, original := x.amount, dateKey := x.dateKey,
        abatedM519 := 0, abatedM560 := 0, abated := 0, remaining := x.amount }
        :: distributeProportionalLoop xs 0 total 0
    else if target ≥ total then
      { id := x.id, kind := x.kind, original := x.amount, dateKey := x.dateKey,
        abatedM519 := 0, abatedM560 := x.amount, abated := x.amount, remaining := 0 }
        :: distributeProportionalLoop xs target total accRem
    else
      let num := x.amount * target + accRem
      let q := num / total
      let r := num % total
      let cut := Nat.min x.amount q
      { id := x.id, kind := x.kind, original := x.amount, dateKey := x.dateKey,
        abatedM519 := 0, abatedM560 := cut, abated := cut, remaining := x.amount - cut }
        :: distributeProportionalLoop xs target total r

def abateGroupProportional (items : List DispositionItem) (deficit : Nat) :
    List AbatementEntry × Nat × Nat :=
  let tot := sumAmounts items
  let actual := Nat.min deficit tot
  let entries := distributeProportionalLoop items actual tot 0
  (entries, actual, deficit - actual)

/-- m. 519 vasiyet indirimi ile m. 560 saklı pay indirimi satırlarını tek vasiyet satırında birleştirir. -/
def mergeWillEntries : List AbatementEntry → List AbatementEntry → List AbatementEntry
  | [], _ => []
  | _, [] => []
  | w519 :: ws, w560 :: us =>
    let totCut := w519.abated + w560.abated
    { id := w519.id
    , kind := w519.kind
    , original := w519.original
    , dateKey := w519.dateKey
    , abatedM519 := w519.abated
    , abatedM560 := w560.abated
    , abated := totCut
    , remaining := w519.original - totCut } :: mergeWillEntries ws us

/-- Bağışları tarihe göre en yeniden en eskiye sıralar (`dateKey` azalan, eşitlikte `id` artan). -/
def insertGiftDesc (x : DispositionItem) : List DispositionItem → List DispositionItem
  | [] => [x]
  | y :: ys =>
    if x.dateKey > y.dateKey || (x.dateKey == y.dateKey && x.id ≤ y.id) then
      x :: y :: ys
    else
      y :: insertGiftDesc x ys

def sortGiftsNewestFirst : List DispositionItem → List DispositionItem
  | [] => []
  | x :: xs => insertGiftDesc x (sortGiftsNewestFirst xs)

/-- Aynı tarihli bağışları ardışık bloklar halinde gruplar (aynı tarihli bağışlar birlikte orantılı tenkis edilir). -/
def groupByDateDesc : List DispositionItem → List (List DispositionItem)
  | [] => []
  | x :: xs =>
    match groupByDateDesc xs with
    | [] => [[x]]
    | (g :: gs) =>
      match g with
      | [] => [[x]] ++ gs
      | y :: _ =>
        if x.dateKey == y.dateKey then (x :: g) :: gs
        else [x] :: g :: gs

/-- Tarih bloklarını en yeniden en eskiye sırayla tenkis eder (TMK m. 570/1-2). -/
def abateGiftBlocks : List (List DispositionItem) → Nat → List AbatementEntry × Nat × Nat
  | [], deficit => ([], 0, deficit)
  | blk :: rest, deficit =>
    let (e1, cut1, rem1) := abateGroupProportional blk deficit
    let (e2, cut2, rem2) := abateGiftBlocks rest rem1
    (e1 ++ e2, cut1 + cut2, rem2)

def abateGiftsNewestFirst (items : List DispositionItem) (deficit : Nat) :
    List AbatementEntry × Nat × Nat :=
  let blocks := groupByDateDesc (sortGiftsNewestFirst items)
  abateGiftBlocks blocks deficit

/-- TMK m. 571 süre notu. -/
def tenkisTimeLimitNote : String :=
  "TMK m. 571: tenkis davası, saklı payın zedelendiğinin öğrenilmesinden itibaren bir yıl ve her halde on yılda düşer; tenkis def'i her zaman ileri sürülebilir."

/-- Saklı pay oranının hesap terekesi üzerindeki tutarı (yukarı yuvarlama). -/
def reservedCeil (base : Nat) (f : Frac) : Nat :=
  let n := f.norm
  if n.den == 0 || n.num == 0 then 0 else (base * n.num + n.den - 1) / n.den

/-- m. 560-561 bakımından tek bir saklı pay birimi: eş, altsoy kolu, ana veya baba kolu. -/
structure ReservedUnit where
  ref      : Option HeirRef
  reserved : Frac
  legal    : Frac

/-- Altsoy kolları (listede sıra numarasıyla). -/
def childUnits (reserved legal : Frac) : Nat → List ChildRoot → List ReservedUnit
  | _, [] => []
  | i, c :: cs =>
    let rest := childUnits reserved legal (i + 1) cs
    if c.isActive then
      { ref := if c.status.takesDirectly then some (.child i) else none, reserved := reserved, legal := legal } :: rest
    else rest

def reservedUnits (tree : SuccessionTreeInput) (s : SuccessionSharesResult) : List ReservedUnit :=
  let per : Frac := ⟨1, if s.activeChildBranches == 0 then 1 else s.activeChildBranches⟩
  let parent (p : ParentRoot) (h : HeirRef) (res legal : Frac) : ReservedUnit :=
    if p.status.takesDirectly then { ref := some h, reserved := res, legal := legal }
    else { ref := none, reserved := res, legal := directSiblingPortion p legal }
  { ref := some .spouse, reserved := s.spouseReserved, legal := s.spouseLegal } ::
  parent tree.secondMother .mother s.secondMotherReserved s.secondMotherLegal ::
  parent tree.secondFather .father s.secondFatherReserved s.secondFatherLegal ::
  childUnits (Frac.mul s.firstZumreTotalRes per) (Frac.mul s.firstZumreTotalLegal per) 0 tree.firstZumre

/-- Bir mirasçının saklı pay tutarı (saklı payı yoksa 0). -/
def reservedAmountOf (units : List ReservedUnit) (base : Nat) (h : HeirRef) : Nat :=
  match units.find? (fun u => u.ref == some h) with
  | some u => reservedCeil base u.reserved
  | none => 0

/-- Bir mirasçı lehine (fonlanan) vasiyetlerin toplamı. -/
def legaciesTo (h : HeirRef) : List (Option HeirRef) → List DispositionItem → Nat
  | b :: bs, x :: xs => (if b == some h then x.amount else 0) + legaciesTo h bs xs
  | _, _ => 0

/-- m. 560: her birimin karşılığını alamadığı saklı pay (kalan terekeden yasal payı + lehine vasiyet). -/
def individualShortfall (base residue : Nat) (bens : List (Option HeirRef)) (funded : List DispositionItem)
    (u : ReservedUnit) : Nat :=
  let fromResidue := if u.legal.den == 0 then 0 else residue * u.legal.num / u.legal.den
  let fromWills := match u.ref with
    | some h => legaciesTo h bens funded
    | none => 0
  reservedCeil base u.reserved - (fromResidue + fromWills)

/-- `exposeM561` yardımcı taraması: `seen h`, `h` lehine şimdiye dek işlenen vasiyet toplamıdır. -/
def exposeM561Go (room tot : HeirRef → Nat) :
    (HeirRef → Nat) → List (Option HeirRef) → List DispositionItem → List DispositionItem
  | _, _, [] => []
  | _, [], x :: xs => x :: xs
  | seen, none :: bs, x :: xs => x :: exposeM561Go room tot seen bs xs
  | seen, some h :: bs, x :: xs =>
    let prot := Nat.min (room h) (tot h)
    let share := prot * (seen h + x.amount) / tot h - prot * seen h / tot h
    { x with amount := x.amount - share } ::
      exposeM561Go room tot (fun g => if g = h then seen g + x.amount else seen g) bs xs

/-- m. 561 & m. 563: saklı pay sahibi mirasçı lehine vasiyetlerde mirasçının saklı payı kadarı korunur
    ve koruma o kişiye yapılan vasiyetlere tutarlarıyla orantılı dağıtılır; yalnız aşan kısım tenkise
    açıktır. Sonuç vasiyetlerin listedeki sırasına (yuvarlama birimi dışında) bağlı değildir. -/
def exposeM561 (room : HeirRef → Nat) (bens : List (Option HeirRef)) (xs : List DispositionItem) :
    List DispositionItem :=
  exposeM561Go room (fun h => legaciesTo h bens xs) (fun _ => 0) bens xs

theorem exposeM561Go_length (room tot seen : HeirRef → Nat) (bens : List (Option HeirRef))
    (xs : List DispositionItem) : (exposeM561Go room tot seen bens xs).length = xs.length := by
  induction xs generalizing seen bens with
  | nil => cases bens <;> simp [exposeM561Go]
  | cons x xs ih =>
    cases bens with
    | nil => simp [exposeM561Go]
    | cons b bs => cases b <;> simp [exposeM561Go, ih]

theorem exposeM561_length (room : HeirRef → Nat) (bens : List (Option HeirRef)) (xs : List DispositionItem) :
    (exposeM561 room bens xs).length = xs.length :=
  exposeM561Go_length _ _ _ _ _

/-- Verilen miras tablosu üzerinde iki aşamalı tenkis (ölüm tarihi seçimi `computeTenkis`'te). -/
def computeTenkisWith (shares : SuccessionSharesResult) (inp : TenkisInput) : TenkisResult :=
  let netEstate := inp.grossAssets - inp.debtsAndExpenses
  let privWills := inp.dispositions.filter (fun d => d.kind == .willPrivate)
  let privGifts := inp.dispositions.filter (fun d => d.kind == .giftPrivate)
  let pubWills  := inp.dispositions.filter (fun d => d.kind == .willPublic)
  let pubGifts  := inp.dispositions.filter (fun d => d.kind == .giftPublic)
  let interVivosSum := sumAmounts privGifts + sumAmounts pubGifts
  let willsSum := sumAmounts privWills + sumAmounts pubWills
  -- TMK m. 507/2 & m. 508: borç indirimi ve bağış eklemesi tek hesap terekesinde birleşir
  let baseEstate := (inp.grossAssets + interVivosSum) - inp.debtsAndExpenses
  let totalReservedAmt := reservedCeil baseEstate shares.totalReserved
  let disposableAmt := baseEstate - totalReservedAmt
  let totalDisp := willsSum + interVivosSum

  -- 1. Aşama (TMK m. 519): Tereke mevcudunu aşan vasiyetler yalnız vasiyetlerden orantılı düşülür
  let unfundedWillExcess := willsSum - netEstate
  let allWills := privWills ++ pubWills
  let (m519AllEntries, cutM519, _) := abateGroupProportional allWills unfundedWillExcess
  let m519PrivEntries := m519AllEntries.take privWills.length
  let m519PubEntries  := m519AllEntries.drop privWills.length
  let fundedPrivWills : List DispositionItem := m519PrivEntries.map fun e =>
    { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey }
  let remPubWills : List DispositionItem := m519PubEntries.map fun e =>
    { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey }

  -- 2. Aşama (TMK m. 560-561 & m. 570): saklı pay açığı (<= totalReservedAmt) 4 katmanda tenkis edilir.
  -- Saklı pay sahibi lehine vasiyet yoksa açık toplu formüldür; varsa her mirasçının alamadığı
  -- saklı payın toplamı esas alınır ve tasarruf nisabı aşımıyla sınırlanır. Bu toplu üst sınır bir
  -- yorumdur (m. 560/2 ve m. 647 ayrımı); onu genel olarak doğrulayan bir karar saptanmamıştır.
  let netEstateForHeirs := netEstate - willsSum
  let units := reservedUnits inp.tree shares
  let bens := privWills.map (·.beneficiary)
  let aggregateDeficit := totalReservedAmt - netEstateForHeirs
  let reservedBeneficiary := bens.any fun b =>
    match b with
    | some h => decide (0 < reservedAmountOf units baseEstate h)
    | none => false
  let pureReservedDeficit :=
    if reservedBeneficiary then
      Nat.min aggregateDeficit
        ((units.map (individualShortfall baseEstate netEstateForHeirs bens fundedPrivWills)).foldl (· + ·) 0)
    else aggregateDeficit
  let remPrivWills := exposeM561 (reservedAmountOf units baseEstate) bens fundedPrivWills

  let (e1Raw, cut1, rem1) := abateGroupProportional remPrivWills pureReservedDeficit
  let (e2,    cut2, rem2) := abateGiftsNewestFirst  privGifts    rem1
  let (e3Raw, cut3, rem3) := abateGroupProportional remPubWills  rem2
  let (e4,    cut4, _)    := abateGiftsNewestFirst  pubGifts     rem3

  let e1 := mergeWillEntries m519PrivEntries e1Raw
  let e3 := mergeWillEntries m519PubEntries  e3Raw
  let totM560 := cut1 + cut2 + cut3 + cut4

  { shares := shares
  , netEstate := netEstate
  , subjectInterVivosAdded := interVivosSum
  , calculationBaseEstate := baseEstate
  , totalReservedAmount := totalReservedAmt
  , disposableAmount := disposableAmt
  , totalDispositions := totalDisp
  , unfundedWillExcess := unfundedWillExcess
  , pureReservedDeficit := pureReservedDeficit
  , violationDeficit := pureReservedDeficit
  , totalAbatedM519 := cutM519
  , totalAbated := totM560
  , totalReduction := cutM519 + totM560
  , abatedFromPrivateWills := cut1
  , abatedFromPrivateGifts := cut2
  , abatedFromPublicWills := cut3
  , abatedFromPublicGifts := cut4
  , entries := e1 ++ e2 ++ e3 ++ e4
  , abatablePrivateWills := sumAmounts remPrivWills
  , calculationBaseIfNetFlooredFirst :=
      if netEstate + interVivosSum == baseEstate then none else some (netEstate + interVivosSum)
  , tenkisApplicable :=
      shares.outcomeKind != .insolvencyLiquidationM612 && shares.outcomeKind != .deathDateNotCovered
  , timeLimitNote := tenkisTimeLimitNote }

/-- TMK m. 507-508, m. 519, m. 560-571 tenkis hesaplayıcısı:
    - Saklı pay rejimi ölüm tarihine göre seçilir (4722 m. 17); 01.01.2002 öncesi ölümde hesap
      yapılmaz (`deathDateNotCovered`).
    - 1. Aşama (TMK m. 519): Ölüm anı net terekesini aşan vasiyet borçları (`unfundedWillExcess`)
      yalnız vasiyetlerden orantılı indirilir; böylece fonlanan vasiyetler asla `netEstate`'i aşmaz.
    - 2. Aşama (TMK m. 560, m. 561 & m. 570): `pureReservedDeficit <= totalReservedAmt`; aktifin
      karşılamadığı borç açığı veya m. 519 fazlası saklı pay tenkisine karışmaz. -/
def computeTenkis (inp : TenkisInput) : TenkisResult :=
  match versionAtDeath? inp.deathDate with
  | some ver => computeTenkisWith (computeSuccessionTreeAt ver inp.tree) inp
  | none => computeTenkisWith notCoveredShares { inp with dispositions := [] }

/-! ### Evrensel Miras ve Tenkis Teoremleri (Sıfır `sorry`) -/

private theorem splitThirdZumre_sum (sp : Bool) (tot : Frac)
    (a1 a2 b1 b2 : GrandparentRoot)
    (hAny : (a1.isActive sp || a2.isActive sp || b1.isActive sp || b2.isActive sp) = true)
    (hTot : tot = ⟨1, 4⟩ ∨ tot = ⟨1, 1⟩) :
    let r := splitThirdZumre sp tot a1 a2 b1 b2
    Frac.add (Frac.add r.1 r.2.1) (Frac.add r.2.2.1 r.2.2.2) = tot := by
  unfold splitThirdZumre
  rcases hTot with rfl | rfl <;>
    cases h1 : a1.isActive sp <;> cases h2 : a2.isActive sp <;>
    cases h3 : b1.isActive sp <;> cases h4 : b2.isActive sp <;>
    simp_all <;> decide

/-- 1. Pay korunumu teoremi: İflas tasfiyesi (m. 612) dışındaki her durumda eş + 1. zümre +
    2. zümre (anne+baba) + 3. zümre (4 büyükanne/büyükbaba kökü) + Devlet payları tam `1/1`'dir. -/
theorem succession_tree_shares_sum_to_one (inp : SuccessionTreeInput)
    (hNotInsolv : (computeSuccessionTree inp).outcomeKind ≠ .insolvencyLiquidationM612) :
    let r := computeSuccessionTree inp
    Frac.add
      (Frac.add r.spouseLegal r.firstZumreTotalLegal)
      (Frac.add
        (Frac.add r.secondMotherLegal r.secondFatherLegal)
        (Frac.add
          (Frac.add (Frac.add r.thirdMatGmLegal r.thirdMatGfLegal)
                    (Frac.add r.thirdPatGmLegal r.thirdPatGfLegal))
          r.stateLegal)) = Frac.one := by
  unfold computeSuccessionTree at *
  by_cases h1 : (isAllFirstZumreNearestRenounced inp.firstZumre && !(inp.spouse == .alive)) = true
  · simp [h1] at hNotInsolv
  · by_cases h2 : (isAllFirstZumreNearestRenounced inp.firstZumre && (inp.spouse == .alive)) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; decide
    · by_cases h3 : inp.firstZumre.any ChildRoot.nearestHeirAccepted = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        cases hSp : (inp.spouse == .alive) <;> decide
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (isAllSecondZumreNearestRenounced inp.secondMother inp.secondFather && !(inp.spouse == .alive)) = true
        · simp [h1, h2, h3, h4] at hNotInsolv
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (inp.secondMother.isActive || inp.secondFather.isActive) = true
          · simp only [h5, ↓reduceIte]
            cases hSp : (inp.spouse == .alive) <;>
              cases hM : inp.secondMother.isActive <;>
              cases hF : inp.secondFather.isActive <;>
              simp_all <;> decide
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            let spOpen := inp.spouse == .alive || inp.spouse == .renounced
            by_cases h6 : (!(inp.thirdMatGrandmother.nearestAccepted spOpen ||
                             inp.thirdMatGrandfather.nearestAccepted spOpen ||
                             inp.thirdPatGrandmother.nearestAccepted spOpen ||
                             inp.thirdPatGrandfather.nearestAccepted spOpen) &&
                           !(inp.spouse == .alive) &&
                           (inp.thirdMatGrandmother.isRenounced ||
                            inp.thirdMatGrandfather.isRenounced ||
                            inp.thirdPatGrandmother.isRenounced ||
                            inp.thirdPatGrandfather.isRenounced ||
                            inp.spouse == .renounced)) = true
            · exfalso
              dsimp only [spOpen] at h6
              dsimp only at hNotInsolv
              simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte] at hNotInsolv
              exact hNotInsolv rfl
            · dsimp only [spOpen] at h6
              simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (inp.thirdMatGrandmother.isActive (inp.spouse == .alive) ||
                             inp.thirdMatGrandfather.isActive (inp.spouse == .alive) ||
                             inp.thirdPatGrandmother.isActive (inp.spouse == .alive) ||
                             inp.thirdPatGrandfather.isActive (inp.spouse == .alive)) = true
              · simp only [h7, ↓reduceIte]
                cases hSp : (inp.spouse == .alive)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hSum := splitThirdZumre_sum false ⟨1, 1⟩
                    inp.thirdMatGrandmother inp.thirdMatGrandfather
                    inp.thirdPatGrandmother inp.thirdPatGrandfather (by simpa [hSp] using h7) (Or.inr rfl)
                  dsimp only at hSum
                  rw [hSum]; decide
                · simp only [↓reduceIte]
                  have hSum := splitThirdZumre_sum true ⟨1, 4⟩
                    inp.thirdMatGrandmother inp.thirdMatGrandfather
                    inp.thirdPatGrandmother inp.thirdPatGrandfather (by simpa [hSp] using h7) (Or.inl rfl)
                  dsimp only at hSum
                  rw [hSum]; decide
              · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                cases (inp.spouse == .alive) <;> decide

/-- 2. Saklı pay sınırı teoremi: Herhangi bir aile girdisinde `totalReserved ≤ 1`
    ve `totalReserved + disposablePortion = 1`'dir. -/
theorem succession_reserved_plus_disposable_eq_one (inp : SuccessionTreeInput) :
    let r := computeSuccessionTree inp
    Frac.le r.totalReserved Frac.one ∧ Frac.add r.totalReserved r.disposablePortion = Frac.one := by
  unfold computeSuccessionTree
  dsimp only
  by_cases h1 : (isAllFirstZumreNearestRenounced inp.firstZumre && !(inp.spouse == .alive)) = true
  · simp only [h1, ↓reduceIte, Frac.le, Frac.one, Frac.zero, Frac.add, Frac.norm]; decide
  · by_cases h2 : (isAllFirstZumreNearestRenounced inp.firstZumre && (inp.spouse == .alive)) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Frac.le, Frac.one, Frac.zero, Frac.add, Frac.sub, Frac.norm]; decide
    · by_cases h3 : inp.firstZumre.any ChildRoot.nearestHeirAccepted = true
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        cases (inp.spouse == .alive) <;>
          (dsimp only [Frac.le, Frac.one, Frac.zero, Frac.add, Frac.sub, Frac.mul, Frac.norm]; decide)
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (isAllSecondZumreNearestRenounced inp.secondMother inp.secondFather && !(inp.spouse == .alive)) = true
        · simp only [h4, ↓reduceIte, Frac.le, Frac.one, Frac.zero, Frac.add, Frac.norm]; decide
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (inp.secondMother.isActive || inp.secondFather.isActive) = true
          · simp only [h5, ↓reduceIte]
            cases (inp.spouse == .alive) <;>
              cases hM : inp.secondMother.isActive <;>
              cases hF : inp.secondFather.isActive <;>
              cases inp.secondMother.hasReservedShare <;>
              cases inp.secondFather.hasReservedShare <;>
              first
              | (dsimp only [Frac.le, Frac.one, Frac.zero, Frac.add, Frac.sub, Frac.mul, Frac.norm]; decide)
              | (simp [hM, hF] at h5)
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            let spOpen := inp.spouse == .alive || inp.spouse == .renounced
            by_cases h6 : (!(inp.thirdMatGrandmother.nearestAccepted spOpen ||
                             inp.thirdMatGrandfather.nearestAccepted spOpen ||
                             inp.thirdPatGrandmother.nearestAccepted spOpen ||
                             inp.thirdPatGrandfather.nearestAccepted spOpen) &&
                           !(inp.spouse == .alive) &&
                           (inp.thirdMatGrandmother.isRenounced ||
                            inp.thirdMatGrandfather.isRenounced ||
                            inp.thirdPatGrandmother.isRenounced ||
                            inp.thirdPatGrandfather.isRenounced ||
                            inp.spouse == .renounced)) = true
            · dsimp only [spOpen] at h6
              simp only [h6, ↓reduceIte, Frac.le, Frac.one, Frac.zero, Frac.add, Frac.norm]; decide
            · dsimp only [spOpen] at h6
              simp only [h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (inp.thirdMatGrandmother.isActive (inp.spouse == .alive) ||
                             inp.thirdMatGrandfather.isActive (inp.spouse == .alive) ||
                             inp.thirdPatGrandmother.isActive (inp.spouse == .alive) ||
                             inp.thirdPatGrandfather.isActive (inp.spouse == .alive)) = true
              · simp only [h7, ↓reduceIte]
                cases (inp.spouse == .alive) <;>
                  (dsimp only [Frac.le, Frac.one, Frac.zero, Frac.add, Frac.sub, Frac.mul, Frac.norm]; decide)
              · simp only [h7, Bool.false_eq_true, ↓reduceIte]
                cases (inp.spouse == .alive) <;>
                  (dsimp only [Frac.le, Frac.one, Frac.zero, Frac.add, Frac.sub, Frac.norm]; decide)

/-- 3. TMK m. 528/3 vs m. 611/511/579 teoremi: Sözleşmede aksi öngörülmedikçe ivazlı feragat
    altsoyun halefiyetini keser, oysa aksi sözleşme varsa veya ret/ıskat/yoksunluk/ivazsız
    feragat söz konusuysa altsoy halefiyetle mirasçı olabilir. -/
theorem waived_for_value_cuts_descendants_unlike_renunciation :
    ({ status := .waivedForValue, contractPreservesDescendants := false } : ChildRoot).allowsRep = false ∧
    ({ status := .waivedForValue, contractPreservesDescendants := true } : ChildRoot).allowsRep = true ∧
    ({ status := .renounced } : ChildRoot).allowsRep = true ∧
    ({ status := .disinherited } : ChildRoot).allowsRep = true ∧
    ({ status := .unworthy } : ChildRoot).allowsRep = true ∧
    ({ status := .waivedGratuitous } : ChildRoot).allowsRep = true := by
  decide

/-- 4. Genel TMK m. 613 teoremi (keyfi uzunlukta çocuk listesi ve torun sayısı için).
    m. 613 "altsoyun tamamı" der; torunlar bulunsa da payın eşe geçtiği sonuç içtihattaki okumadır.
    Sağ kalan eş varken açılışta çağrılan 1. zümre mirasçılarının tamamı mirası reddederse
    (reddeden çocukların sağ torunları bulunsa ve 2. zümre sağ olsa bile) miras 2. zümreye
    veya torunlara geçmez, tamamı eşe (`1/1`, saklı pay `3/4`) geçer. -/
theorem m613_all_descendants_renounce_goes_to_spouse
    (children : List ChildRoot) (m f : ParentRoot)
    (hNoAcc : children.any ChildRoot.nearestHeirAccepted = false)
    (hSomeRen : children.any ChildRoot.nearestHeirRenounced = true) :
    let res := computeSuccessionTree {
      spouse := .alive,
      firstZumre := children,
      secondMother := m,
      secondFather := f
    }
    res.outcomeKind = .spouseTakesAllM613 ∧
    res.spouseLegal = ⟨1, 1⟩ ∧
    res.spouseReserved = ⟨3, 4⟩ ∧
    res.secondMotherLegal = Frac.zero ∧
    res.secondFatherLegal = Frac.zero := by
  simp [computeSuccessionTree, isAllFirstZumreNearestRenounced, hNoAcc, hSomeRen]

/-- 5. TMK m. 499/3 ve m. 497/5 kuzen dışlama teoremi: 3. zümrede yalnız kuzen varsa,
    eş yokken kuzen `1/1` alır; eş varken kuzen `0` ve eş `1/1` (saklı pay `3/4`) alır. -/
theorem m499_3_cousins_excluded_when_spouse_alive (n : Nat) (hn : n > 0) :
    let withSpouse := computeSuccessionTree {
      spouse := .alive, thirdMatGrandmother := .cousinsOnly n
    }
    let noSpouse := computeSuccessionTree {
      spouse := .none, thirdMatGrandmother := .cousinsOnly n
    }
    withSpouse.outcomeKind = .spouseOnly ∧ withSpouse.spouseLegal = ⟨1, 1⟩ ∧ withSpouse.thirdTotalLegal = Frac.zero ∧
    noSpouse.outcomeKind = .normalThirdZumre ∧ noSpouse.thirdTotalLegal = ⟨1, 1⟩ ∧ noSpouse.thirdMatGmLegal = ⟨1, 1⟩ := by
  have hPos : (n > 0) = true := by simp [hn]
  simp [computeSuccessionTree, isAllFirstZumreNearestRenounced, isAllSecondZumreNearestRenounced,
        ParentRoot.nearestHeirAccepted, ParentRoot.nearestHeirRenounced, ParentRoot.isActive, ParentRoot.allowsRep,
        GrandparentRoot.nearestAccepted, GrandparentRoot.isActive, GrandparentRoot.isRenounced, splitThirdZumre,
        HeirStatus.takesDirectly, HeirStatus.allowsRepresentation, hPos]

private theorem sumAbated_append (a b : List AbatementEntry) :
    sumAbated (a ++ b) = sumAbated a + sumAbated b := by
  induction a with
  | nil => simp [sumAbated]
  | cons x xs ih => simp [sumAbated, ih, Nat.add_assoc]

private theorem sumAbated_distribute_zero (items : List DispositionItem) (total : Nat) :
    sumAbated (distributeProportionalLoop items 0 total 0) = 0 := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    unfold distributeProportionalLoop
    simp [sumAbated, ih]

private theorem sumAbated_distribute_full (items : List DispositionItem) (target total acc : Nat)
    (hTotPos : total > 0) (hGe : target ≥ total) :
    sumAbated (distributeProportionalLoop items target total acc) = sumAmounts items := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    unfold distributeProportionalLoop
    have hNZ : (total == 0 || target == 0) = false := by
      have ht : target > 0 := by omega
      simp [Nat.ne_of_gt hTotPos, Nat.ne_of_gt ht]
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte, hGe, sumAbated, sumAmounts, ih]

private theorem sumAbated_distribute_partial (items : List DispositionItem) (target total acc : Nat)
    (hTotPos : total > 0) (hTarPos : target > 0) (hLt : target < total) (hAcc : acc < total) :
    sumAbated (distributeProportionalLoop items target total acc) =
      (sumAmounts items * target + acc) / total := by
  induction items generalizing acc with
  | nil =>
    simp [distributeProportionalLoop, sumAbated, sumAmounts, Nat.div_eq_of_lt hAcc]
  | cons x xs ih =>
    unfold distributeProportionalLoop
    have hNZ : (total == 0 || target == 0) = false := by
      simp [Nat.ne_of_gt hTotPos, Nat.ne_of_gt hTarPos]
    have hNotGe : ¬(target ≥ total) := by omega
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte, hNotGe, sumAbated, sumAmounts]
    have hqLe : (x.amount * target + acc) / total ≤ x.amount := by
      rw [Nat.div_le_iff_le_mul_add_pred hTotPos]
      have hMul : x.amount * target ≤ x.amount * total := Nat.mul_le_mul_left x.amount (Nat.le_of_lt hLt)
      rw [Nat.mul_comm total x.amount]
      omega
    have hMinEq : Nat.min x.amount ((x.amount * target + acc) / total) = (x.amount * target + acc) / total := by
      simp only [Nat.min_def]
      split <;> omega
    rw [hMinEq]
    have hRemLt : (x.amount * target + acc) % total < total := Nat.mod_lt _ hTotPos
    rw [ih ((x.amount * target + acc) % total) hRemLt]
    have hDivMod : total * ((x.amount * target + acc) / total) + (x.amount * target + acc) % total =
        x.amount * target + acc := Nat.div_add_mod (x.amount * target + acc) total
    have hStep : (x.amount * target + acc) / total +
        (sumAmounts xs * target + (x.amount * target + acc) % total) / total =
        ((sumAmounts xs * target + (x.amount * target + acc) % total) +
          total * ((x.amount * target + acc) / total)) / total := by
      rw [Nat.add_mul_div_left _ _ hTotPos, Nat.add_comm]
    rw [hStep]
    congr 1
    rw [Nat.add_mul]
    omega

private theorem sumAbated_abateGroupProportional (items : List DispositionItem) (deficit : Nat) :
    sumAbated (abateGroupProportional items deficit).1 = (abateGroupProportional items deficit).2.1 := by
  unfold abateGroupProportional
  dsimp only
  by_cases hTot : sumAmounts items = 0
  · have hMin0 : Nat.min deficit 0 = 0 := by simp
    simp only [hTot, hMin0]
    exact sumAbated_distribute_zero items 0
  · have hTotPos : sumAmounts items > 0 := Nat.zero_lt_of_ne_zero hTot
    by_cases hDef : deficit = 0
    · have hMin0 : Nat.min 0 (sumAmounts items) = 0 := by simp
      simp only [hDef, hMin0]
      exact sumAbated_distribute_zero items (sumAmounts items)
    · have hDefPos : deficit > 0 := Nat.zero_lt_of_ne_zero hDef
      by_cases hLt : deficit < sumAmounts items
      · have hMin : Nat.min deficit (sumAmounts items) = deficit := by simp only [Nat.min_def]; split <;> omega
        rw [hMin]
        rw [sumAbated_distribute_partial items deficit (sumAmounts items) 0 hTotPos hDefPos hLt hTotPos]
        rw [Nat.add_zero, Nat.mul_div_cancel_left deficit hTotPos]
      · have hGe : deficit ≥ sumAmounts items := by omega
        have hMin : Nat.min deficit (sumAmounts items) = sumAmounts items := by simp only [Nat.min_def]; split <;> omega
        rw [hMin]
        exact sumAbated_distribute_full items (sumAmounts items) (sumAmounts items) 0 hTotPos (Nat.le_refl _)

private theorem sumAmounts_insertGiftDesc (x : DispositionItem) (xs : List DispositionItem) :
    sumAmounts (insertGiftDesc x xs) = x.amount + sumAmounts xs := by
  induction xs with
  | nil => simp [insertGiftDesc, sumAmounts]
  | cons y ys ih =>
    unfold insertGiftDesc
    split
    · simp [sumAmounts]
    · simp [sumAmounts, ih]; omega

private theorem sumAmounts_sortGiftsNewestFirst (xs : List DispositionItem) :
    sumAmounts (sortGiftsNewestFirst xs) = sumAmounts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [sortGiftsNewestFirst, sumAmounts_insertGiftDesc, sumAmounts, ih]

private theorem foldl_sumAmounts_shift (l : List (List DispositionItem)) (a b : Nat) :
    l.foldl (fun acc grp => acc + sumAmounts grp) (a + b) =
    a + l.foldl (fun acc grp => acc + sumAmounts grp) b := by
  induction l generalizing a b with
  | nil => simp
  | cons z zs ihz =>
    simp only [List.foldl_cons]
    rw [Nat.add_assoc, ihz]

private theorem sumAmounts_groupByDateDesc (xs : List DispositionItem) :
    (groupByDateDesc xs).foldl (fun acc g => acc + sumAmounts g) 0 = sumAmounts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [groupByDateDesc, sumAmounts]
    cases hG : groupByDateDesc xs with
    | nil =>
      rw [hG] at ih
      simp [sumAmounts] at ih ⊢
      omega
    | cons g gs =>
      rw [hG] at ih
      cases g with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.foldl_cons, sumAmounts, Nat.zero_add, Nat.add_zero] at ih ⊢
        have hS := foldl_sumAmounts_shift gs x.amount 0
        rw [Nat.add_zero] at hS
        rw [hS, ih]
      | cons y ys =>
        by_cases hEqD : (x.dateKey == y.dateKey) = true
        · simp only [hEqD, ↓reduceIte, List.foldl_cons, sumAmounts, Nat.zero_add] at ih ⊢
          rw [foldl_sumAmounts_shift gs x.amount (y.amount + sumAmounts ys), ih]
        · simp only [hEqD, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, sumAmounts, Nat.zero_add, Nat.add_zero] at ih ⊢
          rw [foldl_sumAmounts_shift gs x.amount (y.amount + sumAmounts ys), ih]

private theorem nat_min_add_min (d a b : Nat) :
    Nat.min d a + Nat.min (d - Nat.min d a) b = Nat.min d (a + b) := by
  simp only [Nat.min_def]
  repeat (first | omega | split)

private theorem abateGiftBlocks_spec (blocks : List (List DispositionItem)) (deficit : Nat) :
    let res := abateGiftBlocks blocks deficit
    let blkSum := blocks.foldl (fun acc g => acc + sumAmounts g) 0
    res.2.1 = Nat.min deficit blkSum ∧ res.2.2 = deficit - res.2.1 ∧ sumAbated res.1 = res.2.1 := by
  induction blocks generalizing deficit with
  | nil =>
    simp [abateGiftBlocks, sumAbated]
  | cons b bs ih =>
    simp only [abateGiftBlocks, List.foldl_cons, Nat.zero_add]
    have hShift := foldl_sumAmounts_shift bs (sumAmounts b) 0
    rw [Nat.add_zero] at hShift
    rw [hShift]
    have hGrp := sumAbated_abateGroupProportional b deficit
    have hRec := ih (abateGroupProportional b deficit).2.2
    dsimp only at hRec ⊢
    rcases hRec with ⟨hCut2, hRem2, hSum2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [abateGroupProportional] at hCut2 ⊢
      rw [hCut2]
      exact nat_min_add_min deficit (sumAmounts b) _
    · simp only [abateGroupProportional] at hCut2 hRem2 ⊢
      rw [hRem2, hCut2]
      exact Nat.sub_sub deficit (Nat.min deficit (sumAmounts b)) _
    · rw [sumAbated_append, hGrp, hSum2]

private theorem abateFourTiers_exact (pw pg uw ug : List DispositionItem) (deficit : Nat) :
    let (e1, cut1, rem1) := abateGroupProportional pw deficit
    let (e2, cut2, rem2) := abateGiftsNewestFirst  pg rem1
    let (e3, cut3, rem3) := abateGroupProportional uw rem2
    let (e4, cut4, _)    := abateGiftsNewestFirst  ug rem3
    cut1 + cut2 + cut3 + cut4 = Nat.min deficit (sumAmounts pw + sumAmounts pg + sumAmounts uw + sumAmounts ug) ∧
    sumAbated (e1 ++ e2 ++ e3 ++ e4) = cut1 + cut2 + cut3 + cut4 ∧
    (deficit ≤ sumAmounts pw → cut2 = 0 ∧ cut3 = 0 ∧ cut4 = 0) ∧
    (deficit ≤ sumAmounts pw + sumAmounts pg → cut3 = 0 ∧ cut4 = 0) := by
  dsimp only [abateGiftsNewestFirst]
  have hS1 := sumAbated_abateGroupProportional pw deficit
  have hG1 := abateGiftBlocks_spec (groupByDateDesc (sortGiftsNewestFirst pg)) (abateGroupProportional pw deficit).2.2
  rw [sumAmounts_groupByDateDesc, sumAmounts_sortGiftsNewestFirst] at hG1
  dsimp only at hG1
  rcases hG1 with ⟨hc2, hr2, hS2⟩
  have hS3 := sumAbated_abateGroupProportional uw
    (abateGiftBlocks (groupByDateDesc (sortGiftsNewestFirst pg)) (abateGroupProportional pw deficit).2.2).2.2
  have hG2 := abateGiftBlocks_spec (groupByDateDesc (sortGiftsNewestFirst ug))
    (abateGroupProportional uw (abateGiftBlocks (groupByDateDesc (sortGiftsNewestFirst pg)) (abateGroupProportional pw deficit).2.2).2.2).2.2
  rw [sumAmounts_groupByDateDesc, sumAmounts_sortGiftsNewestFirst] at hG2
  dsimp only at hG2
  rcases hG2 with ⟨hc4, _, hS4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [abateGroupProportional] at hc2 hr2 hc4 ⊢
    rw [hc4, hr2, hc2]
    simp only [Nat.min_def]
    repeat (first | omega | split)
  · rw [sumAbated_append, sumAbated_append, sumAbated_append, hS1, hS2, hS3, hS4]
  · intro h
    simp only [abateGroupProportional] at hc2 hr2 hc4 ⊢
    rw [hc4, hr2, hc2]
    simp only [Nat.min_def]
    repeat (first | omega | split)
  · intro h
    simp only [abateGroupProportional] at hc2 hr2 hc4 ⊢
    rw [hc4, hr2, hc2]
    simp only [Nat.min_def]
    repeat (first | omega | split)

private theorem sumAbatedM519_append (a b : List AbatementEntry) :
    sumAbatedM519 (a ++ b) = sumAbatedM519 a + sumAbatedM519 b := by
  induction a with
  | nil => simp [sumAbatedM519]
  | cons x xs ih => simp [sumAbatedM519, ih, Nat.add_assoc]

private theorem sumAbatedM560_append (a b : List AbatementEntry) :
    sumAbatedM560 (a ++ b) = sumAbatedM560 a + sumAbatedM560 b := by
  induction a with
  | nil => simp [sumAbatedM560]
  | cons x xs ih => simp [sumAbatedM560, ih, Nat.add_assoc]

private theorem sumAmounts_append (a b : List DispositionItem) :
    sumAmounts (a ++ b) = sumAmounts a + sumAmounts b := by
  induction a with
  | nil => simp [sumAmounts]
  | cons x xs ih => simp [sumAmounts, ih, Nat.add_assoc]

private theorem distributeProportionalLoop_length (items : List DispositionItem) (target total acc : Nat) :
    (distributeProportionalLoop items target total acc).length = items.length := by
  induction items generalizing target acc with
  | nil => rfl
  | cons x xs ih =>
    unfold distributeProportionalLoop
    split
    · simp [ih]
    · split <;> simp [ih]

private theorem distributeProportionalLoop_m519_zero (items : List DispositionItem) (target total acc : Nat) :
    sumAbatedM519 (distributeProportionalLoop items target total acc) = 0 := by
  induction items generalizing target acc with
  | nil => rfl
  | cons x xs ih =>
    unfold distributeProportionalLoop
    split
    · simp [sumAbatedM519, ih]
    · split <;> simp [sumAbatedM519, ih]

private theorem distributeProportionalLoop_m560_eq_abated (items : List DispositionItem) (target total acc : Nat) :
    sumAbatedM560 (distributeProportionalLoop items target total acc) =
    sumAbated (distributeProportionalLoop items target total acc) := by
  induction items generalizing target acc with
  | nil => rfl
  | cons x xs ih =>
    unfold distributeProportionalLoop
    split
    · simp [sumAbatedM560, sumAbated, ih]
    · split <;> simp [sumAbatedM560, sumAbated, ih]

private theorem abateGiftBlocks_m519_zero (blocks : List (List DispositionItem)) (deficit : Nat) :
    sumAbatedM519 (abateGiftBlocks blocks deficit).1 = 0 := by
  induction blocks generalizing deficit with
  | nil => rfl
  | cons blk rest ih =>
    simp only [abateGiftBlocks, abateGroupProportional, sumAbatedM519_append,
      distributeProportionalLoop_m519_zero, ih]

private theorem abateGiftBlocks_m560_eq_abated (blocks : List (List DispositionItem)) (deficit : Nat) :
    sumAbatedM560 (abateGiftBlocks blocks deficit).1 = sumAbated (abateGiftBlocks blocks deficit).1 := by
  induction blocks generalizing deficit with
  | nil => rfl
  | cons blk rest ih =>
    simp only [abateGiftBlocks, abateGroupProportional, sumAbatedM560_append, sumAbated_append,
      distributeProportionalLoop_m560_eq_abated, ih]

private theorem mergeWillEntries_sums (ws us : List AbatementEntry) (hLen : ws.length = us.length) :
    sumAbatedM519 (mergeWillEntries ws us) = sumAbated ws ∧
    sumAbatedM560 (mergeWillEntries ws us) = sumAbated us ∧
    sumAbated (mergeWillEntries ws us) = sumAbated ws + sumAbated us := by
  induction ws generalizing us with
  | nil =>
    cases us with
    | nil => simp [mergeWillEntries, sumAbatedM519, sumAbatedM560, sumAbated]
    | cons _ _ => simp at hLen
  | cons w ws ih =>
    cases us with
    | nil => simp at hLen
    | cons u us =>
      have hSub : ws.length = us.length := by simpa using hLen
      have hRec := ih us hSub
      simp only [mergeWillEntries, sumAbatedM519, sumAbatedM560, sumAbated]
      omega

private theorem twoStageAbate_exact (pw pg uw ug : List DispositionItem) (unfunded pureDef : Nat)
    (expose : List DispositionItem → List DispositionItem) (hExp : ∀ l, (expose l).length = l.length)
    (hUnf : unfunded ≤ sumAmounts (pw ++ uw)) :
    let (m519All, cutM519, _) := abateGroupProportional (pw ++ uw) unfunded
    let m519Priv := m519All.take pw.length
    let m519Pub  := m519All.drop pw.length
    let remPw := expose (m519Priv.map fun e => { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey })
    let remUw := m519Pub.map  fun e => { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey }
    let (e1Raw, cut1, rem1) := abateGroupProportional remPw pureDef
    let (e2,    cut2, rem2) := abateGiftsNewestFirst  pg    rem1
    let (e3Raw, cut3, rem3) := abateGroupProportional remUw rem2
    let (e4,    cut4, _)    := abateGiftsNewestFirst  ug    rem3
    let entries := mergeWillEntries m519Priv e1Raw ++ e2 ++ mergeWillEntries m519Pub e3Raw ++ e4
    cutM519 = unfunded ∧
    cut1 + cut2 + cut3 + cut4 = Nat.min pureDef (sumAmounts remPw + sumAmounts pg + sumAmounts remUw + sumAmounts ug) ∧
    sumAbatedM519 entries = cutM519 ∧
    sumAbatedM560 entries = cut1 + cut2 + cut3 + cut4 ∧
    sumAbated entries = cutM519 + (cut1 + cut2 + cut3 + cut4) := by
  dsimp only
  have hM519Eq := sumAbated_abateGroupProportional (pw ++ uw) unfunded
  have hCutM519 : (abateGroupProportional (pw ++ uw) unfunded).2.1 = unfunded := by
    simp only [abateGroupProportional]; exact Nat.min_eq_left hUnf
  have hSplitEq :
      (abateGroupProportional (pw ++ uw) unfunded).1.take pw.length ++
      (abateGroupProportional (pw ++ uw) unfunded).1.drop pw.length =
      (abateGroupProportional (pw ++ uw) unfunded).1 :=
    List.take_append_drop pw.length _
  have hM519Sum :
      sumAbated ((abateGroupProportional (pw ++ uw) unfunded).1.take pw.length) +
      sumAbated ((abateGroupProportional (pw ++ uw) unfunded).1.drop pw.length) =
      (abateGroupProportional (pw ++ uw) unfunded).2.1 := by
    rw [← sumAbated_append, hSplitEq]
    exact hM519Eq
  have hLen1 :
      ((abateGroupProportional (pw ++ uw) unfunded).1.take pw.length).length =
      (abateGroupProportional (expose (((abateGroupProportional (pw ++ uw) unfunded).1.take pw.length).map fun e =>
        { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey })) pureDef).1.length := by
    simp [abateGroupProportional, distributeProportionalLoop_length, hExp]
  have hLen3 :
      ((abateGroupProportional (pw ++ uw) unfunded).1.drop pw.length).length =
      (abateGroupProportional (((abateGroupProportional (pw ++ uw) unfunded).1.drop pw.length).map fun e =>
        { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey })
        (abateGiftsNewestFirst pg (abateGroupProportional
          (expose (((abateGroupProportional (pw ++ uw) unfunded).1.take pw.length).map fun e =>
            { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey })) pureDef).2.2).2.2).1.length := by
    simp [abateGroupProportional, distributeProportionalLoop_length]
  have hM1 := mergeWillEntries_sums _ _ hLen1
  have hM3 := mergeWillEntries_sums _ _ hLen3
  have hFour := abateFourTiers_exact
    (expose (((abateGroupProportional (pw ++ uw) unfunded).1.take pw.length).map fun e =>
      { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey }))
    pg
    (((abateGroupProportional (pw ++ uw) unfunded).1.drop pw.length).map fun e =>
      { id := e.id, kind := e.kind, amount := e.remaining, dateKey := e.dateKey })
    ug
    pureDef
  dsimp only at hFour
  have h4Sum := hFour.2.1
  simp only [sumAbated_append] at h4Sum
  refine ⟨hCutM519, hFour.1, ?_, ?_, ?_⟩
  · rw [sumAbatedM519_append, sumAbatedM519_append, sumAbatedM519_append, hM1.1, hM3.1]
    simp only [abateGiftsNewestFirst, abateGiftBlocks_m519_zero]
    omega
  · rw [sumAbatedM560_append, sumAbatedM560_append, sumAbatedM560_append, hM1.2.1, hM3.2.1]
    simp only [abateGiftsNewestFirst, abateGiftBlocks_m560_eq_abated] at h4Sum ⊢
    omega
  · rw [sumAbated_append, sumAbated_append, sumAbated_append, hM1.2.2, hM3.2.2, ← hM519Sum, ← h4Sum]
    ac_rfl

/-- 6. Tenkis kesin koruma, m. 519/m. 560 ayrımı ve satır toplamı eşitliği teoremi:
    - `pureReservedDeficit ≤ totalReservedAmount` (borç açığı asla saklı pay ihlaline eklenmez),
    - `totalAbatedM519 = unfundedWillExcess` ve `sumAbatedM519 entries = unfundedWillExcess` (m. 519 yalnız vasiyetlerden kesilir),
    - `sumAbatedM560 entries = totalAbated` ve `sumAbated entries = totalReduction = totalAbatedM519 + totalAbated`. -/
private theorem tenkisWith_exact_total_abated (shares : SuccessionSharesResult) (inp : TenkisInput) :
    let r := computeTenkisWith shares inp
    r.pureReservedDeficit ≤ r.totalReservedAmount ∧
    r.totalAbatedM519 = r.unfundedWillExcess ∧
    sumAbatedM519 r.entries = r.totalAbatedM519 ∧
    sumAbatedM560 r.entries = r.totalAbated ∧
    sumAbated r.entries = r.totalReduction := by
  have hUnf :
      (sumAmounts (inp.dispositions.filter fun d => d.kind == .willPrivate) +
       sumAmounts (inp.dispositions.filter fun d => d.kind == .willPublic)) -
      (inp.grossAssets - inp.debtsAndExpenses) ≤
      sumAmounts ((inp.dispositions.filter fun d => d.kind == .willPrivate) ++
                  (inp.dispositions.filter fun d => d.kind == .willPublic)) := by
    rw [sumAmounts_append]
    exact Nat.sub_le _ _
  have h := twoStageAbate_exact
    (inp.dispositions.filter fun d => d.kind == .willPrivate)
    (inp.dispositions.filter fun d => d.kind == .giftPrivate)
    (inp.dispositions.filter fun d => d.kind == .willPublic)
    (inp.dispositions.filter fun d => d.kind == .giftPublic)
    ((sumAmounts (inp.dispositions.filter fun d => d.kind == .willPrivate) +
      sumAmounts (inp.dispositions.filter fun d => d.kind == .willPublic)) -
     (inp.grossAssets - inp.debtsAndExpenses))
    (computeTenkisWith shares inp).pureReservedDeficit
    (exposeM561
      (reservedAmountOf (reservedUnits inp.tree shares)
        (computeTenkisWith shares inp).calculationBaseEstate)
      ((inp.dispositions.filter fun d => d.kind == .willPrivate).map (·.beneficiary)))
    (exposeM561_length _ _)
    hUnf
  refine ⟨?_, ?_⟩
  · unfold computeTenkisWith
    dsimp only
    split
    · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)
    · exact Nat.sub_le _ _
  · unfold computeTenkisWith at h ⊢
    dsimp only at h ⊢
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem tenkis_exact_total_abated (inp : TenkisInput) :
    let r := computeTenkis inp
    r.pureReservedDeficit ≤ r.totalReservedAmount ∧
    r.totalAbatedM519 = r.unfundedWillExcess ∧
    sumAbatedM519 r.entries = r.totalAbatedM519 ∧
    sumAbatedM560 r.entries = r.totalAbated ∧
    sumAbated r.entries = r.totalReduction := by
  unfold computeTenkis
  split <;> exact tenkisWith_exact_total_abated _ _

/-- 7. TMK m. 505/2 & m. 560/1 saklı pay yoksa sıfır tenkis teoremi:
    Saklı paylı mirasçı bulunmayan (veya hesaplanan saklı pay tutarı 0 olan) terekede
    vasiyet tutarı terekeyi aşsa bile m. 560 saklı pay tenkis açığı ve kesintisi kesinlikle `0`'dır. -/
private theorem tenkisWith_zero_when_no_reserved_heirs (shares : SuccessionSharesResult) (inp : TenkisInput)
    (hZeroRes : (computeTenkisWith shares inp).totalReservedAmount = 0) :
    let r := computeTenkisWith shares inp
    r.pureReservedDeficit = 0 ∧ r.violationDeficit = 0 ∧ r.totalAbated = 0 ∧ sumAbatedM560 r.entries = 0 := by
  have hEx := tenkisWith_exact_total_abated shares inp
  have hPure0 : (computeTenkisWith shares inp).pureReservedDeficit = 0 := by
    have hLe := hEx.1
    omega
  have hDef0 : (computeTenkisWith shares inp).violationDeficit = 0 := hPure0
  have hTot0 : (computeTenkisWith shares inp).totalAbated = 0 := by
    have hUnf :
        (sumAmounts (inp.dispositions.filter fun d => d.kind == .willPrivate) +
         sumAmounts (inp.dispositions.filter fun d => d.kind == .willPublic)) -
        (inp.grossAssets - inp.debtsAndExpenses) ≤
        sumAmounts ((inp.dispositions.filter fun d => d.kind == .willPrivate) ++
                    (inp.dispositions.filter fun d => d.kind == .willPublic)) := by
      rw [sumAmounts_append]
      exact Nat.sub_le _ _
    have h := twoStageAbate_exact
      (inp.dispositions.filter fun d => d.kind == .willPrivate)
      (inp.dispositions.filter fun d => d.kind == .giftPrivate)
      (inp.dispositions.filter fun d => d.kind == .willPublic)
      (inp.dispositions.filter fun d => d.kind == .giftPublic)
      ((sumAmounts (inp.dispositions.filter fun d => d.kind == .willPrivate) +
        sumAmounts (inp.dispositions.filter fun d => d.kind == .willPublic)) -
       (inp.grossAssets - inp.debtsAndExpenses))
      0
      (exposeM561
        (reservedAmountOf (reservedUnits inp.tree shares)
          (computeTenkisWith shares inp).calculationBaseEstate)
        ((inp.dispositions.filter fun d => d.kind == .willPrivate).map (·.beneficiary)))
      (exposeM561_length _ _)
      hUnf
    have hEq := h.2.1
    simp only [Nat.min_def, Nat.zero_le, ↓reduceIte] at hEq
    unfold computeTenkisWith at hPure0 ⊢
    dsimp only at hPure0 ⊢
    rw [hPure0]
    exact hEq
  exact ⟨hPure0, hDef0, hTot0, by rw [hEx.2.2.2.1, hTot0]⟩

theorem tenkis_zero_when_no_reserved_heirs (inp : TenkisInput)
    (hZeroRes : (computeTenkis inp).totalReservedAmount = 0) :
    let r := computeTenkis inp
    r.pureReservedDeficit = 0 ∧ r.violationDeficit = 0 ∧ r.totalAbated = 0 ∧ sumAbatedM560 r.entries = 0 := by
  unfold computeTenkis at hZeroRes ⊢
  split at hZeroRes <;> exact tenkisWith_zero_when_no_reserved_heirs _ _ hZeroRes

private theorem tenkisWith_wills_before_gifts (shares : SuccessionSharesResult) (inp : TenkisInput)
    (hWillsEnough : (computeTenkisWith shares inp).pureReservedDeficit ≤
      (computeTenkisWith shares inp).abatablePrivateWills) :
    let r := computeTenkisWith shares inp
    r.abatedFromPrivateGifts = 0 ∧ r.abatedFromPublicWills = 0 ∧ r.abatedFromPublicGifts = 0 := by
  unfold computeTenkisWith at hWillsEnough ⊢
  dsimp only at hWillsEnough ⊢
  exact (abateFourTiers_exact _ _ _ _ _).2.2.1 hWillsEnough

/-- 8. TMK m. 570/1 öncelik teoremi (önce ölüme bağlı tasarruflar): Özel vasiyetlerin tenkise açık
    tutarı (m. 519 sonrası fonlanan, m. 561 uyarınca saklı payı aşan kısım) açığı tek başına
    karşılıyorsa hiçbir sağlararası bağıştan ve hiçbir kamu kazandırmasından tenkis yapılmaz. -/
theorem tenkis_wills_before_gifts (inp : TenkisInput)
    (hWillsEnough : (computeTenkis inp).pureReservedDeficit ≤ (computeTenkis inp).abatablePrivateWills) :
    let r := computeTenkis inp
    r.abatedFromPrivateGifts = 0 ∧ r.abatedFromPublicWills = 0 ∧ r.abatedFromPublicGifts = 0 := by
  unfold computeTenkis at hWillsEnough ⊢
  split at hWillsEnough <;> exact tenkisWith_wills_before_gifts _ _ hWillsEnough

private theorem tenkisWith_public_charity_last (shares : SuccessionSharesResult) (inp : TenkisInput)
    (hPrivEnough : (computeTenkisWith shares inp).pureReservedDeficit ≤
      (computeTenkisWith shares inp).abatablePrivateWills +
      sumAmounts (inp.dispositions.filter fun d => d.kind == .giftPrivate)) :
    let r := computeTenkisWith shares inp
    r.abatedFromPublicWills = 0 ∧ r.abatedFromPublicGifts = 0 := by
  unfold computeTenkisWith at hPrivEnough ⊢
  dsimp only at hPrivEnough ⊢
  exact (abateFourTiers_exact _ _ _ _ _).2.2.2 hPrivEnough

/-- 9. TMK m. 570/2 kamu tüzel kişisi ve kamuya yararlı dernek/vakıf son sıra teoremi:
    Özel vasiyetlerin tenkise açık tutarı ile özel bağışlar açığı karşılıyorsa kamuya yararlı
    vasiyet ve bağışlara hiç dokunulmaz. -/
theorem tenkis_public_charity_last (inp : TenkisInput)
    (hPrivEnough : (computeTenkis inp).pureReservedDeficit ≤
      (computeTenkis inp).abatablePrivateWills +
      sumAmounts (inp.dispositions.filter fun d => d.kind == .giftPrivate)) :
    let r := computeTenkis inp
    r.abatedFromPublicWills = 0 ∧ r.abatedFromPublicGifts = 0 := by
  unfold computeTenkis at hPrivEnough ⊢
  split at hPrivEnough
  · exact tenkisWith_public_charity_last _ _ hPrivEnough
  · refine tenkisWith_public_charity_last _ _ (Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _))
    have hLe := (tenkisWith_exact_total_abated notCoveredShares { inp with dispositions := [] }).1
    have hZ : (computeTenkisWith notCoveredShares { inp with dispositions := [] }).totalReservedAmount = 0 := rfl
    omega

private theorem distributeProportionalLoop_zero_bounds (items : List DispositionItem) (total : Nat) :
    ∀ e ∈ distributeProportionalLoop items 0 total 0, e.abated ≤ e.original := by
  induction items with
  | nil => intro e he; cases he
  | cons z zs ihz =>
    intro e he
    unfold distributeProportionalLoop at he
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at he
    cases he with
    | head => exact Nat.zero_le _
    | tail _ h2 => exact ihz e h2

private theorem distributeProportionalLoop_bounds (items : List DispositionItem) (target total acc : Nat)
    (_hLe : target ≤ total) (hAcc : acc < total ∨ total = 0) :
    (∀ e ∈ distributeProportionalLoop items target total acc, e.abated ≤ e.original) := by
  induction items generalizing acc with
  | nil => intro e he; cases he
  | cons x xs ih =>
    intro e he
    unfold distributeProportionalLoop at he
    split at he
    · cases he with
      | head => exact Nat.zero_le _
      | tail _ htl => exact distributeProportionalLoop_zero_bounds xs total e htl
    · split at he
      · cases he with
        | head => exact Nat.le_refl _
        | tail _ htl => exact ih acc hAcc e htl
      · cases he with
        | head => exact Nat.min_le_left _ _
        | tail _ htl =>
          have hTotPos : total > 0 := by omega
          exact ih ((x.amount * target + acc) % total) (Or.inl (Nat.mod_lt _ hTotPos)) e htl

/-- 10. Orantılı dağılım korunumu teoremi: Hiçbir kalem kendi tutarından fazla tenkis edilmez. -/
theorem proportional_never_exceeds_original (items : List DispositionItem) (deficit : Nat) :
    ∀ e ∈ (abateGroupProportional items deficit).1, e.abated ≤ e.original := by
  unfold abateGroupProportional
  apply distributeProportionalLoop_bounds
  · exact Nat.min_le_right deficit (sumAmounts items)
  · by_cases h : sumAmounts items = 0
    · exact Or.inr h
    · exact Or.inl (Nat.zero_lt_of_ne_zero h)

/-! ### Kanıtlı TMK Miras, Red ve Tenkis Sınır Örnekleri (6 Somut Teorem) -/

/-- ÖRNEK 1 (TMK m. 613 vs m. 528/3):
    Eş, tek çocuk (1 sağ torunlu!) ve sağ anne varken çocuk reddederse m. 613 gereği torunun
    ayrıca reddetmesi aranmaz, eş 1/1 alır; oysa çocuk ivazlı feragat etmişse (aksi sözleşme yok)
    altsoy kesilir ve eş 1/2, anne 1/2 alır. -/
theorem case_m613_renunciation_vs_m528_waiver_divergence :
    let renouncedWithGrandchild := computeSuccessionTree {
      spouse := .alive,
      firstZumre := [{ status := .renounced, activeDescendantCount := 1 }],
      secondMother := { status := .alive }
    }
    let waivedCase := computeSuccessionTree {
      spouse := .alive,
      firstZumre := [{ status := .waivedForValue, activeDescendantCount := 2 }],
      secondMother := { status := .alive }
    }
    renouncedWithGrandchild.outcomeKind = .spouseTakesAllM613 ∧
    renouncedWithGrandchild.spouseLegal = ⟨1, 1⟩ ∧
    renouncedWithGrandchild.firstZumreTotalLegal = Frac.zero ∧
    renouncedWithGrandchild.secondMotherLegal = Frac.zero ∧
    waivedCase.outcomeKind = .normalSecondZumre ∧
    waivedCase.spouseLegal = ⟨1, 2⟩ ∧ waivedCase.secondMotherLegal = ⟨1, 2⟩ := by
  decide

/-- ÖRNEK 2 (TMK m. 570 tam 4 kademe tenkis sırası kanıtı). -/
theorem case_m570_four_tier_order :
    let r := computeTenkis {
      tree := {
        spouse := .alive,
        firstZumre := [{ status := .alive }, { status := .alive }]
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 500000,
      debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .willPrivate, amount := 100000, dateKey := 0 },
        { id := 2, kind := .willPrivate, amount := 100000, dateKey := 0 },
        { id := 3, kind := .giftPrivate, amount := 100000, dateKey := 20240110 },
        { id := 4, kind := .giftPrivate, amount := 150000, dateKey := 20250615 },
        { id := 5, kind := .willPublic,  amount := 100000, dateKey := 0 },
        { id := 6, kind := .giftPublic,  amount := 50000,  dateKey := 20250801 }
      ]
    }
    r.calculationBaseEstate = 800000 ∧
    r.totalReservedAmount = 500000 ∧
    r.disposableAmount = 300000 ∧
    r.violationDeficit = 300000 ∧
    r.abatedFromPrivateWills = 200000 ∧
    r.abatedFromPrivateGifts = 100000 ∧
    r.abatedFromPublicWills = 0 ∧
    r.abatedFromPublicGifts = 0 ∧
    r.totalAbated = 300000 ∧
    (r.entries.find? (fun e => e.id == 4)).map (fun e => e.abatedM560) = some 100000 ∧
    (r.entries.find? (fun e => e.id == 3)).map (fun e => e.abatedM560) = some 0 := by
  decide

/-- ÖRNEK 3 (TMK m. 570/2, özel tasarruflar tükendikten sonra kamu vakfı vasiyetine geçiş). -/
theorem case_m570_public_tier_reached :
    let r := computeTenkis {
      tree := {
        spouse := .alive,
        firstZumre := [{ status := .alive }, { status := .alive }]
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 500000,
      debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .willPrivate, amount := 200000, dateKey := 0 },
        { id := 2, kind := .giftPrivate, amount := 250000, dateKey := 20250615 },
        { id := 3, kind := .willPublic,  amount := 280000, dateKey := 0 },
        { id := 4, kind := .giftPublic,  amount := 50000,  dateKey := 20250801 }
      ]
    }
    r.calculationBaseEstate = 800000 ∧
    r.violationDeficit = 480000 ∧
    r.abatedFromPrivateWills = 200000 ∧
    r.abatedFromPrivateGifts = 250000 ∧
    r.abatedFromPublicWills = 30000 ∧
    r.abatedFromPublicGifts = 0 := by
  decide

/-- ÖRNEK 4 (TMK m. 511 mirasçılıktan çıkarma + evlatlık m. 500). -/
theorem case_m511_disinherited_with_descendants_and_adopted :
    let r := computeSuccessionTree {
      spouse := .alive,
      firstZumre := [
        { status := .disinherited, activeDescendantCount := 2 },
        { status := .alive, isAdopted := true }
      ]
    }
    r.outcomeKind = .normalFirstZumre ∧
    r.activeChildBranches = 2 ∧
    r.spouseLegal = ⟨1, 4⟩ ∧
    r.firstZumreTotalLegal = ⟨3, 4⟩ ∧
    r.totalReserved = ⟨5, 8⟩ ∧
    r.disposablePortion = ⟨3, 8⟩ := by
  decide

/-- ÖRNEK 5 (TMK m. 612 iflas tasfiyesi ve 3. zümre kısmi ret):
    - 1. zümrede çocuk ve eş reddedince (torun olsa bile) m. 612 iflas tasfiyesi,
    - 2. zümrede anne-baba reddedince (kardeş olsa bile) m. 612 iflas tasfiyesi,
    - Yalnız eş ve kuzen varken eş reddedince m. 499/3 + m. 612 iflas tasfiyesi,
    - Eş yokken anneanne reddedip babaanne kabul ederse anneannenin sağ çocuğu (dayı) 1/2 alır! -/
theorem case_m612_all_nearest_renounce_insolvency :
    let r1 := computeSuccessionTree {
      spouse := .renounced,
      firstZumre := [{ status := .renounced, activeDescendantCount := 1 }],
      secondMother := { status := .alive }
    }
    let r2 := computeSuccessionTree {
      spouse := .none,
      firstZumre := [],
      secondMother := { status := .renounced, activeSiblingCount := 1 },
      secondFather := { status := .renounced, activeSiblingCount := 1 }
    }
    let r3 := computeSuccessionTree {
      spouse := .renounced,
      thirdMatGrandmother := .cousinsOnly 2
    }
    let r4 := computeSuccessionTree {
      spouse := .none,
      thirdMatGrandmother := .renounced 1 0,
      thirdPatGrandmother := .alive
    }
    let r5 := computeSuccessionTree {
      spouse := .none,
      thirdMatGrandmother := .renounced 0 1,
      thirdPatGrandmother := .alive
    }
    r1.outcomeKind = .insolvencyLiquidationM612 ∧
    r1.firstZumreTotalLegal = Frac.zero ∧
    r2.outcomeKind = .insolvencyLiquidationM612 ∧
    r2.secondMotherLegal = Frac.zero ∧
    r2.secondFatherLegal = Frac.zero ∧
    r3.outcomeKind = .insolvencyLiquidationM612 ∧
    r3.thirdTotalLegal = Frac.zero ∧
    r4.outcomeKind = .normalThirdZumre ∧
    r4.thirdMatGmLegal = ⟨1, 2⟩ ∧
    r4.thirdPatGmLegal = ⟨1, 2⟩ ∧
    r5.outcomeKind = .normalThirdZumre ∧
    r5.thirdMatGmLegal = ⟨1, 2⟩ ∧
    r5.thirdPatGmLegal = ⟨1, 2⟩ := by
  decide

/-- ÖRNEK 6 (TMK m. 505/2, m. 507/2, m. 508, m. 519 & m. 560, Saklı pay yoksa sıfır m. 560 tenkisi,
    borç açığının saklı pay ihlaline eklenmemesi ve m. 519'un önce yalnız vasiyetlere uygulanması). -/
theorem case_m505_no_reserved_and_m507_debt_offset :
    let rBrother := computeTenkis {
      tree := {
        spouse := .none,
        secondMother := { status := .predeceased, activeSiblingCount := 1 }
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100,
      debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 150, dateKey := 0 }]
    }
    let rDebtGift := computeTenkis {
      tree := {
        spouse := .none,
        firstZumre := [{ status := .alive }]
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100,
      debtsAndExpenses := 150,
      dispositions := [{ id := 1, kind := .giftPrivate, amount := 100, dateKey := 20260101 }]
    }
    let rM519Split := computeTenkis {
      tree := {
        spouse := .none,
        firstZumre := [{ status := .alive }]
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100,
      debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .giftPrivate, amount := 400, dateKey := 20250601 },
        { id := 2, kind := .willPublic,  amount := 300, dateKey := 0 }
      ]
    }
    rBrother.totalReservedAmount = 0 ∧
    rBrother.pureReservedDeficit = 0 ∧
    rBrother.totalAbated = 0 ∧
    rBrother.unfundedWillExcess = 50 ∧
    rBrother.totalAbatedM519 = 50 ∧
    rDebtGift.calculationBaseEstate = 50 ∧
    rDebtGift.totalReservedAmount = 25 ∧
    rDebtGift.pureReservedDeficit = 25 ∧
    rDebtGift.abatedFromPrivateGifts = 25 ∧
    rM519Split.unfundedWillExcess = 200 ∧
    rM519Split.totalAbatedM519 = 200 ∧
    rM519Split.pureReservedDeficit = 250 ∧
    rM519Split.abatedFromPrivateGifts = 250 ∧
    rM519Split.abatedFromPublicWills = 0 ∧
    rM519Split.totalReduction = 450 := by
  decide

/-- m. 561: saklı pay sahibi lehine vasiyetin yalnız saklı payı aşan kısmı tenkis edilir; açık,
    alamayan mirasçının eksiği kadardır. -/
theorem m561_reserved_beneficiary_witnesses :
    (computeTenkis {
      tree := { spouse := .none, firstZumre := [{ status := .alive }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩, grossAssets := 100, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 100, beneficiary := some (.child 0) }]
    }).totalAbated = 25 ∧
    (computeTenkis {
      tree := { spouse := .none, firstZumre := [{ status := .alive }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩, grossAssets := 100, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 60, beneficiary := some (.child 0) }]
    }).totalAbated = 5 := by
  decide

-- m. 561 & m. 563: aynı mirasçıya eşit iki vasiyet eşit tenkis edilir, sıra sonucu değiştirmez.
example :
    let cuts (ids : List Nat) := (computeTenkis {
      tree := { spouse := .none, firstZumre := [{ status := .alive }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩, grossAssets := 800, debtsAndExpenses := 0,
      dispositions := ids.map fun i =>
        { id := i, kind := .willPrivate, amount := 400, beneficiary := some (.child 0) }
    }).entries.map (fun e => (e.id, e.abatedM560))
    cuts [1, 2] = [(1, 100), (2, 100)] ∧ cuts [2, 1] = [(2, 100), (1, 100)] := by
  decide

/-- 4722 m. 17 ve mülga m. 506/3: kardeş saklı payı 09.05.2007'de var, 10.05.2007'de yok;
    01.01.2002 öncesi ölüm kapsam dışıdır. -/
theorem tenkis_death_date_witnesses :
    let w : SimpleDate → TenkisResult := fun d => computeTenkis {
      tree := { spouse := .none, secondMother := { status := .predeceased, activeSiblingCount := 2 } },
      deathDate := d, grossAssets := 800, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 800 }]
    }
    (w ⟨2007, 5, 9⟩).totalReservedAmount = 100 ∧ (w ⟨2007, 5, 9⟩).totalAbated = 100 ∧
    (w ⟨2007, 5, 10⟩).totalReservedAmount = 0 ∧ (w ⟨2007, 5, 10⟩).totalAbated = 0 ∧
    (w ⟨2001, 12, 31⟩).shares.outcomeKind = .deathDateNotCovered ∧
    (w ⟨2001, 12, 31⟩).tenkisApplicable = false := by
  decide

/-- Borç aktifi aşarsa iki okuma: varsayılan 200, net tereke önce sıfırlanırsa 400. -/
theorem tenkis_insolvent_estate_reading_reported :
    let r := computeTenkis {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩, grossAssets := 100, debtsAndExpenses := 300,
      dispositions := [{ id := 1, kind := .giftPrivate, amount := 400, dateKey := 20200101 }]
    }
    r.calculationBaseEstate = 200 ∧ r.totalAbated = 100 ∧
    r.calculationBaseIfNetFlooredFirst = some 400 := by
  decide

end TrLaw.Codes.MirasTenkis4721

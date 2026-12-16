/-!
# TrLaw.Codes.TckPenalties5237

5237 sayili Turk Ceza Kanunu Ozel Hukumler (m. 76-345, harfli maddeler 123/A, 217/A,
245/A dahil) kapsamindaki tum sinirli hapis (336 hukum) ve sinirli adli para
cezasi (48 hukum) araliklarinin Lean 4 cekirdeginde tutarlilik ve TCK m. 49/1
(1 ay - 20 yil) ile TCK m. 52/1 (5 gun - 730 gun) genel kisim sinirlarina karsi dogrulanmasi.

Generated deterministically by `tools/extract_tck_penalties.py` and verified for
zero drift in CI (`--check`).
-/

namespace TrLaw.Codes.TckPenalties5237

/-- TCK m. 49/1 genel sureli hapis alt ve varsayilan ust siniri (ay cinsinden). -/
def tckM49MinMonths : Nat := 1
def tckM49DefaultMaxMonths : Nat := 240

/-- TCK m. 52/1 genel adli para cezasi alt ve varsayilan ust siniri (gun cinsinden). -/
def tckM52MinDays : Nat := 5
def tckM52DefaultMaxDays : Nat := 730

/-- Sinirli sureli hapis cezasi araligi (ay cinsinden; `articleLetter` harfli maddeleri ayirir). -/
structure ImprisonmentClause where
  article       : Nat
  articleLetter : String
  clauseIndex   : Nat
  minMonths     : Nat
  maxMonths     : Nat
  deriving DecidableEq, Repr

/-- Madde referansini metin olarak bicimlendirir (`"123/A"` veya `"188"`). -/
def ImprisonmentClause.articleRef (c : ImprisonmentClause) : String :=
  if c.articleLetter.isEmpty then toString c.article else s!"{c.article}/{c.articleLetter}"

/-- Sinirli adli para cezasi araligi (gun cinsinden; `explicitLowerBound = false` ise
    TCK m. 52/1 geregi 5 gun genel alt siniri esas alinir). -/
structure JudicialFineClause where
  article            : Nat
  articleLetter      : String
  clauseIndex        : Nat
  explicitLowerBound : Bool
  minDays            : Nat
  maxDays            : Nat
  deriving DecidableEq, Repr

/-- Bir hapis araliginin ic tutarliligi ve TCK m. 49/1 alt sinir uygunlugu. -/
def ImprisonmentClause.isWellFormed (c : ImprisonmentClause) : Bool :=
  tckM49MinMonths <= c.minMonths && c.minMonths <= c.maxMonths

/-- Bir hapis araliginin TCK m. 49/1 20 yillik (240 ay) varsayilan ust sinirini asip asmadigi. -/
def ImprisonmentClause.exceedsM49DefaultCap (c : ImprisonmentClause) : Bool :=
  c.maxMonths > tckM49DefaultMaxMonths

/-- Bir adli para cezasi araliginin ic tutarliligi ve TCK m. 52/1 5 gun alt sinir uygunlugu. -/
def JudicialFineClause.isWellFormed (c : JudicialFineClause) : Bool :=
  tckM52MinDays <= c.minDays && c.minDays <= c.maxDays

/-- Bir adli para cezasi araliginin TCK m. 52/1 730 gunluk varsayilan ust sinirini asip asmadigi. -/
def JudicialFineClause.exceedsM52DefaultCap (c : JudicialFineClause) : Bool :=
  c.maxDays > tckM52DefaultMaxDays

/-- Evrensel tutarlilik teoremi: `isWellFormed = true` olan her hapis hukmu `1 <= min <= max` saglar. -/
theorem imprisonment_wellFormed_implies_bounds (c : ImprisonmentClause)
    (h : c.isWellFormed = true) :
    tckM49MinMonths ≤ c.minMonths ∧ c.minMonths ≤ c.maxMonths := by
  simp only [ImprisonmentClause.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Evrensel red teoremi: alt siniri ust sinirindan buyuk (`minMonths > maxMonths`) bir hapis hukmu
    asla `isWellFormed = true` olamaz. -/
theorem imprisonment_inverted_range_rejected (c : ImprisonmentClause)
    (hinv : c.maxMonths < c.minMonths) :
    c.isWellFormed = false := by
  simp only [ImprisonmentClause.isWellFormed, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_le.mpr hinv)

/-- Evrensel tutarlilik teoremi: `isWellFormed = true` olan her adli para cezasi `5 <= min <= max` saglar. -/
theorem judicialFine_wellFormed_implies_bounds (c : JudicialFineClause)
    (h : c.isWellFormed = true) :
    tckM52MinDays ≤ c.minDays ∧ c.minDays ≤ c.maxDays := by
  simp only [JudicialFineClause.isWellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Evrensel red teoremi: alt siniri ust sinirindan buyuk bir adli para cezasi reddedilir. -/
theorem judicialFine_inverted_range_rejected (c : JudicialFineClause)
    (hinv : c.maxDays < c.minDays) :
    c.isWellFormed = false := by
  simp only [JudicialFineClause.isWellFormed, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_le.mpr hinv)

/-- 5237 sayili TCK Ozel Hukumlerden cikarilan tum sinirli hapis araliklari (336 hukum). -/
def allTck5237ImprisonmentClauses : List ImprisonmentClause := [
  ⟨78, "", 1, 120, 180⟩,
  ⟨78, "", 2, 60, 120⟩,
  ⟨79, "", 1, 60, 96⟩,
  ⟨80, "", 1, 96, 144⟩,
  ⟨83, "", 1, 240, 300⟩,
  ⟨83, "", 2, 180, 240⟩,
  ⟨83, "", 3, 120, 180⟩,
  ⟨84, "", 1, 24, 60⟩,
  ⟨84, "", 2, 48, 120⟩,
  ⟨84, "", 3, 36, 96⟩,
  ⟨85, "", 1, 24, 72⟩,
  ⟨85, "", 2, 24, 180⟩,
  ⟨86, "", 1, 18, 36⟩,
  ⟨86, "", 2, 6, 18⟩,
  ⟨87, "", 1, 120, 168⟩,
  ⟨87, "", 2, 168, 216⟩,
  ⟨89, "", 1, 4, 24⟩,
  ⟨89, "", 2, 9, 60⟩,
  ⟨90, "", 1, 12, 36⟩,
  ⟨91, "", 1, 60, 108⟩,
  ⟨91, "", 2, 24, 60⟩,
  ⟨91, "", 3, 96, 180⟩,
  ⟨91, "", 4, 24, 60⟩,
  ⟨94, "", 1, 36, 144⟩,
  ⟨94, "", 2, 96, 180⟩,
  ⟨94, "", 3, 120, 180⟩,
  ⟨95, "", 1, 96, 180⟩,
  ⟨96, "", 1, 24, 60⟩,
  ⟨96, "", 2, 36, 96⟩,
  ⟨97, "", 1, 3, 24⟩,
  ⟨98, "", 1, 12, 36⟩,
  ⟨99, "", 1, 60, 120⟩,
  ⟨99, "", 2, 24, 48⟩,
  ⟨99, "", 3, 72, 144⟩,
  ⟨99, "", 4, 180, 240⟩,
  ⟨99, "", 5, 36, 72⟩,
  ⟨99, "", 6, 48, 96⟩,
  ⟨99, "", 7, 24, 48⟩,
  ⟨101, "", 1, 36, 72⟩,
  ⟨101, "", 2, 12, 36⟩,
  ⟨102, "", 1, 60, 120⟩,
  ⟨102, "", 2, 24, 60⟩,
  ⟨103, "", 1, 96, 180⟩,
  ⟨103, "", 2, 36, 96⟩,
  ⟨104, "", 1, 24, 60⟩,
  ⟨104, "", 2, 120, 180⟩,
  ⟨105, "", 1, 3, 24⟩,
  ⟨105, "", 2, 6, 36⟩,
  ⟨106, "", 1, 6, 24⟩,
  ⟨106, "", 2, 2, 6⟩,
  ⟨106, "", 3, 24, 84⟩,
  ⟨107, "", 1, 12, 36⟩,
  ⟨109, "", 1, 12, 60⟩,
  ⟨109, "", 2, 24, 84⟩,
  ⟨112, "", 1, 24, 60⟩,
  ⟨113, "", 1, 24, 60⟩,
  ⟨114, "", 1, 12, 36⟩,
  ⟨114, "", 2, 24, 60⟩,
  ⟨115, "", 1, 12, 36⟩,
  ⟨116, "", 1, 6, 24⟩,
  ⟨116, "", 2, 6, 12⟩,
  ⟨116, "", 3, 12, 36⟩,
  ⟨117, "", 1, 6, 24⟩,
  ⟨117, "", 2, 6, 36⟩,
  ⟨117, "", 3, 6, 36⟩,
  ⟨118, "", 1, 6, 24⟩,
  ⟨118, "", 2, 12, 36⟩,
  ⟨120, "", 1, 3, 12⟩,
  ⟨122, "", 1, 12, 36⟩,
  ⟨123, "", 1, 3, 12⟩,
  ⟨123, "A", 1, 6, 24⟩,
  ⟨123, "A", 2, 12, 36⟩,
  ⟨124, "", 1, 6, 24⟩,
  ⟨124, "", 2, 12, 60⟩,
  ⟨125, "", 1, 3, 24⟩,
  ⟨130, "", 1, 3, 24⟩,
  ⟨130, "", 2, 3, 24⟩,
  ⟨132, "", 1, 12, 36⟩,
  ⟨132, "", 2, 24, 60⟩,
  ⟨132, "", 3, 12, 36⟩,
  ⟨133, "", 1, 24, 60⟩,
  ⟨133, "", 2, 6, 24⟩,
  ⟨133, "", 3, 24, 60⟩,
  ⟨134, "", 1, 12, 36⟩,
  ⟨134, "", 2, 24, 60⟩,
  ⟨135, "", 1, 12, 36⟩,
  ⟨136, "", 1, 24, 48⟩,
  ⟨138, "", 1, 12, 24⟩,
  ⟨141, "", 1, 12, 36⟩,
  ⟨142, "", 1, 36, 84⟩,
  ⟨142, "", 2, 60, 120⟩,
  ⟨142, "", 3, 60, 144⟩,
  ⟨144, "", 1, 2, 12⟩,
  ⟨148, "", 1, 72, 120⟩,
  ⟨149, "", 1, 120, 180⟩,
  ⟨151, "", 1, 4, 36⟩,
  ⟨152, "", 1, 12, 48⟩,
  ⟨153, "", 1, 12, 48⟩,
  ⟨153, "", 2, 3, 12⟩,
  ⟨154, "", 1, 6, 36⟩,
  ⟨155, "", 1, 6, 24⟩,
  ⟨155, "", 2, 12, 84⟩,
  ⟨156, "", 1, 6, 24⟩,
  ⟨157, "", 1, 12, 60⟩,
  ⟨158, "", 1, 36, 120⟩,
  ⟨159, "", 1, 6, 12⟩,
  ⟨161, "", 1, 36, 96⟩,
  ⟨162, "", 1, 2, 12⟩,
  ⟨163, "", 1, 2, 6⟩,
  ⟨163, "", 2, 6, 24⟩,
  ⟨163, "", 3, 12, 36⟩,
  ⟨164, "", 1, 6, 36⟩,
  ⟨165, "", 1, 6, 36⟩,
  ⟨170, "", 1, 12, 60⟩,
  ⟨170, "", 2, 6, 36⟩,
  ⟨170, "", 3, 3, 12⟩,
  ⟨171, "", 1, 3, 12⟩,
  ⟨172, "", 1, 36, 180⟩,
  ⟨172, "", 2, 24, 60⟩,
  ⟨172, "", 3, 6, 36⟩,
  ⟨173, "", 1, 24, 60⟩,
  ⟨174, "", 1, 48, 96⟩,
  ⟨176, "", 1, 3, 12⟩,
  ⟨178, "", 1, 2, 6⟩,
  ⟨179, "", 1, 12, 72⟩,
  ⟨179, "", 2, 4, 24⟩,
  ⟨179, "", 3, 6, 24⟩,
  ⟨180, "", 1, 3, 36⟩,
  ⟨181, "", 1, 6, 24⟩,
  ⟨181, "", 2, 12, 36⟩,
  ⟨182, "", 1, 2, 12⟩,
  ⟨182, "", 2, 12, 60⟩,
  ⟨183, "", 1, 2, 24⟩,
  ⟨184, "", 1, 12, 60⟩,
  ⟨184, "", 2, 24, 60⟩,
  ⟨185, "", 1, 24, 180⟩,
  ⟨185, "", 2, 3, 12⟩,
  ⟨186, "", 1, 12, 60⟩,
  ⟨187, "", 1, 12, 60⟩,
  ⟨188, "", 1, 240, 360⟩,
  ⟨190, "", 1, 60, 120⟩,
  ⟨190, "", 2, 60, 120⟩,
  ⟨191, "", 1, 24, 60⟩,
  ⟨193, "", 1, 2, 12⟩,
  ⟨194, "", 1, 6, 12⟩,
  ⟨195, "", 1, 2, 12⟩,
  ⟨197, "", 1, 24, 144⟩,
  ⟨197, "", 2, 12, 36⟩,
  ⟨197, "", 3, 3, 12⟩,
  ⟨199, "", 1, 12, 60⟩,
  ⟨199, "", 2, 3, 12⟩,
  ⟨199, "", 3, 1, 6⟩,
  ⟨200, "", 1, 12, 48⟩,
  ⟨202, "", 1, 24, 96⟩,
  ⟨202, "", 2, 12, 72⟩,
  ⟨203, "", 1, 6, 36⟩,
  ⟨204, "", 1, 24, 60⟩,
  ⟨204, "", 2, 36, 96⟩,
  ⟨205, "", 1, 24, 60⟩,
  ⟨206, "", 1, 3, 24⟩,
  ⟨207, "", 1, 12, 36⟩,
  ⟨208, "", 1, 12, 36⟩,
  ⟨209, "", 1, 3, 12⟩,
  ⟨210, "", 1, 3, 12⟩,
  ⟨213, "", 1, 24, 48⟩,
  ⟨214, "", 1, 6, 60⟩,
  ⟨214, "", 2, 180, 288⟩,
  ⟨216, "", 1, 12, 36⟩,
  ⟨216, "", 2, 6, 12⟩,
  ⟨216, "", 3, 6, 12⟩,
  ⟨217, "", 1, 6, 24⟩,
  ⟨217, "A", 1, 12, 36⟩,
  ⟨219, "", 1, 1, 12⟩,
  ⟨219, "", 2, 3, 24⟩,
  ⟨220, "", 1, 60, 120⟩,
  ⟨220, "", 2, 24, 60⟩,
  ⟨220, "", 3, 12, 36⟩,
  ⟨223, "", 1, 12, 36⟩,
  ⟨223, "", 2, 24, 60⟩,
  ⟨223, "", 3, 36, 84⟩,
  ⟨223, "", 4, 60, 120⟩,
  ⟨223, "", 5, 84, 144⟩,
  ⟨224, "", 1, 60, 180⟩,
  ⟨225, "", 1, 6, 12⟩,
  ⟨226, "", 1, 6, 24⟩,
  ⟨226, "", 2, 6, 36⟩,
  ⟨226, "", 3, 60, 120⟩,
  ⟨226, "", 4, 24, 60⟩,
  ⟨226, "", 5, 12, 48⟩,
  ⟨226, "", 6, 72, 120⟩,
  ⟨227, "", 1, 48, 120⟩,
  ⟨227, "", 2, 24, 48⟩,
  ⟨227, "", 3, 12, 36⟩,
  ⟨228, "", 1, 12, 36⟩,
  ⟨228, "", 2, 36, 60⟩,
  ⟨229, "", 1, 12, 36⟩,
  ⟨230, "", 1, 6, 24⟩,
  ⟨230, "", 2, 3, 12⟩,
  ⟨231, "", 1, 12, 36⟩,
  ⟨232, "", 1, 2, 12⟩,
  ⟨233, "", 1, 3, 24⟩,
  ⟨233, "", 2, 6, 24⟩,
  ⟨233, "", 3, 12, 36⟩,
  ⟨234, "", 1, 3, 12⟩,
  ⟨234, "", 2, 3, 12⟩,
  ⟨235, "", 1, 36, 84⟩,
  ⟨235, "", 2, 12, 36⟩,
  ⟨236, "", 1, 36, 84⟩,
  ⟨237, "", 1, 12, 36⟩,
  ⟨238, "", 1, 12, 36⟩,
  ⟨239, "", 1, 12, 36⟩,
  ⟨239, "", 2, 36, 84⟩,
  ⟨240, "", 1, 12, 36⟩,
  ⟨241, "", 1, 24, 72⟩,
  ⟨243, "", 1, 6, 24⟩,
  ⟨243, "", 2, 12, 36⟩,
  ⟨244, "", 1, 12, 60⟩,
  ⟨244, "", 2, 6, 36⟩,
  ⟨244, "", 3, 24, 72⟩,
  ⟨245, "", 1, 36, 72⟩,
  ⟨245, "", 2, 36, 84⟩,
  ⟨245, "", 3, 48, 96⟩,
  ⟨245, "A", 1, 12, 36⟩,
  ⟨247, "", 1, 60, 144⟩,
  ⟨250, "", 1, 60, 120⟩,
  ⟨250, "", 2, 36, 60⟩,
  ⟨250, "", 3, 12, 36⟩,
  ⟨251, "", 1, 3, 36⟩,
  ⟨252, "", 1, 48, 144⟩,
  ⟨255, "", 1, 24, 60⟩,
  ⟨255, "", 2, 12, 36⟩,
  ⟨257, "", 1, 6, 24⟩,
  ⟨257, "", 2, 3, 12⟩,
  ⟨258, "", 1, 12, 48⟩,
  ⟨260, "", 1, 3, 12⟩,
  ⟨261, "", 1, 6, 24⟩,
  ⟨262, "", 1, 3, 24⟩,
  ⟨264, "", 1, 3, 12⟩,
  ⟨265, "", 1, 6, 36⟩,
  ⟨265, "", 2, 24, 48⟩,
  ⟨267, "", 1, 12, 48⟩,
  ⟨267, "", 2, 240, 360⟩,
  ⟨272, "", 1, 4, 12⟩,
  ⟨272, "", 2, 12, 36⟩,
  ⟨272, "", 3, 24, 48⟩,
  ⟨272, "", 4, 240, 360⟩,
  ⟨272, "", 5, 36, 84⟩,
  ⟨275, "", 1, 12, 60⟩,
  ⟨276, "", 1, 36, 84⟩,
  ⟨277, "", 1, 24, 48⟩,
  ⟨277, "", 2, 6, 24⟩,
  ⟨279, "", 1, 6, 24⟩,
  ⟨281, "", 1, 6, 60⟩,
  ⟨282, "", 1, 36, 84⟩,
  ⟨282, "", 2, 24, 60⟩,
  ⟨283, "", 1, 6, 60⟩,
  ⟨285, "", 1, 12, 36⟩,
  ⟨285, "", 2, 12, 36⟩,
  ⟨285, "", 3, 6, 24⟩,
  ⟨287, "", 1, 3, 12⟩,
  ⟨289, "", 1, 3, 24⟩,
  ⟨290, "", 1, 3, 12⟩,
  ⟨291, "", 1, 6, 24⟩,
  ⟨292, "", 1, 6, 12⟩,
  ⟨292, "", 2, 12, 36⟩,
  ⟨294, "", 1, 12, 36⟩,
  ⟨294, "", 2, 24, 60⟩,
  ⟨294, "", 3, 60, 96⟩,
  ⟨294, "", 4, 96, 144⟩,
  ⟨294, "", 5, 6, 36⟩,
  ⟨295, "", 1, 6, 24⟩,
  ⟨296, "", 1, 6, 36⟩,
  ⟨297, "", 1, 24, 60⟩,
  ⟨297, "", 2, 12, 36⟩,
  ⟨298, "", 1, 12, 36⟩,
  ⟨298, "", 2, 24, 48⟩,
  ⟨299, "", 1, 12, 48⟩,
  ⟨300, "", 1, 12, 36⟩,
  ⟨300, "", 2, 6, 24⟩,
  ⟨301, "", 1, 6, 24⟩,
  ⟨304, "", 1, 120, 240⟩,
  ⟨305, "", 1, 36, 120⟩,
  ⟨306, "", 1, 60, 144⟩,
  ⟨306, "", 2, 24, 96⟩,
  ⟨306, "", 3, 36, 120⟩,
  ⟨307, "", 1, 72, 144⟩,
  ⟨307, "", 2, 12, 60⟩,
  ⟨307, "", 3, 120, 180⟩,
  ⟨308, "", 1, 60, 180⟩,
  ⟨308, "", 2, 24, 60⟩,
  ⟨313, "", 1, 180, 240⟩,
  ⟨313, "", 2, 240, 300⟩,
  ⟨313, "", 3, 72, 120⟩,
  ⟨314, "", 1, 120, 180⟩,
  ⟨314, "", 2, 60, 120⟩,
  ⟨315, "", 1, 120, 180⟩,
  ⟨316, "", 1, 36, 144⟩,
  ⟨318, "", 1, 6, 24⟩,
  ⟨319, "", 1, 12, 36⟩,
  ⟨319, "", 2, 24, 60⟩,
  ⟨320, "", 1, 36, 72⟩,
  ⟨320, "", 2, 12, 36⟩,
  ⟨321, "", 1, 12, 72⟩,
  ⟨322, "", 1, 36, 120⟩,
  ⟨322, "", 2, 120, 180⟩,
  ⟨323, "", 1, 60, 120⟩,
  ⟨323, "", 2, 120, 240⟩,
  ⟨323, "", 3, 60, 120⟩,
  ⟨324, "", 1, 6, 36⟩,
  ⟨325, "", 1, 12, 36⟩,
  ⟨326, "", 1, 96, 144⟩,
  ⟨327, "", 1, 36, 96⟩,
  ⟨328, "", 1, 180, 240⟩,
  ⟨329, "", 1, 60, 120⟩,
  ⟨329, "", 2, 120, 180⟩,
  ⟨329, "", 3, 6, 24⟩,
  ⟨329, "", 4, 36, 96⟩,
  ⟨331, "", 1, 12, 48⟩,
  ⟨332, "", 1, 24, 60⟩,
  ⟨332, "", 2, 36, 96⟩,
  ⟨333, "", 1, 60, 120⟩,
  ⟨333, "", 2, 60, 120⟩,
  ⟨333, "", 3, 6, 24⟩,
  ⟨334, "", 1, 12, 36⟩,
  ⟨334, "", 2, 60, 120⟩,
  ⟨335, "", 1, 96, 144⟩,
  ⟨336, "", 1, 36, 60⟩,
  ⟨336, "", 2, 120, 180⟩,
  ⟨336, "", 3, 6, 24⟩,
  ⟨336, "", 4, 36, 96⟩,
  ⟨337, "", 1, 120, 180⟩,
  ⟨338, "", 1, 6, 36⟩,
  ⟨338, "", 2, 36, 96⟩,
  ⟨339, "", 1, 12, 60⟩,
  ⟨339, "", 2, 36, 96⟩,
  ⟨341, "", 1, 3, 12⟩
]

/-- 5237 sayili TCK Ozel Hukumlerden cikarilan tum sinirli adli para cezasi araliklari (48 hukum). -/
def allTck5237JudicialFineClauses : List JudicialFineClause := [
  ⟨79, "", 1, true, 1000, 10000⟩,
  ⟨80, "", 1, false, 5, 10000⟩,
  ⟨91, "", 1, false, 5, 10000⟩,
  ⟨107, "", 1, false, 5, 5000⟩,
  ⟨109, "", 1, false, 5, 1000⟩,
  ⟨133, "", 1, false, 5, 4000⟩,
  ⟨142, "", 1, false, 5, 10000⟩,
  ⟨154, "", 1, false, 5, 1000⟩,
  ⟨155, "", 1, false, 5, 3000⟩,
  ⟨157, "", 1, false, 5, 5000⟩,
  ⟨158, "", 1, false, 5, 5000⟩,
  ⟨164, "", 1, false, 5, 1000⟩,
  ⟨165, "", 1, false, 5, 10000⟩,
  ⟨174, "", 1, false, 5, 5000⟩,
  ⟨181, "", 1, false, 5, 1000⟩,
  ⟨186, "", 1, false, 5, 1500⟩,
  ⟨188, "", 1, true, 2000, 20000⟩,
  ⟨188, "", 2, true, 1000, 20000⟩,
  ⟨188, "", 3, true, 1000, 20000⟩,
  ⟨190, "", 1, true, 1000, 10000⟩,
  ⟨190, "", 2, true, 1000, 10000⟩,
  ⟨197, "", 1, false, 5, 10000⟩,
  ⟨226, "", 1, false, 5, 5000⟩,
  ⟨226, "", 2, false, 5, 5000⟩,
  ⟨226, "", 3, false, 5, 5000⟩,
  ⟨226, "", 4, false, 5, 5000⟩,
  ⟨226, "", 5, false, 5, 5000⟩,
  ⟨227, "", 1, true, 200, 2000⟩,
  ⟨227, "", 2, false, 5, 5000⟩,
  ⟨227, "", 3, false, 5, 3000⟩,
  ⟨228, "", 1, true, 1000, 10000⟩,
  ⟨238, "", 1, false, 5, 1000⟩,
  ⟨239, "", 1, false, 5, 5000⟩,
  ⟨241, "", 1, true, 500, 5000⟩,
  ⟨244, "", 1, false, 5, 5000⟩,
  ⟨245, "", 1, false, 5, 5000⟩,
  ⟨245, "", 2, false, 5, 10000⟩,
  ⟨245, "", 3, false, 5, 5000⟩,
  ⟨245, "A", 1, false, 5, 5000⟩,
  ⟨255, "", 1, false, 5, 5000⟩,
  ⟨282, "", 1, false, 5, 20000⟩,
  ⟨289, "", 1, false, 5, 3000⟩,
  ⟨305, "", 1, false, 5, 10000⟩,
  ⟨308, "", 1, false, 5, 10000⟩,
  ⟨322, "", 1, false, 5, 10000⟩,
  ⟨322, "", 2, false, 5, 10000⟩,
  ⟨323, "", 1, false, 5, 3000⟩,
  ⟨333, "", 1, false, 5, 3000⟩
]

set_option maxRecDepth 4096 in
/-- 5237 sayili TCK Ozel Hukumlerdeki 336 sinirli hapis hukmunun tamami `1 ay <= min <= max` saglar. -/
theorem tck5237_all_imprisonment_wellFormed :
    allTck5237ImprisonmentClauses.length = 336 ∧
    allTck5237ImprisonmentClauses.all ImprisonmentClause.isWellFormed = true := by
  decide

/-- 5237 sayili TCK Ozel Hukumlerdeki 48 sinirli adli para cezasinin tamami `5 gun <= min <= max` saglar. -/
theorem tck5237_all_judicialFines_wellFormed :
    allTck5237JudicialFineClauses.length = 48 ∧
    allTck5237JudicialFineClauses.all JudicialFineClause.isWellFormed = true := by
  decide

set_option maxRecDepth 4096 in
/-- TCK m. 49/1'deki 20 yillik (240 ay) varsayilan sureli hapis ust sinirini acik kanun istisnasiyla
    asan tum ozel kisim hukumleri tam olarak 6 maddedir: m. 83, 188, 214, 267, 272, 313. -/
theorem tck5237_imprisonment_exceeding_m49_exact :
    (allTck5237ImprisonmentClauses.filter ImprisonmentClause.exceedsM49DefaultCap).map ImprisonmentClause.articleRef =
      ["83", "188", "214", "267", "272", "313"] := by
  decide

/-- 5237 sayili TCK Ozel Hukumlerde acik gun sayisiyla yazilan tum 48 adli para cezasi
    TCK m. 52/1'deki 730 gunluk varsayilan tavani ("kanunda aksine hukum bulunmayan hallerde") asar. -/
theorem tck5237_all_explicit_fines_exceed_m52_default_cap :
    allTck5237JudicialFineClauses.all JudicialFineClause.exceedsM52DefaultCap = true := by
  decide

end TrLaw.Codes.TckPenalties5237

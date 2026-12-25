/-
  TrLaw/RuleGroupAudit.lean
  Bildirimsel Sirasiz Kural Grubu Semantigi ve Bosluk / Catisma / Oncelik Dongusu /
  Olu Kural Denetimi (Declarative Unordered Rule-Group Semantics & Soundness Kernel).

  Duz `if / else` zincirleri kural catismalarini sira yoluyla sessizce gizler ve
  kapsanmayan bosluklari `else` dalina yutar. Bu modul, her kanun fikrasini bagimsiz
  bir `LegalRule` olarak tanimlar; istisnalar yalnizca acik `beats` oncelik iliskisiyle
  kurulur ve degerlendirici dort kesin durumdan birini uretir:
    - `gap`           : Hicbir kural uygulanmiyor (bosluk).
    - `priorityCycle` : Uygulanabilir kurallar birbirini dongusel olarak yeniyor.
    - `conflict`      : Birden cok kazanan kural farkli sonuclar uretiyor (onceliksiz catisma).
  Notlar:
    - `beats` iliskisi dogrudan (tek adimli) oncelik iliskisidir; gecislilik istenirse
      acikca kapatilmalidir.
    - Birden cok kazanan kural tam olarak ayni degeri uretiyorsa `evalRuleGroup` ilk
      kazananin kimligiyle `.resolved` doner; farkli deger ureten kazananlar `.conflict`
      olarak bildirilir.
    - `evalRuleGroup` `.priorityCycle` sonucunu tum uygulanabilir kurallarin birbirini
      yenip kazanan birakmadigi durumda uretir; bagimsiz bir kazanan varken olusan kismi
      donguler ayrica Z3 denetleyicisi (`tools/smt_rule_group_audit.py`) tarafindan
      `beats` yonlu grafindaki tum donguler uzerinden yakalanir.

  Evrensel teoremler (sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom):
    1. `evalRuleGroup_gap_iff`
    2. `evalRuleGroup_priorityCycle_iff`
    3. `evalRuleGroup_unique_winner`
    4. `beats_resolves_pairwise_conflict`
    5. `mutual_beats_causes_priorityCycle`
    6. `shadowed_rule_is_dead`
    7. `noticeWeeksRuleGroup_exact_eq` & `noticeWeeksRuleGroup_all_live` (4857 m. 17/2)
    8. `annualLeaveRuleGroup_exact_eq` & `annualLeaveRuleGroup_all_live` (4857 m. 53)
    9. `tbk344RentCapRuleGroup_complete_and_conflictFree` & boundary witnesses (6098 TBK m. 344 + Gecici m. 1-2)
-/

import TrLaw.Codes.IsKanunu4857
import TrLaw.TemporalDiff

namespace TrLaw.RuleGroupAudit

open TrLaw.Iyuk
open TrLaw.Codes.IsKanunu4857
open TrLaw.TemporalDiff

/-! ### 1. Cekirdek Kural Grubu Yapilari -/

/-- Tek bir bildirimsel hukuk kurali (kanun fikrasi veya istisna). -/
structure LegalRule (α β : Type) where
  id       : String
  citation : String
  applies  : α → Bool
  outcome  : α → β

/-- Sirasiz kural grubu ve acik oncelik (`beats`: `(kazananKimlik, yenilenKimlik)`). -/
structure RuleGroup (α β : Type) where
  groupId : String
  rules   : List (LegalRule α β)
  beats   : List (String × String)

/-- Verilen olguda kosulu saglanan tum kurallar. -/
def applicableRules {α β : Type} (g : RuleGroup α β) (x : α) : List (LegalRule α β) :=
  g.rules.filter (fun r => r.applies x)

/-- Acik `beats` iliskisi: `winnerId` kurali `loserId` kuralina ustun mu? -/
def beatsRel {α β : Type} (g : RuleGroup α β) (winnerId loserId : String) : Bool :=
  g.beats.any (fun p => p.1 == winnerId && p.2 == loserId)

/-- Uygulanabilir kurallar icinde baska bir uygulanabilir kuralca yenilmeyenler. -/
def winningRules {α β : Type} (g : RuleGroup α β) (x : α) : List (LegalRule α β) :=
  let app := applicableRules g x
  app.filter (fun r => !(app.any (fun r' => beatsRel g r'.id r.id)))

/-- Kural grubunun belirli bir olgudaki dort durumlu denetim sonucu. -/
inductive RuleGroupEval (β : Type) where
  | gap
  | priorityCycle (applicableIds : List String)
  | conflict (winnerIds : List String)
  | resolved (winnerId : String) (value : β)
  deriving DecidableEq, Repr

/-- Sirasiz kural grubu degerlendiricisi:
    - Hic uygulanabilir kural yoksa `gap`.
    - Uygulanabilir kural var ama hepsi birbirini yenmisse `priorityCycle`.
    - Tum kazananlar ayni degeri uretiyorsa `resolved` (ilk kazananin kimligiyle).
    - Farkli deger ureten birden cok kazanan varsa `conflict`. -/
def evalRuleGroup {α β : Type} [DecidableEq β] (g : RuleGroup α β) (x : α) : RuleGroupEval β :=
  let app := applicableRules g x
  if app.isEmpty then
    .gap
  else
    let winners := winningRules g x
    match winners with
    | [] => .priorityCycle (app.map (·.id))
    | w :: ws =>
      let v := w.outcome x
      if ws.all (fun r => decide (r.outcome x = v)) then
        .resolved w.id v
      else
        .conflict ((w :: ws).map (·.id))

/-- Bir kuralin hicbir olguda kazanan olamamasi (olu kural / dead rule). -/
def IsDeadRule {α β : Type} (g : RuleGroup α β) (ruleId : String) : Prop :=
  ∀ x : α, (winningRules g x).any (fun r => r.id == ruleId) = false

/-- Bir kuralin en az bir olguda kazanan olmasi (canli kural / live rule). -/
def IsLiveRule {α β : Type} (g : RuleGroup α β) (ruleId : String) : Prop :=
  ∃ x : α, (winningRules g x).any (fun r => r.id == ruleId) = true

/-! ### 2. Evrensel Semantik ve Saglamlik Teoremleri -/

/-- 1. `gap` sonucu ancak ve ancak hicbir kural uygulanmadiginda doner. -/
theorem evalRuleGroup_gap_iff {α β : Type} [DecidableEq β]
    (g : RuleGroup α β) (x : α) :
    evalRuleGroup g x = .gap ↔ applicableRules g x = [] := by
  unfold evalRuleGroup
  cases hApp : applicableRules g x with
  | nil => simp
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hWin : winningRules g x with
    | nil => simp
    | cons w ws =>
      simp only
      split <;> simp

/-- 2. `priorityCycle` sonucu ancak uygulanabilir kural varken kazanan kalmadiginda doner. -/
theorem evalRuleGroup_priorityCycle_iff {α β : Type} [DecidableEq β]
    (g : RuleGroup α β) (x : α) :
    (∃ ids, evalRuleGroup g x = .priorityCycle ids) ↔
      applicableRules g x ≠ [] ∧ winningRules g x = [] := by
  unfold evalRuleGroup
  cases hApp : applicableRules g x with
  | nil => simp
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and]
    cases hWin : winningRules g x with
    | nil => simp
    | cons w ws =>
      simp only [reduceCtorEq, iff_false, not_exists]
      intro ids
      split <;> simp

/-- 3. Tek kazanan varsa degerlendirici daima o kuralin kimligi ve degeriyle `.resolved` doner. -/
theorem evalRuleGroup_unique_winner {α β : Type} [DecidableEq β]
    (g : RuleGroup α β) (x : α) (w : LegalRule α β)
    (hApp : applicableRules g x ≠ [])
    (hWin : winningRules g x = [w]) :
    evalRuleGroup g x = .resolved w.id (w.outcome x) := by
  unfold evalRuleGroup
  cases hA : applicableRules g x with
  | nil => exact absurd hA hApp
  | cons a rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [hWin]
    simp

/-- 4. Acik `beats` iliskisi ikili kural catismasini kesin bicimde cozer:
    - Onceliksiz `[r1, r2]` farkli sonuclarda `.conflict` verir.
    - `beats := [(r1.id, r2.id)]` (ve `r1.id ≠ r2.id`) eklendiginde sonuc `.resolved r1.id (r1.outcome x)` olur. -/
theorem beats_resolves_pairwise_conflict {α β : Type} [DecidableEq β]
    (gid : String) (r1 r2 : LegalRule α β) (x : α)
    (hNeId : r1.id ≠ r2.id)
    (h1 : r1.applies x = true)
    (h2 : r2.applies x = true)
    (hDiff : r1.outcome x ≠ r2.outcome x) :
    evalRuleGroup ⟨gid, [r1, r2], []⟩ x = .conflict [r1.id, r2.id] ∧
    evalRuleGroup ⟨gid, [r1, r2], [(r1.id, r2.id)]⟩ x = .resolved r1.id (r1.outcome x) := by
  have hIdNe1 : (r1.id == r2.id) = false := beq_false_of_ne hNeId
  have hIdNe2 : (r2.id == r1.id) = false := beq_false_of_ne hNeId.symm
  have hDiffSym : r2.outcome x ≠ r1.outcome x := hDiff.symm
  constructor
  · unfold evalRuleGroup winningRules applicableRules beatsRel
    simp [h1, h2, hDiffSym]
  · unfold evalRuleGroup winningRules applicableRules beatsRel
    simp [h1, h2, hIdNe1, hIdNe2]

/-- 5. Karsilikli `beats` dongusu iki uygulanabilir kuralda `.priorityCycle` uretir. -/
theorem mutual_beats_causes_priorityCycle {α β : Type} [DecidableEq β]
    (gid : String) (r1 r2 : LegalRule α β) (x : α)
    (h1 : r1.applies x = true)
    (h2 : r2.applies x = true) :
    evalRuleGroup ⟨gid, [r1, r2], [(r1.id, r2.id), (r2.id, r1.id)]⟩ x =
      .priorityCycle [r1.id, r2.id] := by
  unfold evalRuleGroup winningRules applicableRules beatsRel
  simp [h1, h2]

/-- 6. Golgelenmis kural (kendisinden ustun kuralin kosulu her durumda gecerliyse) oludur (`IsDeadRule`). -/
theorem shadowed_rule_is_dead {α β : Type}
    (gid : String) (rDom rSub : LegalRule α β)
    (hNeId : rDom.id ≠ rSub.id)
    (hSubsumed : ∀ x, rSub.applies x = true → rDom.applies x = true) :
    IsDeadRule ⟨gid, [rDom, rSub], [(rDom.id, rSub.id)]⟩ rSub.id := by
  intro x
  have hIdNe1 : (rDom.id == rSub.id) = false := beq_false_of_ne hNeId
  have hIdNe2 : (rSub.id == rDom.id) = false := beq_false_of_ne hNeId.symm
  unfold winningRules applicableRules beatsRel
  cases hSub : rSub.applies x with
  | false =>
    cases hDom : rDom.applies x <;> simp [hSub, hDom, hIdNe1]
  | true =>
    have hDom : rDom.applies x = true := hSubsumed x hSub
    simp [hSub, hDom, hIdNe1, hIdNe2]

/-! ### 3. Gercek Turk Mevzuati Kural Gruplari ve Evrensel Denklik Ispatlari -/

/-- 4857 sayili Is Kanunu m. 17/2 (a)-(d) bildirim sureleri (sirasiz 4 kural). -/
def noticeWeeksRuleGroup : RuleGroup Nat Nat :=
  { groupId := "4857_m17_notice_weeks"
    rules := [
      { id := "4857_m17_2_a", citation := "4857 s.K. m. 17/2-a (<6 ay)",
        applies := fun m => decide (m < 6), outcome := fun _ => 2 },
      { id := "4857_m17_2_b", citation := "4857 s.K. m. 17/2-b (6-18 ay; tam 18 ay varsayilan okuma)",
        applies := fun m => decide (6 ≤ m && m ≤ 18), outcome := fun _ => 4 },
      { id := "4857_m17_2_c", citation := "4857 s.K. m. 17/2-c (19-36 ay)",
        applies := fun m => decide (18 < m && m ≤ 36), outcome := fun _ => 6 },
      { id := "4857_m17_2_d", citation := "4857 s.K. m. 17/2-d (>36 ay)",
        applies := fun m => decide (36 < m), outcome := fun _ => 8 }
    ]
    beats := [] }

/-- 4857 m. 17/2 sirasiz kural grubu tum `m : Nat` degerlerinde bosluksuz, catismasizdir ve
    `IsKanunu4857.noticeWeeks m` ile birebir esittir. -/
theorem noticeWeeksRuleGroup_exact_eq (m : Nat) :
    ∃ wid, evalRuleGroup noticeWeeksRuleGroup m = .resolved wid (noticeWeeks m) := by
  by_cases h1 : m < 6
  · refine ⟨"4857_m17_2_a", ?_⟩
    have hW : noticeWeeks m = 2 := by
      unfold noticeWeeks noticeWeeksWith; simp [h1]
    have h2 : ¬(6 ≤ m ∧ m ≤ 18) := by omega
    have h3 : ¬(18 < m ∧ m ≤ 36) := by omega
    have h4 : ¬(36 < m) := by omega
    rw [hW]
    unfold evalRuleGroup winningRules applicableRules beatsRel noticeWeeksRuleGroup
    simp [h1, h2, h3, h4]
  · by_cases h2 : m ≤ 18
    · refine ⟨"4857_m17_2_b", ?_⟩
      have hW : noticeWeeks m = 4 := by
        unfold noticeWeeks noticeWeeksWith
        by_cases hlt : m < 18
        · simp [h1, hlt]
        · have he : m = 18 := by omega
          subst he; decide
      have h2a : 6 ≤ m := by omega
      have h3 : ¬(18 < m ∧ m ≤ 36) := by omega
      have h4 : ¬(36 < m) := by omega
      rw [hW]
      unfold evalRuleGroup winningRules applicableRules beatsRel noticeWeeksRuleGroup
      simp [h1, h2, h2a, h3, h4]
    · by_cases h3 : m ≤ 36
      · refine ⟨"4857_m17_2_c", ?_⟩
        have hlt : ¬(m < 18) := by omega
        have hne : m ≠ 18 := by omega
        have hW : noticeWeeks m = 6 := by
          unfold noticeWeeks noticeWeeksWith; simp [h1, hlt, hne, h3]
        have h3a : 18 < m := by omega
        have h4 : ¬(36 < m) := by omega
        rw [hW]
        unfold evalRuleGroup winningRules applicableRules beatsRel noticeWeeksRuleGroup
        simp [h1, h2, h3, h3a, h4]
      · refine ⟨"4857_m17_2_d", ?_⟩
        have hlt : ¬(m < 18) := by omega
        have hne : m ≠ 18 := by omega
        have hW : noticeWeeks m = 8 := by
          unfold noticeWeeks noticeWeeksWith; simp [h1, hlt, hne, h3]
        have h4 : 36 < m := by omega
        rw [hW]
        unfold evalRuleGroup winningRules applicableRules beatsRel noticeWeeksRuleGroup
        simp [h1, h2, h3, h4]

/-- 4857 m. 17/2 kural grubundaki dort kuralin tamami canlidir (0 olu kural). -/
theorem noticeWeeksRuleGroup_all_live :
    IsLiveRule noticeWeeksRuleGroup "4857_m17_2_a" ∧
    IsLiveRule noticeWeeksRuleGroup "4857_m17_2_b" ∧
    IsLiveRule noticeWeeksRuleGroup "4857_m17_2_c" ∧
    IsLiveRule noticeWeeksRuleGroup "4857_m17_2_d" := by
  exact ⟨⟨0, by decide⟩, ⟨6, by decide⟩, ⟨19, by decide⟩, ⟨37, by decide⟩⟩

/-- 4857 sayili Is Kanunu m. 53 yillik izin kurallari (acik `beats` oncelikleriyle):
    - `m53_5_age_floor_surface` (<=18 veya >=50 yas, 1-5 yil, yerustu -> 20 gun) `beats` `m53_4_a_surface` (14 gun).
    - `m53_4_underground` (yeralti +4 gun) ilgili yerustu kurallarini `beats` ile asar. -/
structure AnnualLeaveQuery where
  tenureYears : Nat
  age         : Nat
  underground : Bool
  deriving DecidableEq, Repr

def annualLeaveRuleGroup : RuleGroup AnnualLeaveQuery Nat :=
  { groupId := "4857_m53_annual_leave"
    rules := [
      { id := "4857_m53_1_under_1y",
        citation := "4857 s.K. m. 53/1 (<1 yil kidemde hak dogmaz)",
        applies := fun q => decide (q.tenureYears < 1),
        outcome := fun _ => 0 },
      { id := "4857_m53_4_a_base",
        citation := "4857 s.K. m. 53/4-a (1-5 yil -> 14 gun)",
        applies := fun q => decide (1 ≤ q.tenureYears && q.tenureYears ≤ 5),
        outcome := fun _ => 14 },
      { id := "4857_m53_5_age_floor",
        citation := "4857 s.K. m. 53/5 (<=18 veya >=50 yas -> en az 20 gun)",
        applies := fun q => decide (1 ≤ q.tenureYears && q.tenureYears ≤ 5 && (q.age ≤ 18 || q.age ≥ 50)),
        outcome := fun _ => 20 },
      { id := "4857_m53_4_b_mid",
        citation := "4857 s.K. m. 53/4-b (>5 ve <15 yil -> 20 gun)",
        applies := fun q => decide (5 < q.tenureYears && q.tenureYears < 15),
        outcome := fun _ => 20 },
      { id := "4857_m53_4_c_senior",
        citation := "4857 s.K. m. 53/4-c (>=15 yil -> 26 gun)",
        applies := fun q => decide (15 ≤ q.tenureYears),
        outcome := fun _ => 26 },
      { id := "4857_m53_4_underground_bonus",
        citation := "4857 s.K. m. 53/4 ek cumle (yeralti islerinde +4 gun)",
        applies := fun q => decide (1 ≤ q.tenureYears) && q.underground,
        outcome := fun q =>
          let base := if q.tenureYears ≤ 5 then 14 else if q.tenureYears < 15 then 20 else 26
          let floored := if q.age ≤ 18 || q.age ≥ 50 then Nat.max base 20 else base
          floored + 4 }
    ]
    beats := [
      ("4857_m53_5_age_floor", "4857_m53_4_a_base"),
      ("4857_m53_4_underground_bonus", "4857_m53_4_a_base"),
      ("4857_m53_4_underground_bonus", "4857_m53_5_age_floor"),
      ("4857_m53_4_underground_bonus", "4857_m53_4_b_mid"),
      ("4857_m53_4_underground_bonus", "4857_m53_4_c_senior")
    ] }

/-- 4857 m. 53 sirasiz kural grubu tum `(tenureYears, age, underground)` girdilerinde
    bosluksuz, catismasizdir ve `IsKanunu4857.annualLeaveDays` ile birebir esittir. -/
theorem annualLeaveRuleGroup_exact_eq (q : AnnualLeaveQuery) :
    ∃ wid, evalRuleGroup annualLeaveRuleGroup q =
      .resolved wid (annualLeaveDays q.tenureYears q.age q.underground) := by
  rcases q with ⟨y, a, ug⟩
  by_cases hy0 : y < 1
  · refine ⟨"4857_m53_1_under_1y", ?_⟩
    have hyEq0 : y = 0 := by omega
    subst hyEq0
    unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
    cases ug <;> simp
  · have hy1 : 1 ≤ y := by omega
    have hyNe0 : y ≠ 0 := by omega
    cases ug with
    | true =>
      refine ⟨"4857_m53_4_underground_bonus", ?_⟩
      by_cases hy5 : y ≤ 5
      · have hgt5 : ¬(5 < y) := by omega
        have h15 : ¬(15 ≤ y) := by omega
        by_cases ha : a ≤ 18 ∨ a ≥ 50
        · have haB : (decide (a ≤ 18) || decide (50 ≤ a)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact ha
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, h15, haB]
          omega
        · have ha1 : ¬(a ≤ 18) := fun h => ha (Or.inl h)
          have ha2 : ¬(50 ≤ a) := fun h => ha (Or.inr h)
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, h15, ha1, ha2]
      · by_cases hy15 : y < 15
        · have hgt5 : 5 < y := by omega
          have hge15 : ¬(15 ≤ y) := by omega
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, hy15, hge15]
        · have hgt5 : 5 < y := by omega
          have hge15 : 15 ≤ y := by omega
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, hy15, hge15]
    | false =>
      by_cases hy5 : y ≤ 5
      · have hgt5 : ¬(5 < y) := by omega
        have h15 : ¬(15 ≤ y) := by omega
        by_cases ha : a ≤ 18 ∨ a ≥ 50
        · refine ⟨"4857_m53_5_age_floor", ?_⟩
          have haB : (decide (a ≤ 18) || decide (50 ≤ a)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact ha
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, h15, haB]
        · refine ⟨"4857_m53_4_a_base", ?_⟩
          have ha1 : ¬(a ≤ 18) := fun h => ha (Or.inl h)
          have ha2 : ¬(50 ≤ a) := fun h => ha (Or.inr h)
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, h15, ha1, ha2]
      · by_cases hy15 : y < 15
        · refine ⟨"4857_m53_4_b_mid", ?_⟩
          have hgt5 : 5 < y := by omega
          have hge15 : ¬(15 ≤ y) := by omega
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, hy15, hge15]
        · refine ⟨"4857_m53_4_c_senior", ?_⟩
          have hgt5 : 5 < y := by omega
          have hge15 : 15 ≤ y := by omega
          unfold evalRuleGroup winningRules applicableRules beatsRel annualLeaveRuleGroup annualLeaveDays annualLeaveDaysWith
          simp [hy0, hy1, hyNe0, hy5, hgt5, hy15, hge15]

/-- 4857 m. 53 kural grubundaki 6 kuralin tamami canlidir (0 olu kural). -/
theorem annualLeaveRuleGroup_all_live :
    IsLiveRule annualLeaveRuleGroup "4857_m53_1_under_1y" ∧
    IsLiveRule annualLeaveRuleGroup "4857_m53_4_a_base" ∧
    IsLiveRule annualLeaveRuleGroup "4857_m53_5_age_floor" ∧
    IsLiveRule annualLeaveRuleGroup "4857_m53_4_b_mid" ∧
    IsLiveRule annualLeaveRuleGroup "4857_m53_4_c_senior" ∧
    IsLiveRule annualLeaveRuleGroup "4857_m53_4_underground_bonus" := by
  exact ⟨
    ⟨⟨0, 30, false⟩, by decide⟩,
    ⟨⟨3, 30, false⟩, by decide⟩,
    ⟨⟨3, 18, false⟩, by decide⟩,
    ⟨⟨8, 30, false⟩, by decide⟩,
    ⟨⟨16, 30, false⟩, by decide⟩,
    ⟨⟨3, 30, true⟩, by decide⟩
  ⟩

/-- 4857 m. 53/5 yas esigi ucurumu (18 -> 19 yasinda 1-5 yil kidemli yerustu iscide
    yasal asgari izin 20 gunden 14 gune (-6 gun) duser). -/
theorem annualLeave_age18_to_19_cliff_witness :
    annualLeaveDays 3 18 false = 20 ∧
    annualLeaveDays 3 19 false = 14 ∧
    annualLeaveDays 3 19 false + 6 = annualLeaveDays 3 18 false := by
  decide

/-- 6098 sayili TBK m. 344/1 + Gecici m. 1 (7409/4) + Gecici m. 2 (7456/23) kira artis tavani
    sirasiz kural grubu (oranlar baz puan cinsindendir: %25 = 2500). -/
structure RentCapQuery where
  renewalDate     : SimpleDate
  isResidential   : Bool
  tufe12mAvgBps   : Nat
  deriving DecidableEq, Repr

def tbkGecici1Start : SimpleDate := ⟨2022, 6, 11⟩ -- 7409 s.K. m. 4 yururlugu (RG 11.06.2022)
def tbkGecici1End   : SimpleDate := ⟨2023, 7, 1⟩  -- 1/7/2023 dahil
def tbkGecici2Start : SimpleDate := ⟨2023, 7, 2⟩  -- 2/7/2023 dahil (7456/23)
def tbkGecici2End   : SimpleDate := ⟨2024, 7, 1⟩  -- 1/7/2024 dahil

def inDateWindow (d startD endD : SimpleDate) : Bool :=
  diffDateLe startD d && diffDateLe d endD

/-- TBK m. 344/1'de TUFE 12 aylik ortalama tavani 7161 sayili Kanunla 01.01.2019'da
    yururluge girdi; daha onceki yenilemelerde metin uretici fiyat endeksindeki artisi
    esas aliyordu. Bu kural grubu yalnizca 01.01.2019 ve sonrasini kapsar. -/
def lease344CpiStart : SimpleDate := ⟨2019, 1, 1⟩

def tbk344RentCapRuleGroup : RuleGroup RentCapQuery Nat :=
  { groupId := "6098_tbk_m344_rent_cap"
    rules := [
      { id := "tbk_6098_m344_1_tufe",
        citation := "6098 TBK m. 344/1 (TUFE 12 aylik ortalama tavan, 01.01.2019 sonrasi)",
        applies := fun q => diffDateLe lease344CpiStart q.renewalDate,
        outcome := fun q => q.tufe12mAvgBps },
      { id := "tbk_6098_gecici1_7409_cap25",
        citation := "6098 TBK Gecici m. 1 (7409/4: 11.06.2022-01.07.2023 konut %25 tavan)",
        applies := fun q => q.isResidential && inDateWindow q.renewalDate tbkGecici1Start tbkGecici1End,
        outcome := fun q => Nat.min 2500 q.tufe12mAvgBps },
      { id := "tbk_6098_gecici2_7456_cap25",
        citation := "6098 TBK Gecici m. 2 (7456/23: 02.07.2023-01.07.2024 konut %25 tavan)",
        applies := fun q => q.isResidential && inDateWindow q.renewalDate tbkGecici2Start tbkGecici2End,
        outcome := fun q => Nat.min 2500 q.tufe12mAvgBps }
    ]
    beats := [
      ("tbk_6098_gecici1_7409_cap25", "tbk_6098_m344_1_tufe"),
      ("tbk_6098_gecici2_7456_cap25", "tbk_6098_m344_1_tufe")
    ] }

/-- Gecici m. 1 ve Gecici m. 2 zaman pencereleri ayriktir (ayni gunde ikisi birden uygulanmaz). -/
theorem tbk344_gecici_windows_disjoint (d : SimpleDate) :
    ¬(inDateWindow d tbkGecici1Start tbkGecici1End = true ∧
      inDateWindow d tbkGecici2Start tbkGecici2End = true) := by
  unfold inDateWindow diffDateLe diffDateKey tbkGecici1Start tbkGecici1End tbkGecici2Start tbkGecici2End
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Kural grubundaki tum kural kimliklerinin benzersiz olup olmadigi. -/
def hasUniqueRuleIds {α β : Type} (g : RuleGroup α β) : Bool :=
  let ids := g.rules.map (·.id)
  ids.eraseDups.length == ids.length

/-- 6098 TBK m. 344/1 + Gecici m. 1-2 kira artis tavani kapali formulu (bps).
    Yalniz `lease344CpiStart` (01.01.2019) ve sonrasi yenilemeler icin anlamlidir. -/
def tbk344StatutoryCapBps (q : RentCapQuery) : Nat :=
  if q.isResidential &&
     (inDateWindow q.renewalDate tbkGecici1Start tbkGecici1End ||
      inDateWindow q.renewalDate tbkGecici2Start tbkGecici2End) then
    Nat.min 2500 q.tufe12mAvgBps
  else
    q.tufe12mAvgBps

/-- 6098 TBK m. 344 + Gecici m. 1-2 kural grubu 01.01.2019 ve sonrasindaki her olguda
    bosluksuz, catismasizdir ve `tbk344StatutoryCapBps q` ile birebir esittir. -/
theorem tbk344RentCapRuleGroup_exact_eq (q : RentCapQuery)
    (hCpi : diffDateLe lease344CpiStart q.renewalDate = true) :
    ∃ wid, evalRuleGroup tbk344RentCapRuleGroup q = .resolved wid (tbk344StatutoryCapBps q) := by
  have hDisj := tbk344_gecici_windows_disjoint q.renewalDate
  cases hRes : q.isResidential with
  | false =>
    refine ⟨"tbk_6098_m344_1_tufe", ?_⟩
    unfold evalRuleGroup winningRules applicableRules beatsRel tbk344RentCapRuleGroup tbk344StatutoryCapBps
    simp [hRes, hCpi]
  | true =>
    cases hW1 : inDateWindow q.renewalDate tbkGecici1Start tbkGecici1End with
    | true =>
      have hW2 : inDateWindow q.renewalDate tbkGecici2Start tbkGecici2End = false := by
        cases h : inDateWindow q.renewalDate tbkGecici2Start tbkGecici2End
        · rfl
        · exact absurd ⟨hW1, h⟩ hDisj
      refine ⟨"tbk_6098_gecici1_7409_cap25", ?_⟩
      unfold evalRuleGroup winningRules applicableRules beatsRel tbk344RentCapRuleGroup tbk344StatutoryCapBps
      simp [hRes, hW1, hW2, hCpi]
    | false =>
      cases hW2 : inDateWindow q.renewalDate tbkGecici2Start tbkGecici2End with
      | true =>
        refine ⟨"tbk_6098_gecici2_7456_cap25", ?_⟩
        unfold evalRuleGroup winningRules applicableRules beatsRel tbk344RentCapRuleGroup tbk344StatutoryCapBps
        simp [hRes, hW1, hW2, hCpi]
      | false =>
        refine ⟨"tbk_6098_m344_1_tufe", ?_⟩
        unfold evalRuleGroup winningRules applicableRules beatsRel tbk344RentCapRuleGroup tbk344StatutoryCapBps
        simp [hRes, hW1, hW2, hCpi]

/-- 6098 TBK m. 344 + Gecici m. 1-2 kural grubu 01.01.2019 ve sonrasindaki her olguda
    bosluksuz ve catismasiz tek bir tavan uretir. -/
theorem tbk344RentCapRuleGroup_complete_and_conflictFree (q : RentCapQuery)
    (hCpi : diffDateLe lease344CpiStart q.renewalDate = true) :
    ∃ wid cap, evalRuleGroup tbk344RentCapRuleGroup q = .resolved wid cap := by
  rcases tbk344RentCapRuleGroup_exact_eq q hCpi with ⟨wid, hEq⟩
  exact ⟨wid, tbk344StatutoryCapBps q, hEq⟩

/-- Uc kanuni kural grubunun tamami benzersiz kural kimliklerine sahiptir. -/
theorem statutoryRuleGroups_unique_ids :
    hasUniqueRuleIds noticeWeeksRuleGroup = true ∧
    hasUniqueRuleIds annualLeaveRuleGroup = true ∧
    hasUniqueRuleIds tbk344RentCapRuleGroup = true := by
  decide

/-- TBK m. 344 + Gecici m. 1-2 kural grubundaki 3 kuralin tamami canlidir ve sinir tarihleri dogrudur. -/
theorem tbk344RentCapRuleGroup_boundaries_and_live :
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2018, 12, 31⟩, true, 1100⟩ = .gap ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2019, 1, 1⟩, true, 1100⟩ = .resolved "tbk_6098_m344_1_tufe" 1100 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2022, 6, 10⟩, true, 6000⟩ = .resolved "tbk_6098_m344_1_tufe" 6000 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2022, 6, 11⟩, true, 6000⟩ = .resolved "tbk_6098_gecici1_7409_cap25" 2500 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2023, 7, 1⟩, true, 6000⟩ = .resolved "tbk_6098_gecici1_7409_cap25" 2500 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2023, 7, 2⟩, true, 6000⟩ = .resolved "tbk_6098_gecici2_7456_cap25" 2500 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2024, 7, 1⟩, true, 6000⟩ = .resolved "tbk_6098_gecici2_7456_cap25" 2500 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2024, 7, 2⟩, true, 6000⟩ = .resolved "tbk_6098_m344_1_tufe" 6000 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2023, 1, 15⟩, false, 6000⟩ = .resolved "tbk_6098_m344_1_tufe" 6000 ∧
    evalRuleGroup tbk344RentCapRuleGroup ⟨⟨2023, 1, 15⟩, true, 1800⟩ = .resolved "tbk_6098_gecici1_7409_cap25" 1800 := by
  decide

end TrLaw.RuleGroupAudit

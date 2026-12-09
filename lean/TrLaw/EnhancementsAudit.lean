/-
  TrLaw/EnhancementsAudit.lean
  Dayanak doğum-zamanı ayrımı, tarihli kırık atıf kütüğü (monotonluk) ve yetim
  delegasyon sınıflandırması için biçimsel değişmezler (sıfır `sorry`).
-/

import TrLaw.ExecutablePilot

namespace TrLaw.EnhancementsAudit

open TrLaw.Iyuk

/-- Tüm yıllar (1920 öncesi dahil) için taşmasız kronolojik tarih anahtarı (`YYYYMMDD`). -/
def dateKey (d : SimpleDate) : Nat :=
  d.year * 10000 + d.month * 100 + d.day

/-! ### 1. Dayanak Doğum-Zamanı Sınıflandırıcısı -/

inductive DayanakBirthKind where
  /-- İkincil belge, hedef hükmün mülga/iptal ilan tarihinden SONRA yayımlanmış. -/
  | postRepealPublication
  /-- İkincil belge hedef yürürlükteyken yayımlanmış, sonradan dayanağını kaybetmiş. -/
  | publishedBeforeRepeal
  /-- Belge tarihi veya hedefin mülga/iptal tarihi metinden okunamamış. -/
  | dateUnknown
  deriving DecidableEq, Repr

instance : ToString DayanakBirthKind where
  toString
    | .postRepealPublication => "POST_REPEAL_PUBLICATION"
    | .publishedBeforeRepeal => "PUBLISHED_BEFORE_REPEAL"
    | .dateUnknown           => "DATE_UNKNOWN"

def classifyDayanakBirth (docDate targetDeadDate : Option SimpleDate) : DayanakBirthKind :=
  match docDate, targetDeadDate with
  | some d, some r =>
    if dateKey r < dateKey d then .postRepealPublication
    else .publishedBeforeRepeal
  | _, _ => .dateUnknown

theorem post_repeal_iff_strictly_after (d r : SimpleDate) :
    classifyDayanakBirth (some d) (some r) = .postRepealPublication ↔
    dateKey r < dateKey d := by
  unfold classifyDayanakBirth
  by_cases h : dateKey r < dateKey d
  · simp [h]
  · simp [h]

theorem birth_audit_monotone_in_doc_date (d₁ d₂ r : SimpleDate)
    (hPost : classifyDayanakBirth (some d₁) (some r) = .postRepealPublication)
    (hLe   : dateKey d₁ ≤ dateKey d₂) :
    classifyDayanakBirth (some d₂) (some r) = .postRepealPublication := by
  rw [post_repeal_iff_strictly_after] at hPost ⊢
  exact Nat.lt_of_lt_of_le hPost hLe

/-! ### 2. Tarihli Olay Kütüğü ve Kırık Atıf Yaşı Monotonluğu -/

structure DatedBrokenRecord where
  id            : String
  announcedDate : SimpleDate
  deriving DecidableEq, Repr

def isBrokenAsOf (rec : DatedBrokenRecord) (asOf : SimpleDate) : Bool :=
  dateKey rec.announcedDate ≤ dateKey asOf

def countBrokenAsOf (recs : List DatedBrokenRecord) (asOf : SimpleDate) : Nat :=
  (recs.filter (fun r => isBrokenAsOf r asOf)).length

theorem broken_as_of_monotone (rec : DatedBrokenRecord) (d₁ d₂ : SimpleDate)
    (hB  : isBrokenAsOf rec d₁ = true)
    (hLe : dateKey d₁ ≤ dateKey d₂) :
    isBrokenAsOf rec d₂ = true := by
  simp only [isBrokenAsOf, decide_eq_true_eq] at hB ⊢
  exact Nat.le_trans hB hLe

theorem count_broken_as_of_monotone (recs : List DatedBrokenRecord) (d₁ d₂ : SimpleDate)
    (hLe : dateKey d₁ ≤ dateKey d₂) :
    countBrokenAsOf recs d₁ ≤ countBrokenAsOf recs d₂ := by
  unfold countBrokenAsOf
  induction recs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.filter_cons]
    by_cases h1 : isBrokenAsOf r d₁ = true
    · have h2 : isBrokenAsOf r d₂ = true := broken_as_of_monotone r d₁ d₂ h1 hLe
      simp only [h1, h2, ↓reduceIte, List.length_cons]
      omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : isBrokenAsOf r d₂ = true
      · simp only [h2, ↓reduceIte, List.length_cons]
        omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-! ### 3. Yetim Delegasyon Eşleme Sınıflandırıcısı -/

inductive DelegationMatchStatus where
  | matchedArticle
  | matchedLawOnly
  | noLawMatch
  deriving DecidableEq, Repr

def classifyDelegation (articleDayanakCount lawAnySecCount : Nat) : DelegationMatchStatus :=
  if articleDayanakCount > 0 then .matchedArticle
  else if lawAnySecCount > 0 then .matchedLawOnly
  else .noLawMatch

theorem orphan_delegation_implies_zero_article_and_law (a l : Nat)
    (h : classifyDelegation a l = .noLawMatch) :
    a = 0 ∧ l = 0 := by
  unfold classifyDelegation at h
  by_cases ha : a > 0
  · simp [ha] at h
  · by_cases hl : l > 0
    · simp [ha, hl] at h
    · omega

/-! ### 4. Somut Örnek Doğrulamaları (`by decide`, sıfır `sorry`) -/

/-- Darphane Döner Sermaye Yönetmeliği (22.03.2024 vs CBK-4 m.117 AYM 01.02.2024),
    Türkiye Bina Deprem Yönetmeliği (RG 18.03.2018 vs yürürlük 01.01.2019 vs 5902 m.12
    mülga 02.07.2018) ve en eski kırık atıf kayıtları (1945, 1948, 1954). -/
theorem enhancements_spotlight_verified :
    classifyDayanakBirth (some ⟨2024, 3, 22⟩) (some ⟨2024, 2, 1⟩) = .postRepealPublication ∧
    classifyDayanakBirth (some ⟨2018, 3, 18⟩) (some ⟨2018, 7, 2⟩) = .publishedBeforeRepeal ∧
    classifyDayanakBirth (some ⟨2019, 1, 1⟩) (some ⟨2018, 7, 2⟩) = .postRepealPublication ∧
    classifyDayanakBirth none (some ⟨2018, 7, 2⟩) = .dateUnknown ∧
    countBrokenAsOf
      [⟨"2644:gecici:1:", ⟨1945, 6, 11⟩⟩,
       ⟨"1593:madde:210:", ⟨1948, 7, 1⟩⟩,
       ⟨"1219:madde:68:", ⟨1954, 2, 25⟩⟩]
      ⟨1950, 1, 1⟩ = 2 ∧
    countBrokenAsOf
      [⟨"2644:gecici:1:", ⟨1945, 6, 11⟩⟩,
       ⟨"1593:madde:210:", ⟨1948, 7, 1⟩⟩,
       ⟨"1219:madde:68:", ⟨1954, 2, 25⟩⟩]
      ⟨2026, 12, 8⟩ = 3 ∧
    classifyDelegation 0 0 = .noLawMatch ∧
    classifyDelegation 0 5 = .matchedLawOnly ∧
    classifyDelegation 2 5 = .matchedArticle := by
  decide

end TrLaw.EnhancementsAudit

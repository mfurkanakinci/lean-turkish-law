/-
  TrLaw/Reasoning/Verdict.lean
  Uygulanabilirlik, 4 degerli uyum hukmu, hak kazanma, baglam-kontrollu norm
  catismasi ve acik doku (open texture) ayrimi cekirdegi (Lean 4).

  Tasarim ilkeleri:
    - Sifir Mathlib, sifir `sorry`, sifir `native_decide`, sifir ozel aksiyom.
    - Olgu eksikligi (`missingFact`) ile normatif yorum/takdir alani (`openTexture`)
      farkli kurucularla ayrilir.
    - `Verdict` kaydi `wf : WellFormedFields` kanit alanini tasir; gerekcesiz
      `viol`, `undet` veya `conf` degeri uretilemez.
    - `Verdict.and` ve `Verdict.or` tum 16 karma hucrede uc gerekce listesini
      eksiksiz birlestirir (`violations`, `uncertain`, `collisions`).
    - Uc Turk mevzuati koprusu: 6698 KVKK m. 5 & m. 6 isleme sarti (`7499/33`),
      1475 m. 14 / 4857 m. 24-25-120 kidem hakki ve 5237 TCK m. 31/2 kusur yetenegi.
-/

import TrLaw.Codes.IsKanunu4857
import TrLaw.Codes.Tck5237

namespace TrLaw.Reasoning.Verdict

open TrLaw.Codes.IsKanunu4857
open TrLaw.Codes.Tck5237

/-- Onculun hukuki kokeni (metinsel, yorumsal, olgusal, kurumsal). -/
inductive PremiseKind where
  | textual
  | interpretive
  | factual
  | institutional
  deriving DecidableEq, Repr

/-- Eksik bilgiyi sessizce `false` saymayan uc degerli olgu/degerlendirme tipi. -/
inductive TriBool where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- Kanun metninin yorum veya yargisal takdire biraktigi acik doku nedenleri. -/
inductive OpenTextureReason where
  | hakliNeden4857
  | mesruMenfaatDengesi6698
  | orantililikAnayasa
  | lexSpecialisVsPosterior
  | ertelemeDonemiDerdestDava
  | cezaLeheUyarlamaSiniri
  | custom (label : String)
  deriving DecidableEq, Repr

/-- Olgu eksikligi ile normatif acik dokunun acik ayrimi. -/
inductive UncertaintyItem where
  | missingFact (label : String)
  | openTexture (reason : OpenTextureReason)
  deriving DecidableEq, Repr

/-- Bir kuralin uygulanabilirlik durumu (etkin istisna kurali ihlal degil, yenilmis yapar). -/
inductive RuleApplicability where
  | applicable
  | inapplicablePrereq (code : String)
  | defeatedByException (exceptionCode : String)
  | undetermined (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

/-- Norm catismasinin saptanacagi kesin baglam (ayni muhatap, eylem ve baglam). -/
structure NormContext where
  actor   : String
  action  : String
  context : String
  deriving DecidableEq, Repr

/-- Deontik kip. -/
inductive DeonticModality where
  | obligatory
  | prohibited
  | permitted
  deriving DecidableEq, Repr

/-- Catisma denetimine giren tekil norm degerlendirme girdisi. -/
structure NormEvalInput where
  normId        : String
  ctx           : NormContext
  modality      : DeonticModality
  applicability : RuleApplicability
  deriving DecidableEq, Repr

/-- Ayni baglamda eszamanli uygulanabilir iki normun bagdasmaz kip uretmesi. -/
structure NormativeCollision where
  ctx   : NormContext
  normA : String
  normB : String
  deriving DecidableEq, Repr

/-- 4 degerli uyum durum etiketi (catisma-yutucu bilgi siralamasi). -/
inductive StatusTag where
  | sat
  | viol
  | undet
  | conf
  deriving DecidableEq, Repr

/-- `Verdict` kaydi icin iyi-kurulmusluk degismezi: olumsuz/belirsiz/catismali
    durumda ilgili gerekce listesi asla bos olamaz. -/
def WellFormedFields (s : StatusTag) (v : List String)
    (u : List UncertaintyItem) (c : List NormativeCollision) : Prop :=
  (s = .viol → v ≠ []) ∧ (s = .undet → u ≠ []) ∧ (s = .conf → c ≠ [])

/-- Kanit-tasiyan, tum karma hucrelerde gerekceleri koruyan 4 degerli hukum kaydi. -/
structure Verdict where
  status     : StatusTag
  violations : List String
  uncertain  : List UncertaintyItem
  collisions : List NormativeCollision
  wf         : WellFormedFields status violations uncertain collisions
  deriving DecidableEq

/-- Akilli kurucular: her biri `WellFormedFields` kanitini otomatik kurar. -/
def Verdict.mkSat : Verdict :=
  { status := .sat, violations := [], uncertain := [], collisions := []
    wf := by simp [WellFormedFields] }

def Verdict.mkViol (head : String) (tail : List String := []) : Verdict :=
  { status := .viol, violations := head :: tail, uncertain := [], collisions := []
    wf := by simp [WellFormedFields] }

def Verdict.mkUndet (head : UncertaintyItem) (tail : List UncertaintyItem := []) : Verdict :=
  { status := .undet, violations := [], uncertain := head :: tail, collisions := []
    wf := by simp [WellFormedFields] }

/-- Yarım gün arefe okuması (`Tatiller2429.EveRule`) metinde açık değildir: son günü yalnız
    arefeyi tatil sayan okumada korunan işlem için ortak açık doku kodu. -/
def halfDayEveOpenCode : String := "tatiller2429_yarim_gun_arefe_sure_sonu_okumaya_duyarli"

/-- Arefe penceresindeki işlem için ortak `.undet` (açık doku) hükmü. -/
def Verdict.mkHalfDayEveUndet : Verdict :=
  Verdict.mkUndet (.openTexture (.custom halfDayEveOpenCode))

def Verdict.mkConf (head : NormativeCollision) (tail : List NormativeCollision := []) : Verdict :=
  { status := .conf, violations := [], uncertain := [], collisions := head :: tail
    wf := by simp [WellFormedFields] }

/-- Baglam kontrollu gercek norm catismasi tespiti: yalniz ayni `(actor, action, context)`
    uzerinde her iki norm `applicable` ve kipleri `obligatory`/`prohibited` ise catisma uretir. -/
def detectNormativeCollision (a b : NormEvalInput) : Option NormativeCollision :=
  if a.ctx == b.ctx && a.applicability == .applicable && b.applicability == .applicable then
    match a.modality, b.modality with
    | .obligatory, .prohibited => some { ctx := a.ctx, normA := a.normId, normB := b.normId }
    | .prohibited, .obligatory => some { ctx := a.ctx, normA := a.normId, normB := b.normId }
    | _, _ => none
  else
    none

/-- `StatusTag` baglaci: oncelik `conf > viol > undet > sat`. -/
def statusAnd : StatusTag → StatusTag → StatusTag
  | .conf, _     => .conf
  | _, .conf     => .conf
  | .viol, _     => .viol
  | _, .viol     => .viol
  | .undet, _    => .undet
  | _, .undet    => .undet
  | .sat, .sat   => .sat

/-- `StatusTag` ayrimi (alternatif dayanak): oncelik `conf > sat > undet > viol`. -/
def statusOr : StatusTag → StatusTag → StatusTag
  | .conf, _     => .conf
  | _, .conf     => .conf
  | .sat, _      => .sat
  | _, .sat      => .sat
  | .undet, _    => .undet
  | _, .undet    => .undet
  | .viol, .viol => .viol

/-- 4 degerli catisma-yutucu bilgi siralamasi (`undet ≤ sat`, `undet ≤ viol`,
    `sat ≤ conf`, `viol ≤ conf`). -/
def infoLe : StatusTag → StatusTag → Bool
  | .undet, _   => true
  | .sat, .sat  => true
  | .sat, .conf => true
  | .viol, .viol => true
  | .viol, .conf => true
  | .conf, .conf => true
  | _, _         => false

/-- `statusAnd` birlesiminin `WellFormedFields` ozelligini korudugu teoremi. -/
theorem and_preserves_wellFormed {a b : Verdict} :
    WellFormedFields (statusAnd a.status b.status)
      (a.violations ++ b.violations)
      (a.uncertain ++ b.uncertain)
      (a.collisions ++ b.collisions) := by
  rcases a with ⟨sa, va, ua, ca, wfa1, wfa2, wfa3⟩
  rcases b with ⟨sb, vb, ub, cb, wfb1, wfb2, wfb3⟩
  cases sa <;> cases sb <;>
    simp [WellFormedFields, statusAnd, List.append_eq_nil_iff] at * <;>
    simp_all

/-- `statusOr` birlesiminin `WellFormedFields` ozelligini korudugu teoremi. -/
theorem or_preserves_wellFormed {a b : Verdict} :
    WellFormedFields (statusOr a.status b.status)
      (a.violations ++ b.violations)
      (a.uncertain ++ b.uncertain)
      (a.collisions ++ b.collisions) := by
  rcases a with ⟨sa, va, ua, ca, wfa1, wfa2, wfa3⟩
  rcases b with ⟨sb, vb, ub, cb, wfb1, wfb2, wfb3⟩
  cases sa <;> cases sb <;>
    simp [WellFormedFields, statusOr, List.append_eq_nil_iff] at * <;>
    simp_all

/-- Baglac birlestirici: tum gerekce listeleri kayipsiz korunur. -/
def Verdict.and (a b : Verdict) : Verdict :=
  { status     := statusAnd a.status b.status
    violations := a.violations ++ b.violations
    uncertain  := a.uncertain ++ b.uncertain
    collisions := a.collisions ++ b.collisions
    wf         := and_preserves_wellFormed }

/-- Alternatif dayanak birlestirici: tum gerekce listeleri kayipsiz korunur. -/
def Verdict.or (a b : Verdict) : Verdict :=
  { status     := statusOr a.status b.status
    violations := a.violations ++ b.violations
    uncertain  := a.uncertain ++ b.uncertain
    collisions := a.collisions ++ b.collisions
    wf         := or_preserves_wellFormed }

/-- Liste uzerinden baglac birlestirme. -/
def Verdict.andAll : List Verdict → Verdict
  | []      => Verdict.mkSat
  | v :: vs => vs.foldl Verdict.and v

/-- Liste uzerinden alternatif dayanak birlestirme. -/
def Verdict.orAll (fallbackViolCode : String) : List Verdict → Verdict
  | []      => Verdict.mkViol fallbackViolCode
  | v :: vs => vs.foldl Verdict.or v

/-- Iddiaya bagli cikarim bagintisi (`Entails`): `conf` hicbir iddiayi desteklemez. -/
structure ClaimEvaluation where
  claimId : String
  verdict : Verdict
  deriving DecidableEq

def Entails (e : ClaimEvaluation) (targetClaim : String) : Prop :=
  e.claimId = targetClaim ∧ e.verdict.status = .sat

/-! ### Evrensel cebirsel ve bilgi-siralamasi teoremleri -/

theorem and_comm_statusTag (a b : StatusTag) : statusAnd a b = statusAnd b a := by
  cases a <;> cases b <;> rfl

theorem and_assoc_statusTag (a b c : StatusTag) :
    statusAnd (statusAnd a b) c = statusAnd a (statusAnd b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem or_comm_statusTag (a b : StatusTag) : statusOr a b = statusOr b a := by
  cases a <;> cases b <;> rfl

theorem or_assoc_statusTag (a b c : StatusTag) :
    statusOr (statusOr a b) c = statusOr a (statusOr b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_info_monotone (a a' b b' : StatusTag)
    (ha : infoLe a a' = true) (hb : infoLe b b' = true) :
    infoLe (statusAnd a b) (statusAnd a' b') = true := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [infoLe, statusAnd]

theorem or_info_monotone (a a' b b' : StatusTag)
    (ha : infoLe a a' = true) (hb : infoLe b b' = true) :
    infoLe (statusOr a b) (statusOr a' b') = true := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [infoLe, statusOr]

/-- `conf` durumu `Verdict.and` altinda yutucudur; hicbir birlesim catismayi gizleyemez. -/
theorem and_conf_absorbing (a b : Verdict) (h : a.status = .conf ∨ b.status = .conf) :
    (Verdict.and a b).status = .conf := by
  rcases h with ha | hb
  · simp [Verdict.and, ha, statusAnd]
  · cases ha' : a.status <;> simp [Verdict.and, ha', hb, statusAnd]

/-- `conf` durumu `Verdict.or` altinda da yutucudur. -/
theorem or_conf_absorbing (a b : Verdict) (h : a.status = .conf ∨ b.status = .conf) :
    (Verdict.or a b).status = .conf := by
  rcases h with ha | hb
  · simp [Verdict.or, ha, statusOr]
  · cases ha' : a.status <;> simp [Verdict.or, ha', hb, statusOr]

/-- Catismali bilesen iceren hicbir `and` veya `or` birlesimi `sat` durumuna donusmez
    ve `Entails` ile herhangi bir hedef iddiayi destekleyemez. -/
theorem conf_never_entails_under_and_or (a b : Verdict) (cid target : String)
    (h : a.status = .conf ∨ b.status = .conf) :
    ¬ Entails ⟨cid, Verdict.and a b⟩ target ∧ ¬ Entails ⟨cid, Verdict.or a b⟩ target := by
  have h1 := and_conf_absorbing a b h
  have h2 := or_conf_absorbing a b h
  constructor
  · intro ⟨_, hs⟩; rw [h1] at hs; exact nomatch hs
  · intro ⟨_, hs⟩; rw [h2] at hs; exact nomatch hs

/-- Farkli baglamlardaki iki norm arasinda `detectNormativeCollision` asla catisma uretmez. -/
theorem collision_requires_same_context (a b : NormEvalInput) (h : a.ctx ≠ b.ctx) :
    detectNormativeCollision a b = none := by
  have hbeq : (a.ctx == b.ctx) = false := beq_false_of_ne h
  simp [detectNormativeCollision, hbeq]

/-- Etkin istisna uygulanabilir kurali `defeatedByException` durumuna cevirir. -/
def applyDefeasible (prereq : RuleApplicability) (exc : RuleApplicability) (excCode : String) :
    RuleApplicability :=
  match prereq with
  | .inapplicablePrereq c  => .inapplicablePrereq c
  | .defeatedByException c => .defeatedByException c
  | .undetermined h t      =>
      match exc with
      | .applicable => .defeatedByException excCode
      | _           => .undetermined h t
  | .applicable            =>
      match exc with
      | .applicable             => .defeatedByException excCode
      | .inapplicablePrereq _   => .applicable
      | .defeatedByException _  => .applicable
      | .undetermined eh et     => .undetermined eh et

theorem defeasible_active_exception_defeats_applicable (excCode : String) :
    applyDefeasible .applicable .applicable excCode = .defeatedByException excCode := rfl

/-! ### Kopru 1: 6698 KVKK m. 5 & m. 6 yurt ici isleme sarti (7499/33 degisikligiyle) -/

/-- 6698 m. 5/1 & m. 5/2 (a..f) genel kisisel veri isleme sarti girdisi. -/
structure KvkkGeneralGroundInput where
  m5_1_explicitConsent            : TriBool := .no
  m5_2_a_expresslyProvidedByLaw   : TriBool := .no
  m5_2_b_vitalInterestImpossibility : TriBool := .no
  m5_2_c_contractNecessity        : TriBool := .no
  m5_2_ch_legalObligation         : TriBool := .no
  m5_2_d_madePublicBySubject      : TriBool := .no
  m5_2_e_rightEstablishment       : TriBool := .no
  m5_2_f_hasLegitimateInterest    : TriBool := .no
  m5_2_f_processingNecessary      : TriBool := .no
  m5_2_f_noHarmFundamentalRights  : TriBool := .no
  deriving DecidableEq, Repr

/-- 6698 m. 6/3 (a..g, 7499/33) & m. 6/4 ozel nitelikli kisisel veri isleme sarti girdisi.
    Bentler 01.06.2024'ten beri yururlukteki metindir; daha onceki islemeye uygulanmaz. -/
structure KvkkSpecialGroundInput where
  m6_3_a_explicitConsent          : TriBool := .no
  m6_3_b_expresslyProvidedByLaw   : TriBool := .no
  m6_3_c_vitalInterestImpossibility : TriBool := .no
  m6_3_ch_madePublicConsistent    : TriBool := .no
  m6_3_d_rightEstablishment       : TriBool := .no
  m6_3_e_publicHealthSecrecy      : TriBool := .no
  m6_3_f_employmentSocialSecurity : TriBool := .no
  m6_3_g_nonProfitMembers         : TriBool := .no
  /-- m. 6/4: Kurul tarafindan belirlenen yeterli onlemlerin alinmasi sarti. -/
  m6_4_boardSufficientMeasures    : TriBool := .unknown
  /-- m. 5/2-f mesru menfaatin tek basina ozel nitelikli veriye dayanak olamayacagini test eder. -/
  claimedM5_2_f_legitimateInterest : Bool := false
  deriving DecidableEq, Repr

inductive KvkkGroundRequest where
  | general (inp : KvkkGeneralGroundInput)
  | special (inp : KvkkSpecialGroundInput)
  deriving DecidableEq, Repr

def triToGroundVerdict (missingCode violCode : String) : TriBool → Verdict
  | .yes     => Verdict.mkSat
  | .no      => Verdict.mkViol violCode
  | .unknown => Verdict.mkUndet (.missingFact missingCode)

def evalM5_2_f (inp : KvkkGeneralGroundInput) : Verdict :=
  let v1 := triToGroundVerdict "kvkk_m5_2_f_interest_unknown" "kvkk_m5_2_f_no_interest" inp.m5_2_f_hasLegitimateInterest
  let v2 := triToGroundVerdict "kvkk_m5_2_f_necessity_unknown" "kvkk_m5_2_f_not_necessary" inp.m5_2_f_processingNecessary
  let v3 :=
    match inp.m5_2_f_noHarmFundamentalRights with
    | .yes     => Verdict.mkSat
    | .no      => Verdict.mkViol "kvkk_m5_2_f_harms_fundamental_rights"
    | .unknown => Verdict.mkUndet (.openTexture .mesruMenfaatDengesi6698)
  Verdict.and (Verdict.and v1 v2) v3

/-- 6698 m. 5 veya m. 6 isleme sarti mevcut mu? (m. 4/2, m. 10, m. 9 ve m. 28/2 kapsam disi.) -/
def evalKvkkProcessingGround : KvkkGroundRequest → Verdict
  | .general g =>
      Verdict.orAll "kvkk_m5_no_ground" [
        triToGroundVerdict "kvkk_m5_1_consent_unknown" "kvkk_m5_1_no_consent" g.m5_1_explicitConsent,
        triToGroundVerdict "kvkk_m5_2_a_unknown" "kvkk_m5_2_a_no" g.m5_2_a_expresslyProvidedByLaw,
        triToGroundVerdict "kvkk_m5_2_b_unknown" "kvkk_m5_2_b_no" g.m5_2_b_vitalInterestImpossibility,
        triToGroundVerdict "kvkk_m5_2_c_unknown" "kvkk_m5_2_c_no" g.m5_2_c_contractNecessity,
        triToGroundVerdict "kvkk_m5_2_ch_unknown" "kvkk_m5_2_ch_no" g.m5_2_ch_legalObligation,
        triToGroundVerdict "kvkk_m5_2_d_unknown" "kvkk_m5_2_d_no" g.m5_2_d_madePublicBySubject,
        triToGroundVerdict "kvkk_m5_2_e_unknown" "kvkk_m5_2_e_no" g.m5_2_e_rightEstablishment,
        evalM5_2_f g
      ]
  | .special s =>
      let ground :=
        Verdict.orAll "kvkk_m6_3_no_ground" [
          triToGroundVerdict "kvkk_m6_3_a_unknown" "kvkk_m6_3_a_no" s.m6_3_a_explicitConsent,
          triToGroundVerdict "kvkk_m6_3_b_unknown" "kvkk_m6_3_b_no" s.m6_3_b_expresslyProvidedByLaw,
          triToGroundVerdict "kvkk_m6_3_c_unknown" "kvkk_m6_3_c_no" s.m6_3_c_vitalInterestImpossibility,
          triToGroundVerdict "kvkk_m6_3_ch_unknown" "kvkk_m6_3_ch_no" s.m6_3_ch_madePublicConsistent,
          triToGroundVerdict "kvkk_m6_3_d_unknown" "kvkk_m6_3_d_no" s.m6_3_d_rightEstablishment,
          triToGroundVerdict "kvkk_m6_3_e_unknown" "kvkk_m6_3_e_no" s.m6_3_e_publicHealthSecrecy,
          triToGroundVerdict "kvkk_m6_3_f_unknown" "kvkk_m6_3_f_no" s.m6_3_f_employmentSocialSecurity,
          triToGroundVerdict "kvkk_m6_3_g_unknown" "kvkk_m6_3_g_no" s.m6_3_g_nonProfitMembers
        ]
      let measures :=
        triToGroundVerdict "kvkk_m6_4_board_measures_unknown" "kvkk_m6_4_no_board_measures" s.m6_4_boardSufficientMeasures
      Verdict.and ground measures

/-- Gecerli acik riza (m. 5/1) varken m. 5/2-f kosullari basarisiz veya belirsiz olsa dahi
    genel veri isleme sarti `.sat` kalir. -/
theorem kvkk_m5_consent_dominates_m5_2_f (g : KvkkGeneralGroundInput)
    (h : g.m5_1_explicitConsent = .yes) :
    (evalKvkkProcessingGround (.general g)).status = .sat := by
  have hne : ∀ x : Verdict, x.status ≠ .conf → (Verdict.or Verdict.mkSat x).status = .sat := by
    intro x hx
    cases hs : x.status <;> simp_all [Verdict.or, Verdict.mkSat, statusOr]
  have htri : ∀ m v t, (triToGroundVerdict m v t).status ≠ .conf := by
    intro m v t; cases t <;> simp [triToGroundVerdict, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet]
  have hm5f : (evalM5_2_f g).status ≠ .conf := by
    unfold evalM5_2_f
    cases g.m5_2_f_hasLegitimateInterest <;> cases g.m5_2_f_processingNecessary <;>
      cases g.m5_2_f_noHarmFundamentalRights <;>
      simp [triToGroundVerdict, Verdict.and, Verdict.mkSat, Verdict.mkViol, Verdict.mkUndet, statusAnd]
  simp only [evalKvkkProcessingGround, Verdict.orAll, List.foldl, h, triToGroundVerdict]
  have hstep : ∀ (a b : Verdict), a.status = .sat → b.status ≠ .conf → (Verdict.or a b).status = .sat := by
    intro a b ha hb
    cases hb' : b.status <;> simp_all [Verdict.or, statusOr]
  apply hstep _ _ _ hm5f
  apply hstep _ _ _ (htri _ _ _)
  apply hstep _ _ _ (htri _ _ _)
  apply hstep _ _ _ (htri _ _ _)
  apply hstep _ _ _ (htri _ _ _)
  apply hstep _ _ _ (htri _ _ _)
  apply hstep _ _ _ (htri _ _ _)
  rfl

/-- Ozel nitelikli veride m. 6/3 bentlerinin hicbiri saglanmiyorsa, yalnizca m. 5/2-f
    mesru menfaat iddiasi ile asla `.sat` uretilemez (7499/33). -/
theorem kvkk_m6_never_satisfied_by_m5_2_f_alone (claimed : Bool) (m64 : TriBool) :
    (evalKvkkProcessingGround (.special {
      m6_4_boardSufficientMeasures := m64,
      claimedM5_2_f_legitimateInterest := claimed
    })).status ≠ .sat := by
  cases claimed <;> cases m64 <;> decide

/-- Ozel nitelikli veride m. 6/4 Kurul onlemleri `.no` veya `.unknown` iken sonuc asla `.sat` olamaz. -/
theorem kvkk_m6_requires_m6_4_sufficient_measures (s : KvkkSpecialGroundInput)
    (h : s.m6_4_boardSufficientMeasures ≠ .yes) :
    (evalKvkkProcessingGround (.special s)).status ≠ .sat := by
  simp only [evalKvkkProcessingGround, Verdict.and]
  cases hm : s.m6_4_boardSufficientMeasures
  · exact absurd hm h
  · simp [triToGroundVerdict, Verdict.mkViol]
    cases hs : (Verdict.orAll "kvkk_m6_3_no_ground" _).status <;> simp [statusAnd]
  · simp [triToGroundVerdict, Verdict.mkUndet]
    cases hs : (Verdict.orAll "kvkk_m6_3_no_ground" _).status <;> simp [statusAnd]

/-! ### Kopru 2: 1475 m. 14 + 4857 m. 24, 25, 120, Gecici m. 1 kidem hakki -/

inductive SeveranceGround where
  | employerWithoutJustCause
  | employerJustCauseM25_I_III_IV
  | employeeJustCauseM24
  | employerJustCauseM25_II
  | employeeResignationOrdinary
  deriving DecidableEq, Repr

/-- Mevcut `IsKanunu4857.TerminationReason` ile uyumlu donusum koprusu. -/
def SeveranceGround.toTerminationReason : SeveranceGround → TerminationReason
  | .employerWithoutJustCause     => .employerWithoutJustCause
  | .employerJustCauseM25_I_III_IV => .employerWithoutJustCause
  | .employeeJustCauseM24         => .employeeJustCauseM24
  | .employerJustCauseM25_II      => .employerJustCauseM25_2
  | .employeeResignationOrdinary  => .employeeResignation

def SeveranceGround.grantsSeverance (g : SeveranceGround) : Bool :=
  qualifiesForSeverance g.toTerminationReason

structure SeveranceDisputeInput where
  /-- Mevcut `IsKanunu4857.computeSeveranceKurus` 365 gun yaklasik esigi. -/
  tenureDays          : Nat
  missingNoticeOrFact : Option String := none
  claimA              : SeveranceGround
  claimB              : SeveranceGround
  deriving DecidableEq, Repr

/-- Kidem tazminati hak kazanma sonucu (hukuka aykirilik/ihlal degil, hak durumu). -/
inductive EntitlementOutcome where
  | entitled
  | notEntitled (reasonCode : String)
  | undetermined (head : UncertaintyItem) (tail : List UncertaintyItem)
  deriving DecidableEq, Repr

def evalSeveranceEntitlement (inp : SeveranceDisputeInput) : EntitlementOutcome :=
  if inp.tenureDays < 365 then
    .notEntitled "1475_m14_tenure_lt_365"
  else
    match inp.missingNoticeOrFact with
    | some factCode => .undetermined (.missingFact factCode) []
    | none =>
        match inp.claimA.grantsSeverance, inp.claimB.grantsSeverance with
        | true, true   => .entitled
        | false, false => .notEntitled "1475_m14_both_grounds_excluded"
        | _, _         => .undetermined (.openTexture .hakliNeden4857) []

/-- 365 gun altinda (1475 m. 14 / 4857 m. 120 yaklasik gun esigi) hakli neden ihtilafina
    girilmeden `.notEntitled` doner. -/
theorem severance_under_365_short_circuits_dispute (inp : SeveranceDisputeInput)
    (h : inp.tenureDays < 365) :
    evalSeveranceEntitlement inp = .notEntitled "1475_m14_tenure_lt_365" := by
  simp [evalSeveranceEntitlement, h]

/-- Iki aday gerekce de kidem doguruyorsa (orn. isveren haksiz fesih vs. isci m. 24)
    ve olgu eksikligi yoksa ihtilaf hakki degistirmez: `.entitled`. -/
theorem severance_both_granting_dispute_entitled (inp : SeveranceDisputeInput)
    (ht : inp.tenureDays ≥ 365) (hm : inp.missingNoticeOrFact = none)
    (ha : inp.claimA.grantsSeverance = true) (hb : inp.claimB.grantsSeverance = true) :
    evalSeveranceEntitlement inp = .entitled := by
  have hlt : ¬ inp.tenureDays < 365 := Nat.not_lt.mpr ht
  simp [evalSeveranceEntitlement, hlt, hm, ha, hb]

/-- Iki aday gerekce de kidem dogurmuyorsa (orn. m. 25/II vs. olagan istifa)
    ve olgu eksikligi yoksa sonuc `.notEntitled` olur. -/
theorem severance_both_excluded_dispute_not_entitled (inp : SeveranceDisputeInput)
    (ht : inp.tenureDays ≥ 365) (hm : inp.missingNoticeOrFact = none)
    (ha : inp.claimA.grantsSeverance = false) (hb : inp.claimB.grantsSeverance = false) :
    evalSeveranceEntitlement inp = .notEntitled "1475_m14_both_grounds_excluded" := by
  have hlt : ¬ inp.tenureDays < 365 := Nat.not_lt.mpr ht
  simp [evalSeveranceEntitlement, hlt, hm, ha, hb]

/-! ### Kopru 3: 5237 TCK m. 31/2 kusur yetenegi tespiti -/

inductive TckCulpabilityStatus where
  | penaltyComputed (days : Nat)
  | noCriminalLiability
  | missingForensicAssessment (code : String)
  deriving DecidableEq, Repr

def evalTckCulpabilityStatus (inp : TckSentencingInput) : TckCulpabilityStatus :=
  match computeTypedPenaltyOutcome inp with
  | .computed days          => .penaltyComputed days
  | .noCriminalLiability    => .noCriminalLiability
  | .culpabilityUndetermined => .missingForensicAssessment "TCK_m31_2_kusur_yetenegi_tespiti"

theorem tck_m31_2_unknown_culpability_is_missing_fact (inp : TckSentencingInput)
    (h1 : 12 ≤ inp.age) (h2 : inp.age < 15) (h3 : inp.culpability12to14 = .undetermined) :
    evalTckCulpabilityStatus inp = .missingForensicAssessment "TCK_m31_2_kusur_yetenegi_tespiti" := by
  unfold evalTckCulpabilityStatus computeTypedPenaltyOutcome computeFinalPenaltyOutcome
  have h12 : ¬ inp.age < 12 := Nat.not_lt.mpr h1
  simp [h12, h2, h3]

/-! ### Derleme-zamani `example` regresyon ve pozitif ikiz kontrolleri (teorem sayimina katilmaz) -/

/-- Pozitif ikiz (NC13): acik doku hukmu `.undet` durumundadir, `.viol` degildir. -/
example : (Verdict.mkUndet (.openTexture .hakliNeden4857)).status = .undet := by decide

/-- Karma hucrede gerekce korunumu (`conf` + `viol` her iki listeyi de korur). -/
example :
    let ctx : NormContext := ⟨"controller", "retain_log", "2026-06-15"⟩
    let c : NormativeCollision := ⟨ctx, "SYN_NORM_A", "SYN_NORM_B"⟩
    let res := Verdict.and (Verdict.mkConf c) (Verdict.mkViol "V_EXTRA")
    res.status = .conf ∧ res.collisions = [c] ∧ res.violations = ["V_EXTRA"] := by
  decide

/-- Kurmaca iki-norm catisma sinamasi (gercek kanun degil, sentetik baglam testi). -/
example :
    let ctx : NormContext := ⟨"synthetic_actor", "synthetic_action", "2026-06-15"⟩
    let nA : NormEvalInput := ⟨"SYN_A", ctx, .obligatory, .applicable⟩
    let nB : NormEvalInput := ⟨"SYN_B", ctx, .prohibited, .applicable⟩
    detectNormativeCollision nA nB = some ⟨ctx, "SYN_A", "SYN_B"⟩ := by
  decide

end TrLaw.Reasoning.Verdict

/-
  TrLaw/ContractAudit.lean
  Emredici Kanun Hukmu - Sozlesme On-Denetim Cekirdegi (Mandatory-Statute vs.
  Contract Pre-Audit Engine) ve `lake exe trlaw audit-contract --stdin` Dogrulayicisi.

  Dort Turk hukuku sozlesme alaninda emredici kanun tavan ve tabanlarini sozlesme
  klozlarina uygulayarak gecerli, kismen gecersiz (tavan/tabana cekilmis), kesin
  gecersiz veya hakim takdirine tabi hukumleri Lean 4 cekirdeginde belirler:
    1. Konut / Catili Isyeri Kira Sozlesmesi (6098 TBK m. 342, 344, Gecici m. 1-2, m. 346; m. 648 yururluk 01.07.2012)
    2. Is Sozlesmesi ve Rekabet Yasagi (4857 m. 15, 17, 41-43, 53; Fazla Calisma Yon. m. 8-9; 6098 TBK m. 444-445)
    3. Borc / Faiz Kaydi (6098 TBK m. 88/2, m. 120/2; 6102 TTK m. 8/1 ticari is ayrimi)
    4. Sozlesmeye Gomulu KVKK Isleme Dayanak & Riza Kaydi (6698 KVKK m. 3/1-a, m. 5, m. 6)

  Tum teoremler sifir `sorry`, sifir `native_decide`, sifir ozel aksiyomla kanitlanmistir.
-/

import Lean.Data.Json
import TrLaw.Codes.IsKanunu4857
import TrLaw.TemporalDiff
import TrLaw.RuleGroupAudit

namespace TrLaw.ContractAudit

open Lean
open TrLaw.Iyuk
open TrLaw.Codes.IsKanunu4857
open TrLaw.TemporalDiff
open TrLaw.RuleGroupAudit

/-! ### 1. Ortak Sozlesme Denetim Sonucu -/

inductive ClauseStatus where
  | compliant
  | partiallyVoidCapped
  | partiallyVoidFloored
  | voidMandatory
  | needsJudicialReview
  | invalidInput
  deriving DecidableEq, Repr

def ClauseStatus.toString : ClauseStatus → String
  | .compliant            => "compliant"
  | .partiallyVoidCapped  => "partially_void_capped"
  | .partiallyVoidFloored => "partially_void_floored"
  | .voidMandatory        => "void_mandatory"
  | .needsJudicialReview  => "needs_judicial_review"
  | .invalidInput         => "invalid_input"

structure ClauseFinding where
  clauseId       : String
  statuteRef     : String
  status         : ClauseStatus
  effectiveValue : Option Nat := none
  detail         : String
  deriving DecidableEq, Repr

def worstStatus (statuses : List ClauseStatus) : ClauseStatus :=
  if statuses.contains .invalidInput then .invalidInput
  else if statuses.contains .voidMandatory then .voidMandatory
  else if statuses.contains .partiallyVoidCapped then .partiallyVoidCapped
  else if statuses.contains .partiallyVoidFloored then .partiallyVoidFloored
  else if statuses.contains .needsJudicialReview then .needsJudicialReview
  else .compliant

/-! ### 2. Alan A: Konut / Catili Isyeri Kira Sozlesmesi (6098 TBK m. 342, 344, Gecici 1-2, 346) -/

/-- 6098 sayili Turk Borclar Kanunu m. 648 yururluk tarihi: 1 Temmuz 2012. -/
def tbk6098EffectiveDate : SimpleDate := ⟨2012, 7, 1⟩

structure LeaseContractInput where
  renewalDate               : SimpleDate
  isResidential             : Bool
  isFiveYearDetermination   : Bool := false
  monthlyRentKurus          : Nat
  depositKurus              : Nat
  proposedIncreaseBps       : Nat
  tufe12mAvgBps             : Nat
  hasLatePenaltyClause      : Bool := false
  hasAccelerationClause     : Bool := false
  hasExtraPaymentObligation : Bool := false
  deriving DecidableEq, Repr

structure LeaseAuditResult where
  overallStatus             : ClauseStatus
  requiresJudicialReview    : Bool
  statutoryRentCapBps       : Nat
  effectiveRentIncreaseBps  : Option Nat
  effectiveDepositKurus     : Nat
  findings                  : List ClauseFinding
  deriving DecidableEq, Repr

/-- 6098 TBK m. 344/1 + Gecici m. 1 (7409/4) + Gecici m. 2 (7456/23) kira artis tavani (bps). -/
def statutoryLeaseRentCapBps (d : SimpleDate) (isResidential : Bool) (tufe12mAvgBps : Nat) : Nat :=
  tbk344StatutoryCapBps ⟨d, isResidential, tufe12mAvgBps⟩

def leaseCapCitation (d : SimpleDate) (isResidential : Bool) : String :=
  if isResidential && inDateWindow d tbkGecici1Start tbkGecici1End then
    "6098 TBK Gecici m. 1 (7409/4: 11.06.2022-01.07.2023 konut %25 tavani)"
  else if isResidential && inDateWindow d tbkGecici2Start tbkGecici2End then
    "6098 TBK Gecici m. 2 (7456/23: 02.07.2023-01.07.2024 konut %25 tavani)"
  else
    "6098 TBK m. 344/1 (TUFE 12 aylik ortalama tavani)"

def auditLeaseContract (inp : LeaseContractInput) : LeaseAuditResult :=
  if !isValidDiffDate inp.renewalDate ||
     !diffDateLe tbk6098EffectiveDate inp.renewalDate ||
     inp.monthlyRentKurus == 0 then
    { overallStatus := .invalidInput
      requiresJudicialReview := false
      statutoryRentCapBps := 0
      effectiveRentIncreaseBps := none
      effectiveDepositKurus := 0
      findings := [{
        clauseId := "lease_input_validation"
        statuteRef := "6098 TBK m. 342-346, m. 648"
        status := .invalidInput
        detail := "Gecersiz takvim tarihi, 6098 TBK yururlugu (01.07.2012) oncesi tarih veya sifir aylik kira bedeli."
      }] }
  else
    let capBps := statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps
    let maxDep := 3 * inp.monthlyRentKurus
    let effDep := Nat.min inp.depositKurus maxDep
    let depFinding : ClauseFinding :=
      if inp.depositKurus ≤ maxDep then
        { clauseId := "lease_deposit_m342"
          statuteRef := "6098 TBK m. 342/1"
          status := .compliant
          effectiveValue := some inp.depositKurus
          detail := "Guvence bedeli uc aylik kira siniri icindedir." }
      else
        { clauseId := "lease_deposit_m342"
          statuteRef := "6098 TBK m. 342/1"
          status := .partiallyVoidCapped
          effectiveValue := some maxDep
          detail := "Guvence uc aylik kira bedelini asiyor; asan kisim gecersizdir." }
    let effInc : Option Nat :=
      if inp.isFiveYearDetermination then none
      else some (Nat.min inp.proposedIncreaseBps capBps)
    let incFinding : ClauseFinding :=
      if inp.isFiveYearDetermination then
        { clauseId := "lease_rent_increase_m344"
          statuteRef := "6098 TBK m. 344/3"
          status := .needsJudicialReview
          effectiveValue := none
          detail := "Bes yil sonu yenilemede kira bedeli hakimce emsal ve hakkaniyete gore belirlenir; kesin oran otomatik saptanamaz." }
      else if inp.proposedIncreaseBps ≤ capBps then
        { clauseId := "lease_rent_increase_m344"
          statuteRef := leaseCapCitation inp.renewalDate inp.isResidential
          status := .compliant
          effectiveValue := some inp.proposedIncreaseBps
          detail := "Kira artis orani kanuni tavan icindedir." }
      else
        { clauseId := "lease_rent_increase_m344"
          statuteRef := leaseCapCitation inp.renewalDate inp.isResidential
          status := .partiallyVoidCapped
          effectiveValue := some capBps
          detail := "Kira artis orani kanuni tavani asiyor; fazla miktar yonunden gecersizdir." }
    let m346Violated :=
      inp.hasLatePenaltyClause || inp.hasAccelerationClause || inp.hasExtraPaymentObligation
    let m346Finding : ClauseFinding :=
      if m346Violated then
        { clauseId := "lease_tenant_protection_m346"
          statuteRef := "6098 TBK m. 346"
          status := .voidMandatory
          effectiveValue := none
          detail := "Kiraci aleyhine ceza kosulu, muacceliyet veya ek odeme kaydi kesin gecersizdir." }
      else
        { clauseId := "lease_tenant_protection_m346"
          statuteRef := "6098 TBK m. 346"
          status := .compliant
          effectiveValue := none
          detail := "TBK m. 346 kapsaminda yasakli kayit bulunmuyor." }
    let fs := [depFinding, incFinding, m346Finding]
    { overallStatus := worstStatus (fs.map (·.status))
      requiresJudicialReview := fs.any (fun f => f.status == .needsJudicialReview)
      statutoryRentCapBps := capBps
      effectiveRentIncreaseBps := effInc
      effectiveDepositKurus := effDep
      findings := fs }

/-! ### 3. Alan B: Is Sozlesmesi & Rekabet Yasagi (4857 m. 15, 17, 41-43, 53; TBK m. 444-445) -/

structure EmploymentContractInput where
  isCollectiveBargaining     : Bool := false
  probationMonths            : Nat
  tenureMonths               : Nat
  contractNoticeWeeks        : Nat
  annualOvertimeCapHours     : Nat
  hasWorkerOvertimeConsent   : Bool := false
  isUndergroundMining        : Bool := false
  isEmergencyM42_43          : Bool := false
  workerAge                  : Nat
  waivesAnnualLeave          : Bool := false
  contractAnnualLeaveDays    : Nat
  isSeasonalUnderOneYear     : Bool := false
  hasNonCompeteClause        : Bool := false
  ncWrittenForm              : Bool := false
  ncWorkerHasCapacity        : Bool := false
  ncProtectedInfoAndRisk     : Bool := false
  ncDurationMonths           : Nat := 0
  ncHasSpecialCircumstances  : Bool := false
  ncUnreasonableScope        : Bool := false
  deriving DecidableEq, Repr

structure EmploymentAuditResult where
  overallStatus              : ClauseStatus
  requiresJudicialReview     : Bool
  effectiveProbationMonths   : Nat
  effectiveNoticeWeeks       : Nat
  effectiveOvertimeCapHours  : Nat
  effectiveAnnualLeaveDays   : Nat
  effectiveNonCompeteMonths  : Option Nat
  findings                   : List ClauseFinding
  deriving DecidableEq, Repr

def auditEmploymentContract (inp : EmploymentContractInput) : EmploymentAuditResult :=
  let maxProb := if inp.isCollectiveBargaining then 4 else 2
  let effProb := Nat.min inp.probationMonths maxProb
  let probFinding : ClauseFinding :=
    if inp.probationMonths ≤ maxProb then
      { clauseId := "emp_probation_m15"
        statuteRef := "4857 s.K. m. 15/1"
        status := .compliant
        effectiveValue := some inp.probationMonths
        detail := "Deneme suresi kanuni sinir icindedir." }
    else
      { clauseId := "emp_probation_m15"
        statuteRef := "4857 s.K. m. 15/1"
        status := .partiallyVoidCapped
        effectiveValue := some maxProb
        detail := "Deneme suresi kanuni ust siniri (bireysel 2 ay / TIS 4 ay) asiyor." }

  let minNotice := noticeWeeks inp.tenureMonths
  let effNotice := Nat.max inp.contractNoticeWeeks minNotice
  let noticeFinding : ClauseFinding :=
    if inp.contractNoticeWeeks ≥ minNotice then
      { clauseId := "emp_notice_m17"
        statuteRef := "4857 s.K. m. 17/2-3"
        status := .compliant
        effectiveValue := some inp.contractNoticeWeeks
        detail := "Bildirim suresi kanuni asgari sureyi sagliyor." }
    else
      { clauseId := "emp_notice_m17"
        statuteRef := "4857 s.K. m. 17/2-3"
        status := .partiallyVoidFloored
        effectiveValue := some minNotice
        detail := "Bildirim suresi kanuni asgarinin altinda; 4857 m. 17 tabani uygulanir." }

  -- 4857 m. 41-43 + Fazla Calisma Yonetmeligi m. 8/1-a (18 yas alti yasagi) ve m. 9/1 (zorunlu/olaganustu hallerde onay aranmaz)
  let (effOt, otFinding) : Nat × ClauseFinding :=
    if inp.annualOvertimeCapHours == 0 then
      (0, { clauseId := "emp_overtime_m41"
            statuteRef := "4857 s.K. m. 41"
            status := .compliant
            effectiveValue := some 0
            detail := "Fazla calisma kaydi bulunmuyor." })
    else if inp.workerAge < 18 then
      (0, { clauseId := "emp_overtime_m41"
            statuteRef := "Fazla Calisma Yonetmeligi m. 8/1-a; 4857 s.K. m. 71"
            status := .voidMandatory
            effectiveValue := some 0
            detail := "18 yasini doldurmamis iscilere fazla calisma yaptirilamaz." })
    else if inp.isUndergroundMining && !inp.isEmergencyM42_43 then
      (0, { clauseId := "emp_overtime_m41"
            statuteRef := "4857 s.K. m. 41/9"
            status := .voidMandatory
            effectiveValue := some 0
            detail := "Yeralti maden islerinde m. 42-43 disinda fazla calisma yaptirilamaz." })
    else if !inp.isEmergencyM42_43 && !inp.hasWorkerOvertimeConsent then
      (0, { clauseId := "emp_overtime_m41"
            statuteRef := "4857 s.K. m. 41/7"
            status := .voidMandatory
            effectiveValue := some 0
            detail := "Olagsan fazla calismada iscinin onayi olmaksizin fazla calisma kaydi gecersizdir." })
    else if inp.annualOvertimeCapHours ≤ 270 then
      (inp.annualOvertimeCapHours,
        { clauseId := "emp_overtime_m41"
          statuteRef := if inp.isEmergencyM42_43 then
              "4857 s.K. m. 42-43; Fazla Calisma Yonetmeligi m. 9/1"
            else "4857 s.K. m. 41/8"
          status := .compliant
          effectiveValue := some inp.annualOvertimeCapHours
          detail := if inp.isEmergencyM42_43 then
              "Zorunlu veya olaganustu halde (m. 42-43) isci onayi aranmaksizin 270 saat icinde fazla calisma yapilabilir."
            else "Yillik fazla calisma siniri 270 saat icindedir." })
    else
      (270, { clauseId := "emp_overtime_m41"
              statuteRef := "4857 s.K. m. 41/8"
              status := .partiallyVoidCapped
              effectiveValue := some 270
              detail := "Yillik 270 saat fazla calisma ust siniri asiliyor; 270 saate cekilir." })

  let minLeave :=
    if inp.isSeasonalUnderOneYear then 0
    else annualLeaveDays (inp.tenureMonths / 12) inp.workerAge inp.isUndergroundMining
  let (effLeave, leaveFinding) : Nat × ClauseFinding :=
    if inp.waivesAnnualLeave then
      (minLeave, { clauseId := "emp_annual_leave_m53"
                   statuteRef := "4857 s.K. m. 53/2"
                   status := .voidMandatory
                   effectiveValue := some minLeave
                   detail := "Yillik ucretli izin hakkindan vazgecilemez; feragat kaydi kesin gecersizdir." })
    else if inp.contractAnnualLeaveDays ≥ minLeave then
      (inp.contractAnnualLeaveDays,
        { clauseId := "emp_annual_leave_m53"
          statuteRef := "4857 s.K. m. 53/4-6"
          status := .compliant
          effectiveValue := some inp.contractAnnualLeaveDays
          detail := "Yillik izin suresi kanuni asgari sureyi sagliyor." })
    else
      (minLeave,
        { clauseId := "emp_annual_leave_m53"
          statuteRef := "4857 s.K. m. 53/4-6"
          status := .partiallyVoidFloored
          effectiveValue := some minLeave
          detail := "Yillik izin kanuni asgarinin altinda; 4857 m. 53 tabani uygulanir." })

  -- 6098 TBK m. 444-445: m. 444 gecerlilik sartlari saglandiginda sure (m. 445/1) ve
  -- kapsam/hakim sinirlamasi (m. 445/2) ayri bulgular olarak raporlanir; biri digerini golgelemez.
  let (effNc, ncFindings) : Option Nat × List ClauseFinding :=
    if !inp.hasNonCompeteClause then
      (some 0, [{ clauseId := "emp_noncompete_tbk444_445"
                  statuteRef := "6098 TBK m. 444-445"
                  status := .compliant
                  effectiveValue := some 0
                  detail := "Rekabet yasagi kaydi bulunmuyor." }])
    else if !inp.ncWrittenForm || !inp.ncWorkerHasCapacity || !inp.ncProtectedInfoAndRisk then
      (some 0, [{ clauseId := "emp_noncompete_tbk444_445"
                  statuteRef := "6098 TBK m. 444"
                  status := .voidMandatory
                  effectiveValue := some 0
                  detail := "Yazili sekil, fiil ehliyeti veya korunan bilgi/onemli zarar sarti eksik; kayit gecersizdir." }])
    else
      let (effDur, durFinding) : Option Nat × ClauseFinding :=
        if inp.ncDurationMonths > 24 && !inp.ncHasSpecialCircumstances then
          (some 24, { clauseId := "emp_noncompete_duration_tbk445_1"
                      statuteRef := "6098 TBK m. 445/1"
                      status := .partiallyVoidCapped
                      effectiveValue := some 24
                      detail := "Ozel durum olmaksizin rekabet yasagi iki yili (24 ay) asamaz." })
        else if inp.ncDurationMonths > 24 && inp.ncHasSpecialCircumstances then
          (none, { clauseId := "emp_noncompete_duration_tbk445_1"
                   statuteRef := "6098 TBK m. 445/1-2"
                   status := .needsJudicialReview
                   effectiveValue := none
                   detail := "Iki yili asan ozel durum iddiasi hakim degerlendirmesine tabidir." })
        else
          (some inp.ncDurationMonths,
            { clauseId := "emp_noncompete_duration_tbk445_1"
              statuteRef := "6098 TBK m. 445/1"
              status := .compliant
              effectiveValue := some inp.ncDurationMonths
              detail := "Rekabet yasagi suresi iki yil (24 ay) siniri icindedir." })
      let scopeFinding : ClauseFinding :=
        if inp.ncUnreasonableScope then
          { clauseId := "emp_noncompete_scope_tbk445_2"
            statuteRef := "6098 TBK m. 445/1-2"
            status := .needsJudicialReview
            effectiveValue := none
            detail := "Yer, zaman veya is turu bakimindan asiri sinirlama TBK m. 445/2 uyarinca hakim sinirlamasina tabidir." }
        else
          { clauseId := "emp_noncompete_scope_tbk445_2"
            statuteRef := "6098 TBK m. 445/1"
            status := .compliant
            effectiveValue := none
            detail := "Rekabet yasagi yer ve is turu kapsaminda asiri sinirlama icermiyor." }
      let effFinal : Option Nat := if inp.ncUnreasonableScope then none else effDur
      (effFinal, [durFinding, scopeFinding])

  let fs := [probFinding, noticeFinding, otFinding, leaveFinding] ++ ncFindings
  { overallStatus := worstStatus (fs.map (·.status))
    requiresJudicialReview := fs.any (fun f => f.status == .needsJudicialReview)
    effectiveProbationMonths := effProb
    effectiveNoticeWeeks := effNotice
    effectiveOvertimeCapHours := effOt
    effectiveAnnualLeaveDays := effLeave
    effectiveNonCompeteMonths := effNc
    findings := fs }

/-! ### 4. Alan C: Borc / Faiz Kaydi (6098 TBK m. 88/2, m. 120/2; 6102 TTK m. 8/1) -/

structure InterestClauseInput where
  isCommercialBusiness        : Bool := false
  legalBaseInterestBps        : Nat
  contractBaseInterestBps     : Nat
  legalDefaultInterestBps     : Nat
  contractDefaultInterestBps  : Nat
  deriving DecidableEq, Repr

structure InterestAuditResult where
  overallStatus               : ClauseStatus
  effectiveBaseInterestBps    : Nat
  effectiveDefaultInterestBps : Nat
  findings                    : List ClauseFinding
  deriving DecidableEq, Repr

def auditInterestClause (inp : InterestClauseInput) : InterestAuditResult :=
  if inp.isCommercialBusiness then
    { overallStatus := .compliant
      effectiveBaseInterestBps := inp.contractBaseInterestBps
      effectiveDefaultInterestBps := inp.contractDefaultInterestBps
      findings := [{
        clauseId := "interest_commercial_ttk8"
        statuteRef := "6102 TTK m. 8/1"
        status := .compliant
        effectiveValue := some inp.contractBaseInterestBps
        detail := "Ticari islerde faiz orani serbestce belirlenir (TBK m. 88/2 ve m. 120/2 tavanlari uygulanmaz)."
      }] }
  else
    -- TBK m. 88/2: akdi faiz yasal faizin %50 fazlasini asamaz (`2 * contract <= 3 * legal`)
    let capBase := (3 * inp.legalBaseInterestBps) / 2
    let baseOk := 2 * inp.contractBaseInterestBps ≤ 3 * inp.legalBaseInterestBps
    let effBase := if baseOk then inp.contractBaseInterestBps else capBase
    let baseFinding : ClauseFinding :=
      if baseOk then
        { clauseId := "interest_base_tbk88"
          statuteRef := "6098 TBK m. 88/2"
          status := .compliant
          effectiveValue := some inp.contractBaseInterestBps
          detail := "Akdi faiz yasal faizin %50 fazlasi siniri icindedir." }
      else
        { clauseId := "interest_base_tbk88"
          statuteRef := "6098 TBK m. 88/2"
          status := .partiallyVoidCapped
          effectiveValue := some capBase
          detail := "Akdi faiz yasal faizin %50 fazlasini asiyor; asan kisim gecersizdir." }

    -- TBK m. 120/2: temerrut faizi yasal temerrut faizinin %100 fazlasini asamaz (`contract <= 2 * legal`)
    let capDef := 2 * inp.legalDefaultInterestBps
    let defOk := inp.contractDefaultInterestBps ≤ capDef
    let effDef := if defOk then inp.contractDefaultInterestBps else capDef
    let defFinding : ClauseFinding :=
      if defOk then
        { clauseId := "interest_default_tbk120"
          statuteRef := "6098 TBK m. 120/2"
          status := .compliant
          effectiveValue := some inp.contractDefaultInterestBps
          detail := "Temerrut faizi yasal temerrut faizinin %100 fazlasi siniri icindedir." }
      else
        { clauseId := "interest_default_tbk120"
          statuteRef := "6098 TBK m. 120/2"
          status := .partiallyVoidCapped
          effectiveValue := some capDef
          detail := "Temerrut faizi yasal temerrut faizinin %100 fazlasini asiyor; asan kisim gecersizdir." }

    let fs := [baseFinding, defFinding]
    { overallStatus := worstStatus (fs.map (·.status))
      effectiveBaseInterestBps := effBase
      effectiveDefaultInterestBps := effDef
      findings := fs }

/-! ### 5. Alan D: Sozlesmeye Gomulu KVKK Isleme Dayanak & Riza Kaydi (6698 KVKK m. 3/1-a, m. 5, m. 6) -/

structure KvkkConsentClauseInput where
  isSpecialCategoryData         : Bool := false
  hasNonConsentStatutoryBasis   : Bool := false
  hasConsentClause              : Bool := true
  isSpecificTopic               : Bool := false
  isInformed                    : Bool := false
  isFreelyGiven                 : Bool := false
  isBundledAsMandatoryCondition : Bool := false
  deriving DecidableEq, Repr

structure KvkkConsentAuditResult where
  overallStatus      : ClauseStatus
  processingLawful   : Bool
  consentClauseValid : Bool
  findings           : List ClauseFinding
  deriving DecidableEq, Repr

/-- KVKK m. 3/1-a + m. 5/6: Veri isleme dayanaginin hukukiligi (`processingLawful`) ile
    sozlesmeye gomulu riza klozunun gecerliligi (`consentClauseValid`) ayri ayri denetlenir. -/
def auditKvkkConsentClause (inp : KvkkConsentClauseInput) : KvkkConsentAuditResult :=
  let statBasisRef := if inp.isSpecialCategoryData then "6698 KVKK m. 6/3" else "6698 KVKK m. 5/2"
  let consentRef := if inp.isSpecialCategoryData then "6698 KVKK m. 3/1-a, m. 6/3-a" else "6698 KVKK m. 3/1-a, m. 5/1"
  let consentWellFormed :=
    inp.isSpecificTopic && inp.isInformed && inp.isFreelyGiven && !inp.isBundledAsMandatoryCondition
  let consentValid := if inp.hasConsentClause then consentWellFormed else true
  let procLawful := inp.hasNonConsentStatutoryBasis || (inp.hasConsentClause && consentWellFormed)
  let basisFinding : ClauseFinding :=
    if inp.hasNonConsentStatutoryBasis then
      { clauseId := "kvkk_processing_basis"
        statuteRef := statBasisRef
        status := .compliant
        detail := "Acik riza disinda kanuni isleme sarti mevcuttur." }
    else if inp.hasConsentClause && consentWellFormed then
      { clauseId := "kvkk_processing_basis"
        statuteRef := consentRef
        status := .compliant
        detail := "Veri isleme gecerli acik riza dayanagina oturmaktadir." }
    else
      { clauseId := "kvkk_processing_basis"
        statuteRef := statBasisRef
        status := .voidMandatory
        detail := "Ne kanuni isleme sarti ne de gecerli acik riza bulunmaktadir; isleme hukuka aykiridir." }
  let consentFinding : ClauseFinding :=
    if !inp.hasConsentClause then
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := consentRef
        status := .compliant
        detail := "Sozlesmede ayri acik riza klozu yer almiyor." }
    else if consentWellFormed then
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := consentRef
        status := .compliant
        detail := "Acik riza belirli konuya iliskin, bilgilendirmeye dayali, ozgur ve hizmet sartina baglanmamistir." }
    else
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := consentRef
        status := .voidMandatory
        detail := "Sozlesmedeki battaniye, bilgilendirilmemis veya hizmet sartina baglanmis riza klozu KVKK m. 3/1-a uyarinca gecersizdir (kanuni isleme sarti bulunsa dahi)." }
  let fs := [basisFinding, consentFinding]
  { overallStatus := worstStatus (fs.map (·.status))
    processingLawful := procLawful
    consentClauseValid := consentValid
    findings := fs }

/-! ### 6. Evrensel Emredici Hukuk Teoremleri (Sifir `sorry`, Sifir Ozel Aksiyom) -/

/-- 1. Gecersiz takvim tarihi, 6098 TBK yururlugu (01.07.2012) oncesi tarih veya sifir kira bedeli
    daima `.invalidInput` ile reddedilir ve `effectiveRentIncreaseBps = none` doner. -/
theorem lease_invalid_date_or_zero_rent_rejected (inp : LeaseContractInput)
    (hBad : isValidDiffDate inp.renewalDate = false ∨
            diffDateLe tbk6098EffectiveDate inp.renewalDate = false ∨
            inp.monthlyRentKurus = 0) :
    (auditLeaseContract inp).overallStatus = .invalidInput ∧
    (auditLeaseContract inp).effectiveRentIncreaseBps = none := by
  unfold auditLeaseContract
  rcases hBad with hD | hPre | hR
  · simp [hD]
  · simp [hPre]
  · simp [hR]

/-- 2. Bes yillik kira belirlemesinde (`TBK m. 344/3`) kesin artis orani otomatik saptanmaz (`none`)
    ve `requiresJudicialReview = true` doner. -/
theorem lease_five_year_determination_effective_none (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (h5y : inp.isFiveYearDetermination = true) :
    (auditLeaseContract inp).effectiveRentIncreaseBps = none ∧
    (auditLeaseContract inp).requiresJudicialReview = true := by
  have hRentNe : (inp.monthlyRentKurus == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold auditLeaseContract
  simp [hVal, hPost, hRentNe, h5y]

/-- 3. Gecerli ve 5 yil belirlemesi olmayan tum kira sozlesmelerinde yururlukteki artis orani
    `some v` olup kanuni tavani ASLA asamaz. -/
theorem lease_effective_rent_never_exceeds_statutory_cap (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hNo5 : inp.isFiveYearDetermination = false) :
    ∃ v, (auditLeaseContract inp).effectiveRentIncreaseBps = some v ∧
      v ≤ statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps := by
  have hRentNe : (inp.monthlyRentKurus == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  refine ⟨Nat.min inp.proposedIncreaseBps (statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps), ?_, Nat.min_le_right _ _⟩
  unfold auditLeaseContract
  simp [hVal, hPost, hRentNe, hNo5]

/-- 4. 11.06.2022 - 01.07.2024 arasinda yenilenen tum konut kiralarinda kanuni tavan
    ve uygulanacak artis orani ASLA %25'i (2500 bps) asamaz. -/
theorem lease_residential_25pct_cap_enforced_in_window (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hNo5 : inp.isFiveYearDetermination = false)
    (hRes : inp.isResidential = true)
    (hWin : inDateWindow inp.renewalDate tbkGecici1Start tbkGecici1End = true ∨
            inDateWindow inp.renewalDate tbkGecici2Start tbkGecici2End = true) :
    ∃ v, (auditLeaseContract inp).effectiveRentIncreaseBps = some v ∧ v ≤ 2500 := by
  rcases lease_effective_rent_never_exceeds_statutory_cap inp hVal hPost hRent hNo5 with ⟨v, hEq, hLe⟩
  have hStat : statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps ≤ 2500 := by
    unfold statutoryLeaseRentCapBps tbk344StatutoryCapBps
    rcases hWin with h1 | h2
    · simp [hRes, h1, Nat.min_le_left]
    · simp [hRes, h2, Nat.min_le_left]
  exact ⟨v, hEq, Nat.le_trans hLe hStat⟩

/-- 5. TBK m. 342/1: Guvence bedeli hicbir kira sozlesmesinde 3 aylik kirayi asamaz. -/
theorem lease_effective_deposit_never_exceeds_three_rents (inp : LeaseContractInput) :
    (auditLeaseContract inp).effectiveDepositKurus ≤ 3 * inp.monthlyRentKurus := by
  unfold auditLeaseContract
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

private theorem worstStatus_eq_voidMandatory_of_mem (xs : List ClauseStatus)
    (hNoInv : xs.contains .invalidInput = false)
    (hVoid : xs.contains .voidMandatory = true) :
    worstStatus xs = .voidMandatory := by
  unfold worstStatus
  rw [hNoInv, hVoid]
  simp

/-- 6. TBK m. 346: Gecerli bir kira sozlesmesinde ceza kosulu, muacceliyet veya ek odeme
    kaydi varsa genel sonuc daima `.voidMandatory` doner. -/
theorem lease_tbk346_prohibitions_always_void (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hProhib : inp.hasLatePenaltyClause = true ∨
               inp.hasAccelerationClause = true ∨
               inp.hasExtraPaymentObligation = true) :
    (auditLeaseContract inp).overallStatus = .voidMandatory := by
  have hRentNe : (inp.monthlyRentKurus == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hViol : (inp.hasLatePenaltyClause || inp.hasAccelerationClause || inp.hasExtraPaymentObligation) = true := by
    rcases hProhib with h1 | h2 | h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
  unfold auditLeaseContract
  simp only [hVal, hPost, Bool.not_true, hRentNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hViol]
  apply worstStatus_eq_voidMandatory_of_mem
  · simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
    repeat (first | split | simp)
  · simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
    simp

/-- 7. 4857 m. 15/1: Etkin deneme suresi bireysel sozlesmede 2 ayi, TIS'te 4 ayi asamaz. -/
theorem employment_probation_capped_universally (inp : EmploymentContractInput) :
    (auditEmploymentContract inp).effectiveProbationMonths ≤
      (if inp.isCollectiveBargaining then 4 else 2) := by
  unfold auditEmploymentContract
  exact Nat.min_le_right _ _

/-- 8. 4857 m. 17/2-3: Etkin bildirim suresi kanuni asgari ihbar suresinin altina inemez. -/
theorem employment_notice_never_below_statutory_floor (inp : EmploymentContractInput) :
    noticeWeeks inp.tenureMonths ≤ (auditEmploymentContract inp).effectiveNoticeWeeks := by
  unfold auditEmploymentContract
  exact Nat.le_max_right _ _

private theorem bool_or_eq_false {a b : Bool} (ha : a = false) (hb : b = false) :
    (a || b) = false := by
  simp [ha, hb]

/-- 9. Fazla Calisma Yonetmeligi m. 8/1-a: 18 yas alti iscide fazla calisma kaydi daima
    `.voidMandatory` sonucunu verir ve etkin fazla calisma 0 saat olur. -/
theorem employment_minor_overtime_always_void (inp : EmploymentContractInput)
    (hMinor : inp.workerAge < 18)
    (hPosOt : inp.annualOvertimeCapHours > 0) :
    (auditEmploymentContract inp).effectiveOvertimeCapHours = 0 ∧
    (auditEmploymentContract inp).overallStatus = .voidMandatory := by
  have hOtNe : (inp.annualOvertimeCapHours == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  constructor
  · unfold auditEmploymentContract
    simp [hOtNe, hMinor]
  · unfold auditEmploymentContract
    simp only [hOtNe, Bool.false_eq_true, ↓reduceIte, hMinor]
    apply worstStatus_eq_voidMandatory_of_mem
    · simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
        List.contains_cons, List.contains_nil, Bool.or_false]
      apply bool_or_eq_false
      · apply bool_or_eq_false
        · repeat (first | split | rfl)
        · apply bool_or_eq_false
          · repeat (first | split | rfl)
          · apply bool_or_eq_false
            · rfl
            · repeat (first | split | rfl)
      · split
        · rfl
        · split
          · rfl
          · simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
            apply bool_or_eq_false
            · repeat (first | split | rfl)
            · repeat (first | split | rfl)
    · simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
        List.contains_cons, List.contains_nil, Bool.or_false]
      simp

/-- 10. 4857 m. 41/8: Etkin yillik fazla calisma siniri hicbir kosulda 270 saati asamaz. -/
theorem employment_overtime_never_exceeds_270 (inp : EmploymentContractInput) :
    (auditEmploymentContract inp).effectiveOvertimeCapHours ≤ 270 := by
  unfold auditEmploymentContract
  dsimp only
  split
  · exact Nat.zero_le 270
  · split
    · exact Nat.zero_le 270
    · split
      · exact Nat.zero_le 270
      · split
        · exact Nat.zero_le 270
        · split
          · assumption
          · exact Nat.le_refl 270

/-- 11. 4857 m. 53/2: Yillik izinden feragat kaydi daima `.voidMandatory` sonucunu uretir. -/
theorem employment_leave_waiver_always_void (inp : EmploymentContractInput)
    (hWaive : inp.waivesAnnualLeave = true) :
    (auditEmploymentContract inp).overallStatus = .voidMandatory := by
  unfold auditEmploymentContract
  simp only [hWaive, ↓reduceIte]
  apply worstStatus_eq_voidMandatory_of_mem
  · simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
      List.contains_cons, List.contains_nil, Bool.or_false]
    apply bool_or_eq_false
    · apply bool_or_eq_false
      · repeat (first | split | rfl)
      · apply bool_or_eq_false
        · repeat (first | split | rfl)
        · apply bool_or_eq_false
          · repeat (first | split | rfl)
          · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]
          apply bool_or_eq_false
          · repeat (first | split | rfl)
          · repeat (first | split | rfl)
  · simp only [List.map_append, List.map_cons, List.map_nil, List.contains_append,
      List.contains_cons, List.contains_nil, Bool.or_false]
    simp

/-- 12. 4857 m. 53/4-6: Mevsimlik olmayan iscide etkin yillik izin kanuni tabanin altina inemez. -/
theorem employment_leave_never_below_statutory_floor (inp : EmploymentContractInput)
    (hNotSeasonal : inp.isSeasonalUnderOneYear = false) :
    annualLeaveDays (inp.tenureMonths / 12) inp.workerAge inp.isUndergroundMining ≤
      (auditEmploymentContract inp).effectiveAnnualLeaveDays := by
  unfold auditEmploymentContract
  simp only [hNotSeasonal, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Nat.le_refl _
  · split
    · assumption
    · exact Nat.le_refl _

/-- 13. 6098 TBK m. 444-445: Ozel durum olmaksizin belirlenen etkin rekabet yasagi 24 ayi asamaz;
    asiri kapsam varsa `requiresJudicialReview = true` daima korunur (sure tavani tarafindan golgelenmez). -/
theorem employment_noncompete_scope_never_shadowed (inp : EmploymentContractInput)
    (hHas : inp.hasNonCompeteClause = true)
    (hWr : inp.ncWrittenForm = true)
    (hCap : inp.ncWorkerHasCapacity = true)
    (hInfo : inp.ncProtectedInfoAndRisk = true)
    (hUnr : inp.ncUnreasonableScope = true) :
    (auditEmploymentContract inp).requiresJudicialReview = true ∧
    (auditEmploymentContract inp).effectiveNonCompeteMonths = none := by
  unfold auditEmploymentContract
  simp [hHas, hWr, hCap, hInfo, hUnr]

/-- 14. 6098 TBK m. 88/2 ve m. 120/2: Ticari olmayan iste etkin akdi faiz %50 fazlasini,
    etkin temerrut faizi %100 fazlasini ASLA asamaz. -/
theorem interest_noncommercial_tbk88_and_120_enforced (inp : InterestClauseInput)
    (hNonComm : inp.isCommercialBusiness = false) :
    2 * (auditInterestClause inp).effectiveBaseInterestBps ≤ 3 * inp.legalBaseInterestBps ∧
    (auditInterestClause inp).effectiveDefaultInterestBps ≤ 2 * inp.legalDefaultInterestBps := by
  unfold auditInterestClause
  simp only [hNonComm, Bool.false_eq_true, ↓reduceIte]
  constructor
  · split
    · assumption
    · omega
  · split
    · assumption
    · exact Nat.le_refl _

/-- 15. 6102 TTK m. 8/1: Ticari iste TBK m. 88/2 ve m. 120/2 tavanlari uygulanmaz; sozlesme orani korunur. -/
theorem interest_commercial_ttk8_exempt_from_tbk_caps (inp : InterestClauseInput)
    (hComm : inp.isCommercialBusiness = true) :
    (auditInterestClause inp).overallStatus = .compliant ∧
    (auditInterestClause inp).effectiveBaseInterestBps = inp.contractBaseInterestBps ∧
    (auditInterestClause inp).effectiveDefaultInterestBps = inp.contractDefaultInterestBps := by
  unfold auditInterestClause
  simp [hComm]

/-- 16. 6698 KVKK m. 3/1-a + m. 5/6: Sozlesmeye gomulu riza klozu kusurluysa, baska kanuni
    isleme sarti bulunsa dahi `consentClauseValid = false` ve `overallStatus = .voidMandatory` olur;
    buna karsilik kanuni isleme sarti `processingLawful = true` olarak ayri korunur. -/
theorem kvkk_defective_consent_clause_flagged_even_with_statutory_basis (inp : KvkkConsentClauseInput)
    (hStat : inp.hasNonConsentStatutoryBasis = true)
    (hHasClause : inp.hasConsentClause = true)
    (hDefect : inp.isSpecificTopic = false ∨ inp.isInformed = false ∨
               inp.isFreelyGiven = false ∨ inp.isBundledAsMandatoryCondition = true) :
    (auditKvkkConsentClause inp).processingLawful = true ∧
    (auditKvkkConsentClause inp).consentClauseValid = false ∧
    (auditKvkkConsentClause inp).overallStatus = .voidMandatory := by
  have hBad : (inp.isSpecificTopic && inp.isInformed && inp.isFreelyGiven && !inp.isBundledAsMandatoryCondition) = false := by
    rcases hDefect with h1 | h2 | h3 | h4
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp [h4]
  unfold auditKvkkConsentClause worstStatus
  simp [hStat, hHasClause, hBad]

/-- 17. Somut sinir ve emredici kural taniklari (`by decide`, sifir `sorry`). -/
theorem contract_audit_verified_boundaries :
    -- 2023 konut %25 tavani (%60 -> some 2500)
    (auditLeaseContract ⟨⟨2023, 10, 1⟩, true, false, 1500000, 3000000, 6000, 5500, false, false, false⟩).overallStatus = .partiallyVoidCapped ∧
    (auditLeaseContract ⟨⟨2023, 10, 1⟩, true, false, 1500000, 3000000, 6000, 5500, false, false, false⟩).effectiveRentIncreaseBps = some 2500 ∧
    -- 1910 (TBK 6098 yururluk oncesi) -> invalidInput
    (auditLeaseContract ⟨⟨1910, 1, 1⟩, true, false, 1500000, 3000000, 2000, 5500, false, false, false⟩).overallStatus = .invalidInput ∧
    -- 5 yil belirleme -> effectiveRentIncreaseBps = none, requiresJudicialReview = true
    (auditLeaseContract ⟨⟨2025, 5, 1⟩, true, true, 1500000, 3000000, 9000, 4500, false, false, false⟩).effectiveRentIncreaseBps = none ∧
    (auditLeaseContract ⟨⟨2025, 5, 1⟩, true, true, 1500000, 3000000, 9000, 4500, false, false, false⟩).requiresJudicialReview = true ∧
    -- 17 yasinda iscide 20 saat fazla calisma -> voidMandatory
    (auditEmploymentContract ⟨false, 2, 12, 4, 20, true, false, false, 17, false, 20, false, false, false, false, false, 0, false, false⟩).overallStatus = .voidMandatory ∧
    -- Yeralti maden + m. 42-43 olaganustu hal + onay=false (35 yas) -> compliant
    (auditEmploymentContract ⟨false, 2, 36, 6, 120, false, true, true, 35, false, 18, false, false, false, false, false, 0, false, false⟩).overallStatus = .compliant ∧
    -- 36 ay rekabet yasagi + asiri kapsam -> requiresJudicialReview = true ve effectiveNonCompeteMonths = none
    (auditEmploymentContract ⟨false, 2, 24, 6, 100, true, false, false, 35, false, 14, false, true, true, true, true, 36, false, true⟩).requiresJudicialReview = true ∧
    -- TBK m. 88/120 ticari olmayan vs TTK m. 8 ticari
    (auditInterestClause ⟨false, 2400, 4000, 2400, 4800⟩).effectiveBaseInterestBps = 3600 ∧
    (auditInterestClause ⟨true, 2400, 4000, 2400, 6000⟩).overallStatus = .compliant ∧
    -- KVKK kanuni sart + riza klozu yok -> compliant; kanuni sart + kusurlu riza klozu -> processingLawful=true, consentClauseValid=false
    (auditKvkkConsentClause ⟨false, true, false, false, false, false, false⟩).overallStatus = .compliant ∧
    (auditKvkkConsentClause ⟨false, true, true, false, false, false, true⟩).processingLawful = true ∧
    (auditKvkkConsentClause ⟨false, true, true, false, false, false, true⟩).consentClauseValid = false := by
  decide

/-! ### 7. `lake exe trlaw audit-contract --stdin` Kati JSON Arayuzu (Zero-Default, Unknown-Key Reject) -/

private def parseStrictIsoDate (k s : String) : Except String SimpleDate :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 then
      .error s!"invalid_iso_date:{k}"
    else
      match ys.toNat?, ms.toNat?, ds.toNat? with
      | some y, some m, some d =>
        let dt : SimpleDate := ⟨y, m, d⟩
        if isValidDiffDate dt then .ok dt else .error s!"invalid_calendar_date:{k}"
      | _, _, _ => .error s!"invalid_iso_date:{k}"
  | _ => .error s!"invalid_iso_date:{k}"

private def rejectUnknownKeys (j : Json) (allowed : List String) : Except String Unit :=
  match j with
  | .obj m =>
    m.foldl (init := .ok ()) fun acc k _ => do
      let _ ← acc
      if allowed.contains k then .ok ()
      else .error s!"unknown_field:{k}"
  | _ => .error "expected_json_object"

private def divByTenExact (m : Nat) : Nat → Option Nat
  | 0 => some m
  | e + 1 =>
    if m == 0 then some 0
    else if m % 10 == 0 then divByTenExact (m / 10) e
    else none

private def parseExactNonNegInt (k : String) (n : JsonNumber) : Except String Nat :=
  if n.mantissa < 0 then
    .error s!"invalid_nat:{k}"
  else
    match divByTenExact n.mantissa.toNat n.exponent with
    | some v => .ok v
    | none => .error s!"invalid_nat:{k}"

private def reqStr (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .ok (.str s) => .ok s
  | _ => .error s!"missing_or_invalid_string:{k}"

private def reqNat (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .ok (.num n) => parseExactNonNegInt k n
  | _ => .error s!"missing_or_invalid_nat:{k}"

private def optNat (j : Json) (k : String) (dflt : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => .ok dflt
  | .ok (.num n) => parseExactNonNegInt k n
  | .ok _ => .error s!"invalid_nat:{k}"

private def reqBool (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => .ok b
  | _ => .error s!"missing_or_invalid_bool:{k}"

private def optBool (j : Json) (k : String) (dflt : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => .ok dflt
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"invalid_bool:{k}"

private def optNatToJson : Option Nat → Json
  | some v => Json.num v
  | none   => Json.null

private def findingToJson (f : ClauseFinding) : Json :=
  Json.mkObj [
    ("clauseId", Json.str f.clauseId),
    ("statuteRef", Json.str f.statuteRef),
    ("status", Json.str f.status.toString),
    ("effectiveValue", optNatToJson f.effectiveValue),
    ("detail", Json.str f.detail)
  ]

private def leaseAllowedKeys : List String := [
  "domain", "renewalDate", "isResidential", "isFiveYearDetermination",
  "monthlyRentKurus", "depositKurus", "proposedIncreaseBps", "tufe12mAvgBps",
  "hasLatePenaltyClause", "hasAccelerationClause", "hasExtraPaymentObligation"
]

private def employmentAllowedKeys : List String := [
  "domain", "isCollectiveBargaining", "probationMonths", "tenureMonths",
  "contractNoticeWeeks", "annualOvertimeCapHours", "hasWorkerOvertimeConsent",
  "isUndergroundMining", "isEmergencyM42_43", "workerAge", "waivesAnnualLeave",
  "contractAnnualLeaveDays", "isSeasonalUnderOneYear", "hasNonCompeteClause",
  "ncWrittenForm", "ncWorkerHasCapacity", "ncProtectedInfoAndRisk",
  "ncDurationMonths", "ncHasSpecialCircumstances", "ncUnreasonableScope"
]

private def interestAllowedKeys : List String := [
  "domain", "isCommercialBusiness", "legalBaseInterestBps",
  "contractBaseInterestBps", "legalDefaultInterestBps", "contractDefaultInterestBps"
]

private def kvkkAllowedKeys : List String := [
  "domain", "isSpecialCategoryData", "hasNonConsentStatutoryBasis",
  "hasConsentClause", "isSpecificTopic", "isInformed",
  "isFreelyGiven", "isBundledAsMandatoryCondition"
]

def evalContractAuditJson (j : Json) : Except String Json := do
  let domain ← reqStr j "domain"
  match domain with
  | "lease_tbk" =>
    rejectUnknownKeys j leaseAllowedKeys
    let dStr ← reqStr j "renewalDate"
    let rDate ← parseStrictIsoDate "renewalDate" dStr
    if !diffDateLe tbk6098EffectiveDate rDate then
      .error "date_before_tbk6098_effective:renewalDate"
    else
      let isRes ← reqBool j "isResidential"
      let is5y ← optBool j "isFiveYearDetermination" false
      let rent ← reqNat j "monthlyRentKurus"
      let dep ← reqNat j "depositKurus"
      let propInc ← reqNat j "proposedIncreaseBps"
      let tufe ← reqNat j "tufe12mAvgBps"
      let latePen ← optBool j "hasLatePenaltyClause" false
      let accel ← optBool j "hasAccelerationClause" false
      let extra ← optBool j "hasExtraPaymentObligation" false
      if rent == 0 then
        .error "invalid_monthly_rent:zero"
      else
        let res := auditLeaseContract {
          renewalDate := rDate
          isResidential := isRes
          isFiveYearDetermination := is5y
          monthlyRentKurus := rent
          depositKurus := dep
          proposedIncreaseBps := propInc
          tufe12mAvgBps := tufe
          hasLatePenaltyClause := latePen
          hasAccelerationClause := accel
          hasExtraPaymentObligation := extra
        }
        .ok <| Json.mkObj [
          ("status", Json.str "ok"),
          ("domain", Json.str domain),
          ("overallStatus", Json.str res.overallStatus.toString),
          ("requiresJudicialReview", Json.bool res.requiresJudicialReview),
          ("statutoryRentCapBps", Json.num res.statutoryRentCapBps),
          ("effectiveRentIncreaseBps", optNatToJson res.effectiveRentIncreaseBps),
          ("effectiveDepositKurus", Json.num res.effectiveDepositKurus),
          ("findings", Json.arr (res.findings.map findingToJson).toArray)
        ]
  | "employment_4857_tbk" =>
    rejectUnknownKeys j employmentAllowedKeys
    let isCba ← optBool j "isCollectiveBargaining" false
    let prob ← reqNat j "probationMonths"
    let ten ← reqNat j "tenureMonths"
    let notice ← reqNat j "contractNoticeWeeks"
    let ot ← reqNat j "annualOvertimeCapHours"
    let ug ← optBool j "isUndergroundMining" false
    let emerg ← optBool j "isEmergencyM42_43" false
    -- Fail-closed: ordinary positive overtime requires explicit worker consent boolean (no silent true default)
    let otCons ←
      if ot > 0 && !emerg then reqBool j "hasWorkerOvertimeConsent"
      else optBool j "hasWorkerOvertimeConsent" false
    let age ← reqNat j "workerAge"
    let waive ← optBool j "waivesAnnualLeave" false
    let leave ← reqNat j "contractAnnualLeaveDays"
    let seas ← optBool j "isSeasonalUnderOneYear" false
    let hasNc ← optBool j "hasNonCompeteClause" false
    -- Fail-closed: active non-compete clause requires explicit TBK m. 444/445 facts
    let ncWr ← if hasNc then reqBool j "ncWrittenForm" else optBool j "ncWrittenForm" false
    let ncCap ← if hasNc then reqBool j "ncWorkerHasCapacity" else optBool j "ncWorkerHasCapacity" false
    let ncInfo ← if hasNc then reqBool j "ncProtectedInfoAndRisk" else optBool j "ncProtectedInfoAndRisk" false
    let ncDur ← if hasNc then reqNat j "ncDurationMonths" else optNat j "ncDurationMonths" 0
    let ncSpec ← optBool j "ncHasSpecialCircumstances" false
    let ncScope ← optBool j "ncUnreasonableScope" false
    let res := auditEmploymentContract {
      isCollectiveBargaining := isCba
      probationMonths := prob
      tenureMonths := ten
      contractNoticeWeeks := notice
      annualOvertimeCapHours := ot
      hasWorkerOvertimeConsent := otCons
      isUndergroundMining := ug
      isEmergencyM42_43 := emerg
      workerAge := age
      waivesAnnualLeave := waive
      contractAnnualLeaveDays := leave
      isSeasonalUnderOneYear := seas
      hasNonCompeteClause := hasNc
      ncWrittenForm := ncWr
      ncWorkerHasCapacity := ncCap
      ncProtectedInfoAndRisk := ncInfo
      ncDurationMonths := ncDur
      ncHasSpecialCircumstances := ncSpec
      ncUnreasonableScope := ncScope
    }
    .ok <| Json.mkObj [
      ("status", Json.str "ok"),
      ("domain", Json.str domain),
      ("overallStatus", Json.str res.overallStatus.toString),
      ("requiresJudicialReview", Json.bool res.requiresJudicialReview),
      ("effectiveProbationMonths", Json.num res.effectiveProbationMonths),
      ("effectiveNoticeWeeks", Json.num res.effectiveNoticeWeeks),
      ("effectiveOvertimeCapHours", Json.num res.effectiveOvertimeCapHours),
      ("effectiveAnnualLeaveDays", Json.num res.effectiveAnnualLeaveDays),
      ("effectiveNonCompeteMonths", optNatToJson res.effectiveNonCompeteMonths),
      ("findings", Json.arr (res.findings.map findingToJson).toArray)
    ]
  | "interest_tbk_ttk" =>
    rejectUnknownKeys j interestAllowedKeys
    let isComm ← reqBool j "isCommercialBusiness"
    let legBase ← reqNat j "legalBaseInterestBps"
    let conBase ← reqNat j "contractBaseInterestBps"
    let legDef ← reqNat j "legalDefaultInterestBps"
    let conDef ← reqNat j "contractDefaultInterestBps"
    let res := auditInterestClause {
      isCommercialBusiness := isComm
      legalBaseInterestBps := legBase
      contractBaseInterestBps := conBase
      legalDefaultInterestBps := legDef
      contractDefaultInterestBps := conDef
    }
    .ok <| Json.mkObj [
      ("status", Json.str "ok"),
      ("domain", Json.str domain),
      ("overallStatus", Json.str res.overallStatus.toString),
      ("effectiveBaseInterestBps", Json.num res.effectiveBaseInterestBps),
      ("effectiveDefaultInterestBps", Json.num res.effectiveDefaultInterestBps),
      ("findings", Json.arr (res.findings.map findingToJson).toArray)
    ]
  | "kvkk_consent" =>
    rejectUnknownKeys j kvkkAllowedKeys
    let isSpec ← optBool j "isSpecialCategoryData" false
    let hasStat ← optBool j "hasNonConsentStatutoryBasis" false
    let hasClause ← reqBool j "hasConsentClause"
    let specTop ← if hasClause then reqBool j "isSpecificTopic" else optBool j "isSpecificTopic" false
    let inf ← if hasClause then reqBool j "isInformed" else optBool j "isInformed" false
    let free ← if hasClause then reqBool j "isFreelyGiven" else optBool j "isFreelyGiven" false
    let bundled ← if hasClause then reqBool j "isBundledAsMandatoryCondition" else optBool j "isBundledAsMandatoryCondition" false
    let res := auditKvkkConsentClause {
      isSpecialCategoryData := isSpec
      hasNonConsentStatutoryBasis := hasStat
      hasConsentClause := hasClause
      isSpecificTopic := specTop
      isInformed := inf
      isFreelyGiven := free
      isBundledAsMandatoryCondition := bundled
    }
    .ok <| Json.mkObj [
      ("status", Json.str "ok"),
      ("domain", Json.str domain),
      ("overallStatus", Json.str res.overallStatus.toString),
      ("processingLawful", Json.bool res.processingLawful),
      ("consentClauseValid", Json.bool res.consentClauseValid),
      ("findings", Json.arr (res.findings.map findingToJson).toArray)
    ]
  | other => .error s!"unknown_contract_domain:{other}"

def runAuditContractStdin : IO Nat := do
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  match Json.parse raw with
  | .error e =>
    IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str s!"json_parse_error:{e}")]).compress
    return 1
  | .ok j =>
    match evalContractAuditJson j with
    | .error e =>
      IO.println (Json.mkObj [("status", Json.str "error"), ("error", Json.str e)]).compress
      return 1
    | .ok out =>
      IO.println out.compress
      return 0

end TrLaw.ContractAudit

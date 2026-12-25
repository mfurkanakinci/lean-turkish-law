/-
  TrLaw/ContractAudit.lean
  Emredici Kanun Hukmu - Sozlesme On-Denetim Cekirdegi (Mandatory-Statute vs.
  Contract Pre-Audit Engine) ve `lake exe trlaw audit-contract --stdin` Dogrulayicisi.

  Dort Turk hukuku sozlesme alaninda emredici kanun tavan ve tabanlarini sozlesme
  klozlarina uygulayarak gecerli, kismen gecersiz (tavan/tabana cekilmis), kesin
  gecersiz veya hakim takdirine tabi hukumleri Lean 4 cekirdeginde belirler:
    1. Konut / Catili Isyeri Kira Sozlesmesi (6098 TBK m. 342, 344, Gecici m. 1-2, m. 346; m. 648 yururluk 01.07.2012; 6217 Gecici m. 2)
    2. Is Sozlesmesi ve Rekabet Yasagi (4857 m. 15, 17, 41-43, 53; Fazla Calisma Yon. m. 8-9; 6098 TBK m. 444-445)
    3. Borc / Faiz Kaydi (6098 TBK m. 88, m. 120; 6102 TTK m. 8/1 ve 8/3; 3095 m. 2)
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

/-- 6217 sayili Kanun Gecici m. 2: tacir veya tuzel kisi kiracinin isyeri kirasinda TBK
    m. 342, 344 ve 346 (ve diger sayilan maddeler) 1/7/2012'den itibaren 8 yil uygulanmaz. -/
def lease6217SuspensionEnd : SimpleDate := ⟨2020, 7, 1⟩

structure LeaseContractInput where
  renewalDate               : SimpleDate
  isResidential             : Bool
  /-- Mahkemeden m. 344/3 uyarinca bes yillik kira belirlemesi isteniyor mu? Istenmiyorsa bes
      yildan sonra da anlasilan artis tavana tabi sayilir (varsayilan okuma). -/
  isFiveYearDetermination   : Bool := false
  monthlyRentKurus          : Nat
  depositKurus              : Nat
  proposedIncreaseBps       : Nat
  tufe12mAvgBps             : Nat
  hasLatePenaltyClause      : Bool := false
  hasAccelerationClause     : Bool := false
  hasExtraPaymentObligation : Bool := false
  /-- 6217 Gecici m. 2: kiraci tacir veya ozel/kamu hukuku tuzel kisisi mi? Yalnizca
      01.07.2020 oncesi isyeri kiralarinda onem tasir. -/
  tenantIsMerchantOrLegalPerson : Option Bool := none
  /-- Kira bedeli yabanci para olarak mi kararlastirildi (m. 344/4)? -/
  isForeignCurrency         : Bool := false
  /-- Yabanci para kirasinda bes yil gecti mi (m. 344/4)? -/
  fiveYearsElapsed          : Bool := false
  deriving DecidableEq, Repr

structure LeaseAuditResult where
  overallStatus             : ClauseStatus
  requiresJudicialReview    : Bool
  /-- `none`: bu yenilemede TUFE/%25 tavani uygulanmaz veya hesaplanamaz. -/
  statutoryRentCapBps       : Option Nat
  effectiveRentIncreaseBps  : Option Nat
  effectiveDepositKurus     : Nat
  findings                  : List ClauseFinding
  deriving DecidableEq, Repr

/-- 6098 TBK m. 344/1 + Gecici m. 1 (7409/4) + Gecici m. 2 (7456/23) kira artis tavani (bps).
    01.01.2019 ve sonrasi yenilemeler icindir. -/
def statutoryLeaseRentCapBps (d : SimpleDate) (isResidential : Bool) (tufe12mAvgBps : Nat) : Nat :=
  tbk344StatutoryCapBps ⟨d, isResidential, tufe12mAvgBps⟩

def leaseCapCitation (d : SimpleDate) (isResidential : Bool) : String :=
  if isResidential && inDateWindow d tbkGecici1Start tbkGecici1End then
    "6098 TBK Gecici m. 1 (7409/4: 11.06.2022-01.07.2023 konut %25 tavani)"
  else if isResidential && inDateWindow d tbkGecici2Start tbkGecici2End then
    "6098 TBK Gecici m. 2 (7456/23: 02.07.2023-01.07.2024 konut %25 tavani)"
  else
    "6098 TBK m. 344/1 (TUFE 12 aylik ortalama tavani)"

/-- 6217 Gecici m. 2 erteleme penceresinde bir isyeri kirasi mi? -/
def inLease6217Window (inp : LeaseContractInput) : Bool :=
  !inp.isResidential && !diffDateLe lease6217SuspensionEnd inp.renewalDate

/-- Kiraci tacir veya tuzel kisi oldugu icin TBK m. 342/344/346 henuz uygulanmiyor. -/
def leaseExempt6217 (inp : LeaseContractInput) : Bool :=
  inLease6217Window inp && inp.tenantIsMerchantOrLegalPerson == some true

/-- 6217 penceresinde kiracinin sifati bilinmiyor. -/
def leaseTenantStatusUnknown (inp : LeaseContractInput) : Bool :=
  inLease6217Window inp && inp.tenantIsMerchantOrLegalPerson == none

def leaseDepositFinding (inp : LeaseContractInput) : Nat × ClauseFinding :=
  let maxDep := 3 * inp.monthlyRentKurus
  if leaseExempt6217 inp then
    (inp.depositKurus,
      { clauseId := "lease_deposit_m342"
        statuteRef := "6217 s.K. Gecici m. 2; 6098 TBK m. 342"
        status := .compliant
        effectiveValue := some inp.depositKurus
        detail := "Tacir/tuzel kisi kiracinin isyeri kirasinda TBK m. 342 01.07.2020 oncesinde uygulanmaz; sozlesme hukmu gecerlidir." })
  else if inp.depositKurus ≤ maxDep then
    (inp.depositKurus,
      { clauseId := "lease_deposit_m342"
        statuteRef := "6098 TBK m. 342/1"
        status := .compliant
        effectiveValue := some inp.depositKurus
        detail := "Guvence bedeli uc aylik kira siniri icindedir." })
  else if leaseTenantStatusUnknown inp then
    (maxDep,
      { clauseId := "lease_deposit_m342"
        statuteRef := "6217 s.K. Gecici m. 2; 6098 TBK m. 342/1"
        status := .needsJudicialReview
        effectiveValue := none
        detail := "Guvence uc aylik kirayi asiyor; kiraci tacir veya tuzel kisi ise 01.07.2020 oncesinde sinir uygulanmaz. Kiracinin sifati bildirilmelidir." })
  else
    (maxDep,
      { clauseId := "lease_deposit_m342"
        statuteRef := "6098 TBK m. 342/1"
        status := .partiallyVoidCapped
        effectiveValue := some maxDep
        detail := "Guvence uc aylik kira bedelini asiyor; asan kisim gecersizdir." })

/-- Kira artisi: (uygulanan kanuni tavan, etkin artis, bulgu). -/
def leaseIncreaseFinding (inp : LeaseContractInput) : Option Nat × Option Nat × ClauseFinding :=
  let cpiApplies := diffDateLe lease344CpiStart inp.renewalDate
  let capBps := statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps
  let capped : Option Nat × Option Nat × ClauseFinding :=
    if inp.proposedIncreaseBps ≤ capBps then
      (some capBps, some (Nat.min inp.proposedIncreaseBps capBps),
        { clauseId := "lease_rent_increase_m344"
          statuteRef := leaseCapCitation inp.renewalDate inp.isResidential
          status := .compliant
          effectiveValue := some inp.proposedIncreaseBps
          detail := "Kira artis orani kanuni tavan icindedir." })
    else
      (some capBps, some (Nat.min inp.proposedIncreaseBps capBps),
        { clauseId := "lease_rent_increase_m344"
          statuteRef := leaseCapCitation inp.renewalDate inp.isResidential
          status := .partiallyVoidCapped
          effectiveValue := some capBps
          detail := "Kira artis orani kanuni tavani asiyor; fazla miktar yonunden gecersizdir." })
  if leaseExempt6217 inp then
    if cpiApplies && !inp.isForeignCurrency then
      capped
    else
      (none, some inp.proposedIncreaseBps,
        { clauseId := "lease_rent_increase_m344"
          statuteRef := "6217 s.K. Gecici m. 2; 6098 TBK m. 344"
          status := .compliant
          effectiveValue := some inp.proposedIncreaseBps
          detail := "Tacir/tuzel kisi kiracinin isyeri kirasinda bu yenilemede TBK m. 344 tavani uygulanmaz; sozlesme hukmu gecerlidir." })
  else if inp.isFiveYearDetermination then
    (none, none,
      { clauseId := "lease_rent_increase_m344"
        statuteRef := "6098 TBK m. 344/3"
        status := .needsJudicialReview
        effectiveValue := none
        detail := "Mahkemeden m. 344/3 uyarinca belirleme istenmistir; kira bedeli hakimce emsal ve hakkaniyete gore belirlenir, kesin oran otomatik saptanamaz. Belirleme istenmedigi surece anlasilan artisin tavana tabi oldugu okuma varsayilandir." })
  else if inp.isForeignCurrency then
    if inp.fiveYearsElapsed then
      (none, none,
        { clauseId := "lease_rent_increase_m344"
          statuteRef := "6098 TBK m. 344/4"
          status := .needsJudicialReview
          effectiveValue := none
          detail := "Yabanci para kirasinda bes yil gectikten sonra bedel, yabanci paranin degerindeki degisiklikler gozetilerek m. 344/3 uyarinca belirlenir." })
    else if inp.proposedIncreaseBps == 0 then
      (none, some 0,
        { clauseId := "lease_rent_increase_m344"
          statuteRef := "6098 TBK m. 344/4"
          status := .compliant
          effectiveValue := some 0
          detail := "Yabanci para kirasinda bes yil gecmeden bedel degistirilmiyor." })
    else
      (none, some 0,
        { clauseId := "lease_rent_increase_m344"
          statuteRef := "6098 TBK m. 344/4"
          status := .voidMandatory
          effectiveValue := some 0
          detail := "Yabanci para olarak kararlastirilan kira bedelinde bes yil gecmedikce degisiklik yapilamaz (m. 138 asiri ifa guclugu uyarlamasi saklidir)." })
  else if !cpiApplies then
    (none, none,
      { clauseId := "lease_rent_increase_m344"
        statuteRef := "6098 TBK m. 344/1 (01.01.2019 oncesi metin)"
        status := .needsJudicialReview
        effectiveValue := none
        detail := "01.01.2019 oncesi yenilemede tavan TUFE degil, bir onceki kira yilinda uretici fiyat endeksindeki artis oranidir; bu veri girdide bulunmadigindan oran denetlenemez." })
  else
    capped

def leaseM346Finding (inp : LeaseContractInput) : ClauseFinding :=
  let violated :=
    inp.hasLatePenaltyClause || inp.hasAccelerationClause || inp.hasExtraPaymentObligation
  if !violated then
    { clauseId := "lease_tenant_protection_m346"
      statuteRef := "6098 TBK m. 346"
      status := .compliant
      effectiveValue := none
      detail := "TBK m. 346 kapsaminda yasakli kayit bulunmuyor." }
  else if leaseExempt6217 inp then
    { clauseId := "lease_tenant_protection_m346"
      statuteRef := "6217 s.K. Gecici m. 2; 6098 TBK m. 346"
      status := .compliant
      effectiveValue := none
      detail := "Tacir/tuzel kisi kiracinin isyeri kirasinda TBK m. 346 01.07.2020 oncesinde uygulanmaz; sozlesme hukmu gecerlidir." }
  else if leaseTenantStatusUnknown inp then
    { clauseId := "lease_tenant_protection_m346"
      statuteRef := "6217 s.K. Gecici m. 2; 6098 TBK m. 346"
      status := .needsJudicialReview
      effectiveValue := none
      detail := "Ceza kosulu/muacceliyet/ek odeme kaydi var; kiraci tacir veya tuzel kisi ise 01.07.2020 oncesinde yasak uygulanmaz." }
  else
    { clauseId := "lease_tenant_protection_m346"
      statuteRef := "6098 TBK m. 346"
      status := .voidMandatory
      effectiveValue := none
      detail := "Kiraci aleyhine ceza kosulu, muacceliyet veya ek odeme kaydi kesin gecersizdir." }

def auditLeaseContract (inp : LeaseContractInput) : LeaseAuditResult :=
  if !isValidDiffDate inp.renewalDate ||
     !diffDateLe tbk6098EffectiveDate inp.renewalDate ||
     inp.monthlyRentKurus == 0 then
    { overallStatus := .invalidInput
      requiresJudicialReview := false
      statutoryRentCapBps := none
      effectiveRentIncreaseBps := none
      effectiveDepositKurus := 0
      findings := [{
        clauseId := "lease_input_validation"
        statuteRef := "6098 TBK m. 342-346, m. 648"
        status := .invalidInput
        detail := "Gecersiz takvim tarihi, 6098 TBK yururlugu (01.07.2012) oncesi tarih veya sifir aylik kira bedeli."
      }] }
  else
    let dep := leaseDepositFinding inp
    let inc := leaseIncreaseFinding inp
    let fs := [dep.2, inc.2.2, leaseM346Finding inp]
    { overallStatus := worstStatus (fs.map (·.status))
      requiresJudicialReview := fs.any (fun f => f.status == .needsJudicialReview)
      statutoryRentCapBps := inc.1
      effectiveRentIncreaseBps := inc.2.1
      effectiveDepositKurus := dep.1
      findings := fs }

/-! ### 3. Alan B: Is Sozlesmesi & Rekabet Yasagi (4857 m. 15, 17, 41-43, 53; TBK m. 444-445) -/

structure EmploymentContractInput where
  isCollectiveBargaining     : Bool := false
  probationMonths            : Nat
  tenureMonths               : Nat
  /-- Tamamlanan aylari asan gun (0-30); m. 17/2 sinirlarinda ust dilime gecirir. -/
  tenureExtraDays            : Nat := 0
  contractNoticeWeeks        : Nat
  annualOvertimeCapHours     : Nat
  hasWorkerOvertimeConsent   : Bool := false
  /-- Yer altinda maden isi (4857 m. 41/9); yer alti isi sayilir. -/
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
  /-- Ay; rekabet yasagi varken `0` sure siniri konmadigini gosterir. -/
  ncDurationMonths           : Nat := 0
  ncHasSpecialCircumstances  : Bool := false
  ncUnreasonableScope        : Bool := false
  /-- Belirsiz sureli sozlesme mi? (m. 17 yalniz belirsiz sureli sozlesmelere uygulanir.) -/
  isIndefiniteTerm           : Bool := true
  /-- Yer veya su altindaki is (maden disi tunel, kanalizasyon, kablo doseme dahil;
      4857 m. 53/4, Fazla Calisma Yon. m. 7/c). -/
  isUndergroundWork          : Bool := false
  /-- Gece calismasi (4857 m. 41/6, m. 69; Yon. m. 7/b). -/
  isNightWork                : Bool := false
  /-- Saglik nedeniyle kisa sureli is (m. 63 son f.) veya raporla saglik engeli (Yon. m. 7/a, 8/b). -/
  isHealthLimitedWork        : Bool := false
  /-- Kismi sureli sozlesme (Yon. m. 8/d). -/
  isPartTime                 : Bool := false
  /-- Gebe, yeni dogum yapmis veya emziren isci (Yon. m. 8/c). -/
  isPregnantOrNursing        : Bool := false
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

def employmentUnderground (inp : EmploymentContractInput) : Bool :=
  inp.isUndergroundWork || inp.isUndergroundMining

def empProbationFinding (inp : EmploymentContractInput) : ClauseFinding :=
  let maxProb := if inp.isCollectiveBargaining then 4 else 2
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

def empNoticeFinding (inp : EmploymentContractInput) : ClauseFinding :=
  let minNotice := noticeWeeksDuration inp.tenureMonths inp.tenureExtraDays
  if !inp.isIndefiniteTerm then
    { clauseId := "emp_notice_m17"
      statuteRef := "4857 s.K. m. 17/1"
      status := .compliant
      effectiveValue := some inp.contractNoticeWeeks
      detail := "M. 17 bildirim sureleri yalniz belirsiz sureli sozlesmelere uygulanir; belirli sureli sozlesmede taban denetlenmez." }
  else if inp.tenureMonths == 18 && inp.tenureExtraDays == 0 && minNotice ≤ inp.contractNoticeWeeks &&
      inp.contractNoticeWeeks < noticeWeeksWith .bracketC 18 then
    { clauseId := "emp_notice_m17"
      statuteRef := "4857 s.K. m. 17/2-b,c"
      status := .needsJudicialReview
      effectiveValue := none
      detail := "Tam 18 aylik (birbucuk yil) kidemde (b) bendi okumasi 4 hafta, (c) bendi okumasi 6 hafta verir; kayit ilk okumada yeterli, ikincide yetersizdir." }
  else if inp.contractNoticeWeeks ≥ minNotice then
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

/-- Fazla Calisma Yonetmeligi m. 7 ve m. 8 (b)-(d) yasaklarindan biri devrede mi?
    Yer alti madeni ayrica m. 41/9'a tabidir. -/
def empOvertimeBanCategory (inp : EmploymentContractInput) : Bool :=
  inp.isNightWork || inp.isHealthLimitedWork || inp.isPartTime || inp.isPregnantOrNursing ||
  (inp.isUndergroundWork && !inp.isUndergroundMining)

/-- 4857 m. 41-43 + Fazla Calisma Yonetmeligi m. 7-9: (etkin yillik saat, bulgu). -/
def empOvertimeFinding (inp : EmploymentContractInput) : Nat × ClauseFinding :=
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
  else if empOvertimeBanCategory inp && !inp.isEmergencyM42_43 then
    (0, { clauseId := "emp_overtime_m41"
          statuteRef := "4857 s.K. m. 41/6; Fazla Calisma Yonetmeligi m. 7-8"
          status := .voidMandatory
          effectiveValue := some 0
          detail := "Gece calismasi, saglik sinirli is, yer/su alti isi, kismi sureli sozlesme veya gebe/emziren isci bakimindan fazla calisma yaptirilamaz." })
  else if empOvertimeBanCategory inp then
    (0, { clauseId := "emp_overtime_m41"
          statuteRef := "4857 s.K. m. 41/6, 42-43; Fazla Calisma Yonetmeligi m. 7-8"
          status := .needsJudicialReview
          effectiveValue := none
          detail := "Yonetmeligin yasaklari m. 42-43 halleri icin istisna tanimiyor; kanunun zorunlu/olaganustu hallerdeki fazla calisma iznine karsi uygulanip uygulanmayacagi degerlendirilmelidir." })
  else if !inp.isEmergencyM42_43 && !inp.hasWorkerOvertimeConsent then
    (0, { clauseId := "emp_overtime_m41"
          statuteRef := "4857 s.K. m. 41/7"
          status := .voidMandatory
          effectiveValue := some 0
          detail := "Olagan fazla calismada iscinin onayi olmaksizin fazla calisma kaydi gecersizdir. Bu tespit calisma yukumlulugune iliskindir; fiilen yapilan fazla calismanin ucreti bakimindan hak kaybi anlamina gelmez." })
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
  else if inp.isEmergencyM42_43 then
    (270, { clauseId := "emp_overtime_m41"
            statuteRef := "4857 s.K. m. 41/8, 42/2, 43/2; Fazla Calisma Yonetmeligi m. 5"
            status := .needsJudicialReview
            effectiveValue := none
            detail := "M. 42-43 hallerinde yalnizca m. 41'in ilk uc fikrasina atif vardir; Yonetmelik m. 5 ise 270 saat sinirinda istisna tanimaz. 270 saati asan kismin gecerliligi iki okumaya gore degisir." })
  else
    (270, { clauseId := "emp_overtime_m41"
            statuteRef := "4857 s.K. m. 41/8"
            status := .partiallyVoidCapped
            effectiveValue := some 270
            detail := "Yillik 270 saat fazla calisma ust siniri asiliyor; 270 saate cekilir." })

def empMinLeave (inp : EmploymentContractInput) (order : LeaveOrder) : Nat :=
  if inp.isSeasonalUnderOneYear then 0
  else annualLeaveDaysWith order (inp.tenureMonths / 12) inp.workerAge (employmentUnderground inp)

/-- 4857 m. 53: (etkin izin gunu, bulgu). `tenureMonths / 12` izne hak kazanilan tarihte
    tamamlanmis hizmet yilidir. -/
def empLeaveFinding (inp : EmploymentContractInput) : Nat × ClauseFinding :=
  let minLeave := empMinLeave inp .floorThenAdd
  let altLeave := empMinLeave inp .addThenFloor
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
  else if inp.contractAnnualLeaveDays ≥ altLeave then
    (minLeave,
      { clauseId := "emp_annual_leave_m53"
        statuteRef := "4857 s.K. m. 53/4-5"
        status := .needsJudicialReview
        effectiveValue := none
        detail := "Yas tabani ile yer alti eklemesinin sirasina gore asgari izin 24 veya 20 gundur; kayit yalniz ikinci okumada yeterlidir." })
  else
    (minLeave,
      { clauseId := "emp_annual_leave_m53"
        statuteRef := "4857 s.K. m. 53/4-6"
        status := .partiallyVoidFloored
        effectiveValue := some minLeave
        detail := if altLeave < minLeave then
            "Yillik izin kanuni asgarinin altinda; taban 24 gun (once yas tabani, sonra +4) olarak uygulanir. Diger okuma (once +4, sonra taban) 20 gundur."
          else "Yillik izin kanuni asgarinin altinda; 4857 m. 53 tabani uygulanir." })

/-- 6098 TBK m. 444-445: m. 444 gecerlilik sartlari saglandiginda sure (m. 445/1) ve
    kapsam/hakim sinirlamasi (m. 445/2) ayri bulgular olarak raporlanir; biri digerini golgelemez. -/
def empNonCompeteFindings (inp : EmploymentContractInput) : Option Nat × List ClauseFinding :=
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
    let overTwoYears := inp.ncDurationMonths == 0 || inp.ncDurationMonths > 24
    let dur : Option Nat × ClauseFinding :=
      if overTwoYears && !inp.ncHasSpecialCircumstances then
        (some 24, { clauseId := "emp_noncompete_duration_tbk445_1"
                    statuteRef := "6098 TBK m. 445/1-2"
                    status := .partiallyVoidCapped
                    effectiveValue := some 24
                    detail := "Ozel durum olmaksizin rekabet yasagi iki yili (24 ay) asamaz (suresiz kayit dahil). 24 ay kanuni ust sinirdir; asiri yasagi sinirlama yetkisi m. 445/2 uyarinca hakimindir." })
      else if overTwoYears then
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
            detail := "Rekabet yasagi suresi iki yil (24 ay) siniri icindedir; iki yildan kisa yasak da m. 445/2 uyarinca hakimce sinirlanabilir." })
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
    (if inp.ncUnreasonableScope then none else dur.1, [dur.2, scopeFinding])

def auditEmploymentContract (inp : EmploymentContractInput) : EmploymentAuditResult :=
  let maxProb := if inp.isCollectiveBargaining then 4 else 2
  let ot := empOvertimeFinding inp
  let leave := empLeaveFinding inp
  let nc := empNonCompeteFindings inp
  let fs := [empProbationFinding inp, empNoticeFinding inp, ot.2, leave.2] ++ nc.2
  { overallStatus := worstStatus (fs.map (·.status))
    requiresJudicialReview := fs.any (fun f => f.status == .needsJudicialReview)
    effectiveProbationMonths := Nat.min inp.probationMonths maxProb
    effectiveNoticeWeeks :=
      if inp.isIndefiniteTerm then
        Nat.max inp.contractNoticeWeeks (noticeWeeksDuration inp.tenureMonths inp.tenureExtraDays)
      else inp.contractNoticeWeeks
    effectiveOvertimeCapHours := ot.1
    effectiveAnnualLeaveDays := leave.1
    effectiveNonCompeteMonths := nc.1
    findings := fs }

/-! ### 4. Alan C: Borc / Faiz Kaydi (6098 TBK m. 88, m. 120; 6102 TTK m. 8; 3095 m. 2) -/

structure InterestClauseInput where
  isCommercialBusiness        : Bool := false
  legalBaseInterestBps        : Nat
  /-- `none`: sozlesmede akdi faiz orani kararlastirilmamis. -/
  contractBaseInterestBps     : Option Nat
  legalDefaultInterestBps     : Nat
  /-- `none`: sozlesmede temerrut faizi orani kararlastirilmamis (m. 120/1, 120/3). -/
  contractDefaultInterestBps  : Option Nat
  /-- Tuketici islemi mi? Ticari is sayilsa da tuketici hukumleri saklidir (TTK m. 8/3). -/
  isConsumerTransaction       : Bool := false
  deriving DecidableEq, Repr

structure InterestAuditResult where
  overallStatus               : ClauseStatus
  effectiveBaseInterestBps    : Nat
  effectiveDefaultInterestBps : Nat
  findings                    : List ClauseFinding
  deriving DecidableEq, Repr

/-- Temerrut orani kararlastirilmadiginda uygulanan oran: akdi faiz yasal temerrut
    oranindan fazla ise akdi faiz, degilse yasal oran (TBK m. 120/3; 3095 m. 2/3). -/
def agreedSilentDefaultBps (legalDefault : Nat) (agreedBase : Option Nat) : Nat :=
  match agreedBase with
  | some b => if legalDefault < b then b else legalDefault
  | none   => legalDefault

def auditInterestClause (inp : InterestClauseInput) : InterestAuditResult :=
  if inp.isCommercialBusiness then
    let base := inp.contractBaseInterestBps.getD inp.legalBaseInterestBps
    let dflt := inp.contractDefaultInterestBps.getD
      (agreedSilentDefaultBps inp.legalDefaultInterestBps inp.contractBaseInterestBps)
    let st : ClauseStatus := if inp.isConsumerTransaction then .needsJudicialReview else .compliant
    { overallStatus := st
      effectiveBaseInterestBps := base
      effectiveDefaultInterestBps := dflt
      findings := [{
        clauseId := "interest_commercial_ttk8"
        statuteRef := if inp.isConsumerTransaction then "6102 TTK m. 8/3, m. 19/2; 6502 s.K. m. 4/7"
          else "6102 TTK m. 8/1"
        status := st
        effectiveValue := some base
        detail := if inp.isConsumerTransaction then
            "Islem tuketici islemidir; ticari is sayilsa da tuketicinin korunmasina iliskin hukumler saklidir ve serbest oran kurali tek basina yeterli degildir. Bilesik faiz denetlenmez."
          else
            "Ticari islerde faiz orani serbestce belirlenir (TBK m. 88/2 ve m. 120/2 tavanlari uygulanmaz). Temerrut orani kararlastirilmamissa 3095 m. 2 uygulanir. Bilesik faiz (TTK m. 8/2) denetlenmez."
      }] }
  else
    -- TBK m. 88/2: akdi faiz yasal faizin %50 fazlasini asamaz (`2 * contract <= 3 * legal`)
    let capBase := (3 * inp.legalBaseInterestBps) / 2
    let base : Nat × Option Nat × ClauseFinding :=
      match inp.contractBaseInterestBps with
      | none =>
          (inp.legalBaseInterestBps, none,
            { clauseId := "interest_base_tbk88"
              statuteRef := "6098 TBK m. 88/1"
              status := .compliant
              effectiveValue := some inp.legalBaseInterestBps
              detail := "Akdi faiz orani kararlastirilmamis; faiz borcu varsa mevzuattaki oran uygulanir." })
      | some c =>
          if 2 * c ≤ 3 * inp.legalBaseInterestBps then
            (c, some c,
              { clauseId := "interest_base_tbk88"
                statuteRef := "6098 TBK m. 88/2"
                status := .compliant
                effectiveValue := some c
                detail := "Akdi faiz yasal faizin %50 fazlasi siniri icindedir." })
          else
            (capBase, some capBase,
              { clauseId := "interest_base_tbk88"
                statuteRef := "6098 TBK m. 88/2"
                status := .partiallyVoidCapped
                effectiveValue := some capBase
                detail := "Akdi faiz yasal faizin %50 fazlasini asiyor; asan kisim gecersizdir." })
    -- TBK m. 120/2: kararlastirilan temerrut faizi yasal oranin %100 fazlasini asamaz
    let capDef := 2 * inp.legalDefaultInterestBps
    let dflt : Nat × ClauseFinding :=
      match inp.contractDefaultInterestBps with
      | none =>
          let v := agreedSilentDefaultBps inp.legalDefaultInterestBps base.2.1
          (v, { clauseId := "interest_default_tbk120"
                statuteRef := "6098 TBK m. 120/1, 120/3"
                status := .compliant
                effectiveValue := some v
                detail := "Temerrut faizi orani kararlastirilmamis; akdi faiz yasal temerrut oranindan fazlaysa akdi faiz, degilse yasal oran uygulanir." })
      | some d =>
          if d ≤ capDef then
            (d, { clauseId := "interest_default_tbk120"
                  statuteRef := "6098 TBK m. 120/2"
                  status := .compliant
                  effectiveValue := some d
                  detail := "Temerrut faizi yasal temerrut faizinin %100 fazlasi siniri icindedir." })
          else
            (capDef, { clauseId := "interest_default_tbk120"
                       statuteRef := "6098 TBK m. 120/2"
                       status := .partiallyVoidCapped
                       effectiveValue := some capDef
                       detail := "Temerrut faizi yasal temerrut faizinin %100 fazlasini asiyor; asan kisim gecersizdir." })
    let fs := [base.2.2, dflt.2]
    { overallStatus := worstStatus (fs.map (·.status))
      effectiveBaseInterestBps := base.1
      effectiveDefaultInterestBps := dflt.1
      findings := fs }

/-! ### 5. Alan D: Sozlesmeye Gomulu KVKK Isleme Dayanak & Riza Kaydi (6698 KVKK m. 3/1-a, m. 5, m. 6)

`m. 6/3` atiflari 7499 sayili Kanunla degisik, 01.06.2024'ten beri yururlukteki metindir;
daha onceki islemlere uygulanmaz. -/

structure KvkkConsentClauseInput where
  isSpecialCategoryData         : Bool := false
  hasNonConsentStatutoryBasis   : Bool := false
  hasConsentClause              : Bool := true
  isSpecificTopic               : Bool := false
  isInformed                    : Bool := false
  isFreelyGiven                 : Bool := false
  isBundledAsMandatoryCondition : Bool := false
  /-- m. 6/4: Kurulca belirlenen yeterli onlemler alinmis mi? (ozel nitelikli veride) -/
  hasBoardAdequateMeasures      : Bool := false
  /-- Riza klozu, baska kanuni sarta dayanan ayni islemeyi mi kapsiyor? -/
  consentCoversSameProcessing   : Bool := false
  deriving DecidableEq, Repr

structure KvkkConsentAuditResult where
  overallStatus      : ClauseStatus
  processingLawful   : Bool
  consentClauseValid : Bool
  /-- Kurul Ilke Karari 2026/347'ye uygunluk: baska isleme sarti varken ayni islem icin ayrica
      acik riza metni sunulmussa `false`. Rizanin m. 3/1-a unsurlarindan ayri degerlendirilir. -/
  boardDecision2026_347Compliant : Bool
  findings           : List ClauseFinding
  deriving DecidableEq, Repr

/-- KVKK m. 3/1-a + m. 5/6: Veri isleme dayanaginin hukukiligi (`processingLawful`) ile
    sozlesmeye gomulu riza klozunun gecerliligi (`consentClauseValid`) ayri ayri denetlenir.
    Ozel nitelikli veride m. 6/4 onlemleri de isleme hukukiliginin sartidir. -/
def auditKvkkConsentClause (inp : KvkkConsentClauseInput) : KvkkConsentAuditResult :=
  let statBasisRef := if inp.isSpecialCategoryData then "6698 KVKK m. 6/3" else "6698 KVKK m. 5/2"
  let consentRef := if inp.isSpecialCategoryData then "6698 KVKK m. 3/1-a, m. 6/3-a" else "6698 KVKK m. 3/1-a, m. 5/1"
  let consentWellFormed :=
    inp.isSpecificTopic && inp.isInformed && inp.isFreelyGiven && !inp.isBundledAsMandatoryCondition
  let consentValid := if inp.hasConsentClause then consentWellFormed else true
  let basisLawful := inp.hasNonConsentStatutoryBasis || (inp.hasConsentClause && consentWellFormed)
  let measuresOk := !inp.isSpecialCategoryData || inp.hasBoardAdequateMeasures
  let boardOk :=
    !(inp.hasConsentClause && inp.hasNonConsentStatutoryBasis && inp.consentCoversSameProcessing)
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
    else if !consentWellFormed then
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := consentRef
        status := .voidMandatory
        detail := "Sozlesmedeki battaniye, bilgilendirilmemis veya hizmet sartina baglanmis riza klozu KVKK m. 3/1-a uyarinca gecersizdir (kanuni isleme sarti bulunsa dahi)." }
    else if inp.hasNonConsentStatutoryBasis && inp.consentCoversSameProcessing then
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := statBasisRef ++ ", m. 12/1, m. 15/6; Kurul Ilke Karari 2026/347"
        status := .needsJudicialReview
        detail := "Baska bir isleme sartina dayanan islemede ilgili kisiye ayrica acik riza metni sunulmamasi gerekir (Ilke Karari 2026/347, RG 24.03.2026); uyulmamasi m. 18 islemine yol acabilir. Kanun metni rizanin ayrica alinmasini tek basina yasaklamadigindan isleme hukuka uygun sayilir." }
    else
      { clauseId := "kvkk_explicit_consent_clause"
        statuteRef := consentRef
        status := .compliant
        detail := "Acik riza belirli konuya iliskin, bilgilendirmeye dayali, ozgur ve hizmet sartina baglanmamistir." }
  let measureFindings : List ClauseFinding :=
    if !inp.isSpecialCategoryData then []
    else if inp.hasBoardAdequateMeasures then
      [{ clauseId := "kvkk_special_measures_m6_4"
         statuteRef := "6698 KVKK m. 6/4"
         status := .compliant
         detail := "Ozel nitelikli veride Kurulca belirlenen yeterli onlemler alinmistir." }]
    else
      [{ clauseId := "kvkk_special_measures_m6_4"
         statuteRef := "6698 KVKK m. 6/4"
         status := .voidMandatory
         detail := "Ozel nitelikli kisisel veri, Kurulca belirlenen yeterli onlemler alinmadan islenemez." }]
  let fs := [basisFinding, consentFinding] ++ measureFindings
  { overallStatus := worstStatus (fs.map (·.status))
    processingLawful := basisLawful && measuresOk
    consentClauseValid := consentValid
    boardDecision2026_347Compliant := boardOk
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

/-- 2. 6217 ertelemesi disinda, m. 344/3 belirlemesi istendiginde kesin artis orani otomatik
    saptanmaz (`none`) ve `requiresJudicialReview = true` doner. -/
theorem lease_five_year_determination_effective_none (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hNotExempt : leaseExempt6217 inp = false)
    (h5y : inp.isFiveYearDetermination = true) :
    (auditLeaseContract inp).effectiveRentIncreaseBps = none ∧
    (auditLeaseContract inp).requiresJudicialReview = true := by
  have hRentNe : (inp.monthlyRentKurus == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold auditLeaseContract
  simp [hVal, hPost, hRentNe, leaseIncreaseFinding, hNotExempt, h5y]

/-- 3. 01.01.2019 sonrasi, TL kirasinda, 6217 ertelemesi ve m. 344/3 belirlemesi disindaki
    tum yenilemelerde yururlukteki artis orani `some v` olup kanuni tavani asamaz. -/
theorem lease_effective_rent_never_exceeds_statutory_cap (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hCpi : diffDateLe lease344CpiStart inp.renewalDate = true)
    (hNotExempt : leaseExempt6217 inp = false)
    (hTry : inp.isForeignCurrency = false)
    (hNo5 : inp.isFiveYearDetermination = false) :
    ∃ v, (auditLeaseContract inp).effectiveRentIncreaseBps = some v ∧
      v ≤ statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps := by
  have hRentNe : (inp.monthlyRentKurus == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  refine ⟨Nat.min inp.proposedIncreaseBps (statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps), ?_, Nat.min_le_right _ _⟩
  unfold auditLeaseContract
  simp only [hVal, hPost, hRentNe, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  unfold leaseIncreaseFinding
  simp only [hNotExempt, hNo5, hTry, hCpi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- 4. 11.06.2022 - 01.07.2024 arasinda yenilenen TL konut kiralarinda kanuni tavan
    ve uygulanacak artis orani %25'i (2500 bps) asamaz. -/
theorem lease_residential_25pct_cap_enforced_in_window (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hTry : inp.isForeignCurrency = false)
    (hNo5 : inp.isFiveYearDetermination = false)
    (hRes : inp.isResidential = true)
    (hWin : inDateWindow inp.renewalDate tbkGecici1Start tbkGecici1End = true ∨
            inDateWindow inp.renewalDate tbkGecici2Start tbkGecici2End = true) :
    ∃ v, (auditLeaseContract inp).effectiveRentIncreaseBps = some v ∧ v ≤ 2500 := by
  have hCpi : diffDateLe lease344CpiStart inp.renewalDate = true := by
    unfold inDateWindow diffDateLe diffDateKey tbkGecici1Start tbkGecici1End
      tbkGecici2Start tbkGecici2End at hWin
    unfold diffDateLe diffDateKey lease344CpiStart
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hWin ⊢
    omega
  have hNotExempt : leaseExempt6217 inp = false := by
    simp [leaseExempt6217, inLease6217Window, hRes]
  rcases lease_effective_rent_never_exceeds_statutory_cap inp hVal hPost hRent hCpi hNotExempt hTry hNo5 with ⟨v, hEq, hLe⟩
  have hStat : statutoryLeaseRentCapBps inp.renewalDate inp.isResidential inp.tufe12mAvgBps ≤ 2500 := by
    unfold statutoryLeaseRentCapBps tbk344StatutoryCapBps
    rcases hWin with h1 | h2
    · simp [hRes, h1, Nat.min_le_left]
    · simp [hRes, h2, Nat.min_le_left]
  exact ⟨v, hEq, Nat.le_trans hLe hStat⟩

/-- 5. TBK m. 342/1: 6217 ertelemesi disinda etkin guvence bedeli 3 aylik kirayi asamaz. -/
theorem lease_effective_deposit_never_exceeds_three_rents (inp : LeaseContractInput)
    (hNotExempt : leaseExempt6217 inp = false) :
    (auditLeaseContract inp).effectiveDepositKurus ≤ 3 * inp.monthlyRentKurus := by
  unfold auditLeaseContract
  split
  · exact Nat.zero_le _
  · show (leaseDepositFinding inp).1 ≤ 3 * inp.monthlyRentKurus
    unfold leaseDepositFinding
    simp only [hNotExempt, Bool.false_eq_true, ↓reduceIte]
    split
    · assumption
    · split <;> exact Nat.le_refl _

private theorem worstStatus_eq_voidMandatory_of_mem (xs : List ClauseStatus)
    (hNoInv : xs.contains .invalidInput = false)
    (hVoid : xs.contains .voidMandatory = true) :
    worstStatus xs = .voidMandatory := by
  unfold worstStatus
  rw [hNoInv, hVoid]
  simp

private theorem worstStatus_findings_void (fs : List ClauseFinding)
    (hNoInv : ∀ f ∈ fs, f.status ≠ .invalidInput)
    (hVoid : ∃ f ∈ fs, f.status = .voidMandatory) :
    worstStatus (fs.map (·.status)) = .voidMandatory := by
  apply worstStatus_eq_voidMandatory_of_mem
  · rw [Bool.eq_false_iff]
    intro h
    rw [List.contains_iff_mem, List.mem_map] at h
    rcases h with ⟨f, hf, he⟩
    exact hNoInv f hf he
  · rw [List.contains_iff_mem, List.mem_map]
    exact hVoid

private theorem leaseDeposit_not_invalid (inp : LeaseContractInput) :
    (leaseDepositFinding inp).2.status ≠ .invalidInput := by
  unfold leaseDepositFinding
  dsimp only
  repeat (first | split | (intro h; cases h))

private theorem leaseIncrease_not_invalid (inp : LeaseContractInput) :
    (leaseIncreaseFinding inp).2.2.status ≠ .invalidInput := by
  unfold leaseIncreaseFinding
  dsimp only
  repeat (first | split | (intro h; cases h))

private theorem leaseM346_not_invalid (inp : LeaseContractInput) :
    (leaseM346Finding inp).status ≠ .invalidInput := by
  unfold leaseM346Finding
  dsimp only
  repeat (first | split | (intro h; cases h))

/-- 6. TBK m. 346: 6217 penceresi disindaki gecerli bir kira sozlesmesinde ceza kosulu,
    muacceliyet veya ek odeme kaydi varsa genel sonuc `.voidMandatory` doner. -/
theorem lease_tbk346_prohibitions_always_void (inp : LeaseContractInput)
    (hVal : isValidDiffDate inp.renewalDate = true)
    (hPost : diffDateLe tbk6098EffectiveDate inp.renewalDate = true)
    (hRent : inp.monthlyRentKurus > 0)
    (hNoSusp : inLease6217Window inp = false)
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
  have h346 : (leaseM346Finding inp).status = .voidMandatory := by
    simp [leaseM346Finding, hViol, leaseExempt6217, leaseTenantStatusUnknown, hNoSusp]
  unfold auditLeaseContract
  simp only [hVal, hPost, Bool.not_true, hRentNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  apply worstStatus_findings_void
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact leaseDeposit_not_invalid inp
    · exact leaseIncrease_not_invalid inp
    · exact leaseM346_not_invalid inp
  · exact ⟨leaseM346Finding inp, by simp, h346⟩

/-- 7. 4857 m. 15/1: Etkin deneme suresi bireysel sozlesmede 2 ayi, TIS'te 4 ayi asamaz. -/
theorem employment_probation_capped_universally (inp : EmploymentContractInput) :
    (auditEmploymentContract inp).effectiveProbationMonths ≤
      (if inp.isCollectiveBargaining then 4 else 2) := by
  unfold auditEmploymentContract
  exact Nat.min_le_right _ _

-- 36 ay 1 gun "uc yildan fazla"dir: 6 haftalik kayit 8 haftaya tamamlanir.
example :
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, tenureExtraDays := 1, contractNoticeWeeks := 6, annualOvertimeCapHours := 0, workerAge := 30, contractAnnualLeaveDays := 14 }).effectiveNoticeWeeks = 8 := by
  decide

/-- 8. 4857 m. 17/2-3: Belirsiz sureli sozlesmede etkin bildirim suresi kanuni asgari ihbar
    suresinin altina inemez. -/
theorem employment_notice_never_below_statutory_floor (inp : EmploymentContractInput)
    (hInd : inp.isIndefiniteTerm = true) :
    noticeWeeksDuration inp.tenureMonths inp.tenureExtraDays ≤
      (auditEmploymentContract inp).effectiveNoticeWeeks := by
  unfold auditEmploymentContract
  simp only [hInd, ↓reduceIte]
  exact Nat.le_max_right _ _

private theorem empProbation_not_invalid (inp : EmploymentContractInput) :
    (empProbationFinding inp).status ≠ .invalidInput := by
  unfold empProbationFinding
  dsimp only
  repeat (first | split | (intro h; cases h))

private theorem empNotice_not_invalid (inp : EmploymentContractInput) :
    (empNoticeFinding inp).status ≠ .invalidInput := by
  unfold empNoticeFinding
  dsimp only
  repeat (first | split | (intro h; cases h))

private theorem empOvertime_not_invalid (inp : EmploymentContractInput) :
    (empOvertimeFinding inp).2.status ≠ .invalidInput := by
  unfold empOvertimeFinding
  repeat (first | split | (intro h; cases h))

private theorem empLeave_not_invalid (inp : EmploymentContractInput) :
    (empLeaveFinding inp).2.status ≠ .invalidInput := by
  unfold empLeaveFinding
  dsimp only
  repeat (first | split | (intro h; cases h))

private theorem empNonCompete_not_invalid (inp : EmploymentContractInput) :
    ∀ f ∈ (empNonCompeteFindings inp).2, f.status ≠ .invalidInput := by
  intro f hf
  unfold empNonCompeteFindings at hf
  dsimp only at hf
  split at hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; intro h; cases h
  · split at hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; intro h; cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · repeat (first | split | (intro h; cases h))
      · repeat (first | split | (intro h; cases h))

private theorem employment_findings_not_invalid (inp : EmploymentContractInput) :
    ∀ f ∈ (auditEmploymentContract inp).findings, f.status ≠ .invalidInput := by
  intro f hf
  unfold auditEmploymentContract at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | h
  · exact empProbation_not_invalid inp
  · exact empNotice_not_invalid inp
  · exact empOvertime_not_invalid inp
  · exact empLeave_not_invalid inp
  · exact empNonCompete_not_invalid inp f h

/-- 9. Fazla Calisma Yonetmeligi m. 8/1-a: 18 yas alti iscide fazla calisma kaydi daima
    `.voidMandatory` sonucunu verir ve etkin fazla calisma 0 saat olur. -/
theorem employment_minor_overtime_always_void (inp : EmploymentContractInput)
    (hMinor : inp.workerAge < 18)
    (hPosOt : inp.annualOvertimeCapHours > 0) :
    (auditEmploymentContract inp).effectiveOvertimeCapHours = 0 ∧
    (auditEmploymentContract inp).overallStatus = .voidMandatory := by
  have hOtNe : (inp.annualOvertimeCapHours == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hF : empOvertimeFinding inp = (0,
      { clauseId := "emp_overtime_m41"
        statuteRef := "Fazla Calisma Yonetmeligi m. 8/1-a; 4857 s.K. m. 71"
        status := .voidMandatory
        effectiveValue := some 0
        detail := "18 yasini doldurmamis iscilere fazla calisma yaptirilamaz." }) := by
    unfold empOvertimeFinding
    simp [hOtNe, hMinor]
  refine ⟨?_, ?_⟩
  · show (empOvertimeFinding inp).1 = 0
    rw [hF]
  · show worstStatus ((auditEmploymentContract inp).findings.map (·.status)) = .voidMandatory
    apply worstStatus_findings_void _ (employment_findings_not_invalid inp)
    refine ⟨(empOvertimeFinding inp).2, ?_, by rw [hF]⟩
    unfold auditEmploymentContract
    simp

/-- 10. 4857 m. 41/8: Etkin yillik fazla calisma siniri 270 saati asamaz (m. 42-43 hallerinde
    270 saati asan kisim `needsJudicialReview` olarak isaretlenir). -/
theorem employment_overtime_never_exceeds_270 (inp : EmploymentContractInput) :
    (auditEmploymentContract inp).effectiveOvertimeCapHours ≤ 270 := by
  show (empOvertimeFinding inp).1 ≤ 270
  unfold empOvertimeFinding
  repeat (first | split | exact Nat.zero_le _ | assumption | exact Nat.le_refl _)

/-- 11. 4857 m. 53/2: Yillik izinden feragat kaydi daima `.voidMandatory` sonucunu uretir. -/
theorem employment_leave_waiver_always_void (inp : EmploymentContractInput)
    (hWaive : inp.waivesAnnualLeave = true) :
    (auditEmploymentContract inp).overallStatus = .voidMandatory := by
  show worstStatus ((auditEmploymentContract inp).findings.map (·.status)) = .voidMandatory
  apply worstStatus_findings_void _ (employment_findings_not_invalid inp)
  refine ⟨(empLeaveFinding inp).2, ?_, by simp [empLeaveFinding, hWaive]⟩
  unfold auditEmploymentContract
  simp

/-- 12. 4857 m. 53/4-6: Mevsimlik olmayan iscide etkin yillik izin varsayilan okumanin
    (`floorThenAdd`) tabaninin altina inemez. -/
theorem employment_leave_never_below_statutory_floor (inp : EmploymentContractInput)
    (hNotSeasonal : inp.isSeasonalUnderOneYear = false) :
    annualLeaveDays (inp.tenureMonths / 12) inp.workerAge (employmentUnderground inp) ≤
      (auditEmploymentContract inp).effectiveAnnualLeaveDays := by
  have hMin : empMinLeave inp .floorThenAdd =
      annualLeaveDays (inp.tenureMonths / 12) inp.workerAge (employmentUnderground inp) := by
    simp [empMinLeave, hNotSeasonal, annualLeaveDays]
  show _ ≤ (empLeaveFinding inp).1
  rw [← hMin]
  unfold empLeaveFinding
  dsimp only
  split
  · exact Nat.le_refl _
  · split
    · assumption
    · split <;> exact Nat.le_refl _

/-- 13. 6098 TBK m. 444-445: Asiri kapsam varsa `requiresJudicialReview = true` daima korunur
    (sure tavani tarafindan golgelenmez). -/
theorem employment_noncompete_scope_never_shadowed (inp : EmploymentContractInput)
    (hHas : inp.hasNonCompeteClause = true)
    (hWr : inp.ncWrittenForm = true)
    (hCap : inp.ncWorkerHasCapacity = true)
    (hInfo : inp.ncProtectedInfoAndRisk = true)
    (hUnr : inp.ncUnreasonableScope = true) :
    (auditEmploymentContract inp).requiresJudicialReview = true ∧
    (auditEmploymentContract inp).effectiveNonCompeteMonths = none := by
  unfold auditEmploymentContract
  simp [empNonCompeteFindings, hHas, hWr, hCap, hInfo, hUnr]

/-- 14. 6098 TBK m. 88/2 ve m. 120: Ticari olmayan iste etkin akdi faiz (kararlastirilmis ise)
    %50 fazlasini, kararlastirilmis temerrut faizi %100 fazlasini asamaz; temerrut orani
    kararlastirilmamissa sonuc yasal temerrut orani ile etkin akdi faizin buyugunu asamaz. -/
theorem interest_noncommercial_tbk88_and_120_enforced (inp : InterestClauseInput)
    (hNonComm : inp.isCommercialBusiness = false) :
    (inp.contractBaseInterestBps.isSome = true →
      2 * (auditInterestClause inp).effectiveBaseInterestBps ≤ 3 * inp.legalBaseInterestBps) ∧
    (inp.contractDefaultInterestBps.isSome = true →
      (auditInterestClause inp).effectiveDefaultInterestBps ≤ 2 * inp.legalDefaultInterestBps) ∧
    (inp.contractDefaultInterestBps = none →
      (auditInterestClause inp).effectiveDefaultInterestBps ≤
        Nat.max inp.legalDefaultInterestBps (auditInterestClause inp).effectiveBaseInterestBps) := by
  unfold auditInterestClause
  simp only [hNonComm, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro hSome
    cases hB : inp.contractBaseInterestBps with
    | none => simp [hB] at hSome
    | some c =>
      dsimp only
      split
      · dsimp only; omega
      · dsimp only; omega
  · intro hSome
    cases hD : inp.contractDefaultInterestBps with
    | none => simp [hD] at hSome
    | some d =>
      dsimp only
      split
      · assumption
      · exact Nat.le_refl _
  · intro hD
    rw [hD]
    dsimp only
    cases hB : inp.contractBaseInterestBps with
    | none => exact Nat.le_max_left _ _
    | some c =>
      dsimp only
      split
      · dsimp only [agreedSilentDefaultBps]
        split
        · exact Nat.le_max_right _ _
        · exact Nat.le_max_left _ _
      · dsimp only [agreedSilentDefaultBps]
        split
        · exact Nat.le_max_right _ _
        · exact Nat.le_max_left _ _

/-- 15. 6102 TTK m. 8/1: Tuketici islemi olmayan ticari iste TBK tavanlari uygulanmaz;
    kararlastirilan oranlar korunur. -/
theorem interest_commercial_ttk8_exempt_from_tbk_caps (inp : InterestClauseInput) (b d : Nat)
    (hComm : inp.isCommercialBusiness = true)
    (hNotCons : inp.isConsumerTransaction = false)
    (hb : inp.contractBaseInterestBps = some b)
    (hd : inp.contractDefaultInterestBps = some d) :
    (auditInterestClause inp).overallStatus = .compliant ∧
    (auditInterestClause inp).effectiveBaseInterestBps = b ∧
    (auditInterestClause inp).effectiveDefaultInterestBps = d := by
  unfold auditInterestClause
  simp [hComm, hNotCons, hb, hd]

/-- 16. 6698 KVKK m. 3/1-a + m. 5/6: Sozlesmeye gomulu riza klozu kusurluysa, baska kanuni
    isleme sarti bulunsa dahi `consentClauseValid = false` ve `overallStatus = .voidMandatory` olur;
    buna karsilik kanuni isleme sarti (ozel nitelikli veride m. 6/4 onlemleriyle)
    `processingLawful = true` olarak ayri korunur. -/
theorem kvkk_defective_consent_clause_flagged_even_with_statutory_basis (inp : KvkkConsentClauseInput)
    (hStat : inp.hasNonConsentStatutoryBasis = true)
    (hHasClause : inp.hasConsentClause = true)
    (hMeasures : inp.isSpecialCategoryData = true → inp.hasBoardAdequateMeasures = true)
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
  cases hSpec : inp.isSpecialCategoryData with
  | false => simp [hStat, hHasClause, hBad]
  | true => simp [hStat, hHasClause, hBad, hMeasures hSpec]

/-- 17. m. 6/4 onlemleri yoksa ozel nitelikli veride isleme hicbir sartla hukuka uygun olmaz. -/
theorem kvkk_special_data_without_measures_unlawful (inp : KvkkConsentClauseInput)
    (hSpec : inp.isSpecialCategoryData = true)
    (hNo : inp.hasBoardAdequateMeasures = false) :
    (auditKvkkConsentClause inp).processingLawful = false := by
  unfold auditKvkkConsentClause
  simp [hSpec, hNo]

/-- 18. Somut sinir ve emredici kural taniklari (`by decide`, sifir `sorry`). -/
theorem contract_audit_verified_boundaries :
    -- 2023 konut %25 tavani (%60 -> some 2500)
    (auditLeaseContract ⟨⟨2023, 10, 1⟩, true, false, 1500000, 3000000, 6000, 5500, false, false, false, none, false, false⟩).overallStatus = .partiallyVoidCapped ∧
    (auditLeaseContract ⟨⟨2023, 10, 1⟩, true, false, 1500000, 3000000, 6000, 5500, false, false, false, none, false, false⟩).effectiveRentIncreaseBps = some 2500 ∧
    -- 1910 (TBK 6098 yururluk oncesi) -> invalidInput
    (auditLeaseContract ⟨⟨1910, 1, 1⟩, true, false, 1500000, 3000000, 2000, 5500, false, false, false, none, false, false⟩).overallStatus = .invalidInput ∧
    -- 5 yil belirleme -> effectiveRentIncreaseBps = none, requiresJudicialReview = true
    (auditLeaseContract ⟨⟨2025, 5, 1⟩, true, true, 1500000, 3000000, 9000, 4500, false, false, false, none, false, false⟩).effectiveRentIncreaseBps = none ∧
    (auditLeaseContract ⟨⟨2025, 5, 1⟩, true, true, 1500000, 3000000, 9000, 4500, false, false, false, none, false, false⟩).requiresJudicialReview = true ∧
    -- 17 yasinda iscide 20 saat fazla calisma -> voidMandatory
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 12, contractNoticeWeeks := 4, annualOvertimeCapHours := 20, hasWorkerOvertimeConsent := true, workerAge := 17, contractAnnualLeaveDays := 20 }).overallStatus = .voidMandatory ∧
    -- Yeralti maden + m. 42-43 olaganustu hal + onay=false (35 yas) -> compliant
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 120, isUndergroundMining := true, isEmergencyM42_43 := true, workerAge := 35, contractAnnualLeaveDays := 18 }).overallStatus = .compliant ∧
    -- 36 ay rekabet yasagi + asiri kapsam -> requiresJudicialReview = true ve effectiveNonCompeteMonths = none
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 24, contractNoticeWeeks := 6, annualOvertimeCapHours := 100, hasWorkerOvertimeConsent := true, workerAge := 35, contractAnnualLeaveDays := 14, hasNonCompeteClause := true, ncWrittenForm := true, ncWorkerHasCapacity := true, ncProtectedInfoAndRisk := true, ncDurationMonths := 36, ncUnreasonableScope := true }).requiresJudicialReview = true ∧
    -- TBK m. 88/120 ticari olmayan vs TTK m. 8 ticari
    (auditInterestClause ⟨false, 2400, some 4000, 2400, some 4800, false⟩).effectiveBaseInterestBps = 3600 ∧
    (auditInterestClause ⟨true, 2400, some 4000, 2400, some 6000, false⟩).overallStatus = .compliant ∧
    -- KVKK kanuni sart + riza klozu yok -> compliant; kanuni sart + kusurlu riza klozu -> processingLawful=true, consentClauseValid=false
    (auditKvkkConsentClause ⟨false, true, false, false, false, false, false, false, false⟩).overallStatus = .compliant ∧
    (auditKvkkConsentClause ⟨false, true, true, false, false, false, true, false, false⟩).processingLawful = true ∧
    (auditKvkkConsentClause ⟨false, true, true, false, false, false, true, false, false⟩).consentClauseValid = false := by
  decide

/-- Kira denetimi duzeltme taniklari: 01.01.2019 oncesi yenilemede TUFE tavani uygulanmaz;
    6217 Gecici m. 2 kapsamindaki tacir kiracida m. 342/344/346 askida; yabanci para kirasinda
    bes yil dolmadan artis yapilamaz. -/
theorem lease_transition_boundaries :
    (auditLeaseContract { renewalDate := ⟨2018, 3, 1⟩, isResidential := true, monthlyRentKurus := 100000, depositKurus := 0, proposedIncreaseBps := 1200, tufe12mAvgBps := 1100 }).statutoryRentCapBps = none ∧
    (auditLeaseContract { renewalDate := ⟨2018, 3, 1⟩, isResidential := true, monthlyRentKurus := 100000, depositKurus := 0, proposedIncreaseBps := 1200, tufe12mAvgBps := 1100 }).overallStatus = .needsJudicialReview ∧
    (auditLeaseContract { renewalDate := ⟨2015, 3, 1⟩, isResidential := false, monthlyRentKurus := 100000, depositKurus := 900000, proposedIncreaseBps := 3000, tufe12mAvgBps := 800, hasAccelerationClause := true, tenantIsMerchantOrLegalPerson := some true }).overallStatus = .compliant ∧
    (auditLeaseContract { renewalDate := ⟨2015, 3, 1⟩, isResidential := false, monthlyRentKurus := 100000, depositKurus := 900000, proposedIncreaseBps := 3000, tufe12mAvgBps := 800, hasAccelerationClause := true, tenantIsMerchantOrLegalPerson := some false }).overallStatus = .voidMandatory ∧
    (auditLeaseContract { renewalDate := ⟨2020, 3, 1⟩, isResidential := false, monthlyRentKurus := 100000, depositKurus := 900000, proposedIncreaseBps := 3000, tufe12mAvgBps := 800, tenantIsMerchantOrLegalPerson := some true }).effectiveRentIncreaseBps = some 800 ∧
    (auditLeaseContract { renewalDate := ⟨2025, 3, 1⟩, isResidential := true, monthlyRentKurus := 100000, depositKurus := 0, proposedIncreaseBps := 1000, tufe12mAvgBps := 5000, isForeignCurrency := true }).overallStatus = .voidMandatory := by
  decide

/-- Is sozlesmesi duzeltme taniklari: tam 18 ayda 4 haftalik kayit iki okumali; belirli sureli
    sozlesmede m. 17 tabani yok; maden disi yer alti isinde +4 gun ve fazla calisma yasagi;
    gece calismasi; zorunlu halde 270 saati asan kayit; yas tabani sirasi; suresiz yasak. -/
theorem employment_correction_witnesses :
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 18, contractNoticeWeeks := 4, annualOvertimeCapHours := 0, workerAge := 30, contractAnnualLeaveDays := 14 }).overallStatus = .needsJudicialReview ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 24, contractNoticeWeeks := 0, annualOvertimeCapHours := 0, workerAge := 30, contractAnnualLeaveDays := 14, isIndefiniteTerm := false }).overallStatus = .compliant ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 100, hasWorkerOvertimeConsent := true, workerAge := 35, contractAnnualLeaveDays := 14, isUndergroundWork := true }).effectiveAnnualLeaveDays = 18 ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 100, hasWorkerOvertimeConsent := true, workerAge := 35, contractAnnualLeaveDays := 14, isUndergroundWork := true }).effectiveOvertimeCapHours = 0 ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 100, hasWorkerOvertimeConsent := true, workerAge := 35, contractAnnualLeaveDays := 14, isNightWork := true }).effectiveOvertimeCapHours = 0 ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 300, isEmergencyM42_43 := true, workerAge := 35, contractAnnualLeaveDays := 14 }).overallStatus = .needsJudicialReview ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 36, contractNoticeWeeks := 6, annualOvertimeCapHours := 0, workerAge := 52, contractAnnualLeaveDays := 20, isUndergroundWork := true }).overallStatus = .needsJudicialReview ∧
    (auditEmploymentContract { probationMonths := 2, tenureMonths := 24, contractNoticeWeeks := 6, annualOvertimeCapHours := 0, workerAge := 35, contractAnnualLeaveDays := 14, hasNonCompeteClause := true, ncWrittenForm := true, ncWorkerHasCapacity := true, ncProtectedInfoAndRisk := true, ncDurationMonths := 0 }).effectiveNonCompeteMonths = some 24 := by
  decide

/-- Faiz ve KVKK duzeltme taniklari: temerrut orani susuldugunda TBK m. 120/3; tuketici
    isleminde TTK m. 8/3; ozel nitelikli veride m. 6/4; Ilke Karari 2026/347. -/
theorem interest_and_kvkk_correction_witnesses :
    (auditInterestClause ⟨false, 2400, some 3600, 2400, none, false⟩).effectiveDefaultInterestBps = 3600 ∧
    (auditInterestClause ⟨false, 2400, none, 2400, none, false⟩).effectiveDefaultInterestBps = 2400 ∧
    (auditInterestClause ⟨true, 2400, some 6000, 2400, some 9000, true⟩).overallStatus = .needsJudicialReview ∧
    (auditKvkkConsentClause ⟨true, true, false, false, false, false, false, false, false⟩).processingLawful = false ∧
    (auditKvkkConsentClause ⟨false, true, true, true, true, true, false, false, true⟩).processingLawful = true ∧
    (auditKvkkConsentClause ⟨false, true, true, true, true, true, false, false, true⟩).overallStatus = .needsJudicialReview := by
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

private def optNatOpt (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok (.num n) => (parseExactNonNegInt k n).map some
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
  "hasLatePenaltyClause", "hasAccelerationClause", "hasExtraPaymentObligation",
  "tenantIsMerchantOrLegalPerson", "isForeignCurrency", "fiveYearsElapsed"
]

private def employmentAllowedKeys : List String := [
  "domain", "isCollectiveBargaining", "probationMonths", "tenureMonths", "tenureExtraDays",
  "contractNoticeWeeks", "annualOvertimeCapHours", "hasWorkerOvertimeConsent",
  "isUndergroundMining", "isEmergencyM42_43", "workerAge", "waivesAnnualLeave",
  "contractAnnualLeaveDays", "isSeasonalUnderOneYear", "hasNonCompeteClause",
  "ncWrittenForm", "ncWorkerHasCapacity", "ncProtectedInfoAndRisk",
  "ncDurationMonths", "ncHasSpecialCircumstances", "ncUnreasonableScope",
  "isIndefiniteTerm", "isUndergroundWork", "isNightWork", "isHealthLimitedWork",
  "isPartTime", "isPregnantOrNursing"
]

private def interestAllowedKeys : List String := [
  "domain", "isCommercialBusiness", "legalBaseInterestBps",
  "contractBaseInterestBps", "legalDefaultInterestBps", "contractDefaultInterestBps",
  "isConsumerTransaction"
]

private def kvkkAllowedKeys : List String := [
  "domain", "isSpecialCategoryData", "hasNonConsentStatutoryBasis",
  "hasConsentClause", "isSpecificTopic", "isInformed",
  "isFreelyGiven", "isBundledAsMandatoryCondition",
  "hasBoardAdequateMeasures", "consentCoversSameProcessing"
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
      let isFx ← optBool j "isForeignCurrency" false
      let fiveElapsed ← optBool j "fiveYearsElapsed" false
      -- 6217 Gecici m. 2: 01.07.2020 oncesi isyeri kirasinda kiracinin sifati zorunludur
      let tenantTacir : Option Bool ←
        if !isRes && !diffDateLe lease6217SuspensionEnd rDate then
          (reqBool j "tenantIsMerchantOrLegalPerson").map some
        else
          match j.getObjVal? "tenantIsMerchantOrLegalPerson" with
          | .error _ => .ok none
          | .ok _ => (reqBool j "tenantIsMerchantOrLegalPerson").map some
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
          tenantIsMerchantOrLegalPerson := tenantTacir
          isForeignCurrency := isFx
          fiveYearsElapsed := fiveElapsed
        }
        .ok <| Json.mkObj [
          ("status", Json.str "ok"),
          ("domain", Json.str domain),
          ("overallStatus", Json.str res.overallStatus.toString),
          ("requiresJudicialReview", Json.bool res.requiresJudicialReview),
          ("statutoryRentCapBps", optNatToJson res.statutoryRentCapBps),
          ("effectiveRentIncreaseBps", optNatToJson res.effectiveRentIncreaseBps),
          ("effectiveDepositKurus", Json.num res.effectiveDepositKurus),
          ("findings", Json.arr (res.findings.map findingToJson).toArray)
        ]
  | "employment_4857_tbk" =>
    rejectUnknownKeys j employmentAllowedKeys
    let isCba ← optBool j "isCollectiveBargaining" false
    let prob ← reqNat j "probationMonths"
    let ten ← reqNat j "tenureMonths"
    let tenDays ← optNat j "tenureExtraDays" 0
    if tenDays > 30 then throw "invalid_nat:tenureExtraDays"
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
    let indef ← optBool j "isIndefiniteTerm" true
    let ugWork ← optBool j "isUndergroundWork" false
    let night ← optBool j "isNightWork" false
    let health ← optBool j "isHealthLimitedWork" false
    let partTime ← optBool j "isPartTime" false
    let pregnant ← optBool j "isPregnantOrNursing" false
    let res := auditEmploymentContract {
      isCollectiveBargaining := isCba
      probationMonths := prob
      tenureMonths := ten
      tenureExtraDays := tenDays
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
      isIndefiniteTerm := indef
      isUndergroundWork := ugWork
      isNightWork := night
      isHealthLimitedWork := health
      isPartTime := partTime
      isPregnantOrNursing := pregnant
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
    let conBase ← optNatOpt j "contractBaseInterestBps"
    let legDef ← reqNat j "legalDefaultInterestBps"
    let conDef ← optNatOpt j "contractDefaultInterestBps"
    let isCons ← optBool j "isConsumerTransaction" false
    let res := auditInterestClause {
      isCommercialBusiness := isComm
      legalBaseInterestBps := legBase
      contractBaseInterestBps := conBase
      legalDefaultInterestBps := legDef
      contractDefaultInterestBps := conDef
      isConsumerTransaction := isCons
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
    let isSpec ← reqBool j "isSpecialCategoryData"
    let hasStat ← optBool j "hasNonConsentStatutoryBasis" false
    let hasClause ← reqBool j "hasConsentClause"
    let specTop ← if hasClause then reqBool j "isSpecificTopic" else optBool j "isSpecificTopic" false
    let inf ← if hasClause then reqBool j "isInformed" else optBool j "isInformed" false
    let free ← if hasClause then reqBool j "isFreelyGiven" else optBool j "isFreelyGiven" false
    let bundled ← if hasClause then reqBool j "isBundledAsMandatoryCondition" else optBool j "isBundledAsMandatoryCondition" false
    let measures ← if isSpec then reqBool j "hasBoardAdequateMeasures" else optBool j "hasBoardAdequateMeasures" false
    let covers ← if hasClause && hasStat then reqBool j "consentCoversSameProcessing" else optBool j "consentCoversSameProcessing" false
    let res := auditKvkkConsentClause {
      isSpecialCategoryData := isSpec
      hasNonConsentStatutoryBasis := hasStat
      hasConsentClause := hasClause
      isSpecificTopic := specTop
      isInformed := inf
      isFreelyGiven := free
      isBundledAsMandatoryCondition := bundled
      hasBoardAdequateMeasures := measures
      consentCoversSameProcessing := covers
    }
    .ok <| Json.mkObj [
      ("status", Json.str "ok"),
      ("domain", Json.str domain),
      ("overallStatus", Json.str res.overallStatus.toString),
      ("processingLawful", Json.bool res.processingLawful),
      ("consentClauseValid", Json.bool res.consentClauseValid),
      ("boardDecision2026_347Compliant", Json.bool res.boardDecision2026_347Compliant),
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

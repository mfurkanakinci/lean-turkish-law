/-
  Main.lean
  TrLaw Lean 4 Türk Mevzuatı Doğrulayıcı, Birincil + İkincil Tam Korpus Kanun Teklifi
  Linteri ve Çalıştırılabilir Hukuk Hesaplama Motoru (`lake exe trlaw`).
-/

import TrLaw
import TrLaw.Reasoning.Export

open TrLaw
open TrLaw.Temporal
open TrLaw.FullCorpus
open TrLaw.Secondary
open TrLaw.Iyuk
open TrLaw.Codes.Tatiller2429
open TrLaw.Codes.Hmk6100
open TrLaw.Codes.IsKanunu4857
open TrLaw.Codes.Tck5237
open TrLaw.Codes.Gvk193
open TrLaw.Codes.Tmk4721
open TrLaw.Codes.Infaz5275
open TrLaw.ParagraphImpact
open TrLaw.EnhancementsAudit
open TrLaw.TextReader

def parseIsoDate (s : String) : Option SimpleDate :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      if y ≥ 1970 && m ≥ 1 && m ≤ 12 && d ≥ 1 && d ≤ daysInMonth y m then some ⟨y, m, d⟩ else none
    | _, _, _ => none
  | _ => none

/-- CLI dava türü: tanınmayan değer hata verir (sessiz varsayılan yoktur). -/
def parseIyukSuit (kindStr : String) : Option SuitKind :=
  match kindStr with
  | "vergi" => some .vergi
  | "idare" => some .idareDanistay
  | "ivedi" => some .ivedi
  | "merkezi" => some .merkeziSinav
  | _ =>
    match kindStr.splitOn ":" with
    | ["diger", n] => n.toNat?.map SuitKind.ozelOtherStatute
    | [n]          => n.toNat?.map SuitKind.ozel
    | _            => none

def parseHmkKind (kindStr : String) : Option HmkDeadlineKind :=
  match kindStr with
  | "temyiz"  => some .temyizBasvurusu
  | "cevap"   => some .cevapSuresi
  | "tedbir"  => some .ihtiyatiTedbirItiraz
  | "istinaf" => some .istinafBasvurusu
  | _ =>
    match kindStr.splitOn ":" with
    | ["hmk", n] => n.toNat?.map HmkDeadlineKind.hmkKanuniGun
    | [n]        => n.toNat?.map HmkDeadlineKind.ozelGun
    | _          => none

/-- CLI iş sınıfı (HMK m. 103/1). -/
def parseRecessClass (s : String) : Option CaseRecessClass :=
  match s with
  | "genel"         => some .notListedInM103
  | "koruma"        => some .provisionalProtection
  | "nafaka"        => some .alimonyParentageCustody
  | "nufus"         => some .civilRegistryCorrection
  | "isci"          => some .employeeClaim
  | "defter"        => some .commercialBooksOrSecurities
  | "iflas"         => some .bankruptcyConcordatRestructuring
  | "kesif"         => some .recessSiteInspection
  | "tahkim"        => some .arbitrationCourtWork
  | "cekismesiz"    => some .nonContentious
  | "ivedi"         => some .urgentByLawOrCourtOrder
  | "bilinmiyor"    => some .unknown
  | _               => none

def cliUsageError (msg : String) : IO Unit := do
  IO.eprintln msg
  IO.Process.exit 1

def printCalendarWarnings (cov : CalendarCoverageStatus) (suspension : Bool) : IO Unit := do
  if cov == .outOfReligiousCalendarRange then
    IO.println s!"  UYARI         : {cov}. Dini bayramlar teyit edilmedi."
  if suspension then
    IO.println "  UYARI         : Süre 7226 geçici m.1 (2020) durma dönemiyle örtüşüyor; durma HESAPLANMADI."

def printIyukDetail (kindStr : String) (suit : SuitKind) (det : IyukDeadlineDetail) : IO Unit := do
  IO.println s!"İYUK son gün ({kindStr}, {suit.baseDays} gün): {det.finalDate} ({dayOfWeekName det.finalDate})"
  IO.println s!"  Ham bitiş     : {det.rawEnd} ({dayOfWeekName det.rawEnd})"
  if det.hitRecess then
    IO.println s!"  Adli tatil    : İYUK m. 61 & m. 8/3 uzaması → {det.afterRecess} ({dayOfWeekName det.afterRecess})"
  if det.skippedReasons.isEmpty then
    IO.println "  Tatil uzaması : Yok (çalışma günü)"
  else
    IO.println s!"  Tatil uzaması : {det.skippedReasons.length} gün ileri atıldı (İYUK m. 8/2 + 2429 s. K.):"
    for (sd, reason) in det.skippedReasons do
      IO.println s!"    - {sd}: {reason}"
  if let some d := det.eveAlternative then
    IO.println s!"  Diğer okuma   : yarım gün arefe de tatil sayılırsa {d} (varsayılan: erken tarih)."
  if let some d := det.recessAlternative then
    IO.println s!"  Diğer okuma   : ara verme uzaması okumasına göre {d} (varsayılan: erken tarih)."
  printCalendarWarnings det.calendarCoverage det.suspensionPeriodNotComputed

def printHmkDetail (kindStr : String) (k : HmkDeadlineKind) (det : HmkDeadlineDetail) : IO Unit := do
  IO.println s!"HMK son gün ({kindStr}, {hmkBaseDays k} gün): {det.finalDate} ({dayOfWeekName det.finalDate})"
  IO.println s!"  Ham bitiş     : {det.rawEnd} ({dayOfWeekName det.rawEnd})"
  if det.hitRecess then
    IO.println s!"  Adli tatil    : HMK m. 102–104 uzaması → {det.afterRecess} ({dayOfWeekName det.afterRecess})"
  if det.skippedReasons.isEmpty then
    IO.println "  Tatil uzaması : Yok (çalışma günü)"
  else
    IO.println s!"  Tatil uzaması : {det.skippedReasons.length} gün ileri atıldı (HMK m. 93 + 2429 s. K.):"
    for (sd, reason) in det.skippedReasons do
      IO.println s!"    - {sd}: {reason}"
  if let some d := det.eveAlternative then
    IO.println s!"  Diğer okuma   : yarım gün arefe de tatil sayılırsa {d} (varsayılan: erken tarih)."
  if let some d := det.recessAlternative then
    IO.println s!"  Diğer okuma   : adli tatil okumasına göre (HGK: 8 Eylül) {d} (varsayılan: erken tarih)."
  printCalendarWarnings det.calendarCoverage det.suspensionPeriodNotComputed

/-- `calc hmk`: iş sınıfı verilmezse m. 104 uygulanan ve uygulanmayan tarihler birlikte yazılır. -/
def runCalcHmk (dateStr kindStr : String) (classStr : String) : IO Unit := do
  match parseIsoDate dateStr, parseHmkKind kindStr, parseRecessClass classStr with
  | none, _, _ => cliUsageError s!"Geçersiz tarih: {dateStr} (YYYY-AA-GG)"
  | _, none, _ => cliUsageError s!"Tanınmayan süre türü: {kindStr} (istinaf|temyiz|cevap|tedbir|N|hmk:N)"
  | _, _, none => cliUsageError s!"Tanınmayan iş sınıfı: {classStr} (genel|isci|nafaka|nufus|koruma|defter|iflas|kesif|tahkim|cekismesiz|ivedi|bilinmiyor)"
  | some d, some k, some cls =>
    match cls.subjectToM104? with
    | some true =>
      IO.println "Varsayım: iş m. 103'te sayılmıyor (m. 104 uygulanır)."
      printHmkDetail kindStr k (computeHmkDeadlineDetail d k)
    | some false =>
      IO.println "Varsayım: iş m. 103 kapsamında (adli tatilde görülür, m. 104 uygulanmaz)."
      printHmkDetail kindStr k (computeHmkDeadlineDetail d k true)
    | none =>
      let ordinary := computeHmkDeadlineDetail d k
      let exempt := computeHmkDeadlineDetail d k true
      if ordinary.finalDate == exempt.finalDate then
        printHmkDetail kindStr k ordinary
      else
        IO.println s!"İş sınıfı belirtilmedi. m. 103'teki işte son gün {exempt.finalDate}, diğer işlerde {ordinary.finalDate}. Güvenli tarih: {exempt.finalDate}."
        printHmkDetail kindStr k exempt
/-- Kısaltmalı madde kimliklerini (örn. `2942:m.10`, `657:m.36`, `2004:gecici.20`,
    `khk-375:ek.31`) kanonik `ArticleId` anahtarına (`2942:madde:10:`, `t5-657:madde:36:`) çevirir. -/
def normalizeArticleTarget (idx : FastCorpusIndex) (raw : String) : String :=
  let s := raw.trimAscii.toString
  -- Önce olduğu gibi haritada varsa doğrudan döndür
  if idx.nodeMap.contains s then s
  else
    let canon :=
      match s.splitOn ":" with
      | [law, rest] =>
        let (kind, numPart) :=
          if rest.startsWith "ek-gecici." then ("ek-gecici", (rest.drop 10).toString)
          else if rest.startsWith "gecici." then ("gecici", (rest.drop 7).toString)
          else if rest.startsWith "ek." then ("ek", (rest.drop 3).toString)
          else if rest.startsWith "m." then ("madde", (rest.drop 2).toString)
          else if rest.startsWith "md." then ("madde", (rest.drop 3).toString)
          else ("madde", rest)
        s!"{law}:{kind}:{numPart}:"
      | [law, kind, num] => s!"{law}:{kind}:{num}:"
      | _ => s
    if idx.nodeMap.contains canon then canon
    else
      -- Tertip öneki denemesi (657 → t5-657, 4483 → t5-4483, 3201 → t3-3201 vb.)
      match canon.splitOn ":" with
      | law :: rest =>
        let tail := String.intercalate ":" rest
        let t5 := s!"t5-{law}:{tail}"
        let t3 := s!"t3-{law}:{tail}"
        if idx.nodeMap.contains t5 then t5
        else if idx.nodeMap.contains t3 then t3
        else canon
      | _ => canon

def printSecondaryReport (pIdx : FastCorpusIndex) (sIdx : FastSecondaryIndex) : IO Unit := do
  let st := secondary_corpus_stats pIdx
  let m := secondaryCorpusMeta
  IO.println "=== TrLaw Lean 4 İkincil Mevzuat Denetimi (ikincil_mevzuat) ==="
  IO.println s!"Kaynak arşiv      : {st.totalDocsInDb} belge (Yönetmelik={m.yonetmelikDocsInDb}, Tebliğ={m.tebligDocsInDb}, Tüzük={m.tuzukDocsInDb}) | {st.totalPassagesInDb} pasaj"
  IO.println s!"Lean 4 derlenmiş  : {st.citingDocsCompiled} atıf yapan ikincil belge | {st.edgesTotal} tekil ikincil→birincil kenar ({st.edgesUnack} sessiz, {st.edgesDayanak} dayanak)"
  IO.println s!"  Tür kırılımı    : Yönetmelik={st.yonetmelikEdgesUnack} | Tebliğ={st.tebligEdgesUnack} | Tüzük={st.tuzukEdgesUnack} (sessiz kenar)"
  IO.println s!"  Genel durum     : geçerli={st.edgesValid} | mülga-madde={st.edgesBrokenRepealed} | mülga-kanun/KHK={st.edgesStaleSuperseded} | AYM-tam-iptal={st.edgesAymAnnulled} | AYM-bekleyen={st.edgesAymPending} | eksik-madde={st.edgesBrokenMissing} | korpus-dışı-kanun={st.edgesMissingLaw}"
  IO.println s!"  Dayanak riski   : geçerli={st.dayanakValid} | mülga-madde={st.dayanakBrokenRepealed} | mülga-kanun/KHK={st.dayanakStaleSuperseded} | AYM-tam-iptal={st.dayanakAymAnnulled} | AYM-bekleyen={st.dayanakAymPending} | eksik-madde={st.dayanakBrokenMissing} | korpus-dışı={st.dayanakMissingLaw}"
  IO.println s!"  Belge düzeyi    : {m.docLevelStaleUnack} mülga temel kod anması ({m.docLevelStaleDayanak} dayanak)"
  IO.println ""
  IO.println "--- Öne Çıkan Birincil Maddelerin İkincil Mevzuat Bağımlılıkları ---"
  for (label, tid) in [
    ("5544 m.21 (Mülga)", "5544:madde:21:"),
    ("DMK 657 m.36", "t5-657:madde:36:"),
    ("Kamulaştırma 2942 m.10 (AYM Bekleyen)", "2942:madde:10:"),
    ("İİK 2004 Geçici m.20 (AYM İptal)", "2004:gecici:20:"),
    ("KHK-375 Ek m.31 (AYM İptal)", "khk-375:ek:31:"),
    ("CBK-4 m.117 (AYM İptal)", "cbk-4:madde:117:"),
    ("TRT 2954 m.47 (AYM İptal)", "2954:madde:47:")
  ] do
    let rep := lintPrimaryWithSecondary pIdx sIdx #[tid]
    IO.println s!"  [{label}] birincil yetim={rep.primaryReport.orphaned.size} | ikincil={rep.affectedSecondary.size} (dayanak={rep.dayanakCount}: Yön={rep.affectedYonetmelik}, Teb={rep.affectedTeblig}, Tüz={rep.affectedTuzuk})"

def printSummaryReport : IO Unit := do
  let idx := buildFastIndex
  let sIdx := buildFastSecondaryIndex
  let audit := runFullCorpusAudit idx
  let secAudit := secondary_corpus_stats idx
  let s := fullCorpusSummary

  IO.println "=== TrLaw Lean 4 Türk Mevzuatı Biçimsel Doğrulayıcı (Birincil + İkincil Tam Paket) ==="
  IO.println s!"Birincil korpus : {s.totalLaws} belge | {audit.nodesTotal} madde düğümü | {audit.edgesTotal} yürürlükteki gövde atfı"
  IO.println s!"  Düğümler → yürürlükte={audit.nodesInForce} | mülga={audit.nodesRepealed} | AYM iptal={audit.nodesAymAnnulled} | AYM bekleyen={audit.nodesAymPending}"
  IO.println s!"  Kenarlar → kırık-mülga={audit.edgesRepealedTgt} | AYM-uçurumu={audit.edgesAymTgt} | mülga-kod={audit.edgesStaleCode} | eksik-madde/dış={audit.edgesDangling}"
  IO.println s!"  Döngüler → 2'li={s.cycles2}, 3'lü={s.cycles3}"
  IO.println s!"İkincil korpus  : {secAudit.totalDocsInDb} belge ({secAudit.citingDocsCompiled} atıf yapan) | {secAudit.edgesTotal} ikincil→birincil kenar ({secAudit.edgesDayanak} dayanak)"
  IO.println s!"  İkincil risk   → mülga-madde={secAudit.edgesBrokenRepealed} (dayanak={secAudit.dayanakBrokenRepealed}) | mülga-kanun={secAudit.edgesStaleSuperseded} (dayanak={secAudit.dayanakStaleSuperseded}) | AYM={secAudit.edgesAymAnnulled + secAudit.edgesAymPending} (dayanak={secAudit.dayanakAymAnnulled + secAudit.dayanakAymPending})"

  IO.println ""
  IO.println "--- ADV-046 Zamansal ve Fıkra-Düzeyli AYM İptal Sınır Testi ---"
  let dBefore : SimpleDate := ⟨2025, 9, 5⟩
  let dAfter  : SimpleDate := ⟨2025, 9, 6⟩
  for d in [SimpleDate.mk 2024 12 5, SimpleDate.mk 2024 12 6] do
    IO.println s!"  CBK 4 m.52(4) @ {d} : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry d edgeCbk4_52_f4}"
  IO.println s!"  CBK 4 m.52(4) @ 2025-09-05 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry dBefore edgeCbk4_52_f4}"
  IO.println s!"  CBK 4 m.52(4) @ 2025-09-06 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry dAfter edgeCbk4_52_f4}"
  IO.println s!"  CBK 4 m.52(3) @ 2025-09-05 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry dBefore edgeCbk4_52_f3_control} (komşu kontrol)"
  IO.println s!"  CBK 4 m.52(3) @ 2025-09-06 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry dAfter edgeCbk4_52_f3_control} (komşu kontrol)"
  IO.println s!"  2942 m.10     @ 2027-02-20 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 20⟩ edgeKam2942_10_ref}"
  IO.println s!"  2942 m.10     @ 2027-02-21 : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 21⟩ edgeKam2942_10_ref}"
  IO.println s!"  [İkincil] Resmî İlan Yön. → 2942 m.10 @ 2027-02-21 : {evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry ⟨2027, 2, 21⟩ edgeSecResmiIlan_2942_10}"

  IO.println ""
  IO.println "--- Birincil + İkincil Tam Korpus Kanun Teklifi Etki Linteri ---"
  for (label, tid) in [
    ("TBK 6098 m.344", "6098:madde:344:"),
    ("Kamulaştırma 2942 m.10", "2942:madde:10:"),
    ("TCK 5237 m.188", "5237:madde:188:"),
    ("DMK 657 m.36", "t5-657:madde:36:"),
    ("KHK-659 m.11", "khk-659:madde:11:"),
    ("CBK-1 m.97", "cbk-1:madde:97:")
  ] do
    let rep := lintPrimaryWithSecondary idx sIdx #[tid]
    let pRep := rep.primaryReport
    let preview := String.intercalate ", " ((pRep.orphaned.toList.take 5).map toString)
    IO.println s!"  [{label}] safe={rep.safeWithSecondary} | birincil={pRep.orphaned.size} ({pRep.affectedLaws.size} kanun) | ikincil={rep.affectedSecondary.size} (dayanak={rep.dayanakCount}) | örnek: {preview}"

  IO.println ""
  IO.println "--- Çalıştırılabilir Türk Hukuku Motorları (2429 Dini Bayram + Arefe Dahil, Sıfır `sorry`) ---"
  IO.println s!"  [İYUK m.7/8/61] 2025-06-15 tebliğ (60g + adli tatil + Pazar) → {computeIyukDeadline ⟨2025, 6, 15⟩ .idareDanistay}"
  IO.println s!"  [İYUK + 2429]   2026-04-27 vergi (30g → 27 Mayıs Kurban + Pazar) → {computeIyukDeadline ⟨2026, 4, 27⟩ .vergi}"
  IO.println s!"  [HMK + 2429]    2026-03-05 tebliğ (14g → 19 Mart Ramazan arefesi, arefe son gün) → {computeHmkDeadline ⟨2026, 3, 5⟩ (.ozelGun 14)}"
  IO.println s!"  [HMK m.345/104] 2026-10-14 tebliğ (14g → 28 Ekim arefesi) → {computeHmkDeadline ⟨2026, 10, 14⟩ .istinafBasvurusu}"
  IO.println s!"  [4857 m.17/53]  3 yıl kıdem, 52 yaş, yeraltı → ihbar={noticeWeeks 36} hafta, izin={annualLeaveDays 3 52 true} gün"
  IO.println s!"  [1475 m.14]     2 yıl, 80.000 TL brüt, 46.655,43 TL tavan → {computeSeveranceKurus 8000000 4665543 730 .employerWithoutJustCause} kr"
  IO.println s!"  [TCK m.31/62]   12 yıl temel, 16 yaş + m.62 → {computeFinalPenaltyDays (12 * 365) 16 false 2 false true} gün | m.66 ağır. müebbet(13 yaş)={statuteOfLimitationsMonths .aggravatedLife 13} ay"
  IO.println s!"  [GVK m.103]     2025 ücret 1.200.000 TL → vergi={computeTax tariff2025Wage 1200000} TL, net={netIncome tariff2025Wage 1200000} TL"

def sevReasonStr : TerminationReason → String
  | .employerWithoutJustCause => "employerWithoutJustCause"
  | .employeeJustCauseM24     => "employeeJustCauseM24"
  | .militaryService          => "militaryService"
  | .retirement               => "retirement"
  | .marriageWithinOneYear    => "marriageWithinOneYear"
  | .death                    => "death"
  | .employerJustCauseM25_2   => "employerJustCauseM25_2"
  | .employeeResignation      => "employeeResignation"

def ceilingStr : PenaltyCeiling → String
  | .aggravatedLife => "aggravatedLife"
  | .life           => "life"
  | .yearsGe20      => "yearsGe20"
  | .yearsGt5Lt20   => "yearsGt5Lt20"
  | .yearsLe5OrFine => "yearsLe5OrFine"

def outcomeTag : TemporalRefOutcome → String
  | .valid                   => "VALID"
  | .brokenDangling          => "BROKEN_DANGLING"
  | .brokenRepealed          => "BROKEN_REPEALED"
  | .brokenParagraph         => "BROKEN_PARAGRAPH"
  | .staleSuperseded         => "STALE_SUPERSEDED"
  | .decidedUnpublished _    => "DECIDED_UNPUBLISHED"
  | .deferredAymAnnulment _  => "DEFERRED_AYM_ANNULMENT"
  | .effectiveAymAnnulment _ => "EFFECTIVE_AYM_ANNULMENT"

def printGoldenVectors : IO Unit := do
  -- 1. İYUK vektörleri
  let iyukCases : List (String × SimpleDate × String × Nat × String × Nat) := [
    ("iyuk-idare-adli-tatil-2026", ⟨2026, 6, 15⟩, "idareDanistay", 60, "dogrudan", 0),
    ("iyuk-idare-pazar-cift-2025", ⟨2025, 6, 15⟩, "idareDanistay", 60, "dogrudan", 0),
    ("iyuk-vergi-cumartesi-2026", ⟨2026, 3, 5⟩, "vergi", 30, "dogrudan", 0),
    ("iyuk-vergi-kurban-2026", ⟨2026, 4, 27⟩, "vergi", 30, "dogrudan", 0),
    ("iyuk-ozel-ramazan-arefe-2026", ⟨2026, 3, 5⟩, "ozel", 14, "dogrudan", 0),
    ("iyuk-ozel-28-ekim-arefe-2026", ⟨2026, 10, 14⟩, "ozel", 14, "dogrudan", 0),
    ("iyuk-idare-1-mayis-2026", ⟨2026, 3, 2⟩, "idareDanistay", 60, "dogrudan", 0),
    ("iyuk-idare-15-temmuz-2026", ⟨2026, 5, 16⟩, "idareDanistay", 60, "dogrudan", 0),
    ("iyuk-m10-sukut-2026", ⟨2026, 1, 5⟩, "idareDanistay", 60, "m10_sukut", 0),
    ("iyuk-m10-ekim-2026", ⟨2026, 10, 1⟩, "idareDanistay", 60, "m10_sukut", 0),
    ("iyuk-m11-ust-makam-2026", ⟨2026, 1, 5⟩, "idareDanistay", 60, "m11_ust_makam", 20),
    ("iyuk-m11-ocak30-2026", ⟨2026, 1, 30⟩, "idareDanistay", 60, "m11_ust_makam", 20)
  ]
  let iyukJson := iyukCases.map fun (vid, d, suitName, days, flow, elapsed) =>
    let suit := match suitName with
      | "idareDanistay" => SuitKind.idareDanistay
      | "vergi"         => SuitKind.vergi
      | _               => SuitKind.ozel days
    let finalDate := match flow with
      | "m10_sukut"     => toString (computeIyukM10SilentRejectionDeadline d suit)
      | "m11_ust_makam" =>
          match computeIyukM11ResumeDeadline d suit elapsed with
          | some r => toString r
          | none   => "none"
      | _               => toString (computeIyukDeadline d suit)
    s!"    \{\"id\": \"{vid}\", \"startDate\": \"{d}\", \"suit\": \"{suitName}\", \"customDays\": {days}, \"flow\": \"{flow}\", \"elapsed\": {elapsed}, \"expectedFinalDate\": \"{finalDate}\"}"

  -- 2. HMK vektörleri
  let hmkCases : List (String × SimpleDate × String × Nat) := [
    ("hmk-istinaf-ramazan-arefe-2026", ⟨2026, 3, 5⟩, "istinafBasvurusu", 14),
    ("hmk-istinaf-28-ekim-arefe-2026", ⟨2026, 10, 14⟩, "istinafBasvurusu", 14),
    ("hmk-temyiz-kurban-2026", ⟨2026, 5, 13⟩, "temyizBasvurusu", 14),
    ("hmk-cevap-adli-tatil-2026", ⟨2026, 7, 15⟩, "cevapSuresi", 14),
    ("hmk-tedbir-adli-tatil-ici-2026", ⟨2026, 7, 25⟩, "ihtiyatiTedbirItiraz", 7),
    ("hmk-ozel-23-nisan-2026", ⟨2026, 4, 9⟩, "ozelGun", 14),
    ("hmk-ozel-19-mayis-2026", ⟨2026, 5, 5⟩, "ozelGun", 14),
    ("hmk-ozel-30-agustos-2026", ⟨2026, 8, 16⟩, "ozelGun", 14),
    ("hmk-kanuni-gun-adli-tatil-2026", ⟨2026, 7, 13⟩, "hmkKanuniGun", 7),
    ("hmk-ozel-gun-adli-tatil-2026", ⟨2026, 7, 13⟩, "ozelGun", 7)
  ]
  let hmkJson := hmkCases.map fun (vid, d, kindName, days) =>
    let k := match kindName with
      | "istinafBasvurusu"    => HmkDeadlineKind.istinafBasvurusu
      | "temyizBasvurusu"     => HmkDeadlineKind.temyizBasvurusu
      | "cevapSuresi"         => HmkDeadlineKind.cevapSuresi
      | "ihtiyatiTedbirItiraz" => HmkDeadlineKind.ihtiyatiTedbirItiraz
      | "hmkKanuniGun"        => HmkDeadlineKind.hmkKanuniGun days
      | _                     => HmkDeadlineKind.ozelGun days
    let finalDate := computeHmkDeadline d k
    s!"    \{\"id\": \"{vid}\", \"startDate\": \"{d}\", \"kind\": \"{kindName}\", \"customDays\": {days}, \"expectedFinalDate\": \"{finalDate}\"}"

  -- 3. 4857 İş Kanunu & 1475 m.14 vektörleri
  let laborCases : List (String × Nat × Nat × Bool × Nat × Nat × Nat × TerminationReason) := [
    ("is-3ay-25yas-yerustu", 3, 25, false, 3000000, 4665543, 90, .employerWithoutJustCause),
    ("is-10ay-18yas-yerustu", 10, 18, false, 3500000, 4665543, 300, .employerWithoutJustCause),
    ("is-18ay-30yas-yerustu", 18, 30, false, 4000000, 4665543, 548, .employerWithoutJustCause),
    ("is-19ay-30yas-yerustu", 19, 30, false, 4000000, 4665543, 578, .employerWithoutJustCause),
    ("is-36ay-52yas-yeralti", 36, 52, true, 8000000, 4665543, 730, .employerWithoutJustCause),
    ("is-72ay-35yas-yerustu", 72, 35, false, 4500000, 4665543, 2190, .employeeJustCauseM24),
    ("is-180ay-45yas-yeralti", 180, 45, true, 9000000, 4665543, 5475, .retirement),
    ("is-24ay-istifa-sifir", 24, 30, false, 5000000, 4665543, 730, .employeeResignation),
    ("is-24ay-ahlak-sifir", 24, 30, false, 5000000, 4665543, 730, .employerJustCauseM25_2),
    ("is-24ay-evlilik-tavanalti", 24, 28, false, 3200000, 4665543, 730, .marriageWithinOneYear),
    ("is-12ay-askerlik-tam1yil", 12, 23, false, 5000000, 4665543, 365, .militaryService)
  ]
  let laborJson := laborCases.map fun (vid, months, age, ug, gross, cap, tdays, rsn) =>
    let nw := noticeWeeks months
    let bf := badFaithCompensationWeeks months
    let lv := annualLeaveDays (months / 12) age ug
    let sv := computeSeveranceKurus gross cap tdays rsn
    s!"    \{\"id\": \"{vid}\", \"tenureMonths\": {months}, \"age\": {age}, \"underground\": {ug}, \"grossMonthlyKurus\": {gross}, \"capKurus\": {cap}, \"tenureDays\": {tdays}, \"reason\": \"{sevReasonStr rsn}\", \"expectedNoticeWeeks\": {nw}, \"expectedBadFaithWeeks\": {bf}, \"expectedAnnualLeaveDays\": {lv}, \"expectedSeveranceKurus\": {sv}}"

  -- 4. 5237 TCK m.31 (7593/2 dahil) & m.66 vektörleri
  let tckCases : List (String × Nat × Nat × Bool × Nat × Bool × Bool × Bool × PenaltyCeiling) := [
    ("tck-11yas-sorumsuz", 10 * 365, 11, false, 2, false, false, false, .aggravatedLife),
    ("tck-11yas-f4-sorumsuz", 20 * 365, 11, false, 2, false, false, true, .aggravatedLife),
    ("tck-14yas-20yil-tavan9", 20 * 365, 14, false, 2, false, false, false, .yearsGe20),
    ("tck-14yas-20yil-f4", 20 * 365, 14, false, 2, false, false, true, .yearsGe20),
    ("tck-14yas-26yil-f4-tavan15", 26 * 365, 14, false, 2, false, false, true, .aggravatedLife),
    ("tck-16yas-12yil-m62", 12 * 365, 16, false, 2, false, true, false, .aggravatedLife),
    ("tck-16yas-24yil-tavan15", 24 * 365, 16, false, 2, false, false, false, .life),
    ("tck-16yas-24yil-f4-indirimsiz", 24 * 365, 16, false, 2, false, false, true, .life),
    ("tck-16yas-tesebbus-yardim-m62", 18 * 365, 16, true, 2, true, true, false, .yearsGt5Lt20),
    ("tck-13yas-tesebbus-q3", 10 * 365, 13, true, 3, false, false, false, .yearsLe5OrFine),
    ("tck-18yas-yetiskin-yardim-tavan8", 20 * 365, 18, false, 2, true, false, false, .yearsGe20),
    ("tck-25yas-yetiskin-m62", 12 * 365, 25, false, 2, false, true, false, .yearsGt5Lt20),
    ("tck-15yas-sinir-m31f3", 15 * 365, 15, false, 2, false, false, false, .yearsGt5Lt20),
    ("tck-12yas-sinir-m31f2", 12 * 365, 12, false, 2, false, false, false, .yearsLe5OrFine)
  ]
  let tckJson := tckCases.map fun (vid, bd, age, att, q, aid, m62, f4, ceil) =>
    let fin := computeFinalPenaltyDays bd age att q aid m62 f4
    let lim := statuteOfLimitationsMonths ceil age
    s!"    \{\"id\": \"{vid}\", \"baseDays\": {bd}, \"age\": {age}, \"isAttempt\": {att}, \"attemptQuarter\": {q}, \"isAiding\": {aid}, \"applyM62\": {m62}, \"applyM31F4\": {f4}, \"ceiling\": \"{ceilingStr ceil}\", \"expectedFinalDays\": {fin}, \"expectedLimitationMonths\": {lim}}"

  -- 5. 193 GVK m.103 (2025 & 2026 dilim sınırları)
  let gvkCases : List (String × Nat × String × Nat) := [
    ("gvk-2025-w-0", 2025, "wage", 0),
    ("gvk-2025-w-b1", 2025, "wage", 158000),
    ("gvk-2025-w-b1p1", 2025, "wage", 158001),
    ("gvk-2025-w-b2", 2025, "wage", 330000),
    ("gvk-2025-w-b3", 2025, "wage", 1200000),
    ("gvk-2025-w-b4", 2025, "wage", 4300000),
    ("gvk-2025-w-top", 2025, "wage", 5000000),
    ("gvk-2025-nw-b3", 2025, "nonWage", 800000),
    ("gvk-2025-nw-b3p1", 2025, "nonWage", 800001),
    ("gvk-2025-nw-top", 2025, "nonWage", 5000000),
    ("gvk-2026-w-0", 2026, "wage", 0),
    ("gvk-2026-w-b1", 2026, "wage", 190000),
    ("gvk-2026-w-b1p1", 2026, "wage", 190001),
    ("gvk-2026-w-b2", 2026, "wage", 400000),
    ("gvk-2026-w-b3", 2026, "wage", 1500000),
    ("gvk-2026-w-b4", 2026, "wage", 5300000),
    ("gvk-2026-w-top", 2026, "wage", 6000000),
    ("gvk-2026-nw-b3", 2026, "nonWage", 1000000),
    ("gvk-2026-nw-b3p1", 2026, "nonWage", 1000001),
    ("gvk-2026-nw-top", 2026, "nonWage", 6000000)
  ]
  let gvkJson := gvkCases.map fun (vid, yr, mode, inc) =>
    let t := match yr, mode with
      | 2025, "wage"    => tariff2025Wage
      | 2025, _         => tariff2025NonWage
      | _,    "wage"    => tariff2026Wage
      | _,    _         => tariff2026NonWage
    let tax := computeTax t inc
    let net := netIncome t inc
    s!"    \{\"id\": \"{vid}\", \"year\": {yr}, \"mode\": \"{mode}\", \"income\": {inc}, \"expectedTax\": {tax}, \"expectedNet\": {net}}"

  -- 6. Zamansal ADV-046 sınır vektörleri
  let tempCases : List (String × String × SimpleDate × CitationEdge) := [
    ("temp-cbk4-f4-2024-06-26", "cbk4_f4", ⟨2024, 6, 26⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f4-2024-06-27", "cbk4_f4", ⟨2024, 6, 27⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f4-2024-12-05", "cbk4_f4", ⟨2024, 12, 5⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f4-2024-12-06", "cbk4_f4", ⟨2024, 12, 6⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f4-2025-09-05", "cbk4_f4", ⟨2025, 9, 5⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f4-2025-09-06", "cbk4_f4", ⟨2025, 9, 6⟩, edgeCbk4_52_f4),
    ("temp-cbk4-f3-2025-09-06", "cbk4_f3", ⟨2025, 9, 6⟩, edgeCbk4_52_f3_control),
    ("temp-2942-m10-2027-02-21", "kam2942_10", ⟨2027, 2, 21⟩, edgeKam2942_10_ref)
  ]
  let tempJson := tempCases.map fun (vid, probe, d, edge) =>
    let out := outcomeTag (evalEdgeAt adv046BoundaryGraph temporalAymRegistry d edge)
    s!"    \{\"id\": \"{vid}\", \"probe\": \"{probe}\", \"asOf\": \"{d}\", \"expectedOutcome\": \"{out}\"}"

  -- 7. e-Tebligat (7201 m.7/a, HMK + İYUK) ve HMK m.92/2 ay sonu vektörleri (urgent true/false dahil)
  let etebCases : List (String × SimpleDate × String × Nat × Bool) := [
    ("eteb-hmk-ramazan-2026", ⟨2026, 3, 1⟩, "istinafBasvurusu", 0, false),
    ("eteb-hmk-haftasonu5-2026", ⟨2026, 4, 6⟩, "istinafBasvurusu", 0, false),
    ("eteb-hmk-adli-tatil-2026", ⟨2026, 7, 10⟩, "cevapSuresi", 0, false),
    ("eteb-hmk-kurban-2026", ⟨2026, 5, 8⟩, "temyizBasvurusu", 0, false),
    ("eteb-iyuk-vergi-kurban-2026", ⟨2026, 4, 22⟩, "iyuk_vergi", 0, false),
    ("eteb-iyuk-idare-adlitatil-2026", ⟨2026, 6, 10⟩, "iyuk_idare", 0, false),
    ("hmk-m92-ocak31-1ay-2026", ⟨2026, 1, 31⟩, "monthly", 1, false),
    ("hmk-m92-ocak31-1ay-2024", ⟨2024, 1, 31⟩, "monthly", 1, false),
    ("hmk-m92-mart31-1ay-2026", ⟨2026, 3, 31⟩, "monthly", 1, false),
    ("hmk-m92-haziran25-1ay-2026", ⟨2026, 6, 25⟩, "monthly", 1, false),
    ("hmk-m92-haziran25-1ay-urgent-2026", ⟨2026, 6, 25⟩, "monthly", 1, true)
  ]
  let etebJson := etebCases.map fun (vid, d, modeName, months, urgent) =>
    if modeName == "monthly" then
      let raw := addMonthsClamped d months
      let fin := computeHmkMonthlyDeadline d months urgent
      s!"    \{\"id\": \"{vid}\", \"mode\": \"monthly\", \"startDate\": \"{d}\", \"months\": {months}, \"urgent\": {urgent}, \"expectedRawDate\": \"{raw}\", \"expectedFinalDate\": \"{fin}\"}"
    else if modeName == "iyuk_vergi" then
      let served := eTebligatServedDate d
      let fin := computeIyukDeadline served .vergi
      s!"    \{\"id\": \"{vid}\", \"mode\": \"etebligat_iyuk\", \"arrivedDate\": \"{d}\", \"suit\": \"vergi\", \"expectedServedDate\": \"{served}\", \"expectedFinalDate\": \"{fin}\"}"
    else if modeName == "iyuk_idare" then
      let served := eTebligatServedDate d
      let fin := computeIyukDeadline served .idareDanistay
      s!"    \{\"id\": \"{vid}\", \"mode\": \"etebligat_iyuk\", \"arrivedDate\": \"{d}\", \"suit\": \"idareDanistay\", \"expectedServedDate\": \"{served}\", \"expectedFinalDate\": \"{fin}\"}"
    else
      let served := eTebligatServedDate d
      let k := match modeName with
        | "temyizBasvurusu" => HmkDeadlineKind.temyizBasvurusu
        | "cevapSuresi"     => HmkDeadlineKind.cevapSuresi
        | _                 => HmkDeadlineKind.istinafBasvurusu
      let fin := computeHmkFromETebligat d k urgent
      s!"    \{\"id\": \"{vid}\", \"mode\": \"etebligat\", \"arrivedDate\": \"{d}\", \"kind\": \"{modeName}\", \"expectedServedDate\": \"{served}\", \"expectedFinalDate\": \"{fin}\"}"

  -- 8. TMK m.495-506 miras ve saklı pay vektörleri (karma 2. zümre, tek taraf ve tüm 9 alan dahil)
  let sideStr : ParentSide → String
    | .alive           => "alive"
    | .descendantsOnly => "descendantsOnly"
    | .empty           => "empty"
  let tmkCases : List (String × Bool × String × Nat × ParentSide × ParentSide) := [
    ("tmk-es-2cocuk", true, "first", 2, .empty, .empty),
    ("tmk-es-3cocuk", true, "first", 3, .empty, .empty),
    ("tmk-essiz-2cocuk", false, "first", 2, .empty, .empty),
    ("tmk-es-annebaba-sag", true, "second", 2, .alive, .alive),
    ("tmk-es-anne-sag-baba-kardes", true, "second", 2, .alive, .descendantsOnly),
    ("tmk-es-yalniz-anne", true, "second", 1, .alive, .empty),
    ("tmk-es-kardesler", true, "second", 2, .descendantsOnly, .descendantsOnly),
    ("tmk-essiz-anne-sag-baba-kardes", false, "second", 2, .alive, .descendantsOnly),
    ("tmk-essiz-annebaba-sag", false, "second", 2, .alive, .alive),
    ("tmk-es-3zumre", true, "third", 0, .empty, .empty),
    ("tmk-yalniz-es", true, "none", 0, .empty, .empty),
    ("tmk-devlet", false, "none", 0, .empty, .empty)
  ]
  let tmkJson := tmkCases.map fun (vid, sp, zName, heads, mSide, fSide) =>
    let kin := match zName with
      | "first"  => KinGroup.firstZumre heads
      | "second" => KinGroup.secondZumre mSide fSide
      | "third"  => KinGroup.thirdZumre
      | _        => KinGroup.noKin
    let res := computeInheritance sp kin
    s!"    \{\"id\": \"{vid}\", \"hasSpouse\": {sp}, \"zumre\": \"{zName}\", \"heads\": {heads}, \"motherSide\": \"{sideStr mSide}\", \"fatherSide\": \"{sideStr fSide}\", \"expectedSpouseLegal\": \"{res.spouseLegal}\", \"expectedKinTotalLegal\": \"{res.kinGroupTotalLegal}\", \"expectedPerHeadLegal\": \"{res.perKinHeadLegal}\", \"expectedStateLegal\": \"{res.stateLegal}\", \"expectedSpouseReserved\": \"{res.spouseReserved}\", \"expectedKinTotalReserved\": \"{res.kinGroupTotalRes}\", \"expectedPerHeadReserved\": \"{res.perKinHeadReserved}\", \"expectedMotherLegal\": \"{res.motherSideLegal}\", \"expectedMotherReserved\": \"{res.motherSideReserved}\", \"expectedFatherLegal\": \"{res.fatherSideLegal}\", \"expectedFatherReserved\": \"{res.fatherSideReserved}\", \"expectedTotalReserved\": \"{res.totalReserved}\", \"expectedDisposable\": \"{res.disposablePortion}\"}"

  -- 9. TCK m.7/2 zaman bakimindan uygulama (L1.5 — geriye yurumezlik ve lehe kanun)
  let tckVerStr : Tck31Version → String
    | .v2005_original => "v2005_original"
    | .v2005_5377     => "v2005_5377"
    | .v2026_7593     => "v2026_7593"
  let tckTempCases : List (String × Nat × Nat × Bool × Bool × SimpleDate × SimpleDate) := [
    ("tck72-2005-ultra-16", 24 * 365, 16, false, false, ⟨2005, 6, 15⟩, ⟨2006, 1, 10⟩),
    ("tck72-2005-ultra-13", 20 * 365, 13, false, false, ⟨2005, 7, 7⟩, ⟨2005, 7, 8⟩),
    ("tck72-7593-kabul-rg-arasi", 24 * 365, 16, false, true, ⟨2026, 8, 10⟩, ⟨2026, 10, 1⟩),
    ("tck72-7593-rg-gunu-16", 24 * 365, 16, false, true, ⟨2026, 8, 18⟩, ⟨2026, 10, 1⟩),
    ("tck72-7593-rg-gunu-13-m62", 24 * 365, 13, true, true, ⟨2026, 8, 18⟩, ⟨2026, 11, 1⟩)
  ]
  let tckTempJson := tckTempCases.map fun (vid, baseD, age, m62, f4, offD, decD) =>
    let r := computeTck7_2Temporal baseD age false 2 false m62 f4 offD decD
    s!"    \{\"id\": \"{vid}\", \"baseDays\": {baseD}, \"age\": {age}, \"applyM62\": {m62}, \"eligibleM31F4\": {f4}, \"offenseDate\": \"{offD}\", \"decisionDate\": \"{decD}\", \"expectedOffenseVersion\": \"{tckVerStr r.offenseVersion}\", \"expectedDecisionVersion\": \"{tckVerStr r.decisionVersion}\", \"expectedAppliedVersion\": \"{tckVerStr r.appliedVersion}\", \"expectedOffenseDays\": {r.offenseFinalDays}, \"expectedDecisionDays\": {r.decisionFinalDays}, \"expectedAppliedDays\": {r.appliedFinalDays}, \"expectedHarsherBlocked\": {r.harsherBlockedByM7_2}, \"expectedRetroactiveMilder\": {r.retroactiveMilderApplied}}"

  -- 10. Takvim tarihi denetimi (imkansız ikincil mevzuat tarihleri + geçerli sınırlar)
  let calDateCases : List (String × String) := [
    ("cal-aromaterapotik-26-16-2021", "26/16/2021"),
    ("cal-tahsilat-29-02-2007", "29.02.2007"),
    ("cal-kit-ucret-31-6-2013", "31/6/2013"),
    ("cal-ozel-saglik-33-8-2010", "33/8/2010"),
    ("cal-tesk-31-11-1973", "31/11/1973"),
    ("cal-haksiz-rekabet-28-0-2011", "28/0/2011"),
    ("cal-2829-yon-01-0-1983", "01/0/1983"),
    ("cal-kvkk-2019-387-31-09-2020", "31.09.2020"),
    ("cal-rekabet-26-13-31-04-2026", "31.04.2026"),
    ("cal-rekabet-19-06-31-02-2018", "31.02.2018"),
    ("cal-rekabet-22-54-31-11-2022", "31.11.2022"),
    ("cal-rekabet-19-21-29-02-2013", "29.02.2013"),
    ("cal-valid-artik-29-02-2024", "29.02.2024"),
    ("cal-valid-haziran-30-6-2013", "30/6/2013"),
    ("cal-valid-agustos-31-8-2010", "31/8/2010")
  ]
  let calDateJson := calDateCases.map fun (vid, raw) =>
    let ok := match isValidCalendarDateString raw with
      | some b => b
      | none   => false
    s!"    \{\"id\": \"{vid}\", \"rawDate\": \"{raw}\", \"expectedValid\": {ok}}"

  -- 11. 5275 sayılı İnfaz Kanunu (m.99, m.105/A, m.106, m.107, m.108, Geçici m.6, 9/4, 10/6, 11)
  let offStr : OffenseClass → String
    | .general                       => "general"
    | .familyInjuryM86               => "familyInjuryM86"
    | .familyAggravatedInjuryM87     => "familyAggravatedInjuryM87"
    | .injuryM87_2d                  => "injuryM87_2d"
    | .tortureTorment                => "tortureTorment"
    | .homicideSimple                => "homicideSimple"
    | .homicideQualifiedDEF          => "homicideQualifiedDEF"
    | .earthquakeNegligentHomicide   => "earthquakeNegligentHomicide"
    | .earthquakeIntentionalHomicide => "earthquakeIntentionalHomicide"
    | .sexualM102_1                  => "sexualM102_1"
    | .sexualHarassmentM105          => "sexualHarassmentM105"
    | .sexualAssaultAbuseM102_2_103  => "sexualAssaultAbuseM102_2_103"
    | .sexualMinorM104_2_3           => "sexualMinorM104_2_3"
    | .privacyM132_138               => "privacyM132_138"
    | .drugTraffickingM188           => "drugTraffickingM188"
    | .stateSecretsM326_339          => "stateSecretsM326_339"
    | .stateSecurityCh456            => "stateSecurityCh456"
    | .organizedCrimeM220            => "organizedCrimeM220"
    | .terrorism3713                 => "terrorism3713"
    | .mit2937                       => "mit2937"
  let sentKindStr : SentenceKind → (String × Nat)
    | .determinate d   => ("determinate", d)
    | .convertedFine d => ("convertedFine", d)
    | .life            => ("life", 0)
    | .aggravatedLife  => ("aggravatedLife", 0)
  let recidStr : RecidivismKind → (String × Nat)
    | .none      => ("none", 0)
    | .first p   => ("first", p)
    | .second    => ("second", 0)
  let gec10Str : Gecici10Path → String
    | .none                => "none"
    | .closedToOpen true   => "closedToOpen_within3Y"
    | .closedToOpen false  => "closedToOpen_over3Y"
    | .alreadyInOpen       => "alreadyInOpen"
  let medStr : MedicalInabilityStatus → String
    | .none              => "none"
    | .hospitalBoardOnly => "hospitalBoardOnly"
    | .atkApproved       => "atkApproved"

  let infazCases : List (String × ExecutionInput) := [
    ("infaz-genel-2023-07-31-6y-none", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2023, 7, 31⟩, gecici10Path := .none }),
    ("infaz-genel-2023-07-31-6y-closed", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2023, 7, 31⟩, gecici10Path := .closedToOpen true }),
    ("infaz-genel-2023-07-31-6y-open", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2023, 7, 31⟩, gecici10Path := .alreadyInOpen }),
    ("infaz-genel-2023-08-01-6y-closed", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2023, 8, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-genel-2023-07-30-8y-closed", { sentence := .determinate (8 * 365), offense := .general, offenseDate := ⟨2023, 7, 30⟩, gecici10Path := .closedToOpen true }),
    ("infaz-genel-2023-08-01-4y", { sentence := .determinate (4 * 365), offense := .general, offenseDate := ⟨2023, 8, 1⟩ }),
    ("infaz-genel-2025-06-03-2y", { sentence := .determinate (2 * 365), offense := .general, offenseDate := ⟨2025, 6, 3⟩ }),
    ("infaz-genel-2025-06-04-2y", { sentence := .determinate (2 * 365), offense := .general, offenseDate := ⟨2025, 6, 4⟩ }),
    ("infaz-genel-2025-07-01-30g-min5", { sentence := .determinate 30, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }),
    ("infaz-gecici6-2020-03-30-6y-none", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2020, 3, 30⟩, gecici10Path := .none }),
    ("infaz-gecici6-10-14y-closed", { sentence := .determinate (14 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, gecici10Path := .closedToOpen true }),
    ("infaz-gecici10-under10y-closed", { sentence := .determinate (10 * 365 - 1), offense := .general, offenseDate := ⟨2020, 3, 15⟩, gecici10Path := .closedToOpen true }),
    ("infaz-gecici10-at10y-closed", { sentence := .determinate (10 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, gecici10Path := .closedToOpen true }),
    ("infaz-m188-pre6545", { sentence := .determinate (12 * 365), offense := .drugTraffickingM188, offenseDate := ⟨2014, 6, 27⟩ }),
    ("infaz-m188-post6545-gec10-closed", { sentence := .determinate (12 * 365), offense := .drugTraffickingM188, offenseDate := ⟨2023, 7, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-m188-post2025", { sentence := .determinate (12 * 365), offense := .drugTraffickingM188, offenseDate := ⟨2025, 7, 1⟩ }),
    ("infaz-m81-gec10-dahil-closed", { sentence := .determinate (12 * 365), offense := .homicideSimple, offenseDate := ⟨2023, 7, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-m82def-gec10-haric-closed", { sentence := .determinate (12 * 365), offense := .homicideQualifiedDEF, offenseDate := ⟨2023, 7, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-deprem-taksir-gec10-haric", { sentence := .determinate (6 * 365), offense := .earthquakeNegligentHomicide, offenseDate := ⟨2023, 7, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-deprem-kasten-2-3", { sentence := .determinate (12 * 365), offense := .earthquakeIntentionalHomicide, offenseDate := ⟨2023, 7, 1⟩, gecici10Path := .closedToOpen true }),
    ("infaz-m87-family-gecici6-haric", { sentence := .determinate (6 * 365), offense := .familyAggravatedInjuryM87, offenseDate := ⟨2020, 3, 15⟩ }),
    ("infaz-recid1-m108-2-cap", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩, recidivism := .first 30 }),
    ("infaz-recid2-7550-nocap", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩, recidivism := .second }),
    ("infaz-2022-recid2-eval-pre7550-yasak", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2022, 1, 1⟩, evaluationDate := ⟨2025, 6, 3⟩, recidivism := .second }),
    ("infaz-2022-recid2-muebbet-eval-pre7550-yasak", { sentence := .life, offense := .general, offenseDate := ⟨2022, 1, 1⟩, evaluationDate := ⟨2025, 6, 3⟩, recidivism := .second }),
    ("infaz-2022-recid2-agmuebbet-eval-pre7550-yasak", { sentence := .aggravatedLife, offense := .general, offenseDate := ⟨2022, 1, 1⟩, evaluationDate := ⟨2025, 6, 3⟩, recidivism := .second }),
    ("infaz-2014-600g-eval2014-2-3-net35", { sentence := .determinate 600, offense := .general, offenseDate := ⟨2014, 6, 27⟩, evaluationDate := ⟨2014, 6, 27⟩ }),
    ("infaz-2014-600g-eval2018-khk671-1-2", { sentence := .determinate 600, offense := .general, offenseDate := ⟨2014, 6, 27⟩, evaluationDate := ⟨2018, 6, 1⟩ }),
    ("infaz-2014-600g-org-eval2014-3-4", { sentence := .determinate 600, offense := .general, offenseDate := ⟨2014, 6, 27⟩, evaluationDate := ⟨2014, 6, 27⟩, inOrganization := true }),
    ("infaz-2015-iskence-9y-khk671-1-2", { sentence := .determinate (9 * 365), offense := .tortureTorment, offenseDate := ⟨2015, 5, 1⟩ }),
    ("infaz-2015-m87-2d-9y-khk671-1-2", { sentence := .determinate (9 * 365), offense := .injuryM87_2d, offenseDate := ⟨2015, 5, 1⟩ }),
    ("infaz-2015-aile-m86-6y-eval2018-haric", { sentence := .determinate (6 * 365), offense := .familyInjuryM86, offenseDate := ⟨2015, 5, 1⟩, evaluationDate := ⟨2018, 6, 1⟩ }),
    ("infaz-2015-cocuk-orgut-6y-khk671-1-2", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2015, 5, 1⟩, isChildAtOffense := true, inOrganization := true }),
    ("infaz-2015-yetiskin-orgut-6y-eval2018-ds730", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2015, 5, 1⟩, evaluationDate := ⟨2018, 6, 1⟩, inOrganization := true }),
    ("infaz-2014-600g-eval2026-1-2", { sentence := .determinate 600, offense := .general, offenseDate := ⟨2014, 6, 27⟩, evaluationDate := ⟨2026, 12, 10⟩ }),
    ("infaz-cocuk-tck58-5-norecid", { sentence := .determinate (12 * 365), offense := .drugTraffickingM188, offenseDate := ⟨2025, 7, 1⟩, isChildAtOffense := true, recidivism := .second }),
    ("infaz-cocuk-7593-pre", { sentence := .determinate (12 * 365), offense := .homicideSimple, offenseDate := ⟨2026, 8, 17⟩, isChildAtOffense := true, daysCapUnder15 := 2 * 365 }),
    ("infaz-cocuk-7593-post", { sentence := .determinate (12 * 365), offense := .homicideSimple, offenseDate := ⟨2026, 8, 18⟩, isChildAtOffense := true, daysCapUnder15 := 2 * 365 }),
    ("infaz-cocuk-m104-7593-dahil", { sentence := .determinate (12 * 365), offense := .sexualMinorM104_2_3, offenseDate := ⟨2026, 8, 18⟩, isChildAtOffense := true, daysCapUnder15 := 2 * 365 }),
    ("infaz-cocuk-kredi-korunumu", { sentence := .determinate (4 * 365), offense := .general, offenseDate := ⟨2024, 6, 1⟩, isChildAtOffense := true, daysCapUnder15 := 365 }),
    ("infaz-gecici6-cocuk-1-3", { sentence := .determinate (6 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, isChildAtOffense := true, daysCapUnder15 := 365, daysCap15To18 := 365 }),
    ("infaz-adli-para-cevirme-365", { sentence := .convertedFine 365, offense := .general, offenseDate := ⟨2023, 7, 1⟩ }),
    ("infaz-adli-para-cevirme-cap3y", { sentence := .convertedFine 1500, offense := .general, offenseDate := ⟨2023, 7, 1⟩ }),
    ("infaz-adli-para-cocuk-yasak", { sentence := .convertedFine 365, offense := .general, offenseDate := ⟨2023, 7, 1⟩, isChildAtOffense := true }),
    ("infaz-cocuk-magdur-pre6545-muebbet-24y", { sentence := .life, offense := .homicideSimple, offenseDate := ⟨2014, 6, 27⟩, victimIsChild := true }),
    ("infaz-cocuk-magdur-pre6545-agmuebbet-30y", { sentence := .aggravatedLife, offense := .homicideQualifiedDEF, offenseDate := ⟨2014, 6, 27⟩, victimIsChild := true }),
    ("infaz-cocuk-magdur-post6545-agmuebbet-39y", { sentence := .aggravatedLife, offense := .homicideQualifiedDEF, offenseDate := ⟨2025, 7, 1⟩, victimIsChild := true }),
    ("infaz-cocuk-magdur-post6545-muebbet-33y", { sentence := .life, offense := .homicideSimple, offenseDate := ⟨2014, 6, 28⟩, victimIsChild := true }),
    ("infaz-kadin-0-6-gecici6", { sentence := .determinate (8 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, isWomanWithChild0to6 := true }),
    ("infaz-50yas-atk-agir-hastalik-gecici6", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, convictAge := 50, medicalInability := .atkApproved }),
    ("infaz-50yas-hastane-onaysiz-2024", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2024, 1, 1⟩, convictAge := 50, medicalInability := .hospitalBoardOnly }),
    ("infaz-65yas-hastane-yalniz-idame-gecici6", { sentence := .determinate (12 * 365), offense := .general, offenseDate := ⟨2020, 3, 15⟩, convictAge := 65, medicalInability := .hospitalBoardOnly }),
    ("infaz-teror-agmuebbet-yasak", { sentence := .aggravatedLife, offense := .terrorism3713, offenseDate := ⟨2025, 7, 1⟩ }),
    ("infaz-teror-sureli-m17-2-yasak", { sentence := .determinate (10 * 365), offense := .terrorism3713, offenseDate := ⟨2025, 7, 1⟩, terrorDisqualified := true }),
    ("infaz-teror-olumden-donusen-yasak", { sentence := .life, offense := .terrorism3713, offenseDate := ⟨2025, 7, 1⟩, commutedFromDeathPenalty := true })
  ]
  let infazJson := infazCases.map fun (vid, inp) =>
    let res := computeExecution inp
    let (sk, sd) := sentKindStr inp.sentence
    let (rk, rp) := recidStr inp.recidivism
    let (effRk, _) := recidStr res.effectiveRecidivism
    s!"    \{\"id\": \"{vid}\", \"sentenceKind\": \"{sk}\", \"sentenceDays\": {sd}, \"offense\": \"{offStr inp.offense}\", \"offenseDate\": \"{inp.offenseDate}\", \"evaluationDate\": \"{inp.evaluationDate}\", \"isChildAtOffense\": {inp.isChildAtOffense}, \"inOrganization\": {inp.inOrganization}, \"recidivismKind\": \"{rk}\", \"priorSentenceDays\": {rp}, \"victimIsChild\": {inp.victimIsChild}, \"terrorDisqualified\": {inp.terrorDisqualified}, \"commutedFromDeathPenalty\": {inp.commutedFromDeathPenalty}, \"convictAge\": {inp.convictAge}, \"isWomanWithChild0to6\": {inp.isWomanWithChild0to6}, \"medicalInability\": \"{medStr inp.medicalInability}\", \"daysCapUnder15\": {inp.daysCapUnder15}, \"daysCap15To18\": {inp.daysCap15To18}, \"gecici10Path\": \"{gec10Str inp.gecici10Path}\", \"expectedBarred\": {res.conditionalReleaseBarred}, \"expectedIsConvertedFine\": {res.isConvertedFine}, \"expectedChildFineDisallowed\": {res.childConvertedFineDisallowed}, \"expectedCrCreditDays\": {res.conditionalReleaseCreditDays}, \"expectedAllInPrisonPhysicalDays\": {res.allInPrisonPhysicalDays}, \"expectedEarnedInstitutionalCreditDays\": {res.earnedInstitutionalCreditDays}, \"expectedBaseDsWindowDays\": {res.baseDsWindowDays}, \"expectedGecici10BonusDays\": {res.gecici10BonusDays}, \"expectedMinFloorDays\": {res.minInstitutionalFloorDays}, \"expectedEffectiveRecidivism\": \"{effRk}\", \"expectedAppliedDsDays\": {res.appliedDsDays}, \"expectedNetPrisonDays\": {res.netPrisonDays}, \"expectedLaw7550Floor\": {res.law7550FloorApplied}, \"expectedGecici6\": {res.gecici6Applied}, \"expectedGecici10\": {res.gecici10Applied}}"

  let ictimaCases : List (String × List AggregatedSentence) := [
    ("ictima-iki-genel-28y-tavan", [
      { sentence := .determinate (30 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .determinate (30 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ]),
    ("ictima-iki-orgut-32y-tavan", [
      { sentence := .determinate (30 * 365), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, inOrganization := true },
      { sentence := .determinate (30 * 365), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, inOrganization := true }
    ]),
    ("ictima-cocuk-orgut-28y-6008", [
      { sentence := .determinate (30 * 365), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, isChildAtOffense := true, inOrganization := true },
      { sentence := .determinate (30 * 365), offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, isChildAtOffense := true, inOrganization := true }
    ]),
    ("ictima-40y-40y-org-cevirme-1g", [
      { sentence := .determinate (40 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .determinate (40 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .convertedFine 1, offense := .organizedCrimeM220, offenseDate := ⟨2025, 7, 1⟩, inOrganization := true }
    ]),
    ("ictima-karma-m108-muebbet-unsupported", [
      { sentence := .life, offense := .general, offenseDate := ⟨2025, 7, 1⟩, recidivism := .second },
      { sentence := .determinate 365, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ]),
    ("ictima-pre6545-cocuk-magdur-muebbet-30y", [
      { sentence := .life, offense := .homicideSimple, offenseDate := ⟨2014, 6, 27⟩, victimIsChild := true },
      { sentence := .determinate 365, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ]),
    ("ictima-genel-ve-cevirme-para", [
      { sentence := .determinate (4 * 365), offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .convertedFine 365, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ]),
    ("ictima-cevirme-1500-arti-1-tekil-tavan", [
      { sentence := .convertedFine 1500, offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .convertedFine 1, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ]),
    ("ictima-iki-cevirme-para-5y-tavan", [
      { sentence := .convertedFine 1000, offense := .general, offenseDate := ⟨2025, 7, 1⟩ },
      { sentence := .convertedFine 1000, offense := .general, offenseDate := ⟨2025, 7, 1⟩ }
    ])
  ]
  let ictimaItemJson (x : AggregatedSentence) : String :=
    let (sk, sd) := sentKindStr x.sentence
    let (rk, rp) := recidStr x.recidivism
    s!"\{\"sentenceKind\": \"{sk}\", \"sentenceDays\": {sd}, \"offense\": \"{offStr x.offense}\", \"offenseDate\": \"{x.offenseDate}\", \"evaluationDate\": \"{x.evaluationDate}\", \"isChildAtOffense\": {x.isChildAtOffense}, \"inOrganization\": {x.inOrganization}, \"recidivismKind\": \"{rk}\", \"priorSentenceDays\": {rp}, \"victimIsChild\": {x.victimIsChild}, \"terrorDisqualified\": {x.terrorDisqualified}, \"commutedFromDeathPenalty\": {x.commutedFromDeathPenalty}}"
  let ictimaJson := ictimaCases.map fun (vid, items) =>
    let itemsArr := String.intercalate ", " (items.map ictimaItemJson)
    match aggregateConditionalRelease items with
    | .barred =>
      s!"    \{\"id\": \"{vid}\", \"items\": [{itemsArr}], \"expectedKind\": \"barred\", \"expectedRawCrSumDays\": 0, \"expectedCeilingDays\": 0, \"expectedEffectiveCrDays\": 0, \"expectedConvertedFineDays\": 0}"
    | .unsupportedMixedRegime =>
      s!"    \{\"id\": \"{vid}\", \"items\": [{itemsArr}], \"expectedKind\": \"unsupportedMixedRegime\", \"expectedRawCrSumDays\": 0, \"expectedCeilingDays\": 0, \"expectedEffectiveCrDays\": 0, \"expectedConvertedFineDays\": 0}"
    | .computed raw ceil eff fine =>
      s!"    \{\"id\": \"{vid}\", \"items\": [{itemsArr}], \"expectedKind\": \"computed\", \"expectedRawCrSumDays\": {raw}, \"expectedCeilingDays\": {ceil}, \"expectedEffectiveCrDays\": {eff}, \"expectedConvertedFineDays\": {fine}}"

  -- 12. 5510 Emeklilik ve EYT Matrisi (m.28, m.38/2, m.41, m.53/6, Geçici m.2, 6, 9, 95, 506 G.81, 1479 G.10, 2829 m.8)
  let e5510GenderStr : TrLaw.Codes.Emeklilik5510.Gender → String
    | .female => "female"
    | .male   => "male"
  let e5510StatusStr : TrLaw.Codes.Emeklilik5510.InsuranceStatus → String
    | .s4a => "s4a"
    | .s4b => "s4b"
    | .s4c => "s4c"
  let e5510PathStr : TrLaw.Codes.Emeklilik5510.RetirementPath → String
    | .full             => "full"
    | .partialAge       => "partialAge"
    | .disability50to59 => "disability50to59"
    | .disability40to49 => "disability40to49"
  let e5510CohortStr : TrLaw.Codes.Emeklilik5510.EntryCohort → String
    | .pre1999Sep8        => "pre1999Sep8"
    | .mid1999To2008Apr30 => "mid1999To2008Apr30"
    | .post2008May1       => "post2008May1"
  let e5510RuleStr : TrLaw.Codes.Emeklilik5510.StatusRuleKind → String
    | .law2829Last7Years    => "law2829Last7Years"
    | .law5510TotalMajority => "law5510TotalMajority"
  let e5510OutcomeStr : TrLaw.Codes.Emeklilik5510.RetirementOutcomeKind → String
    | .computed                 => "computed"
    | .needs2002ServiceData     => "needs2002ServiceData"
    | .needs1999ServiceData     => "needs1999ServiceData"
    | .needsTaxDeductionRight   => "needsTaxDeductionRight"
    | .needsLast7YearsData      => "needsLast7YearsData"
    | .requires4cAtClaim        => "requires4cAtClaim"
    | .claimBeforeCommencement  => "claimBeforeCommencement"
    | .contradictoryFulfillment => "contradictoryFulfillment"
  let optNatJson : Option Nat → String
    | none   => "null"
    | some n => toString n
  let optDateJson : Option SimpleDate → String
    | none   => "null"
    | some d => s!"\"{d}\""

  let emeklilikCases : List (String × TrLaw.Codes.Emeklilik5510.RetirementInput) := [
    ("emk-eyt-1999-09-08-erkek", { gender := .male, birthDate := ⟨1981, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩, last7y4a := 2520, total4a := 6000, lastStatus := .s4a }),
    ("emk-eyt-1999-09-09-erkek", { gender := .male, birthDate := ⟨1981, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 9⟩, last7y4a := 2520, total4a := 6000, lastStatus := .s4a }),
    ("emk-2829-1260-4a-guvenli", { gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩, last7y4a := 1260, last7y4b := 1260, total4a := 4740, total4b := 1260, lastStatus := .s4a }),
    ("emk-2829-1261-4b-tuzagi", { gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩, last7y4a := 1259, last7y4b := 1261, total4a := 4739, total4b := 1261, lastStatus := .s4b }),
    ("emk-2829-3lu-esitlik-4b", { gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩, last7y4a := 1200, last7y4b := 1200, last7y4c := 120, total4a := 3500, total4b := 3500, total4c := 120, lastStatus := .s4c, secondLastStatus := .s4b }),
    ("emk-506-81a-1980-kadin", { gender := .female, birthDate := ⟨1962, 5, 1⟩, firstInsuranceDate := ⟨1980, 5, 1⟩, last7y4a := 2520, total4a := 5100, lastStatus := .s4a }),
    ("emk-506-81a-kismi-3600-50yas", { gender := .female, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1980, 1, 1⟩, path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2010, 1, 1⟩, claimDate := ⟨2010, 1, 2⟩ }),
    ("emk-506-81a-celiskili-tarih", { gender := .female, birthDate := ⟨1960, 1, 1⟩, firstInsuranceDate := ⟨1980, 1, 1⟩, path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2022, 3, 3⟩, claimDate := ⟨2022, 3, 2⟩ }),
    ("emk-506-81b-1998-11-23-vs-24", { gender := .male, birthDate := ⟨1978, 1, 1⟩, firstInsuranceDate := ⟨1998, 11, 23⟩, last7y4a := 2520, total4a := 5900, lastStatus := .s4a }),
    ("emk-eyt-oncesi-talep-2023-03-02", { gender := .male, birthDate := ⟨1981, 1, 1⟩, firstInsuranceDate := ⟨1999, 9, 8⟩, last7y4a := 2520, total4a := 6000, lastStatus := .s4a, premiumFulfillmentDate := ⟨2023, 3, 2⟩, claimDate := ⟨2023, 3, 2⟩ }),
    ("emk-eyt-oncesi-4b-hizmet-var", { gender := .female, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨1984, 1, 1⟩, last7y4b := 2520, total4b := 7200, lastStatus := .s4b, premiumFulfillmentDate := ⟨2023, 3, 2⟩, claimDate := ⟨2023, 3, 2⟩, serviceDaysAt2002Ref := some 6510, serviceDaysAt1999Ref := some 5670 }),
    ("emk-eyt-oncesi-4b-3yil-alti-58yas", { gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨1998, 1, 1⟩, last7y4b := 2520, total4b := 7200, lastStatus := .s4b, premiumFulfillmentDate := ⟨2022, 3, 2⟩, claimDate := ⟨2022, 3, 2⟩, serviceDaysAt2002Ref := some 1000 }),
    ("emk-eyt-oncesi-5434-1999-38yas", { gender := .female, birthDate := ⟨1962, 1, 1⟩, firstInsuranceDate := ⟨1980, 1, 1⟩, firstEntryStatus := .s4c, last7y4c := 2520, total4c := 7200, lastStatus := .s4c, premiumFulfillmentDate := ⟨2001, 1, 1⟩, claimDate := ⟨2001, 1, 2⟩, serviceDaysAt2002Ref := some 7200, serviceDaysAt1999Ref := some 6600 }),
    ("emk-eyt-oncesi-5434-1999-eksik", { gender := .female, birthDate := ⟨1962, 1, 1⟩, firstInsuranceDate := ⟨1980, 1, 1⟩, firstEntryStatus := .s4c, last7y4c := 2520, total4c := 7200, lastStatus := .s4c, premiumFulfillmentDate := ⟨2001, 1, 1⟩, claimDate := ⟨2001, 1, 2⟩, serviceDaysAt2002Ref := some 7200 }),
    ("emk-eyt-oncesi-4b-hizmet-yok", { gender := .female, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨1984, 1, 1⟩, last7y4b := 2520, total4b := 7200, lastStatus := .s4b, premiumFulfillmentDate := ⟨2023, 3, 2⟩, claimDate := ⟨2023, 3, 2⟩ }),
    ("emk-eyt-3600-kismi-haric", { gender := .female, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1995, 1, 1⟩, path := .partialAge, last7y4a := 2520, total4a := 3600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2020, 1, 1⟩ }),
    ("emk-1479-g10-3-oct1999-52yas", { gender := .female, birthDate := ⟨1952, 1, 1⟩, firstInsuranceDate := ⟨1989, 1, 1⟩, path := .partialAge, last7y4b := 2520, total4b := 5400, lastStatus := .s4b, premiumFulfillmentDate := ⟨2004, 6, 1⟩, claimDate := ⟨2004, 6, 2⟩ }),
    ("emk-askerlik-sgk-180g-eyt", { gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨2000, 3, 8⟩, preStartBorrowDays := 180, last7y4a := 2520, total4a := 6000, lastStatus := .s4a }),
    ("emk-askerlik-sgk-150g-ay-farki", { gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨2000, 1, 2⟩, preStartBorrowDays := 150, last7y4a := 2520, total4a := 6000, lastStatus := .s4a }),
    ("emk-gecici7-7-4c-borclanma-engeli", { gender := .male, birthDate := ⟨1985, 1, 1⟩, firstInsuranceDate := ⟨2008, 10, 15⟩, firstEntryStatus := .s4c, paidOn15th := true, preStartBorrowDays := 360, last7y4a := 2520, total4c := 9000, lastStatus := .s4c }),
    ("emk-5434-2001-borclanma-eyt-yok", { gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨2001, 1, 22⟩, firstEntryStatus := .s4c, preStartBorrowDays := 540, last7y4c := 2520, total4c := 9000, lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 12, 10⟩, claimDate := ⟨2026, 12, 10⟩ }),
    ("emk-5434-2008-10-14-borclanma-geri-cekmez", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2008, 10, 14⟩, firstEntryStatus := .s4c, paidOn15th := true, preStartBorrowDays := 360, last7y4c := 2520, total4c := 9000, lastStatus := .s4c, premiumFulfillmentDate := ⟨2035, 1, 1⟩, claimDate := ⟨2045, 1, 1⟩ }),
    ("emk-5434-2008-06-01-kismi-63yas", { gender := .male, birthDate := ⟨1975, 1, 1⟩, firstInsuranceDate := ⟨2008, 6, 1⟩, firstEntryStatus := .s4c, path := .partialAge, last7y4c := 2520, total4c := 5400, lastStatus := .s4c, premiumFulfillmentDate := ⟨2025, 1, 1⟩, claimDate := ⟨2036, 1, 1⟩ }),
    ("emk-5434-2008-06-01-tam-2037-61yas", { gender := .male, birthDate := ⟨1977, 1, 1⟩, firstInsuranceDate := ⟨2008, 6, 1⟩, firstEntryStatus := .s4c, path := .full, last7y4c := 2520, total4c := 9000, lastStatus := .s4c, premiumFulfillmentDate := ⟨2037, 1, 1⟩, claimDate := ⟨2037, 1, 1⟩ }),
    ("emk-18yas-oncesi-post1981", { gender := .female, birthDate := ⟨1985, 6, 1⟩, firstInsuranceDate := ⟨1999, 9, 1⟩, last7y4a := 2520, total4a := 6000, lastStatus := .s4a, premiumFulfillmentDate := ⟨2023, 5, 1⟩, claimDate := ⟨2023, 5, 1⟩ }),
    ("emk-18yas-4a-kazai-rust-etkisiz", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨1997, 1, 1⟩, firstEntryStatus := .s4a, emancipatedMinorStart := true, last7y4a := 2520, total4a := 6000, lastStatus := .s4a }),
    ("emk-2008-04-30-cakisma", { gender := .male, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨2008, 4, 30⟩, path := .partialAge, last7y4a := 2520, total4a := 4600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2033, 6, 1⟩, claimDate := ⟨2034, 1, 1⟩ }),
    ("emk-2008-05-01-kismi-4600", { gender := .male, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨2008, 5, 1⟩, path := .partialAge, last7y4a := 2520, total4a := 4600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2033, 6, 1⟩, claimDate := ⟨2034, 1, 1⟩ }),
    ("emk-celiskili-prim-tamamlama", { gender := .male, birthDate := ⟨1965, 1, 1⟩, firstInsuranceDate := ⟨2008, 5, 1⟩, path := .partialAge, last7y4a := 2520, total4a := 4600, lastStatus := .s4a, premiumFulfillmentDate := ⟨2033, 6, 1⟩, claimDate := ⟨2026, 12, 10⟩ }),
    ("emk-gecici9-4b-kadin-kismi", { gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨2002, 1, 1⟩, path := .partialAge, last7y4b := 2520, total4b := 5400, lastStatus := .s4b }),
    ("emk-gecici9-4c-kadin-kismi", { gender := .female, birthDate := ⟨1966, 1, 1⟩, firstInsuranceDate := ⟨2002, 1, 1⟩, path := .partialAge, last7y4c := 2520, total4c := 5400, lastStatus := .s4c }),
    ("emk-m28-2035-vs-2036-sinir", { gender := .male, birthDate := ⟨1988, 1, 1⟩, firstInsuranceDate := ⟨2008, 5, 1⟩, total4a := 7200, lastStatus := .s4a, premiumFulfillmentDate := ⟨2036, 1, 1⟩, claimDate := ⟨2049, 1, 1⟩ }),
    ("emk-m53-6-post2008oct1-cogunluk", { gender := .female, birthDate := ⟨1985, 1, 1⟩, firstInsuranceDate := ⟨2009, 1, 1⟩, last7y4b := 2000, last7y4a := 520, total4a := 5000, total4b := 2200, lastStatus := .s4b, premiumFulfillmentDate := ⟨2035, 1, 1⟩, claimDate := ⟨2045, 1, 1⟩ }),
    ("emk-m28-8-agir-engelli-sgk360", { gender := .female, birthDate := ⟨1968, 1, 1⟩, firstInsuranceDate := ⟨2001, 1, 1⟩, last7y4a := 2520, total4a := 6640, lastStatus := .s4a, hasSeverelyDisabledChild := true, post2008CareDays := 1440, premiumFulfillmentDate := ⟨2025, 1, 1⟩, claimDate := ⟨2025, 1, 1⟩ }),
    ("emk-m28-5-engel-4a-pre7538", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, hasTaxDeductionRight := true, path := .disability40to49, last7y4a := 2520, total4a := 4100, lastStatus := .s4a, premiumFulfillmentDate := ⟨2025, 1, 14⟩, claimDate := ⟨2025, 1, 14⟩ }),
    ("emk-m28-5-engel-4a-pre7538-aug6", { gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1994, 8, 6⟩, hasTaxDeductionRight := true, path := .disability40to49, last7y4a := 2520, total4a := 3760, lastStatus := .s4a, premiumFulfillmentDate := ⟨2025, 1, 14⟩, claimDate := ⟨2025, 1, 14⟩ }),
    ("emk-m28-5-engel-4a-pre7538-vergi-yok", { gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1994, 8, 6⟩, hasTaxDeductionRight := false, path := .disability40to49, last7y4a := 2520, total4a := 3760, lastStatus := .s4a, premiumFulfillmentDate := ⟨2025, 1, 14⟩, claimDate := ⟨2025, 1, 14⟩ }),
    ("emk-m28-5-engel-celiski-oncelik", { gender := .male, birthDate := ⟨1976, 1, 1⟩, firstInsuranceDate := ⟨1994, 8, 6⟩, hasTaxDeductionRight := false, path := .disability40to49, last7y4a := 2520, total4a := 3760, lastStatus := .s4a, premiumFulfillmentDate := ⟨2025, 1, 15⟩, claimDate := ⟨2025, 1, 14⟩ }),
    ("emk-m28-5-engel-4a-post7538", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, path := .disability40to49, last7y4a := 2520, total4a := 4100, lastStatus := .s4a, premiumFulfillmentDate := ⟨2025, 1, 15⟩, claimDate := ⟨2025, 1, 15⟩ }),
    ("emk-gecici4-6-eski-4c-engel-40-49", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, firstEntryStatus := .s4c, path := .disability40to49, last7y4c := 2520, total4c := 4680, lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩ }),
    ("emk-gecici4-6-eski-4c-gorev-oncesi-5400", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, firstEntryStatus := .s4c, disabilityBeforeWork := true, path := .disability40to49, last7y4c := 2520, total4c := 5400, lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩ }),
    ("emk-gecici4-6-talep-4a-statu-sarti", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, firstEntryStatus := .s4c, disabilityBeforeWork := true, path := .disability40to49, last7y4c := 2160, last7y4a := 360, total4c := 5040, total4a := 360, lastStatus := .s4a, premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩ }),
    ("emk-4a-ilk-sonra-4c-4680-gun", { gender := .male, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, firstEntryStatus := .s4a, hasPre2008Law5434Status := false, path := .disability40to49, last7y4c := 2520, total4a := 360, total4c := 4320, lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 1, 1⟩, claimDate := ⟨2026, 1, 1⟩ }),
    ("emk-gecici4-6-eski-4c-engel-50-59", { gender := .female, birthDate := ⟨1980, 1, 1⟩, firstInsuranceDate := ⟨2004, 1, 1⟩, firstEntryStatus := .s4c, path := .disability50to59, last7y4c := 2520, total4c := 5760, lastStatus := .s4c, premiumFulfillmentDate := ⟨2026, 1, 14⟩, claimDate := ⟨2026, 1, 14⟩ }),
    ("emk-m28-5-engel-50-59-2010", { gender := .male, birthDate := ⟨1985, 1, 1⟩, firstInsuranceDate := ⟨2010, 1, 1⟩, path := .disability50to59, total4a := 3950, lastStatus := .s4a })
  ]
  let emeklilikJson := emeklilikCases.map fun (vid, inp) =>
    let r := TrLaw.Codes.Emeklilik5510.computeRetirement inp
    s!"    \{\"id\": \"{vid}\", \"gender\": \"{e5510GenderStr inp.gender}\", \"birthDate\": \"{inp.birthDate}\", \"firstInsuranceDate\": \"{inp.firstInsuranceDate}\", \"firstEntryStatus\": \"{e5510StatusStr inp.firstEntryStatus}\", \"paidOn15th\": {inp.paidOn15th}, \"emancipatedMinorStart\": {inp.emancipatedMinorStart}, \"hasPre2008Law5434Status\": {inp.hasPre2008Law5434Status}, \"disabilityBeforeWork\": {inp.disabilityBeforeWork}, \"hasTaxDeductionRight\": {inp.hasTaxDeductionRight}, \"preStartBorrowDays\": {inp.preStartBorrowDays}, \"path\": \"{e5510PathStr inp.path}\", \"last7y4a\": {inp.last7y4a}, \"last7y4b\": {inp.last7y4b}, \"last7y4c\": {inp.last7y4c}, \"total4a\": {inp.total4a}, \"total4b\": {inp.total4b}, \"total4c\": {inp.total4c}, \"lastStatus\": \"{e5510StatusStr inp.lastStatus}\", \"secondLastStatus\": \"{e5510StatusStr inp.secondLastStatus}\", \"premiumFulfillmentDate\": \"{inp.premiumFulfillmentDate}\", \"claimDate\": \"{inp.claimDate}\", \"serviceDaysAt2002Ref\": {optNatJson inp.serviceDaysAt2002Ref}, \"serviceDaysAt1999Ref\": {optNatJson inp.serviceDaysAt1999Ref}, \"hasSeverelyDisabledChild\": {inp.hasSeverelyDisabledChild}, \"post2008CareDays\": {inp.post2008CareDays}, \"expectedOutcomeKind\": \"{e5510OutcomeStr r.outcomeKind}\", \"expectedEffectiveStart\": \"{r.effectiveStartDate}\", \"expectedPeriodStart\": \"{r.insurancePeriodStartDate}\", \"expectedCohort\": \"{e5510CohortStr r.cohort}\", \"expectedStatusRule\": \"{e5510RuleStr r.statusRule}\", \"expectedStatus\": \"{e5510StatusStr r.determinedStatus}\", \"expectedEytApplies\": {r.eytApplies}, \"expectedApril30Overlap\": {r.april30TextOverlapFlag}, \"expectedGecici7_7Blocked\": {r.gecici7_7BlockedBorrow}, \"expectedLaw5434BorrowNoBackshift\": {r.law5434BorrowNoBackshift}, \"expectedPre7538Applied\": {r.pre7538TaxRegimeApplied}, \"expectedRequiredPremium\": {r.requiredPremiumDays}, \"expectedRequiredYears\": {r.requiredInsuranceYears}, \"expectedStatutoryAge\": {optNatJson r.statutoryAgeYears}, \"expectedCareBonusDays\": {r.careChildBonusDays}, \"expectedEffectiveTotalDays\": {r.effectiveTotalPremiumDays}, \"expectedEligibleNow\": {r.eligibleNow}, \"expectedEarliestAgeDate\": {optDateJson r.earliestAgeDate}, \"expectedEarliestPeriodDate\": {optDateJson r.earliestPeriodDate}, \"expectedEmancipationReading\": {r.emancipationExceptionReadingApplied}, \"expectedEytBoundaryDay\": {r.eytBoundaryDayFlag}, \"expectedPartialAlternativeAge\": {optNatJson r.partialAgeAlternativeReadingYears}, \"expectedGecici4StatusReading\": {r.gecici4StatusReadingFlag}, \"expectedFullAgeLastRowReading\": {r.fullAgeLastRowReadingFlag}}"

  -- 13. 4721 TMK Kök Bazlı Miras, Red, Halefiyet ve Tenkis (m.495-579, 611-613)
  let heirStStr : TrLaw.Codes.MirasTenkis4721.HeirStatus → String
    | .alive            => "alive"
    | .predeceased      => "predeceased"
    | .renounced        => "renounced"
    | .disinherited     => "disinherited"
    | .unworthy         => "unworthy"
    | .waivedForValue   => "waivedForValue"
    | .waivedGratuitous => "waivedGratuitous"
  let spStStr : TrLaw.Codes.MirasTenkis4721.SpouseStatus → String
    | .none         => "none"
    | .alive        => "alive"
    | .renounced    => "renounced"
    | .disinherited => "disinherited"
    | .unworthy     => "unworthy"
    | .waived       => "waived"
  let gpJson : TrLaw.Codes.MirasTenkis4721.GrandparentRoot → String
    | .alive           => "{\"kind\": \"alive\", \"count\": 1, \"cousinsCount\": 0}"
    | .childrenAlive n => s!"\{\"kind\": \"childrenAlive\", \"count\": {n}, \"cousinsCount\": 0}"
    | .cousinsOnly n   => s!"\{\"kind\": \"cousinsOnly\", \"count\": {n}, \"cousinsCount\": 0}"
    | .renounced ch cz => s!"\{\"kind\": \"renounced\", \"count\": {ch}, \"cousinsCount\": {cz}}"
    | .empty           => "{\"kind\": \"empty\", \"count\": 0, \"cousinsCount\": 0}"
  let dispKindStr : TrLaw.Codes.MirasTenkis4721.DispositionKind → String
    | .willPrivate => "willPrivate"
    | .giftPrivate => "giftPrivate"
    | .willPublic  => "willPublic"
    | .giftPublic  => "giftPublic"
  let succKindStr : TrLaw.Codes.MirasTenkis4721.SuccessionOutcomeKind → String
    | .normalFirstZumre          => "normalFirstZumre"
    | .normalSecondZumre         => "normalSecondZumre"
    | .normalThirdZumre          => "normalThirdZumre"
    | .spouseOnly                => "spouseOnly"
    | .spouseTakesAllM613        => "spouseTakesAllM613"
    | .insolvencyLiquidationM612 => "insolvencyLiquidationM612"
    | .stateM501                 => "stateM501"
    | .deathDateNotCovered       => "deathDateNotCovered"
  let heirRefJson : Option TrLaw.Codes.MirasTenkis4721.HeirRef → String
    | none            => "null"
    | some .spouse    => "\"spouse\""
    | some (.child i) => s!"\"child:{i}\""
    | some .mother    => "\"mother\""
    | some .father    => "\"father\""
  let childJson (c : TrLaw.Codes.MirasTenkis4721.ChildRoot) : String :=
    s!"\{\"status\": \"{heirStStr c.status}\", \"isAdopted\": {c.isAdopted}, \"activeDescendantCount\": {c.activeDescendantCount}, \"allDescendantsRenounced\": {c.allDescendantsRenounced}, \"contractPreservesDescendants\": {c.contractPreservesDescendants}}"
  let parentJson (p : TrLaw.Codes.MirasTenkis4721.ParentRoot) : String :=
    s!"\{\"status\": \"{heirStStr p.status}\", \"activeSiblingCount\": {p.activeSiblingCount}, \"allSiblingsRenounced\": {p.allSiblingsRenounced}, \"contractPreservesDescendants\": {p.contractPreservesDescendants}, \"siblingBranchesThroughNephews\": {p.siblingBranchesThroughNephews}}"
  let dispJson (d : TrLaw.Codes.MirasTenkis4721.DispositionItem) : String :=
    s!"\{\"id\": {d.id}, \"kind\": \"{dispKindStr d.kind}\", \"amount\": {d.amount}, \"dateKey\": {d.dateKey}, \"beneficiary\": {heirRefJson d.beneficiary}}"
  let entryJson (e : TrLaw.Codes.MirasTenkis4721.AbatementEntry) : String :=
    s!"\{\"id\": {e.id}, \"kind\": \"{dispKindStr e.kind}\", \"original\": {e.original}, \"dateKey\": {e.dateKey}, \"abatedM519\": {e.abatedM519}, \"abatedM560\": {e.abatedM560}, \"abated\": {e.abated}, \"remaining\": {e.remaining}}"

  let mirasTenkisCases : List (String × TrLaw.Codes.MirasTenkis4721.TenkisInput) := [
    ("mt-m613-altsoy-tam-red-torunlu", {
      tree := { spouse := .alive, firstZumre := [{ status := .renounced, activeDescendantCount := 1 }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m613-once-olen-ve-reddeden", {
      tree := { spouse := .alive, firstZumre := [{ status := .predeceased }, { status := .renounced }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m613-ivazli-feragat-ve-reddeden", {
      tree := { spouse := .alive, firstZumre := [{ status := .waivedForValue }, { status := .renounced }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m528-ivazli-feragat-2zumre", {
      tree := { spouse := .alive, firstZumre := [{ status := .waivedForValue, activeDescendantCount := 2 }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m528-ivazli-feragat-sozlesme-sakli", {
      tree := { spouse := .none, firstZumre := [{ status := .waivedForValue, activeDescendantCount := 1, contractPreservesDescendants := true }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m528-ivazsiz-feragat-altsoy", {
      tree := { spouse := .alive, firstZumre := [{ status := .waivedGratuitous, activeDescendantCount := 2 }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m511-iskat-ve-evlatlik", {
      tree := { spouse := .alive, firstZumre := [{ status := .disinherited, activeDescendantCount := 2 }, { status := .alive, isAdopted := true }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m579-yoksunluk-halefiyet", {
      tree := { spouse := .none, firstZumre := [{ status := .unworthy, activeDescendantCount := 1 }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 1000000, debtsAndExpenses := 200000
    }),
    ("mt-m612-es-ve-cocuk-red-torunlu", {
      tree := { spouse := .renounced, firstZumre := [{ status := .renounced, activeDescendantCount := 1 }], secondMother := { status := .alive } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 400000, debtsAndExpenses := 100000
    }),
    ("mt-m612-2zumre-ebeveyn-red-kardesli", {
      tree := { spouse := .none, secondMother := { status := .renounced, activeSiblingCount := 1 }, secondFather := { status := .renounced, activeSiblingCount := 1 } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 400000, debtsAndExpenses := 100000
    }),
    ("mt-m612-3zumre-buyukanne-red", {
      tree := { spouse := .none, thirdMatGrandmother := .renounced },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 400000, debtsAndExpenses := 0
    }),
    ("mt-m499-3-es-ve-yalniz-kuzen", {
      tree := { spouse := .alive, thirdMatGrandmother := .cousinsOnly 3 },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m497-essiz-yalniz-kuzen", {
      tree := { spouse := .none, thirdMatGrandmother := .cousinsOnly 2, thirdPatGrandfather := .alive },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m499-3-es-ve-amca", {
      tree := { spouse := .alive, thirdPatGrandmother := .childrenAlive 1 },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 1600000, debtsAndExpenses := 0
    }),
    ("mt-m570-dort-kademe-tenkis", {
      tree := { spouse := .alive, firstZumre := [{ status := .alive }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 500000, debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .willPrivate, amount := 100000, dateKey := 0 },
        { id := 2, kind := .willPrivate, amount := 100000, dateKey := 0 },
        { id := 3, kind := .giftPrivate, amount := 100000, dateKey := 20240110 },
        { id := 4, kind := .giftPrivate, amount := 150000, dateKey := 20250615 },
        { id := 5, kind := .willPublic,  amount := 100000, dateKey := 0 },
        { id := 6, kind := .giftPublic,  amount := 50000,  dateKey := 20250801 }
      ]
    }),
    ("mt-m570-kamu-kademesine-gecis", {
      tree := { spouse := .alive, firstZumre := [{ status := .alive }, { status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 500000, debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .willPrivate, amount := 200000, dateKey := 0 },
        { id := 2, kind := .giftPrivate, amount := 250000, dateKey := 20250615 },
        { id := 3, kind := .willPublic,  amount := 280000, dateKey := 0 },
        { id := 4, kind := .giftPublic,  amount := 50000,  dateKey := 20250801 }
      ]
    }),
    ("mt-m505-sakli-pay-yok-vasiyet-fazlasi", {
      tree := { spouse := .none, secondMother := { status := .predeceased, activeSiblingCount := 1 } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 150, dateKey := 0 }]
    }),
    ("mt-m507-borc-fazlasi-bagis-mahsubu", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100, debtsAndExpenses := 150,
      dispositions := [{ id := 1, kind := .giftPrivate, amount := 100, dateKey := 20260101 }]
    }),
    ("mt-m563-buyuk-tutar-bigint-kesinlik", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 200000002, debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .willPrivate, amount := 100000000, dateKey := 0 },
        { id := 2, kind := .willPrivate, amount := 100000001, dateKey := 0 }
      ]
    }),
    ("mt-m570-ayni-tarih-orantili", {
      tree := { spouse := .alive, secondMother := { status := .alive }, secondFather := { status := .predeceased, activeSiblingCount := 2 } },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 900000, debtsAndExpenses := 100000,
      dispositions := [
        { id := 1, kind := .giftPrivate, amount := 300000, dateKey := 20250501 },
        { id := 2, kind := .giftPrivate, amount := 500000, dateKey := 20250501 }
      ]
    }),
    ("mt-m612-es-red-ve-kuzenler", {
      tree := { spouse := .renounced, thirdMatGrandmother := .cousinsOnly 2 },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 400000, debtsAndExpenses := 0
    }),
    ("mt-m611-3zumre-kismi-red-dayi", {
      tree := { spouse := .none, thirdMatGrandmother := .renounced 1 0, thirdPatGrandmother := .alive },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m611-3zumre-kismi-red-kuzen", {
      tree := { spouse := .none, thirdMatGrandmother := .renounced 0 1, thirdPatGrandmother := .alive },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-m519-vs-m560-saf-sakli-pay-acigi", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .willPrivate, amount := 200, dateKey := 0 }]
    }),
    ("mt-m519-vs-m560-vasiyet-bagis-ayrimi", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 100, debtsAndExpenses := 0,
      dispositions := [
        { id := 1, kind := .giftPrivate, amount := 400, dateKey := 20250601 },
        { id := 2, kind := .willPublic,  amount := 300, dateKey := 0 }
      ]
    }),
    ("mt-m528-3-ebeveyn-sozlesme-sakli", {
      tree := {
        spouse := .none,
        secondMother := { status := .waivedForValue, activeSiblingCount := 1, contractPreservesDescendants := true },
        secondFather := { status := .waivedForValue, activeSiblingCount := 1, contractPreservesDescendants := true }
      },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 800000, debtsAndExpenses := 0
    }),
    ("mt-max-safe-integer-bigint-overflow", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 9007199254740991, debtsAndExpenses := 9007199254740991,
      dispositions := [{ id := 1, kind := .giftPrivate, amount := 4, dateKey := 20260101 }]
    }),
    ("mt-max-safe-integer-base-9007199254740995", {
      tree := { spouse := .none, firstZumre := [{ status := .alive }] },
      deathDate := ⟨2024, 1, 1⟩,
      grossAssets := 9007199254740991, debtsAndExpenses := 0,
      dispositions := [{ id := 1, kind := .giftPrivate, amount := 4, dateKey := 20260101 }]
    })
  ]
  let mirasTenkisJson := mirasTenkisCases.map fun (vid, inp) =>
    let r := TrLaw.Codes.MirasTenkis4721.computeTenkis inp
    let chArr := String.intercalate ", " (inp.tree.firstZumre.map childJson)
    let dpArr := String.intercalate ", " (inp.dispositions.map dispJson)
    let enArr := String.intercalate ", " (r.entries.map entryJson)
    s!"    \{\"id\": \"{vid}\", \"spouse\": \"{spStStr inp.tree.spouse}\", \"firstZumre\": [{chArr}], \"secondMother\": {parentJson inp.tree.secondMother}, \"secondFather\": {parentJson inp.tree.secondFather}, \"thirdMatGm\": {gpJson inp.tree.thirdMatGrandmother}, \"thirdMatGf\": {gpJson inp.tree.thirdMatGrandfather}, \"thirdPatGm\": {gpJson inp.tree.thirdPatGrandmother}, \"thirdPatGf\": {gpJson inp.tree.thirdPatGrandfather}, \"deathDate\": \"{inp.deathDate}\", \"grossAssets\": {inp.grossAssets}, \"debtsAndExpenses\": {inp.debtsAndExpenses}, \"dispositions\": [{dpArr}], \"expectedOutcome\": \"{succKindStr r.shares.outcomeKind}\", \"expectedSpouseLegal\": \"{r.shares.spouseLegal}\", \"expectedSpouseReserved\": \"{r.shares.spouseReserved}\", \"expectedFirstLegal\": \"{r.shares.firstZumreTotalLegal}\", \"expectedFirstReserved\": \"{r.shares.firstZumreTotalRes}\", \"expectedMotherLegal\": \"{r.shares.secondMotherLegal}\", \"expectedMotherReserved\": \"{r.shares.secondMotherReserved}\", \"expectedFatherLegal\": \"{r.shares.secondFatherLegal}\", \"expectedFatherReserved\": \"{r.shares.secondFatherReserved}\", \"expectedThirdLegal\": \"{r.shares.thirdTotalLegal}\", \"expectedThirdMatGm\": \"{r.shares.thirdMatGmLegal}\", \"expectedThirdMatGf\": \"{r.shares.thirdMatGfLegal}\", \"expectedThirdPatGm\": \"{r.shares.thirdPatGmLegal}\", \"expectedThirdPatGf\": \"{r.shares.thirdPatGfLegal}\", \"expectedStateLegal\": \"{r.shares.stateLegal}\", \"expectedTotalReserved\": \"{r.shares.totalReserved}\", \"expectedDisposable\": \"{r.shares.disposablePortion}\", \"expectedBaseEstateStr\": \"{r.calculationBaseEstate}\", \"expectedReservedAmtStr\": \"{r.totalReservedAmount}\", \"expectedDisposableAmtStr\": \"{r.disposableAmount}\", \"expectedUnfundedWillExcess\": {r.unfundedWillExcess}, \"expectedPureReservedDeficit\": {r.pureReservedDeficit}, \"expectedDeficit\": {r.violationDeficit}, \"expectedTotalAbatedM519\": {r.totalAbatedM519}, \"expectedTotalAbated\": {r.totalAbated}, \"expectedTotalReduction\": {r.totalReduction}, \"expectedAbatedPrivWills\": {r.abatedFromPrivateWills}, \"expectedAbatedPrivGifts\": {r.abatedFromPrivateGifts}, \"expectedAbatedPubWills\": {r.abatedFromPublicWills}, \"expectedAbatedPubGifts\": {r.abatedFromPublicGifts}, \"expectedAbatablePrivWillsStr\": \"{r.abatablePrivateWills}\", \"expectedTenkisApplicable\": {r.tenkisApplicable}, \"expectedEntries\": [{enArr}]}"

  let dutyStr : TrLaw.Codes.IsKanunuM31Istisna.DutyKind → String
    | .maneuverOrStatutory => "maneuverOrStatutory"
    | .compulsoryMilitary  => "compulsoryMilitary"
  let wageStr : TrLaw.Codes.IsKanunuM31Istisna.WaitingWageStatus → String
    | .notApplicable        => "notApplicable"
    | .unpaid               => "unpaid"
    | .governedBySpecialLaw => "governedBySpecialLaw"
  let regimeStr : TrLaw.Codes.IsKanunuM31Istisna.TerminationRegime → String
    | .excludedCompulsoryMilitary => "excludedCompulsoryMilitary"
    | .excludedTenureUnderOneYear => "excludedTenureUnderOneYear"
    | .excludedFixedTermExpired   => "excludedFixedTermExpired"
    | .deemedEmployerTermination  => "deemedEmployerTermination"
  let appStr : TrLaw.Codes.IsKanunuM31Istisna.RehireApplicationState → String
    | .notApplied             => "notApplied"
    | .appliedLate            => "appliedLate"
    | .appliedWithinTwoMonths => "appliedWithinTwoMonths"
  let vacStr : TrLaw.Codes.IsKanunuM31Istisna.VacancyAndEmployerAction → String
    | .noVacancyYet               => "noVacancyYet"
    | .immediateVacancyHired      => "immediateVacancyHired"
    | .immediateVacancyRefused    => "immediateVacancyRefused"
    | .firstFutureVacancyHired    => "firstFutureVacancyHired"
    | .firstFutureVacancyBypassed => "firstFutureVacancyBypassed"
  let rehireStr : TrLaw.Codes.IsKanunuM31Istisna.RehireStatus → String
    | .excludedArticleInapplicable => "excludedArticleInapplicable"
    | .noApplication               => "noApplication"
    | .lateApplicationBarred       => "lateApplicationBarred"
    | .immediateRehireCompleted    => "immediateRehireCompleted"
    | .waitingPriorityQueue        => "waitingPriorityQueue"
    | .priorityRehireCompleted     => "priorityRehireCompleted"
    | .breachCompensationDue       => "breachCompensationDue"
  let optDateJson : Option SimpleDate → String
    | none   => "null"
    | some d => s!"\"{d}\""
  let isM31Cases : List (String × TrLaw.Codes.IsKanunuM31Istisna.M31Input) := [
    ("m31-feb-1y-59d", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 2, 1⟩, tenureYears := 1,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .notApplied, vacancyAction := .noVacancyYet, monthlyWageKurus := 4000000
    }),
    ("m31-jul-1y-62d", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 7, 1⟩, tenureYears := 1,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := true,
      rehireApplication := .notApplied, vacancyAction := .noVacancyYet, monthlyWageKurus := 4000000
    }),
    ("m31-feb-16y-89d-not-capped", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 2, 1⟩, tenureYears := 16,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyHired, monthlyWageKurus := 4500000
    }),
    ("m31-jul-16y-90d-capped", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 7, 1⟩, tenureYears := 16,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .firstFutureVacancyHired, monthlyWageKurus := 4500000
    }),
    ("m31-feb-17y-90d-capped", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 2, 1⟩, tenureYears := 17,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := true,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 5000000
    }),
    ("m31-special-law-saving-only-wage-flips", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 2, 1⟩, tenureYears := 17,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := true, statutoryGroundTerminationNotified := true,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 5000000
    }),
    ("m31-tenure-under-1y-excluded", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 3, 10⟩, tenureYears := 0,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := true, statutoryGroundTerminationNotified := true,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 3000000
    }),
    ("m31-fixed-term-not-expiring", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 5, 1⟩, tenureYears := 4,
      isFixedTermContract := true, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := true,
      rehireApplication := .notApplied, vacancyAction := .noVacancyYet, monthlyWageKurus := 3500000
    }),
    ("m31-fixed-term-expiring-disables-all-including-f4", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2025, 5, 1⟩, tenureYears := 4,
      isFixedTermContract := true, contractEndsWithinWaitWindow := true,
      hasSpecialLawWageRule := true, statutoryGroundTerminationNotified := true,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 5000000
    }),
    ("m31-compulsory-no-vacancy-queue", {
      dutyKind := .compulsoryMilitary, departureDate := ⟨2025, 4, 1⟩, tenureYears := 10,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := true,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .noVacancyYet, monthlyWageKurus := 4000000
    }),
    ("m31-compulsory-late-application-barred", {
      dutyKind := .compulsoryMilitary, departureDate := ⟨2025, 4, 1⟩, tenureYears := 10,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedLate, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 4000000
    }),
    ("m31-compulsory-priority-bypassed-kurus", {
      dutyKind := .compulsoryMilitary, departureDate := ⟨2025, 2, 1⟩, tenureYears := 10,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .firstFutureVacancyBypassed, monthlyWageKurus := 5000050
    }),
    ("m31-month-end-dec31-nonleap-59d", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2024, 12, 31⟩, tenureYears := 1,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .notApplied, vacancyAction := .noVacancyYet, monthlyWageKurus := 4000000
    }),
    ("m31-month-end-dec31-leap-60d", {
      dutyKind := .maneuverOrStatutory, departureDate := ⟨2023, 12, 31⟩, tenureYears := 1,
      isFixedTermContract := false, contractEndsWithinWaitWindow := false,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .notApplied, vacancyAction := .noVacancyYet, monthlyWageKurus := 4000000
    }),
    ("m31-compulsory-fixed-term-flag-f4-active", {
      dutyKind := .compulsoryMilitary, departureDate := ⟨2025, 5, 1⟩, tenureYears := 4,
      isFixedTermContract := true, contractEndsWithinWaitWindow := true,
      hasSpecialLawWageRule := false, statutoryGroundTerminationNotified := false,
      rehireApplication := .appliedWithinTwoMonths, vacancyAction := .immediateVacancyRefused, monthlyWageKurus := 5000050
    })
  ]
  let isM31Json := isM31Cases.map fun (vid, inp) =>
    let r := TrLaw.Codes.IsKanunuM31Istisna.evalM31 inp
    s!"    \{\"id\": \"{vid}\", \"dutyKind\": \"{dutyStr inp.dutyKind}\", \"departureDate\": \"{inp.departureDate}\", \"tenureYears\": {inp.tenureYears}, \"isFixedTermContract\": {inp.isFixedTermContract}, \"contractEndsWithinWaitWindow\": {inp.contractEndsWithinWaitWindow}, \"hasSpecialLawWageRule\": {inp.hasSpecialLawWageRule}, \"statutoryGroundTerminationNotified\": {inp.statutoryGroundTerminationNotified}, \"rehireApplication\": \"{appStr inp.rehireApplication}\", \"vacancyAction\": \"{vacStr inp.vacancyAction}\", \"monthlyWageKurus\": {inp.monthlyWageKurus}, \"expectedRegime\": \"{regimeStr r.regime}\", \"expectedBaseTwoMonthDays\": {r.baseTwoMonthDays}, \"expectedWaitingDays\": {r.waitingDays}, \"expectedDeemedTerminationDate\": {optDateJson r.deemedTerminationDate}, \"expectedWageStatus\": \"{wageStr r.wageDuringWaiting}\", \"expectedOtherStatutoryNoticeDeferred\": {r.otherStatutoryNoticeDeferred}, \"expectedRehireStatus\": \"{rehireStr r.rehireStatus}\", \"expectedRehireCompensationKurus\": {r.rehireBreachCompensationKurus}}"

  -- 16. 193 GVK m. 23/18 asgari ücret gelir vergisi istisnası vektörleri
  let gvkM23Cases : List (String × Nat × Nat × Bool × Bool) := [
    ("gvk-m23-2026-min-exact", 2026, 336906, true, true),
    ("gvk-m23-2026-below-min", 2026, 200000, true, true),
    ("gvk-m23-2026-b2-400k", 2026, 400000, true, true),
    ("gvk-m23-2026-b3-1500k", 2026, 1500000, true, true),
    ("gvk-m23-2026-second-employer", 2026, 1500000, true, false),
    ("gvk-m23-2026-nonwage-no-exempt", 2026, 1000000, false, true),
    ("gvk-m23-2025-min-exact", 2025, 265256, true, true),
    ("gvk-m23-2025-b2-330k", 2025, 330000, true, true),
    ("gvk-m23-2025-b3-1200k", 2025, 1200000, true, true),
    ("gvk-m23-2025-second-employer", 2025, 1200000, true, false)
  ]
  let gvkM23Json := gvkM23Cases.map fun (vid, yr, inc, isW, isH) =>
    let t := match yr, isW with
      | 2025, true  => tariff2025Wage
      | 2025, false => tariff2025NonWage
      | _,    true  => tariff2026Wage
      | _,    false => tariff2026NonWage
    let mw := if yr == 2025 then minWageAnnualBase2025 else minWageAnnualBase2026
    let res := evaluateWageTax { tariff := t, annualTaxBase := inc, minWageAnnualBase := mw, isWageIncome := isW, isHighestWageEmployer := isH }
    s!"    \{\"id\": \"{vid}\", \"year\": {yr}, \"annualTaxBase\": {inc}, \"minWageAnnualBase\": {mw}, \"isWageIncome\": {isW}, \"isHighestWageEmployer\": {isH}, \"expectedGrossTax\": {res.grossTax}, \"expectedExemptionTax\": {res.exemptionTax}, \"expectedPayableTax\": {res.payableTax}, \"expectedNetAfterTax\": {res.netAfterTax}}"

  -- 17. 5237 TCK m. 31/4 suç türü tip güvenliği vektörleri
  let offStr : Tck31OffenseCategory → String
    | .kastenOldurmeM81          => "kastenOldurmeM81"
    | .nitelikliKastenOldurmeM82 => "nitelikliKastenOldurmeM82"
    | .neticesiAgirYaralamaM87_2 => "neticesiAgirYaralamaM87_2"
    | .neticesiAgirYaralamaM87_4 => "neticesiAgirYaralamaM87_4"
    | .digerSuc                  => "digerSuc"
  let outcomeStr : PenaltyOutcome → String
    | .computed d              => s!"computed:{d}"
    | .noCriminalLiability     => "noCriminalLiability"
    | .culpabilityUndetermined => "culpabilityUndetermined"
  let tckOffCases : List (String × TckSentencingInput) := [
    ("tck-off-diger-16yas-flag-true", { baseDays := 24 * 365, age := 16, offense := .digerSuc, judgeAppliesM31F4 := true }),
    ("tck-off-m81-16yas-flag-true", { baseDays := 24 * 365, age := 16, offense := .kastenOldurmeM81, judgeAppliesM31F4 := true }),
    ("tck-off-m82-16yas-flag-false", { baseDays := 24 * 365, age := 16, offense := .nitelikliKastenOldurmeM82, judgeAppliesM31F4 := false }),
    ("tck-off-diger-14yas-flag-true", { baseDays := 20 * 365, age := 14, offense := .digerSuc, judgeAppliesM31F4 := true }),
    ("tck-off-m87f4-14yas-flag-true", { baseDays := 20 * 365, age := 14, offense := .neticesiAgirYaralamaM87_4, judgeAppliesM31F4 := true }),
    ("tck-off-m87f2-13yas-undetermined", { baseDays := 20 * 365, age := 13, offense := .neticesiAgirYaralamaM87_2, culpability12to14 := .undetermined, judgeAppliesM31F4 := true })
  ]
  let tckOffJson := tckOffCases.map fun (vid, inp) =>
    let out := computeTypedPenaltyOutcome inp
    let culpStr := match inp.culpability12to14 with
      | .present => "present"
      | .absent => "absent"
      | .undetermined => "undetermined"
    s!"    \{\"id\": \"{vid}\", \"baseDays\": {inp.baseDays}, \"age\": {inp.age}, \"offense\": \"{offStr inp.offense}\", \"culpability\": \"{culpStr}\", \"judgeAppliesM31F4\": {inp.judgeAppliesM31F4}, \"expectedOutcome\": \"{outcomeStr out}\"}"

  let reasoningJson := TrLaw.Reasoning.Export.reasoningGoldenJsonEntries
  let totalCount := iyukCases.length + hmkCases.length + laborCases.length + tckCases.length + gvkCases.length + tempCases.length + etebCases.length + tmkCases.length + tckTempCases.length + calDateCases.length + infazCases.length + ictimaCases.length + emeklilikCases.length + mirasTenkisCases.length + isM31Cases.length + gvkM23Cases.length + tckOffCases.length + reasoningJson.length
  IO.println "{"
  IO.println "  \"source\": \"lake exe trlaw golden\","
  IO.println "  \"leanVersion\": \"4.36.0\","
  IO.println s!"  \"totalVectors\": {totalCount},"
  IO.println "  \"iyuk\": ["
  IO.println (String.intercalate ",\n" iyukJson)
  IO.println "  ],"
  IO.println "  \"hmk\": ["
  IO.println (String.intercalate ",\n" hmkJson)
  IO.println "  ],"
  IO.println "  \"labor\": ["
  IO.println (String.intercalate ",\n" laborJson)
  IO.println "  ],"
  IO.println "  \"tck\": ["
  IO.println (String.intercalate ",\n" tckJson)
  IO.println "  ],"
  IO.println "  \"gvk\": ["
  IO.println (String.intercalate ",\n" gvkJson)
  IO.println "  ],"
  IO.println "  \"temporal\": ["
  IO.println (String.intercalate ",\n" tempJson)
  IO.println "  ],"
  IO.println "  \"etebAndMonth\": ["
  IO.println (String.intercalate ",\n" etebJson)
  IO.println "  ],"
  IO.println "  \"tmk\": ["
  IO.println (String.intercalate ",\n" tmkJson)
  IO.println "  ],"
  IO.println "  \"tckTemporal\": ["
  IO.println (String.intercalate ",\n" tckTempJson)
  IO.println "  ],"
  IO.println "  \"calendarDates\": ["
  IO.println (String.intercalate ",\n" calDateJson)
  IO.println "  ],"
  IO.println "  \"infaz5275\": ["
  IO.println (String.intercalate ",\n" infazJson)
  IO.println "  ],"
  IO.println "  \"infazIctima\": ["
  IO.println (String.intercalate ",\n" ictimaJson)
  IO.println "  ],"
  IO.println "  \"emeklilik5510\": ["
  IO.println (String.intercalate ",\n" emeklilikJson)
  IO.println "  ],"
  IO.println "  \"mirasTenkis4721\": ["
  IO.println (String.intercalate ",\n" mirasTenkisJson)
  IO.println "  ],"
  IO.println "  \"isKanunuM31\": ["
  IO.println (String.intercalate ",\n" isM31Json)
  IO.println "  ],"
  IO.println "  \"gvkM23_18\": ["
  IO.println (String.intercalate ",\n" gvkM23Json)
  IO.println "  ],"
  IO.println "  \"tckOffenseGuard\": ["
  IO.println (String.intercalate ",\n" tckOffJson)
  IO.println "  ],"
  IO.println "  \"reasoning\": ["
  IO.println (String.intercalate ",\n" reasoningJson)
  IO.println "  ]"
  IO.println "}"

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["audit"] =>
    printSummaryReport
  | ["golden"] =>
    printGoldenVectors
  | ["reasoning"] =>
    IO.println TrLaw.Reasoning.Export.renderReasoningExportJson
  | ["temporal-diff", "--stdin"] =>
    let code ← TrLaw.TemporalDiff.runTemporalDiffStdin
    IO.Process.exit code.toUInt8
  | ["apply-bill", "--stdin"] =>
    let code ← TrLaw.LegislativePatch.runApplyBillStdin
    IO.Process.exit code.toUInt8
  | ["verify-bundle", "--stdin"] =>
    let code ← TrLaw.ClaimBundle.runVerifyBundleStdin
    IO.Process.exit code.toUInt8
  | ["audit-contract", "--stdin"] =>
    let code ← TrLaw.ContractAudit.runAuditContractStdin
    IO.Process.exit code.toUInt8
  | ["secondary"] =>
    let pIdx := buildFastIndex
    let sIdx := buildFastSecondaryIndex
    printSecondaryReport pIdx sIdx
  | "lint" :: targets =>
    if targets.isEmpty then
      IO.println "Kullanım: trlaw lint <madde_id> [<madde_id2> ...]   (örn: trlaw lint 2942:m.10 veya 2942:madde:10:)"
    else
      let pIdx := buildFastIndex
      let sIdx := buildFastSecondaryIndex
      let normTargets := targets.map (normalizeArticleTarget pIdx)
      let rep := lintPrimaryWithSecondary pIdx sIdx normTargets.toArray
      let pRep := rep.primaryReport
      IO.println s!"Teklif hedefleri   : {String.intercalate ", " normTargets}"
      IO.println s!"Güvenli mi         : {rep.safeWithSecondary} (birincil={pRep.safe}, ikincil={rep.affectedSecondary.isEmpty})"
      IO.println s!"Yetim birincil     : {pRep.orphaned.size} madde ({pRep.affectedLaws.size} kanun: {String.intercalate ", " pRep.affectedLaws.toList})"
      for o in pRep.orphaned do
        IO.println s!"  [BİRİNCİL] {o}"
      IO.println s!"Etkilenen ikincil  : {rep.affectedSecondary.size} belge (DAYANAK={rep.dayanakCount} | Yönetmelik={rep.affectedYonetmelik}, Tebliğ={rep.affectedTeblig}, Tüzük={rep.affectedTuzuk})"
      for it in rep.affectedSecondary do
        let tag := if it.isDayanak then "[DAYANAK]" else "[ATIF]   "
        let dt := if it.docDate.isEmpty then "tarihsiz" else it.docDate
        IO.println s!"  {tag} [{it.docKind}] {it.docId} ({dt}, m.{it.secLabel}) — {it.docTitle}"
  | ["temporal", dateStr] =>
    match parseIsoDate dateStr with
    | none => IO.println s!"Geçersiz tarih: {dateStr} (YYYY-AA-GG beklenir)"
    | some d =>
      IO.println s!"Tarih: {d}"
      IO.println s!"  CBK 4 m.52(4) : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry d edgeCbk4_52_f4}"
      IO.println s!"  CBK 4 m.52(3) : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry d edgeCbk4_52_f3_control}"
      IO.println s!"  2942 m.10     : {evalEdgeAt adv046BoundaryGraph temporalAymRegistry d edgeKam2942_10_ref}"
      IO.println s!"  [İkincil] Resmî İlan Yön. → 2942 m.10 : {evalSecondaryEdgeAt adv046BoundaryGraph temporalAymRegistry d edgeSecResmiIlan_2942_10}"
  | ["calc", "iyuk-m10", dateStr, days] =>
    match parseIsoDate dateStr, days.toNat? with
    | some d, some n =>
      IO.println (computeIyukM10SilentRejectionDeadline d (.ozel n))
      let rolled := computeIyukM10SilentRejectionDeadline d (.ozel n) [] true
      if rolled != computeIyukM10SilentRejectionDeadline d (.ozel n) then
        IO.println s!"Diğer okuma: 30 günlük cevap süresinin son günü tatilde uzarsa {rolled}."
    | _, _ => cliUsageError "Geçerli bir tarih ve dava süresi girin."
  | ["calc", "iyuk-m11", dateStr, days, elapsed] =>
    match parseIsoDate dateStr, days.toNat?, elapsed.toNat? with
    | some d, some n, some e =>
      match computeIyukM11ResumeDeadline d (.ozel n) e with
      | some r =>
        IO.println r
        match computeIyukM11ResumeDeadline d (.ozel n) e [] true with
        | some rolled =>
          if rolled != r then
            IO.println s!"Diğer okuma: 30 günlük cevap süresinin son günü tatilde uzarsa {rolled}."
        | none => pure ()
      | none => IO.println "Başvuru öncesinde kalan dava süresi yok."
    | _, _, _ => cliUsageError "Geçerli bir tarih, dava süresi ve geçen gün sayısı girin."
  | ["calc", "tck", days, age, attempt, aiding, reduction] =>
    match days.toNat?, age.toNat?, attempt.toNat?, aiding.toNat?, reduction.toNat? with
    | some d, some a, some q, some h, some r =>
      if q ≤ 3 && h ≤ 1 && r ≤ 1 then
        IO.println s!"{computeFinalPenaltyDays d a (q > 0) q (h == 1) (r == 1)} gün"
        IO.println "Gün sayısı yaklaşıktır (yıl = 365 gün); hüküm yıl ve ay olarak kurulur (TCK m. 61/6)."
        IO.println "Temel ceza müebbet ise bu hesap uygulanmaz (m. 31/2-3 ayrı aralık öngörür)."
      else IO.println "Teşebbüs 0-3, yardım ve takdiri indirim 0 veya 1 olmalı."
    | _, _, _, _, _ => IO.println "Sayısal ceza parametreleri girin."
  | ["calc", "iyuk", dateStr, kindStr] =>
    match parseIsoDate dateStr, parseIyukSuit kindStr with
    | none, _ => cliUsageError s!"Geçersiz tarih: {dateStr} (YYYY-AA-GG)"
    | _, none => cliUsageError s!"Tanınmayan dava türü: {kindStr} (idare|vergi|ivedi|merkezi|N|diger:N)"
    | some d, some suit => printIyukDetail kindStr suit (computeIyukDeadlineDetail d suit)
  | ["calc", "hmk", dateStr, kindStr] => runCalcHmk dateStr kindStr "bilinmiyor"
  | ["calc", "hmk", dateStr, kindStr, classStr] => runCalcHmk dateStr kindStr classStr
  | ["calc", "is", monthsStr, ageStr, ugStr] =>
    match monthsStr.toNat?, ageStr.toNat? with
    | some m, some a =>
      let ug := ugStr == "1" || ugStr == "true"
      IO.println s!"4857 İş Kanunu → ihbar={noticeWeeks m} hafta, kötüniyet={badFaithCompensationWeeks m} hafta, yıllık izin={annualLeaveDays (m / 12) a ug} gün"
      IO.println "Kötüniyet tazminatı yalnız iş güvencesi dışındaki işçi ve kötüye kullanılan fesih içindir (m. 17/6)."
      if m == 18 then
        IO.println s!"Diğer okuma: tam 18 ay (c) bendinde sayılırsa ihbar={noticeWeeksWith .bracketC m} hafta."
      let other := annualLeaveDaysWith .addThenFloor (m / 12) a ug
      if other != annualLeaveDays (m / 12) a ug then
        IO.println s!"Diğer okuma: yer altı eklemesi yaş tabanından önce yapılırsa yıllık izin={other} gün."
    | _, _ => IO.println "Kullanım: trlaw calc is <ay> <yas> <yeralti:0|1>"
  | ["calc", "gvk", incStr, kindStr] =>
    match incStr.toNat? with
    | some inc =>
      let t := if kindStr == "nonwage" then tariff2025NonWage else tariff2025Wage
      IO.println s!"GVK m.103 ({kindStr}) brüt={inc} TL → vergi={computeTax t inc} TL, net={netIncome t inc} TL"
    | none => IO.println "Kullanım: trlaw calc gvk <brutTL> <wage|nonwage>"
  | _ =>
    IO.println "Kullanım:"
    IO.println "  trlaw [audit]"
    IO.println "  trlaw secondary"
    IO.println "  trlaw lint <madde_id> ...                 (örn: 2942:m.10, 657:m.36)"
    IO.println "  trlaw temporal <YYYY-AA-GG>"
    IO.println "  trlaw temporal-diff --stdin"
    IO.println "  trlaw apply-bill --stdin"
    IO.println "  trlaw verify-bundle --stdin"
    IO.println "  trlaw audit-contract --stdin"
    IO.println "  trlaw calc iyuk <YYYY-AA-GG> <idare|vergi|ivedi|merkezi|N|diger:N>"
    IO.println "  trlaw calc hmk  <YYYY-AA-GG> <istinaf|temyiz|cevap|tedbir|N|hmk:N> [iş sınıfı]"
    IO.println "  trlaw calc iyuk-m10 <YYYY-AA-GG> <dava süresi>"
    IO.println "  trlaw calc iyuk-m11 <YYYY-AA-GG> <dava süresi> <geçen gün>"
    IO.println "  trlaw calc tck <temel gün> <yaş> <teşebbüs:0-3> <yardım:0|1> <m62:0|1>"
    IO.println "  trlaw calc is   <ay> <yas> <0|1>"
    IO.println "  trlaw calc gvk  <brutTL> <wage|nonwage>"

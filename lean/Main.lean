/-
  Main.lean
  TrLaw Lean 4 Türk Mevzuatı Doğrulayıcı, Birincil + İkincil Tam Korpus Kanun Teklifi
  Linteri ve Çalıştırılabilir Hukuk Hesaplama Motoru (`lake exe trlaw`).
-/

import TrLaw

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
  IO.println s!"  [HMK + 2429]    2026-03-05 tebliğ (14g → 19 Mart Ramazan Arefesi) → {computeHmkDeadline ⟨2026, 3, 5⟩ (.ozelGun 14)}"
  IO.println s!"  [HMK m.345/104] 2026-10-14 tebliğ (14g → 28 Ekim Arefe + 29 Ekim) → {computeHmkDeadline ⟨2026, 10, 14⟩ .istinafBasvurusu}"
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
      | "m10_sukut"     => computeIyukM10SilentRejectionDeadline d suit
      | "m11_ust_makam" => computeIyukM11ResumeDeadline d suit elapsed
      | _               => computeIyukDeadline d suit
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
    ("hmk-ozel-30-agustos-2026", ⟨2026, 8, 16⟩, "ozelGun", 14)
  ]
  let hmkJson := hmkCases.map fun (vid, d, kindName, days) =>
    let k := match kindName with
      | "istinafBasvurusu"    => HmkDeadlineKind.istinafBasvurusu
      | "temyizBasvurusu"     => HmkDeadlineKind.temyizBasvurusu
      | "cevapSuresi"         => HmkDeadlineKind.cevapSuresi
      | "ihtiyatiTedbirItiraz" => HmkDeadlineKind.ihtiyatiTedbirItiraz
      | _                     => HmkDeadlineKind.ozelGun days
    let finalDate := computeHmkDeadline d k
    s!"    \{\"id\": \"{vid}\", \"startDate\": \"{d}\", \"kind\": \"{kindName}\", \"customDays\": {days}, \"expectedFinalDate\": \"{finalDate}\"}"

  -- 3. 4857 İş Kanunu & 1475 m.14 vektörleri
  let laborCases : List (String × Nat × Nat × Bool × Nat × Nat × Nat × TerminationReason) := [
    ("is-3ay-25yas-yerustu", 3, 25, false, 3000000, 4665543, 90, .employerWithoutJustCause),
    ("is-10ay-18yas-yerustu", 10, 18, false, 3500000, 4665543, 300, .employerWithoutJustCause),
    ("is-18ay-30yas-yerustu", 18, 30, false, 4000000, 4665543, 548, .employerWithoutJustCause),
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

  let totalCount := iyukCases.length + hmkCases.length + laborCases.length + tckCases.length + gvkCases.length + tempCases.length + etebCases.length + tmkCases.length + tckTempCases.length + calDateCases.length + infazCases.length + ictimaCases.length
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
  IO.println "  ]"
  IO.println "}"

def main (args : List String) : IO Unit := do
  match args with
  | [] | ["audit"] =>
    printSummaryReport
  | ["golden"] =>
    printGoldenVectors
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
    | some d, some n => IO.println (computeIyukM10SilentRejectionDeadline d (.ozel n))
    | _, _ => IO.println "Geçerli bir tarih ve dava süresi girin."
  | ["calc", "iyuk-m11", dateStr, days, elapsed] =>
    match parseIsoDate dateStr, days.toNat?, elapsed.toNat? with
    | some d, some n, some e =>
      if e < n then IO.println (computeIyukM11ResumeDeadline d (.ozel n) e)
      else IO.println "Başvuru öncesinde kalan dava süresi yok."
    | _, _, _ => IO.println "Geçerli bir tarih, dava süresi ve geçen gün sayısı girin."
  | ["calc", "tck", days, age, attempt, aiding, reduction] =>
    match days.toNat?, age.toNat?, attempt.toNat?, aiding.toNat?, reduction.toNat? with
    | some d, some a, some q, some h, some r =>
      if q ≤ 3 && h ≤ 1 && r ≤ 1 then
        IO.println s!"{computeFinalPenaltyDays d a (q > 0) q (h == 1) (r == 1)} gün"
      else IO.println "Teşebbüs 0-3, yardım ve takdiri indirim 0 veya 1 olmalı."
    | _, _, _, _, _ => IO.println "Sayısal ceza parametreleri girin."
  | ["calc", "iyuk", dateStr, kindStr] =>
    match parseIsoDate dateStr with
    | none => IO.println s!"Geçersiz tarih: {dateStr}"
    | some d =>
      let suit :=
        match kindStr with
        | "vergi" => SuitKind.vergi
        | "idare" => SuitKind.idareDanistay
        | _ =>
          match kindStr.toNat? with
          | some n => SuitKind.ozel n
          | none   => SuitKind.idareDanistay
      let det := computeIyukDeadlineDetail d suit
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
  | ["calc", "hmk", dateStr, kindStr] =>
    match parseIsoDate dateStr with
    | none => IO.println s!"Geçersiz tarih: {dateStr}"
    | some d =>
      let k := match kindStr with
        | "temyiz" => HmkDeadlineKind.temyizBasvurusu
        | "cevap"  => HmkDeadlineKind.cevapSuresi
        | "tedbir" => HmkDeadlineKind.ihtiyatiTedbirItiraz
        | "istinaf" => HmkDeadlineKind.istinafBasvurusu
        | _ =>
          match kindStr.toNat? with
          | some n => HmkDeadlineKind.ozelGun n
          | none   => HmkDeadlineKind.istinafBasvurusu
      let det := computeHmkDeadlineDetail d k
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
  | ["calc", "is", monthsStr, ageStr, ugStr] =>
    match monthsStr.toNat?, ageStr.toNat? with
    | some m, some a =>
      let ug := ugStr == "1" || ugStr == "true"
      IO.println s!"4857 İş Kanunu → ihbar={noticeWeeks m} hafta, kötüniyet={badFaithCompensationWeeks m} hafta, yıllık izin={annualLeaveDays (m / 12) a ug} gün"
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
    IO.println "  trlaw calc iyuk <YYYY-AA-GG> <idare|vergi|N>"
    IO.println "  trlaw calc hmk  <YYYY-AA-GG> <istinaf|temyiz|cevap|tedbir|N>"
    IO.println "  trlaw calc iyuk-m10 <YYYY-AA-GG> <dava süresi>"
    IO.println "  trlaw calc iyuk-m11 <YYYY-AA-GG> <dava süresi> <geçen gün>"
    IO.println "  trlaw calc tck <temel gün> <yaş> <teşebbüs:0-3> <yardım:0|1> <m62:0|1>"
    IO.println "  trlaw calc is   <ay> <yas> <0|1>"
    IO.println "  trlaw calc gvk  <brutTL> <wage|nonwage>"

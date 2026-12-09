# Corrections and Rejected Candidates Ledger

Errors discovered during code, legal, and source-text audits are recorded here rather than silently overwritten, together with representative automated candidates rejected after full-text legal review.

## Recorded Corrections

### CORR-01 — 2026-12-09 — TCK m. 31 juvenile sentence caps (`TrLaw/Codes/Tck5237.lean`)
- **Before:** The initial version encoded the 2005 original caps of **7 years** (ages 12–15) and **12 years** (ages 15–18) and proved them in Lean 4 with zero `sorry`.
- **After:** Updated to the current statutory caps amended by Law 5377 m. 5 (**9 years** and **15 years**) and added the Law 7593 m. 2 exception (`TCK m. 31/4`), along with build-time statute anchors (`tools/verify_statute_anchors.py`).
- **Takeaway:** Formal proof guarantees internal consistency of the encoded rule, not alignment with the current statutory text.

### CORR-02 — 2026-12-09 — TMK m. 495–506 inheritance & reserved shares (`TrLaw/Codes/Tmk4721.lean`)
- **Before:** Second-zumre mother and father sides shared a single boolean flag (producing the wrong disposable portion when one parent survived and the other was represented by siblings), and third-zumre shares unconditionally divided by 4.
- **After:** Modeled mother and father sides independently (`alive | descendantsOnly | empty`), proving the mixed case (spouse + living mother + predeceased father's child → `7/16` disposable). Removed hardcoded `/4` in third zumre and explicitly noted TMK m. 499/3 exclusion of cousins when a spouse survives.
- **Takeaway:** A conservation theorem (`sum = 1`) still holds on an incorrect legal split; individual legal scenarios must be checked against statutory text.

### CORR-03 — 2026-12-09 — Secondary document-level transition provision transfer
- **Before:** None of the 661 secondary document-level stale-code mentions received matched transition provisions, and unmatched entries displayed `"Genel geçiş hükmü yok"`.
- **After:** Expanded verified transition bridges to 18 repealed codes (17 distinct provisions) with explicit scope (`all_mevzuat` vs `laws_only`), matching 236/243 primary and 476/661 secondary mentions and relabeling unmatched entries as `"Bu taramada geçiş hükmü eşleştirilmedi"`.
- **Takeaway:** Statutory transition bridges written for `"diğer kanunlarda"` must not be blindly extrapolated to secondary regulations.

### CORR-04 — 2026-12-09 — AYM deferral period discrepancy (7 months vs 9 months)
- **Before:** Four pending AYM rows (`1512 m.148`, `4458 m.216`, `4737 m.4`, `5174 m.53`) displayed only the 7-month summary metadata without surfacing the 9-month footnote in consolidated statute texts.
- **After:** Surfaced both figures explicitly with a verification note pointing to the Official Gazette decision text.

### CORR-05 — 2026-12-09 — Two-layer theorem counting
- **Before:** Executable legal calculator theorems and graph/list audit checks were reported as a single combined count.
- **After:** Split counts strictly into executable calculator declarations (**68**) and graph/text-reader/audit checks (**88**, excluding `private theorem` helpers).

---

## Representative Rejected Candidates (Not Legal Faults)

- **REJ-01 (`2577 İYUK m.31 -> 1086 HUMK`):** Flagged as a superseded-code mention, bridged by HMK m. 447/2 to corresponding HMK provisions; classified as a bridged reference rather than a broken link.
- **REJ-02 (`2547 m.36 <-> 2914 m.11`):** Flagged as a cross-law 2-cycle; full-text reading shows one governs academic teaching load and the other extra-course pay, not a circular definition.
- **REJ-03 (`6083 m.12 -> 'M 15,00--TL' / 'M 81,00--TL'`):** Flagged as missing articles in raw scanning; full-text reading revealed fee-schedule codes (`M 15,00 TL`) and rejected them.
- **REJ-04 (`Resmi İlan Yönetmeliği m.77 -> 2942 m.10/4`):** Matched at article level to AYM E.2025/190, K.2026/38; the annulment affects only paragraph 8, leaving paragraph 4 intact.
- **REJ-05 (`'otuz (1) gün'`, `'yedi (80) iş günü'`):** Flagged as figure-word mismatch candidates; full-text reading showed `(1)` and `(80)` were consolidation footnote markers, leaving only the historical (later corrected) 2004/8 Communique `"bir (2) yıl"` record.

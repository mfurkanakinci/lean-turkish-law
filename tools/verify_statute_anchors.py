#!/usr/bin/env python3
"""Kanun metni cipalarini yorumlardan arindirilmis Lean 4 kodu (ve istege bagli yerel
kanonik arsiv) uzerinde dogrular.

Kullanim:
  python3 tools/verify_statute_anchors.py
  python3 tools/verify_statute_anchors.py --archive-dir /path/to/canonical/laws
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

ANCHORS: list[dict[str, Any]] = [{'id': 'tck5237-m31-f2-cap9',
  'law': '5237',
  'article': 'Madde 31/2',
  'articleFile': 'madde-031.md',
  'statutePhrases': ['dokuz yıldan fazla olamaz'],
  'leanFile': 'TrLaw/Codes/Tck5237.lean',
  'leanPatterns': ['9\\s*\\*\\s*365']},
 {'id': 'tck5237-m31-f3-cap15',
  'law': '5237',
  'article': 'Madde 31/3',
  'articleFile': 'madde-031.md',
  'statutePhrases': ['onbeş yıldan fazla olamaz'],
  'leanFile': 'TrLaw/Codes/Tck5237.lean',
  'leanPatterns': ['15\\s*\\*\\s*365']},
 {'id': 'tck5237-m31-f4-7593',
  'law': '5237',
  'article': 'Madde 31/4 (7593/2 md.)',
  'articleFile': 'madde-031.md',
  'statutePhrases': ['7593/2 md.'],
  'leanFile': 'TrLaw/Codes/Tck5237.lean',
  'leanPatterns': ['applyM31F4\\s*:\\s*Bool']},
 {'id': 'tck5237-m7-f2-temporal',
  'law': '5237',
  'article': 'Madde 7/2 (Zaman Bakimindan Uygulama)',
  'articleFile': 'madde-007.md',
  'statutePhrases': ['failin lehine olan kanun uygulanır ve infaz olunur'],
  'leanFile': 'TrLaw/Codes/Tck5237.lean',
  'leanPatterns': ['def\\s+law5377EffectiveDate\\s*:\\s*SimpleDate\\s*:=\\s*⟨2005,\\s*7,\\s*8⟩',
                   'def\\s+law7593EffectiveDate\\s*:\\s*SimpleDate\\s*:=\\s*⟨2026,\\s*8,\\s*18⟩',
                   'def\\s+computeTck7_2Temporal',
                   'theorem\\s+tck7_2_blocks_7593_before_rg_date']},
 {'id': 'hmk6100-m92-f2-month-end',
  'law': '6100',
  'article': 'Madde 92/2',
  'articleFile': 'madde-092.md',
  'statutePhrases': ['bu ayın son günü tatil saatinde biter'],
  'leanFile': 'TrLaw/Codes/Hmk6100.lean',
  'leanPatterns': ['def\\s+addMonthsClamped', 'if\\s+d\\.day\\s*>\\s*maxDay\\s+then\\s+maxDay']},
 {'id': 'hmk6100-m93-holiday-roll',
  'law': '6100',
  'article': 'Madde 93/1',
  'articleFile': 'madde-093.md',
  'statutePhrases': ['tatili takip eden ilk iş günü çalışma saati sonunda biter'],
  'leanFile': 'TrLaw/Codes/Hmk6100.lean',
  'leanPatterns': ['def\\s+rollForwardBusinessDay', 'nextBusinessDay']},
 {'id': 'tebligat7201-m7a-five-days',
  'law': '7201',
  'article': 'Madde 7/a f.4',
  'articleFile': 'madde-007-a.md',
  'statutePhrases': ['izleyen beşinci günün sonunda yapılmış sayılır'],
  'leanFile': 'TrLaw/Codes/Hmk6100.lean',
  'leanPatterns': ['def\\s+eTebligatServedDate\\s*\\(arrived\\s*:\\s*SimpleDate\\)\\s*:\\s*SimpleDate\\s*:=\\s*addDays\\s+arrived\\s+5']},
 {'id': 'iyuk2577-m7-60-30',
  'law': '2577',
  'article': 'Madde 7/1',
  'articleFile': 'madde-007.md',
  'statutePhrases': ['altmış ve vergi mahkemelerinde otuz gündür'],
  'leanFile': 'TrLaw/ExecutablePilot.lean',
  'leanPatterns': ['\\.idareDanistay\\s*=>\\s*60', '\\.vergi\\s*=>\\s*30']},
 {'id': 'tatil2429-m2-arefe',
  'law': '2429',
  'article': 'Madde 2',
  'articleFile': 'madde-002.md',
  'statutePhrases': ["saat 13.00'ten itibaren"],
  'leanFile': 'TrLaw/Codes/Tatiller2429.lean',
  'leanPatterns': ['def\\s+isHalfDayEve', '10,\\s*28']},
 {'id': 'isk4857-m53-age-floor',
  'law': '4857',
  'article': 'Madde 53/5',
  'articleFile': 'madde-053.md',
  'statutePhrases': ['yirmi günden az olamaz'],
  'leanFile': 'TrLaw/Codes/IsKanunu4857.lean',
  'leanPatterns': ['def\\s+annualLeaveDays', 'age\\s*≤\\s*18\\s*\\|\\|\\s*age\\s*≥\\s*50', '20']},
 {'id': 'gvk193-m103-rates-and-2026',
  'law': '193',
  'article': 'Madde 103',
  'articleFile': 'madde-103.md',
  'statutePhrases': ['190.000 tl',
                     '400.000 tl',
                     '1.000.000 tl',
                     '1.500.000 tl',
                     '5.300.000 tl',
                     '% 15',
                     '20',
                     '27',
                     '35',
                     '40'],
  'leanFile': 'TrLaw/Codes/Gvk193.lean',
  'leanPatterns': ['190000,\\s*400000,\\s*1500000,\\s*5300000',
                   '190000,\\s*400000,\\s*1000000,\\s*5300000',
                   '15\\s*\\*\\s*s1\\s*\\+\\s*20\\s*\\*\\s*s2\\s*\\+\\s*27\\s*\\*\\s*s3\\s*\\+\\s*35\\s*\\*\\s*s4\\s*\\+\\s*40\\s*\\*\\s*s5']},
 {'id': 'tmk4721-m499-spouse',
  'law': '4721',
  'article': 'Madde 499',
  'articleFile': 'madde-499.md',
  'statutePhrases': ['mirasın dörtte biri',
                     'mirasın yarısı',
                     'mirasın dörtte üçü',
                     'mirasın tamamı eşe kalır'],
  'leanFile': 'TrLaw/Codes/Tmk4721.lean',
  'leanPatterns': ['\\.firstZumre\\s*_\\s*=>\\s*⟨1,\\s*4⟩',
                   '\\.secondZumre\\s*_\\s*_\\s*=>\\s*⟨1,\\s*2⟩',
                   '\\.thirdZumre\\s*=>\\s*⟨3,\\s*4⟩',
                   '\\.noKin\\s*=>\\s*⟨1,\\s*1⟩']},
 {'id': 'tmk4721-m506-reserved',
  'law': '4721',
  'article': 'Madde 506',
  'articleFile': 'madde-506.md',
  'statutePhrases': ['altsoy için yasal miras payının yarısı',
                     'ana ve babadan her biri için yasal miras payının dörtte biri',
                     'yasal miras payının tamamı, diğer hâllerde yasal miras payının dörtte üçü'],
  'leanFile': 'TrLaw/Codes/Tmk4721.lean',
  'leanPatterns': ['Frac\\.mul\\s+kinLegal\\s+⟨1,\\s*2⟩',
                   'Frac\\.mul\\s+sideLegal\\s+⟨1,\\s*4⟩',
                   'Frac\\.mul\\s+legal\\s+⟨3,\\s*4⟩']},
 {'id': 'textreader-7201-m7a-verbatim',
  'law': '7201',
  'article': 'Madde 7/a (Metinden Degere)',
  'articleFile': 'madde-007-a.md',
  'statutePhrases': ['Elektronik yolla tebligat, muhatabın elektronik adresine ulaştığı tarihi '
                     'izleyen beşinci günün sonunda yapılmış sayılır.'],
  'leanFile': 'TrLaw/TextReader.lean',
  'leanPatterns': ['def\\s+clause7201M7a',
                   'izleyen beşinci günün sonunda yapılmış sayılır',
                   'theorem\\s+tebligat7201_text_matches_calculator']},
 {'id': 'textreader-iyuk2577-m7-verbatim',
  'law': '2577',
  'article': 'Madde 7/1 (Metinden Degere)',
  'articleFile': 'madde-007.md',
  'statutePhrases': ['Danıştayda ve idare mahkemelerinde altmış ve vergi mahkemelerinde otuz '
                     'gündür.'],
  'leanFile': 'TrLaw/TextReader.lean',
  'leanPatterns': ['def\\s+clauseIyukM7',
                   'idare mahkemelerinde altmış ve vergi mahkemelerinde otuz gündür',
                   'theorem\\s+iyuk2577_m7_text_matches_calculator']},
 {'id': 'infaz5275-m106-f4-f7-f9',
  'law': '5275',
  'article': 'Madde 106/4-7-9',
  'articleFile': 'madde-106.md',
  'statutePhrases': ['Çocuklar hakkında hükmedilen adlî para',
                     'Adlî para cezası yerine çektirilen hapis süresi üç yılı geçemez',
                     'bunun infazında koşullu salıverilme hükümleri uygulanmaz'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['\\|\\s*convertedFine\\s*\\(days\\s*:\\s*Nat\\)',
                   'theorem\\s+converted_fine_full_sentence_no_cr_no_ds',
                   'theorem\\s+converted_fine_child_disallowed']},
 {'id': 'infaz5275-m107-f2-f3',
  'law': '5275',
  'article': 'Madde 107/2-3',
  'articleFile': 'madde-107.md',
  'statutePhrases': ['cezalarının yarısını infaz kurumunda çektikleri takdirde',
                     'örgütün faaliyeti çerçevesinde işlenen suçlar ile Terörle Mücadele Kanunu '
                     'kapsamına giren suçlardan mahkûm olan çocuklar',
                     'Birden fazla süreli hapis cezasına mahkûmiyet hâlinde en fazla yirmisekiz'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['def\\s+ratioHalf\\s*:\\s*Ratio\\s*:=\\s*⟨1,\\s*2⟩',
                   'theorem\\s+ictima_general_respects_ceiling',
                   '28\\s*\\*\\s*daysPerYear']},
 {'id': 'infaz5275-m107-f5-7593',
  'law': '5275',
  'article': 'Madde 107/5 (7593/7)',
  'articleFile': 'madde-107.md',
  'statutePhrases': ['madde 81, 82 ve 83',
                     'madde 102 ve 103',
                     'madde 188',
                     'madde 220',
                     'onbeş yaşını dolduruncaya kadar infaz kurumunda geçirdiği bir gün, iki gün '
                     'olarak dikkate alınır'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['def\\s+dateLaw7593Effective\\s*:\\s*SimpleDate\\s*:=\\s*⟨2026,\\s*8,\\s*18⟩',
                   'def\\s+isExcludedFromLaw7593ChildCredit',
                   'theorem\\s+m104_2_3_not_excluded_from_7593_child_credit',
                   'theorem\\s+anomaly_2026_08_18_law7593_child_cliff']},
 {'id': 'infaz5275-m105a-f1-7550',
  'law': '5275',
  'article': 'Madde 105/A f.1 (7550/13)',
  'articleFile': 'madde-105-a.md',
  'statutePhrases': ['beş günden az olmamak üzere koşullu salıverilme tarihine kadar ceza infaz '
                     'kurumunda geçirmesi gereken sürenin en az onda birini'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['def\\s+dateLaw7550Effective\\s*:\\s*SimpleDate\\s*:=\\s*⟨2025,\\s*6,\\s*4⟩',
                   'ceilDiv\\s+allInPrisonPhys\\s+10',
                   'theorem\\s+law7550_floor_holds']},
 {'id': 'infaz5275-m108-f2-f3-7550',
  'law': '5275',
  'article': 'Madde 108/2-3 (7550/14)',
  'articleFile': 'madde-108.md',
  'statutePhrases': ['tekerrüre esas alınan cezanın en ağırından fazla olamaz',
                     'süreli hapis cezaları bakımından koşullu salıverilme oranı dörtte üç olarak '
                     'uygulanır'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['theorem\\s+m108_2_caps_first_recidivism',
                   'theorem\\s+anomaly_m108_2_recidivism_cap_jump',
                   'ratioThreeQuarters']},
 {'id': 'infaz5275-m108-f8-child-victim',
  'law': '5275',
  'article': 'Madde 108/8',
  'articleFile': 'madde-108.md',
  'statutePhrases': ['Çocuğa karşı işlenen bir suçtan dolayı ağırlaştırılmış müebbet hapis '
                     'cezasına veya müebbet hapis cezasına mahkûmiyet hâlinde birinci fıkradaki '
                     'koşullu salıverilme süreleri uygulanır',
                     'Ağırlaştırılmış müebbet hapis cezasının otuzdokuz yılının',
                     'Müebbet hapis cezasının otuzüç yılının'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['victimIsChild\\s*:\\s*Bool', 'theorem\\s+m108_8_child_victim_life_years']},
 {'id': 'tmk3713-m17-cr-bars',
  'law': '3713',
  'article': 'Madde 17/2-4',
  'articleFile': 'madde-017.md',
  'statutePhrases': ['firar veya ayaklanma suçundan mahkûm edilmiş bulunanlar ile disiplin cezası '
                     'olarak üç defa hücre hapsi cezası almış olanlar',
                     'hükümlerinin kesinleşme tarihinden sonra bu Kanunun kapsamına giren bir suçu '
                     'işlemeleri halinde, şartla salıverilmeden yararlanamazlar',
                     'müebbet ağır hapis cezasına dönüştürülen terör suçluları'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['terrorDisqualified\\s*:\\s*Bool',
                   'commutedFromDeathPenalty\\s*:\\s*Bool',
                   'theorem\\s+terror_3713_bars_cr']},
 {'id': 'infaz5275-gecici10-f6',
  'law': '5275',
  'article': 'Gecici Madde 10/6',
  'articleFile': 'gecici-madde-010.md',
  'statutePhrases': ['31/7/2023 tarihi ve öncesinde işlenmiş suçlar',
                     'en az üç ay açık ceza infaz kurumunda kalmış olmak şartıyla',
                     'üç yıl erken yararlandırılır'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['def\\s+dateGecici10Cutoff\\s*:\\s*SimpleDate\\s*:=\\s*⟨2023,\\s*7,\\s*31⟩',
                   'def\\s+isGecici10_6Eligible',
                   'inductive\\s+Gecici10Path',
                   'theorem\\s+anomaly_gecici6_vs_gecici10_scope_asymmetry']},
 {'id': 'tck5237-m58-f5-child-recid',
  'law': '5237',
  'article': 'Madde 58/5',
  'articleFile': 'madde-058.md',
  'statutePhrases': ['Fiili işlediği sırada onsekiz yaşını doldurmamış olan kişilerin işlediği '
                     'suçlar dolayısıyla tekerrür hükümleri uygulanmaz'],
  'leanFile': 'TrLaw/Codes/Infaz5275.lean',
  'leanPatterns': ['def\\s+effectiveRecidivism', 'theorem\\s+child_never_recidivist']},
 {'id': 'emeklilik5510-m28-step-ages',
  'law': '5510',
  'article': 'Madde 28/2-3-8',
  'articleFile': 'madde-028.md',
  'statutePhrases': ['7200 gün olarak uygulanır',
                     '1/1/2048 tarihinden itibaren ise kadın ve erkek için 65',
                     '65 yaşını geçmemek üzere üç yıl eklenmek',
                     'prim ödeme gün sayılarının dörtte biri'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+age5510M28Step',
                   'theorem\\s+m28_step_age_bounds',
                   'theorem\\s+care_child_bonus_female_only']},
 {'id': 'emeklilik5510-m53-total-majority',
  'law': '5510',
  'article': 'Madde 53/6',
  'articleFile': 'madde-053.md',
  'statutePhrases': ['en fazla sigortalılığın geçtiği sigortalılık hali',
                     'hizmet sürelerinin eşit olması'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+pickMajorityStatus',
                   'theorem\\s+status_strict_majority_wins',
                   'theorem\\s+law2829_1261_and_three_way_tie']},
 {'id': 'emeklilik5510-gecici4-6-4c-disability',
  'law': '5510',
  'article': 'Gecici Madde 4/6',
  'articleFile': 'gecici-madde-004.md',
  'statutePhrases': ['%50 ilâ %59 arasında olduğu anlaşılan sigortalılar, en az 5760',
                     '%40 ilâ %49 arasında olduğu anlaşılan sigortalılar, en az 6480'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['5760', '6480', 'theorem\\s+anomaly_disability_7538_gecici4_and_81a_3600']},
 {'id': 'emeklilik5510-gecici7-7-post2008-4c-borrow',
  'law': '5510',
  'article': 'Gecici Madde 7/7',
  'articleFile': 'gecici-madde-007.md',
  'statutePhrases': ['sigortalılığın başlangıç tarihinin geriye götürülmesini ve haklarında bu '
                     'Kanunun geçici maddelerinin uygulanmasını gerektirmez'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['gec77Blocked', 'theorem\\s+gecici7_7_blocks_post2008_4c_backshift']},
 {'id': 'emeklilik1479-gecici10-3-oct1999',
  'law': '1479',
  'article': 'Gecici Madde 10/3',
  'articleFile': 'gecici-madde-010.md',
  'statutePhrases': ['bu Kanunun yürürlüğe girdiği tarihi takip eden aybaşından itibaren',
                     '2 tam yıldan fazla, 4 tam yıl veya daha az süre içinde yerine getiren, '
                     'kadınlara 51',
                     '4 tam yıldan fazla, 6 tam yıl veya daha az süre içinde yerine getiren'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+age1479Gecici10Partial', '20011001', '20051001']},
 {'id': 'emeklilik5510-gecici9-1999-2008',
  'law': '5510',
  'article': 'Gecici Madde 9/1-3',
  'articleFile': 'gecici-madde-009.md',
  'statutePhrases': ['8/9/1999 tarihinden 30/4/2008 tarihine kadar ilk defa sigortalı sayılanlar',
                     '7000 gün',
                     '4500 gün',
                     '61 yaşını doldurması'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+date2008Apr30\\s*:\\s*SimpleDate\\s*:=\\s*⟨2008,\\s*4,\\s*30⟩',
                   'theorem\\s+anomaly_2008_apr30_statutory_overlap',
                   'theorem\\s+anomaly_gecici9_4b_vs_4c_partial_asymmetry']},
 {'id': 'emeklilik5510-gecici95-eyt',
  'law': '5510',
  'article': 'Gecici Madde 95 (7438/1 EYT)',
  'articleFile': 'gecici-madde-095.md',
  'statutePhrases': ['506 sayılı Kanunun geçici 81 inci maddesinin birinci fıkrasının (B) bendi',
                     '1479 sayılı Kanunun geçici 10 uncu maddesinin ikinci fıkrası',
                     'yaş dışındaki diğer şartları taşımaları halinde'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+dateEytEffective\\s*:\\s*SimpleDate\\s*:=\\s*⟨2023,\\s*3,\\s*3⟩',
                   'theorem\\s+eyt_removes_age_for_all_pre1999_full',
                   'theorem\\s+eyt_never_applies_to_partial']},
 {'id': 'emeklilik506-gecici81-table',
  'law': '506',
  'article': 'Gecici Madde 81 (A/B/C)',
  'articleFile': 'gecici-madde-081.md',
  'statutePhrases': ['23.5.2002 tarihinde', '5975 gün', '3600 gün'],
  'leanFile': 'TrLaw/Codes/Emeklilik5510.lean',
  'leanPatterns': ['def\\s+table506Gecici81AB',
                   'def\\s+age506Gecici81C',
                   'theorem\\s+table506_premium_bounds']},
 {'id': 'tmk4721-m497-m499-cousins',
  'law': '4721',
  'article': 'Madde 497/5 ve 499/3',
  'articleFile': 'madde-497.md',
  'statutePhrases': ['Sağ kalan eş varsa, büyük ana ve büyük babalardan birinin mirasbırakandan '
                     'önce ölmüş olması hâlinde, payı kendi çocuğuna',
                     'onların payları diğer tarafa geçer'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['def\\s+splitThirdZumre',
                   'theorem\\s+m499_3_cousins_excluded_when_spouse_alive']},
 {'id': 'tmk4721-m511-disinheritance',
  'law': '4721',
  'article': 'Madde 511',
  'articleFile': 'madde-511.md',
  'statutePhrases': ['mirasçılıktan çıkarılanın varsa altsoyuna, yoksa mirasbırakanın yasal '
                     'mirasçılarına kalır',
                     'o kimse mirasbırakandan önce ölmüş gibi saklı payını isteyebilir'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['theorem\\s+case_m511_disinherited_with_descendants_and_adopted']},
 {'id': 'tmk4721-m528-waiver',
  'law': '4721',
  'article': 'Madde 528/3',
  'articleFile': 'madde-528.md',
  'statutePhrases': ['Bir karşılık sağlanarak mirastan feragat, sözleşmede aksi öngörülmedikçe '
                     'feragat edenin altsoyu için de sonuç doğurur'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['theorem\\s+waived_for_value_cuts_descendants_unlike_renunciation',
                   'theorem\\s+case_m613_renunciation_vs_m528_waiver_divergence']},
 {'id': 'tmk4721-m570-tenkis-order',
  'law': '4721',
  'article': 'Madde 570',
  'articleFile': 'madde-570.md',
  'statutePhrases': ['önce ölüme bağlı tasarruflardan; bu yetmezse, en yeni tarihlisinden en '
                     'eskisine doğru geriye gidilmek üzere sağlararası kazandırmalardan yapılır',
                     'Kamu tüzel kişileri ile kamuya yararlı dernek ve vakıflara yapılan ölüme '
                     'bağlı tasarruflar ve sağlararası kazandırmalar en son sırada tenkis edilir'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['theorem\\s+tenkis_exact_total_abated',
                   'theorem\\s+tenkis_wills_before_gifts',
                   'theorem\\s+tenkis_public_charity_last',
                   'theorem\\s+case_m570_four_tier_order']},
 {'id': 'tmk4721-m507-estate-debts',
  'law': '4721',
  'article': 'Madde 507',
  'articleFile': 'madde-507.md',
  'statutePhrases': ['Tasarruf edilebilir kısım, terekenin mirasbırakanın ölümü günündeki durumuna '
                     'göre hesaplanır',
                     'mirasbırakanın borçları, cenaze giderleri'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['theorem\\s+tenkis_zero_when_no_reserved_heirs',
                   'theorem\\s+case_m505_no_reserved_and_m507_debt_offset']},
 {'id': 'tmk4721-m612-insolvency',
  'law': '4721',
  'article': 'Madde 612',
  'articleFile': 'madde-612.md',
  'statutePhrases': ['En yakın yasal mirasçıların tamamı tarafından reddolunan miras, sulh '
                     'mahkemesince iflâs hükümlerine göre tasfiye edilir',
                     'Tasfiye sonunda arta kalan değerler, mirası reddetmemişler gibi hak '
                     'sahiplerine verilir'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['def\\s+isAllFirstZumreNearestRenounced',
                   'def\\s+isAllSecondZumreNearestRenounced',
                   'theorem\\s+case_m612_all_nearest_renounce_insolvency']},
 {'id': 'tmk4721-m613-renunciation-spouse',
  'law': '4721',
  'article': 'Madde 613',
  'articleFile': 'madde-613.md',
  'statutePhrases': ['Altsoyun tamamının mirası reddetmesi hâlinde, bunların payı sağ kalan eşe '
                     'geçer'],
  'leanFile': 'TrLaw/Codes/MirasTenkis4721.lean',
  'leanPatterns': ['theorem\\s+m613_all_descendants_renounce_goes_to_spouse']},
 {'id': 'is4857-m31-exceptions',
  'law': '4857',
  'article': 'Madde 31',
  'articleFile': 'madde-031.md',
  'statutePhrases': ['Muvazzaf askerlik ödevi dışında',
                     'iki ay sonra',
                     'en az bir yıl çalışmış olması şarttır',
                     'her fazla yıl için, ayrıca iki gün eklenir',
                     'doksan günü geçemez',
                     'özel kanunların bu husustaki hükümleri saklıdır',
                     'Kanundan doğan başka bir sebebe dayanılarak',
                     'bu madde hükümleri uygulanmaz',
                     'iki ay içinde işe girmek istedikleri takdirde',
                     'boş yer varsa derhal, yoksa boşalacak ilk işe başka isteklilere tercih',
                     'üç aylık ücret tutarında tazminat öder'],
  'leanFile': 'TrLaw/Codes/IsKanunuM31Istisna.lean',
  'leanPatterns': ['def\\s+calendarTwoMonthDays',
                   'def\\s+evalRehireF4',
                   'def\\s+evalM31',
                   'theorem\\s+m31_waiting_days_bounds_and_cap',
                   'theorem\\s+m31_fixed_term_expiry_disables_entire_article',
                   'theorem\\s+m31_rehire_priority_and_kurus_precision']},
 {'id': 'gvk193-m23-b18-min-wage-exemption',
  'law': '193',
  'article': 'Madde 23/18 (7349/2 md.)',
  'articleFile': 'madde-023.md',
  'statutePhrases': ['7349/2 md.',
                     'istisna kapsamındaki tutarlar da dikkate alınarak belirlenir',
                     'istisna tutara isabet eden kısım düşülmek suretiyle hesaplanır',
                     'aylık asgari ücret üzerinden hesaplanması gereken vergiyi aşamaz',
                     'sadece en yüksek olan ücrete uygulanır'],
  'leanFile': 'TrLaw/Codes/Gvk193.lean',
  'leanPatterns': ['def\\s+minWageAnnualBase2025\\s*:\\s*Nat\\s*:=\\s*265256',
                   'def\\s+minWageAnnualBase2026\\s*:\\s*Nat\\s*:=\\s*336906',
                   'def\\s+computeWageTaxPayable',
                   'theorem\\s+wage_tax_zero_up_to_min_wage',
                   'theorem\\s+wage_exemption_capped_at_min_wage_tax',
                   'theorem\\s+m23_18_bracket_inclusion_ge_naive_deduction_bp']},
 {'id': 'tck5237-m31-f4-catalog-offense',
  'law': '5237',
  'article': 'Madde 31/4 katalog suc siniri',
  'articleFile': 'madde-031.md',
  'statutePhrases': ['kasten öldürme (madde 81, 82)',
                     'neticesi sebebiyle ağırlaşmış yaralama (madde 87, fıkra 2 ve 4)'],
  'leanFile': 'TrLaw/Codes/Tck5237.lean',
  'leanPatterns': ['inductive\\s+Tck31OffenseCategory',
                   'def\\s+isM31F4CatalogOffense',
                   'theorem\\s+tck31_non_catalog_offense_blocks_f4_12to15',
                   'theorem\\s+tck31_non_catalog_offense_blocks_f4_15to18']}]

def norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip().casefold()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        if block_depth > 0:
            if src[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue
        if src[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i] == '"':
            in_string = True
        out.append(src[i])
        i += 1
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--archive-dir", type=Path, default=None, help="Opsiyonel yerel kanun arsivi klasoru.")
    args = parser.parse_args()

    failures: list[str] = []
    for anc in ANCHORS:
        lean_path = LEAN_DIR / anc["leanFile"]
        code = strip_lean_comments(lean_path.read_text(encoding="utf-8")) if lean_path.exists() else ""
        missing = [p for p in anc["leanPatterns"] if not re.search(p, code, flags=re.S)]
        if missing:
            failures.append(f"Lean anchor mismatch: {anc['id']} ({missing})")

        if args.archive_dir is not None:
            dirs = [d for d in args.archive_dir.glob(f"{anc['law']}-*") if d.is_dir()]
            if not dirs:
                failures.append(f"Archive law missing: {anc['law']}")
                continue
            art_path = dirs[0] / "articles" / anc["articleFile"]
            if not art_path.exists():
                failures.append(f"Archive article missing: {art_path}")
                continue
            art_text = norm_ws(art_path.read_text(encoding="utf-8"))
            miss_st = [ph for ph in anc["statutePhrases"] if norm_ws(ph) not in art_text]
            if miss_st:
                failures.append(f"Statute text mismatch: {anc['id']} ({miss_st})")

    if failures:
        for f in failures:
            print(f"FAIL: {f}", file=sys.stderr)
        return 1

    mode = "Lean + archive" if args.archive_dir else "Lean code only"
    print(f"OK: {len(ANCHORS)}/{len(ANCHORS)} statute anchors verified ({mode}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

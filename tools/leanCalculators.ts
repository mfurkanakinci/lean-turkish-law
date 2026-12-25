import type { TemporalAdv046Case } from '../types';

export interface SimpleDate {
  year: number;
  month: number;
  day: number;
}

const GUN_ADLARI = ['Pazar', 'Pazartesi', 'Salı', 'Çarşamba', 'Perşembe', 'Cuma', 'Cumartesi'];
const AY_ADLARI = [
  '',
  'Ocak',
  'Şubat',
  'Mart',
  'Nisan',
  'Mayıs',
  'Haziran',
  'Temmuz',
  'Ağustos',
  'Eylül',
  'Ekim',
  'Kasım',
  'Aralık',
];

export function isLeapYear(y: number): boolean {
  return (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
}

export function daysInMonth(y: number, m: number): number {
  switch (m) {
    case 1:
    case 3:
    case 5:
    case 7:
    case 8:
    case 10:
    case 12:
      return 31;
    case 4:
    case 6:
    case 9:
    case 11:
      return 30;
    case 2:
      return isLeapYear(y) ? 29 : 28;
    default:
      return 30;
  }
}

export function nextDay(d: SimpleDate): SimpleDate {
  const dim = daysInMonth(d.year, d.month);
  if (d.day < dim) return { year: d.year, month: d.month, day: d.day + 1 };
  if (d.month < 12) return { year: d.year, month: d.month + 1, day: 1 };
  return { year: d.year + 1, month: 1, day: 1 };
}

export function addDays(d: SimpleDate, count: number): SimpleDate {
  if (count < 0) {
    const date = new Date(Date.UTC(d.year, d.month - 1, d.day + count));
    return { year: date.getUTCFullYear(), month: date.getUTCMonth() + 1, day: date.getUTCDate() };
  }
  let cur = { ...d };
  for (let i = 0; i < count; i += 1) {
    cur = nextDay(cur);
  }
  return cur;
}

function leapYearsBefore(y: number): number {
  const p = y - 1;
  return Math.floor(p / 4) - Math.floor(p / 100) + Math.floor(p / 400);
}

function daysBeforeYear(y: number): number {
  if (y <= 1970) return 0;
  return (y - 1970) * 365 + (leapYearsBefore(y) - leapYearsBefore(1970));
}

function daysBeforeMonth(y: number, m: number): number {
  const leap = isLeapYear(y) ? 1 : 0;
  const tbl = [
    0,
    0,
    31,
    59 + leap,
    90 + leap,
    120 + leap,
    151 + leap,
    181 + leap,
    212 + leap,
    243 + leap,
    273 + leap,
    304 + leap,
    334 + leap,
  ];
  return tbl[m] ?? 365 + leap;
}

export function toEpochDay(d: SimpleDate): number {
  return daysBeforeYear(d.year) + daysBeforeMonth(d.year, d.month) + (d.day - 1);
}

export function fromIsoDate(iso: string): SimpleDate {
  const [ys, ms, ds] = iso.split('-');
  const year = Math.max(1970, Number(ys) || 2026);
  const month = Math.min(12, Math.max(1, Number(ms) || 1));
  const maxD = daysInMonth(year, month);
  const day = Math.min(maxD, Math.max(1, Number(ds) || 1));
  return { year, month, day };
}

export function toIsoDate(d: SimpleDate): string {
  const pad = (n: number) => (n < 10 ? `0${n}` : `${n}`);
  return `${d.year}-${pad(d.month)}-${pad(d.day)}`;
}

export function dayOfWeek(d: SimpleDate): number {
  return (toEpochDay(d) + 4) % 7;
}

export function dayOfWeekName(d: SimpleDate): string {
  return GUN_ADLARI[dayOfWeek(d)] ?? 'Pazartesi';
}

export function formatTrDate(d: SimpleDate, withDayName = true): string {
  const base = `${d.day} ${AY_ADLARI[d.month]} ${d.year}`;
  return withDayName ? `${base} ${dayOfWeekName(d)}` : base;
}

export function isWeekend(d: SimpleDate): boolean {
  const dow = dayOfWeek(d);
  return dow === 0 || dow === 6;
}

export function inJudicialRecess(d: SimpleDate): boolean {
  return (d.month === 7 && d.day >= 20) || (d.month === 8 && d.day <= 31);
}

// ---------------------------------------------------------------------------
// 2429 sayılı Ulusal Bayram ve Genel Tatiller Hakkında Kanun Takvimi
// (TrLaw/Codes/Tatiller2429.lean ile birebir aynı 2020-2035 Diyanet tablosu)
// ---------------------------------------------------------------------------

export type HolidayKind2429 = 'fixed' | 'religious' | 'halfDayEve';

export const RELIGIOUS_CALENDAR_MIN_YEAR = 2020;
export const RELIGIOUS_CALENDAR_MAX_YEAR = 2035;

export function inReligiousCalendarRange(d: SimpleDate): boolean {
  return d.year >= RELIGIOUS_CALENDAR_MIN_YEAR && d.year <= RELIGIOUS_CALENDAR_MAX_YEAR;
}

export function fixedHolidayName(d: SimpleDate): string | null {
  if (d.month === 1 && d.day === 1) return '1 Ocak Yılbaşı (2429 m.2/C)';
  if (d.month === 4 && d.day === 23) return '23 Nisan Ulusal Egemenlik ve Çocuk Bayramı (2429 m.2/A)';
  // 1 Mayıs 5892 sayılı Kanunla 2009'dan, 15 Temmuz 6752 sayılı Kanunla 2017'den itibaren tatildir.
  if (d.month === 5 && d.day === 1 && d.year >= 2009) return '1 Mayıs Emek ve Dayanışma Günü (2429 m.2/C)';
  if (d.month === 5 && d.day === 19) return '19 Mayıs Atatürk\'ü Anma, Gençlik ve Spor Bayramı (2429 m.2/A)';
  if (d.month === 7 && d.day === 15 && d.year >= 2017) return '15 Temmuz Demokrasi ve Milli Birlik Günü (2429 m.2/C)';
  if (d.month === 8 && d.day === 30) return '30 Ağustos Zafer Bayramı (2429 m.2/A)';
  if (d.month === 10 && d.day === 29) return '29 Ekim Cumhuriyet Bayramı (2429 m.1)';
  if (d.year === 1999 && d.month === 12 && d.day === 31) return '31 Aralık 1999 (2429 geçici m.1)';
  return null;
}

/**
 * 2020-2035 Türkiye Diyanet takvimi Ramazan Bayramı (3 gün) ve Kurban Bayramı (4 gün).
 * 2033 Miladi yılında iki Ramazan Bayramı yer alır (2-4 Ocak ve 23-25 Aralık).
 */
const RELIGIOUS_HOLIDAYS_2020_2035: Record<string, string> = {
  // 2020
  '2020-05-24': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2020-05-25': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2020-05-26': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2020-07-31': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2020-08-01': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2020-08-02': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2020-08-03': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2021
  '2021-05-13': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2021-05-14': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2021-05-15': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2021-07-20': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2021-07-21': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2021-07-22': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2021-07-23': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2022
  '2022-05-02': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2022-05-03': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2022-05-04': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2022-07-09': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2022-07-10': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2022-07-11': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2022-07-12': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2023
  '2023-04-21': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2023-04-22': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2023-04-23': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2023-06-28': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2023-06-29': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2023-06-30': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2023-07-01': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2024
  '2024-04-10': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2024-04-11': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2024-04-12': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2024-06-16': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2024-06-17': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2024-06-18': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2024-06-19': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2025
  '2025-03-30': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2025-03-31': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2025-04-01': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2025-06-06': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2025-06-07': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2025-06-08': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2025-06-09': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2026
  '2026-03-20': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2026-03-21': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2026-03-22': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2026-05-27': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2026-05-28': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2026-05-29': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2026-05-30': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2027
  '2027-03-09': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2027-03-10': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2027-03-11': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2027-05-16': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2027-05-17': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2027-05-18': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2027-05-19': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2028
  '2028-02-26': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2028-02-27': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2028-02-28': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2028-05-05': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2028-05-06': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2028-05-07': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2028-05-08': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2029
  '2029-02-14': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2029-02-15': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2029-02-16': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2029-04-24': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2029-04-25': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2029-04-26': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2029-04-27': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2030
  '2030-02-04': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2030-02-05': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2030-02-06': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2030-04-13': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2030-04-14': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2030-04-15': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2030-04-16': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2031
  '2031-01-24': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2031-01-25': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2031-01-26': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2031-04-02': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2031-04-03': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2031-04-04': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2031-04-05': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2032
  '2032-01-14': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2032-01-15': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2032-01-16': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  '2032-03-22': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2032-03-23': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2032-03-24': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2032-03-25': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  // 2033 (Çift Ramazan Bayramı yılı)
  '2033-01-02': 'Ramazan Bayramı 1. Günü (H.1454 - 2429 m.2/B)',
  '2033-01-03': 'Ramazan Bayramı 2. Günü (H.1454 - 2429 m.2/B)',
  '2033-01-04': 'Ramazan Bayramı 3. Günü (H.1454 - 2429 m.2/B)',
  '2033-03-11': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2033-03-12': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2033-03-13': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2033-03-14': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  '2033-12-23': 'Ramazan Bayramı 1. Günü (H.1455 - 2429 m.2/B)',
  '2033-12-24': 'Ramazan Bayramı 2. Günü (H.1455 - 2429 m.2/B)',
  '2033-12-25': 'Ramazan Bayramı 3. Günü (H.1455 - 2429 m.2/B)',
  // 2034
  '2034-03-01': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2034-03-02': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2034-03-03': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2034-03-04': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  '2034-12-12': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2034-12-13': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2034-12-14': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
  // 2035
  '2035-02-18': 'Kurban Bayramı 1. Günü (2429 m.2/B)',
  '2035-02-19': 'Kurban Bayramı 2. Günü (2429 m.2/B)',
  '2035-02-20': 'Kurban Bayramı 3. Günü (2429 m.2/B)',
  '2035-02-21': 'Kurban Bayramı 4. Günü (2429 m.2/B)',
  '2035-12-01': 'Ramazan Bayramı 1. Günü (2429 m.2/B)',
  '2035-12-02': 'Ramazan Bayramı 2. Günü (2429 m.2/B)',
  '2035-12-03': 'Ramazan Bayramı 3. Günü (2429 m.2/B)',
};

/**
 * 2429 sayılı Kanun saat 13.00'ten itibaren yarım gün resmi tatil olan dini bayram arefeleri (2020-2035).
 */
const RELIGIOUS_EVES_2020_2035: Record<string, string> = {
  // Ramazan Arefeleri
  '2020-05-23': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2021-05-12': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2022-05-01': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2023-04-20': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2024-04-09': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2025-03-29': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2026-03-19': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2027-03-08': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2028-02-25': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2029-02-13': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2030-02-03': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2031-01-23': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2032-01-13': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2033-01-01': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, H.1454 - 2429 m.2/B)',
  '2033-12-22': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, H.1455 - 2429 m.2/B)',
  '2034-12-11': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2035-11-30': 'Ramazan Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  // Kurban Arefeleri
  '2020-07-30': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2021-07-19': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2022-07-08': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2023-06-27': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2024-06-15': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2025-06-05': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2026-05-26': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2027-05-15': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2028-05-04': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2029-04-23': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2030-04-12': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2031-04-01': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2032-03-21': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2033-03-10': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2034-02-28': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
  '2035-02-17': 'Kurban Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.2/B)',
};

export function religiousHolidayName(d: SimpleDate): string | null {
  return RELIGIOUS_HOLIDAYS_2020_2035[toIsoDate(d)] ?? null;
}

export function halfDayEveName(d: SimpleDate): string | null {
  if (d.month === 10 && d.day === 28) {
    return '28 Ekim Cumhuriyet Bayramı Arefesi (13.00\'ten itibaren resmi tatil, 2429 m.1)';
  }
  return RELIGIOUS_EVES_2020_2035[toIsoDate(d)] ?? null;
}

export function holidayKind2429(d: SimpleDate): HolidayKind2429 | null {
  if (fixedHolidayName(d) !== null) return 'fixed';
  if (religiousHolidayName(d) !== null) return 'religious';
  if (halfDayEveName(d) !== null) return 'halfDayEve';
  return null;
}

export function isResmiTatil2429(d: SimpleDate): boolean {
  return holidayKind2429(d) !== null;
}

export interface SkippedHolidayDay {
  date: SimpleDate;
  dateIso: string;
  formattedDate: string;
  reason: string;
  tag: 'arefe' | 'dini_bayram' | 'sabit_tatil' | 'hafta_sonu';
}

export function nonWorkingDayInfo(
  d: SimpleDate,
  apply2429Calendar = true,
  extraHolidaysSet?: Set<string>,
  eveRolls = false,
): { reason: string; tag: SkippedHolidayDay['tag'] } | null {
  const fixed = apply2429Calendar ? fixedHolidayName(d) : null;
  const religious = apply2429Calendar ? religiousHolidayName(d) : null;
  const eve = apply2429Calendar ? halfDayEveName(d) : null;
  const wk = isWeekend(d);
  const isExtra = extraHolidaysSet ? extraHolidaysSet.has(toIsoDate(d)) : false;

  const parts: string[] = [];
  if (fixed) parts.push(fixed);
  if (religious) parts.push(religious);
  if (eve) parts.push(eve);
  if (wk) parts.push(`Hafta sonu (${dayOfWeekName(d)})`);
  if (isExtra) parts.push('Kanunla ek tatil');

  // Yarım gün arefe varsayılan okumada süre son günü olabilir (Lean `EveRule.noRoll`).
  if (!(fixed || religious || wk || isExtra || (eveRolls && eve))) return null;

  const tag: SkippedHolidayDay['tag'] = eve
    ? 'arefe'
    : religious
      ? 'dini_bayram'
      : fixed || isExtra
        ? 'sabit_tatil'
        : 'hafta_sonu';

  return { reason: parts.join(' + '), tag };
}

/**
 * Tatiller2429.lean içindeki `nextBusinessDay`, `explainExtension` ve `nextBusinessDayLoopCovered`
 * karşılığı (yakıt 14 + ek tatil sayısı). `extraHolidaysIso` yalnız kanunla ek tatil içindir;
 * idari izin günü verilmez.
 */
export function rollForwardWith2429(
  start: SimpleDate,
  apply2429Calendar = true,
  extraHolidaysIso: string[] = [],
  eveRolls = false,
): {
  finalDate: SimpleDate;
  shiftDays: number;
  skippedDays: SkippedHolidayDay[];
  naturalSummary: string | null;
  religiousCalendarVerified: boolean;
} {
  let cur = { ...start };
  const skippedDays: SkippedHolidayDay[] = [];
  const extraSet = extraHolidaysIso.length > 0 ? new Set(extraHolidaysIso) : undefined;
  let religiousCalendarVerified = true;

  for (let fuel = 0; fuel < 14 + extraHolidaysIso.length; fuel += 1) {
    if (!inReligiousCalendarRange(cur)) {
      religiousCalendarVerified = false;
    }
    const info = nonWorkingDayInfo(cur, apply2429Calendar, extraSet, eveRolls);
    if (!info) break;
    skippedDays.push({
      date: { ...cur },
      dateIso: toIsoDate(cur),
      formattedDate: formatTrDate(cur),
      reason: info.reason,
      tag: info.tag,
    });
    cur = nextDay(cur);
  }
  if (!inReligiousCalendarRange(cur)) {
    religiousCalendarVerified = false;
  }

  if (skippedDays.length === 0) {
    return { finalDate: cur, shiftDays: 0, skippedDays, naturalSummary: null, religiousCalendarVerified };
  }

  // Hukukçular için akıcı Türkçe uzama özeti cümlesi üret
  const summarySegments: string[] = [];
  let i = 0;
  while (i < skippedDays.length) {
    const item = skippedDays[i];
    const isRamazanDay = item.reason.includes('Ramazan Bayramı') && !item.reason.includes('Arefesi');
    const isKurbanDay = item.reason.includes('Kurban Bayramı') && !item.reason.includes('Arefesi');

    if (isRamazanDay || isKurbanDay) {
      const festLabel = isRamazanDay ? 'Ramazan Bayramı' : 'Kurban Bayramı';
      let j = i;
      while (
        j + 1 < skippedDays.length &&
        skippedDays[j + 1].reason.includes(festLabel) &&
        !skippedDays[j + 1].reason.includes('Arefesi')
      ) {
        j += 1;
      }
      const firstD = skippedDays[i].date;
      const lastD = skippedDays[j].date;
      if (i === j) {
        summarySegments.push(`${formatTrDate(firstD, false)} ${festLabel}`);
      } else if (firstD.month === lastD.month) {
        summarySegments.push(`${firstD.day}-${lastD.day} ${AY_ADLARI[firstD.month]} ${firstD.year} ${festLabel}`);
      } else {
        summarySegments.push(`${formatTrDate(firstD, false)} - ${formatTrDate(lastD, false)} ${festLabel}`);
      }
      i = j + 1;
      continue;
    }

    if (item.reason.includes('Arefesi')) {
      const cleanEve = item.reason.split(' (')[0];
      summarySegments.push(`${formatTrDate(item.date, false)} ${cleanEve} (13.00'ten itibaren resmi tatil)`);
    } else if (item.tag === 'sabit_tatil') {
      const cleanFix = item.reason.split(' (')[0];
      summarySegments.push(cleanFix);
    } else {
      summarySegments.push(`${formatTrDate(item.date)}`);
    }
    i += 1;
  }

  const joined =
    summarySegments.length === 1
      ? summarySegments[0]
      : `${summarySegments.slice(0, -1).join(', ')} ve ${summarySegments[summarySegments.length - 1]}`;

  const naturalSummary = `${joined} nedeniyle son başvuru günü ${formatTrDate(cur)} mesai saati bitimine (+${skippedDays.length} gün) uzadı.`;

  return {
    finalDate: cur,
    shiftDays: skippedDays.length,
    skippedDays,
    naturalSummary,
    religiousCalendarVerified,
  };
}

/** Varsayılan son gün yarım gün arefeyse, arefeyi tatil sayan okumadaki son gün. */
export function halfDayEveRollAlternative(d: SimpleDate, extraHolidaysIso: string[] = []): SimpleDate | null {
  const r = rollForwardWith2429(d, true, extraHolidaysIso).finalDate;
  return halfDayEveName(r) !== null ? rollForwardWith2429(r, true, extraHolidaysIso, true).finalDate : null;
}

/** 7226 geçici m.1 durma penceresiyle (13.03.2020 - 15.06.2020) örtüşme; durma hesaplanmaz. */
export function overlapsSuspension7226(start: SimpleDate, finalDate: SimpleDate): boolean {
  return (
    toEpochDay(start) <= toEpochDay({ year: 2020, month: 6, day: 15 }) &&
    toEpochDay({ year: 2020, month: 3, day: 13 }) <= toEpochDay(finalDate)
  );
}

/** Hmk6100.hmkLatestReadingDeadline karşılığı (HGK 8 Eylül, kaydırma sonrası adli tatil ve
    yarım gün arefeyi tatil sayan okuma). */
export function hmkLatestReadingDeadline(raw: SimpleDate, subject: boolean, extraHolidaysIso: string[] = []): SimpleDate {
  const rolled = rollForwardWith2429(raw, true, extraHolidaysIso, true).finalDate;
  if (subject && (inJudicialRecess(raw) || inJudicialRecess(rolled))) {
    return rollForwardWith2429({ year: raw.year, month: 9, day: 8 }, true, extraHolidaysIso, true).finalDate;
  }
  return rolled;
}

export type DeadlineRegime = 'iyuk' | 'hmk';
export type IyukSuitKind = 'idareDanistay' | 'vergi' | 'ozel' | 'ivedi' | 'merkeziSinav' | 'ozelOtherStatute';
export type IyukFlowMode = 'dogrudan' | 'm10_sukut' | 'm11_ust_makam';
export type HmkKind =
  | 'cevapSuresi'
  | 'istinafBasvurusu'
  | 'temyizBasvurusu'
  | 'ihtiyatiTedbirItiraz'
  | 'ozelGun'
  | 'hmkKanuniGun';
/** HMK m.103 iş sınıfı: m.103'te sayılmayan / sayılan / bilinmiyor. */
export type HmkRecessClass = 'notListed' | 'exempt' | 'unknown';

export interface DeadlineStep {
  rule: string;
  dateLabel: string;
  detail: string;
  tone: 'neutral' | 'blue' | 'yellow' | 'green';
}

export interface DeadlineResult {
  finalDate: SimpleDate;
  finalIso: string;
  finalFormatted: string;
  totalCalendarDays: number;
  recessApplied: boolean;
  holidayShiftDays: number;
  skippedDays: SkippedHolidayDay[];
  extensionExplanation: string | null;
  religiousCalendarVerified: boolean;
  calendarCoverageNote?: string;
  /** Adli tatil / ara verme okumalarının verdiği daha geç son gün. */
  recessAlternativeIso?: string;
  /** Yarım gün arefeyi tatil sayan okumadaki son gün. */
  eveAlternativeIso?: string;
  /** İş m.103 kapsamındaysa (HMK) geçerli uzamasız son gün veya tersi durumda uzamalı son gün. */
  m103ExemptIso?: string;
  ordinaryRecessIso?: string;
  /** İYUK m.10/m.11 30 günlük cevap süresi tatilde uzarsa oluşan son gün. */
  answerWindowAlternativeIso?: string;
  /** Süre 2020 durma dönemiyle (7226) örtüşüyor; durma hesaplanmadı. */
  suspensionPeriodNotComputed?: boolean;
  steps: DeadlineStep[];
  leanExpr: string;
}

const OUT_OF_CALENDAR_NOTE =
  'Bu hesaptaki ham son gün veya iş gününe kaydırma sırasında taranan günler 2020-2035 Diyanet dini tatil tablosu dışına çıkıyor. Gösterilen tarih yalnız sabit resmi tatiller ve hafta sonlarına göre üretilmiş teyitsiz bir geçici tarihtir, dini bayram ve arefe günleri doğrulanmadı.';

export function calculateProceduralDeadline(params: {
  regime: DeadlineRegime;
  startDateIso: string;
  iyukSuit: IyukSuitKind;
  iyukCustomDays: number;
  iyukFlow: IyukFlowMode;
  iyukElapsedBeforeAppeal: number;
  includeNationalHolidays?: boolean;
  extraHolidaysIso?: string[];
  hmkKind: HmkKind;
  hmkCustomDays?: number;
  hmkRecessClass?: HmkRecessClass;
  /** İYUK: 30 günlük cevap süresinin son günü tatilde uzar okuması. */
  iyukRollAnswerWindow?: boolean;
  /** İYUK m.11: 30 gün içinde tebliğ edilen açık ret; süre bu tebliğden işler. */
  iyukRefusalNotificationDateIso?: string;
}): DeadlineResult {
  const start = fromIsoDate(params.startDateIso);
  const steps: DeadlineStep[] = [];
  const apply2429 = params.includeNationalHolidays !== false;
  const extraHolidaysIso = params.extraHolidaysIso ?? [];

  if (params.regime === 'iyuk') {
    if (!['dogrudan', 'm10_sukut', 'm11_ust_makam'].includes(params.iyukFlow)) {
      throw new RangeError(`Tanınmayan İYUK akışı: ${String(params.iyukFlow)}`);
    }
    if (params.iyukRefusalNotificationDateIso && params.iyukFlow !== 'm11_ust_makam') {
      throw new RangeError('Açık ret tebliğ tarihi yalnız İYUK m.11 akışında kullanılır.');
    }
    const suitBase =
      params.iyukSuit === 'merkeziSinav'
        ? 10
        : params.iyukSuit === 'idareDanistay'
        ? 60
        : params.iyukSuit === 'vergi' || params.iyukSuit === 'ivedi'
          ? 30
          : Math.max(1, Math.min(365, Math.round(params.iyukCustomDays || 30)));
    // m.8/3 "bu Kanunda yazılı süreler": başka kanundaki sürede varsayılan uzamasız (erken) tarih.
    const subjectM83 = params.iyukSuit !== 'ozelOtherStatute';
    const windowEnd = (app: SimpleDate, roll: boolean): SimpleDate =>
      roll ? rollForwardWith2429(addDays(app, 30), apply2429, extraHolidaysIso).finalDate : addDays(app, 30);

    let countOrigin = start;
    let effectiveDays = suitBase;

    if (params.iyukFlow === 'dogrudan') {
      steps.push({
        rule: 'İYUK m.8/1 Sürenin Başlaması',
        dateLabel: formatTrDate(start),
        detail: `Tebliğ tarihi esas alındı. Süre tebliği izleyen günden (${formatTrDate(nextDay(start), false)}) itibaren ${suitBase} takvim günü olarak işler.`,
        tone: 'neutral',
      });
    } else if (params.iyukFlow === 'm10_sukut') {
      countOrigin = windowEnd(start, params.iyukRollAnswerWindow === true);
      steps.push({
        rule: 'İYUK m.10/2 Zımni Ret Süresi (30 Gün)',
        dateLabel: formatTrDate(countOrigin),
        detail: `${formatTrDate(start, false)} tarihli idari başvuruya 30 gün içinde cevap verilmediğinde istek reddedilmiş sayılır ve ${suitBase} günlük dava açma süresi başlar.`,
        tone: 'blue',
      });
    } else {
      const elapsed = params.iyukElapsedBeforeAppeal;
      if (params.iyukSuit === 'ivedi') {
        throw new RangeError('İvedi yargılama usulünde İYUK m.11 uygulanmaz (m.20/A/2-b).');
      }
      if (params.iyukSuit === 'merkeziSinav') {
        throw new RangeError('Merkezi sınav davalarında İYUK m.11 uygulanmaz (m.20/B/1-b).');
      }
      if (!Number.isInteger(elapsed) || elapsed < 0 || elapsed >= suitBase) {
        throw new RangeError('Geçen gün sayısı dava süresinden küçük ve negatif olmayan bir tam sayı olmalı.');
      }
      effectiveDays = suitBase - elapsed;
      const silentEnd = windowEnd(start, params.iyukRollAnswerWindow === true);
      const refusal = params.iyukRefusalNotificationDateIso
        ? fromIsoDate(params.iyukRefusalNotificationDateIso)
        : null;
      if (refusal && toEpochDay(refusal) < toEpochDay(start)) {
        throw new RangeError('Açık ret tebliği başvurudan önce olamaz.');
      }
      const explicit = refusal !== null && toEpochDay(refusal) <= toEpochDay(silentEnd);
      countOrigin = explicit ? refusal : silentEnd;
      steps.push({
        rule: 'İYUK m.11 Üst Makama Başvuru ve Kalan Süre',
        dateLabel: formatTrDate(countOrigin),
        detail: `Başvurudan önce ${elapsed} gün işlemişti. ${explicit ? 'Açık ret tebliğinden' : 'Zımni retten'} (${formatTrDate(countOrigin, false)}) sonra kalan ${effectiveDays} gün işler (${elapsed} + ${effectiveDays} = ${suitBase} gün).${explicit ? '' : ' 30 gün içinde açık ret tebliğ edildiyse süre o tebliğden işler ve son gün daha erken olur.'}`,
        tone: 'blue',
      });
    }

    const rawEnd = addDays(countOrigin, effectiveDays);
    steps.push({
      rule: 'İYUK m.7 Takvim Hesabı Sonu',
      dateLabel: formatTrDate(rawEnd),
      detail: `${effectiveDays} takvim günü sayıldığında tatil kontrolü öncesi ham bitiş günü belirlendi.`,
      tone: 'neutral',
    });

    let afterRecess = rawEnd;
    let recessApplied = false;
    if (subjectM83 && inJudicialRecess(rawEnd)) {
      recessApplied = true;
      afterRecess = { year: rawEnd.year, month: 9, day: 7 };
      steps.push({
        rule: 'İYUK m.61/1 ve m.8/3 Adli Tatil (Çalışmaya Ara Verme) Uzaması',
        dateLabel: formatTrDate(afterRecess),
        detail: 'Sürenin son günü 20 Temmuz - 31 Ağustos çalışmaya ara verme dönemine rastladığından süre 31 Ağustos\'u izleyen günden itibaren 7 gün (7 Eylül) uzamış sayıldı.',
        tone: 'yellow',
      });
    }

    const ext = rollForwardWith2429(afterRecess, apply2429, extraHolidaysIso);
    const cur = ext.finalDate;
    const religiousCalendarVerified =
      inReligiousCalendarRange(rawEnd) &&
      inReligiousCalendarRange(afterRecess) &&
      ext.religiousCalendarVerified;

    if (ext.shiftDays > 0 && ext.naturalSummary) {
      steps.push({
        rule: 'İYUK m.8/2 ve 2429 sayılı Kanun Resmi Tatil / Arefe Uzaması',
        dateLabel: formatTrDate(cur),
        detail: ext.naturalSummary,
        tone: 'yellow',
      });
    } else {
      const onHalfDay = halfDayEveRollAlternative(afterRecess, extraHolidaysIso);
      steps.push({
        rule: 'İYUK m.8/2 Çalışma Günü Kontrolü',
        dateLabel: formatTrDate(cur),
        detail: religiousCalendarVerified
          ? onHalfDay
            ? `Son gün yarım gün tatile (arefe veya 28 Ekim) rastlıyor. Süre uzatılmadı; yarım günü tatil sayan okumada son gün ${formatTrDate(onHalfDay, false)}.`
            : 'Son gün hafta sonuna, dini veya ulusal bayrama rastlamadığından ek uzama gerekmedi.'
          : 'Son gün sabit resmi tatil ve hafta sonu kontrolünden geçti ancak 2020-2035 dini tatil tablosu dışında kaldığı için dini bayram ve arefe teyidi yapılamadı.',
        tone: religiousCalendarVerified ? 'green' : 'yellow',
      });
    }

    if (!religiousCalendarVerified) {
      steps.push({
        rule: 'Takvim Kapsamı Uyarısı (2020-2035 Tablo Dışı)',
        dateLabel: formatTrDate(cur),
        detail: OUT_OF_CALENDAR_NOTE,
        tone: 'yellow',
      });
    }

    const leanSuit =
      params.iyukSuit === 'idareDanistay'
        ? '.idareDanistay'
        : params.iyukSuit === 'vergi'
          ? '.vergi'
          : params.iyukSuit === 'ivedi'
            ? '.ivedi'
            : params.iyukSuit === 'merkeziSinav'
              ? '.merkeziSinav'
            : params.iyukSuit === 'ozelOtherStatute'
              ? `(.ozelOtherStatute ${suitBase})`
              : `(.ozel ${suitBase})`;

    const rolledRaw = rollForwardWith2429(rawEnd, apply2429, extraHolidaysIso, true).finalDate;
    const latest =
      inJudicialRecess(rawEnd) || inJudicialRecess(rolledRaw)
        ? rollForwardWith2429({ year: rawEnd.year, month: 9, day: 7 }, apply2429, extraHolidaysIso, true).finalDate
        : rolledRaw;
    const eveAlt = halfDayEveRollAlternative(afterRecess, extraHolidaysIso);
    const recessAlternativeIso =
      toIsoDate(latest) === toIsoDate(apply2429 && eveAlt ? eveAlt : cur) ? undefined : toIsoDate(latest);
    let answerWindowAlternativeIso: string | undefined;
    if (params.iyukFlow !== 'dogrudan' && !params.iyukRollAnswerWindow) {
      const rolledOrigin = windowEnd(start, true);
      if (toIsoDate(rolledOrigin) !== toIsoDate(countOrigin)) {
        const alt = calculateProceduralDeadline({ ...params, iyukRollAnswerWindow: true });
        answerWindowAlternativeIso = alt.finalIso;
      }
    }
    const suspensionPeriodNotComputed = overlapsSuspension7226(start, cur);
    const dExpr = `⟨${start.year}, ${start.month}, ${start.day}⟩`;
    const rExpr = `⟨${cur.year}, ${cur.month}, ${cur.day}⟩`;
    const leanDate = (d: SimpleDate) => `⟨${d.year}, ${d.month}, ${d.day}⟩`;
    const leanNamed = [
      extraHolidaysIso.length
        ? ` (extraStatutoryHolidays := [${extraHolidaysIso.map((iso) => leanDate(fromIsoDate(iso))).join(', ')}])`
        : '',
      params.iyukFlow !== 'dogrudan' && params.iyukRollAnswerWindow ? ' (rollWindow := true)' : '',
      params.iyukRefusalNotificationDateIso
        ? ` (refusalNotificationDate := some ${leanDate(fromIsoDate(params.iyukRefusalNotificationDateIso))})`
        : '',
    ].join('');
    const leanFn =
      params.iyukFlow === 'm10_sukut'
        ? `computeIyukM10SilentRejectionDeadline ${dExpr} ${leanSuit}`
        : params.iyukFlow === 'm11_ust_makam'
          ? `computeIyukM11ResumeDeadline ${dExpr} ${leanSuit} ${params.iyukElapsedBeforeAppeal}`
          : `computeIyukDeadline ${dExpr} ${leanSuit}`;
    const leanResult = params.iyukFlow === 'm11_ust_makam' ? `some ${rExpr}` : rExpr;

    return {
      finalDate: cur,
      finalIso: toIsoDate(cur),
      finalFormatted: formatTrDate(cur),
      totalCalendarDays: toEpochDay(cur) - toEpochDay(start),
      recessApplied,
      holidayShiftDays: ext.shiftDays,
      skippedDays: ext.skippedDays,
      extensionExplanation: ext.naturalSummary,
      religiousCalendarVerified,
      calendarCoverageNote: religiousCalendarVerified ? undefined : OUT_OF_CALENDAR_NOTE,
      recessAlternativeIso,
      eveAlternativeIso: eveAlt ? toIsoDate(eveAlt) : undefined,
      answerWindowAlternativeIso,
      suspensionPeriodNotComputed,
      steps,
      leanExpr: `${leanFn}${leanNamed} = ${leanResult}`,
    };
  }

  // HMK 6100 rejimi (2429 sayılı Kanun sabit + dini bayram + arefe varsayılan olarak uygulanır)
  const customHmkDays = Math.max(1, Math.min(365, Math.round(params.hmkCustomDays || 14)));
  const baseDays =
    params.hmkKind === 'ihtiyatiTedbirItiraz'
      ? 7
      : params.hmkKind === 'ozelGun' || params.hmkKind === 'hmkKanuniGun'
        ? customHmkDays
        : 14;
  // m.104 yalnız HMK'nın tayin ettiği süreleri uzatır; m.103 işi uzamaz. Sınıf bilinmiyorsa
  // erken (güvenli) tarih gösterilir ve uzamalı tarih ayrıca raporlanır.
  const hmkPeriod = params.hmkKind !== 'ihtiyatiTedbirItiraz' && params.hmkKind !== 'ozelGun';
  const recessClass: HmkRecessClass = params.hmkRecessClass ?? 'notListed';
  const subjectRecess = hmkPeriod && recessClass === 'notListed';
  const kindRuleLabel =
    params.hmkKind === 'cevapSuresi'
      ? 'HMK m.127 Cevap Dilekçesi Süresi (2 Hafta = 14 Gün)'
      : params.hmkKind === 'istinafBasvurusu'
        ? 'HMK m.345 İstinaf Başvuru Süresi (2 Hafta = 14 Gün)'
        : params.hmkKind === 'temyizBasvurusu'
          ? 'HMK m.361 Temyiz Başvuru Süresi (2 Hafta = 14 Gün)'
          : params.hmkKind === 'ihtiyatiTedbirItiraz'
            ? 'HMK m.394 İhtiyati Tedbire İtiraz Süresi (1 Hafta = 7 Gün)'
            : params.hmkKind === 'hmkKanuniGun'
              ? `HMK'nın tayin ettiği süre (${baseDays} Gün)`
              : `HMK m.90-92 Hakim veya Başka Kanun Süresi (${baseDays} Gün)`;

  steps.push({
    rule: kindRuleLabel,
    dateLabel: formatTrDate(start),
    detail: `Tebliğ tarihinden itibaren HMK m.91 ve m.92 uyarınca ${baseDays} takvim günü ileri sayılır.`,
    tone: 'neutral',
  });

  const raw = addDays(start, baseDays);
  steps.push({
    rule: 'HMK m.92 Takvim Hesabı Sonu',
    dateLabel: formatTrDate(raw),
    detail: `Tatil ve adli tatil denetimi öncesindeki ham bitiş günü ${formatTrDate(raw)} olarak hesaplandı.`,
    tone: 'neutral',
  });

  let afterRecess = raw;
  let recessApplied = false;
  if (inJudicialRecess(raw)) {
    if (subjectRecess) {
      recessApplied = true;
      afterRecess = { year: raw.year, month: 9, day: 7 };
      steps.push({
        rule: 'HMK m.102 ve m.104 Adli Tatil Uzaması (+1 Hafta)',
        dateLabel: formatTrDate(afterRecess),
        detail: 'Sürenin son günü adli tatile (20 Temmuz - 31 Ağustos) rastladığından adli tatilin bittiği günden itibaren 1 hafta (7 Eylül) uzamış sayıldı.',
        tone: 'yellow',
      });
    } else {
      steps.push({
        rule: hmkPeriod ? 'HMK m.103 Adli Tatilde Görülen İş / İş Sınıfı' : 'HMK m.104 Kapsamı',
        dateLabel: formatTrDate(raw),
        detail:
          params.hmkKind === 'ozelGun'
            ? 'HMK m.104 yalnız bu Kanunun tayin ettiği süreleri uzatır; bu süre uzatılmadı.'
            : recessClass === 'unknown' && hmkPeriod
              ? 'İş sınıfı belirtilmediğinden uzamasız (erken) tarih gösterildi; iş m.103 kapsamında değilse süre 7 Eylül\'e uzar.'
              : 'm.103 kapsamındaki işler adli tatilde de görüldüğünden HMK m.104 uzaması uygulanmaz.',
        tone: 'blue',
      });
    }
  }

  const ext = rollForwardWith2429(afterRecess, apply2429, extraHolidaysIso);
  const cur = ext.finalDate;
  const religiousCalendarVerified =
    inReligiousCalendarRange(raw) &&
    inReligiousCalendarRange(afterRecess) &&
    ext.religiousCalendarVerified;

  if (ext.shiftDays > 0 && ext.naturalSummary) {
    steps.push({
      rule: 'HMK m.93 ve 2429 sayılı Kanun Resmi Tatil / Arefe Uzaması',
      dateLabel: formatTrDate(cur),
      detail: ext.naturalSummary,
      tone: 'yellow',
    });
  } else {
    const onHalfDay = halfDayEveRollAlternative(afterRecess, extraHolidaysIso);
    steps.push({
      rule: 'HMK m.93 İş Günü Kontrolü',
      dateLabel: formatTrDate(cur),
      detail: religiousCalendarVerified
        ? onHalfDay
          ? `Son gün yarım gün tatile (arefe veya 28 Ekim) rastlıyor. Süre uzatılmadı; yarım günü tatil sayan okumada son gün ${formatTrDate(onHalfDay, false)}.`
          : 'Son gün hafta sonuna, dini veya ulusal bayrama rastlamadığından süre aynı gün mesai bitiminde sona erer.'
        : 'Son gün sabit resmi tatil ve hafta sonu kontrolünden geçti ancak 2020-2035 dini tatil tablosu dışında kaldığı için dini bayram ve arefe teyidi yapılamadı.',
      tone: religiousCalendarVerified ? 'green' : 'yellow',
    });
  }

  if (!religiousCalendarVerified) {
    steps.push({
      rule: 'Takvim Kapsamı Uyarısı (2020-2035 Tablo Dışı)',
      dateLabel: formatTrDate(cur),
      detail: OUT_OF_CALENDAR_NOTE,
      tone: 'yellow',
    });
  }

  const leanKindExpr =
    params.hmkKind === 'ozelGun' || params.hmkKind === 'hmkKanuniGun'
      ? `(.${params.hmkKind} ${baseDays})`
      : `.${params.hmkKind}`;
  const latest = hmkLatestReadingDeadline(raw, subjectRecess, extraHolidaysIso);
  const eveAlt = halfDayEveRollAlternative(afterRecess, extraHolidaysIso);
  const extendedOrdinary = rollForwardWith2429(
    hmkPeriod && inJudicialRecess(raw) ? { year: raw.year, month: 9, day: 7 } : raw,
    apply2429,
    extraHolidaysIso,
  ).finalDate;
  const unextended = rollForwardWith2429(raw, apply2429, extraHolidaysIso).finalDate;
  const m103ExemptIso = subjectRecess && toIsoDate(unextended) !== toIsoDate(cur) ? toIsoDate(unextended) : undefined;
  const ordinaryRecessIso =
    recessClass === 'unknown' && toIsoDate(extendedOrdinary) !== toIsoDate(cur)
      ? toIsoDate(extendedOrdinary)
      : undefined;

  return {
    finalDate: cur,
    finalIso: toIsoDate(cur),
    finalFormatted: formatTrDate(cur),
    totalCalendarDays: toEpochDay(cur) - toEpochDay(start),
    recessApplied,
    holidayShiftDays: ext.shiftDays,
    skippedDays: ext.skippedDays,
    extensionExplanation: ext.naturalSummary,
    religiousCalendarVerified,
    calendarCoverageNote: religiousCalendarVerified ? undefined : OUT_OF_CALENDAR_NOTE,
    recessAlternativeIso: toIsoDate(latest) === toIsoDate(eveAlt ?? cur) ? undefined : toIsoDate(latest),
    eveAlternativeIso: eveAlt ? toIsoDate(eveAlt) : undefined,
    m103ExemptIso,
    ordinaryRecessIso,
    suspensionPeriodNotComputed: overlapsSuspension7226(start, cur),
    steps,
    leanExpr: extraHolidaysIso.length
      ? `(computeHmkDeadlineDetail ⟨${start.year}, ${start.month}, ${start.day}⟩ ${leanKindExpr} ${hmkPeriod && !subjectRecess} [${extraHolidaysIso
          .map((iso) => fromIsoDate(iso))
          .map((d) => `⟨${d.year}, ${d.month}, ${d.day}⟩`)
          .join(', ')}]).finalDate = ⟨${cur.year}, ${cur.month}, ${cur.day}⟩`
      : `computeHmkDeadline ⟨${start.year}, ${start.month}, ${start.day}⟩ ${leanKindExpr}${hmkPeriod && !subjectRecess ? ' (urgent := true)' : ''} = ⟨${cur.year}, ${cur.month}, ${cur.day}⟩`,
  };
}

// ---------------------------------------------------------------------------
// 4857 İş Kanunu ve 1475 m.14 (TrLaw.Codes.IsKanunu4857 ile birebir)
// ---------------------------------------------------------------------------
export type TerminationReason =
  | 'employerWithoutJustCause'
  | 'employeeJustCauseM24'
  | 'militaryService'
  | 'retirement'
  | 'marriageWithinOneYear'
  | 'death'
  | 'employerJustCauseM25_2'
  | 'employeeResignation';

// Tam 18 ayda (birbuçuk yıl) varsayılan okuma (b) bendidir (4 hafta); diğer okuma 6 hafta.
export type EighteenMonthReading = 'bracketB' | 'bracketC';

export function noticeWeeks(tenureMonths: number, reading: EighteenMonthReading = 'bracketB'): number {
  if (tenureMonths < 6) return 2;
  if (tenureMonths < 18) return 4;
  if (tenureMonths === 18 && reading === 'bracketB') return 4;
  if (tenureMonths <= 36) return 6;
  return 8;
}

// 4857 m.53/4-5 sıra okumaları: taban sonra +4 (varsayılan) ya da +4 sonra taban.
export type LeaveOrder = 'floorThenAdd' | 'addThenFloor';

/** IsKanunu4857.noticeWeeksDuration karşılığı: 18 ve 36 ay sınırları artan tek günle aşılır;
    "altı aydan az" tamamlanan aya bakar. */
export function noticeWeeksDuration(months: number, days: number): number {
  return noticeWeeks(days > 0 && (months === 18 || months === 36) ? months + 1 : months);
}

export function annualLeaveDays(
  tenureYears: number,
  age: number,
  underground: boolean,
  order: LeaveOrder = 'floorThenAdd',
): number {
  if (tenureYears < 1) return 0;
  const base = tenureYears <= 5 ? 14 : tenureYears < 15 ? 20 : 26;
  const ageFloor = (d: number) => (age <= 18 || age >= 50 ? Math.max(d, 20) : d);
  const bonus = underground ? 4 : 0;
  return order === 'floorThenAdd' ? ageFloor(base) + bonus : ageFloor(base + bonus);
}

export const SEVERANCE_REASONS: Record<TerminationReason, boolean> = {
  employerWithoutJustCause: true,
  employeeJustCauseM24: true,
  militaryService: true,
  retirement: true,
  marriageWithinOneYear: true,
  death: true,
  employerJustCauseM25_2: false,
  employeeResignation: false,
};

export function qualifiesForSeverance(reason: TerminationReason): boolean {
  return SEVERANCE_REASONS[reason] === true;
}

export function computeSeveranceKurus(
  grossMonthlyKurus: number,
  capKurus: number,
  tenureDays: number,
  reason: TerminationReason,
): number {
  if (tenureDays < 365 || !qualifiesForSeverance(reason)) return 0;
  const effectiveWage = Math.min(grossMonthlyKurus, capKurus);
  return Math.floor((effectiveWage * tenureDays) / 365);
}

// ---------------------------------------------------------------------------
// 5237 TCK m.31, 35, 39, 61, 62, 66 (TrLaw.Codes.Tck5237 ile birebir)
// ---------------------------------------------------------------------------
export type PenaltyCeiling =
  | 'aggravatedLife'
  | 'life'
  | 'yearsGe20'
  | 'yearsGt5Lt20'
  | 'yearsLe5OrFine';

export type Culpability12to14 = 'present' | 'absent' | 'undetermined';
export type TckOutcomeKind = 'computed' | 'noCriminalLiability' | 'culpabilityUndetermined';

// TCK m.33/1: sagir ve dilsizde yas gruplari uc yil kaydirilir.
export function effectiveTckAge(age: number, deafMute: boolean): number {
  return deafMute && age < 21 ? Math.max(0, age - 3) : age;
}

// TCK m.67/4: kesilme halinde en fazla yari kadar uzama.
export function maxExtendedLimitationMonths(limitationMonths: number): number {
  return limitationMonths + Math.floor(limitationMonths / 2);
}

// TCK m.50/3 (zorunlu cevirme) ve m.51/1 (erteleme ust siniri) yas kollari.
export function tck50_3MandatoryConversion(
  sentenceDays: number,
  age: number,
  priorPrisonSentence: boolean,
  deafMute = false,
): boolean {
  const limb = effectiveTckAge(age, deafMute) < 18 || age >= 65;
  return !priorPrisonSentence && (sentenceDays <= 30 || (limb && sentenceDays <= 365));
}

export function tck51SuspensionCeilingYears(age: number, deafMute = false): number {
  return effectiveTckAge(age, deafMute) < 18 || age >= 65 ? 3 : 2;
}

export type M31LifeOutcome =
  | { kind: 'noCriminalLiability' }
  | { kind: 'unreducedSentence' }
  | { kind: 'range'; minYears: number; maxYears: number };

// TCK m.31/2-3 muebbet araliklari (surume gore); 12-14 yasta kusur yetenegi onkosuldur.
export function m31LifeRange(
  ver: Tck31Version,
  age: number,
  kind: 'aggravatedLife' | 'life',
  eligibleM31F4 = false,
): M31LifeOutcome {
  const table: Record<Tck31Version, Record<'aggravatedLife' | 'life', [[number, number], [number, number]]>> = {
    v2005_original: { aggravatedLife: [[9, 12], [14, 20]], life: [[7, 9], [9, 12]] },
    v2005_5377: { aggravatedLife: [[12, 15], [18, 24]], life: [[9, 11], [12, 15]] },
    v2026_7593: { aggravatedLife: [[13, 18], [19, 27]], life: [[10, 12], [15, 18]] },
  };
  const [under15, under18] = table[ver][kind];
  const f4 = eligibleM31F4 && ver === 'v2026_7593';
  const range = ([minYears, maxYears]: [number, number]): M31LifeOutcome => ({ kind: 'range', minYears, maxYears });
  if (age < 12) return { kind: 'noCriminalLiability' };
  if (age < 15) return range(f4 ? under18 : under15);
  if (age < 18) return f4 ? { kind: 'unreducedSentence' } : range(under18);
  return { kind: 'unreducedSentence' };
}

export function computeTckChain(params: {
  baseDays: number;
  age: number;
  culpability12to14?: Culpability12to14;
  isAttempt: boolean;
  attemptQuarter: number;
  isAiding: boolean;
  applyM62: boolean;
  applyM31F4?: boolean;
  ceiling: PenaltyCeiling;
  // TCK m.33: sagir ve dilsiz failde yas grubu uc yas kaydirilir.
  deafMute?: boolean;
}) {
  const age = effectiveTckAge(params.age, Boolean(params.deafMute));
  const daysPerYear = 365;
  const applyM31F4 = Boolean(params.applyM31F4);
  const culpability: Culpability12to14 = params.culpability12to14 ?? 'present';
  const q = Math.min(3, Math.max(1, Math.round(params.attemptQuarter)));
  const afterAttempt = !params.isAttempt ? params.baseDays : Math.floor((params.baseDays * (4 - q)) / 4);
  const afterAiding = !params.isAiding ? afterAttempt : Math.min(Math.floor(afterAttempt / 2), 8 * daysPerYear);

  let afterAge = afterAiding;
  let ageBracketLabel = '18 yaş ve üzeri (tam ceza ehliyeti)';
  let outcomeKind: TckOutcomeKind = 'computed';
  let scopeWarning: string | undefined;

  if (age < 12) {
    afterAge = 0;
    outcomeKind = 'noCriminalLiability';
    ageBracketLabel = '12 yaş altı (TCK m.31/1 ceza sorumluluğu yok)';
  } else if (age < 15) {
    if (culpability === 'absent') {
      afterAge = 0;
      outcomeKind = 'noCriminalLiability';
      ageBracketLabel = '12-14 yaş grubu, algılama veya yönlendirme yeteneği yok (TCK m.31/2 ceza sorumluluğu yok, yalnız güvenlik tedbirleri)';
    } else if (culpability === 'undetermined') {
      afterAge = 0;
      outcomeKind = 'culpabilityUndetermined';
      ageBracketLabel = '12-14 yaş grubu, algılama ve yönlendirme yeteneği belirsiz (TCK m.31/2 tespit gerekli)';
      scopeWarning =
        '12-14 yaş grubunda fiilin hukuki anlam ve sonuçlarını algılama ve davranışlarını yönlendirme yeteneği dosyada tespit edilmeden kesin ceza hesaplanamaz (TCK m.31/2).';
    } else if (applyM31F4) {
      afterAge = Math.min(Math.floor((afterAiding * 2) / 3), 15 * daysPerYear);
      ageBracketLabel = '12-14 yaş grubu, m.31/4 istisnası (kusur yeteneği var seçildi, m.31/3 ile üçte bir indirim, en çok 15 yıl)';
    } else {
      afterAge = Math.min(Math.floor(afterAiding / 2), 9 * daysPerYear);
      ageBracketLabel = '12-14 yaş grubu (kusur yeteneği var seçildi, TCK m.31/2 yarı indirim ve en çok 9 yıl)';
    }
  } else if (age < 18) {
    if (applyM31F4) {
      afterAge = afterAiding;
      ageBracketLabel = '15-17 yaş grubu, m.31/4 istisnası (m.31/3 indirimi uygulanmaz)';
    } else {
      afterAge = Math.min(Math.floor((afterAiding * 2) / 3), 15 * daysPerYear);
      ageBracketLabel = '15-17 yaş grubu (TCK m.31/3 üçte bir indirim ve en çok 15 yıl)';
    }
  }

  const finalDays =
    outcomeKind === 'computed'
      ? (params.applyM62 ? Math.floor((afterAge * 5) / 6) : afterAge)
      : 0;

  const baseLimMap: Record<PenaltyCeiling, number> = {
    aggravatedLife: 360,
    life: 300,
    yearsGe20: 240,
    yearsGt5Lt20: 180,
    yearsLe5OrFine: 96,
  };
  const adultLimMonths = baseLimMap[params.ceiling];
  // m.66/2 yariya indirme yalniz yasa baglidir; kusur yetenegi aranmaz.
  const minorLimMonths =
    age < 12
      ? 0
      : age < 15
        ? Math.floor(adultLimMonths / 2)
        : age < 18
          ? Math.floor((adultLimMonths * 2) / 3)
          : adultLimMonths;

  const historicalScopeNote =
    'Bu hesap güncel yürürlükteki 9 ve 15 yıl tavanları ile yazılan öncüller içindir. Geçmiş fiil tarihleri ve TCK m.7/2 lehe kanun karşılaştırması kapsam dışındadır.';

  return {
    afterAttempt,
    afterAiding,
    afterAge,
    finalDays,
    outcomeKind,
    culpability,
    scopeWarning,
    historicalScopeNote,
    dayScaleNote:
      'Gün sayısı yaklaşıktır (yıl = 365 gün); hüküm yıl ve ay olarak kurulur (TCK m.61/6). Temel ceza müebbet ise bu hesap uygulanmaz.',
    ageBracketLabel,
    adultLimMonths,
    minorLimMonths,
  };
}

export type Tck31Version = 'v2005_original' | 'v2005_5377' | 'v2026_7593';

export const LAW_5377_EFFECTIVE_ISO = '2005-07-08';
export const LAW_7593_EFFECTIVE_ISO = '2026-08-18';

export function tck31VersionLabelTr(ver: Tck31Version): string {
  switch (ver) {
    case 'v2005_original':
      return '2005 ilk metni (1/6/2005 - 7/7/2005, 6/8 yıl tavan)';
    case 'v2005_5377':
      return '5377 sayılı Kanun dönemi (8/7/2005 - 17/8/2026, 7/12 yıl tavan)';
    case 'v2026_7593':
      return '7593 sayılı Kanun dönemi (RG 18/8/2026 sonrası, 9/15 yıl tavan + m.31/4)';
  }
}

export function tck31VersionAt(dateIso: string): Tck31Version {
  const ep = toEpochDay(fromIsoDate(dateIso));
  const ep5377 = toEpochDay({ year: 2005, month: 7, day: 8 });
  const ep7593 = toEpochDay({ year: 2026, month: 8, day: 18 });
  if (ep < ep5377) return 'v2005_original';
  if (ep < ep7593) return 'v2005_5377';
  return 'v2026_7593';
}

export function computePenaltyDaysForVersion(
  ver: Tck31Version,
  params: {
    baseDays: number;
    age: number;
    isAttempt: boolean;
    attemptQuarter: number;
    isAiding: boolean;
    applyM62: boolean;
    eligibleM31F4: boolean;
  },
): number {
  const daysPerYear = 365;
  const q = Math.min(3, Math.max(1, params.attemptQuarter));
  const d1 = params.isAttempt ? Math.floor((params.baseDays * (4 - q)) / 4) : params.baseDays;
  const d2 = params.isAiding ? Math.min(Math.floor(d1 / 2), 8 * daysPerYear) : d1;

  let d3 = d2;
  if (params.age < 12) {
    d3 = 0;
  } else if (ver === 'v2005_original') {
    if (params.age < 15) d3 = Math.min(Math.floor(d2 / 3), 6 * daysPerYear);
    else if (params.age < 18) d3 = Math.min(Math.floor(d2 / 2), 8 * daysPerYear);
  } else if (ver === 'v2005_5377') {
    if (params.age < 15) d3 = Math.min(Math.floor(d2 / 2), 7 * daysPerYear);
    else if (params.age < 18) d3 = Math.min(Math.floor((d2 * 2) / 3), 12 * daysPerYear);
  } else {
    if (params.age < 15) {
      d3 = params.eligibleM31F4
        ? Math.min(Math.floor((d2 * 2) / 3), 15 * daysPerYear)
        : Math.min(Math.floor(d2 / 2), 9 * daysPerYear);
    } else if (params.age < 18) {
      d3 = params.eligibleM31F4 ? d2 : Math.min(Math.floor((d2 * 2) / 3), 15 * daysPerYear);
    }
  }
  return params.applyM62 ? Math.floor((d3 * 5) / 6) : d3;
}

export interface TckTemporalResult {
  offenseVersion: Tck31Version;
  decisionVersion: Tck31Version;
  appliedVersion: Tck31Version;
  offenseFinalDays: number;
  decisionFinalDays: number;
  appliedFinalDays: number;
  harsherBlockedByM7_2: boolean;
  retroactiveMilderApplied: boolean;
}

export function computeTck7_2Temporal(params: {
  baseDays: number;
  age: number;
  isAttempt: boolean;
  attemptQuarter: number;
  isAiding: boolean;
  applyM62: boolean;
  eligibleM31F4: boolean;
  offenseDateIso: string;
  decisionDateIso: string;
}): TckTemporalResult {
  const offEp = toEpochDay(fromIsoDate(params.offenseDateIso));
  const decEp = toEpochDay(fromIsoDate(params.decisionDateIso));
  const effDecisionIso = decEp < offEp ? params.offenseDateIso : params.decisionDateIso;
  const effDecEp = decEp < offEp ? offEp : decEp;

  const offenseVersion = tck31VersionAt(params.offenseDateIso);
  const decisionVersion = tck31VersionAt(effDecisionIso);
  const offenseFinalDays = computePenaltyDaysForVersion(offenseVersion, params);
  const decisionFinalDays = computePenaltyDaysForVersion(decisionVersion, params);

  const ep5377 = toEpochDay({ year: 2005, month: 7, day: 8 });
  const ep7593 = toEpochDay({ year: 2026, month: 8, day: 18 });
  const rangeVers: Tck31Version[] = [];
  if (offEp < ep5377) rangeVers.push('v2005_original');
  if (offEp < ep7593 && ep5377 <= effDecEp) rangeVers.push('v2005_5377');
  if (ep7593 <= effDecEp) rangeVers.push('v2026_7593');

  let appliedVersion: Tck31Version = offenseVersion;
  let appliedFinalDays = offenseFinalDays;
  for (const v of rangeVers) {
    const d = computePenaltyDaysForVersion(v, params);
    if (d < appliedFinalDays) {
      appliedVersion = v;
      appliedFinalDays = d;
    }
  }
  return {
    offenseVersion,
    decisionVersion,
    appliedVersion,
    offenseFinalDays,
    decisionFinalDays,
    appliedFinalDays,
    harsherBlockedByM7_2: appliedFinalDays < decisionFinalDays,
    retroactiveMilderApplied: appliedFinalDays < offenseFinalDays,
  };
}

export type SourceFikraImpactClass =
  | 'direct'
  | 'directAndGeneral'
  | 'general'
  | 'generalAndNeighbor'
  | 'neighbor';

/**
 * ADV-046 takip: Kaynak-hedef çiftindeki sayısal fıkra listesi ile genel (fıkrasız) atıf
 * varlığını birlikte değerlendirir. Fıkra listesi boşsa kesin dışlama yapılmaz; hem genel
 * hem komşu sayısal fıkra içeren karma çift yalnız "neighbor" kovasına indirilmez.
 */
export function classifySourceFikraImpact(
  citedFikras: number[],
  hasGeneral: boolean,
  selectedFikra: number,
): SourceFikraImpactClass {
  if (citedFikras.length === 0) {
    return 'general';
  }
  const hasDirect = citedFikras.includes(selectedFikra);
  if (hasDirect && hasGeneral) return 'directAndGeneral';
  if (hasDirect) return 'direct';
  if (hasGeneral) return 'generalAndNeighbor';
  return 'neighbor';
}

// ---------------------------------------------------------------------------
// 193 GVK m.103 Artan Oranlı Vergi (TrLaw.Codes.Gvk193 ile birebir)
// ---------------------------------------------------------------------------
export interface TaxTariff {
  b1: number;
  b2: number;
  b3: number;
  b4: number;
}

export const TARIFF_2025_WAGE: TaxTariff = {
  b1: 158000,
  b2: 330000,
  b3: 1200000,
  b4: 4300000,
};

export const TARIFF_2025_NON_WAGE: TaxTariff = {
  b1: 158000,
  b2: 330000,
  b3: 800000,
  b4: 4300000,
};

export const TARIFF_2026_WAGE: TaxTariff = {
  b1: 190000,
  b2: 400000,
  b3: 1500000,
  b4: 5300000,
};

export const TARIFF_2026_NON_WAGE: TaxTariff = {
  b1: 190000,
  b2: 400000,
  b3: 1000000,
  b4: 5300000,
};

export function computeGvkTax(t: TaxTariff, incomeRaw: number) {
  const income = Math.max(0, Math.round(incomeRaw));
  const s1 = Math.min(income, t.b1);
  const s2 = Math.min(income, t.b2) - Math.min(income, t.b1);
  const s3 = Math.min(income, t.b3) - Math.min(income, t.b2);
  const s4 = Math.min(income, t.b4) - Math.min(income, t.b3);
  const s5 = income - Math.min(income, t.b4);

  const bp = 15 * s1 + 20 * s2 + 27 * s3 + 35 * s4 + 40 * s5;
  const tax = Math.floor(bp / 100);
  const net = income - tax;
  const effectiveRate = income > 0 ? tax / income : 0;
  const marginalRate =
    income <= t.b1 ? 0.15 : income <= t.b2 ? 0.2 : income <= t.b3 ? 0.27 : income <= t.b4 ? 0.35 : 0.4;

  return {
    income,
    tax,
    net,
    effectiveRate,
    marginalRate,
    slices: [
      { rate: 15, limitLabel: `0 - ${t.b1.toLocaleString('tr-TR')} TL`, base: s1, tax: Math.floor((15 * s1) / 100) },
      { rate: 20, limitLabel: `${t.b1.toLocaleString('tr-TR')} - ${t.b2.toLocaleString('tr-TR')} TL`, base: s2, tax: Math.floor((20 * s2) / 100) },
      { rate: 27, limitLabel: `${t.b2.toLocaleString('tr-TR')} - ${t.b3.toLocaleString('tr-TR')} TL`, base: s3, tax: Math.floor((27 * s3) / 100) },
      { rate: 35, limitLabel: `${t.b3.toLocaleString('tr-TR')} - ${t.b4.toLocaleString('tr-TR')} TL`, base: s4, tax: Math.floor((35 * s4) / 100) },
      { rate: 40, limitLabel: `${t.b4.toLocaleString('tr-TR')} TL üzeri`, base: s5, tax: Math.floor((40 * s5) / 100) },
    ],
  };
}

export const MIN_WAGE_ANNUAL_BASE_2025 = 265256;
export const MIN_WAGE_ANNUAL_BASE_2026 = 336906;

export function computeGvkWageTaxWithExemption(params: {
  tariff: TaxTariff;
  annualTaxBase: number;
  minWageAnnualBase: number;
  isWageIncome?: boolean;
  isHighestWageEmployer?: boolean;
}) {
  const income = Math.max(0, Math.round(params.annualTaxBase));
  const isWage = params.isWageIncome ?? true;
  const isHighest = params.isHighestWageEmployer ?? true;
  const gross = computeGvkTax(params.tariff, income);
  const exemptionTax =
    isWage && isHighest
      ? computeGvkTax(params.tariff, Math.min(income, Math.max(0, Math.round(params.minWageAnnualBase)))).tax
      : 0;
  const payableTax = Math.max(0, gross.tax - exemptionTax);
  const netAfterTax = income - payableTax;
  return {
    income,
    grossTax: gross.tax,
    exemptionTax,
    payableTax,
    netAfterTax,
    effectiveRate: income > 0 ? payableTax / income : 0,
    marginalRate: gross.marginalRate,
    slices: gross.slices,
  };
}

export type Tck31OffenseCategory =
  | 'kastenOldurmeM81'
  | 'nitelikliKastenOldurmeM82'
  | 'neticesiAgirYaralamaM87_2'
  | 'neticesiAgirYaralamaM87_4'
  | 'digerSuc';

export function isM31F4CatalogOffense(offense: Tck31OffenseCategory): boolean {
  return offense !== 'digerSuc';
}

export function computeTypedTckPenaltyOutcome(params: {
  baseDays: number;
  age: number;
  offense: Tck31OffenseCategory;
  culpability?: 'present' | 'absent' | 'undetermined';
  isAttempt?: boolean;
  attemptQuarter?: number;
  isAiding?: boolean;
  applyM62?: boolean;
  judgeAppliesM31F4?: boolean;
  deafMute?: boolean;
}) {
  const effectiveM31F4 = isM31F4CatalogOffense(params.offense) && Boolean(params.judgeAppliesM31F4);
  const res = computeTckChain({
    baseDays: params.baseDays,
    age: params.age,
    culpability12to14: params.culpability ?? 'present',
    isAttempt: params.isAttempt ?? false,
    attemptQuarter: params.attemptQuarter ?? 2,
    isAiding: params.isAiding ?? false,
    applyM62: params.applyM62 ?? false,
    applyM31F4: effectiveM31F4,
    ceiling: 'aggravatedLife',
    deafMute: params.deafMute,
  });
  return {
    effectiveM31F4,
    outcomeKind: res.outcomeKind,
    finalDays: res.finalDays,
    encodedOutcome:
      res.outcomeKind === 'computed' ? `computed:${res.finalDays}` : res.outcomeKind,
  };
}

// ---------------------------------------------------------------------------
// Fıkra ve Tarih Duyarlı AYM İptal Yürürlük Eşiği Değerlendiricisi
// ---------------------------------------------------------------------------
export type TemporalOutcomeCode =
  | 'VALID'
  | 'DECIDED_UNPUBLISHED'
  | 'DEFERRED_AYM_ANNULMENT'
  | 'EFFECTIVE_AYM_ANNULMENT'
  | 'BROKEN_DANGLING';

export function evaluateTemporalProbe(
  c: TemporalAdv046Case,
  probe: TemporalAdv046Case['probes'][number],
  asOfIso: string,
): {
  outcome: TemporalOutcomeCode;
  badgeText: string;
  tone: 'green' | 'yellow' | 'peach' | 'neutral';
  explanation: string;
} {
  if (probe.kind === 'dangling_control') {
    return {
      outcome: 'BROKEN_DANGLING',
      badgeText: 'Karşılığı Bulunmayan Madde Atfı',
      tone: 'neutral',
      explanation:
        'Hedef madde örnek arşivde bulunmadığından her inceleme tarihinde AYM iptallerinden bağımsız olarak kırık atıf sayılır.',
    };
  }

  if (probe.kind === 'neighbor_control') {
    return {
      outcome: 'VALID',
      badgeText: 'Yürürlükte ve Geçerli · Komşu Fıkra Korunur',
      tone: 'green',
      explanation: `AYM kararı yalnızca ${c.annulledFikra}. fıkrayı iptal ettiğinden ${probe.citedFikra}. fıkraya yapılan atıf hem iptal yürürlüğe girmeden önce hem yürürlüğe girdikten sonra geçerliliğini korur.`,
    };
  }

  const asOfDate = fromIsoDate(asOfIso);
  const asOfEpoch = toEpochDay(asOfDate);
  const decEpoch = toEpochDay(fromIsoDate(c.decisionDate));
  const effEpoch = toEpochDay(fromIsoDate(c.effectiveDate));

  // Kısmi (fıkra içi ibare veya cümle) iptallerde atıf madde düzeyinde ihtiyatlı olarak işaretlenir;
  // açıklama iptalin kapsamını ve atfın hangi hükme yöneldiğini ayrıca belirtir.
  const scopeSuffix = c.scopeNote
    ? ` İptal yalnız ${c.scopeNote} ile ilgilidir; maddenin geri kalanı yürürlükte kalır.${probe.note ? ` ${probe.note}` : ''} Atfın iptal edilen kısma dayanıp dayanmadığı karar metniyle birlikte incelenmelidir.`
    : '';

  if (asOfEpoch >= effEpoch) {
    return {
      outcome: 'EFFECTIVE_AYM_ANNULMENT',
      badgeText: c.scopeNote ? 'Kısmi İptal Yürürlükte · Kapsam İncelenmeli' : 'Yürürlüğe Girmiş AYM İptali',
      tone: 'peach',
      explanation: `Seçilen inceleme tarihi (${formatTrDate(asOfDate, false)}), ${c.deferralMonths} aylık erteleme süresinin dolduğu ${formatTrDate(fromIsoDate(c.effectiveDate), false)} gününe ulaşmış veya geçmiştir. İptal kararı yürürlüktedir.${scopeSuffix || ' Atfın uygulanabilirliği sonraki düzenlemelerle birlikte değerlendirilir.'}`,
    };
  }

  if (asOfEpoch >= toEpochDay(fromIsoDate(c.rgDate))) {
    const daysLeft = effEpoch - asOfEpoch;
    return {
      outcome: 'DEFERRED_AYM_ANNULMENT',
      badgeText: `${c.scopeNote ? 'Yürürlüğü Ertelenmiş Kısmi İptal' : 'Yürürlüğü Ertelenmiş AYM İptali'} (${daysLeft} gün kaldı)`,
      tone: 'yellow',
      explanation: `Seçilen tarih Resmi Gazete yayımı (${formatTrDate(fromIsoDate(c.rgDate), false)}) ile iptalin yürürlüğe gireceği ${formatTrDate(fromIsoDate(c.effectiveDate), false)} günü arasındadır. Hüküm erteleme süresi boyunca uygulanmaya devam eder; kanun koyucu bu sürede yeni düzenleme yapabilir.${scopeSuffix}`,
    };
  }

  if (asOfEpoch >= decEpoch) {
    return {
      outcome: 'DECIDED_UNPUBLISHED',
      badgeText: 'Karar verildi, yayım bekleniyor',
      tone: 'neutral',
      explanation: 'Hüküm yürürlüktedir. Erteleme süresi kararın Resmi Gazete’de yayımlandığı gün başlar.',
    };
  }

  return {
    outcome: 'VALID',
    badgeText: 'Yürürlükte ve Geçerli (AYM Kararı Öncesi)',
    tone: 'green',
    explanation: `Seçilen tarih AYM iptal kararının verildiği ${formatTrDate(fromIsoDate(c.decisionDate), false)} gününden öncedir; hüküm yürürlüktedir.`,
  };
}

// ---------------------------------------------------------------------------
// 7201 m.7/a e-Tebligat (+5 gün) ve HMK m.92/2 takvim ayı kenetlenmesi
// (TrLaw.Codes.Hmk6100 ile birebir)
// ---------------------------------------------------------------------------
export function eTebligatServedDate(arrived: SimpleDate): SimpleDate {
  return addDays(arrived, 5);
}

export function addMonthsClamped(d: SimpleDate, months: number): SimpleDate {
  const safeMonth = Number.isFinite(d.month) && d.month >= 1 ? Math.floor(d.month) : 1;
  const safeMonths = Number.isFinite(months) && months >= 0 ? Math.floor(months) : 0;
  const zeroBasedMonth = safeMonth - 1 + safeMonths;
  const targetYear = d.year + Math.floor(zeroBasedMonth / 12);
  const targetMonth = (zeroBasedMonth % 12) + 1;
  const maxDay = daysInMonth(targetYear, targetMonth);
  const safeDay = Number.isFinite(d.day) && d.day >= 1 ? Math.floor(d.day) : 1;
  const targetDay = safeDay > maxDay ? maxDay : safeDay;
  return { year: targetYear, month: targetMonth, day: targetDay };
}

export function computeHmkMonthlyDeadline(
  served: SimpleDate,
  months: number,
  urgent = false,
): {
  rawEnd: SimpleDate;
  hitRecess: boolean;
  afterRecess: SimpleDate;
  finalDate: SimpleDate;
  religiousCalendarVerified: boolean;
} {
  const rawEnd = addMonthsClamped(served, months);
  const hitRecess = !urgent && inJudicialRecess(rawEnd);
  const afterRecess: SimpleDate = hitRecess ? { year: rawEnd.year, month: 9, day: 7 } : rawEnd;
  const ext = rollForwardWith2429(afterRecess);
  const religiousCalendarVerified =
    inReligiousCalendarRange(rawEnd) && inReligiousCalendarRange(afterRecess) && ext.religiousCalendarVerified;
  return { rawEnd, hitRecess, afterRecess, finalDate: ext.finalDate, religiousCalendarVerified };
}

// ---------------------------------------------------------------------------
// 4721 TMK m.495-501 & m.506 Miras ve Saklı Paylar (TrLaw.Codes.Tmk4721 ile birebir)
// ---------------------------------------------------------------------------
export interface Frac {
  num: number;
  den: number;
}

function gcdNat(a: number, b: number): number {
  if (!Number.isFinite(a) || !Number.isFinite(b)) return 1;
  let x = Math.abs(Math.floor(a));
  let y = Math.abs(Math.floor(b));
  while (y !== 0) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x || 1;
}

export function normFrac(num: number, den: number): Frac {
  if (!Number.isFinite(num) || !Number.isFinite(den) || den <= 0 || num <= 0) return { num: 0, den: 1 };
  const g = gcdNat(num, den);
  return { num: Math.floor(num / g), den: Math.floor(den / g) };
}

export function addFrac(a: Frac, b: Frac): Frac {
  return normFrac(a.num * b.den + b.num * a.den, a.den * b.den);
}

export function mulFrac(a: Frac, b: Frac): Frac {
  return normFrac(a.num * b.num, a.den * b.den);
}

export function subFrac(a: Frac, b: Frac): Frac {
  if (a.num * b.den >= b.num * a.den) {
    return normFrac(a.num * b.den - b.num * a.den, a.den * b.den);
  }
  return { num: 0, den: 1 };
}

export function fracToString(f: Frac): string {
  const n = normFrac(f.num, f.den);
  return `${n.num}/${n.den}`;
}

// `cousinsOnly`: 3. zumrede yalniz kuzenler (es yoksa mirasci; es varsa tamami ese, m.499/3).
export type TmkZumre = 'first' | 'second' | 'third' | 'none' | 'cousinsOnly';
export type TmkParentSide = 'alive' | 'descendantsOnly' | 'empty';

export interface TmkInheritanceResult {
  spouseLegal: Frac;
  kinGroupTotalLegal: Frac;
  perKinHeadLegal: Frac;
  stateLegal: Frac;
  spouseReserved: Frac;
  kinGroupTotalReserved: Frac;
  perKinHeadReserved: Frac;
  motherSideLegal: Frac;
  motherSideReserved: Frac;
  fatherSideLegal: Frac;
  fatherSideReserved: Frac;
  totalReserved: Frac;
  disposablePortion: Frac;
  // `first` zumresi 0 basla: altsoy yoksa uygun zumre secilmelidir.
  invalidInput?: boolean;
}

export function computeTmkInheritance(params: {
  hasSpouse: boolean;
  zumre: TmkZumre;
  heads: number;
  motherSide?: TmkParentSide;
  fatherSide?: TmkParentSide;
}): TmkInheritanceResult {
  const { hasSpouse, zumre } = params;
  const motherSide: TmkParentSide = params.motherSide ?? 'alive';
  const fatherSide: TmkParentSide = params.fatherSide ?? 'alive';
  const zero: Frac = { num: 0, den: 1 };
  const one: Frac = { num: 1, den: 1 };

  if (zumre === 'first' && !(Number.isFinite(params.heads) && params.heads >= 1)) {
    return {
      spouseLegal: zero, kinGroupTotalLegal: zero, perKinHeadLegal: zero, stateLegal: zero,
      spouseReserved: zero, kinGroupTotalReserved: zero, perKinHeadReserved: zero,
      motherSideLegal: zero, motherSideReserved: zero, fatherSideLegal: zero, fatherSideReserved: zero,
      totalReserved: zero, disposablePortion: zero, invalidInput: true,
    };
  }

  const secondEmpty = zumre === 'second' && motherSide === 'empty' && fatherSide === 'empty';
  const effectivelyEmpty = zumre === 'none' || secondEmpty;

  const spouseLegal: Frac = !hasSpouse
    ? zero
    : zumre === 'first'
      ? { num: 1, den: 4 }
      : zumre === 'second' && !secondEmpty
        ? { num: 1, den: 2 }
        : zumre === 'third'
          ? { num: 3, den: 4 }
          : one;

  const kinGroupTotalLegal: Frac = effectivelyEmpty || (zumre === 'cousinsOnly' && hasSpouse)
    ? zero
    : zumre === 'cousinsOnly'
      ? one
      : zumre === 'first'
      ? hasSpouse
        ? { num: 3, den: 4 }
        : one
      : zumre === 'second'
        ? hasSpouse
          ? { num: 1, den: 2 }
          : one
        : hasSpouse
          ? { num: 1, den: 4 }
          : one;

  const stateLegal: Frac = !hasSpouse && effectivelyEmpty ? one : zero;

  let motherSideLegal: Frac = zero;
  let fatherSideLegal: Frac = zero;
  let motherSideReserved: Frac = zero;
  let fatherSideReserved: Frac = zero;

  if (zumre === 'second' && !secondEmpty) {
    if (motherSide === 'empty') {
      fatherSideLegal = kinGroupTotalLegal;
    } else if (fatherSide === 'empty') {
      motherSideLegal = kinGroupTotalLegal;
    } else {
      motherSideLegal = mulFrac(kinGroupTotalLegal, { num: 1, den: 2 });
      fatherSideLegal = mulFrac(kinGroupTotalLegal, { num: 1, den: 2 });
    }
    motherSideReserved = motherSide === 'alive' ? mulFrac(motherSideLegal, { num: 1, den: 4 }) : zero;
    fatherSideReserved = fatherSide === 'alive' ? mulFrac(fatherSideLegal, { num: 1, den: 4 }) : zero;
  }

  const spouseReserved: Frac = !hasSpouse
    ? zero
    : zumre === 'first' || (zumre === 'second' && !secondEmpty)
      ? spouseLegal
      : mulFrac(spouseLegal, { num: 3, den: 4 });

  const kinGroupTotalReserved: Frac =
    zumre === 'first'
      ? mulFrac(kinGroupTotalLegal, { num: 1, den: 2 })
      : zumre === 'second' && !secondEmpty
        ? addFrac(motherSideReserved, fatherSideReserved)
        : zero;

  const safeHeads =
    Number.isFinite(params.heads) && params.heads >= 1 ? Math.floor(params.heads) : 1;
  const perKinHeadLegal: Frac =
    zumre === 'first' ? normFrac(kinGroupTotalLegal.num, kinGroupTotalLegal.den * safeHeads) : zero;
  const perKinHeadReserved: Frac =
    zumre === 'first' ? normFrac(kinGroupTotalReserved.num, kinGroupTotalReserved.den * safeHeads) : zero;

  const totalReserved = addFrac(spouseReserved, kinGroupTotalReserved);
  const disposablePortion = subFrac(one, totalReserved);

  return {
    spouseLegal,
    kinGroupTotalLegal,
    perKinHeadLegal,
    stateLegal,
    spouseReserved,
    kinGroupTotalReserved,
    perKinHeadReserved,
    motherSideLegal,
    motherSideReserved,
    fatherSideLegal,
    fatherSideReserved,
    totalReserved,
    disposablePortion,
  };
}

/**
 * TrLaw.TextReader.isValidCalendarDateString ile birebir eşdeğer takvim tarihi denetimi.
 * `GG.AA.YYYY` veya `GG/AA/YYYY` dizgisini ayrıştırıp Miladi takvimde geçerli olup olmadığını döndürür.
 */
export function isValidCalendarDateString(raw: string): boolean | null {
  const parts = raw.split(/[./]/);
  if (parts.length !== 3) return null;
  if (!parts.every((p) => /^\d+$/.test(p))) return null;
  const d = Number(parts[0]);
  const m = Number(parts[1]);
  const y = Number(parts[2]);
  if (m < 1 || m > 12) return false;
  if (d < 1 || d > daysInMonth(y, m)) return false;
  return true;
}

// ============================================================================
// 8. 5275 SAYILI CEZA VE GÜVENLİK TEDBİRLERİNİN İNFAZI HAKKINDA KANUN
//    (TrLaw.Codes.Infaz5275 ile 1:1 birebir eşdeğer)
// ============================================================================

export type InfazSentenceKind = 'determinate' | 'convertedFine' | 'life' | 'aggravatedLife';

export type InfazOffenseClass =
  | 'general'
  | 'familyInjuryM86'
  | 'familyAggravatedInjuryM87'
  | 'injuryM87_2d'
  | 'tortureTorment'
  | 'homicideSimple'
  | 'homicideQualifiedDEF'
  | 'earthquakeNegligentHomicide'
  | 'earthquakeIntentionalHomicide'
  | 'sexualM102_1'
  | 'sexualHarassmentM105'
  | 'sexualAssaultAbuseM102_2_103'
  | 'sexualMinorM104_2_3'
  | 'privacyM132_138'
  | 'drugTraffickingM188'
  | 'stateSecretsM326_339'
  | 'stateSecurityCh456'
  | 'organizedCrimeM220'
  | 'terrorism3713'
  | 'mit2937';

export type InfazRecidivismKind = 'none' | 'first' | 'second';

export type InfazGecici10Path =
  | 'none'
  | 'closedToOpen_within3Y'
  | 'closedToOpen_over3Y'
  | 'alreadyInOpen';

export type InfazMedicalInabilityStatus = 'none' | 'hospitalBoardOnly' | 'atkApproved';

export type InfazLawVersion = 'v2014_pre6545' | 'v2014_6545' | 'v2016_671' | 'v2020_7242' | 'v2025_7550';

export interface InfazExecutionInput {
  sentenceKind: InfazSentenceKind;
  sentenceDays: number;
  offense: InfazOffenseClass;
  offenseDateIso: string;
  evaluationDateIso?: string;
  isChildAtOffense?: boolean;
  inOrganization?: boolean;
  recidivismKind?: InfazRecidivismKind;
  priorSentenceDays?: number;
  victimIsChild?: boolean;
  terrorDisqualified?: boolean;
  commutedFromDeathPenalty?: boolean;
  convictAge?: number;
  isWomanWithChild0to6?: boolean;
  medicalInability?: InfazMedicalInabilityStatus;
  daysCapUnder15?: number;
  daysCap15To18?: number;
  gecici10Path?: InfazGecici10Path;
}

export interface InfazExecutionResult {
  conditionalReleaseBarred: boolean;
  isConvertedFine: boolean;
  childConvertedFineDisallowed: boolean;
  conditionalReleaseCreditDays: number;
  allInPrisonPhysicalDays: number;
  earnedInstitutionalCreditDays: number;
  baseDsWindowDays: number;
  gecici10BonusDays: number;
  minInstitutionalFloorDays: number;
  appliedDsDays: number;
  netPrisonDays: number;
  effectiveRecidivism: InfazRecidivismKind;
  law7550FloorApplied: boolean;
  gecici6Applied: boolean;
  gecici10Applied: boolean;
  // m.106/3: cevrilen adli para cezasinda once kamuya yararli isi; netPrisonDays yalniz uyumsuzluk halinde.
  communityWorkPrecedesImprisonment: boolean;
  ratioKind: 'barred' | 'convertedFine' | 'fraction' | 'years';
  ratioNum: number;
  ratioDen: number;
  ratioYears: number;
  ratioCappedByM108_2: boolean;
}

const INFAZ_DAYS_PER_YEAR = 365;
const INFAZ_DAYS_PER_MONTH = 30;
// 3713 Gecici m.7: m.17 yalniz Kanunun yururlugunden (12.04.1991) sonraki fiillere uygulanir.
const EPOCH_3713 = toEpochDay({ year: 1991, month: 4, day: 12 });
const EPOCH_6545 = toEpochDay({ year: 2014, month: 6, day: 28 });
const EPOCH_KHK671_CUTOFF = toEpochDay({ year: 2016, month: 7, day: 1 });
const EPOCH_KHK671_EFF = toEpochDay({ year: 2016, month: 8, day: 17 });
const EPOCH_GECICI6 = toEpochDay({ year: 2020, month: 3, day: 30 });
const EPOCH_LAW7242 = toEpochDay({ year: 2020, month: 4, day: 15 });
const EPOCH_LAW7456 = toEpochDay({ year: 2023, month: 7, day: 15 });
const EPOCH_GECICI10 = toEpochDay({ year: 2023, month: 7, day: 31 });
const EPOCH_LAW7550 = toEpochDay({ year: 2025, month: 6, day: 4 });
const EPOCH_LAW7593 = toEpochDay({ year: 2026, month: 8, day: 18 });
const DEFAULT_INFAZ_EVAL_ISO = '2026-12-10';

interface InfazRatio {
  num: number;
  den: number;
}

const R_HALF: InfazRatio = { num: 1, den: 2 };
const R_TWO_THIRDS: InfazRatio = { num: 2, den: 3 };
const R_THREE_QUARTERS: InfazRatio = { num: 3, den: 4 };

function maxInfazRatio(r1: InfazRatio, r2: InfazRatio): InfazRatio {
  return r1.num * r2.den >= r2.num * r1.den ? r1 : r2;
}

function applyInfazRatio(days: number, r: InfazRatio): number {
  if (r.den === 0) return days;
  return Math.floor((days * r.num) / r.den);
}

function infazCeilDiv(n: number, d: number): number {
  if (d === 0) return n;
  return Math.floor((n + d - 1) / d);
}

export function isInfazGecici6_1Eligible(c: InfazOffenseClass): boolean {
  return c === 'general' || c === 'earthquakeNegligentHomicide' || c === 'organizedCrimeM220' || c === 'mit2937';
}

export function isInfazGecici6_2Eligible(c: InfazOffenseClass): boolean {
  return !(
    c === 'homicideSimple' ||
    c === 'homicideQualifiedDEF' ||
    c === 'earthquakeIntentionalHomicide' ||
    c === 'sexualM102_1' ||
    c === 'sexualHarassmentM105' ||
    c === 'sexualAssaultAbuseM102_2_103' ||
    c === 'sexualMinorM104_2_3' ||
    c === 'privacyM132_138' ||
    c === 'stateSecretsM326_339' ||
    c === 'stateSecurityCh456' ||
    c === 'terrorism3713'
  );
}

export function isInfazGecici10_6Eligible(c: InfazOffenseClass, inOrganization: boolean): boolean {
  if (inOrganization) return false;
  return !(
    c === 'homicideQualifiedDEF' ||
    c === 'earthquakeNegligentHomicide' ||
    c === 'earthquakeIntentionalHomicide' ||
    c === 'sexualM102_1' ||
    c === 'sexualAssaultAbuseM102_2_103' ||
    c === 'sexualMinorM104_2_3' ||
    c === 'stateSecretsM326_339' ||
    c === 'stateSecurityCh456' ||
    c === 'organizedCrimeM220' ||
    c === 'terrorism3713'
  );
}

function isExcludedFromLaw7593ChildCredit(c: InfazOffenseClass): boolean {
  return (
    c === 'homicideSimple' ||
    c === 'homicideQualifiedDEF' ||
    c === 'earthquakeIntentionalHomicide' ||
    c === 'sexualM102_1' ||
    c === 'sexualAssaultAbuseM102_2_103' ||
    c === 'drugTraffickingM188' ||
    c === 'organizedCrimeM220'
  );
}

export function isKhk671EligibleInfaz(c: InfazOffenseClass): boolean {
  return (
    c === 'general' ||
    c === 'injuryM87_2d' ||
    c === 'tortureTorment' ||
    c === 'earthquakeNegligentHomicide' ||
    c === 'organizedCrimeM220' ||
    c === 'mit2937'
  );
}

export function lawVersionAtEpochInfaz(e: number): InfazLawVersion {
  if (e < EPOCH_6545) return 'v2014_pre6545';
  if (e < EPOCH_KHK671_EFF) return 'v2014_6545';
  if (e < EPOCH_LAW7242) return 'v2016_671';
  if (e < EPOCH_LAW7550) return 'v2020_7242';
  return 'v2025_7550';
}

export function applicableLawVersionsInfaz(offEpoch: number, evalEpoch: number): InfazLawVersion[] {
  const hi = Math.max(offEpoch, evalEpoch);
  const startV: InfazLawVersion =
    offEpoch < EPOCH_6545
      ? 'v2014_pre6545'
      : offEpoch < EPOCH_LAW7242
        ? 'v2014_6545'
        : offEpoch < EPOCH_LAW7550
          ? 'v2020_7242'
          : 'v2025_7550';
  const out: InfazLawVersion[] = [startV];
  if (offEpoch < EPOCH_6545 && EPOCH_6545 <= hi) out.push('v2014_6545');
  if (offEpoch <= EPOCH_KHK671_CUTOFF && EPOCH_KHK671_EFF <= hi) out.push('v2016_671');
  if (offEpoch < EPOCH_LAW7242 && EPOCH_LAW7242 <= hi) out.push('v2020_7242');
  if (offEpoch < EPOCH_LAW7550 && EPOCH_LAW7550 <= hi) out.push('v2025_7550');
  return out;
}

function baseRatioUnderVersionInfaz(
  ver: InfazLawVersion,
  c: InfazOffenseClass,
  isChild: boolean,
  inOrg: boolean,
): InfazRatio {
  const isOrgScope = inOrg || c === 'organizedCrimeM220';
  let r: InfazRatio;
  if (ver === 'v2014_pre6545') {
    r = c === 'terrorism3713' ? (isChild ? R_TWO_THIRDS : R_THREE_QUARTERS) : R_TWO_THIRDS;
  } else if (ver === 'v2014_6545') {
    if (
      c === 'sexualAssaultAbuseM102_2_103' ||
      c === 'sexualMinorM104_2_3' ||
      c === 'drugTraffickingM188' ||
      c === 'terrorism3713'
    ) {
      r = isChild ? R_TWO_THIRDS : R_THREE_QUARTERS;
    } else {
      r = R_TWO_THIRDS;
    }
  } else if (ver === 'v2016_671') {
    if (isKhk671EligibleInfaz(c)) {
      r = R_HALF;
    } else if (
      c === 'sexualAssaultAbuseM102_2_103' ||
      c === 'sexualMinorM104_2_3' ||
      c === 'drugTraffickingM188' ||
      c === 'terrorism3713'
    ) {
      r = isChild ? R_TWO_THIRDS : R_THREE_QUARTERS;
    } else {
      r = R_TWO_THIRDS;
    }
  } else {
    switch (c) {
      case 'general':
      case 'familyInjuryM86':
      case 'familyAggravatedInjuryM87':
      case 'earthquakeNegligentHomicide':
        r = R_HALF;
        break;
      case 'injuryM87_2d':
      case 'tortureTorment':
      case 'homicideSimple':
      case 'homicideQualifiedDEF':
      case 'earthquakeIntentionalHomicide':
      case 'sexualM102_1':
      case 'sexualHarassmentM105':
      case 'privacyM132_138':
      case 'stateSecretsM326_339':
      case 'mit2937':
      case 'organizedCrimeM220':
        r = R_TWO_THIRDS;
        break;
      case 'stateSecurityCh456':
        r = inOrg ? R_TWO_THIRDS : R_HALF;
        break;
      case 'sexualAssaultAbuseM102_2_103':
      case 'sexualMinorM104_2_3':
      case 'drugTraffickingM188':
      case 'terrorism3713':
        r = isChild ? R_TWO_THIRDS : R_THREE_QUARTERS;
        break;
    }
  }
  if (!isOrgScope) return r;
  if (ver === 'v2014_pre6545' || ver === 'v2014_6545' || ver === 'v2016_671') {
    return isChild ? r : maxInfazRatio(r, R_THREE_QUARTERS);
  }
  return maxInfazRatio(r, R_TWO_THIRDS);
}

interface VersionCrResult {
  crDays: number;
  ratio: InfazRatio;
  cappedByM108_2: boolean;
}

export function determinateCrUnderVersionInfaz(
  ver: InfazLawVersion,
  days: number,
  c: InfazOffenseClass,
  isChild: boolean,
  inOrg: boolean,
  recidKind: InfazRecidivismKind,
  priorSentenceDays: number,
): VersionCrResult | null {
  const effRecid: InfazRecidivismKind = isChild ? 'none' : recidKind;
  const baseR = baseRatioUnderVersionInfaz(ver, c, isChild, inOrg);
  const baseCr = applyInfazRatio(days, baseR);
  if (effRecid === 'none') {
    return { crDays: baseCr, ratio: baseR, cappedByM108_2: false };
  }
  if (effRecid === 'first') {
    const recidRatio =
      ver === 'v2014_pre6545' || ver === 'v2014_6545' || ver === 'v2016_671' ? R_THREE_QUARTERS : R_TWO_THIRDS;
    const r1 = maxInfazRatio(baseR, recidRatio);
    const rawCr = applyInfazRatio(days, r1);
    const capped = Math.min(rawCr, baseCr + Math.max(0, Math.floor(priorSentenceDays)));
    return { crDays: capped, ratio: r1, cappedByM108_2: capped < rawCr };
  }
  if (ver !== 'v2025_7550') return null;
  const r2 = maxInfazRatio(baseR, R_THREE_QUARTERS);
  return { crDays: applyInfazRatio(days, r2), ratio: r2, cappedByM108_2: false };
}

function isInfazConditionalReleaseBarred(
  sentenceKind: InfazSentenceKind,
  offense: InfazOffenseClass,
  inOrg: boolean,
  terrorDisqualified: boolean,
  commutedFromDeathPenalty: boolean,
  offEpoch: number,
): boolean {
  const m17Applies = offense === 'terrorism3713' && offEpoch >= EPOCH_3713;
  if (m17Applies && terrorDisqualified) return true;
  if (sentenceKind === 'aggravatedLife') {
    if (offense === 'terrorism3713') return m17Applies;
    if (offense === 'stateSecurityCh456') return inOrg;
    return false;
  }
  if (sentenceKind === 'life') {
    return m17Applies && commutedFromDeathPenalty;
  }
  return false;
}

interface SingleCrMeta {
  barred: boolean;
  crDays: number;
  ratioKind: 'barred' | 'convertedFine' | 'fraction' | 'years';
  ratioNum: number;
  ratioDen: number;
  ratioYears: number;
  ratioCappedByM108_2: boolean;
}

function singleInfazCr(
  sentenceKind: InfazSentenceKind,
  sentenceDays: number,
  offense: InfazOffenseClass,
  offEpoch: number,
  evalEpoch: number,
  isChild: boolean,
  inOrg: boolean,
  recidKind: InfazRecidivismKind,
  priorSentenceDays: number,
  victimIsChild: boolean,
  terrorDisqualified: boolean,
  commutedFromDeathPenalty: boolean,
): SingleCrMeta {
  if (isInfazConditionalReleaseBarred(sentenceKind, offense, inOrg, terrorDisqualified, commutedFromDeathPenalty, offEpoch)) {
    return {
      barred: true,
      crDays: 0,
      ratioKind: 'barred',
      ratioNum: 0,
      ratioDen: 0,
      ratioYears: 0,
      ratioCappedByM108_2: false,
    };
  }
  const effRecid: InfazRecidivismKind = isChild ? 'none' : recidKind;
  const orgAdult = !isChild && (inOrg || offense === 'organizedCrimeM220' || offense === 'terrorism3713');
  const post6545 = offEpoch >= EPOCH_6545;

  if (sentenceKind === 'convertedFine') {
    const capped = isChild ? 0 : Math.min(sentenceDays, 3 * INFAZ_DAYS_PER_YEAR);
    return {
      barred: false,
      crDays: capped,
      ratioKind: 'convertedFine',
      ratioNum: 1,
      ratioDen: 1,
      ratioYears: 0,
      ratioCappedByM108_2: false,
    };
  }

  const isM108_9Offense =
    offense === 'sexualAssaultAbuseM102_2_103' ||
    offense === 'sexualMinorM104_2_3' ||
    offense === 'drugTraffickingM188';

  if (sentenceKind === 'aggravatedLife') {
    if (effRecid === 'second' && evalEpoch < EPOCH_LAW7550) {
      return {
        barred: true,
        crDays: 0,
        ratioKind: 'barred',
        ratioNum: 0,
        ratioDen: 0,
        ratioYears: 0,
        ratioCappedByM108_2: false,
      };
    }
    const yrs =
      victimIsChild && post6545
        ? 39
        : effRecid !== 'none'
          ? 39
          : post6545 && isM108_9Offense
            ? isChild
              ? 30
              : 39
            : orgAdult
              ? 36
              : 30;
    return {
      barred: false,
      crDays: yrs * INFAZ_DAYS_PER_YEAR,
      ratioKind: 'years',
      ratioNum: 0,
      ratioDen: 0,
      ratioYears: yrs,
      ratioCappedByM108_2: false,
    };
  }
  if (sentenceKind === 'life') {
    if (effRecid === 'second' && evalEpoch < EPOCH_LAW7550) {
      return {
        barred: true,
        crDays: 0,
        ratioKind: 'barred',
        ratioNum: 0,
        ratioDen: 0,
        ratioYears: 0,
        ratioCappedByM108_2: false,
      };
    }
    const yrs =
      victimIsChild && post6545
        ? 33
        : effRecid !== 'none'
          ? 33
          : post6545 && isM108_9Offense
            ? isChild
              ? 24
              : 33
            : orgAdult
              ? 30
              : 24;
    return {
      barred: false,
      crDays: yrs * INFAZ_DAYS_PER_YEAR,
      ratioKind: 'years',
      ratioNum: 0,
      ratioDen: 0,
      ratioYears: yrs,
      ratioCappedByM108_2: false,
    };
  }

  const versions = applicableLawVersionsInfaz(offEpoch, evalEpoch);
  let best: VersionCrResult | null = null;
  for (const ver of versions) {
    const cand = determinateCrUnderVersionInfaz(ver, sentenceDays, offense, isChild, inOrg, recidKind, priorSentenceDays);
    if (cand !== null && (best === null || cand.crDays < best.crDays)) {
      best = cand;
    }
  }
  if (best === null) {
    return {
      barred: true,
      crDays: 0,
      ratioKind: 'barred',
      ratioNum: 0,
      ratioDen: 0,
      ratioYears: 0,
      ratioCappedByM108_2: false,
    };
  }
  return {
    barred: false,
    crDays: best.crDays,
    ratioKind: 'fraction',
    ratioNum: best.ratio.num,
    ratioDen: best.ratio.den,
    ratioYears: 0,
    ratioCappedByM108_2: best.cappedByM108_2,
  };
}

function childCreditMultipliersInfaz(c: InfazOffenseClass, offEpoch: number, evalEpoch: number): [number, number] {
  const gec6InForce = evalEpoch >= EPOCH_LAW7242;
  const law7593InForce = evalEpoch >= EPOCH_LAW7593;
  if (gec6InForce && offEpoch <= EPOCH_GECICI6) return [3, 2];
  if (!law7593InForce || offEpoch < EPOCH_LAW7593) return [2, 1];
  if (isExcludedFromLaw7593ChildCredit(c)) return [1, 1];
  return [2, 1];
}

function institutionalCreditForPhysicalDaysInfaz(
  physDays: number,
  cap15: number,
  cap18: number,
  m15: number,
  m18: number,
): number {
  const mult15 = Math.max(1, m15);
  const mult18 = Math.max(1, m18);
  const d15 = Math.min(physDays, cap15);
  const rem1 = physDays - d15;
  const d18 = Math.min(rem1, cap18);
  const dAdult = rem1 - d18;
  return d15 * mult15 + d18 * mult18 + dAdult;
}

function physicalDaysForCreditInfaz(
  neededCredit: number,
  cap15: number,
  cap18: number,
  m15: number,
  m18: number,
): number {
  const mult15 = Math.max(1, m15);
  const mult18 = Math.max(1, m18);
  const maxCred15 = cap15 * mult15;
  if (neededCredit <= maxCred15) {
    return infazCeilDiv(neededCredit, mult15);
  }
  const rem1 = neededCredit - maxCred15;
  const maxCred18 = cap18 * mult18;
  if (rem1 <= maxCred18) {
    return cap15 + infazCeilDiv(rem1, mult18);
  }
  return cap15 + cap18 + (rem1 - maxCred18);
}

function solveInstitutionalAndDsInfaz(
  crCredit: number,
  dsCap: number,
  minFloor: number,
  cap15: number,
  cap18: number,
  m15: number,
  m18: number,
): { netPrison: number; appliedDs: number } {
  const allInPrisonPhys = physicalDaysForCreditInfaz(crCredit, cap15, cap18, m15, m18);
  const neededInstCredit = crCredit - Math.min(crCredit, dsCap);
  const rawPhys = physicalDaysForCreditInfaz(neededInstCredit, cap15, cap18, m15, m18);
  const boundedFloor = Math.min(allInPrisonPhys, minFloor);
  const netPrison = Math.min(allInPrisonPhys, Math.max(rawPhys, boundedFloor));
  const earnedCredit = institutionalCreditForPhysicalDaysInfaz(netPrison, cap15, cap18, m15, m18);
  const appliedDs = crCredit - Math.min(crCredit, earnedCredit);
  return { netPrison, appliedDs };
}

export function computeInfaz5275(inp: InfazExecutionInput): InfazExecutionResult {
  const isChild = Boolean(inp.isChildAtOffense);
  const inOrg = Boolean(inp.inOrganization);
  const recidKind: InfazRecidivismKind = inp.recidivismKind ?? 'none';
  const priorDays = Math.max(0, Math.floor(inp.priorSentenceDays ?? 0));
  const victimIsChild = Boolean(inp.victimIsChild);
  const terrorDisqualified = Boolean(inp.terrorDisqualified);
  const commutedFromDeathPenalty = Boolean(inp.commutedFromDeathPenalty);
  const convictAge = Math.max(0, Math.floor(inp.convictAge ?? 30));
  const isWomanWithChild0to6 = Boolean(inp.isWomanWithChild0to6);
  const medicalInability: InfazMedicalInabilityStatus = inp.medicalInability ?? 'none';
  const daysCapUnder15 = Math.max(0, Math.floor(inp.daysCapUnder15 ?? 0));
  const daysCap15To18 = Math.max(0, Math.floor(inp.daysCap15To18 ?? 0));
  const gecici10Path: InfazGecici10Path = inp.gecici10Path ?? 'none';
  const sentenceDays = Math.max(0, Math.floor(inp.sentenceDays));
  const offEpoch = toEpochDay(fromIsoDate(inp.offenseDateIso));
  const evalEpoch = toEpochDay(fromIsoDate(inp.evaluationDateIso ?? DEFAULT_INFAZ_EVAL_ISO));
  const effRecid: InfazRecidivismKind = isChild ? 'none' : recidKind;

  if (inp.sentenceKind === 'convertedFine') {
    if (isChild) {
      return {
        conditionalReleaseBarred: false,
        isConvertedFine: true,
        childConvertedFineDisallowed: true,
        conditionalReleaseCreditDays: 0,
        allInPrisonPhysicalDays: 0,
        earnedInstitutionalCreditDays: 0,
        baseDsWindowDays: 0,
        gecici10BonusDays: 0,
        minInstitutionalFloorDays: 0,
        appliedDsDays: 0,
        netPrisonDays: 0,
        effectiveRecidivism: 'none',
        law7550FloorApplied: false,
        gecici6Applied: false,
        gecici10Applied: false,
        communityWorkPrecedesImprisonment: false,
        ratioKind: 'convertedFine',
        ratioNum: 1,
        ratioDen: 1,
        ratioYears: 0,
        ratioCappedByM108_2: false,
      };
    }
    const capped = Math.min(sentenceDays, 3 * INFAZ_DAYS_PER_YEAR);
    return {
      conditionalReleaseBarred: false,
      isConvertedFine: true,
      childConvertedFineDisallowed: false,
      conditionalReleaseCreditDays: capped,
      allInPrisonPhysicalDays: capped,
      earnedInstitutionalCreditDays: capped,
      baseDsWindowDays: 0,
      gecici10BonusDays: 0,
      minInstitutionalFloorDays: capped,
      appliedDsDays: 0,
      netPrisonDays: capped,
      effectiveRecidivism: effRecid,
      law7550FloorApplied: false,
      gecici6Applied: false,
      gecici10Applied: false,
      communityWorkPrecedesImprisonment: true,
      ratioKind: 'convertedFine',
      ratioNum: 1,
      ratioDen: 1,
      ratioYears: 0,
      ratioCappedByM108_2: false,
    };
  }

  const single = singleInfazCr(
    inp.sentenceKind,
    sentenceDays,
    inp.offense,
    offEpoch,
    evalEpoch,
    isChild,
    inOrg,
    recidKind,
    priorDays,
    victimIsChild,
    terrorDisqualified,
    commutedFromDeathPenalty,
  );
  if (single.barred) {
    return {
      conditionalReleaseBarred: true,
      isConvertedFine: false,
      childConvertedFineDisallowed: false,
      conditionalReleaseCreditDays: 0,
      allInPrisonPhysicalDays: 0,
      earnedInstitutionalCreditDays: 0,
      baseDsWindowDays: 0,
      gecici10BonusDays: 0,
      minInstitutionalFloorDays: 0,
      appliedDsDays: 0,
      netPrisonDays: 0,
      effectiveRecidivism: effRecid,
      law7550FloorApplied: false,
      gecici6Applied: false,
      gecici10Applied: false,
      communityWorkPrecedesImprisonment: false,
      ratioKind: 'barred',
      ratioNum: 0,
      ratioDen: 0,
      ratioYears: 0,
      ratioCappedByM108_2: false,
    };
  }

  const crCredit = single.crDays;
  const [m15, m18] = isChild ? childCreditMultipliersInfaz(inp.offense, offEpoch, evalEpoch) : [1, 1];
  const allInPrisonPhys = physicalDaysForCreditInfaz(crCredit, daysCapUnder15, daysCap15To18, m15, m18);

  const gec6InForce = evalEpoch >= EPOCH_LAW7242;
  const khk671InForce = evalEpoch >= EPOCH_KHK671_EFF;
  const gec10InForce = evalEpoch >= EPOCH_LAW7456;
  const law7550InForce = evalEpoch >= EPOCH_LAW7550;

  const preGec6 = gec6InForce && offEpoch <= EPOCH_GECICI6;
  const preKhk671 = !gec6InForce && khk671InForce && offEpoch <= EPOCH_KHK671_CUTOFF;
  const preGec10 = gec10InForce && offEpoch <= EPOCH_GECICI10;
  const postLaw7550 = law7550InForce && offEpoch >= EPOCH_LAW7550;

  const g6_1 = preGec6 && isInfazGecici6_1Eligible(inp.offense);
  const g6_2 = preGec6 && isInfazGecici6_2Eligible(inp.offense);
  const khk671Ds = preKhk671 && isKhk671EligibleInfaz(inp.offense);
  const stdDs = g6_1
    ? 3 * INFAZ_DAYS_PER_YEAR
    : khk671Ds
      ? 2 * INFAZ_DAYS_PER_YEAR
      : 1 * INFAZ_DAYS_PER_YEAR;
  const womanDs = !isWomanWithChild0to6 ? 0 : g6_2 ? 4 * INFAZ_DAYS_PER_YEAR : 2 * INFAZ_DAYS_PER_YEAR;
  const age70Ds = convictAge >= 70 && g6_2 ? 4 * INFAZ_DAYS_PER_YEAR : 0;
  let illnessDs = 0;
  if (medicalInability === 'hospitalBoardOnly') {
    illnessDs = convictAge >= 65 && g6_2 ? crCredit : 0;
  } else if (medicalInability === 'atkApproved') {
    illnessDs = convictAge >= 65 && g6_2 ? crCredit : 3 * INFAZ_DAYS_PER_YEAR;
  }
  const baseDs = Math.max(stdDs, womanDs, age70Ds, illnessDs);
  const gec6Illness = medicalInability !== 'none' && convictAge >= 65;
  const gec6Used =
    (g6_1 && baseDs === 3 * INFAZ_DAYS_PER_YEAR) ||
    (g6_2 && (isWomanWithChild0to6 || convictAge >= 70 || gec6Illness));

  const gec10StatuteEligible = preGec10 && isInfazGecici10_6Eligible(inp.offense, inOrg);
  const totalImposedDays = inp.sentenceKind === 'determinate' ? sentenceDays : 10 * INFAZ_DAYS_PER_YEAR;
  let gec10Active = false;
  let gec10MinStay = 0;
  if (gec10StatuteEligible) {
    if (gecici10Path === 'alreadyInOpen') {
      gec10Active = true;
      gec10MinStay = 3 * INFAZ_DAYS_PER_MONTH;
    } else if (gecici10Path === 'closedToOpen_within3Y') {
      const closedMin = totalImposedDays < 10 * INFAZ_DAYS_PER_YEAR ? 1 * INFAZ_DAYS_PER_MONTH : 3 * INFAZ_DAYS_PER_MONTH;
      gec10Active = true;
      gec10MinStay = closedMin + 3 * INFAZ_DAYS_PER_MONTH;
    }
  }
  const gec10Bonus = gec10Active ? 3 * INFAZ_DAYS_PER_YEAR : 0;

  const law7550Applies = postLaw7550 && baseDs > 0;
  const law7550Min = law7550Applies ? Math.min(allInPrisonPhys, Math.max(5, infazCeilDiv(allInPrisonPhys, 10))) : 0;

  const no10 = solveInstitutionalAndDsInfaz(crCredit, baseDs, law7550Min, daysCapUnder15, daysCap15To18, m15, m18);
  const with10 = solveInstitutionalAndDsInfaz(
    crCredit,
    baseDs + gec10Bonus,
    gec10MinStay,
    daysCapUnder15,
    daysCap15To18,
    m15,
    m18,
  );

  const usedGec10 = gec10Active && with10.netPrison < no10.netPrison;
  const netPrison = usedGec10 ? with10.netPrison : no10.netPrison;
  const appliedDs = usedGec10 ? with10.appliedDs : no10.appliedDs;
  const usedFloor = usedGec10 ? Math.min(allInPrisonPhys, gec10MinStay) : law7550Min;
  const earnedCred = institutionalCreditForPhysicalDaysInfaz(netPrison, daysCapUnder15, daysCap15To18, m15, m18);

  return {
    conditionalReleaseBarred: false,
    isConvertedFine: false,
    childConvertedFineDisallowed: false,
    conditionalReleaseCreditDays: crCredit,
    allInPrisonPhysicalDays: allInPrisonPhys,
    earnedInstitutionalCreditDays: earnedCred,
    baseDsWindowDays: baseDs,
    gecici10BonusDays: usedGec10 ? gec10Bonus : 0,
    minInstitutionalFloorDays: usedFloor,
    appliedDsDays: appliedDs,
    netPrisonDays: netPrison,
    effectiveRecidivism: effRecid,
    law7550FloorApplied: law7550Applies && !usedGec10,
    gecici6Applied: gec6Used,
    gecici10Applied: usedGec10,
    communityWorkPrecedesImprisonment: false,
    ratioKind: single.ratioKind,
    ratioNum: single.ratioNum,
    ratioDen: single.ratioDen,
    ratioYears: single.ratioYears,
    ratioCappedByM108_2: single.ratioCappedByM108_2,
  };
}

export interface InfazAggregatedItem {
  sentenceKind: InfazSentenceKind;
  sentenceDays: number;
  offense: InfazOffenseClass;
  offenseDateIso: string;
  evaluationDateIso?: string;
  isChildAtOffense?: boolean;
  inOrganization?: boolean;
  recidivismKind?: InfazRecidivismKind;
  priorSentenceDays?: number;
  victimIsChild?: boolean;
  terrorDisqualified?: boolean;
  commutedFromDeathPenalty?: boolean;
}

export type InfazIctimaOutcomeKind = 'barred' | 'unsupportedMixedRegime' | 'computed';

export interface InfazIctimaResult {
  outcomeKind: InfazIctimaOutcomeKind;
  rawSumDays: number;
  ceilingDays: number;
  effectiveCrDays: number;
  convertedFineDays: number;
  cappedByCeiling: boolean;
}

function hasM108LifeRegimeInfaz(it: InfazAggregatedItem): boolean {
  if (it.sentenceKind !== 'aggravatedLife' && it.sentenceKind !== 'life') return false;
  const post6545 = toEpochDay(fromIsoDate(it.offenseDateIso)) >= EPOCH_6545;
  if (it.victimIsChild && post6545) return true;
  if (it.isChildAtOffense) return false;
  const recid = it.recidivismKind ?? 'none';
  return (
    recid !== 'none' ||
    (post6545 &&
      (it.offense === 'sexualAssaultAbuseM102_2_103' ||
        it.offense === 'sexualMinorM104_2_3' ||
        it.offense === 'drugTraffickingM188'))
  );
}

export function aggregateInfaz5275(items: InfazAggregatedItem[]): InfazIctimaResult {
  let rawSum = 0;
  let regularCount = 0;
  let fineCappedSum = 0;
  let fineCount = 0;
  let aggCount = 0;
  let lifeCount = 0;
  let detCount = 0;
  let hasOrgAdult = false;
  let hasRecidAdult = false;
  let anyM108Life = false;

  for (const it of items) {
    const isChild = Boolean(it.isChildAtOffense);
    const inOrg = Boolean(it.inOrganization);
    const recid = it.recidivismKind ?? 'none';
    const days = Math.max(0, Math.floor(it.sentenceDays));

    if (it.sentenceKind === 'convertedFine') {
      if (!isChild) {
        fineCappedSum += Math.min(days, 3 * INFAZ_DAYS_PER_YEAR);
        fineCount += 1;
      }
      continue;
    }

    regularCount += 1;
    if (hasM108LifeRegimeInfaz(it)) anyM108Life = true;

    const res = singleInfazCr(
      it.sentenceKind,
      days,
      it.offense,
      toEpochDay(fromIsoDate(it.offenseDateIso)),
      toEpochDay(fromIsoDate(it.evaluationDateIso ?? DEFAULT_INFAZ_EVAL_ISO)),
      isChild,
      inOrg,
      recid,
      it.priorSentenceDays ?? 0,
      Boolean(it.victimIsChild),
      Boolean(it.terrorDisqualified),
      Boolean(it.commutedFromDeathPenalty),
    );
    if (res.barred) {
      return {
        outcomeKind: 'barred',
        rawSumDays: 0,
        ceilingDays: 0,
        effectiveCrDays: 0,
        convertedFineDays: 0,
        cappedByCeiling: false,
      };
    }
    rawSum += res.crDays;
    if (it.sentenceKind === 'aggravatedLife') aggCount += 1;
    else if (it.sentenceKind === 'life') lifeCount += 1;
    else detCount += 1;
    if (!isChild && (inOrg || it.offense === 'organizedCrimeM220' || it.offense === 'terrorism3713')) {
      hasOrgAdult = true;
    }
    if (!isChild && recid !== 'none') {
      hasRecidAdult = true;
    }
  }

  const convertedFineDays =
    fineCount <= 1
      ? Math.min(fineCappedSum, 3 * INFAZ_DAYS_PER_YEAR)
      : Math.min(fineCappedSum, 5 * INFAZ_DAYS_PER_YEAR);

  if (regularCount <= 1) {
    return {
      outcomeKind: 'computed',
      rawSumDays: rawSum,
      ceilingDays: rawSum,
      effectiveCrDays: rawSum,
      convertedFineDays,
      cappedByCeiling: false,
    };
  }

  if (anyM108Life) {
    return {
      outcomeKind: 'unsupportedMixedRegime',
      rawSumDays: 0,
      ceilingDays: 0,
      effectiveCrDays: 0,
      convertedFineDays: 0,
      cappedByCeiling: false,
    };
  }

  let ceiling = 40 * INFAZ_DAYS_PER_YEAR;
  if (aggCount >= 2 || (aggCount >= 1 && lifeCount >= 1) || (aggCount >= 1 && detCount >= 1)) {
    ceiling = (hasOrgAdult ? 40 : 36) * INFAZ_DAYS_PER_YEAR;
  } else if (lifeCount >= 2 || (lifeCount >= 1 && detCount >= 1)) {
    ceiling = (hasOrgAdult ? 34 : 30) * INFAZ_DAYS_PER_YEAR;
  } else if (detCount >= 2) {
    ceiling = (hasOrgAdult || hasRecidAdult ? 32 : 28) * INFAZ_DAYS_PER_YEAR;
  }

  const effective = Math.min(rawSum, ceiling);
  return {
    outcomeKind: 'computed',
    rawSumDays: rawSum,
    ceilingDays: ceiling,
    effectiveCrDays: effective,
    convertedFineDays,
    cappedByCeiling: rawSum > ceiling,
  };
}

// =============================================================================
// 11. 5510 Emeklilik ve EYT Matrisi (TrLaw.Codes.Emeklilik5510 1:1 TS aynası)
// =============================================================================

export type EmeklilikGender = 'female' | 'male';
export type EmeklilikStatus = 's4a' | 's4b' | 's4c';
export type EmeklilikPath = 'full' | 'partialAge' | 'disability50to59' | 'disability40to49';
export type EmeklilikCohort = 'pre1999Sep8' | 'mid1999To2008Apr30' | 'post2008May1';
export type EmeklilikStatusRule = 'law2829Last7Years' | 'law5510TotalMajority';
export type EmeklilikOutcomeKind =
  | 'computed'
  | 'needs2002ServiceData'
  | 'needs1999ServiceData'
  | 'needsTaxDeductionRight'
  | 'needsLast7YearsData'
  | 'requires4cAtClaim'
  | 'contradictoryFulfillment'
  | 'claimBeforeCommencement';

export interface Emeklilik5510Input {
  gender: EmeklilikGender;
  birthDateIso: string;
  firstInsuranceDateIso: string;
  firstEntryStatus?: EmeklilikStatus;
  paidOn15th?: boolean;
  emancipatedMinorStart?: boolean;
  hasPre2008Law5434Status?: boolean;
  disabilityBeforeWork?: boolean;
  hasTaxDeductionRight?: boolean;
  preStartBorrowDays?: number;
  path?: EmeklilikPath;
  last7y4a?: number;
  last7y4b?: number;
  last7y4c?: number;
  total4a?: number;
  total4b?: number;
  total4c?: number;
  lastStatus?: EmeklilikStatus;
  secondLastStatus?: EmeklilikStatus;
  premiumFulfillmentDateIso?: string;
  claimDateIso?: string;
  serviceDaysAt2002Ref?: number | null;
  serviceDaysAt1999Ref?: number | null;
  hasSeverelyDisabledChild?: boolean;
  post2008CareDays?: number;
  // m.28/2-(a) gun sayisinin doldugu tarih; yalniz m.28/3 diger yas okumasini raporlamak icin.
  fullDaysFulfillmentDateIso?: string;
}

export interface Emeklilik5510Result {
  outcomeKind: EmeklilikOutcomeKind;
  effectiveStartIso: string;
  insurancePeriodStartIso: string;
  cohort: EmeklilikCohort;
  statusRule: EmeklilikStatusRule;
  determinedStatus: EmeklilikStatus;
  eytApplies: boolean;
  april30TextOverlapFlag: boolean;
  gecici7_7BlockedBorrow: boolean;
  law5434BorrowNoBackshift: boolean;
  pre7538TaxRegimeApplied: boolean;
  requiredPremiumDays: number;
  requiredInsuranceYears: number;
  statutoryAgeYears: number | null;
  preEytAgeYears: number | null;
  careChildBonusDays: number;
  careChildAgeReductionDays: number;
  effectiveTotalPremiumDays: number;
  premiumSatisfied: boolean;
  insurancePeriodSatisfied: boolean;
  ageSatisfied: boolean;
  eligibleNow: boolean;
  earliestAgeDateIso: string | null;
  earliestPeriodDateIso: string | null;
  // m.38/2 metninde olmayan kazai rust istisnasina dayanan sonuc.
  emancipationExceptionReadingApplied: boolean;
  // Talep tam 03.03.2023'te: Gecici m.95 "yururluk tarihinden sonra" der.
  eytBoundaryDayFlag: boolean;
  partialAgeAlternativeReadingYears: number | null;
  gecici4StatusReadingFlag: boolean;
  // 4/b, 4/c: kalan sure 17 (kadin) / 22 (erkek) tam yili asiyor; son bent yasi okumaya duyarli.
  fullAgeLastRowReadingFlag: boolean;
}

const DEFAULT_EMEKLILIK_CLAIM_ISO = '2026-12-10';

function dateKeySimple(d: SimpleDate): number {
  return d.year * 10000 + d.month * 100 + d.day;
}

function dateLeSimple(a: SimpleDate, b: SimpleDate): boolean {
  return dateKeySimple(a) <= dateKeySimple(b);
}

function dateLtSimple(a: SimpleDate, b: SimpleDate): boolean {
  return dateKeySimple(a) < dateKeySimple(b);
}

function dateMaxSimple(a: SimpleDate, b: SimpleDate): SimpleDate {
  return dateLeSimple(a, b) ? b : a;
}

function subSgkYmdSimple(dt: SimpleDate, sgkDays: number): SimpleDate {
  const days = Math.max(0, Math.floor(sgkDays));
  if (days === 0) return { year: dt.year, month: dt.month, day: dt.day };
  const subY = Math.floor(days / 360);
  const remAfterY = days % 360;
  const subM = Math.floor(remAfterY / 30);
  const subD = remAfterY % 30;
  const dayAfterD = dt.day > subD ? dt.day - subD : dt.day + 30 - subD;
  const borrowM = dt.day > subD ? 0 : 1;
  const totalSubM = subM + borrowM;
  const totalCurMonths = dt.year * 12 + (dt.month - 1);
  const totalSubMonths = subY * 12 + totalSubM;
  if (totalCurMonths <= totalSubMonths) {
    return { year: 1, month: 1, day: 1 };
  }
  const newTotalMonths = totalCurMonths - totalSubMonths;
  const ny = Math.floor(newTotalMonths / 12);
  const nm = (newTotalMonths % 12) + 1;
  const md = daysInMonth(ny, nm);
  return { year: ny, month: nm, day: Math.min(dayAfterD, md) };
}

function addYearsClampedSimple(d: SimpleDate, yrs: number): SimpleDate {
  const ny = d.year + yrs;
  const md = daysInMonth(ny, d.month);
  return { year: ny, month: d.month, day: Math.min(d.day, md) };
}

function pickMajorityStatus5510(
  d4a: number,
  d4b: number,
  d4c: number,
  lastStatus: EmeklilikStatus,
  secondLastStatus: EmeklilikStatus,
): EmeklilikStatus {
  const mx = Math.max(d4a, d4b, d4c);
  const aIsMax = d4a === mx;
  const bIsMax = d4b === mx;
  const cIsMax = d4c === mx;
  const isMax = (st: EmeklilikStatus) => (st === 's4a' ? aIsMax : st === 's4b' ? bIsMax : cIsMax);
  const maxCount = (aIsMax ? 1 : 0) + (bIsMax ? 1 : 0) + (cIsMax ? 1 : 0);
  if (maxCount === 1) {
    return aIsMax ? 's4a' : bIsMax ? 's4b' : 's4c';
  }
  if (isMax(lastStatus)) return lastStatus;
  if (isMax(secondLastStatus)) return secondLastStatus;
  if (aIsMax) return 's4a';
  if (bIsMax) return 's4b';
  return 's4c';
}

// periodStart: sigortalilik suresi baslangici (506 m.60/G), tescil tarihi degil.
function is506Gecici81ATs(gender: EmeklilikGender, periodStart: SimpleDate): boolean {
  const k = dateKeySimple(periodStart);
  return gender === 'female' ? k <= 19810908 : k <= 19760908;
}

function table506Gecici81ABTs(gender: EmeklilikGender, periodStart: SimpleDate): [number | null, number] {
  const k = dateKeySimple(periodStart);
  if (gender === 'female') {
    if (k <= 19810908) return [null, 5000];
    if (k <= 19840523) return [40, 5000];
    if (k <= 19850523) return [41, 5000];
    if (k <= 19860523) return [42, 5075];
    if (k <= 19870523) return [43, 5150];
    if (k <= 19880523) return [44, 5225];
    if (k <= 19890523) return [45, 5300];
    if (k <= 19900523) return [46, 5375];
    if (k <= 19910523) return [47, 5450];
    if (k <= 19920523) return [48, 5525];
    if (k <= 19930523) return [49, 5600];
    if (k <= 19940523) return [50, 5675];
    if (k <= 19950523) return [51, 5750];
    if (k <= 19960523) return [52, 5825];
    if (k <= 19970523) return [53, 5900];
    if (k <= 19980523) return [54, 5975];
    if (k <= 19990523) return [55, 5975];
    return [56, 5975];
  }
  if (k <= 19760908) return [null, 5000];
  if (k <= 19790523) return [44, 5000];
  if (k <= 19801123) return [45, 5000];
  if (k <= 19820523) return [46, 5075];
  if (k <= 19831123) return [47, 5150];
  if (k <= 19850523) return [48, 5225];
  if (k <= 19861123) return [49, 5300];
  if (k <= 19880523) return [50, 5375];
  if (k <= 19891123) return [51, 5450];
  if (k <= 19910523) return [52, 5525];
  if (k <= 19921123) return [53, 5600];
  if (k <= 19940523) return [54, 5675];
  if (k <= 19951123) return [55, 5750];
  if (k <= 19970523) return [56, 5825];
  if (k <= 19981123) return [57, 5900];
  return [58, 5975];
}

function age506Gecici81CTs(gender: EmeklilikGender, milestone: SimpleDate): number {
  const k = dateKeySimple(milestone);
  if (gender === 'female') {
    if (k <= 20020523) return 50;
    if (k <= 20050523) return 52;
    if (k <= 20080523) return 54;
    if (k <= 20110523) return 56;
    return 58;
  }
  if (k <= 20020523) return 55;
  if (k <= 20050523) return 56;
  if (k <= 20080523) return 57;
  if (k <= 20110523) return 58;
  if (k <= 20140523) return 59;
  return 60;
}

function agePreEyt4b4cFullTs(
  status: EmeklilikStatus,
  gender: EmeklilikGender,
  serviceDaysAt2002Ref: number,
  serviceDaysAt1999Ref: number | null,
): number | null {
  const target = gender === 'female' ? 7200 : 9000;
  if (serviceDaysAt1999Ref !== null) {
    const d1999 = Math.max(0, Math.floor(serviceDaysAt1999Ref));
    if (d1999 >= target) return null;
    if (status === 's4b' && target - d1999 <= 720) return null;
    if (status === 's4c' && target - d1999 < 720) return gender === 'female' ? 38 : 43;
  }
  const d = Math.max(0, Math.floor(serviceDaysAt2002Ref));
  const rem = Math.max(0, target - d);
  if (gender === 'female') {
    if (rem <= 720) return 40;
    if (rem <= 1080) return 41;
    if (rem <= 1440) return 42;
    if (rem <= 1800) return 43;
    if (rem <= 2160) return 44;
    if (rem <= 2520) return 45;
    if (rem <= 2880) return 46;
    if (rem <= 3240) return 47;
    if (rem <= 3600) return 48;
    if (rem <= 3960) return 49;
    if (rem <= 4320) return 50;
    if (rem <= 4680) return 51;
    if (rem <= 5040) return 52;
    if (rem <= 5400) return 53;
    if (rem <= 5760) return 54;
    if (rem <= 6120) return 55;
    // 2002'de 3 tam yildan az hizmet: yas kademelendirilmez
    return 58;
  }
  if (rem <= 720) return 44;
  if (rem <= 1260) return 45;
  if (rem <= 1800) return 46;
  if (rem <= 2340) return 47;
  if (rem <= 2880) return 48;
  if (rem <= 3420) return 49;
  if (rem <= 3960) return 50;
  if (rem <= 4500) return 51;
  if (rem <= 5040) return 52;
  if (rem <= 5580) return 53;
  if (rem <= 6120) return 54;
  if (rem <= 6660) return 55;
  if (rem <= 7200) return 56;
  if (rem <= 7740) return 57;
  if (rem <= 7920) return 58;
  // 2002'de 3 tam yildan az hizmet: yas kademelendirilmez
  return 60;
}

function age1479Gecici10PartialTs(gender: EmeklilikGender, milestone: SimpleDate): number {
  const k = dateKeySimple(milestone);
  if (gender === 'female') {
    if (k <= 20011001) return 50;
    if (k <= 20031001) return 51;
    if (k <= 20051001) return 52;
    if (k <= 20071001) return 53;
    if (k <= 20091001) return 54;
    return 56;
  }
  if (k <= 20011001) return 55;
  if (k <= 20031001) return 56;
  if (k <= 20051001) return 56;
  if (k <= 20071001) return 57;
  if (k <= 20091001) return 57;
  return 58;
}

function age5510M28StepTs(gender: EmeklilikGender, fulfill: SimpleDate): number {
  const y = fulfill.year;
  if (gender === 'female') {
    if (y <= 2035) return 58;
    if (y <= 2037) return 59;
    if (y <= 2039) return 60;
    if (y <= 2041) return 61;
    if (y <= 2043) return 62;
    if (y <= 2045) return 63;
    if (y <= 2047) return 64;
    return 65;
  }
  if (y <= 2035) return 60;
  if (y <= 2037) return 61;
  if (y <= 2039) return 62;
  if (y <= 2041) return 63;
  if (y <= 2043) return 64;
  return 65;
}

function partial4aPremium5510Gecici6Ts(startYear: number): number {
  if (startYear <= 2008) return 4600;
  return Math.min(5400, 4600 + 100 * (startYear - 2008));
}

function disability4aPremiumPost7538Ts(is50to59: boolean, startYear: number): number {
  if (is50to59) {
    return startYear <= 2008 ? 3700 : Math.min(4320, 3700 + 100 * (startYear - 2008));
  }
  return startYear <= 2008 ? 4100 : Math.min(4680, 4100 + 100 * (startYear - 2008));
}

function disability4aPre7538ThirdDegreeTs(effStart: SimpleDate): [number, number] {
  const k = dateKeySimple(effStart);
  if (k <= 19910806) return [15, 3600];
  if (k <= 19940806) return [16, 3760];
  if (k <= 19970806) return [17, 3920];
  if (k <= 20000806) return [18, 4080];
  if (k <= 20030806) return [19, 4240];
  return [20, 4400];
}

function parseCivilIsoDate(iso: string): SimpleDate {
  const [ys, ms, ds] = iso.split('-');
  const year = Math.max(1, Number(ys) || 2026);
  const month = Math.min(12, Math.max(1, Number(ms) || 1));
  const maxD = daysInMonth(year, month);
  const day = Math.min(maxD, Math.max(1, Number(ds) || 1));
  return { year, month, day };
}

export function computeEmeklilik5510(inp: Emeklilik5510Input): Emeklilik5510Result {
  const birth = parseCivilIsoDate(inp.birthDateIso);
  const firstIns = parseCivilIsoDate(inp.firstInsuranceDateIso);
  const firstEntryStatus: EmeklilikStatus = inp.firstEntryStatus ?? 's4a';
  const paidOn15th = Boolean(inp.paidOn15th);
  const emancipatedMinorStart = Boolean(inp.emancipatedMinorStart);
  const hasPre2008Law5434Status = Boolean(inp.hasPre2008Law5434Status);
  const disabilityBeforeWork = Boolean(inp.disabilityBeforeWork);
  const hasTaxDeductionRight = inp.hasTaxDeductionRight === true;
  const borrow = Math.max(0, Math.floor(inp.preStartBorrowDays ?? 0));
  const path: EmeklilikPath = inp.path ?? 'full';
  const last7y4a = Math.max(0, Math.floor(inp.last7y4a ?? 0));
  const last7y4b = Math.max(0, Math.floor(inp.last7y4b ?? 0));
  const last7y4c = Math.max(0, Math.floor(inp.last7y4c ?? 0));
  const total4a = Math.max(0, Math.floor(inp.total4a ?? 0));
  const total4b = Math.max(0, Math.floor(inp.total4b ?? 0));
  const total4c = Math.max(0, Math.floor(inp.total4c ?? 0));
  const lastStatus: EmeklilikStatus = inp.lastStatus ?? 's4a';
  const secondLastStatus: EmeklilikStatus = inp.secondLastStatus ?? 's4b';
  const claimIso = inp.claimDateIso ?? DEFAULT_EMEKLILIK_CLAIM_ISO;
  const fulfillDate = parseCivilIsoDate(inp.premiumFulfillmentDateIso ?? claimIso);
  const claimDate = parseCivilIsoDate(claimIso);
  const serviceDaysAt2002Ref =
    inp.serviceDaysAt2002Ref === null || inp.serviceDaysAt2002Ref === undefined
      ? null
      : Math.max(0, Math.floor(inp.serviceDaysAt2002Ref));
  const serviceDaysAt1999Ref =
    inp.serviceDaysAt1999Ref === null || inp.serviceDaysAt1999Ref === undefined
      ? null
      : Math.max(0, Math.floor(inp.serviceDaysAt1999Ref));
  const hasCareChild = Boolean(inp.hasSeverelyDisabledChild);
  const post2008CareDays = Math.max(0, Math.floor(inp.post2008CareDays ?? 0));

  const date1981Apr1: SimpleDate = { year: 1981, month: 4, day: 1 };
  const date1999Sep8: SimpleDate = { year: 1999, month: 9, day: 8 };
  const date2008Apr30: SimpleDate = { year: 2008, month: 4, day: 30 };
  const date2008Oct1: SimpleDate = { year: 2008, month: 10, day: 1 };
  const date2008Oct15: SimpleDate = { year: 2008, month: 10, day: 15 };
  const dateEytEff: SimpleDate = { year: 2023, month: 3, day: 3 };
  const dateLaw7538Eff: SimpleDate = { year: 2025, month: 1, day: 15 };

  const octCutoff = firstEntryStatus === 's4c' && paidOn15th ? date2008Oct15 : date2008Oct1;
  const law5434BorrowNoBackshift =
    firstEntryStatus === 's4c' && dateLtSimple(firstIns, octCutoff) && borrow > 0;
  const gec77Blocked = firstEntryStatus === 's4c' && dateLeSimple(octCutoff, firstIns) && borrow > 0;
  const effStart =
    firstEntryStatus === 's4c' && borrow > 0 ? firstIns : subSgkYmdSimple(firstIns, borrow);

  const periodStart =
    (emancipatedMinorStart && firstEntryStatus !== 's4a') ||
    (firstEntryStatus === 's4a' && dateLtSimple(effStart, date1981Apr1))
      ? effStart
      : dateMaxSimple(effStart, addYearsClampedSimple(birth, 18));

  const cohort: EmeklilikCohort = dateLeSimple(effStart, date1999Sep8)
    ? 'pre1999Sep8'
    : dateLeSimple(effStart, date2008Apr30)
      ? 'mid1999To2008Apr30'
      : 'post2008May1';

  const april30Overlap = dateKeySimple(effStart) === dateKeySimple(date2008Apr30);
  const statusRule: EmeklilikStatusRule = dateLtSimple(effStart, octCutoff)
    ? 'law2829Last7Years'
    : 'law5510TotalMajority';

  const noLast7y = last7y4a + last7y4b + last7y4c === 0;
  const status =
    statusRule === 'law2829Last7Years' && !noLast7y
      ? pickMajorityStatus5510(last7y4a, last7y4b, last7y4c, lastStatus, secondLastStatus)
      : pickMajorityStatus5510(total4a, total4b, total4c, lastStatus, secondLastStatus);
  const missingLast7Years =
    statusRule === 'law2829Last7Years' && noLast7y && [total4a, total4b, total4c].filter((d) => d > 0).length > 1;

  const rawTotalDays = total4a + total4b + total4c;
  const qualifyingCareDays = Math.min(post2008CareDays, rawTotalDays);
  const careBonus = inp.gender === 'female' && hasCareChild ? Math.floor(qualifyingCareDays / 4) : 0;
  const effTotalDays = rawTotalDays + careBonus;
  const eytInForce = dateLeSimple(dateEytEff, claimDate);
  const law7538InForce = dateLeSimple(dateLaw7538Eff, claimDate);
  const isOld5434Participant =
    (firstEntryStatus === 's4c' && dateLtSimple(effStart, octCutoff)) || hasPre2008Law5434Status;

  let outcomeBase: EmeklilikOutcomeKind = 'computed';
  let reqPrem = 0;
  let reqYears = 0;
  let statAge: number | null = null;
  let preEytAge: number | null = null;
  let eytApplies = false;
  let pre7538Applied = false;

  if (path === 'disability50to59') {
    if (status === 's4c' && isOld5434Participant) {
      reqPrem = disabilityBeforeWork ? 5400 : 5760;
      reqYears = 0;
      if (dateLtSimple(claimDate, octCutoff)) outcomeBase = 'claimBeforeCommencement';
      else if (lastStatus !== 's4c') outcomeBase = 'requires4cAtClaim';
    } else if (status === 's4a' && dateLtSimple(effStart, octCutoff) && !law7538InForce) {
      const [yOld, pOld] = disability4aPre7538ThirdDegreeTs(effStart);
      reqPrem = pOld;
      reqYears = yOld;
      pre7538Applied = true;
      if (!hasTaxDeductionRight) outcomeBase = 'needsTaxDeductionRight';
    } else {
      reqPrem = status === 's4a' ? disability4aPremiumPost7538Ts(true, effStart.year) : 4320;
      reqYears = 16;
      if (dateLtSimple(claimDate, octCutoff)) outcomeBase = 'claimBeforeCommencement';
    }
  } else if (path === 'disability40to49') {
    if (status === 's4c' && isOld5434Participant) {
      reqPrem = disabilityBeforeWork ? 5400 : 6480;
      reqYears = 0;
      if (dateLtSimple(claimDate, octCutoff)) outcomeBase = 'claimBeforeCommencement';
      else if (lastStatus !== 's4c') outcomeBase = 'requires4cAtClaim';
    } else if (status === 's4a' && dateLtSimple(effStart, octCutoff) && !law7538InForce) {
      const [yOld, pOld] = disability4aPre7538ThirdDegreeTs(effStart);
      reqPrem = pOld;
      reqYears = yOld;
      pre7538Applied = true;
      if (!hasTaxDeductionRight) outcomeBase = 'needsTaxDeductionRight';
    } else {
      reqPrem = status === 's4a' ? disability4aPremiumPost7538Ts(false, effStart.year) : 4680;
      reqYears = 18;
      if (dateLtSimple(claimDate, octCutoff)) outcomeBase = 'claimBeforeCommencement';
    }
  } else if (path === 'full') {
    if (cohort === 'pre1999Sep8') {
      if (status === 's4a') {
        const [preA, pr] = table506Gecici81ABTs(inp.gender, periodStart);
        reqPrem = pr;
        reqYears = inp.gender === 'female' ? 20 : 25;
        preEytAge = preA;
        if (eytInForce) {
          statAge = null;
          eytApplies = preA !== null;
        } else {
          statAge = preA;
        }
      } else {
        reqPrem = inp.gender === 'female' ? 7200 : 9000;
        if (eytInForce) {
          statAge = null;
          preEytAge = null;
          eytApplies = true;
        } else if (serviceDaysAt2002Ref !== null) {
          const target = inp.gender === 'female' ? 7200 : 9000;
          const needs1999 =
            serviceDaysAt1999Ref === null &&
            (status === 's4b' ? serviceDaysAt2002Ref >= target - 720 : serviceDaysAt2002Ref > target - 720);
          if (needs1999) {
            outcomeBase = 'needs1999ServiceData';
          } else {
            const exactAge = agePreEyt4b4cFullTs(status, inp.gender, serviceDaysAt2002Ref, serviceDaysAt1999Ref);
            statAge = exactAge;
            preEytAge = exactAge;
          }
        } else if (serviceDaysAt1999Ref !== null) {
          const target = inp.gender === 'female' ? 7200 : 9000;
          if (serviceDaysAt1999Ref >= target || (status === 's4b' && target - serviceDaysAt1999Ref <= 720)) {
            statAge = null;
            preEytAge = null;
          } else if (status === 's4c' && target - serviceDaysAt1999Ref < 720) {
            const a = inp.gender === 'female' ? 38 : 43;
            statAge = a;
            preEytAge = a;
          } else {
            outcomeBase = 'needs2002ServiceData';
          }
        } else {
          outcomeBase = 'needs2002ServiceData';
        }
      }
    } else if (cohort === 'mid1999To2008Apr30') {
      const baseAge = inp.gender === 'female' ? 58 : 60;
      reqPrem = status === 's4a' ? 7000 : 9000;
      statAge = baseAge;
      preEytAge = baseAge;
    } else {
      // 5510 Gecici m.7: 30.04.2008 sonrasi ilk tescillerde (5434 dahil) m.28/2
      reqPrem = status === 's4a' ? 7200 : 9000;
      const stepAge = age5510M28StepTs(inp.gender, fulfillDate);
      statAge = stepAge;
      preEytAge = stepAge;
    }
  } else {
    // partialAge
    if (cohort === 'pre1999Sep8') {
      if (status === 's4a') {
        if (is506Gecici81ATs(inp.gender, periodStart)) {
          const preservedAge = inp.gender === 'female' ? 50 : 55;
          reqPrem = 3600;
          reqYears = 15;
          statAge = preservedAge;
          preEytAge = preservedAge;
        } else {
          const age50or55Date = addYearsClampedSimple(birth, inp.gender === 'female' ? 50 : 55);
          const period15Date = addYearsClampedSimple(periodStart, 15);
          const milestone = dateMaxSimple(fulfillDate, dateMaxSimple(age50or55Date, period15Date));
          const rAge = age506Gecici81CTs(inp.gender, milestone);
          reqPrem = 3600;
          reqYears = 15;
          statAge = rAge;
          preEytAge = rAge;
        }
      } else if (status === 's4b') {
        const age50or55Date = addYearsClampedSimple(birth, inp.gender === 'female' ? 50 : 55);
        const milestone = dateMaxSimple(fulfillDate, age50or55Date);
        const rAge = age1479Gecici10PartialTs(inp.gender, milestone);
        reqPrem = 5400;
        statAge = rAge;
        preEytAge = rAge;
      } else {
        reqPrem = 5400;
        statAge = 61;
        preEytAge = 61;
      }
    } else if (cohort === 'mid1999To2008Apr30') {
      if (status === 's4a') {
        const rAge = inp.gender === 'female' ? 58 : 60;
        reqPrem = 4500;
        reqYears = 25;
        statAge = rAge;
        preEytAge = rAge;
      } else if (status === 's4b') {
        const rAge = inp.gender === 'female' ? 60 : 62;
        reqPrem = 5400;
        statAge = rAge;
        preEytAge = rAge;
      } else {
        reqPrem = 5400;
        statAge = 61;
        preEytAge = 61;
      }
    } else {
      // 5510 Gecici m.7: 30.04.2008 sonrasi ilk tescillerde (5434 dahil) m.28/3
      reqPrem = status === 's4a' ? partial4aPremium5510Gecici6Ts(effStart.year) : 5400;
      const rAge = Math.min(65, age5510M28StepTs(inp.gender, fulfillDate) + 3);
      statAge = rAge;
      preEytAge = rAge;
    }
  }

  const fulfillContradiction =
    effTotalDays >= reqPrem && dateLtSimple(claimDate, fulfillDate);
  const finalOutcome: EmeklilikOutcomeKind = fulfillContradiction
    ? 'contradictoryFulfillment'
    : missingLast7Years
      ? 'needsLast7YearsData'
      : outcomeBase;

  const earliestAgeDate =
    statAge === null ? null : subSgkYmdSimple(addYearsClampedSimple(birth, statAge), careBonus);
  const earliestPeriodDate = reqYears === 0 ? null : addYearsClampedSimple(periodStart, reqYears);

  const premOk = effTotalDays >= reqPrem && dateLeSimple(fulfillDate, claimDate);
  const periodOk = earliestPeriodDate === null ? true : dateLeSimple(earliestPeriodDate, claimDate);
  const ageOk = earliestAgeDate === null ? true : dateLeSimple(earliestAgeDate, claimDate);

  return {
    outcomeKind: finalOutcome,
    effectiveStartIso: toIsoDate(effStart),
    insurancePeriodStartIso: toIsoDate(periodStart),
    cohort,
    statusRule,
    determinedStatus: status,
    eytApplies,
    april30TextOverlapFlag: april30Overlap,
    gecici7_7BlockedBorrow: gec77Blocked,
    law5434BorrowNoBackshift,
    pre7538TaxRegimeApplied: pre7538Applied,
    requiredPremiumDays: reqPrem,
    requiredInsuranceYears: reqYears,
    statutoryAgeYears: statAge,
    preEytAgeYears: preEytAge,
    careChildBonusDays: careBonus,
    careChildAgeReductionDays: statAge !== null ? careBonus : 0,
    effectiveTotalPremiumDays: effTotalDays,
    premiumSatisfied: premOk,
    insurancePeriodSatisfied: periodOk,
    ageSatisfied: ageOk,
    eligibleNow: finalOutcome === 'computed' && premOk && periodOk && ageOk,
    earliestAgeDateIso: earliestAgeDate ? toIsoDate(earliestAgeDate) : null,
    earliestPeriodDateIso: earliestPeriodDate ? toIsoDate(earliestPeriodDate) : null,
    emancipationExceptionReadingApplied:
      emancipatedMinorStart &&
      firstEntryStatus !== 's4a' &&
      dateLtSimple(effStart, addYearsClampedSimple(birth, 18)),
    eytBoundaryDayFlag: dateKeySimple(claimDate) === dateKeySimple(dateEytEff),
    partialAgeAlternativeReadingYears:
      path === 'partialAge' && cohort === 'post2008May1' && inp.fullDaysFulfillmentDateIso
        ? ((alt) => (alt === statAge ? null : alt))(
            Math.min(65, age5510M28StepTs(inp.gender, parseCivilIsoDate(inp.fullDaysFulfillmentDateIso)) + 3),
          )
        : null,
    gecici4StatusReadingFlag:
      (path === 'disability50to59' || path === 'disability40to49') &&
      isOld5434Participant &&
      lastStatus === 's4c' &&
      status !== 's4c',
    fullAgeLastRowReadingFlag:
      path === 'full' &&
      cohort === 'pre1999Sep8' &&
      status === 's4b' &&
      statAge !== null &&
      serviceDaysAt2002Ref !== null &&
      serviceDaysAt2002Ref !== undefined &&
      (inp.gender === 'female' ? 7200 - serviceDaysAt2002Ref > 17 * 360 : 9000 - serviceDaysAt2002Ref > 22 * 360),
  };
}

// =============================================================================
// 12. 4721 TMK Miras, Red, Halefiyet ve Tenkis (TrLaw.Codes.MirasTenkis4721)
// =============================================================================

export type HeirStatus4721 =
  | 'alive'
  | 'predeceased'
  | 'renounced'
  | 'disinherited'
  | 'unworthy'
  | 'waivedForValue'
  | 'waivedGratuitous';

export type SpouseStatus4721 = 'none' | 'alive' | 'renounced' | 'disinherited' | 'unworthy' | 'waived';

export interface ChildRoot4721 {
  status: HeirStatus4721;
  isAdopted?: boolean;
  activeDescendantCount?: number;
  allDescendantsRenounced?: boolean;
  contractPreservesDescendants?: boolean;
}

export interface ParentRoot4721 {
  status: HeirStatus4721;
  activeSiblingCount?: number;
  allSiblingsRenounced?: boolean;
  contractPreservesDescendants?: boolean;
  // Kollardan kacinda yerini yegenler aliyor (5650 oncesi 1/8 yalniz bizzat sag kardesin).
  siblingBranchesThroughNephews?: number;
}

export interface GrandparentRoot4721 {
  kind: 'alive' | 'childrenAlive' | 'cousinsOnly' | 'renounced' | 'empty';
  count?: number;
  cousinsCount?: number;
}

export interface SuccessionTreeInput4721 {
  spouse: SpouseStatus4721;
  firstZumre: ChildRoot4721[];
  secondMother: ParentRoot4721;
  secondFather: ParentRoot4721;
  thirdMatGm: GrandparentRoot4721;
  thirdMatGf: GrandparentRoot4721;
  thirdPatGm: GrandparentRoot4721;
  thirdPatGf: GrandparentRoot4721;
}

export type SuccessionOutcomeKind4721 =
  | 'normalFirstZumre'
  | 'normalSecondZumre'
  | 'normalThirdZumre'
  | 'spouseOnly'
  | 'spouseTakesAllM613'
  | 'insolvencyLiquidationM612'
  | 'stateM501'
  | 'deathDateNotCovered';

export interface SuccessionSharesResult4721 {
  outcomeKind: SuccessionOutcomeKind4721;
  spouseLegal: Frac;
  spouseReserved: Frac;
  firstZumreTotalLegal: Frac;
  firstZumreTotalRes: Frac;
  activeChildBranches: number;
  secondMotherLegal: Frac;
  secondMotherReserved: Frac;
  secondFatherLegal: Frac;
  secondFatherReserved: Frac;
  thirdTotalLegal: Frac;
  thirdMatGmLegal: Frac;
  thirdMatGfLegal: Frac;
  thirdPatGmLegal: Frac;
  thirdPatGfLegal: Frac;
  stateLegal: Frac;
  totalReserved: Frac;
  disposablePortion: Frac;
}

export type DispositionKind4721 = 'willPrivate' | 'giftPrivate' | 'willPublic' | 'giftPublic';

// m.561: lehine kazandirma yapilan yasal mirasci; `child:i` firstZumre listesindeki sira.
export type HeirRef4721 = 'spouse' | 'mother' | 'father' | `child:${number}`;

export interface DispositionItem4721 {
  id: number;
  kind: DispositionKind4721;
  amount: number | bigint | string;
  dateKey: number;
  beneficiary?: HeirRef4721 | null;
}

export interface AbatementEntry4721 {
  id: number;
  kind: DispositionKind4721;
  original: number;
  originalBig: bigint;
  dateKey: number;
  abatedM519: number;
  abatedM519Big: bigint;
  abatedM560: number;
  abatedM560Big: bigint;
  abated: number;
  abatedBig: bigint;
  remaining: number;
  remainingBig: bigint;
}

export interface TenkisInput4721 {
  tree: SuccessionTreeInput4721;
  // Olum tarihi (YYYY-MM-DD); 4722 m.17. Eksik veya 2002 oncesiyse hesap yapilmaz.
  deathDateIso: string;
  grossAssets: number | bigint | string;
  debtsAndExpenses: number | bigint | string;
  dispositions: DispositionItem4721[];
}

export interface TenkisResult4721 {
  shares: SuccessionSharesResult4721;
  netEstate: number;
  netEstateBig: bigint;
  subjectInterVivosAdded: number;
  subjectInterVivosAddedBig: bigint;
  calculationBaseEstate: number;
  calculationBaseEstateBig: bigint;
  totalReservedAmount: number;
  totalReservedAmountBig: bigint;
  disposableAmount: number;
  disposableAmountBig: bigint;
  totalDispositions: number;
  totalDispositionsBig: bigint;
  unfundedWillExcess: number;
  unfundedWillExcessBig: bigint;
  pureReservedDeficit: number;
  pureReservedDeficitBig: bigint;
  violationDeficit: number;
  violationDeficitBig: bigint;
  totalAbatedM519: number;
  totalAbatedM519Big: bigint;
  totalAbated: number;
  totalAbatedBig: bigint;
  totalReduction: number;
  totalReductionBig: bigint;
  abatedFromPrivateWills: number;
  abatedFromPrivateWillsBig: bigint;
  abatedFromPrivateGifts: number;
  abatedFromPrivateGiftsBig: bigint;
  abatedFromPublicWills: number;
  abatedFromPublicWillsBig: bigint;
  abatedFromPublicGifts: number;
  abatedFromPublicGiftsBig: bigint;
  entries: AbatementEntry4721[];
  abatablePrivateWillsBig: bigint;
  // Borc aktifi asarsa diger okuma (net tereke once 0, bagislar sonra); farkli degilse null.
  calculationBaseIfNetFlooredFirstBig: bigint | null;
  tenkisApplicable: boolean;
  timeLimitNote: string;
}

function gcd4721(a: number, b: number): number {
  let x = Math.abs(a);
  let y = Math.abs(b);
  while (y !== 0) {
    const t = x % y;
    x = y;
    y = t;
  }
  return x || 1;
}

function fracNorm(f: Frac): Frac {
  if (f.den === 0 || f.num === 0) return { num: 0, den: 1 };
  const g = gcd4721(f.num, f.den);
  return { num: f.num / g, den: f.den / g };
}

function fracAdd(a: Frac, b: Frac): Frac {
  return fracNorm({ num: a.num * b.den + b.num * a.den, den: a.den * b.den });
}

function fracMul(a: Frac, b: Frac): Frac {
  return fracNorm({ num: a.num * b.num, den: a.den * b.den });
}

function fracSub(a: Frac, b: Frac): Frac {
  if (a.num * b.den >= b.num * a.den) {
    return fracNorm({ num: a.num * b.den - b.num * a.den, den: a.den * b.den });
  }
  return { num: 0, den: 1 };
}

function heirAllowsRep4721(s: HeirStatus4721): boolean {
  return s !== 'alive' && s !== 'waivedForValue';
}

function childAllowsRep4721(c: ChildRoot4721): boolean {
  return heirAllowsRep4721(c.status) || (c.status === 'waivedForValue' && Boolean(c.contractPreservesDescendants));
}

function childNearestAccepted4721(c: ChildRoot4721): boolean {
  return c.status === 'alive' || (c.status !== 'renounced' && childAllowsRep4721(c) && (c.activeDescendantCount ?? 0) > 0);
}

function childNearestRenounced4721(c: ChildRoot4721): boolean {
  return (
    c.status === 'renounced' ||
    (c.status !== 'alive' &&
      childAllowsRep4721(c) &&
      (c.activeDescendantCount ?? 0) === 0 &&
      Boolean(c.allDescendantsRenounced))
  );
}

function childIsActive4721(c: ChildRoot4721): boolean {
  return c.status === 'alive' || (childAllowsRep4721(c) && (c.activeDescendantCount ?? 0) > 0);
}

function parentAllowsRep4721(p: ParentRoot4721): boolean {
  return heirAllowsRep4721(p.status) || (p.status === 'waivedForValue' && Boolean(p.contractPreservesDescendants));
}

function parentNearestAccepted4721(p: ParentRoot4721): boolean {
  return p.status === 'alive' || (p.status !== 'renounced' && parentAllowsRep4721(p) && (p.activeSiblingCount ?? 0) > 0);
}

function parentNearestRenounced4721(p: ParentRoot4721): boolean {
  return (
    p.status === 'renounced' ||
    (p.status !== 'alive' &&
      parentAllowsRep4721(p) &&
      (p.activeSiblingCount ?? 0) === 0 &&
      Boolean(p.allSiblingsRenounced))
  );
}

function parentIsActive4721(p: ParentRoot4721): boolean {
  return p.status === 'alive' || (parentAllowsRep4721(p) && (p.activeSiblingCount ?? 0) > 0);
}

function gpNearestAccepted4721(spouseCalledAtOpening: boolean, g: GrandparentRoot4721): boolean {
  if (g.kind === 'alive') return true;
  if (g.kind === 'childrenAlive') return (g.count ?? 0) > 0;
  if (g.kind === 'cousinsOnly') return !spouseCalledAtOpening && (g.count ?? 0) > 0;
  return false;
}

function gpIsActive4721(spouseTakes: boolean, g: GrandparentRoot4721): boolean {
  if (g.kind === 'alive') return true;
  if (g.kind === 'childrenAlive') return (g.count ?? 0) > 0;
  if (g.kind === 'cousinsOnly') return !spouseTakes && (g.count ?? 0) > 0;
  if (g.kind === 'renounced') return (g.count ?? 0) > 0 || (!spouseTakes && (g.cousinsCount ?? 0) > 0);
  return false;
}

export function computeSuccessionTree4721(inp: SuccessionTreeInput4721): SuccessionSharesResult4721 {
  const Z: Frac = { num: 0, den: 1 };
  const ONE: Frac = { num: 1, den: 1 };
  const spouseTakes = inp.spouse === 'alive';
  const anyFirstAccepted = inp.firstZumre.some(childNearestAccepted4721);
  const anyFirstRenounced = inp.firstZumre.some(childNearestRenounced4721);
  const allFirstNearestRenounced = !anyFirstAccepted && anyFirstRenounced;
  const activeChildren = inp.firstZumre.filter(childIsActive4721);

  const emptyBase = (kind: SuccessionOutcomeKind4721): SuccessionSharesResult4721 => ({
    outcomeKind: kind,
    spouseLegal: Z,
    spouseReserved: Z,
    firstZumreTotalLegal: Z,
    firstZumreTotalRes: Z,
    activeChildBranches: 0,
    secondMotherLegal: Z,
    secondMotherReserved: Z,
    secondFatherLegal: Z,
    secondFatherReserved: Z,
    thirdTotalLegal: Z,
    thirdMatGmLegal: Z,
    thirdMatGfLegal: Z,
    thirdPatGmLegal: Z,
    thirdPatGfLegal: Z,
    stateLegal: Z,
    totalReserved: Z,
    disposablePortion: ONE,
  });

  if (allFirstNearestRenounced && !spouseTakes) {
    return emptyBase('insolvencyLiquidationM612');
  }
  if (allFirstNearestRenounced && spouseTakes) {
    const spR: Frac = { num: 3, den: 4 };
    return {
      ...emptyBase('spouseTakesAllM613'),
      spouseLegal: ONE,
      spouseReserved: spR,
      totalReserved: spR,
      disposablePortion: fracSub(ONE, spR),
    };
  }
  if (anyFirstAccepted) {
    const spL: Frac = spouseTakes ? { num: 1, den: 4 } : Z;
    const z1L: Frac = spouseTakes ? { num: 3, den: 4 } : ONE;
    const z1R = fracMul(z1L, { num: 1, den: 2 });
    const totR = fracAdd(spL, z1R);
    return {
      ...emptyBase('normalFirstZumre'),
      spouseLegal: spL,
      spouseReserved: spL,
      firstZumreTotalLegal: z1L,
      firstZumreTotalRes: z1R,
      activeChildBranches: activeChildren.length,
      totalReserved: totR,
      disposablePortion: fracSub(ONE, totR),
    };
  }

  const allSecondNearestRenounced =
    !parentNearestAccepted4721(inp.secondMother) &&
    !parentNearestAccepted4721(inp.secondFather) &&
    (parentNearestRenounced4721(inp.secondMother) || parentNearestRenounced4721(inp.secondFather));
  if (allSecondNearestRenounced && !spouseTakes) {
    return emptyBase('insolvencyLiquidationM612');
  }

  const mAct = parentIsActive4721(inp.secondMother);
  const fAct = parentIsActive4721(inp.secondFather);
  if (mAct || fAct) {
    const spL: Frac = spouseTakes ? { num: 1, den: 2 } : Z;
    const z2L: Frac = spouseTakes ? { num: 1, den: 2 } : ONE;
    const mL = mAct && fAct ? fracMul(z2L, { num: 1, den: 2 }) : mAct ? z2L : Z;
    const fL = mAct && fAct ? fracMul(z2L, { num: 1, den: 2 }) : fAct ? z2L : Z;
    const mR = inp.secondMother.status === 'alive' ? fracMul(mL, { num: 1, den: 4 }) : Z;
    const fR = inp.secondFather.status === 'alive' ? fracMul(fL, { num: 1, den: 4 }) : Z;
    const totR = fracAdd(spL, fracAdd(mR, fR));
    return {
      ...emptyBase('normalSecondZumre'),
      spouseLegal: spL,
      spouseReserved: spL,
      secondMotherLegal: mL,
      secondMotherReserved: mR,
      secondFatherLegal: fL,
      secondFatherReserved: fR,
      totalReserved: totR,
      disposablePortion: fracSub(ONE, totR),
    };
  }

  const spouseCalledAtOpening = inp.spouse === 'alive' || inp.spouse === 'renounced';
  const z3NearestAccepted =
    gpNearestAccepted4721(spouseCalledAtOpening, inp.thirdMatGm) ||
    gpNearestAccepted4721(spouseCalledAtOpening, inp.thirdMatGf) ||
    gpNearestAccepted4721(spouseCalledAtOpening, inp.thirdPatGm) ||
    gpNearestAccepted4721(spouseCalledAtOpening, inp.thirdPatGf);
  const z3AnyRenounced =
    inp.thirdMatGm.kind === 'renounced' ||
    inp.thirdMatGf.kind === 'renounced' ||
    inp.thirdPatGm.kind === 'renounced' ||
    inp.thirdPatGf.kind === 'renounced';
  if (!z3NearestAccepted && !spouseTakes && (z3AnyRenounced || inp.spouse === 'renounced')) {
    return emptyBase('insolvencyLiquidationM612');
  }

  const a1 = gpIsActive4721(spouseTakes, inp.thirdMatGm);
  const a2 = gpIsActive4721(spouseTakes, inp.thirdMatGf);
  const b1 = gpIsActive4721(spouseTakes, inp.thirdPatGm);
  const b2 = gpIsActive4721(spouseTakes, inp.thirdPatGf);
  if (a1 || a2 || b1 || b2) {
    const spL: Frac = spouseTakes ? { num: 3, den: 4 } : Z;
    const spR: Frac = spouseTakes ? fracMul(spL, { num: 3, den: 4 }) : Z;
    const z3L: Frac = spouseTakes ? { num: 1, den: 4 } : ONE;
    const matAct = a1 || a2;
    const patAct = b1 || b2;
    const matShare = matAct && patAct ? fracMul(z3L, { num: 1, den: 2 }) : matAct ? z3L : Z;
    const patShare = matAct && patAct ? fracMul(z3L, { num: 1, den: 2 }) : patAct ? z3L : Z;
    const r1 = a1 && a2 ? fracMul(matShare, { num: 1, den: 2 }) : a1 ? matShare : Z;
    const r2 = a1 && a2 ? fracMul(matShare, { num: 1, den: 2 }) : a2 ? matShare : Z;
    const r3 = b1 && b2 ? fracMul(patShare, { num: 1, den: 2 }) : b1 ? patShare : Z;
    const r4 = b1 && b2 ? fracMul(patShare, { num: 1, den: 2 }) : b2 ? patShare : Z;
    return {
      ...emptyBase('normalThirdZumre'),
      spouseLegal: spL,
      spouseReserved: spR,
      thirdTotalLegal: z3L,
      thirdMatGmLegal: r1,
      thirdMatGfLegal: r2,
      thirdPatGmLegal: r3,
      thirdPatGfLegal: r4,
      totalReserved: spR,
      disposablePortion: fracSub(ONE, spR),
    };
  }
  if (spouseTakes) {
    const spR: Frac = { num: 3, den: 4 };
    return {
      ...emptyBase('spouseOnly'),
      spouseLegal: ONE,
      spouseReserved: spR,
      totalReserved: spR,
      disposablePortion: fracSub(ONE, spR),
    };
  }
  return {
    ...emptyBase('stateM501'),
    stateLegal: ONE,
  };
}

function toNatBigInt(v: number | bigint | string): bigint {
  if (typeof v === 'bigint') return v > 0n ? v : 0n;
  if (typeof v === 'string') {
    const cleaned = v.replace(/[\s._,]/g, '').trim();
    if (!/^\d+$/.test(cleaned)) return 0n;
    return BigInt(cleaned);
  }
  if (!Number.isFinite(v) || v <= 0) return 0n;
  return BigInt(Math.floor(v));
}

interface BigDispositionItem {
  id: number;
  kind: DispositionKind4721;
  amountBig: bigint;
  dateKey: number;
  beneficiary?: HeirRef4721 | null;
}

function abateGroupProportionalBigTs(
  items: BigDispositionItem[],
  deficitBig: bigint,
): { entries: AbatementEntry4721[]; cutBig: bigint; remBig: bigint } {
  const totBig = items.reduce((acc, x) => acc + x.amountBig, 0n);
  const actualBig = deficitBig < totBig ? deficitBig : totBig;
  const entries: AbatementEntry4721[] = [];
  let accRem = 0n;
  for (const x of items) {
    const amtBig = x.amountBig;
    if (totBig === 0n || actualBig === 0n) {
      entries.push({
        id: x.id,
        kind: x.kind,
        original: Number(amtBig),
        originalBig: amtBig,
        dateKey: x.dateKey,
        abatedM519: 0,
        abatedM519Big: 0n,
        abatedM560: 0,
        abatedM560Big: 0n,
        abated: 0,
        abatedBig: 0n,
        remaining: Number(amtBig),
        remainingBig: amtBig,
      });
    } else if (actualBig >= totBig) {
      entries.push({
        id: x.id,
        kind: x.kind,
        original: Number(amtBig),
        originalBig: amtBig,
        dateKey: x.dateKey,
        abatedM519: 0,
        abatedM519Big: 0n,
        abatedM560: Number(amtBig),
        abatedM560Big: amtBig,
        abated: Number(amtBig),
        abatedBig: amtBig,
        remaining: 0,
        remainingBig: 0n,
      });
    } else {
      const num = amtBig * actualBig + accRem;
      const q = num / totBig;
      accRem = num % totBig;
      const cutBig = q < amtBig ? q : amtBig;
      const remBig = amtBig - cutBig;
      entries.push({
        id: x.id,
        kind: x.kind,
        original: Number(amtBig),
        originalBig: amtBig,
        dateKey: x.dateKey,
        abatedM519: 0,
        abatedM519Big: 0n,
        abatedM560: Number(cutBig),
        abatedM560Big: cutBig,
        abated: Number(cutBig),
        abatedBig: cutBig,
        remaining: Number(remBig),
        remainingBig: remBig,
      });
    }
  }
  return { entries, cutBig: actualBig, remBig: deficitBig - actualBig };
}

function abateGiftsNewestFirstBigTs(
  items: BigDispositionItem[],
  deficitBig: bigint,
): { entries: AbatementEntry4721[]; cutBig: bigint; remBig: bigint } {
  const sorted = [...items].sort((a, b) => (b.dateKey !== a.dateKey ? b.dateKey - a.dateKey : a.id - b.id));
  const blocks: BigDispositionItem[][] = [];
  for (const it of sorted) {
    const last = blocks[blocks.length - 1];
    if (last && last[0].dateKey === it.dateKey) {
      last.push(it);
    } else {
      blocks.push([it]);
    }
  }
  let remBig = deficitBig;
  let totalCutBig = 0n;
  const entries: AbatementEntry4721[] = [];
  for (const blk of blocks) {
    const r = abateGroupProportionalBigTs(blk, remBig);
    entries.push(...r.entries);
    totalCutBig += r.cutBig;
    remBig = r.remBig;
  }
  return { entries, cutBig: totalCutBig, remBig };
}

function mergeWillEntriesBigTs(
  w519List: AbatementEntry4721[],
  w560List: AbatementEntry4721[],
): AbatementEntry4721[] {
  const out: AbatementEntry4721[] = [];
  const len = Math.min(w519List.length, w560List.length);
  for (let i = 0; i < len; i += 1) {
    const a = w519List[i];
    const b = w560List[i];
    const m519Big = a.abatedBig;
    const m560Big = b.abatedBig;
    const totBig = m519Big + m560Big;
    const remBig = a.originalBig > totBig ? a.originalBig - totBig : 0n;
    out.push({
      id: a.id,
      kind: a.kind,
      original: Number(a.originalBig),
      originalBig: a.originalBig,
      dateKey: a.dateKey,
      abatedM519: Number(m519Big),
      abatedM519Big: m519Big,
      abatedM560: Number(m560Big),
      abatedM560Big: m560Big,
      abated: Number(totBig),
      abatedBig: totBig,
      remaining: Number(remBig),
      remainingBig: remBig,
    });
  }
  return out;
}

function tmk506VersionAtDeathIso4721(iso: string | undefined): 'preLaw5650' | 'postLaw5650' | null {
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(iso ?? '');
  if (!m) return null;
  const [y, mo, d] = [Number(m[1]), Number(m[2]), Number(m[3])];
  if (y < 1900 || y > 2200 || mo < 1 || mo > 12 || d < 1 || d > daysInMonth(y, mo)) return null;
  const key = y * 10000 + mo * 100 + d;
  if (key < 20020101) return null;
  return key < 20070510 ? 'preLaw5650' : 'postLaw5650';
}

function directSiblingPortion4721(p: ParentRoot4721, sideLegal: Frac): Frac {
  const n = p.activeSiblingCount ?? 0;
  if (p.status === 'alive' || n === 0) return { num: 0, den: 1 };
  return fracMul(sideLegal, { num: n - Math.min(n, p.siblingBranchesThroughNephews ?? 0), den: n });
}

// Mulga m.506/3 (5650 oncesi): sag kardesin yasal payinin 1/8'i saklidir.
function computeSuccessionTreeAt4721(
  version: 'preLaw5650' | 'postLaw5650',
  tree: SuccessionTreeInput4721,
): SuccessionSharesResult4721 {
  const s = computeSuccessionTree4721(tree);
  if (version === 'postLaw5650' || s.outcomeKind !== 'normalSecondZumre') return s;
  const eighth: Frac = { num: 1, den: 8 };
  const mAdd = fracMul(directSiblingPortion4721(tree.secondMother, s.secondMotherLegal), eighth);
  const fAdd = fracMul(directSiblingPortion4721(tree.secondFather, s.secondFatherLegal), eighth);
  const totR = fracAdd(s.totalReserved, fracAdd(mAdd, fAdd));
  return {
    ...s,
    secondMotherReserved: fracAdd(s.secondMotherReserved, mAdd),
    secondFatherReserved: fracAdd(s.secondFatherReserved, fAdd),
    totalReserved: totR,
    disposablePortion: fracSub({ num: 1, den: 1 }, totR),
  };
}

function notCoveredShares4721(): SuccessionSharesResult4721 {
  const Z: Frac = { num: 0, den: 1 };
  return {
    outcomeKind: 'deathDateNotCovered',
    spouseLegal: Z, spouseReserved: Z, firstZumreTotalLegal: Z, firstZumreTotalRes: Z,
    activeChildBranches: 0, secondMotherLegal: Z, secondMotherReserved: Z,
    secondFatherLegal: Z, secondFatherReserved: Z, thirdTotalLegal: Z, thirdMatGmLegal: Z,
    thirdMatGfLegal: Z, thirdPatGmLegal: Z, thirdPatGfLegal: Z, stateLegal: Z,
    totalReserved: Z, disposablePortion: Z,
  };
}

interface ReservedUnit4721 {
  ref: HeirRef4721 | null;
  reserved: Frac;
  legal: Frac;
}

function reservedUnits4721(tree: SuccessionTreeInput4721, s: SuccessionSharesResult4721): ReservedUnit4721[] {
  const per: Frac = { num: 1, den: s.activeChildBranches === 0 ? 1 : s.activeChildBranches };
  const parent = (p: ParentRoot4721, h: HeirRef4721, reserved: Frac, legal: Frac): ReservedUnit4721 =>
    p.status === 'alive'
      ? { ref: h, reserved, legal }
      : { ref: null, reserved, legal: directSiblingPortion4721(p, legal) };
  const units: ReservedUnit4721[] = [
    { ref: 'spouse', reserved: s.spouseReserved, legal: s.spouseLegal },
    parent(tree.secondMother, 'mother', s.secondMotherReserved, s.secondMotherLegal),
    parent(tree.secondFather, 'father', s.secondFatherReserved, s.secondFatherLegal),
  ];
  tree.firstZumre.forEach((c, i) => {
    if (!childIsActive4721(c)) return;
    units.push({
      ref: c.status === 'alive' ? `child:${i}` : null,
      reserved: fracMul(s.firstZumreTotalRes, per),
      legal: fracMul(s.firstZumreTotalLegal, per),
    });
  });
  return units;
}

function reservedCeil4721(baseBig: bigint, f: Frac): bigint {
  const n = fracNorm(f);
  return n.den === 0 || n.num === 0 ? 0n : (baseBig * BigInt(n.num) + BigInt(n.den - 1)) / BigInt(n.den);
}

export function computeMirasTenkis4721(inp: TenkisInput4721): TenkisResult4721 {
  const version = tmk506VersionAtDeathIso4721(inp.deathDateIso);
  if (version === null) {
    return computeTenkisWith4721(notCoveredShares4721(), { ...inp, dispositions: [] });
  }
  return computeTenkisWith4721(computeSuccessionTreeAt4721(version, inp.tree), inp);
}

function computeTenkisWith4721(shares: SuccessionSharesResult4721, inp: TenkisInput4721): TenkisResult4721 {
  const grossBig = toNatBigInt(inp.grossAssets);
  const debtsBig = toNatBigInt(inp.debtsAndExpenses);
  const netEstateBig = grossBig > debtsBig ? grossBig - debtsBig : 0n;

  const toBigItem = (d: DispositionItem4721): BigDispositionItem => ({
    id: d.id,
    kind: d.kind,
    amountBig: toNatBigInt(d.amount),
    dateKey: d.dateKey,
    beneficiary: d.beneficiary ?? null,
  });

  const privWills = inp.dispositions.filter((d) => d.kind === 'willPrivate').map(toBigItem);
  const privGifts = inp.dispositions.filter((d) => d.kind === 'giftPrivate').map(toBigItem);
  const pubWills = inp.dispositions.filter((d) => d.kind === 'willPublic').map(toBigItem);
  const pubGifts = inp.dispositions.filter((d) => d.kind === 'giftPublic').map(toBigItem);

  const sumBig = (arr: BigDispositionItem[]) => arr.reduce((a, x) => a + x.amountBig, 0n);
  const interVivosBig = sumBig(privGifts) + sumBig(pubGifts);
  const willsBig = sumBig(privWills) + sumBig(pubWills);
  const grossPlusGifts = grossBig + interVivosBig;
  const baseEstateBig = grossPlusGifts > debtsBig ? grossPlusGifts - debtsBig : 0n;
  const totalReservedBig = reservedCeil4721(baseEstateBig, shares.totalReserved);
  const disposableBig = baseEstateBig > totalReservedBig ? baseEstateBig - totalReservedBig : 0n;
  const totalDispBig = willsBig + interVivosBig;

  // 1. Aşama (TMK m. 519): Tereke mevcudunu aşan vasiyetler önce yalnız vasiyetlerden orantılı düşülür
  const unfundedWillBig = willsBig > netEstateBig ? willsBig - netEstateBig : 0n;
  const allWills = [...privWills, ...pubWills];
  const m519Res = abateGroupProportionalBigTs(allWills, unfundedWillBig);
  const m519PrivEntries = m519Res.entries.slice(0, privWills.length);
  const m519PubEntries = m519Res.entries.slice(privWills.length);
  const fundedPrivWills: BigDispositionItem[] = m519PrivEntries.map((e, idx) => ({
    id: e.id,
    kind: e.kind,
    amountBig: e.remainingBig,
    dateKey: e.dateKey,
    beneficiary: privWills[idx].beneficiary,
  }));
  const remPubWills: BigDispositionItem[] = m519PubEntries.map((e) => ({
    id: e.id,
    kind: e.kind,
    amountBig: e.remainingBig,
    dateKey: e.dateKey,
  }));

  // 2. Aşama (TMK m. 560 & m. 570): Saf saklı pay açığı (<= totalReservedBig; borç açığı ve m. 519 hariç)
  const netEstateForHeirsBig = netEstateBig > willsBig ? netEstateBig - willsBig : 0n;
  const aggregateDeficitBig =
    totalReservedBig > netEstateForHeirsBig ? totalReservedBig - netEstateForHeirsBig : 0n;
  const units = reservedUnits4721(inp.tree, shares);
  const reservedOf = (h: HeirRef4721): bigint => {
    const u = units.find((x) => x.ref === h);
    return u ? reservedCeil4721(baseEstateBig, u.reserved) : 0n;
  };
  let pureReservedDeficitBig = aggregateDeficitBig;
  if (privWills.some((d) => d.beneficiary && reservedOf(d.beneficiary) > 0n)) {
    // m.560: her mirascinin alamadigi sakli payin toplami, nisap asimiyla sinirli.
    const shortfall = units.reduce((acc, u) => {
      const fromResidue =
        u.legal.den === 0 ? 0n : (netEstateForHeirsBig * BigInt(u.legal.num)) / BigInt(u.legal.den);
      const fromWills = u.ref
        ? fundedPrivWills.reduce((a, x) => a + (x.beneficiary === u.ref ? x.amountBig : 0n), 0n)
        : 0n;
      const need = reservedCeil4721(baseEstateBig, u.reserved);
      const got = fromResidue + fromWills;
      return acc + (need > got ? need - got : 0n);
    }, 0n);
    if (shortfall < pureReservedDeficitBig) pureReservedDeficitBig = shortfall;
  }
  // m.561: sakli pay sahibi lehine vasiyetin sakli payi kadari korunur, yalniz asan kisim tenkise aciktir.
  // Koruma ayni kisiye yapilan vasiyetlere tutarlariyla orantili dagitilir (m.561, m.563).
  const legacyTotals = new Map<HeirRef4721, bigint>();
  for (const x of fundedPrivWills) {
    if (x.beneficiary) legacyTotals.set(x.beneficiary, (legacyTotals.get(x.beneficiary) ?? 0n) + x.amountBig);
  }
  const seen = new Map<HeirRef4721, bigint>();
  const remPrivWills: BigDispositionItem[] = fundedPrivWills.map((x) => {
    if (!x.beneficiary) return x;
    const total = legacyTotals.get(x.beneficiary) ?? 0n;
    if (total === 0n) return x;
    const reserved = reservedOf(x.beneficiary);
    const prot = reserved < total ? reserved : total;
    const before = seen.get(x.beneficiary) ?? 0n;
    const after = before + x.amountBig;
    seen.set(x.beneficiary, after);
    const share = (prot * after) / total - (prot * before) / total;
    return { ...x, amountBig: x.amountBig - share };
  });

  const t1 = abateGroupProportionalBigTs(remPrivWills, pureReservedDeficitBig);
  const t2 = abateGiftsNewestFirstBigTs(privGifts, t1.remBig);
  const t3 = abateGroupProportionalBigTs(remPubWills, t2.remBig);
  const t4 = abateGiftsNewestFirstBigTs(pubGifts, t3.remBig);

  const e1 = mergeWillEntriesBigTs(m519PrivEntries, t1.entries);
  const e3 = mergeWillEntriesBigTs(m519PubEntries, t3.entries);
  const totM560Big = t1.cutBig + t2.cutBig + t3.cutBig + t4.cutBig;
  const totalReductionBig = m519Res.cutBig + totM560Big;

  return {
    shares,
    netEstate: Number(netEstateBig),
    netEstateBig,
    subjectInterVivosAdded: Number(interVivosBig),
    subjectInterVivosAddedBig: interVivosBig,
    calculationBaseEstate: Number(baseEstateBig),
    calculationBaseEstateBig: baseEstateBig,
    totalReservedAmount: Number(totalReservedBig),
    totalReservedAmountBig: totalReservedBig,
    disposableAmount: Number(disposableBig),
    disposableAmountBig: disposableBig,
    totalDispositions: Number(totalDispBig),
    totalDispositionsBig: totalDispBig,
    unfundedWillExcess: Number(unfundedWillBig),
    unfundedWillExcessBig: unfundedWillBig,
    pureReservedDeficit: Number(pureReservedDeficitBig),
    pureReservedDeficitBig,
    violationDeficit: Number(pureReservedDeficitBig),
    violationDeficitBig: pureReservedDeficitBig,
    totalAbatedM519: Number(m519Res.cutBig),
    totalAbatedM519Big: m519Res.cutBig,
    totalAbated: Number(totM560Big),
    totalAbatedBig: totM560Big,
    totalReduction: Number(totalReductionBig),
    totalReductionBig,
    abatedFromPrivateWills: Number(t1.cutBig),
    abatedFromPrivateWillsBig: t1.cutBig,
    abatedFromPrivateGifts: Number(t2.cutBig),
    abatedFromPrivateGiftsBig: t2.cutBig,
    abatedFromPublicWills: Number(t3.cutBig),
    abatedFromPublicWillsBig: t3.cutBig,
    abatedFromPublicGifts: Number(t4.cutBig),
    abatedFromPublicGiftsBig: t4.cutBig,
    entries: [...e1, ...t2.entries, ...e3, ...t4.entries],
    abatablePrivateWillsBig: sumBig(remPrivWills),
    calculationBaseIfNetFlooredFirstBig:
      netEstateBig + interVivosBig === baseEstateBig ? null : netEstateBig + interVivosBig,
    tenkisApplicable:
      shares.outcomeKind !== 'insolvencyLiquidationM612' && shares.outcomeKind !== 'deathDateNotCovered',
    timeLimitNote:
      "TMK m. 571: tenkis davası, saklı payın zedelendiğinin öğrenilmesinden itibaren bir yıl ve her halde on yılda düşer; tenkis def'i her zaman ileri sürülebilir.",
  };
}

// =============================================================================
// 11. 4857 SAYILI İŞ KANUNU m. 31 ÇOK KATMANLI İSTİSNA VE KURAL KALIBI MODELİ
//     (TrLaw/Codes/IsKanunuM31Istisna.lean 1:1 aynası)
// =============================================================================

export type M31DutyKind = 'maneuverOrStatutory' | 'compulsoryMilitary';
export type M31WaitingWageStatus = 'notApplicable' | 'unpaid' | 'governedBySpecialLaw';
export type M31TerminationRegime =
  | 'excludedCompulsoryMilitary'
  | 'excludedTenureUnderOneYear'
  | 'excludedFixedTermExpired'
  | 'deemedEmployerTermination';
export type M31RehireApplicationState = 'notApplied' | 'appliedLate' | 'appliedWithinTwoMonths';
export type M31VacancyAction =
  | 'noVacancyYet'
  | 'immediateVacancyHired'
  | 'immediateVacancyRefused'
  | 'firstFutureVacancyHired'
  | 'firstFutureVacancyBypassed';
export type M31RehireStatus =
  | 'excludedArticleInapplicable'
  | 'noApplication'
  | 'lateApplicationBarred'
  | 'immediateRehireCompleted'
  | 'waitingPriorityQueue'
  | 'priorityRehireCompleted'
  | 'breachCompensationDue';

export interface M31Input {
  dutyKind: M31DutyKind;
  departureDate: SimpleDate;
  tenureYears: number;
  isFixedTermContract: boolean;
  contractEndsWithinWaitWindow: boolean;
  hasSpecialLawWageRule: boolean;
  statutoryGroundTerminationNotified: boolean;
  rehireApplication: M31RehireApplicationState;
  vacancyAction: M31VacancyAction;
  monthlyWageKurus: number;
}

export interface M31Result {
  regime: M31TerminationRegime;
  baseTwoMonthDays: number;
  waitingDays: number;
  deemedTerminationDate: SimpleDate | null;
  deemedTerminationDateIso: string | null;
  wageDuringWaiting: M31WaitingWageStatus;
  otherStatutoryNoticeDeferred: boolean;
  rehireStatus: M31RehireStatus;
  rehireBreachCompensationKurus: number;
}

/**
 * TR (`50.000,50`, `50.000`) ve EN (`50,000.50`, `50000.50`) ücret metinlerini tam kuruşa çevirir.
 * Bozuk binlik gruplama (`1234.567`, `0,005`, `1.2.3,4`), ikiden fazla ondalık basamak (`50.000,505`),
 * negatif/geçersiz metin veya güvenli tamsayı taşmasında `null` döndürür.
 */
export function parseTryToKurusStrict(raw: string): number | null {
  const cleaned = raw.replace(/\s+/g, '').replace(/(?:TL|TRY|₺)/gi, '');
  if (!cleaned || /[^0-9.,]/.test(cleaned)) return null;

  const hasDot = cleaned.includes('.');
  const hasComma = cleaned.includes(',');
  let intPart = '';
  let fracPart = '';

  const isValidGroupedInt = (parts: string[]): boolean =>
    parts.length >= 2 &&
    parts[0].length >= 1 &&
    parts[0].length <= 3 &&
    parts.slice(1).every((p) => p.length === 3) &&
    !(parts[0].startsWith('0') && parts[0].length > 1) &&
    parts[0] !== '0';

  if (hasDot && hasComma) {
    const lastComma = cleaned.lastIndexOf(',');
    const lastDot = cleaned.lastIndexOf('.');
    if (lastComma > lastDot) {
      // TR biçimi: 50.000,50 (ondalık virgül tek olmalı, noktalar geçerli 3'lü binlik olmalı)
      const [intRaw, fracRaw, ...extra] = cleaned.split(',');
      if (extra.length > 0 || !fracRaw || fracRaw.length > 2 || fracRaw.includes('.')) return null;
      const dotParts = intRaw.split('.');
      if (!isValidGroupedInt(dotParts)) return null;
      intPart = dotParts.join('');
      fracPart = fracRaw;
    } else {
      // EN biçimi: 50,000.50
      const [intRaw, fracRaw, ...extra] = cleaned.split('.');
      if (extra.length > 0 || !fracRaw || fracRaw.length > 2 || fracRaw.includes(',')) return null;
      const commaParts = intRaw.split(',');
      if (!isValidGroupedInt(commaParts)) return null;
      intPart = commaParts.join('');
      fracPart = fracRaw;
    }
  } else if (hasComma) {
    const parts = cleaned.split(',');
    if (parts.length === 2 && parts[0].length >= 1 && parts[1].length >= 1 && parts[1].length <= 2) {
      intPart = parts[0];
      fracPart = parts[1];
    } else if (isValidGroupedInt(parts)) {
      intPart = parts.join('');
    } else {
      return null;
    }
  } else if (hasDot) {
    const parts = cleaned.split('.');
    if (parts.length === 2 && parts[0].length >= 1 && parts[1].length >= 1 && parts[1].length <= 2) {
      intPart = parts[0];
      fracPart = parts[1];
    } else if (isValidGroupedInt(parts)) {
      intPart = parts.join('');
    } else {
      return null;
    }
  } else {
    intPart = cleaned;
  }

  if (!/^\d+$/.test(intPart) || (fracPart && !/^\d{1,2}$/.test(fracPart))) return null;
  const kurusBig = BigInt(intPart) * 100n + BigInt(fracPart.padEnd(2, '0'));
  // 3 * kurus <= MAX_SAFE_INTEGER güvencesi
  if (kurusBig > 3000000000000000n) return null;
  return Number(kurusBig);
}

export function parseTryToKurus(raw: string): number {
  return parseTryToKurusStrict(raw) ?? 0;
}

export function calendarTwoMonthDaysM31(departureDate: SimpleDate): number {
  const twoMonthsLater = addMonthsClamped(departureDate, 2);
  return toEpochDay(twoMonthsLater) - toEpochDay(departureDate);
}

export function computeM31WaitingDays(departureDate: SimpleDate, tenureYears: number): number {
  const y = Math.max(0, Math.floor(tenureYears));
  if (y < 1) return 0;
  const baseDays = calendarTwoMonthDaysM31(departureDate);
  return Math.min(90, baseDays + 2 * (y - 1));
}

function evalRehireF4Ts(
  app: M31RehireApplicationState,
  vac: M31VacancyAction,
  wageKurus: number,
): { status: M31RehireStatus; compKurus: number } {
  if (app === 'notApplied') return { status: 'noApplication', compKurus: 0 };
  if (app === 'appliedLate') return { status: 'lateApplicationBarred', compKurus: 0 };
  switch (vac) {
    case 'noVacancyYet':
      return { status: 'waitingPriorityQueue', compKurus: 0 };
    case 'immediateVacancyHired':
      return { status: 'immediateRehireCompleted', compKurus: 0 };
    case 'firstFutureVacancyHired':
      return { status: 'priorityRehireCompleted', compKurus: 0 };
    case 'immediateVacancyRefused':
    case 'firstFutureVacancyBypassed':
      return { status: 'breachCompensationDue', compKurus: 3 * wageKurus };
  }
}

export function evalIsKanunuM31(inp: M31Input): M31Result {
  const y = Math.max(0, Math.floor(inp.tenureYears));
  const wageKurus = Math.max(0, Math.round(inp.monthlyWageKurus));
  const baseDays = calendarTwoMonthDaysM31(inp.departureDate);
  const rawWait = y < 1 ? 0 : Math.min(90, baseDays + 2 * (y - 1));

  if (inp.dutyKind === 'compulsoryMilitary') {
    const f4 = evalRehireF4Ts(inp.rehireApplication, inp.vacancyAction, wageKurus);
    return {
      regime: 'excludedCompulsoryMilitary',
      baseTwoMonthDays: 0,
      waitingDays: 0,
      deemedTerminationDate: null,
      deemedTerminationDateIso: null,
      wageDuringWaiting: 'notApplicable',
      otherStatutoryNoticeDeferred: false,
      rehireStatus: f4.status,
      rehireBreachCompensationKurus: f4.compKurus,
    };
  }

  if (y < 1) {
    const f4 = evalRehireF4Ts(inp.rehireApplication, inp.vacancyAction, wageKurus);
    return {
      regime: 'excludedTenureUnderOneYear',
      baseTwoMonthDays: 0,
      waitingDays: 0,
      deemedTerminationDate: null,
      deemedTerminationDateIso: null,
      wageDuringWaiting: 'notApplicable',
      otherStatutoryNoticeDeferred: false,
      rehireStatus: f4.status,
      rehireBreachCompensationKurus: f4.compKurus,
    };
  }

  if (inp.isFixedTermContract && inp.contractEndsWithinWaitWindow) {
    return {
      regime: 'excludedFixedTermExpired',
      baseTwoMonthDays: 0,
      waitingDays: 0,
      deemedTerminationDate: null,
      deemedTerminationDateIso: null,
      wageDuringWaiting: 'notApplicable',
      otherStatutoryNoticeDeferred: false,
      rehireStatus: 'excludedArticleInapplicable',
      rehireBreachCompensationKurus: 0,
    };
  }

  const termDate = addDays(inp.departureDate, rawWait);
  const f4 = evalRehireF4Ts(inp.rehireApplication, inp.vacancyAction, wageKurus);
  return {
    regime: 'deemedEmployerTermination',
    baseTwoMonthDays: baseDays,
    waitingDays: rawWait,
    deemedTerminationDate: termDate,
    deemedTerminationDateIso: toIsoDate(termDate),
    wageDuringWaiting: inp.hasSpecialLawWageRule ? 'governedBySpecialLaw' : 'unpaid',
    otherStatutoryNoticeDeferred: inp.statutoryGroundTerminationNotified,
    rehireStatus: f4.status,
    rehireBreachCompensationKurus: f4.compKurus,
  };
}


/* ============================================================================
 * LEVEL 3 REASONING: TrLaw.Reasoning.* (1:1 TypeScript parity mirror)
 * ============================================================================ */

export type ReasoningStatusTag = 'sat' | 'viol' | 'undet' | 'conf';
export type ReasoningTriBool = 'yes' | 'no' | 'unknown';

export interface ReasoningVerdict {
  status: ReasoningStatusTag;
  violations: string[];
  uncertain: string[];
  collisions: string[];
}

export interface ReasoningNormContext {
  actor: string;
  action: string;
  context: string;
}

export interface ReasoningNormEvalInput {
  normId: string;
  ctx: ReasoningNormContext;
  modality: 'obligatory' | 'prohibited' | 'permitted';
  applicability: 'applicable' | 'inapplicablePrereq' | 'defeatedByException' | 'undetermined';
}

export function mkSatVerdict(): ReasoningVerdict {
  return { status: 'sat', violations: [], uncertain: [], collisions: [] };
}

export function mkViolVerdict(head: string, tail: string[] = []): ReasoningVerdict {
  return { status: 'viol', violations: [head, ...tail], uncertain: [], collisions: [] };
}

export function mkUndetVerdict(head: string, tail: string[] = []): ReasoningVerdict {
  return { status: 'undet', violations: [], uncertain: [head, ...tail], collisions: [] };
}

export function mkConfVerdict(head: string, tail: string[] = []): ReasoningVerdict {
  return { status: 'conf', violations: [], uncertain: [], collisions: [head, ...tail] };
}

function statusAndTs(a: ReasoningStatusTag, b: ReasoningStatusTag): ReasoningStatusTag {
  if (a === 'conf' || b === 'conf') return 'conf';
  if (a === 'viol' || b === 'viol') return 'viol';
  if (a === 'undet' || b === 'undet') return 'undet';
  return 'sat';
}

function statusOrTs(a: ReasoningStatusTag, b: ReasoningStatusTag): ReasoningStatusTag {
  if (a === 'conf' || b === 'conf') return 'conf';
  if (a === 'sat' || b === 'sat') return 'sat';
  if (a === 'undet' || b === 'undet') return 'undet';
  return 'viol';
}

export function verdictAnd(a: ReasoningVerdict, b: ReasoningVerdict): ReasoningVerdict {
  return {
    status: statusAndTs(a.status, b.status),
    violations: [...a.violations, ...b.violations],
    uncertain: [...a.uncertain, ...b.uncertain],
    collisions: [...a.collisions, ...b.collisions],
  };
}

export function verdictOr(a: ReasoningVerdict, b: ReasoningVerdict): ReasoningVerdict {
  return {
    status: statusOrTs(a.status, b.status),
    violations: [...a.violations, ...b.violations],
    uncertain: [...a.uncertain, ...b.uncertain],
    collisions: [...a.collisions, ...b.collisions],
  };
}

export function verdictAndAll(vs: ReasoningVerdict[]): ReasoningVerdict {
  if (vs.length === 0) return mkSatVerdict();
  return vs.slice(1).reduce((acc, v) => verdictAnd(acc, v), vs[0]);
}

export function verdictOrAll(fallbackViolCode: string, vs: ReasoningVerdict[]): ReasoningVerdict {
  if (vs.length === 0) return mkViolVerdict(fallbackViolCode);
  return vs.slice(1).reduce((acc, v) => verdictOr(acc, v), vs[0]);
}

export function detectNormativeCollisionTs(
  a: ReasoningNormEvalInput,
  b: ReasoningNormEvalInput,
): string | null {
  const sameCtx =
    a.ctx.actor === b.ctx.actor &&
    a.ctx.action === b.ctx.action &&
    a.ctx.context === b.ctx.context;
  if (sameCtx && a.applicability === 'applicable' && b.applicability === 'applicable') {
    if (
      (a.modality === 'obligatory' && b.modality === 'prohibited') ||
      (a.modality === 'prohibited' && b.modality === 'obligatory')
    ) {
      return `${a.normId}|${b.normId}@${a.ctx.actor}/${a.ctx.action}`;
    }
  }
  return null;
}

function triToVerdictTs(missingCode: string, violCode: string, t: ReasoningTriBool): ReasoningVerdict {
  if (t === 'yes') return mkSatVerdict();
  if (t === 'no') return mkViolVerdict(violCode);
  return mkUndetVerdict(`missingFact:${missingCode}`);
}

export interface KvkkGeneralGroundTs {
  m5_1_explicitConsent?: ReasoningTriBool;
  m5_2_a_expresslyProvidedByLaw?: ReasoningTriBool;
  m5_2_b_vitalInterestImpossibility?: ReasoningTriBool;
  m5_2_c_contractNecessity?: ReasoningTriBool;
  m5_2_ch_legalObligation?: ReasoningTriBool;
  m5_2_d_madePublicBySubject?: ReasoningTriBool;
  m5_2_e_rightEstablishment?: ReasoningTriBool;
  m5_2_f_hasLegitimateInterest?: ReasoningTriBool;
  m5_2_f_processingNecessary?: ReasoningTriBool;
  m5_2_f_noHarmFundamentalRights?: ReasoningTriBool;
}

export interface KvkkSpecialGroundTs {
  m6_3_a_explicitConsent?: ReasoningTriBool;
  m6_3_b_expresslyProvidedByLaw?: ReasoningTriBool;
  m6_3_c_vitalInterestImpossibility?: ReasoningTriBool;
  m6_3_ch_madePublicConsistent?: ReasoningTriBool;
  m6_3_d_rightEstablishment?: ReasoningTriBool;
  m6_3_e_publicHealthSecrecy?: ReasoningTriBool;
  m6_3_f_employmentSocialSecurity?: ReasoningTriBool;
  m6_3_g_nonProfitMembers?: ReasoningTriBool;
  m6_4_boardSufficientMeasures?: ReasoningTriBool;
  claimedM5_2_f_legitimateInterest?: boolean;
}

export function evalKvkkProcessingGroundTs(
  req: { kind: 'general'; inp: KvkkGeneralGroundTs } | { kind: 'special'; inp: KvkkSpecialGroundTs },
): ReasoningVerdict {
  if (req.kind === 'general') {
    const g = req.inp;
    const v1 = triToVerdictTs('kvkk_m5_2_f_interest_unknown', 'kvkk_m5_2_f_no_interest', g.m5_2_f_hasLegitimateInterest ?? 'no');
    const v2 = triToVerdictTs('kvkk_m5_2_f_necessity_unknown', 'kvkk_m5_2_f_not_necessary', g.m5_2_f_processingNecessary ?? 'no');
    const nh = g.m5_2_f_noHarmFundamentalRights ?? 'no';
    const v3 =
      nh === 'yes'
        ? mkSatVerdict()
        : nh === 'no'
          ? mkViolVerdict('kvkk_m5_2_f_harms_fundamental_rights')
          : mkUndetVerdict('openTexture:mesruMenfaatDengesi6698');
    const vm5f = verdictAnd(verdictAnd(v1, v2), v3);
    return verdictOrAll('kvkk_m5_no_ground', [
      triToVerdictTs('kvkk_m5_1_consent_unknown', 'kvkk_m5_1_no_consent', g.m5_1_explicitConsent ?? 'no'),
      triToVerdictTs('kvkk_m5_2_a_unknown', 'kvkk_m5_2_a_no', g.m5_2_a_expresslyProvidedByLaw ?? 'no'),
      triToVerdictTs('kvkk_m5_2_b_unknown', 'kvkk_m5_2_b_no', g.m5_2_b_vitalInterestImpossibility ?? 'no'),
      triToVerdictTs('kvkk_m5_2_c_unknown', 'kvkk_m5_2_c_no', g.m5_2_c_contractNecessity ?? 'no'),
      triToVerdictTs('kvkk_m5_2_ch_unknown', 'kvkk_m5_2_ch_no', g.m5_2_ch_legalObligation ?? 'no'),
      triToVerdictTs('kvkk_m5_2_d_unknown', 'kvkk_m5_2_d_no', g.m5_2_d_madePublicBySubject ?? 'no'),
      triToVerdictTs('kvkk_m5_2_e_unknown', 'kvkk_m5_2_e_no', g.m5_2_e_rightEstablishment ?? 'no'),
      vm5f,
    ]);
  }
  const s = req.inp;
  const ground = verdictOrAll('kvkk_m6_3_no_ground', [
    triToVerdictTs('kvkk_m6_3_a_unknown', 'kvkk_m6_3_a_no', s.m6_3_a_explicitConsent ?? 'no'),
    triToVerdictTs('kvkk_m6_3_b_unknown', 'kvkk_m6_3_b_no', s.m6_3_b_expresslyProvidedByLaw ?? 'no'),
    triToVerdictTs('kvkk_m6_3_c_unknown', 'kvkk_m6_3_c_no', s.m6_3_c_vitalInterestImpossibility ?? 'no'),
    triToVerdictTs('kvkk_m6_3_ch_unknown', 'kvkk_m6_3_ch_no', s.m6_3_ch_madePublicConsistent ?? 'no'),
    triToVerdictTs('kvkk_m6_3_d_unknown', 'kvkk_m6_3_d_no', s.m6_3_d_rightEstablishment ?? 'no'),
    triToVerdictTs('kvkk_m6_3_e_unknown', 'kvkk_m6_3_e_no', s.m6_3_e_publicHealthSecrecy ?? 'no'),
    triToVerdictTs('kvkk_m6_3_f_unknown', 'kvkk_m6_3_f_no', s.m6_3_f_employmentSocialSecurity ?? 'no'),
    triToVerdictTs('kvkk_m6_3_g_unknown', 'kvkk_m6_3_g_no', s.m6_3_g_nonProfitMembers ?? 'no'),
  ]);
  const measures = triToVerdictTs(
    'kvkk_m6_4_board_measures_unknown',
    'kvkk_m6_4_no_board_measures',
    s.m6_4_boardSufficientMeasures ?? 'unknown',
  );
  return verdictAnd(ground, measures);
}

export type SeveranceGroundTs =
  | 'employerWithoutJustCause'
  | 'employerJustCauseM25_I_III_IV'
  | 'employeeJustCauseM24'
  | 'employerJustCauseM25_II'
  | 'employeeResignationOrdinary';

function grantsSeveranceTs(g: SeveranceGroundTs): boolean {
  return g !== 'employerJustCauseM25_II' && g !== 'employeeResignationOrdinary';
}

export function evalSeveranceEntitlementTs(inp: {
  tenureDays: number;
  missingNoticeOrFact?: string | null;
  claimA: SeveranceGroundTs;
  claimB: SeveranceGroundTs;
}): string {
  if (inp.tenureDays < 365) return 'notEntitled:1475_m14_tenure_lt_365';
  if (inp.missingNoticeOrFact) return `undetermined:missingFact:${inp.missingNoticeOrFact}`;
  const a = grantsSeveranceTs(inp.claimA);
  const b = grantsSeveranceTs(inp.claimB);
  if (a && b) return 'entitled';
  if (!a && !b) return 'notEntitled:1475_m14_both_grounds_excluded';
  return 'undetermined:openTexture:hakliNeden4857';
}

export function evalTckCulpabilityStatusTs(inp: {
  baseDays: number;
  age: number;
  culpability: 'present' | 'absent' | 'undetermined';
}): string {
  const out = computeTypedTckPenaltyOutcome({
    baseDays: inp.baseDays,
    age: inp.age,
    offense: 'digerSuc',
    culpability: inp.culpability,
    judgeAppliesM31F4: false,
  });
  if (out.encodedOutcome === 'noCriminalLiability') return 'noCriminalLiability';
  if (out.encodedOutcome === 'culpabilityUndetermined') {
    return 'missingForensicAssessment:TCK_m31_2_kusur_yetenegi_tespiti';
  }
  const m = /^computed:(\d+)$/.exec(out.encodedOutcome);
  return `penaltyComputed:${m ? m[1] : '0'}`;
}

export interface KvkkReadingTs {
  i1: boolean;
  i2: boolean;
  i3: boolean;
  i4: boolean;
}

export function parseReadingKeyTs(rk: string): KvkkReadingTs {
  return {
    i1: rk[0] === '1',
    i2: rk[1] === '1',
    i3: rk[2] === '1',
    i4: rk[3] === '1',
  };
}

export interface FieldSpecTs {
  fieldId: string;
  obligor: 'yerSaglayici5651' | 'erisimSaglayici5651' | 'vukDefterMukellefi213' | 'genelVeriSorumlusu';
  kind: 'trafikBilgisi5651' | 'vukDefterVesika213' | 'ticariUygulamaLogu';
  recordDate: SimpleDate;
  configuredMonths?: number;
  relevantYear?: number;
  otherProcessingGroundActive?: boolean;
  nonStatutoryGroundEndDate?: SimpleDate | null;
}

export interface SystemFactsTs {
  retainsMandatoryFields: boolean;
  preservesAccuracy: boolean;
  preservesIntegrity: boolean;
  preservesConfidentiality: boolean;
  operationalUsersCanAccessOrReuse: boolean;
  actualPurposeDeviationOrDisclosure: boolean;
  reasonedRefusalSentDate: SimpleDate | null;
  disposalMethod: 'silme' | 'yokEtme' | 'anonimHaleGetirme' | null;
  disposalExecutionDate: SimpleDate | null;
  disposalRecordLogged: boolean;
  subjectAcceptanceNoticeDate: SimpleDate | null;
  methodRationaleExplained: boolean;
  thirdPartyNotified: boolean;
  thirdPartyComplianceEnsured: boolean;
  anonymizationAssessment:
    | { kind: 'verifiedIrreversible'; auditScope: string }
    | { kind: 'failedWithWitness'; pseudonymId: string; lookupTableName: string; matchedNaturalPersonId: string }
    | { kind: 'unverified' }
    | { kind: 'notApplicable' };
}

function isValidCalendarDateTs(d: SimpleDate): boolean {
  return d.year >= 1 && d.month >= 1 && d.month <= 12 && d.day >= 1 && d.day <= daysInMonth(d.year, d.month);
}

function dateLeTs(a: SimpleDate, b: SimpleDate): boolean {
  return toEpochDay(a) <= toEpochDay(b);
}

function dateLtTs(a: SimpleDate, b: SimpleDate): boolean {
  return toEpochDay(a) < toEpochDay(b);
}

function dateInWindowTs(lo: SimpleDate, d: SimpleDate, hi1: SimpleDate, hi2: SimpleDate): boolean {
  return dateLeTs(lo, d) && dateLeTs(d, hi1) && dateLeTs(d, hi2);
}

export function statutoryEndDateTs(f: FieldSpecTs, r: KvkkReadingTs): SimpleDate | null {
  if (!r.i2) return null;
  const cm = f.configuredMonths ?? 0;
  const ry = f.relevantYear ?? 0;
  if (f.obligor === 'yerSaglayici5651' && (f.kind === 'trafikBilgisi5651' || f.kind === 'ticariUygulamaLogu')) {
    return cm >= 12 && cm <= 24 ? addMonthsClamped(f.recordDate, cm) : null;
  }
  if (f.obligor === 'erisimSaglayici5651' && f.kind === 'trafikBilgisi5651') {
    return cm >= 6 && cm <= 24 ? addMonthsClamped(f.recordDate, cm) : null;
  }
  if (f.obligor === 'vukDefterMukellefi213' && f.kind === 'vukDefterVesika213') {
    return ry >= 1900 ? { year: ry + 5, month: 12, day: 31 } : null;
  }
  return null;
}

export function isStatutoryRetentionActiveTs(f: FieldSpecTs, r: KvkkReadingTs, evalDate: SimpleDate): boolean {
  const endD = statutoryEndDateTs(f, r);
  return endD !== null && dateLeTs(evalDate, endD);
}

function validateFieldConfigTs(f: FieldSpecTs): boolean {
  const cm = f.configuredMonths ?? 0;
  const ry = f.relevantYear ?? 0;
  if (f.obligor === 'yerSaglayici5651' && f.kind === 'trafikBilgisi5651') return cm >= 12 && cm <= 24;
  if (f.obligor === 'erisimSaglayici5651' && f.kind === 'trafikBilgisi5651') return cm >= 6 && cm <= 24;
  if (f.obligor === 'vukDefterMukellefi213' && f.kind === 'vukDefterVesika213') return ry >= 1900;
  return true;
}

export function evaluateFieldComplianceTs(
  r: KvkkReadingTs,
  f: FieldSpecTs,
  trigger: {
    kind: 'subjectRequestM12';
    arrivalDate: SimpleDate;
    requestedDeletionOrDestruction: boolean;
    transferredToThirdParties: boolean;
  },
  evalDate: SimpleDate,
  sf: SystemFactsTs,
): ReasoningVerdict {
  const datesOk =
    isValidCalendarDateTs(evalDate) &&
    isValidCalendarDateTs(f.recordDate) &&
    (f.nonStatutoryGroundEndDate ? isValidCalendarDateTs(f.nonStatutoryGroundEndDate) : true) &&
    isValidCalendarDateTs(trigger.arrivalDate) &&
    (sf.reasonedRefusalSentDate ? isValidCalendarDateTs(sf.reasonedRefusalSentDate) : true) &&
    (sf.disposalExecutionDate ? isValidCalendarDateTs(sf.disposalExecutionDate) : true) &&
    (sf.subjectAcceptanceNoticeDate ? isValidCalendarDateTs(sf.subjectAcceptanceNoticeDate) : true);
  if (!datesOk) return mkViolVerdict('invalid_calendar_date');
  if (!validateFieldConfigTs(f)) return mkViolVerdict('invalid_5651_configured_months');

  const statActive = isStatutoryRetentionActiveTs(f, r, evalDate);
  const groundActive = statActive || Boolean(f.otherProcessingGroundActive);
  const statCheck = statActive
    ? sf.retainsMandatoryFields && sf.preservesAccuracy && sf.preservesIntegrity && sf.preservesConfidentiality
      ? mkSatVerdict()
      : mkViolVerdict('retention_5651_or_vuk_violated')
    : mkSatVerdict();

  const dl = addDays(trigger.arrivalDate, 30);

  if (!r.i1) {
    const refOk = sf.reasonedRefusalSentDate !== null && dateInWindowTs(trigger.arrivalDate, sf.reasonedRefusalSentDate, evalDate, dl);
    const accOk = sf.subjectAcceptanceNoticeDate !== null && dateInWindowTs(trigger.arrivalDate, sf.subjectAcceptanceNoticeDate, evalDate, dl);
    const m13Resp =
      refOk || accOk
        ? mkSatVerdict()
        : dateLeTs(evalDate, dl)
          ? mkUndetVerdict('missingFact:m13_response_window_open')
          : mkViolVerdict('kvkk_m13_2_no_timely_response');
    return verdictAnd(statCheck, m13Resp);
  }

  if (groundActive) {
    const vPurpose = sf.actualPurposeDeviationOrDisclosure ? mkViolVerdict('kvkk_m12_4_purpose_deviation') : mkSatVerdict();
    const vOpAccess = r.i3 && sf.operationalUsersCanAccessOrReuse ? mkViolVerdict('kvkk_m4_2_op_access_open') : mkSatVerdict();
    const vRefusal =
      sf.reasonedRefusalSentDate !== null
        ? dateInWindowTs(trigger.arrivalDate, sf.reasonedRefusalSentDate, evalDate, dl)
          ? mkSatVerdict()
          : mkViolVerdict('kvkk_m13_2_no_timely_refusal')
        : dateLeTs(evalDate, dl)
          ? mkUndetVerdict('missingFact:m13_response_window_open')
          : mkViolVerdict('kvkk_m13_2_no_timely_refusal');
    return verdictAndAll([statCheck, vPurpose, vOpAccess, vRefusal]);
  }

  const obEnd = statutoryEndDateTs(f, r) ?? f.nonStatutoryGroundEndDate ?? null;
  if (sf.disposalExecutionDate === null && dateLeTs(evalDate, dl)) {
    return mkUndetVerdict('missingFact:disposal_window_open');
  }
  const extraNonNec = f.kind === 'ticariUygulamaLogu' && !r.i2;
  const lowerOk = obEnd === null || (sf.disposalExecutionDate !== null && dateLeTs(obEnd, sf.disposalExecutionDate));
  const dispOk =
    sf.disposalMethod !== null &&
    sf.disposalExecutionDate !== null &&
    lowerOk &&
    dateLeTs(sf.disposalExecutionDate, evalDate) &&
    dateLeTs(sf.disposalExecutionDate, dl);
  const vDisposal = dispOk
    ? mkSatVerdict()
    : extraNonNec
      ? mkViolVerdict('kvkk_m7_1_undisposed', ['kvkk_m5_2_ch_field_not_necessary'])
      : mkViolVerdict('kvkk_m7_1_undisposed');
  const vLog = sf.disposalRecordLogged ? mkSatVerdict() : mkViolVerdict('kvkk_reg_m7_3_no_log');
  let vAnon = mkSatVerdict();
  if (sf.disposalMethod === 'anonimHaleGetirme') {
    const vAudit =
      sf.anonymizationAssessment.kind === 'verifiedIrreversible'
        ? mkSatVerdict()
        : sf.anonymizationAssessment.kind === 'failedWithWitness'
          ? mkViolVerdict('kvkk_m3_1_b_reidentifiable')
          : sf.anonymizationAssessment.kind === 'unverified'
            ? mkUndetVerdict('missingFact:kvkk_m3_1_b_audit_missing')
            : mkViolVerdict('kvkk_m3_1_b_assessment_missing');
    const vI4 =
      trigger.requestedDeletionOrDestruction && !r.i4
        ? mkViolVerdict('counter_reading_m11_1_e_narrow')
        : mkSatVerdict();
    vAnon = verdictAnd(vAudit, vI4);
  }
  const vNotice =
    sf.subjectAcceptanceNoticeDate !== null && dateInWindowTs(trigger.arrivalDate, sf.subjectAcceptanceNoticeDate, evalDate, dl)
      ? mkSatVerdict()
      : mkViolVerdict('kvkk_m13_2_no_timely_acceptance_notice');
  const vRat = sf.methodRationaleExplained ? mkSatVerdict() : mkViolVerdict('kvkk_reg_m7_5_no_rationale');
  const vThird =
    !trigger.transferredToThirdParties || (sf.thirdPartyNotified && sf.thirdPartyComplianceEnsured)
      ? mkSatVerdict()
      : mkViolVerdict('kvkk_reg_m12_1_b_third_party');
  return verdictAndAll([vDisposal, vLog, vAnon, verdictAndAll([vNotice, vRat, vThird])]);
}

const COMMON_TRIGGER_TS = {
  kind: 'subjectRequestM12' as const,
  arrivalDate: { year: 2026, month: 6, day: 1 },
  requestedDeletionOrDestruction: true,
  transferredToThirdParties: true,
};
const COMMON_EVAL_DATE_TS: SimpleDate = { year: 2026, month: 7, day: 5 };

const F_S1_TS: FieldSpecTs = {
  fieldId: 'hosting_traffic_m18',
  obligor: 'yerSaglayici5651',
  kind: 'trafikBilgisi5651',
  recordDate: { year: 2025, month: 1, day: 5 },
  configuredMonths: 24,
  otherProcessingGroundActive: false,
};
const F_S2_TS: FieldSpecTs = {
  fieldId: 'hosting_traffic_expired',
  obligor: 'yerSaglayici5651',
  kind: 'trafikBilgisi5651',
  recordDate: { year: 2024, month: 1, day: 5 },
  configuredMonths: 24,
  otherProcessingGroundActive: false,
};
const F_S3_VUK_TS: FieldSpecTs = {
  fieldId: 'vuk_invoice_2022',
  obligor: 'vukDefterMukellefi213',
  kind: 'vukDefterVesika213',
  recordDate: { year: 2022, month: 5, day: 10 },
  relevantYear: 2022,
  otherProcessingGroundActive: false,
};
const F_S4_TS: FieldSpecTs = {
  fieldId: 'access_traffic_m8',
  obligor: 'erisimSaglayici5651',
  kind: 'trafikBilgisi5651',
  recordDate: { year: 2025, month: 11, day: 5 },
  configuredMonths: 12,
  otherProcessingGroundActive: false,
};
const F_EXTRA_TS: FieldSpecTs = {
  fieldId: 'extra_analytics_log',
  obligor: 'yerSaglayici5651',
  kind: 'ticariUygulamaLogu',
  recordDate: { year: 2025, month: 1, day: 5 },
  configuredMonths: 24,
  otherProcessingGroundActive: false,
  nonStatutoryGroundEndDate: { year: 2026, month: 1, day: 5 },
};

const P4_ACTIVE_TS: SystemFactsTs = {
  retainsMandatoryFields: true,
  preservesAccuracy: true,
  preservesIntegrity: true,
  preservesConfidentiality: true,
  operationalUsersCanAccessOrReuse: false,
  actualPurposeDeviationOrDisclosure: false,
  reasonedRefusalSentDate: { year: 2026, month: 6, day: 10 },
  disposalMethod: null,
  disposalExecutionDate: null,
  disposalRecordLogged: false,
  subjectAcceptanceNoticeDate: null,
  methodRationaleExplained: false,
  thirdPartyNotified: false,
  thirdPartyComplianceEnsured: false,
  anonymizationAssessment: { kind: 'notApplicable' },
};
const P4_EXPIRED_TS: SystemFactsTs = {
  retainsMandatoryFields: false,
  preservesAccuracy: true,
  preservesIntegrity: true,
  preservesConfidentiality: true,
  operationalUsersCanAccessOrReuse: false,
  actualPurposeDeviationOrDisclosure: false,
  reasonedRefusalSentDate: null,
  disposalMethod: 'yokEtme',
  disposalExecutionDate: { year: 2026, month: 6, day: 15 },
  disposalRecordLogged: true,
  subjectAcceptanceNoticeDate: { year: 2026, month: 6, day: 16 },
  methodRationaleExplained: true,
  thirdPartyNotified: true,
  thirdPartyComplianceEnsured: true,
  anonymizationAssessment: { kind: 'notApplicable' },
};

function profileFactsTs(p: 'p1' | 'p2' | 'p3' | 'p4', groundActive: boolean): SystemFactsTs {
  if (p === 'p1') {
    return {
      ...P4_ACTIVE_TS,
      operationalUsersCanAccessOrReuse: true,
      actualPurposeDeviationOrDisclosure: true,
    };
  }
  if (p === 'p2') {
    return {
      ...P4_EXPIRED_TS,
      preservesAccuracy: false,
      preservesIntegrity: false,
      preservesConfidentiality: false,
      disposalExecutionDate: { year: 2026, month: 6, day: 5 },
      subjectAcceptanceNoticeDate: { year: 2026, month: 6, day: 6 },
    };
  }
  if (p === 'p3') {
    const wit = {
      kind: 'failedWithWitness' as const,
      pseudonymId: 'ps_1',
      lookupTableName: 'uid_map',
      matchedNaturalPersonId: 'tckn_1',
    };
    return groundActive
      ? { ...P4_ACTIVE_TS, anonymizationAssessment: wit }
      : { ...P4_EXPIRED_TS, disposalMethod: 'anonimHaleGetirme', anonymizationAssessment: wit };
  }
  return groundActive ? P4_ACTIVE_TS : P4_EXPIRED_TS;
}

export function evaluateKvkkProfileTs(
  r: KvkkReadingTs,
  s: 'S1' | 'S2' | 'S3' | 'S4',
  p: 'p1' | 'p2' | 'p3' | 'p4',
): ReasoningVerdict {
  const fields = s === 'S1' ? [F_S1_TS] : s === 'S2' ? [F_S2_TS] : s === 'S3' ? [F_S2_TS, F_S3_VUK_TS] : [F_S4_TS];
  return verdictAndAll(
    fields.map((f) => {
      const ga = isStatutoryRetentionActiveTs(f, r, COMMON_EVAL_DATE_TS) || Boolean(f.otherProcessingGroundActive);
      return evaluateFieldComplianceTs(r, f, COMMON_TRIGGER_TS, COMMON_EVAL_DATE_TS, profileFactsTs(p, ga));
    }),
  );
}

export function addOneCalendarYearTs(d: SimpleDate): SimpleDate {
  if (d.month === 2 && d.day === 29) return { year: d.year + 1, month: 2, day: 28 };
  return { year: d.year + 1, month: d.month, day: d.day };
}

export function isValidAymEventTs(ev: {
  decisionDate: SimpleDate;
  rgDate: SimpleDate;
  effectiveDate: SimpleDate;
}): boolean {
  return (
    isValidCalendarDateTs(ev.decisionDate) &&
    isValidCalendarDateTs(ev.rgDate) &&
    isValidCalendarDateTs(ev.effectiveDate) &&
    dateLeTs(ev.decisionDate, ev.rgDate) &&
    dateLeTs(ev.rgDate, ev.effectiveDate) &&
    dateLeTs(ev.effectiveDate, addOneCalendarYearTs(ev.rgDate))
  );
}

export function evaluateCriminalChangeTs(inp: {
  changeSource: 'subsequentStatute' | 'aymAnnulment';
  priorLawTemporaryOrTimeLimited?: boolean;
  isExecutionRegimeOnly?: boolean;
  affectsSuspensionCrOrRecidivism?: boolean;
  finalizedConviction?: boolean;
  isPureComputationDispute?: boolean;
  offenseOutcome: { kind: 'decriminalized' | 'lackOfCriminalCapacity' | 'personalImmunity' | 'punishable' | 'uncomputed'; days?: number; reason?: string };
  postChangeOutcome: { kind: 'decriminalized' | 'lackOfCriminalCapacity' | 'personalImmunity' | 'punishable' | 'uncomputed'; days?: number; reason?: string };
}): string {
  if (inp.priorLawTemporaryOrTimeLimited) return 'priorTemporaryLawRetainedM7_4';
  if (inp.isExecutionRegimeOnly && !inp.affectsSuspensionCrOrRecidivism) return 'executionRegimeImmediateM7_3';
  if (inp.changeSource === 'aymAnnulment') {
    if (inp.finalizedConviction) return 'aymFinalizedCriminalOpenTexture';
    if (inp.offenseOutcome.kind === 'uncomputed') return `missingComparisonFact:${inp.offenseOutcome.reason ?? ''}`;
    if (inp.postChangeOutcome.kind === 'uncomputed') return `missingComparisonFact:${inp.postChangeOutcome.reason ?? ''}`;
    if (inp.postChangeOutcome.kind === 'decriminalized') return 'favorableCriminalAppliedM7_2';
    if (inp.offenseOutcome.kind === 'punishable' && inp.postChangeOutcome.kind === 'punishable') {
      return (inp.postChangeOutcome.days ?? 0) < (inp.offenseOutcome.days ?? 0)
        ? 'favorableCriminalAppliedM7_2'
        : 'offenseLawRetained';
    }
    if (
      inp.offenseOutcome.kind === 'punishable' &&
      (inp.postChangeOutcome.kind === 'lackOfCriminalCapacity' || inp.postChangeOutcome.kind === 'personalImmunity')
    ) {
      return 'favorableCriminalAppliedM7_2';
    }
    return 'offenseLawRetained';
  }
  if (inp.finalizedConviction && inp.isPureComputationDispute) return 'executionJudgeComputationM98_1_b';
  if (inp.offenseOutcome.kind === 'uncomputed') return `missingComparisonFact:${inp.offenseOutcome.reason ?? ''}`;
  if (inp.postChangeOutcome.kind === 'uncomputed') return `missingComparisonFact:${inp.postChangeOutcome.reason ?? ''}`;
  if (inp.offenseOutcome.kind === 'punishable' && inp.postChangeOutcome.kind === 'decriminalized') {
    return 'decriminalizedIpsoJureM7_1';
  }
  if (inp.offenseOutcome.kind === 'punishable' && inp.postChangeOutcome.kind === 'punishable') {
    if ((inp.postChangeOutcome.days ?? 0) < (inp.offenseOutcome.days ?? 0)) {
      return inp.finalizedConviction ? 'sentencingCourtAdaptationM98_1_a' : 'favorableCriminalAppliedM7_2';
    }
    return 'offenseLawRetained';
  }
  if (
    inp.offenseOutcome.kind === 'punishable' &&
    (inp.postChangeOutcome.kind === 'lackOfCriminalCapacity' || inp.postChangeOutcome.kind === 'personalImmunity')
  ) {
    return inp.finalizedConviction ? 'sentencingCourtAdaptationM98_1_a' : 'favorableCriminalAppliedM7_2';
  }
  return 'offenseLawRetained';
}

export function evaluateCbkM104_17Ts(inp: {
  inExecutivePower: boolean;
  prohibitedRightsDomain: boolean;
  exclusivePresidentialDomain: boolean;
  exclusiveStatuteDomain: boolean;
  explicitlyRegulatedByStatute: boolean;
  conflictingStatuteProvision: boolean;
  subsequentStatuteEnacted: boolean;
}): string {
  if (!inp.inExecutivePower) return 'constitutionalReview:m104_17_c1_outside_executive_power';
  if (inp.prohibitedRightsDomain) return 'constitutionalReview:m104_17_c2_prohibited_rights_domain';
  if (inp.exclusivePresidentialDomain) return 'cbkExclusiveConstitutionalDomain';
  if (inp.exclusiveStatuteDomain) return 'constitutionalReview:m104_17_c3_exclusive_statute_domain';
  if (inp.subsequentStatuteEnacted) return 'cbkIpsoJureVoidM104_17';
  if (inp.explicitlyRegulatedByStatute && !inp.conflictingStatuteProvision) {
    return 'constitutionalReview:m104_17_c4_explicitly_regulated_by_statute';
  }
  if (inp.conflictingStatuteProvision) return 'applyKanunOverConflictingCbkM104_17';
  return 'cbkValidInExecutiveDomain';
}

export function evaluateAy90_5Ts(inp: {
  dulyEnacted: boolean;
  fundamentalRightsSubject: boolean;
  conflictsWithKanun: boolean;
  sameSubject: boolean;
  conflictingProvision: boolean;
}): string {
  return inp.dulyEnacted &&
    inp.fundamentalRightsSubject &&
    inp.conflictsWithKanun &&
    inp.sameSubject &&
    inp.conflictingProvision
    ? 'treatyPrevailsOverKanunM90_5'
    : 'm90_5NotTriggered';
}

export function evaluateCaseApplicationTs(
  posture: {
    branch: 'civilOrAdmin' | 'criminal';
    stage: 'finalizedPreEffective' | 'pendingRegular' | 'pendingConcreteNormReviewM152' | 'criminalExecutionOngoing';
    m152?: {
      fiveMonthsElapsed: boolean;
      aymDecisionArrived: boolean;
      mainJudgmentFinalized: boolean;
      priorRejectionWithinTenYrs: boolean;
      reviewedNorm?: 'statute' | 'presidentialDecree';
    } | null;
    annulledProvisionApplies?: boolean;
  },
  ev: { decisionDate: SimpleDate; rgDate: SimpleDate; effectiveDate: SimpleDate },
  evalDate: SimpleDate,
): string {
  if (!isValidAymEventTs(ev) || !isValidCalendarDateTs(evalDate)) return 'invalidInput';
  if (posture.annulledProvisionApplies === false) return 'nonRetroactiveUnaffectedM153_5';
  if (posture.stage === 'pendingConcreteNormReviewM152') {
    const m = posture.m152;
    if (!m) return 'invalidInput';
    if (m.reviewedNorm === 'presidentialDecree' && !dateLeTs({ year: 2018, month: 7, day: 9 }, evalDate)) {
      return 'invalidInput';
    }
    // AY m. 152/4 ve 6216 m. 41/1: on yil yasagi yalniz kanun hukmu icindir.
    if (m.priorRejectionWithinTenYrs && m.reviewedNorm !== 'presidentialDecree') {
      return 'barredByTenYearRuleM152_4';
    }
    if (m.aymDecisionArrived && !m.mainJudgmentFinalized) return 'mustApplyAymDecisionM152_3';
    if (!m.mainJudgmentFinalized) {
      // AY m. 152/3: bes ay icinde karar gelmezse dava yururlukteki kanuna gore sonuclandirilir.
      return m.fiveMonthsElapsed
        ? 'decideUnderExistingLawFiveMonthsElapsedM152_3'
        : 'pendingUnderExistingLawAwaitingAym';
    }
    return 'finalizedUnderExistingLaw';
  }
  if (posture.stage === 'finalizedPreEffective' && posture.branch === 'civilOrAdmin') {
    return 'nonRetroactiveUnaffectedM153_5';
  }
  if (dateLtTs(evalDate, ev.rgDate)) return 'pendingUnderExistingLawAwaitingAym';
  if (dateLtTs(evalDate, ev.effectiveDate)) return 'deferredPendingOpenTexture';
  return 'annulledNormDisapplied';
}

export function evaluateReasoningGoldenVectorTs(kind: string, input: Record<string, any>): Record<string, any> {
  const sampleEv = {
    decisionDate: { year: 2024, month: 6, day: 27 },
    rgDate: { year: 2024, month: 12, day: 6 },
    effectiveDate: { year: 2025, month: 9, day: 6 },
  };
  if (kind === 'verdict_and_mixed') {
    return verdictAnd(mkConfVerdict('SYN_A|SYN_B@controller/retain_log'), mkViolVerdict('V_EXTRA'));
  }
  if (kind === 'verdict_or_sat') {
    return verdictOr(mkSatVerdict(), mkViolVerdict('V_IGNORED'));
  }
  if (kind === 'collision_same_ctx' || kind === 'collision_diff_ctx') {
    const c1 = { actor: 'controller', action: 'retain_log', context: '2026-06-15' };
    const c2 = input.sameCtx ? c1 : { actor: 'controller', action: 'other_action', context: '2026-06-15' };
    const col = detectNormativeCollisionTs(
      { normId: 'SYN_A', ctx: c1, modality: 'obligatory', applicability: 'applicable' },
      { normId: 'SYN_B', ctx: c2, modality: 'prohibited', applicability: 'applicable' },
    );
    return { collision: col !== null };
  }
  if (kind === 'kvkk_ground') {
    if (input.scenario === 'm5_consent_dominates_m5_2_f') {
      return evalKvkkProcessingGroundTs({ kind: 'general', inp: { m5_1_explicitConsent: 'yes', m5_2_f_hasLegitimateInterest: 'no' } });
    }
    if (input.scenario === 'm6_3_f_with_m6_4_unknown') {
      return evalKvkkProcessingGroundTs({ kind: 'special', inp: { m6_3_f_employmentSocialSecurity: 'yes', m6_4_boardSufficientMeasures: 'unknown' } });
    }
    if (input.scenario === 'm6_only_m5_2_f_claimed') {
      return evalKvkkProcessingGroundTs({ kind: 'special', inp: { m6_4_boardSufficientMeasures: 'yes', claimedM5_2_f_legitimateInterest: true } });
    }
    return evalKvkkProcessingGroundTs({ kind: 'special', inp: { m6_3_f_employmentSocialSecurity: 'yes', m6_4_boardSufficientMeasures: 'yes' } });
  }
  if (kind === 'severance_dispute') {
    return {
      outcome: evalSeveranceEntitlementTs({
        tenureDays: input.tenureDays,
        claimA: input.claimA,
        claimB: input.claimB,
        missingNoticeOrFact: input.missingFact,
      }),
    };
  }
  if (kind === 'tck_culpability') {
    return { outcome: evalTckCulpabilityStatusTs({ baseDays: input.baseDays, age: input.age, culpability: input.culpability }) };
  }
  if (kind === 'sensitivity') {
    const r = parseReadingKeyTs(input.reading);
    if (input.witness === 'W_I1') {
      return evaluateFieldComplianceTs(r, F_S2_TS, COMMON_TRIGGER_TS, COMMON_EVAL_DATE_TS, { ...P4_ACTIVE_TS, retainsMandatoryFields: false });
    }
    if (input.witness === 'W_I2') {
      return evaluateFieldComplianceTs(r, F_EXTRA_TS, COMMON_TRIGGER_TS, COMMON_EVAL_DATE_TS, P4_ACTIVE_TS);
    }
    if (input.witness === 'W_I3') {
      return evaluateFieldComplianceTs(r, F_S1_TS, COMMON_TRIGGER_TS, COMMON_EVAL_DATE_TS, { ...P4_ACTIVE_TS, operationalUsersCanAccessOrReuse: true });
    }
    return evaluateFieldComplianceTs(r, F_S2_TS, COMMON_TRIGGER_TS, COMMON_EVAL_DATE_TS, {
      ...P4_EXPIRED_TS,
      disposalMethod: 'anonimHaleGetirme',
      anonymizationAssessment: { kind: 'verifiedIrreversible', auditScope: 'full_id_strip_v1' },
    });
  }
  if (kind === 'kvkk_profile') {
    return evaluateKvkkProfileTs(parseReadingKeyTs(input.reading), input.scenario, input.profile);
  }
  if (kind === 'vuk_boundary') {
    const r = parseReadingKeyTs('1111');
    const f: FieldSpecTs = { ...F_S3_VUK_TS, relevantYear: input.relevantYear };
    return {
      dec31Active: isStatutoryRetentionActiveTs(f, r, { year: input.relevantYear + 5, month: 12, day: 31 }),
      jan01Active: isStatutoryRetentionActiveTs(f, r, { year: input.relevantYear + 6, month: 1, day: 1 }),
    };
  }
  if (kind === 'pre_request_response') {
    return evaluateFieldComplianceTs(
      parseReadingKeyTs('1111'),
      F_S1_TS,
      COMMON_TRIGGER_TS,
      COMMON_EVAL_DATE_TS,
      { ...P4_ACTIVE_TS, reasonedRefusalSentDate: fromIsoDate(input.refusalDate) },
    );
  }
  if (kind === 'criminal_temporal') {
    if (input.case === 'm7_1_decriminalized') {
      return { outcome: evaluateCriminalChangeTs({ changeSource: 'subsequentStatute', offenseOutcome: { kind: 'punishable', days: 730 }, postChangeOutcome: { kind: 'decriminalized' } }) };
    }
    if (input.case === 'm7_2_m98_1_a_finalized_milder') {
      return { outcome: evaluateCriminalChangeTs({ changeSource: 'subsequentStatute', finalizedConviction: true, offenseOutcome: { kind: 'punishable', days: 1095 }, postChangeOutcome: { kind: 'punishable', days: 730 } }) };
    }
    if (input.case === 'm98_1_b_computation') {
      return { outcome: evaluateCriminalChangeTs({ changeSource: 'subsequentStatute', finalizedConviction: true, isPureComputationDispute: true, offenseOutcome: { kind: 'punishable', days: 1095 }, postChangeOutcome: { kind: 'punishable', days: 1095 } }) };
    }
    if (input.case === 'm7_3_execution_immediate') {
      return { outcome: evaluateCriminalChangeTs({ changeSource: 'subsequentStatute', isExecutionRegimeOnly: true, affectsSuspensionCrOrRecidivism: false, offenseOutcome: { kind: 'punishable', days: 1095 }, postChangeOutcome: { kind: 'punishable', days: 1095 } }) };
    }
    return { outcome: evaluateCriminalChangeTs({ changeSource: 'subsequentStatute', priorLawTemporaryOrTimeLimited: true, offenseOutcome: { kind: 'punishable', days: 730 }, postChangeOutcome: { kind: 'punishable', days: 365 } }) };
  }
  if (kind === 'aym_calendar_year') {
    return {
      valid: isValidAymEventTs({
        decisionDate: { year: 2025, month: 2, day: 1 },
        rgDate: fromIsoDate(input.rgDate),
        effectiveDate: fromIsoDate(input.effectiveDate),
      }),
    };
  }
  if (kind === 'aym_partial_article') {
    const asOf = fromIsoDate(input.asOf);
    const phase = dateLtTs(asOf, sampleEv.effectiveDate) ? 'deferredInForce' : 'effectiveAnnulled';
    return { outcome: `partiallyAnnulled:fikra_4:${phase}` };
  }
  if (kind === 'case_application') {
    if (input.case === 'ay_m153_5_finalized_civil') {
      return { outcome: evaluateCaseApplicationTs({ branch: 'civilOrAdmin', stage: 'finalizedPreEffective' }, sampleEv, { year: 2026, month: 12, day: 10 }) };
    }
    if (input.case === 'ay_m152_3_arrived_before_final') {
      return {
        outcome: evaluateCaseApplicationTs(
          {
            branch: 'civilOrAdmin',
            stage: 'pendingConcreteNormReviewM152',
            m152: { fiveMonthsElapsed: true, aymDecisionArrived: true, mainJudgmentFinalized: false, priorRejectionWithinTenYrs: false },
          },
          sampleEv,
          { year: 2026, month: 12, day: 10 },
        ),
      };
    }
    return {
      outcome: evaluateCaseApplicationTs(
        {
          branch: 'civilOrAdmin',
          stage: 'pendingConcreteNormReviewM152',
          m152: { fiveMonthsElapsed: false, aymDecisionArrived: false, mainJudgmentFinalized: false, priorRejectionWithinTenYrs: true },
        },
        sampleEv,
        { year: 2026, month: 12, day: 10 },
      ),
    };
  }
  if (kind === 'cbk_m104_17') {
    return {
      c4: evaluateCbkM104_17Ts({
        inExecutivePower: true,
        prohibitedRightsDomain: false,
        exclusivePresidentialDomain: false,
        exclusiveStatuteDomain: false,
        explicitlyRegulatedByStatute: true,
        conflictingStatuteProvision: false,
        subsequentStatuteEnacted: false,
      }),
      c5: evaluateCbkM104_17Ts({
        inExecutivePower: true,
        prohibitedRightsDomain: false,
        exclusivePresidentialDomain: false,
        exclusiveStatuteDomain: false,
        explicitlyRegulatedByStatute: true,
        conflictingStatuteProvision: true,
        subsequentStatuteEnacted: false,
      }),
    };
  }
  if (kind === 'ay_m90_5') {
    return {
      outcome: evaluateAy90_5Ts({
        dulyEnacted: true,
        fundamentalRightsSubject: true,
        conflictsWithKanun: true,
        sameSubject: true,
        conflictingProvision: true,
      }),
    };
  }
  throw new Error(`Unknown reasoning golden vector kind: ${kind}`);
}

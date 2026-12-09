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
  if (d.month === 5 && d.day === 1) return '1 Mayıs Emek ve Dayanışma Günü (2429 m.2/C)';
  if (d.month === 5 && d.day === 19) return '19 Mayıs Atatürk\'ü Anma, Gençlik ve Spor Bayramı (2429 m.2/A)';
  if (d.month === 7 && d.day === 15) return '15 Temmuz Demokrasi ve Milli Birlik Günü (2429 m.2/C)';
  if (d.month === 8 && d.day === 30) return '30 Ağustos Zafer Bayramı (2429 m.2/A)';
  if (d.month === 10 && d.day === 29) return '29 Ekim Cumhuriyet Bayramı (2429 m.1)';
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
  if (isExtra) parts.push('Ek idari tatil');

  if (parts.length === 0) return null;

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
 * (fuel = 14) karşılığı.
 */
export function rollForwardWith2429(
  start: SimpleDate,
  apply2429Calendar = true,
  extraHolidaysIso: string[] = [],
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

  for (let fuel = 0; fuel < 14; fuel += 1) {
    if (!inReligiousCalendarRange(cur)) {
      religiousCalendarVerified = false;
    }
    const info = nonWorkingDayInfo(cur, apply2429Calendar, extraSet);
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

export type DeadlineRegime = 'iyuk' | 'hmk';
export type IyukSuitKind = 'idareDanistay' | 'vergi' | 'ozel';
export type IyukFlowMode = 'dogrudan' | 'm10_sukut' | 'm11_ust_makam';
export type HmkKind =
  | 'cevapSuresi'
  | 'istinafBasvurusu'
  | 'temyizBasvurusu'
  | 'ihtiyatiTedbirItiraz'
  | 'ozelGun';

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
}): DeadlineResult {
  const start = fromIsoDate(params.startDateIso);
  const steps: DeadlineStep[] = [];
  const apply2429 = params.includeNationalHolidays !== false;
  const extraHolidaysIso = params.extraHolidaysIso ?? [];

  if (params.regime === 'iyuk') {
    const suitBase =
      params.iyukSuit === 'idareDanistay'
        ? 60
        : params.iyukSuit === 'vergi'
          ? 30
          : Math.max(1, Math.min(365, Math.round(params.iyukCustomDays || 30)));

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
      countOrigin = addDays(start, 30);
      steps.push({
        rule: 'İYUK m.10/2 Zımni Ret Süresi (30 Gün)',
        dateLabel: formatTrDate(countOrigin),
        detail: `${formatTrDate(start, false)} tarihli idari başvuruya 30 gün içinde cevap verilmediğinde istek reddedilmiş sayılır ve ${suitBase} günlük dava açma süresi başlar.`,
        tone: 'blue',
      });
    } else {
      const elapsed = params.iyukElapsedBeforeAppeal;
      if (!Number.isInteger(elapsed) || elapsed < 0 || elapsed >= suitBase) {
        throw new RangeError('Geçen gün sayısı dava süresinden küçük ve negatif olmayan bir tam sayı olmalı.');
      }
      effectiveDays = suitBase - elapsed;
      countOrigin = addDays(start, 30);
      steps.push({
        rule: 'İYUK m.11 Üst Makama Başvuru ve Kalan Süre',
        dateLabel: formatTrDate(countOrigin),
        detail: `Başvurudan önce ${elapsed} gün işlemişti. 30 günlük zımni ret (${formatTrDate(countOrigin, false)}) sonunda kalan ${effectiveDays} gün kaldığı yerden işler (${elapsed} + ${effectiveDays} = ${suitBase} gün).`,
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
    if (inJudicialRecess(rawEnd)) {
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
      steps.push({
        rule: 'İYUK m.8/2 Çalışma Günü Kontrolü',
        dateLabel: formatTrDate(cur),
        detail: religiousCalendarVerified
          ? 'Son gün hafta sonuna, dini/ulusal bayrama veya yarım gün arefeye rastlamadığından ek uzama gerekmedi.'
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
          : `(.ozel ${suitBase})`;
    const dExpr = `⟨${start.year}, ${start.month}, ${start.day}⟩`;
    const rExpr = `⟨${cur.year}, ${cur.month}, ${cur.day}⟩`;
    const leanFn =
      params.iyukFlow === 'm10_sukut'
        ? `computeIyukM10SilentRejectionDeadline ${dExpr} ${leanSuit}`
        : params.iyukFlow === 'm11_ust_makam'
          ? `computeIyukM11ResumeDeadline ${dExpr} ${leanSuit} ${params.iyukElapsedBeforeAppeal}`
          : `computeIyukDeadline ${dExpr} ${leanSuit}`;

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
      steps,
      leanExpr: `${leanFn} = ${rExpr}`,
    };
  }

  // HMK 6100 rejimi (2429 sayılı Kanun sabit + dini bayram + arefe varsayılan olarak uygulanır)
  const customHmkDays = Math.max(1, Math.min(365, Math.round(params.hmkCustomDays || 14)));
  const baseDays =
    params.hmkKind === 'ihtiyatiTedbirItiraz'
      ? 7
      : params.hmkKind === 'ozelGun'
        ? customHmkDays
        : 14;
  const subjectRecess = params.hmkKind !== 'ihtiyatiTedbirItiraz';
  const kindRuleLabel =
    params.hmkKind === 'cevapSuresi'
      ? 'HMK m.127 Cevap Dilekçesi Süresi (2 Hafta = 14 Gün)'
      : params.hmkKind === 'istinafBasvurusu'
        ? 'HMK m.345 İstinaf Başvuru Süresi (2 Hafta = 14 Gün)'
        : params.hmkKind === 'temyizBasvurusu'
          ? 'HMK m.361 Temyiz Başvuru Süresi (2 Hafta = 14 Gün)'
          : params.hmkKind === 'ihtiyatiTedbirItiraz'
            ? 'HMK m.394 İhtiyati Tedbire İtiraz Süresi (1 Hafta = 7 Gün)'
            : `HMK m.90-92 Kanuni / Hakim Tayinli Süre (${baseDays} Gün)`;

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
        rule: 'HMK m.103/1-a Adli Tatilde Görülen İş İstisnası',
        dateLabel: formatTrDate(raw),
        detail: 'İhtiyati tedbire ilişkin işler adli tatilde de görüldüğünden HMK m.104 uzaması uygulanmaz.',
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
    steps.push({
      rule: 'HMK m.93 İş Günü Kontrolü',
      dateLabel: formatTrDate(cur),
      detail: religiousCalendarVerified
        ? 'Son gün hafta sonuna, dini/ulusal bayrama veya yarım gün arefeye rastlamadığından süre aynı gün mesai bitiminde sona erer.'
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

  const leanKindExpr = params.hmkKind === 'ozelGun' ? `(.ozelGun ${baseDays})` : `.${params.hmkKind}`;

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
    steps,
    leanExpr: `computeHmkDeadline ⟨${start.year}, ${start.month}, ${start.day}⟩ ${leanKindExpr} = ⟨${cur.year}, ${cur.month}, ${cur.day}⟩`,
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

export function noticeWeeks(tenureMonths: number): number {
  if (tenureMonths < 6) return 2;
  if (tenureMonths < 18) return 4;
  if (tenureMonths <= 36) return 6;
  return 8;
}

export function annualLeaveDays(tenureYears: number, age: number, underground: boolean): number {
  if (tenureYears < 1) return 0;
  const base = tenureYears <= 5 ? 14 : tenureYears < 15 ? 20 : 26;
  const withAgeFloor = age <= 18 || age >= 50 ? Math.max(base, 20) : base;
  return underground ? withAgeFloor + 4 : withAgeFloor;
}

export function qualifiesForSeverance(reason: TerminationReason): boolean {
  return reason !== 'employerJustCauseM25_2' && reason !== 'employeeResignation';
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
}) {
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

  if (params.age < 12) {
    afterAge = 0;
    outcomeKind = 'noCriminalLiability';
    ageBracketLabel = '12 yaş altı (TCK m.31/1 ceza sorumluluğu yok)';
  } else if (params.age < 15) {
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
  } else if (params.age < 18) {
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
  const minorLimMonths =
    params.age < 12
      ? 0
      : params.age < 15
        ? culpability === 'absent'
          ? 0
          : Math.floor(adultLimMonths / 2)
        : params.age < 18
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
      return '2005 ilk metni (1/6/2005 - 7/7/2005, 7/12 yıl tavan)';
    case 'v2005_5377':
      return '5377 sayılı Kanun dönemi (8/7/2005 - 17/8/2026, 9/15 yıl tavan)';
    case 'v2026_7593':
      return '7593 sayılı Kanun dönemi (RG 18/8/2026 sonrası, m.31/4 dahil)';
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
    if (params.age < 15) d3 = Math.min(Math.floor(d2 / 2), 7 * daysPerYear);
    else if (params.age < 18) d3 = Math.min(Math.floor((d2 * 2) / 3), 12 * daysPerYear);
  } else if (ver === 'v2005_5377') {
    if (params.age < 15) d3 = Math.min(Math.floor(d2 / 2), 9 * daysPerYear);
    else if (params.age < 18) d3 = Math.min(Math.floor((d2 * 2) / 3), 15 * daysPerYear);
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

  const offenseVersion = tck31VersionAt(params.offenseDateIso);
  const decisionVersion = tck31VersionAt(effDecisionIso);
  const offenseFinalDays = computePenaltyDaysForVersion(offenseVersion, params);
  const decisionFinalDays = computePenaltyDaysForVersion(decisionVersion, params);

  if (decisionFinalDays < offenseFinalDays) {
    return {
      offenseVersion,
      decisionVersion,
      appliedVersion: decisionVersion,
      offenseFinalDays,
      decisionFinalDays,
      appliedFinalDays: decisionFinalDays,
      harsherBlockedByM7_2: false,
      retroactiveMilderApplied: true,
    };
  }
  return {
    offenseVersion,
    decisionVersion,
    appliedVersion: offenseVersion,
    offenseFinalDays,
    decisionFinalDays,
    appliedFinalDays: offenseFinalDays,
    harsherBlockedByM7_2: offenseFinalDays < decisionFinalDays,
    retroactiveMilderApplied: false,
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
): { rawEnd: SimpleDate; hitRecess: boolean; afterRecess: SimpleDate; finalDate: SimpleDate } {
  const rawEnd = addMonthsClamped(served, months);
  const hitRecess = !urgent && inJudicialRecess(rawEnd);
  const afterRecess: SimpleDate = hitRecess ? { year: rawEnd.year, month: 9, day: 7 } : rawEnd;
  const finalDate = rollForwardWith2429(afterRecess).finalDate;
  return { rawEnd, hitRecess, afterRecess, finalDate };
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

export type TmkZumre = 'first' | 'second' | 'third' | 'none';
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

  const kinGroupTotalLegal: Frac = effectivelyEmpty
    ? zero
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

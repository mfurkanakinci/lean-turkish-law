// Mevzuat Hazırlama Usul ve Esasları Hakkında Yönetmelik m.13 yazım tekniği denetçisi.
// Yönetmelik m.1/3 gereği milletvekillerince hazırlanan kanun teklifleri bu Yönetmeliğin
// kapsamı dışındadır; bu nedenle aynı kontroller belge türüne göre "kural denetimi"
// veya "yazım önerisi" olarak ayrılır.

export type DraftingDocKind = 'yonetmelik_cbk' | 'kanun_teklifi' | 'konsolide_kanun';

export interface DraftingIssue {
  kind: 'duplicate_bent' | 'bent_order' | 'bent_gap' | 'duplicate_paragraph' | 'paragraph_gap' | 'subbent_gap';
  severity: 'kural' | 'oneri';
  line: number;
  label: string;
  message: string;
}

export interface DraftingCheckResult {
  docKind: DraftingDocKind;
  scopeBadge: string;
  scopeNote: string;
  paragraphNumbers: number[];
  bentLetters: string[];
  subBentNumbers: number[];
  suppressedRepealGaps: number;
  issues: DraftingIssue[];
}

export const TURKISH_BENT_ALPHABET = [
  'a', 'b', 'c', 'ç', 'd', 'e', 'f', 'g', 'ğ', 'h',
  'ı', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'ö', 'p',
  'r', 's', 'ş', 't', 'u', 'ü', 'v', 'y', 'z',
] as const;

export const TURKISH_BENT_SEQUENCE: string[] = [
  ...TURKISH_BENT_ALPHABET,
  ...TURKISH_BENT_ALPHABET.map((l) => `${l}${l}`),
  ...TURKISH_BENT_ALPHABET.map((l) => `${l}${l}${l}`),
];

const BENT_INDEX = new Map<string, number>(
  TURKISH_BENT_SEQUENCE.map((letter, idx) => [letter, idx]),
);

const REPEAL_NOTE_RE = /\(\s*(?:mülga|mulga|iptal|yürürlükten\s+kaldır)/i;

export interface DraftingPreset {
  id: string;
  label: string;
  docKind: DraftingDocKind;
  text: string;
}

export const DRAFTING_PRESETS: DraftingPreset[] = [
  {
    id: 'cbk1-m256-ornek',
    label: '1 sayılı CBK m.256 örneği (mükerrer h bendi)',
    docKind: 'yonetmelik_cbk',
    text: `(1) Bakanlığın hizmet birimleri şunlardır:
a) İller İdaresi Genel Müdürlüğü,
b) Nüfus ve Vatandaşlık İşleri Genel Müdürlüğü,
c) Hukuk Hizmetleri Genel Müdürlüğü,
ç) Personel Genel Müdürlüğü,
d) Bilgi Teknolojileri Genel Müdürlüğü,
e) Strateji Geliştirme Başkanlığı,
f) Destek Hizmetleri Dairesi Başkanlığı,
g) Eğitim Dairesi Başkanlığı,
ğ) Avrupa Birliği ve Dış İlişkiler Dairesi Başkanlığı,
h) Sivil Toplumla İlişkiler Genel Müdürlüğü,
h) Güvenlik ve Acil Durumlar Koordinasyon Merkezi,
i) Teftiş Kurulu Başkanlığı.`,
  },
  {
    id: 'kanun-teklifi-ornek',
    label: 'Milletvekili kanun teklifi örneği (m.1/3 ayrımı)',
    docKind: 'kanun_teklifi',
    text: `(1) Başvuru usulü aşağıdaki esaslara göre yürütülür:
a) Başvuru yazılı veya elektronik ortamda yapılır.
c) Süreler tebliği izleyen günden itibaren işler.
(3) Bu maddeye ilişkin usul ve esaslar yönetmelikle belirlenir.`,
  },
  {
    id: 'konsolide-mulga-ornek',
    label: 'Konsolide mevcut kanun (mülga bentli)',
    docKind: 'konsolide_kanun',
    text: `(1) Kurulun görevleri şunlardır:
a) Yıllık çalışma programını onaylamak,
b) (Mülga: 2/7/2018-KHK-703/16 md.)
c) Denetim raporlarını değerlendirmek.`,
  },
];

export function checkDraftingTechnique(text: string, docKind: DraftingDocKind): DraftingCheckResult {
  const severity: 'kural' | 'oneri' = docKind === 'yonetmelik_cbk' ? 'kural' : 'oneri';
  const scopeBadge =
    docKind === 'yonetmelik_cbk'
      ? 'Yönetmelik m.13 kural denetimi'
      : docKind === 'kanun_teklifi'
        ? 'Yönetmelik m.1/3 gereği yalnız yazım önerisi'
        : 'Konsolide metin incelemesi (mülga boşlukları hariç)';
  const scopeNote =
    docKind === 'yonetmelik_cbk'
      ? 'Yürütme organınca hazırlanan yönetmelik ve CBK taslakları Mevzuat Hazırlama Usul ve Esasları Hakkında Yönetmelik m.13 fıkra, bent ve alt bent kurallarına tabidir.'
      : docKind === 'kanun_teklifi'
        ? 'Yönetmelik m.1/3 uyarınca milletvekillerince hazırlanan kanun teklifleri bu Yönetmeliğin kapsamı dışındadır. Aşağıdaki notlar bağlayıcı kural ihlali değil, yalnız yazım birliği önerisidir.'
        : 'Yürürlükteki konsolide kanunlarda önceki değişikliklerle kaldırılan bentler harf boşluğu bırakabilir. Bu modda mülga veya iptal şerhi içeren veya konsolide metindeki harf atlamaları hata olarak işaretlenmez.';

  const lines = text.split(/\r?\n/);
  const issues: DraftingIssue[] = [];
  const paragraphNumbers: number[] = [];
  const bentLetters: string[] = [];
  const subBentNumbers: number[] = [];
  let suppressedRepealGaps = 0;

  let currentBentGroup: Array<{ letter: string; idx: number; line: number; repealed: boolean }> = [];
  let currentSubBentGroup: Array<{ num: number; line: number; repealed: boolean }> = [];

  const flushSubBents = () => {
    const seen = new Set<number>();
    let prev = 0;
    for (const item of currentSubBentGroup) {
      if (seen.has(item.num)) {
        issues.push({
          kind: 'subbent_gap',
          severity,
          line: item.line,
          label: `${item.num}) alt bendi`,
          message: `Aynı bent altında ${item.num}) alt bent numarası birden fazla kez kullanılmış.`,
        });
      }
      seen.add(item.num);
      if (prev > 0 && item.num > prev + 1) {
        if (docKind === 'konsolide_kanun' || item.repealed) {
          suppressedRepealGaps += 1;
        } else {
          issues.push({
            kind: 'subbent_gap',
            severity,
            line: item.line,
            label: `${prev}) -> ${item.num})`,
            message: `Alt bent numaralaması ${prev}) sonrasında ${item.num}) ile atlama yapıyor.`,
          });
        }
      }
      prev = item.num;
    }
    currentSubBentGroup = [];
  };

  const flushBents = () => {
    flushSubBents();
    const seen = new Set<string>();
    let prevIdx = -1;
    let prevLetter = '';
    for (const item of currentBentGroup) {
      if (seen.has(item.letter)) {
        issues.push({
          kind: 'duplicate_bent',
          severity,
          line: item.line,
          label: `(${item.letter}) bendi`,
          message: `Aynı fıkra içinde "${item.letter})" bent harfi tekrar kullanılmış.`,
        });
      }
      seen.add(item.letter);

      if (prevIdx >= 0) {
        if (item.idx < prevIdx) {
          issues.push({
            kind: 'bent_order',
            severity,
            line: item.line,
            label: `${prevLetter}) -> ${item.letter})`,
            message: `Türk alfabesi sırasına göre "${item.letter})" bendi "${prevLetter})" bendinden önce gelir.`,
          });
        } else if (item.idx > prevIdx + 1) {
          const skipped = TURKISH_BENT_SEQUENCE.slice(prevIdx + 1, item.idx).join(', ');
          if (docKind === 'konsolide_kanun' || item.repealed) {
            suppressedRepealGaps += 1;
          } else {
            issues.push({
              kind: 'bent_gap',
              severity,
              line: item.line,
              label: `${prevLetter}) -> ${item.letter})`,
              message: `Bent dizisinde "${skipped}" harfi atlanmış görünüyor (mülga şerhi yoksa sıralama kontrol edilmeli).`,
            });
          }
        }
      }
      prevIdx = item.idx;
      prevLetter = item.letter;
    }
    currentBentGroup = [];
  };

  const seenParagraphs = new Set<number>();
  let prevParagraph = 0;

  for (let i = 0; i < lines.length; i += 1) {
    const rawLine = lines[i];
    const trimmed = rawLine.trim();
    if (!trimmed) continue;
    const lineNo = i + 1;
    const hasRepealNote = REPEAL_NOTE_RE.test(trimmed);

    const paraMatch = trimmed.match(/^\((\d+)\)\s*/);
    if (paraMatch) {
      flushBents();
      const num = Number(paraMatch[1]);
      paragraphNumbers.push(num);
      if (seenParagraphs.has(num)) {
        issues.push({
          kind: 'duplicate_paragraph',
          severity,
          line: lineNo,
          label: `(${num}) fıkrası`,
          message: `(${num}) numaralı fıkra metin içinde birden fazla kez geçiyor.`,
        });
      }
      seenParagraphs.add(num);
      if (prevParagraph > 0 && num > prevParagraph + 1) {
        if (docKind === 'konsolide_kanun' || hasRepealNote) {
          suppressedRepealGaps += 1;
        } else {
          issues.push({
            kind: 'paragraph_gap',
            severity,
            line: lineNo,
            label: `(${prevParagraph}) -> (${num})`,
            message: `Fıkra numaralaması (${prevParagraph}) sonrasında (${num}) ile atlama yapıyor.`,
          });
        }
      }
      prevParagraph = num;
      continue;
    }

    const bentMatch = trimmed.match(/^([a-zçğıöşü]{1,3})\)\s*/);
    if (bentMatch) {
      flushSubBents();
      const letter = bentMatch[1];
      const idx = BENT_INDEX.get(letter);
      if (idx !== undefined) {
        bentLetters.push(letter);
        currentBentGroup.push({ letter, idx, line: lineNo, repealed: hasRepealNote });
      }
      continue;
    }

    const subMatch = trimmed.match(/^(\d+)\)\s*/);
    if (subMatch) {
      const num = Number(subMatch[1]);
      subBentNumbers.push(num);
      currentSubBentGroup.push({ num, line: lineNo, repealed: hasRepealNote });
    }
  }

  flushBents();

  return {
    docKind,
    scopeBadge,
    scopeNote,
    paragraphNumbers,
    bentLetters,
    subBentNumbers,
    suppressedRepealGaps,
    issues,
  };
}

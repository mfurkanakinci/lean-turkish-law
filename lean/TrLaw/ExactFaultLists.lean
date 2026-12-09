/-
  TrLaw/ExactFaultLists.lean
  Belge ve Kural Basina Kesin Bulgu Listesi (Exact Fault-List) Teoremleri (Lean 4).

  Toplam bulgu sayisi ayni kalirken bir bulgunun dusup yerine baska bir bulgunun
  girmesini (sessiz kayma / regresyon) yakalamak icin, derlenen graf uzerinde
  `findRepealedTargetViolations` fonksiyonunun dondurdugu tam `(kaynak, hedef)`
  listesi birebir esitlik teoremleriyle sabitlenir.

  Not: Bu teoremler cikarilan graf kayitlari uzerinde calisir; duzyazi hukuki
  yorum yerine sabitlenmis bulgu listesinin regresyon kontrolunu saglar.
  Sifir `sorry`, sifir uyari.
-/

import TrLaw.Schema
import TrLaw.CoreCodes

namespace TrLaw.ExactFaultLists

open TrLaw

/-- Bir grafta `findRepealedTargetViolations` tarafindan bulunan tum `(kaynak, hedef)` ciftleri. -/
def repealedTargetPairs (g : StatutoryGraph) : List (ArticleId × ArticleId) :=
  (findRepealedTargetViolations g).map (fun e => (e.source, e.target))

/-- Belirli bir kanun numarasindan cikan aktif mulga-hedef ihlallerinin tam `(kaynak, hedef)` listesi. -/
def repealedTargetPairsForLaw (g : StatutoryGraph) (lawNo : String) : List (ArticleId × ArticleId) :=
  (repealedTargetPairs g).filter (fun (src, _) => src.lawNumber == lawNo)

/-- Tek kanun, tek kural: 2935 sayili OHAL Kanununun derlenen alt graf uzerindeki
    mulga hedef ihlalleri tam olarak iki Anayasa maddesidir (m.4 -> AY m.91 ve m.11 -> AY m.121). -/
theorem exact_repealed_list_2935_ohal :
    repealedTargetPairsForLaw auditSpotlightGraph "2935" =
      [ (⟨"2935", .madde, 4, ""⟩, ⟨"2709", .madde, 91, ""⟩),
        (⟨"2935", .madde, 11, ""⟩, ⟨"2709", .madde, 121, ""⟩) ] := by
  decide

/-- Tek kural, tam spotlight grafi: `auditSpotlightGraph` icindeki tum mulga hedef
    ihlalleri eksiksiz ve birebir sirali sekiz `(kaynak, hedef)` ciftinden olusur.
    Herhangi bir bulgu degisirse veya silinirse bu teorem derleme aninda bozulur. -/
theorem exact_repealed_list_spotlight_all :
    repealedTargetPairs auditSpotlightGraph =
      [ (⟨"2935", .madde, 4, ""⟩, ⟨"2709", .madde, 91, ""⟩),
        (⟨"2935", .madde, 11, ""⟩, ⟨"2709", .madde, 121, ""⟩),
        (⟨"3713", .madde, 4, ""⟩, ⟨"2709", .madde, 120, ""⟩),
        (⟨"3346", .madde, 2, ""⟩, ⟨"2709", .madde, 162, ""⟩),
        (⟨"193", .madde, 63, ""⟩, ⟨"t5-657", .madde, 190, ""⟩),
        (⟨"2575", .madde, 54, ""⟩, ⟨"t5-657", .madde, 226, ""⟩),
        (⟨"1219", .ek, 7, ""⟩, ⟨"1219", .ek, 4, ""⟩),
        (⟨"1053", .madde, 1, ""⟩, ⟨"6200", .madde, 37, ""⟩) ] := by
  decide

/-- Tamlik kontrolu: 2935 sayili Kanun alt listesi gercekten 2 ogeden olusur ve
    `findRepealedTargetViolations` listesinin bos olmadigini dogrudan gosterir. -/
theorem exact_repealed_list_lengths :
    (repealedTargetPairsForLaw auditSpotlightGraph "2935").length = 2 ∧
    (repealedTargetPairs auditSpotlightGraph).length = 8 := by
  decide

end TrLaw.ExactFaultLists

/- TrLaw/Secondary/Meta.lean — ikincil_mevzuat tam korpus üst-verisi (otomatik üretim). -/

namespace TrLaw.Secondary

structure SecondaryCorpusMeta where
  totalDocsInDb          : Nat
  yonetmelikDocsInDb     : Nat
  tebligDocsInDb         : Nat
  tuzukDocsInDb          : Nat
  totalPassagesInDb      : Nat
  docsWithPrimaryCites   : Nat
  docsWithDayanakCites   : Nat
  totalEdgesCompiled     : Nat
  docLevelStaleUnack     : Nat
  docLevelStaleDayanak   : Nat
  deriving Repr, DecidableEq

def secondaryCorpusMeta : SecondaryCorpusMeta := {
  totalDocsInDb        := 9451
  yonetmelikDocsInDb   := 4376
  tebligDocsInDb       := 4965
  tuzukDocsInDb        := 110
  totalPassagesInDb    := 278330
  docsWithPrimaryCites := 6276
  docsWithDayanakCites := 4535
  totalEdgesCompiled   := 23118
  docLevelStaleUnack   := 661
  docLevelStaleDayanak := 228
}

end TrLaw.Secondary

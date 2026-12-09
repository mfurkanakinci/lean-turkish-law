/-
  TrLaw/FullCorpus.lean
  Tüm Türk mevzuatı çerçeve korpusunun (949 belge, 35.025 madde, 14.868 yürürlükteki
  gövde atfı) Lean 4 ile derlenmiş tam grafı ve O(N) hızlı kanun teklifi etki motoru.
-/

import Std.Data.HashMap
import TrLaw.Schema
import TrLaw.Corpus.Shard0
import TrLaw.Corpus.Shard1
import TrLaw.Corpus.Shard2
import TrLaw.Corpus.Shard3
import TrLaw.Corpus.Shard4
import TrLaw.Corpus.Shard5
import TrLaw.Corpus.Shard6
import TrLaw.Corpus.Shard7

namespace TrLaw.FullCorpus

open TrLaw

/-- 8 paralel Lean 4 parçasından birleştirilen tüm 35.025 madde düğümü. -/
def allNodes : Array ArticleNode :=
  #[Corpus.shard0Nodes, Corpus.shard1Nodes, Corpus.shard2Nodes, Corpus.shard3Nodes, Corpus.shard4Nodes, Corpus.shard5Nodes, Corpus.shard6Nodes, Corpus.shard7Nodes].foldl (· ++ ·) #[]

/-- 8 paralel Lean 4 parçasından birleştirilen tüm 14.868 yürürlükteki gövde atfı. -/
def allEdges : Array CitationEdge :=
  #[Corpus.shard0Edges, Corpus.shard1Edges, Corpus.shard2Edges, Corpus.shard3Edges, Corpus.shard4Edges, Corpus.shard5Edges, Corpus.shard6Edges, Corpus.shard7Edges].foldl (· ++ ·) #[]

/-- `ArticleId` anahtarlı O(1) arama tablosu (35.025 düğüm). -/
structure FastCorpusIndex where
  nodeMap      : Std.HashMap String ArticleNode
  reverseDeps  : Std.HashMap String (Array ArticleId)
  totalNodes   : Nat
  totalEdges   : Nat

def buildFastIndex : FastCorpusIndex := Id.run do
  let mut nm : Std.HashMap String ArticleNode := {}
  for n in allNodes do
    nm := nm.insert (toString n.id) n
  let mut rdeps : Std.HashMap String (Array ArticleId) := {}
  for e in allEdges do
    if !e.explicitMulga && e.source != e.target then
      let k := toString e.target
      let cur := rdeps.getD k #[]
      if !cur.contains e.source then
        rdeps := rdeps.insert k (cur.push e.source)
  return {
    nodeMap := nm
    reverseDeps := rdeps
    totalNodes := allNodes.size
    totalEdges := allEdges.size
  }

/-- Tam korpus (35.025 madde) üzerinde tek veya çoklu ilga teklifinin O(1) yetim analizi. -/
structure FastLintReport where
  targets        : Array String
  orphaned       : Array ArticleId
  affectedLaws   : Array String
  safe           : Bool
  deriving Repr

def lintRepealsFast (idx : FastCorpusIndex) (targetIds : Array String) : FastLintReport := Id.run do
  let mut orphans : Array ArticleId := #[]
  let mut laws : Array String := #[]
  for tid in targetIds do
    let deps := idx.reverseDeps.getD tid #[]
    for src in deps do
      let sk := toString src
      if !targetIds.contains sk then
        match idx.nodeMap[sk]? with
        | some sn =>
          if sn.isInForce then
            if !orphans.contains src then
              orphans := orphans.push src
            if !laws.contains src.lawNumber then
              laws := laws.push src.lawNumber
        | none => pure ()
  return {
    targets := targetIds
    orphaned := orphans
    affectedLaws := laws
    safe := orphans.isEmpty
  }

/-- Tam korpus üzerinde O(N) bağımsız sağlık sayımı (Lean 4 ikilisiyle birebir doğrulama). -/
structure FullAuditCounts where
  nodesTotal         : Nat
  nodesInForce       : Nat
  nodesRepealed      : Nat
  nodesAymAnnulled   : Nat
  nodesAymPending    : Nat
  edgesTotal         : Nat
  edgesRepealedTgt   : Nat
  edgesAymTgt        : Nat
  edgesStaleCode     : Nat
  edgesDangling      : Nat
  deriving Repr

def runFullCorpusAudit (idx : FastCorpusIndex) : FullAuditCounts := Id.run do
  let mut inForce := 0
  let mut rep := 0
  let mut aymA := 0
  let mut aymP := 0
  for n in allNodes do
    match n.status with
    | .active      => inForce := inForce + 1
    | .repealed    => rep := rep + 1
    | .aymAnnulled => aymA := aymA + 1
    | .aymPending  => aymP := aymP + 1
  let mut eRep := 0
  let mut eAym := 0
  let mut eStale := 0
  let mut eDang := 0
  for e in allEdges do
    if !e.explicitMulga then
      if e.targetSuperseded then
        eStale := eStale + 1
      else
        match idx.nodeMap[toString e.target]? with
        | none => eDang := eDang + 1
        | some tn =>
          match tn.status with
          | .repealed    => eRep := eRep + 1
          | .aymAnnulled => eAym := eAym + 1
          | .aymPending  => eAym := eAym + 1
          | .active      => pure ()
  return {
    nodesTotal := allNodes.size
    nodesInForce := inForce
    nodesRepealed := rep
    nodesAymAnnulled := aymA
    nodesAymPending := aymP
    edgesTotal := allEdges.size
    edgesRepealedTgt := eRep
    edgesAymTgt := eAym
    edgesStaleCode := eStale
    edgesDangling := eDang
  }

end TrLaw.FullCorpus

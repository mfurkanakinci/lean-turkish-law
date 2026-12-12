/-
  NEGATIVE CONTROL 52 (Subclause Tree / Yonetmelik m. 13):
  Changing sub-bent (1) inside bent (a) marks a citation to sibling sub-bent (2) of the same bent (a) as an .exact target match.
  The Lean 4 kernel MUST REJECT this false claim.
-/
import TrLaw.SubclauseImpact

open TrLaw
open TrLaw.SubclauseImpact

theorem nc52_different_subbent_exact_false :
    let aid : ArticleId := { lawNumber := "5510", kind := .madde, number := 4 }
    let changed : SubclausePath := { article := aid, fikra := some 1, bent := some "a", subBent := some "1" }
    let cit : SubclauseCitation :=
      { source := { lawNumber := "4857", kind := .madde, number := 10 }
        target := { article := aid, fikra := some 1, bent := some "a", subBent := some "2" } }
    classifySubclauseRelation changed cit = .exact := by
  decide

/-
  NEGATIVE CONTROL 63 (Verified Legislative Patch Compiler — Frame Preservation):
  Deliberately FALSE claim that applying a `replacePhrase` operation targeting
  `"5237:m-31"` alters an untouched sibling article `"5237:m-32"`.
  The Lean 4 kernel MUST REJECT this proof via `decide`!
-/
import TrLaw.LegislativePatch

open TrLaw.LegislativePatch

theorem false_patch_frame_violation :
    let doc : StatuteDoc := {
      articles := [
        { articleKey := "5237:m-31", heading := "Yas kucuklugu",
          paragraphs := [{ ordinal := 1, text := "Oniki yil hapis." }] },
        { articleKey := "5237:m-32", heading := "Akil hastaligi",
          paragraphs := [{ ordinal := 1, text := "Ceza verilmez." }] }
      ]
    }
    let op : PatchOp := {
      opId := "op-1",
      targetArticle := "5237:m-31",
      kind := .replacePhrase (some 1) "Oniki" "Onbes"
    }
    (match applyOp doc op with
    | .ok res =>
      !(findArticle res.doc "5237:m-32" == findArticle doc "5237:m-32")
    | .error _ => false) = true := by
  decide

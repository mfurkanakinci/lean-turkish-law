/-
  NEGATIVE CONTROL 62 (Verified Legislative Patch Compiler — Ambiguous Overlapping Phrase):
  Deliberately FALSE claim that `replaceUniqueString "aa" "bb" "aaa"` silently applies
  and returns `some "bba"` instead of failing closed (`none`) because `"aa"` occurs twice
  with overlap inside `"aaa"`.
  The Lean 4 kernel MUST REJECT this proof!
-/
import TrLaw.LegislativePatch

open TrLaw.LegislativePatch

theorem false_patch_ambiguous_phrase_silent_apply :
    replaceUniqueString "aa" "bb" "aaa" = some "bba" := by
  decide

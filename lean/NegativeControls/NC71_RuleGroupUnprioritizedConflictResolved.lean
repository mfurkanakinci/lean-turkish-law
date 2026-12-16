import TrLaw.RuleGroupAudit

/-!
# NC71 — False Legal Claim: Unprioritized Conflicting Rules Silently Resolved

Asserts the FALSE legal claim that an unordered rule group with two applicable
rules yielding distinct outcomes (`14` vs `20`) and NO `beats` priority edge
evaluates to `.resolved` instead of `.conflict` under `TrLaw.RuleGroupAudit`.
Lean 4 MUST reject this file.
-/

open TrLaw.RuleGroupAudit

private def conflictingPair : RuleGroup Nat Nat :=
  { groupId := "nc71_unprioritized_conflict"
    rules := [
      { id := "rule_base_14", citation := "base", applies := fun _ => true, outcome := fun _ => 14 },
      { id := "rule_age_20", citation := "age", applies := fun _ => true, outcome := fun _ => 20 }
    ]
    beats := [] }

theorem false_claim_unprioritized_conflict_resolved :
    evalRuleGroup conflictingPair 3 = .resolved "rule_base_14" 14 := by
  decide

import Solidity.Source.AssumptionV2.ExpressionTraversal

namespace Solidity.Source.AssumptionV2.Traversal.Tests

/-- A mutating test selects a distinct call at `[1]` in the changed local state. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let c : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let branch : RExpr E [.bool] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let other : RExpr E [.bool] (.ret []) := .cond (.bool false) branch branch
    let parent := Config.of 12 (.expression F true [] [] (.cond c branch other))
      (.cons (.bool false) .nil, state)
    let child := Config.of 11 (.expression F true [1] [] branch)
      (.cons (.bool true) .nil, state)
    let next : Items E [] false .body [] [] := .nil
    let site : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next,
      [1, 1, 0, 0], [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G,
      { F with checked := true }, 0, none, none, true⟩
    let receipt : Refusal E := ⟨[], site, (.nil, state), (.nil, state)⟩
    ExpressionEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none parent child ∧
      child.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt ∧
      parent.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt ∧
      ∃ extracted, ExpressionEdge (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none parent extracted ∧
        extracted.fuel = 11 ∧ extracted.Refused (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none receipt := by
  refine ⟨.conditionalYes 11 F true [] [] _ _ _ _ _ (.inl rfl) rfl, by rfl, by rfl, ?_⟩
  apply expression_origin
  rfl

end Solidity.Source.AssumptionV2.Traversal.Tests

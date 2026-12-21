import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Expression

/-! Kernel-reduced controls exercise selected expression paths, receipt identity,
and a finite-exhaustion comparison in the unchanged recursive evaluator. -/
namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Expression
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

private def call {E : Env} : RExpr E [] (.ret []) :=
  .call FamilyExamples.calleeDecl rfl .nil

private def receipt {E : Env} (G : Glob E) (F : Fr) (state : St E)
    (path : List Nat) : Refusal E :=
  ⟨[], ⟨.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] []),
    path, [FamilyExamples.calleeDecl], FamilyExamples.calleeGlob G,
    { F with checked := true }, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩

/-- `true ? callee() : callee()` selects the yes path and preserves its full receipt. -/
theorem conditional_yes {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let parent := Config.of 9 (.expression F true [] [] (.cond (.bool true) call call)) (.nil, state)
    let child := Config.of 8 (.expression F true [1] [] call) (.nil, state)
    parent.Refused source program none (receipt G F state [1, 1, 0, 0]) ∧
      child.Refused source program none (receipt G F state [1, 1, 0, 0]) := by
  dsimp only
  constructor
  · apply ExpressionRefusal.propagates (.conditionalYes 8 F true [] [] (.bool true) call call
      (.nil, state) (.nil, state) (.inl rfl) rfl)
    rfl
  · rfl

/-- `false ? callee() : callee()` selects the no path; zero fuel is ordinary timeout. -/
theorem conditional_no_and_timeout {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let invocation : Invocation E [] (RVal E.layout (.ret [])) :=
      .expression F true [] [] (.cond (.bool false) call call)
    (Config.of 9 invocation (.nil, state)).Refused source program none (receipt G F state [2, 1, 0, 0]) ∧
      ((invocation.run source program none 0).run (.nil, state)).1 = .error (.source .timeout) := by
  dsimp only
  constructor
  · apply ExpressionRefusal.propagates (.conditionalNo 8 F true [] [] (.bool false) call call
      (.nil, state) (.nil, state) (.inl rfl) rfl)
    rfl
  · rfl

/-- `(callee(),)` propagates refusal through its sole argument-list callback. -/
theorem tuple_call {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let args : RArgs E [] [.ret []] := .cons call .nil
    (Config.of 10 (.expression F true [] [] (.tuple args)) (.nil, state)).Refused source program none
      (receipt G F state [0, 0, 1, 0, 0]) := by
  dsimp only
  apply ExpressionRefusal.sole _ _ _ 9 F true [] [] _ _ _ (.tuple _) (.inl rfl)
  rfl

#print axioms ExpressionRefusal.sole
#print axioms ExpressionRefusal.assignment_rhs
#print axioms ExpressionRefusal.assignment_location
#print axioms ExpressionRefusal.index_base
#print axioms ExpressionRefusal.propagates
#print axioms conditional_yes
#print axioms conditional_no_and_timeout
#print axioms tuple_call
end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Expression

import Solidity.Source.AssumptionV2.AggregateTraversal

namespace Solidity.Examples.Source.AggregateTraversal

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- The actual typed callee refusal has a finite trace with the same receipt
    and a leaf at strictly positive fuel. -/
theorem callee_refusal_has_trace {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let parent := Config.of 8 (.expression F true [] []
      (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) (.nil, state)
    let next : Items E [] false .body [] [] := .nil
    let point : Point E [] := ⟨.items (FamilyExamples.calleeGuard E) next, [1, 0, 0],
      [FamilyExamples.calleeDecl], source, { F with checked := true }, 0, none, none, true⟩
    let receipt : Refusal E := ⟨[], point, (.nil, state), (.nil, state)⟩
    ∃ terminal count,
      Trace source program none (AggregateEdge source program none) receipt parent terminal count ∧
      terminal.fuel + count = parent.fuel ∧ 0 < terminal.fuel := by
  intro source program parent next point receipt
  have refused : parent.Refused source program none receipt :=
    congrArg Prod.fst (FamilyExamples.callee_refusal G F state)
  obtain ⟨terminal, count, trace⟩ := aggregate_trace_complete source program none parent receipt refused
  exact ⟨terminal, count, trace, trace.fuel_count, trace.terminal_positive⟩

end Solidity.Examples.Source.AggregateTraversal

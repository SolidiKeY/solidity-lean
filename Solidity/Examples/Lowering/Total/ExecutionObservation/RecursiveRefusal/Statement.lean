import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.Statement

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Statement
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- Assignment selects the false arm with updated locals. Its exact receipt
retains both snapshots, while the unselected arm succeeds. At horizon one,
the condition instead exhausts fuel before mutating locals or entering an arm. -/
theorem false_branch_receipt {E} (G : Glob E) (F : Fr) (state : St E) :
    let program := Program.legacy G.prog
    let guard : Guard E [.bool] := ⟨"false-arm", .bool false⟩
    let next : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    let yes : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
    let no : Stmt E [] false .body [.bool] [.bool] := .assume guard next
    let cond : RExpr E [.bool] .bool := .assign (.local .here) (.bool false)
    let locals : Locals E.layout [.bool] := .cons (.bool true) .nil
    let changed : Locals E.layout [.bool] := .cons (.bool false) .nil
    let child := Config.of 5 (.statement F true [2] [] 0 none no changed) (.nil, state)
    let parent := Config.of 6 (.statement F true [] [] 0 none (.ifElse cond yes no) locals) (.nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [2] [] (.statement guard next),
      (changed, state), (changed, state)⟩
    StatementEdge G program none parent child ∧
    child.run G program none = (.error (.refused receipt), (.nil, state)) ∧
    parent.run G program none = child.run G program none ∧
    (Config.of 5 (.statement F true [1] [] 0 none yes changed) (.nil, state)).run G program none =
      (.ok (.normal changed), (.nil, state)) ∧
    (Config.of 1 (.statement F true [] [] 0 none (.ifElse cond yes no) locals) (.nil, state)).run G program none =
      (.error (.source .timeout), (.nil, state)) := by
  refine ⟨.no 5 F true [] [] 0 none _ _ _ _ (.ifElse _ _ _) _ _ (.val (.bool false))
    (.bool false) (by intro h; cases h) _ _ _ rfl rfl, rfl, rfl, rfl, rfl⟩

#print axioms statement_guard_refusal_propagates
#print axioms statement_next_refusal_propagates
#print axioms statement_block_refusal_propagates
#print axioms statement_condition_refusal_propagates
#print axioms statement_yes_refusal_propagates
#print axioms statement_no_refusal_propagates
#print axioms statement_for_init_refusal_propagates
#print axioms statement_for_loop_refusal_propagates
#print axioms false_branch_receipt

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Statement

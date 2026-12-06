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

/-- The first body succeeds and clears a local; normal restoration selects a
second loop invocation whose guard refuses with the changed local snapshot. -/
theorem while_resumption_receipt {E} (G : Glob E) (F : Fr) (state : St E) :
    let program := Program.legacy G.prog
    let guard : Guard E [.bool] := ⟨"after-while-resumption", .local .here⟩
    let next : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] :=
      .legacy (.expr (.assign (.local .here) (.bool false)))
    let body : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] := .assume guard next
    let loop : Stmt E [] false .body [.bool] [.bool] := .whileLoop (.bool true) body
    let locals : Locals E.layout [.bool] := .cons (.bool true) .nil
    let changed : Locals E.layout [.bool] := .cons (.bool false) .nil
    let parent := Config.of 6 (.statement F true [] [] 0 none loop locals) (.nil,state)
    let child := Config.of 5 (.statement F true [] [] 0 none loop changed) (.nil,state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next),
      (changed,state), (changed,state)⟩
    StatementEdge G program none parent child ∧
      parent.run G program none = child.run G program none ∧
      child.run G program none = (.error (.refused receipt), (.nil,state)) := by
  intro program guard next body loop locals changed parent child receipt
  have conditionRun : (AM.sub locals ((family G program none 5).expression F true [0] []
      (.bool true))).run (.nil,state) = (.ok (.val (.bool true),locals), (.nil,state)) := rfl
  have readRun : (AM.lift (getV (.val (.bool true) : RVal E.layout .bool))).run
      (.nil,state) = (.ok (.bool true), (.nil,state)) := rfl
  have bodyRun : ((family G program none 5).statement F true [1] [] 0 none body locals).run
      (.nil,state) = (.ok (.normal changed), (.nil,state)) := rfl
  have restoreRun : (AM.lift (Solidity.Source.EM.lift (changed.restore [.bool]))).run
      (.nil,state) = (.ok changed, (.nil,state)) := rfl
  refine ⟨.whileAgain (n := 5) (locals := locals) (next := locals) (restored := changed)
    (value := .val (.bool true)) (out := .normal changed)
    (before := (.nil,state)) (middle := (.nil,state)) (after := (.nil,state))
    (afterBody := (.nil,state)) (.decorated _ _) conditionRun readRun bodyRun
      (.normal changed changed rfl), ?_, rfl⟩
  change (StatementStep.whileLoop ((family G program none 5).statementCalls true)
    F 0 none [] [] (lp := false) (.bool true) body locals).run (.nil,state) = _
  simp only [StatementStep.whileLoop, Family.statementCalls, Family.itemsCalls, Family.blockCalls,
    AM.run_bind, List.nil_append, conditionRun, readRun, bodyRun, restoreRun]
  rfl

#print axioms statement_while_condition_refusal_propagates
#print axioms statement_while_body_refusal_propagates
#print axioms statement_while_again_refusal_propagates
#print axioms statement_do_body_refusal_propagates
#print axioms statement_do_condition_refusal_propagates
#print axioms statement_do_again_refusal_propagates
#print axioms while_resumption_receipt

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

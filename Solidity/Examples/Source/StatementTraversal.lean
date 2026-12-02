import Solidity.Source.AssumptionV2.StatementTraversal

/-! Concrete consumers of the local extraction rules. Every refusal premise
below is computed by the existing Source machine, with no admission hypotheses. -/
namespace Solidity.Source.AssumptionV2.Traversal.Tests

private def guard (E : Env) : Guard E [.bool] := ⟨"statement-consumer", .bool false⟩
private def skip (E : Env) : Stmt E [] false .body [.bool] [.bool] := .legacy .skip
private def guarded (E : Env) : Stmt E [] false .body [.bool] [.bool] := .assume (guard E) (skip E)
private def receipt {E} (G : Glob E) (F : Fr) (path : List Nat)
    (locals : Locals E.layout [.bool]) (state : St E) : Refusal E :=
  ⟨[.bool], point G none F true 0 none path [] (.statement (guard E) (skip E)),
    (locals, state), (locals, state)⟩

/-- The actual false statement guard creates the returned receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let parent := Config.of 6 (.statement F true [] [] 0 none (guarded E) locals) (.nil, state)
    let r := receipt G F [] locals state
    (Leaf G (Program.legacy G.prog) none parent r ∨
      ∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧
        child.Refused G (Program.legacy G.prog) none r) ∧
    parent.run G (Program.legacy G.prog) none = (.error (.refused r), (.nil, state)) := by
  exact ⟨statement_assume_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    (guard E) (skip E) _ _ _ rfl, rfl⟩

/-- Block extraction preserves the exact receipt from its entered items. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let body : Items E [] false .body [.bool] [.bool] := .stmt (guarded E) .nil
    let parent := Config.of 8 (.statement F true [] [] 0 none (.block body) locals) (.nil, state)
    let r := receipt G F [0,0] locals state
    ∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧ child.fuel = 7 ∧
      child.Refused G (Program.legacy G.prog) none r := by
  obtain ⟨child, edge, same⟩ := statement_block_origin G (Program.legacy G.prog) none 7 F true [] [] 0 none
    _ (.stmt (guarded E) (.nil : Items E [] false .body [.bool] [.bool]))
    (.decorated _) (.cons (.bool false) .nil) (.nil, state) _ rfl
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- The condition mutation selects the yes child at the changed local state;
the extraction API carries that same receipt at the actual predecessor fuel. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let changed : Locals E.layout [.bool] := .cons (.bool true) .nil
    let cond : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let parent := Config.of 6 (.statement F true [] [] 0 none (.ifElse cond (guarded E) (skip E)) locals) (.nil, state)
    let chosen := Config.of 5 (.statement F true [1] [] 0 none (guarded E) changed) (.nil, state)
    let r := receipt G F [1] changed state
    (∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧ child.fuel = 5 ∧
      child.Refused G (Program.legacy G.prog) none r) ∧
    StatementEdge G (Program.legacy G.prog) none parent chosen ∧
    chosen.Refused G (Program.legacy G.prog) none r := by
  refine ⟨?_, .yes 5 F true [] [] 0 none _ _ _ _ (.ifElse _ _ _) _ _ (.val (.bool true)) _ _ _ rfl rfl, rfl⟩
  obtain ⟨child, edge, same⟩ := statement_branch_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    _ (.assign (.local .here) (.bool true)) (guarded E) (some (skip E))
    (.ifElse _ _ _) (.cons (.bool false) .nil) (.nil, state) _ rfl
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- For entry extracts the actually refusing initializer, without executing
an unrelated loop successor or assuming initializer normal completion. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let init : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] := .assume (guard E) (.legacy .skip)
    let body : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] := .legacy .skip
    let parent := Config.of 6 (.statement F true [] [] 0 none (.forLoop (l := false) init .none .none body) locals) (.nil, state)
    let r : Refusal E := ⟨[.bool], point G none F true 0 none [0] []
      (.statement (guard E) (.legacy .skip : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])),
      (locals, state), (locals, state)⟩
    ∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧ child.fuel = 5 ∧
      child.Refused G (Program.legacy G.prog) none r := by
  obtain ⟨child, edge, same⟩ := statement_for_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    (l := false) _ (.assume (guard E) (.legacy .skip) : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])
    .none .none (.legacy .skip : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])
    (.decorated _ _ _ _) (.cons (.bool false) .nil) (.nil, state) _ rfl
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- A true condition mutates the local before the while body refuses. The
extracted body is at the predecessor horizon with the same changed-state receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let changed : Locals E.layout [.bool] := .cons (.bool true) .nil
    let body : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] := .assume (guard E) (.legacy .skip)
    let cond : RExpr E [.bool] .bool := .assign (.local .here) (.bool true)
    let parent := Config.of 6 (.statement F true [] [] 0 none (.whileLoop (l := false) cond body) locals) (.nil, state)
    let r : Refusal E := ⟨[.bool], point G none F true 0 none [1] []
      (.statement (guard E) (.legacy .skip : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])),
      (changed, state), (changed, state)⟩
    ∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧ child.fuel = 5 ∧
      child.Refused G (Program.legacy G.prog) none r := by
  obtain ⟨child, edge, same⟩ := statement_while_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    (l := false) _ (.assign (.local .here) (.bool true))
    (.assume (guard E) (.legacy .skip) : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])
    (.decorated _ _) (.cons (.bool false) .nil) (.nil, state) _ rfl
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- Exposing a legacy branch preserves the actual entered-callee refusal,
including the chosen arm's path, callback horizon, receipt and complete state. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let call : RExpr E [] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let raw : RStmt E [] false .body [] [] := .ifThen (.bool true) (.expr call)
    let original := Config.of 12 (.statement F true [] [] 0 none (.legacy raw) .nil) (.nil, state)
    let exposed := Config.of 12 (.statement F true [] [] 0 none (statementHead (.legacy raw)) .nil) (.nil, state)
    exposed.run source program none = original.run source program none ∧
    original.run source program none = (.error (.refused ⟨[],
      point source none { F with checked := true } true 0 none [1,0,1,0,0] [FamilyExamples.calleeDecl]
        (.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] [])),
      (.nil, state), (.nil, state)⟩), (.nil, state)) := by
  refine ⟨?_, rfl⟩
  have preserved := statementHead_run (FamilyExamples.calleeGlob G) F 11 0 none none true
      ((family (FamilyExamples.calleeGlob G) (FamilyExamples.calleeProgram G) none 11).statementCalls true) [] []
      (.legacy (.ifThen (.bool true) (.expr (.call FamilyExamples.calleeDecl (by rfl) .nil))) :
        Stmt E [] false .body [] []) .nil
  simpa only [Config.run, Config.of, Invocation.run] using
    congrArg (fun action : AM E [] (Out E.layout [] []) => action.run (.nil, state)) preserved

/-- The do body refuses before its false condition is entered; extraction
returns that actual predecessor visit with the complete original-state receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let body : Stmt E [] false ⟨true,false⟩ [.bool] [.bool] := .assume (guard E) (.legacy .skip)
    let parent := Config.of 6 (.statement F true [] [] 0 none
      (.doWhile (l := false) body (.bool false)) locals) (.nil, state)
    let r : Refusal E := ⟨[.bool], point G none F true 0 none [0] []
      (.statement (guard E) (.legacy .skip : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])),
      (locals, state), (locals, state)⟩
    ∃ child, StatementEdge G (Program.legacy G.prog) none parent child ∧ child.fuel = 5 ∧
      child.Refused G (Program.legacy G.prog) none r := by
  obtain ⟨child, edge, same⟩ := statement_do_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    (l := false) (.doWhile (l := false)
      (.assume (guard E) (.legacy .skip) : Stmt E [] false ⟨true,false⟩ [.bool] [.bool]) (.bool false))
    (.assume (guard E) (.legacy .skip) : Stmt E [] false ⟨true,false⟩ [.bool] [.bool])
    (.bool false) rfl (.cons (.bool false) .nil) (.nil, state) _ rfl
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

end Solidity.Source.AssumptionV2.Traversal.Tests

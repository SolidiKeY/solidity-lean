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
  exact ⟨statement_origin G (Program.legacy G.prog) none 5 F true [] [] 0 none
    (guarded E) _ _ _ rfl, rfl⟩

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

private def calleeReceipt {E} (G : Glob E) (F : Fr) (path : List Nat) (state : St E) : Refusal E :=
  ⟨[], point (FamilyExamples.calleeGlob G) none { F with checked := true } true 0 none path
    [FamilyExamples.calleeDecl] (.items (FamilyExamples.calleeGuard E) (.nil : Items E [] false .body [] [])),
    (.nil, state), (.nil, state)⟩

/-- A legacy expression enters the annotated callee; primitive extraction
retains its actual expression child and the entered frame's complete receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let call : RExpr E [] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let parent := Config.of 9 (.statement F true [] [] 0 none
      (.legacy (.expr call) : Stmt E [] false .body [] []) .nil) (.nil, state)
    let r := calleeReceipt G F [0,1,0,0] state
    ∃ child, StatementEdge source program none parent child ∧ child.fuel = 8 ∧ child.Refused source program none r := by
  obtain ⟨child, edge, same⟩ := statement_primitive_origin (FamilyExamples.calleeGlob G)
    (FamilyExamples.calleeProgram G) none 8 F true [] [] 0 none
    (.legacy (.expr (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) :
      Stmt E [] false .body [] [])
    (.expression _ (.expr _)) .nil (.nil, state) (calleeReceipt G F [0,1,0,0] state) (by rfl)
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- The converted child refuses inside its operand before a payable cast or
return-slot storage; neither later operation needs a success premise. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let call : RExpr E [] (.ret []) := .call FamilyExamples.calleeDecl (by rfl) .nil
    let parent := Config.of 11 (.statement F true [] [] 0 none
      (.legacy (.retTuple (.cons (.payable call) rfl .nil)) : Stmt E [.address true] false .body [] []) .nil) (.nil, state)
    let r := calleeReceipt G F [0,0,0,1,0,0] state
    ∃ child, StatementEdge source program none parent child ∧ child.fuel = 10 ∧ child.Refused source program none r := by
  obtain ⟨child, edge, same⟩ := statement_primitive_origin (FamilyExamples.calleeGlob G)
    (FamilyExamples.calleeProgram G) none 10 F true [] [] 0 none
    (.legacy (.retTuple (.cons (.payable
      (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) rfl .nil)) :
      Stmt E [.address true] false .body [] []) (.converted _ (.retTuple _)) .nil (.nil, state)
    (calleeReceipt G F [0,0,0,1,0,0] state) (by rfl)
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

private def resumeBody (E : Env) : RBody E := ⟨[], [.bool], false, [.bool], [.bool], .nil, []⟩
private def resumeCont (E : Env) : Continuation E :=
  ⟨resumeBody E, ⟨.assume (guard E) .nil, rfl⟩, [], .cons (.bool true) .nil, [5], [6], []⟩
private def resumeState {E} (state : St E) : St E :=
  { state with fnLocals := ⟨[.bool], .cons (.bool true) .nil⟩ }
private def resumeReceipt {E} (G : Glob E) (F : Fr) (state : St E) : Refusal E :=
  ⟨[.bool], point G none F true 0 none [5] []
    (.items (guard E) (.nil : Items E [.bool] false .body [.bool] [.bool])),
    (.cons (.bool false) .nil, resumeState state), (.cons (.bool false) .nil, resumeState state)⟩

/-- ViaIR resumes zeroed locals on the continuation's path and calls, distinct
from the parent's metadata. Refusal prevents writeback of the still-true frame. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := { G with pipeline := .viaIR }
    let program := Program.legacy source.prog
    let parent := Config.of 5 (.statement F true [99] [FamilyExamples.calleeDecl] 7 (some (resumeCont E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil) (.nil, resumeState state)
    let r := resumeReceipt source F state
    (∃ child, StatementEdge source program none parent child ∧ child.fuel = 4 ∧ child.Refused source program none r) ∧
    parent.run source program none = (.error (.refused r), (.nil, resumeState state)) := by
  refine ⟨?_, by rfl⟩
  obtain ⟨child, edge, same⟩ := statement_placeholder_origin (R := []) (M := true) (k := .body)
    { G with pipeline := .viaIR } (Program.legacy G.prog) none 4 F true [99] [FamilyExamples.calleeDecl] 7
    (some (resumeCont E)) rfl .nil (.nil, resumeState state) (resumeReceipt { G with pipeline := .viaIR } F state) (by rfl)
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

private def libraryStmt (E : Env) : Stmt E [] false .body [] [] :=
  .tryLibrary FamilyExamples.calleeDecl (by rfl) (by rfl) .nil .nil .nil

/-- The selected library child enters the actual callee with its cleared heap,
selector calldata and checked depth-one frame; extraction keeps that receipt. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let frame := { F with depth := 0 }
    let entered := { state with heap := Heap.empty }
    let callee := { frame with depth := 1, cd := G.selector (sigOf E.layout FamilyExamples.calleeDecl.name []) ++ [], checked := true }
    let parent := Config.of 6 (.statement frame true [] [] 0 none (libraryStmt E) .nil) (.nil,state)
    let r := calleeReceipt G callee [1,0,0,0] entered
    ∃ child, StatementEdge source program none parent child ∧ child.fuel = 5 ∧ child.Refused source program none r := by
  obtain ⟨child, edge, same⟩ := statement_library_origin (FamilyExamples.calleeGlob G)
    (FamilyExamples.calleeProgram G) none 5 { F with depth := 0 } true [] [] 0 none (libraryStmt E)
    FamilyExamples.calleeDecl (by rfl) (by rfl) .nil .nil .nil rfl .nil (.nil,state)
    (calleeReceipt G { F with depth := 1, cd := G.selector (sigOf E.layout FamilyExamples.calleeDecl.name []) ++ [], checked := true }
      [1,0,0,0] { state with heap := Heap.empty }) (by rfl)
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

/-- A try-call target enters the refusing callee before its address conversion
or argument evaluation. Extraction retains that exact target receipt and fuel. -/
example {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let target : RExpr E [] (.contract ⟨none,"Target"⟩) :=
      .convExplicit (.payable (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) (by rfl)
    let parent := Config.of 12 (.statement F true [] [] 0 none
      (.tryCall target FamilyExamples.calleeDecl (by rfl) .nil .nil false .nil : Stmt E [] false .body [] []) .nil) (.nil,state)
    let r := calleeReceipt G F [0,0,0,1,0,0] state
    ∃ child, StatementEdge source program none parent child ∧ child.fuel = 11 ∧ child.Refused source program none r := by
  obtain ⟨child, edge, same⟩ := statement_call_origin (FamilyExamples.calleeGlob G)
    (FamilyExamples.calleeProgram G) none 11 F true [] [] 0 none
    (.tryCall (.convExplicit (.payable
      (.call FamilyExamples.calleeDecl (by rfl) .nil : RExpr E [] (.ret []))) (τ := .contract ⟨none,"Target"⟩) (by rfl))
      FamilyExamples.calleeDecl (by rfl) .nil .nil false .nil : Stmt E [] false .body [] [])
    _ _ _ _ _ _ _ rfl .nil (.nil,state) (calleeReceipt G F [0,0,0,1,0,0] state) (by rfl)
  exact ⟨child, edge, Nat.add_right_cancel edge.fuel, same⟩

end Solidity.Source.AssumptionV2.Traversal.Tests

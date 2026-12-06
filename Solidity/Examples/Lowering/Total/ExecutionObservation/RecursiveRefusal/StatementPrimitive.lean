import Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.StatementPrimitive

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.StatementPrimitive
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal
open Solidity.Source.AssumptionV2.FamilyExamples

/-- `callee();` enters the decorated callee and records its actual false guard. -/
theorem primitive_refusal {E} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false .body [] [] := .nil
    let site : Point E [] := ⟨.items (calleeGuard E) next, [0, 1, 0, 0], [calleeDecl],
      calleeGlob G, { F with checked := true }, 0, none, none, true⟩
    (Config.of 9 (.statement F true [] [] 0 none
      (.legacy (.expr (.call calleeDecl rfl .nil)) : Stmt E [] false .body [] []) .nil)
      (.nil, state)).run (calleeGlob G) (calleeProgram G) none =
      (.error (.refused ⟨[], site, (.nil, state), (.nil, state)⟩), (.nil, state)) := by rfl

/-- The primitive export consumes the executed callee refusal at its child path. -/
theorem primitive_transport {E} (G : Glob E) (F : Fr) (state : St E) :
    let next : Items E [] false .body [] [] := .nil
    let site : Point E [] := ⟨.items (calleeGuard E) next, [0, 1, 0, 0], [calleeDecl],
      calleeGlob G, { F with checked := true }, 0, none, none, true⟩
    (Config.of 9 (.statement F true [] [] 0 none
      (.legacy (.expr (.call calleeDecl rfl .nil)) : Stmt E [] false .body [] []) .nil)
      (.nil, state)).Refused (calleeGlob G) (calleeProgram G) none
        ⟨[], site, (.nil, state), (.nil, state)⟩ := by
  dsimp only
  apply Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.primitiveExpression
    _ _ _ (.expr _) _
  rfl

private def body (E : Env) : RBody E := ⟨[], [.bool], false, [.bool], [.bool], .nil, []⟩
private def guard (E : Env) : Guard E [.bool] := ⟨"placeholder-body", .bool false⟩
private def continuation (E : Env) : Continuation E :=
  ⟨body E, ⟨.assume (guard E) .nil, rfl⟩, [], .cons (.bool true) .nil, [7], [8], [calleeDecl]⟩
private def returningDecl : Decl := ⟨.function, "returning", none, false,
  .function (.ident "returning") .nil (some .internal) none .nil false none
    (.cons (.param (.elem .bool) none none) .nil) (.some (.block .nil))⟩
private def returningGlob {E} (G : Glob E) : Glob E :=
  { G with prog := { G.prog with body := fun _ => some (body E) } }
private def returningProgram {E} (G : Glob E) : Program (returningGlob G).prog where
  body _ b found := by
    have same : body E = b := Option.some.inj found
    subst b
    exact ⟨.assume (guard E) .nil, rfl⟩
  ctor := (Program.legacy (returningGlob G).prog).ctor

/-- `return (returning());` refuses during converted-argument evaluation,
before return storage; the exported transport consumes this actual child. -/
theorem converted_refusal {E} (G : Glob E) (F : Fr) (state : St E) :
    let source := returningGlob G
    let program := returningProgram G
    let args : RConvArgs E [] [.bool] := .cons (.call returningDecl rfl .nil) rfl .nil
    let locals : Locals E.layout [.bool] := .cons (.bool false) .nil
    let site : Point E [.bool] := ⟨.items (guard E) (.nil : Items E [.bool] false .body [.bool] [.bool]),
      [0, 0, 1, 0, 0], [returningDecl], source, { F with checked := true }, 0, none, none, true⟩
    let receipt : Refusal E := ⟨[.bool], site, (locals, state), (locals, state)⟩
    (Config.of 9 (.converted F true [0] [] args) (.nil, state)).Refused source program none receipt ∧
    (Config.of 10 (.statement F true [] [] 0 none
      (.legacy (.retTuple args) : Stmt E [.bool] false .body [] []) .nil)
      (.nil, state)).Refused source program none receipt := by
  dsimp only
  refine ⟨rfl, ?_⟩
  apply Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.primitiveConverted
    _ _ _ (.retTuple _) _
  rfl

private def entered {E} (state : St E) : St E :=
  { state with fnLocals := ⟨[.bool], .cons (.bool true) .nil⟩ }
private def selected {E} (G : Glob E) (pipeline : Solidity.Roadmap.Pipeline) : Glob E :=
  { G with pipeline := pipeline }
private def receipt {E} (G : Glob E) (F : Fr) (state : St E)
    (pipeline : Solidity.Roadmap.Pipeline) (value : Bool) : Refusal E :=
  ⟨[.bool], ⟨.items (guard E) (.nil : Items E [.bool] false .body [.bool] [.bool]),
    [7], [calleeDecl], selected G pipeline, F, 0, none, none, true⟩,
    (.cons (.bool value) .nil, entered state), (.cons (.bool value) .nil, entered state)⟩

/-- `_` on legacy retains the true function local read from the world frame. -/
theorem placeholder_legacy_refusal {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 6 (.statement F true [99] [] 0 (some (continuation E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, entered state)).run (selected G .legacy) (Program.legacy G.prog) none =
      (.error (.refused (receipt G F state .legacy true)), (.nil, entered state)) := by rfl

/-- `_` on viaIR zeroes a true return local before reaching the same retained body. -/
theorem placeholder_viaIR_refusal {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 6 (.statement F true [99] [] 0 (some (continuation E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, entered state)).run (selected G .viaIR) (Program.legacy G.prog) none =
      (.error (.refused (receipt G F state .viaIR false)), (.nil, entered state)) := by rfl

/-- The legacy transport consumes an executed modifier refusal with its real prefix. -/
theorem placeholder_legacy_transport {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 6 (.statement F true [99] [] 0 (some (continuation E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, entered state)).Refused (selected G .legacy) (Program.legacy G.prog) none
        (receipt G F state .legacy true) := by
  apply Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.placeholderLegacy
    (current := .cons (.bool true) .nil)
    _ _ _ rfl rfl rfl _
  rfl

/-- The viaIR transport consumes an executed modifier refusal with its real prefix. -/
theorem placeholder_viaIR_transport {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 6 (.statement F true [99] [] 0 (some (continuation E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, entered state)).Refused (selected G .viaIR) (Program.legacy G.prog) none
        (receipt G F state .viaIR false) := by
  apply Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.placeholderViaIR
    (current := .cons (.bool true) .nil) (initialized := .cons (.bool false) .nil)
    _ _ _ rfl rfl rfl rfl _
  rfl

/-- An absent placeholder continuation is an ordinary stuck result, not a receipt. -/
theorem placeholder_failure {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 6 (.statement F true [] [] 0 none
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, state)).run G (Program.legacy G.prog) none =
      (.error (.source (.stuck "placeholder outside a modifier")), (.nil, state)) := by rfl

/-- The same annotated placeholder exhausts at zero fuel without recording a refusal. -/
theorem placeholder_exhaustion {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 0 (.statement F true [99] [] 0 (some (continuation E))
      (.legacy (.placeholder rfl) : Stmt E [] true .body [] []) .nil)
      (.nil, entered state)).run G (Program.legacy G.prog) none =
      (.error (.source .timeout), (.nil, entered state)) := by rfl

/-- A primitive literal terminates normally; it does not manufacture a receipt. -/
theorem primitive_success {E} (G : Glob E) (F : Fr) (state : St E) :
    (Config.of 2 (.statement F true [] [] 0 none
      (.legacy (.expr (.bool true)) : Stmt E [] false .body [] []) .nil)
      (.nil, state)).run G (Program.legacy G.prog) none =
      (.ok (.normal .nil), (.nil, state)) := by rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.StatementPrimitive

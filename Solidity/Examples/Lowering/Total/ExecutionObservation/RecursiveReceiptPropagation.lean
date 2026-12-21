import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- Condition mutation selects the refusing body; its post is not run. -/
theorem mutated_loop_body_propagates {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let child := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : Solidity.Source.AssumptionV2.State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    parent.Refused G (Program.legacy G.prog) none receipt ∧
      child.Refused G (Program.legacy G.prog) none receipt := by
  dsimp only
  constructor
  · apply loop_refusal_propagates (.body 8 F true [] [] 0 none _ _ _ _ _ _ _
      (.present _ _ _ _ _ true rfl rfl))
    rfl
  · rfl

/-- The same loop at fuel one enters its condition but times out before
mutating locals or visiting the refusing body; its whole outer state is unchanged. -/
theorem mutated_loop_condition_timeout {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    (Config.of 1 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil))
      (.nil, state)).run G (Program.legacy G.prog) none =
        (.error (.source .timeout), (.nil, state)) := rfl

/-- The selected decorated body refuses through the checked internal frame;
 the same invocation at zero horizon has an ordinary finite timeout. -/
theorem entered_internal_body_propagates {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let declaration := source.dispatchFn F.contract FamilyExamples.calleeDecl
    let frame := { F with checked := true }
    let body := FamilyExamples.calleeBody E
    let decorated := program.body declaration body rfl
    let call : Invocation E [] (RVal E.layout (.ret [])) :=
      .internal F true [1] [] FamilyExamples.calleeDecl (.nil : Vals E.layout []) []
    let child := Config.of 6 (.modifiers frame true body decorated body.mods .nil [1, 0, 0]
      [1, 0, 1] [declaration]) (.nil, state)
    let receipt : Refusal E := ⟨[], ⟨.items (R := []) (M := false) (k := .body) (FamilyExamples.calleeGuard E) .nil, [1, 0, 0],
      [declaration], source, frame, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩
    (Config.of 7 call (.nil, state)).Refused source program none receipt ∧
      child.Refused source program none receipt ∧
      ((call.run source program none 0).run (.nil, state)).1 = .error (.source .timeout) := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  apply internal_refusal_propagates (.body 6 F true [1] [] FamilyExamples.calleeDecl
    (.nil : Vals E.layout []) [] _ _ _ .nil rfl rfl rfl)
  rfl

/-- Successful argument conversion selects the entered internal call. Its
refusal escapes through the expression; fuel one times out before entering it. -/
theorem entered_call_expression_propagates {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let declaration := source.dispatchFn F.contract FamilyExamples.calleeDecl
    let invocation : Invocation E [] (RVal E.layout (.ret [])) :=
      .expression F true [] [] (.call FamilyExamples.calleeDecl rfl .nil)
    let receipt : Refusal E := ⟨[], ⟨.items (R := []) (M := false) (k := .body)
      (FamilyExamples.calleeGuard E) .nil, [1, 0, 0], [declaration], source,
      { F with checked := true }, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩
    (Config.of 8 invocation (.nil, state)).Refused source program none receipt ∧
      (Config.of 1 invocation (.nil, state)).run source program none =
        (.error (.source .timeout), (.nil, state)) := by
  dsimp only
  constructor
  · apply ExpressionRefusal.propagates (.callCallee 7 F true [] [] FamilyExamples.calleeDecl
      rfl .nil (.nil, state) (.nil, state) .nil (.inl rfl) rfl)
    exact (entered_internal_body_propagates G F state).1
  · rfl

open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

/-- The mutated loop has an actual edge-only path to its creating statement:
no parent or child refusal is supplied to construct the path and leaf. -/
theorem selected_loop_creation_path {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let child := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : Solidity.Source.AssumptionV2.State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    SelectedPath G (Program.legacy G.prog) none parent child ∧
      Leaf G (Program.legacy G.prog) none child receipt := by
  dsimp only
  refine ⟨SelectedPath.single (.loop (.body 8 F true [] [] 0 none _ _ _ _ _ _ _
    (.present _ _ _ _ _ true rfl rfl))), ?_⟩
  exact .statement 7 F true [1] [] 0 none _ _ _ _ _ rfl

/-- Actual internal entry and modifier-body edges compose to the creating
items site in the dispatched checked frame, without a refusal hypothesis. -/
theorem selected_internal_creation_path {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let declaration := source.dispatchFn F.contract FamilyExamples.calleeDecl
    let frame := { F with checked := true }
    let body := FamilyExamples.calleeBody E
    let decorated := program.body declaration body rfl
    let call : Invocation E [] (RVal E.layout (.ret [])) :=
      .internal F true [1] [] FamilyExamples.calleeDecl (.nil : Vals E.layout []) []
    let terminal := Config.of 5 (.items frame true [1, 0, 0] [declaration] 0 none
      decorated.items .nil) (.nil, state)
    let receipt : Refusal E := ⟨[], ⟨.items (R := []) (M := false) (k := .body) (FamilyExamples.calleeGuard E) .nil,
      [1, 0, 0], [declaration], source, frame, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩
    SelectedPath source program none (Config.of 7 call (.nil, state)) terminal ∧
      Leaf source program none terminal receipt := by
  dsimp only
  constructor
  · exact SelectedPath.trans
      (SelectedPath.single (.internal (.body 6 F true [1] [] FamilyExamples.calleeDecl
        (.nil : Vals E.layout []) [] _ _ _ .nil rfl rfl rfl)))
      (SelectedPath.single (.modifiers (.body 5 { F with checked := true } true
        (FamilyExamples.calleeBody E)
        ((FamilyExamples.calleeProgram G).body
          ((FamilyExamples.calleeGlob G).dispatchFn F.contract FamilyExamples.calleeDecl)
          (FamilyExamples.calleeBody E) rfl)
        .nil [1, 0, 0] [1, 0, 1]
        [(FamilyExamples.calleeGlob G).dispatchFn F.contract FamilyExamples.calleeDecl] (.nil, state))))
  · exact .items 4 _ true [1, 0, 0] [_] 0 none _ _ .nil _ _ rfl

/-- The selected mutated-loop leaf alone now derives the parent's refusal
through concrete aggregate transport, without a child-refusal hypothesis. -/
theorem loop_leaf_derives_root_refusal {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Solidity.Source.AssumptionV2.Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let child := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : Solidity.Source.AssumptionV2.State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    parent.Refused G (Program.legacy G.prog) none receipt := by
  have evidence := selected_loop_creation_path G F state
  exact evidence.1.refused evidence.2

/-- The entered-call path and its creating items leaf derive the root's
identical receipt through both actual edges, without any assumed refusal. -/
theorem internal_leaf_derives_root_refusal {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let source := FamilyExamples.calleeGlob G
    let program := FamilyExamples.calleeProgram G
    let declaration := source.dispatchFn F.contract FamilyExamples.calleeDecl
    let frame := { F with checked := true }
    let body := FamilyExamples.calleeBody E
    let decorated := program.body declaration body rfl
    let call : Invocation E [] (RVal E.layout (.ret [])) :=
      .internal F true [1] [] FamilyExamples.calleeDecl (.nil : Vals E.layout []) []
    let terminal := Config.of 5 (.items frame true [1, 0, 0] [declaration] 0 none
      decorated.items .nil) (.nil, state)
    let receipt : Refusal E := ⟨[], ⟨.items (R := []) (M := false) (k := .body) (FamilyExamples.calleeGuard E) .nil,
      [1, 0, 0], [declaration], source, frame, 0, none, none, true⟩, (.nil, state), (.nil, state)⟩
    (Config.of 7 call (.nil, state)).Refused source program none receipt := by
  have evidence := selected_internal_creation_path G F state
  exact evidence.1.refused evidence.2

#print axioms aggregate_transport
#print axioms SelectedPath.refused
#print axioms recursive_observed_refusal_iff_indexed_leaf
#print axioms indexed_leaf_descend
#print axioms selected_leaf_refusal_first
#print axioms loop_leaf_derives_root_refusal
#print axioms internal_leaf_derives_root_refusal

#print axioms SelectedPath.toIndexed
#print axioms SelectedPath.ofIndexed
#print axioms SelectedPath.indexed_length_eq
#print axioms SelectedPath.refused_of_transport
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure in
#print axioms indexed_of_refusal_path
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure in
#print axioms refusal_path_of_indexed
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure in
#print axioms refusal_path_iff_indexed
open Solidity.Correctness.Lowering.Total.ExecutionObservation.RecursiveRefusal.EdgeClosure in
#print axioms observed_refusal_iff_indexed_leaf

#print axioms SelectedPath.refl
#print axioms SelectedPath.single
#print axioms SelectedPath.trans
#print axioms SelectedPath.fuel
#print axioms SelectedPath.leaf_fuel
#print axioms selected_loop_creation_path
#print axioms selected_internal_creation_path

#print axioms loop_refusal_propagates
#print axioms internal_refusal_propagates
#print axioms mutated_loop_body_propagates
#print axioms mutated_loop_condition_timeout
#print axioms entered_internal_body_propagates
#print axioms ExpressionRefusal.propagates
#print axioms dispatch_refusal_propagates
#print axioms entered_call_expression_propagates

#print axioms pair_refusal_propagates
#print axioms args_refusal_propagates
#print axioms reversed_refusal_propagates
#print axioms converted_refusal_propagates
#print axioms builtin_refusal_propagates
#print axioms location_refusal_propagates
#print axioms payment_refusal_propagates
#print axioms entry_refusal_propagates
#print axioms modifier_refusal_propagates
#print axioms library_refusal_propagates
#print axioms address_refusal_propagates
#print axioms items_refusal_propagates

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveReceiptPropagation

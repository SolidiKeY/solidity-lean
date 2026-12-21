import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Items
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- `x = false; assume(x);` refuses at the post-assignment locals. -/
theorem sequence_refuses {E} (G : Glob E) (F : Fr) (state : St E) :
    let first : Solidity.Source.AssumptionV2.Stmt E [] false .body [.bool] [.bool] := .legacy (.expr (.assign (.local .here) (.bool false)))
    let guard : Guard E [.bool] := ⟨"after-assignment", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    (Config.of 9 (.items F true [] [] 0 none (.stmt first rest) (.cons (.bool true) .nil)) (.nil, state)).Refused
      G (Program.legacy G.prog) none
      ⟨[.bool], point G none F true 0 none [1] [] (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
        (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩ :=
  items_refusal_propagates (Traversal.Examples.mutation_then_leaf G F state).1
    (Traversal.Examples.mutation_then_leaf G F state).2.refused

/-- `unchecked { x = false; } assume(x);` restores the frame before refusing. -/
theorem unchecked_refuses {E} (G : Glob E) (F : Fr) (state : St E) :
    let inner : Items E [] false ⟨false, true⟩ [.bool] [.bool] :=
      .stmt (.legacy (.expr (.assign (.local .here) (.bool false)))) .nil
    let guard : Guard E [.bool] := ⟨"after-unchecked", .local .here⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume guard .nil
    (Config.of 9 (.items F true [] [] 0 none (.unchecked inner rest) (.cons (.bool true) .nil)) (.nil, state)).Refused
      G (Program.legacy G.prog) none
      ⟨[.bool], point G none F true 0 none [1] [] (.items guard (.nil : Items E [] false .body [.bool] [.bool])),
        (.cons (.bool false) .nil, state), (.cons (.bool false) .nil, state)⟩ :=
  items_refusal_propagates (Traversal.Examples.unchecked_rest G F state) rfl

/-- `assume(x = true); assume(false);` retains the guard's changed locals. -/
theorem guard_refuses {E} (G : Glob E) (F : Fr) (state : St E) :
    let guard : Guard E [.bool] := ⟨"true-assignment", .assign (.local .here) (.bool true)⟩
    let nextGuard : Guard E [.bool] := ⟨"next", .bool false⟩
    let rest : Items E [] false .body [.bool] [.bool] := .assume nextGuard .nil
    (Config.of 9 (.items F true [] [] 0 none (.assume guard rest) (.cons (.bool false) .nil)) (.nil, state)).Refused
      G (Program.legacy G.prog) none
      ⟨[.bool], point G none F true 0 none [1] [] (.items nextGuard (.nil : Items E [] false .body [.bool] [.bool])),
        (.cons (.bool true) .nil, state), (.cons (.bool true) .nil, state)⟩ :=
  items_refusal_propagates (Traversal.Examples.true_mutation_next G F state) rfl

/-- The same assignment sequence exhausts at fuel one before changing any state. -/
theorem sequence_exhausts {E} (G : Glob E) (F : Fr) (state : St E) :
    let first : Solidity.Source.AssumptionV2.Stmt E [] false .body [.bool] [.bool] := .legacy (.expr (.assign (.local .here) (.bool false)))
    let rest : Items E [] false .body [.bool] [.bool] := .assume ⟨"after-assignment", .local .here⟩ .nil
    (Config.of 1 (.items F true [] [] 0 none (.stmt first rest) (.cons (.bool true) .nil)) (.nil, state)).run
      G (Program.legacy G.prog) none = (.error (.source .timeout), (.nil, state)) := rfl

end Solidity.Examples.Lowering.Total.ExecutionObservation.RecursiveRefusal.Items

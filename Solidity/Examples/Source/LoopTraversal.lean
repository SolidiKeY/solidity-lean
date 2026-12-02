import Solidity.Source.AssumptionV2.LoopTraversal

/-! Native consumption of the local Source loop extraction on the actual
condition-mutation refusal, retaining the selected body and its receipt. -/
namespace Solidity.Examples.Source.LoopTraversal
open Solidity Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- A for-condition assigns true before its body refuses; the post assignment
back to false is not visited. Extract the actual refusal child, retain its edge
and receipt, and derive its predecessor fuel while checking the true snapshot. -/
theorem mutation_refusal_extraction {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let selected := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    LoopEdge G (Program.legacy G.prog) none parent selected ∧
      selected.Refused G (Program.legacy G.prog) none receipt ∧
      receipt.before = snapshot ∧ receipt.after = snapshot ∧
      ∃ child, LoopEdge G (Program.legacy G.prog) none parent child ∧
        child.Refused G (Program.legacy G.prog) none receipt ∧ child.fuel = 8 := by
  dsimp only
  rcases LoopExamples.condition_mutation_selects_body G F state with ⟨selectedEdge, parentRefused, selectedRefused⟩
  rcases loop_origin G (Program.legacy G.prog) none 8 F true [] [] 0 none _ _ _ _ _ _ parentRefused with
    ⟨child, edge, refused⟩
  refine ⟨selectedEdge, selectedRefused, rfl, rfl, child, edge, refused, ?_⟩
  have predecessor := LoopEdge.fuel edge
  change child.fuel + 1 = 9 at predecessor
  omega

end Solidity.Examples.Source.LoopTraversal

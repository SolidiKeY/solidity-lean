import Solidity.Source.AssumptionV2.TraceClosure
import Solidity.Source.AssumptionV2.LoopTraversal

namespace Solidity.Examples.Source.TraceClosure
open Solidity.Source Solidity.Source.AssumptionV2 Solidity.Source.AssumptionV2.Traversal

/-- A real condition assignment changes false to true before the body assumes
false. The one-edge trace ends at that body, retaining its mutated locals. -/
theorem mutation_trace {E : Env} (G : Glob E) (F : Fr) (state : St E) :
    let cond : ROptBool E [.bool] := .some (.assign (.local .here) (.bool true))
    let post : ROptExpr E [.bool] := .some (.assign (.local .here) (.bool false))
    let guard : Guard E [.bool] := ⟨"selected-loop-body", .bool false⟩
    let next : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .legacy (.expr (.bool true))
    let body : Stmt E [] false ⟨true, false⟩ [.bool] [.bool] := .assume guard next
    let parent := Config.of 9 (.loop F true [] [] 0 none cond post body (.cons (.bool false) .nil)) (.nil, state)
    let child := Config.of 8 (.statement F true [1] [] 0 none body (.cons (.bool true) .nil)) (.nil, state)
    let snapshot : State E [.bool] := (.cons (.bool true) .nil, state)
    let receipt : Refusal E := ⟨[.bool], point G none F true 0 none [1] [] (.statement guard next), snapshot, snapshot⟩
    Trace G (Program.legacy G.prog) none (LoopEdge G (Program.legacy G.prog) none)
      receipt parent child 1 ∧
    child.run G (Program.legacy G.prog) none =
      (.error (.refused receipt), (.nil, state)) := by
  dsimp
  obtain ⟨edge, parentRefused, childRefused⟩ := LoopExamples.condition_mutation_selects_body G F state
  have leaf := Leaf.statement (G := G) (program := Program.legacy G.prog) (plan := none)
    7 F true [1] [] 0 none
    (⟨"selected-loop-body", .bool false⟩ : Guard E [.bool])
    (.legacy (.expr (.bool true)) : Stmt E [] false ⟨true, false⟩ [.bool] [.bool])
    (.cons (.bool true) .nil) (.nil, state) (.cons (.bool true) .nil, state) rfl
  exact ⟨.step parentRefused childRefused edge edge.fuel (.leaf leaf), leaf.run_eq⟩

/-- Control: even an unrestricted edge relation cannot skip fuel. -/
theorem no_skipped_fuel {E : Env} {G : Glob E} {program : Program G.prog}
    {plan : FailureExecution.RuntimePlan} {receipt : Refusal E} {root terminal : Config E}
    (sameFuel : root.fuel = terminal.fuel) :
    ¬ Trace G program plan (fun _ _ => True) receipt root terminal 1 := by
  intro trace
  have := trace.fuel_count
  omega

end Solidity.Examples.Source.TraceClosure

import Solidity.Tools.SmtRefute.Leaf

/-!
# Pins for the SMT refuter's leaf reader, without a solver

`Tools/SmtRefute/Leaf.lean` replays the direct checker's walk and prints each
pending leaf as an SMT-LIB query. On `tests/automation/ClosedSpecs.ast.json`,
`falseMaximum` (which returns `x + y`, so its `result ≥ x` assertion wraps)
leaves an arithmetic leaf whose query opens the parameters as model constants.
-/

namespace Solidity.Examples.Tactics.SmtRefute.Leaf

open Lean Solidity Solidity.Tools Solidity.Tools.SmtRefute

/-- The captured direct-check goals of `fn` in `ClosedSpecs`. -/
def closedSpecsGoals (fn : String) : IO (List DirectRuntime.RequestGoalCapture) := do
  let .ok j := Json.parse (← IO.FS.readFile "tests/automation/ClosedSpecs.ast.json")
    | throw (IO.userError "fixture")
  let .ok nodes := (j.getObjValD "ast").getObjValAs? (Array Json) "nodes" | throw (IO.userError "nodes")
  let some contract := nodes.find? fun n => (n.getObjValAs? String "nodeType").toOption == some "ContractDefinition"
    | throw (IO.userError "contract")
  let .ok (_, goals) := DirectRuntime.checkWithGoals (Json.mkObj [("contract", contract), ("function", toJson fn)])
    | throw (IO.userError "check")
  return goals.toList

/-- Each pending leaf of each goal: `modal`, `none`, or the query's constants
and whether it ends at the negated goal. -/
def kinds (goals : List DirectRuntime.RequestGoalCapture) : List (List String) :=
  goals.map fun g => ((pendingLeaves g.formula).getD []).map fun l =>
    match leafKind l with
    | .modal => "modal" | .noReduction => "none"
    | .smt q _ => s!"{q.consts.map (·.2.2)} {(q.text.splitOn "(assert (not").length == 2}"

/-- info: [["[x_uint_0, x_uint_1, x_uint_3, x_uint_4, x_bool_6] true"]] -/
#guard_msgs in
#eval return kinds (← closedSpecsGoals "falseMaximum")

end Solidity.Examples.Tactics.SmtRefute.Leaf

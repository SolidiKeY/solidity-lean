import Solidity.Tools.SmtRefute.Replay

/-!
# Pins for the optional SMT refuter, without a solver

`Tools/SmtRefute/` sends the direct check's pending leaves to z3 and reports
`refuted` only when the interpreter replays the model and the obligation
evaluates to `ff`. These pins need no solver: the answer reader, and the
replay itself on `tests/automation/ClosedSpecs.ast.json` (`falseMaximum`
refuted by the model `x = 2²⁵⁶ - 1, y = 0`; `maximum`, which is correct, never
refuted, whatever assignment it is given). With z3,
`scripts/smt-refute/check.mjs` pins the TestSuite corpus: every mutant
refuted, no function refuted.
-/

open Lean Solidity Solidity.Tools Solidity.Tools.SmtRefute

/-! ## Reading the solver -/

#guard getValues "((x_uint_0 4) ((ow_uint (proot \"age\")) (- 3)) (x_bool_2 true))" == some [4, -3, 1]
#guard getValues "((x_uint_0 4)" == none
#guard getValues "((x_uint_0 (/ 1 2)))" == none
#guard (SExp.parse "(a \"b c\" (d))") == some (.list [.atom "a", .atom "\"b c\"", .list [.atom "d"]])

/-! ## Replay decides, not the solver -/

/-- The captured direct-check goals of `fn` in `ClosedSpecs`. -/
def closedSpecsGoals (fn : String) : IO (List DirectRuntime.RequestGoalCapture) := do
  let .ok j := Json.parse (← IO.FS.readFile "tests/automation/ClosedSpecs.ast.json")
    | throw (IO.userError "fixture")
  let .ok ast := j.getObjVal? "ast" | throw (IO.userError "ast")
  let .ok nodes := ast.getObjValAs? (Array Json) "nodes" | throw (IO.userError "nodes")
  let some contract := nodes.find? fun n => (n.getObjValAs? String "nodeType").toOption == some "ContractDefinition"
    | throw (IO.userError "contract")
  let request := Json.mkObj [("contract", contract), ("function", toJson fn)]
  let .ok (_, goals) := DirectRuntime.checkWithGoals request | throw (IO.userError "check")
  return goals.toList

/-- The replay of each goal at the arguments `args`: `ff`, `tt` or `unknown`. -/
def replayAt (goals : List DirectRuntime.RequestGoalCapture) (args : List (String × Int)) : List String :=
  goals.map fun g =>
    let a : Assignment := { args := args.filterMap fun (x, n) => (callValue .uint n).map (.user x, ·),
                            roots := [], envs := [], ints := args.map (·.2) }
    match a.replay g.formula with
    | .ff => "ff" | .tt => "tt" | .unknown => "unknown"

/-- info: ["ff"] -/
#guard_msgs in
#eval return replayAt (← closedSpecsGoals "falseMaximum") [("x", 2 ^ 256 - 1), ("y", 0)]

/-- A correct function is never refuted by replay: every pair of boundary values. -/
def boundary : List Int := [0, 1, 2, 2 ^ 255, 2 ^ 256 - 2, 2 ^ 256 - 1]

/-- info: (["tt"], true) -/
#guard_msgs in
#eval do
  let goals ← closedSpecsGoals "maximum"
  return (replayAt goals [("x", 2 ^ 256 - 1), ("y", 0)],
    boundary.all fun x => boundary.all fun y => !(replayAt goals [("x", x), ("y", y)]).contains "ff")

import Solidity.Tools.SmtRefute.Run

/-!
# Pins for the optional SMT refuter, without a solver

`Tools/SmtRefute/` sends the direct check's pending leaves to z3 and reports
`refuted` only when the interpreter replays the model and the obligation
evaluates to `ff`. These pins need no solver: the answer reader, and the
replay itself on `tests/automation/ClosedSpecs.ast.json` (`falseMaximum`
refuted by the model `x = 2²⁵⁶ - 1, y = 0`; `maximum`, which is correct, not
refuted at any pair of boundary values). With z3,
`scripts/smt-refute/check.mjs` pins the TestSuite corpus: every mutant
refuted (but the five it lists, with why), no function refuted.
-/

namespace Solidity.Examples.Tactics.SmtRefute.Replay

open Lean Solidity Solidity.Tools Solidity.Tools.SmtRefute

/-! ## Reading the solver -/

#guard getValues "((x_uint_0 4) ((ow_uint (proot \"age\")) (- 3)) (x_bool_2 true))" == some [4, -3, 1]
#guard getValues "((x_uint_0 4)" == none
#guard getValues "((x_uint_0 (/ 1 2)))" == none
#guard (SExp.parse "(a \"b c\" (d))") == some (.list [.atom "a", .atom "\"b c\"", .list [.atom "d"]])

/-! ## Replay decides, not the solver -/

/-- What replay reports is a refutation of the obligation itself: the
interpreter's `ff` (`Fml.not_valid_of_eval3Peel`), not the solver's `sat`. -/
example {C : Contract} (a : Assignment) {φ : Fml C []} (h : a.replay φ = .ff) : ¬ Fml.Valid φ :=
  a.not_valid_of_replay h

/-- The direct-check request for `fn` in `ClosedSpecs`. -/
def closedSpecs (fn : String) : IO Json := do
  let .ok j := Json.parse (← IO.FS.readFile "tests/automation/ClosedSpecs.ast.json")
    | throw (IO.userError "fixture")
  let .ok ast := j.getObjVal? "ast" | throw (IO.userError "ast")
  let .ok nodes := ast.getObjValAs? (Array Json) "nodes" | throw (IO.userError "nodes")
  let some contract := nodes.find? fun n => (n.getObjValAs? String "nodeType").toOption == some "ContractDefinition"
    | throw (IO.userError "contract")
  return Json.mkObj [("contract", contract), ("function", toJson fn)]

/-- The captured direct-check goals of `fn` in `ClosedSpecs`. -/
def closedSpecsGoals (fn : String) : IO (List DirectRuntime.RequestGoalCapture) := do
  let .ok (_, goals) := DirectRuntime.checkWithGoals (← closedSpecs fn) | throw (IO.userError "check")
  return goals.toList

/-- The replay of each goal at the arguments `args`: `ff`, `tt` or `unknown`. -/
def replayAt (goals : List DirectRuntime.RequestGoalCapture) (args : List (String × Int)) : List String :=
  goals.map fun g =>
    let a : Assignment := { args := args.filterMap fun (x, n) => (Tools.SmtRefute.callValue .uint n).map (.user x, ·),
                            storage := [], envs := [], ints := args.map (·.2) }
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

/-! ## Without a solver, the direct check's rows unchanged -/

/-- info: true -/
#guard_msgs in
#eval do
  let request ← closedSpecs "falseMaximum"
  return (← refute none request).toOption == (DirectRuntime.check request).toOption

end Solidity.Examples.Tactics.SmtRefute.Replay

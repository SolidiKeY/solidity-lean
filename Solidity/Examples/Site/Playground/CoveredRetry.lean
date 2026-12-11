import Solidity.Site.Playground.CoveredRetry
import Solidity.Examples.Site.PlaygroundDraft

/-! # Checks for coverage and retry anchoring of the playground runtime

The theorems of `Solidity.Site.Playground.CoveredRetry` applied to two actual
runs: the shipped `Identity` example (`site/examples.json`, the only picker
entry) and the looping `QuantifiedDiamond.count`, whose first evaluation is
`pending` and whose shown row comes from the annotation-free retry. The requests
are the solc-shaped ASTs of `Solidity.Examples.Site.PlaygroundDraft`. The kernel
cannot evaluate the runtime (its decoder is `partial`), so each run is also
evaluated and its executable mirror of the property printed. -/

namespace Solidity.Examples.Site.Playground.CoveredRetry

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Site.Playground.CoveredRetryProof
open Solidity.Examples.Site.PlaygroundDraft (identityRequest countRequest)

/-- Executable mirror of `Answers`. -/
def answersB (g : RequestGoalCapture) (row : Json) : Bool :=
  some g.functionName == (row.getObjValAs? String "function").toOption &&
  some g.sourceId == (row.getObjValAs? Int "sourceId").toOption &&
  (g.result.map shownOf) == some (shownOf row)

/-- Executable mirror of `Covered`, and the number of decided rows it covers. -/
def coveredB (rows : Json) (goals : Array RequestGoalCapture) : Bool × Nat :=
  ((rowsOf rows).all fun row => shownOf row == .unknown || goals.any (answersB · row),
   ((rowsOf rows).filter fun row => shownOf row != .unknown).length)

/-- Executable mirror of retry anchoring (`Origin` and the request/declaration
part of `RetryShape`), and the number of retry captures. -/
def anchoredB (goals : Array RequestGoalCapture) : Bool × Nat :=
  (goals.all fun g => !g.retry || goals.any fun g0 => !g0.retry &&
      g0.functionName == g.functionName && g0.sourceId == g.sourceId &&
      g.priorResult == g0.result && g.request == g0.request && g.member == g0.member &&
      g.specified == g0.specified && g.box == g0.box,
   (goals.filter (·.retry)).size)

def report (request : Except String Json) : Except String String := do
  let (rows, goals) ← checkWithGoals (← request)
  return s!"covered={coveredB rows goals} anchored={anchoredB goals}"

/-! ## The shipped example: `Identity` -/

/-- info: Except.ok "covered=(true, 1) anchored=(true, 0)" -/
#guard_msgs in
#eval report identityRequest

example {rows : Json} {goals : Array RequestGoalCapture} {request : Json}
    (_ : identityRequest = .ok request) (h : checkWithGoals request = .ok (rows, goals)) :
    Covered rows goals :=
  checkWithGoals_covered request rows goals h

/-! ## The looping example: `QuantifiedDiamond.count` -/

/-- info: Except.ok "covered=(true, 1) anchored=(true, 1)" -/
#guard_msgs in
#eval report countRequest

example {rows : Json} {goals : Array RequestGoalCapture} {request : Json}
    (_ : countRequest = .ok request) (h : checkWithGoals request = .ok (rows, goals)) :
    Covered rows goals ∧
      ∀ g ∈ goals.toList, g.retry = true → ∃ g0 ∈ goals.toList, Origin g g0 ∧ RetryShape g g0 :=
  ⟨checkWithGoals_covered request rows goals h, checkWithGoals_retryAnchored request rows goals h⟩

/-- The remaining reduction: with `Sound` and agreement of the annotated and
unrolled obligations, the run is retry-sound. -/
example {rows : Json} {goals : Array RequestGoalCapture} {request : Json}
    (_ : countRequest = .ok request) (h : checkWithGoals request = .ok (rows, goals))
    (hs : Sound goals)
    (hagree : ∀ g ∈ goals.toList, ∀ g0 ∈ goals.toList, g.retry = true → Origin g g0 →
      RetryShape g g0 → (Holds g.formula ↔ Holds g0.formula)) : RetrySound goals :=
  checkWithGoals_retrySound_of request rows goals h hs hagree

/-! ## Controls -/

/-- A decided row without its capture is not covered: coverage is not vacuous. -/
example : ¬ Covered (Json.arr #[Solidity.Examples.Site.PlaygroundDraft.provedRow]) #[] :=
  Solidity.Examples.Site.PlaygroundDraft.uncovered_refused

-- The mirror rejects the same uncovered run.
#guard (coveredB (Json.arr #[Solidity.Examples.Site.PlaygroundDraft.provedRow]) #[]).1 == false

/-! ## Axioms -/

/--
info: 'Solidity.Site.Playground.CoveredRetryProof.checkWithGoals_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkWithGoals_covered

/--
info: 'Solidity.Site.Playground.CoveredRetryProof.checkWithGoals_retryAnchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkWithGoals_retryAnchored

/--
info: 'Solidity.Site.Playground.CoveredRetryProof.checkWithGoals_retrySound_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkWithGoals_retrySound_of

end Solidity.Examples.Site.Playground.CoveredRetry

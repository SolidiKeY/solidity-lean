import Solidity.Site.Playground.RetryAgree
import Solidity.Examples.Site.PlaygroundDraft

/-! # Checks for the retry obligations of the playground runtime

Controls for `Solidity.Site.Playground.RetryAgree`: `unrollLoops` and `hasAnnotatedLoop`
on a nested sample, the looping `QuantifiedDiamond.count` run (its retry's body is
`unrollLoops` of its first evaluation's), and pins of the two `partial def`s
that keep `ObligationsAgree` open. Requests are from
`Examples/Site/PlaygroundDraft.lean`; the kernel cannot evaluate the runtime, so
the run's executable mirror is printed. -/

namespace Solidity.Examples.Site.Playground.RetryAgree

open Lean Solidity Solidity.Tools.DirectRuntime Solidity.Site.PlaygroundDraft
open Solidity.Site.Playground.CoveredRetryProof Solidity.Site.Playground.RetryAgreeProof
open Solidity.Examples.Site.PlaygroundDraft (identityRequest countRequest)

/-! ## `unrollLoops` on a sample -/

/-- An annotated `while` holding a block with an annotated lowered loop, then a
`for` whose initialisation holds an annotated `do … while`. -/
def sample : List RawStmt :=
  [.whileLoop { inv := [.bool true], dec := some (.num 1) } (.bool true)
     [.block [.loop { unwind := some 2, brk := true } (.bool false) [.brk]]],
   .forLoop { inv := [.bool true] } [.doWhile { unwind := some 1 } [] (.bool false)] none [] [.cont],
   .ret none]

/-- Annotations are cleared at every depth; conditions, blocks and other
statements are kept. -/
example : unrollLoops sample =
    [.whileLoop {} (.bool true) [.block [.loop {} (.bool false) [.brk]]],
     .forLoop {} [.doWhile {} [] (.bool false)] none [] [.cont],
     .ret none] := rfl

/-- Unrolling twice is unrolling once, on the sample. -/
example : unrollLoops (unrollLoops sample) = unrollLoops sample := rfl

/-- A body without loops is unchanged, so its two obligations are one
(`obligationsAgree_of_fixed`). -/
example : unrollLoops [.ret none, .block [.brk]] = [.ret none, .block [.brk]] := rfl
example := @obligationsAgree_of_fixed

/-- Control: the sample is changed, so `obligationsAgree_of_fixed` does not
cover it. -/
example : unrollLoops sample ≠ sample := fun h => by cases h

/-- The replaced `partial def`s' defining equations hold of the total ones. -/
example (ss : List RawStmt) := unrollLoops_eq_map ss
example (ss : List RawStmt) := hasAnnotatedLoop_eq_any ss

/-- The sample has an annotated loop; unrolled, it has none (on every body:
`hasAnnotatedLoop_unrollLoops`). An annotation below a block is found. -/
example : hasAnnotatedLoop sample = true := rfl
example : hasAnnotatedLoop (unrollLoops sample) = false := hasAnnotatedLoop_unrollLoops sample
example : hasAnnotatedLoop [.block [.ite (.bool true) [] [.loop { unwind := some 1 } (.bool true) []]]]
    = true := rfl
/-- Control: `brk` alone is no annotation, and a body without loops has none. -/
example : hasAnnotatedLoop [.loop { brk := true } (.bool true) [.brk], .ret none] = false := rfl

/-! ## The looping run: `QuantifiedDiamond.count` -/

/-- Executable mirror of the body part of `Built` on a retry and its first
evaluation: the retry's only function has the body `unrollLoops` of the first
evaluation's, and that body differs from it. Returns the number of retries. -/
def retryBodiesB (goals : Array RequestGoalCapture) : Bool × Nat :=
  (goals.all fun g => !g.retry || goals.any fun g0 => !g0.retry &&
      g0.functionName == g.functionName && g0.sourceId == g.sourceId &&
      match g.contract.funs, g0.contract.funs with
      | [(n, d)], [(n0, d0)] => n == n0 && n == g.functionName &&
        toString (repr d.body) == toString (repr (unrollLoops d0.body)) &&
        toString (repr d.body) != toString (repr d0.body)
      | _, _ => false,
   (goals.filter (·.retry)).size)

def report (request : Except String Json) : Except String String := do
  let (_, goals) ← checkWithGoals (← request)
  return s!"retryBodies={retryBodiesB goals} captures={goals.size}"

/-- info: Except.ok "retryBodies=(true, 1) captures=2" -/
#guard_msgs in
#eval report countRequest

/-- info: Except.ok "retryBodies=(true, 0) captures=1" -/
#guard_msgs in
#eval report identityRequest

/-! ## The theorems on every run -/

/-- Every capture of a successful run is built, and a built capture's contract
has exactly its own function. -/
example {rows : Json} {goals : Array RequestGoalCapture} {request : Json}
    (h : checkWithGoals request = .ok (rows, goals)) :
    ∀ g ∈ goals.toList, Built g ∧ ∃ d, g.contract.funs = [(g.functionName, d)] :=
  fun g hg => ⟨checkWithGoals_built request rows goals h g hg,
    (checkWithGoals_built request rows goals h g hg).funs⟩

/-- `RetrySound` of every run from `ObligationsAgree`: the premise names no run. -/
example {rows : Json} {goals : Array RequestGoalCapture} {request : Json}
    (h : checkWithGoals request = .ok (rows, goals)) (hA : ObligationsAgree) : RetrySound goals :=
  checkWithGoals_retrySound_of_obligationsAgree request rows goals h hA

/-! `ObligationsAgree` compares the builder on two different bodies. The builder
runs `Solidity.elabStmtP` and `Solidity.Frontend.hasLoopReturn` on them, both
`partial def`s the kernel cannot unfold. This fails once either becomes
unfoldable: then prove `ObligationsAgree` and `checkWithGoals_retrySound`. -/
run_cmd do
  for n in [``Solidity.elabStmtP, ``Solidity.Frontend.hasLoopReturn] do
    unless (← getEnv).find? n matches some (.opaqueInfo _) do
      throwError "{n} is no longer opaque: revisit ObligationsAgree"

/-! ## Axioms -/

/--
info: 'Solidity.Site.Playground.RetryAgreeProof.checkWithGoals_built' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkWithGoals_built

/--
info: 'Solidity.Site.Playground.RetryAgreeProof.checkWithGoals_retrySound_of_obligationsAgree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkWithGoals_retrySound_of_obligationsAgree

/-- info: 'Solidity.Site.Playground.RetryAgreeProof.unrollLoops_eq_map' does not depend on any axioms -/
#guard_msgs in
#print axioms unrollLoops_eq_map

end Solidity.Examples.Site.Playground.RetryAgree

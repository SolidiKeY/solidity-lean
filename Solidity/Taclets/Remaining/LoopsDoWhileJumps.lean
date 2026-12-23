import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Leaves

/-! The three `do … while` boxes with jumps of `taclets/Loops.sol` that stay pending:
`invariantDoWhileBreakInFirstIteration`, `invariantDoWhileContinueInFirstIteration` and
`invariantDoWhileReturn`.  None is derived or refuted here.  `f.residual` certifies that the
walk of `f.problem` leaves a false leaf, so no closer finishes it.

* Break, continue: "invariant initially valid" at `i = 0`, against `i == 1` and `i >= 1`.
  `lowerLoop` keeps the first iteration in the loop behind its `first` flag, so the written
  invariant is owed before the body has run.  solkey's `LoopLowering` peels that iteration
  off a `do … while` with a specification.
* Return: "body preserves invariant" at `i == 2`, where the body sets `r = 9` and its return
  flag, and still owes `r == 0`.  `lowerLoop` turns the rule's break test (`loopBreak`) on
  for a `break` alone; solkey's `\getLoopBreak` is the disjunction of the break and the
  return flag.

`Proves` has no rule that unwinds a loop with an invariant or changes the invariant, so the
false leaf is not avoidable by another walk; that is read off its constructors, not proved
here.  A false leaf does not make the obligation false, and `sol_refute` finds no
counterexample to any of the three, so none is `f.refuted`. -/

open Solidity Solidity.Tools Solidity.Taclets.Remaining.LoopsDoWhileJumps

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

/-- The default storage's state. -/
def σ0 : State Solkey.Taclets.Loops [] :=
  ({ st := Storage.init Solkey.Taclets.Loops, args := [] } : Cand Solkey.Taclets.Loops).tstate _

/-- `n = 3`; a declared `bool` starts `false`. -/
def three : TDom
  | .uint => [PrimTy.ofIntD .uint 3]
  | .bool => [false]
  | _ => []

end Solidity.Taclets.Remaining.LoopsDoWhileJumps

/-- The first leaf, `i := 0 ⟹ i == 1` ("invariant initially valid"), is false. -/
theorem Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.residual :
    ∃ ψ, (leaves Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem)[0]? = some ψ ∧
      ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three [] σ0 (by decide +kernel)⟩

/-- The first leaf, `i := 0, s := 0 ⟹ i <= n && i >= 1 && s + 1 == i` ("invariant initially
valid"), is false. -/
theorem Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.residual :
    ∃ ψ, (leaves Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem)[0]? =
      some ψ ∧ ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three [] σ0 (by decide +kernel)⟩

/-- The leaf of the returning iteration, `i == 2, r := 9, ret := true ⟹ i <= n && i <= 2 &&
r == 0` ("body preserves invariant"), is false: at the head `ret`, `first`, `i`, `r` are
`false`, `false`, `2`, `0`. -/
theorem Solkey.Taclets.Loops.invariantDoWhileReturn.residual :
    ∃ ψ, (leaves Solkey.Taclets.Loops.invariantDoWhileReturn.problem)[2]? = some ψ ∧
      ¬ Fml.Valid ψ :=
  ⟨_, rfl, not_valid_of_fails three
    [(0, .bool false), (1, .bool false), (2, .uint (PrimTy.ofIntD .uint 2)),
      (3, .uint (PrimTy.ofIntD .uint 0))] σ0 (by decide +kernel)⟩

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.residual

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.residual

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileReturn.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Loops.invariantDoWhileReturn.residual

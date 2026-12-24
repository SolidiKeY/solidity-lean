import Solidity.Taclets.Remaining.LoopsDoWhile
import Solidity.Taclets.Remaining.LoopsReturn.Instance
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Walk

/-! The `do … while` counters of `taclets/Loops.sol`, derived with `Proves.unwindInv`: for the
first two one turn and then the invariant `I && !first`, for the third the three turns until the
exit.  The walk of the first two leaves the leaves of `LoopsDoWhile.exitsAtBound` and
`LoopsDoWhile.counter`, the exit's with the end of the rule's scope. -/

open Solidity Solidity.Seq Solidity.Taclets.Remaining.LoopsDoWhileJumps
open Solidity.Taclets.Remaining.ComposedCallReceiver
open scoped Scoped

namespace Solidity.Taclets.Remaining.LoopsDoWhileJumps

theorem exitsAtBound_preserved : residual% leaf1 LoopsDoWhile.exitsAtBound := by
  sol_leaf
  sol_close

theorem exitsAtBound_exit : residual% leaf2 LoopsDoWhile.exitsAtBound := by
  sol_leaf
  sol_close

theorem counter_preserved : residual% leaf1 LoopsDoWhile.counter := by
  sol_leaf
  sol_close

theorem counter_exit : residual% leaf2 LoopsDoWhile.counter := by
  sol_leaf
  sol_close

end Solidity.Taclets.Remaining.LoopsDoWhileJumps

/-- Ten turns, by the invariant after the first. -/
theorem Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem :=
  proves_of_run pastFirst
    (SLeaf.cons exitsAtBound_preserved <| SLeaf.cons (addPop 2 exitsAtBound_exit rfl) SLeaf.nil) (by kernel_eq)

/-- `n` turns, by the invariant after the first. -/
theorem Solkey.Taclets.Loops.invariantDoWhileCounter.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileCounter.problem :=
  proves_of_run pastFirst
    (SLeaf.cons counter_preserved <| SLeaf.cons (addPop 2 counter_exit rfl) SLeaf.nil) (by kernel_eq)

/-- The third turn's condition is false. -/
theorem Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem :=
  proves_of_run (bounded 3) SLeaf.nil (by kernel_eq)

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileCounter.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileCounter.proved

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved

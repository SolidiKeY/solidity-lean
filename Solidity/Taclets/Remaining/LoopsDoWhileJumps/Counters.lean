import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Walk

/-! The `do … while` counters of `taclets/Loops.sol`, derived with `Proves.unwindInv`: one turn
and the invariant `I && !first` where the bound asks for one, else the turns until the exit. -/

open Solidity Solidity.Taclets.Remaining.LoopsDoWhileJumps
open scoped Scoped

/-- Ten turns, by the invariant after the first. -/
theorem Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem := by
  sol_prove_unwinding (steps := 512) pastFirst
  all_goals sol_leaf
  all_goals sol_close

/-- `n` turns, by the invariant after the first. -/
theorem Solkey.Taclets.Loops.invariantDoWhileCounter.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileCounter.problem := by
  sol_prove_unwinding (steps := 512) pastFirst
  all_goals sol_leaf
  all_goals sol_close

/-- The third turn's condition is false. -/
theorem Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem := by
  sol_prove_unwinding (steps := 512) (bounded 3)

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.proved

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileCounter.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileCounter.proved

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.proved

import Solidity.Taclets.Remaining.LoopsDoWhile
import Solidity.Taclets.Remaining.LoopsUnwound.Continue
import Solidity.Taclets.Remaining.LoopsUnwound.DoWhile
import Solidity.Taclets.Remaining.LoopsUnwound.Kept
import Solidity.Taclets.Remaining.LoopsUnwound.Modifiers
import Solidity.Taclets.Remaining.LoopsUnwound.Return

/-!
# The pending loops of `taclets/Loops.sol`, their annotated loops unwound

Eleven functions stay pending because `loopStep` gives a loop with a written invariant the
invariant rule alone.  With the turns the rule of `Calculus/Sound/LoopAnnUnwind.lean` would
write out, the rules `Proves` has derive all eleven.  The obligations themselves stay pending
until that rule is registered: no `f.proved` is here.

| Function | Turns | The loop left | Derived |
|---|---|---|---|
| `invariantDoWhileExitsAtBound` | 1 | `I && !first` | `LoopsDoWhile.exitsAtBound_proved` |
| `invariantDoWhileCounter` | 1 | `I && !first` | `LoopsDoWhile.counter_proved` |
| `invariantDoWhileConditionReadsBodyFlag` | 3 | `unwind 0` | `conditionReadsBodyFlag_proved` |
| `invariantDoWhileBreakInFirstIteration` | 1 | `unwind 0` | `doWhileBreak_proved` |
| `invariantDoWhileContinueInFirstIteration` | 1 | `I && !first` | `doWhileContinue_proved` |
| `invariantDoWhileReturn` | 3 | `unwind 0` | `doWhileReturn_proved` |
| `invariantReturnLeavesLoop` | 4 | `unwind 0` | `returnLeavesLoop_proved` |
| `invariantReturnFromNestedLoop` | 2, and 2 of each inner loop | `unwind 0` | `returnFromNestedLoop_proved` |
| `invariantCalleeModifierWritesMemory` | 1 | `unwind 0` | `calleeModifierWritesMemory_proved` |
| `invariantCalleeModifierReadsMemory` | 2 | `unwind 0` | `calleeModifierReadsMemory_proved` |
| `invariantInModifier` | 5 | `unwind 0` | `inModifier_proved` |

**The invariant kept as written is not enough** for the first, second and fifth.  The body
writes the flag `first` of a lowered `do … while`, so `{anon(…)}` forgets that the first turn
cleared it, and "body preserves invariant" is read at a head with `first = true` too, where
the condition does not bound the counter.  That leaf is false (`…Kept_residual`).  So the rule
must take the annotation of the loop left as an argument, not copy the written one.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity LoopsDoWhileJumps
open scoped Scoped

/-- **Each of the eleven obligations is derived with its turns written out.** -/
theorem derived :
    (⊢ LoopsDoWhile.exitsAtBound) ∧ (⊢ LoopsDoWhile.counter) ∧ (⊢ conditionReadsBodyFlag) ∧
      (⊢ doWhileBreak) ∧ (⊢ doWhileContinue) ∧ (⊢ doWhileReturn) ∧ (⊢ returnLeavesLoop) ∧
      (⊢ returnFromNestedLoop) ∧ (⊢ calleeModifierWritesMemory) ∧
      (⊢ calleeModifierReadsMemory) ∧ (⊢ inModifier) :=
  ⟨LoopsDoWhile.exitsAtBound_proved, LoopsDoWhile.counter_proved, conditionReadsBodyFlag_proved,
    doWhileBreak_proved, doWhileContinue_proved, doWhileReturn_proved, returnLeavesLoop_proved,
    returnFromNestedLoop_proved, calleeModifierWritesMemory_proved,
    calleeModifierReadsMemory_proved, inModifier_proved⟩

/-- info: 'Solidity.Taclets.Remaining.LoopsUnwound.derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms derived

/-- **The three `do … while` boxes with jumps hold in the model.** -/
theorem jumps_valid :
    Fml.Valid Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem ∧
      Fml.Valid Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem ∧
      Fml.Valid Solkey.Taclets.Loops.invariantDoWhileReturn.problem :=
  ⟨doWhileBreak_valid, doWhileContinue_valid, doWhileReturn_valid⟩

/-- info: 'Solidity.Taclets.Remaining.LoopsUnwound.jumps_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms jumps_valid

/-- **With the invariant kept as written, three of them have a false leaf.** -/
theorem kept_residual :
    (∃ ψ, (leaves (turnKept% Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem))[1]? =
      some ψ ∧ ¬ Fml.Valid ψ) ∧
    (∃ ψ, (leaves (turnKept% Solkey.Taclets.Loops.invariantDoWhileCounter.problem))[1]? =
      some ψ ∧ ¬ Fml.Valid ψ) ∧
    ∃ ψ, (leaves (turnKept%
      Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem))[6]? =
      some ψ ∧ ¬ Fml.Valid ψ :=
  ⟨exitsAtBoundKept_residual, counterKept_residual, doWhileContinueKept_residual⟩

/-- info: 'Solidity.Taclets.Remaining.LoopsUnwound.kept_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_residual

end Solidity.Taclets.Remaining.LoopsUnwound

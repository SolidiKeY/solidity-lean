import Solidity.Taclets.Remaining.LoopsDoWhile
import Solidity.Taclets.Remaining.LoopsReturn
import Solidity.Taclets.Remaining.LoopsUnwound.Continue
import Solidity.Taclets.Remaining.LoopsUnwound.Kept
import Solidity.Taclets.Remaining.LoopsUnwound.Settled

/-!
# The pending loops of `taclets/Loops.sol`, their annotated loops unwound

Eleven functions stay pending because `loopStep` gives a loop annotated `inv` the invariant
rule alone.  Here the rules `Proves` has derive a formula of each in which its loops are
unwound: one turn written out, or the annotation read as `unwind k` (`LoopsUnwound/Turns.lean`).
The obligations stay pending until a rule that unwinds is registered: no `f.proved` is here.

| Function | Turns | The loop left | Derived |
|---|---|---|---|
| `invariantDoWhileExitsAtBound` | 1 | `I && !first` | `LoopsDoWhile.exitsAtBound_proved` |
| `invariantDoWhileCounter` | 1 | `I && !first` | `LoopsDoWhile.counter_proved` |
| `invariantDoWhileConditionReadsBodyFlag` | 3 | `unwind 0` | `conditionReadsBodyFlag_proved` |
| `invariantDoWhileBreakInFirstIteration` | 1 | `unwind 0` | `doWhileBreak_proved` |
| `invariantDoWhileContinueInFirstIteration` | 1 | `I && !first` | `doWhileContinue_proved` |
| `invariantDoWhileReturn` | 3 | `unwind 0` | `doWhileReturn_proved` |
| `invariantReturnLeavesLoop` | 4 | `unwind 0` | `LoopsReturn.returnLeavesLoopUnwound_proved` |
| `invariantReturnFromNestedLoop` | 2, and 2 of each inner loop | `unwind 0` | `LoopsReturn.returnFromNestedLoopUnwound_proved` |
| `invariantCalleeModifierWritesMemory` | 1 | `unwind 0` | `calleeModifierWritesMemory_proved` |
| `invariantCalleeModifierReadsMemory` | 2 | `unwind 0` | `calleeModifierReadsMemory_proved` |
| `invariantInModifier` | 5 | `unwind 0` | `inModifier_proved` |

**After one turn, the invariant kept as written** leaves a false leaf for the first, second and
fifth (`kept_residual`): `{anon(…)}` forgets that the turn cleared the flag `first` of the
lowered `do … while`, and at a head with `first = true` the condition does not bound the
counter.  The second and fifth have a symbolic bound, so no one `unwind k` ends them
for every `n`: the rule must take the annotation of the loop left as an argument.
-/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

/-- **The eleven formulas with their loops unwound are derived.** -/
theorem derived :
    (⊢ LoopsDoWhile.exitsAtBound) ∧ (⊢ LoopsDoWhile.counter) ∧ (⊢ conditionReadsBodyFlag) ∧
      (⊢ doWhileBreak) ∧ (⊢ doWhileContinue) ∧ (⊢ doWhileReturn) ∧
      (⊢ LoopsReturn.returnLeavesLoopUnwound) ∧ (⊢ LoopsReturn.returnFromNestedLoopUnwound) ∧
      (⊢ calleeModifierWritesMemory) ∧ (⊢ calleeModifierReadsMemory) ∧ (⊢ inModifier) :=
  ⟨LoopsDoWhile.exitsAtBound_proved, LoopsDoWhile.counter_proved, conditionReadsBodyFlag_proved,
    doWhileBreak_proved, doWhileContinue_proved, doWhileReturn_proved,
    LoopsReturn.returnLeavesLoopUnwound_proved, LoopsReturn.returnFromNestedLoopUnwound_proved,
    calleeModifierWritesMemory_proved, calleeModifierReadsMemory_proved, inModifier_proved⟩

/-- info: 'Solidity.Taclets.Remaining.LoopsUnwound.derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms derived

/-- info: 'Solidity.Taclets.Remaining.LoopsUnwound.kept_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms kept_residual

end Solidity.Taclets.Remaining.LoopsUnwound

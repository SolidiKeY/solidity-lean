import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-! The two `for` loops of `taclets/Loops.sol` that a called function returns from, unwound
for the turns that reach the `return`: the fourth, and the second of each loop. -/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

def returnLeavesLoop : Fml Solkey.Taclets.Loops [] :=
  turns% 4 Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem

theorem returnLeavesLoop_proved : ⊢ returnLeavesLoop := by
  sol_prove (steps := 512)

def returnFromNestedLoop : Fml Solkey.Taclets.Loops [] :=
  turns% 2 Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem

theorem returnFromNestedLoop_proved : ⊢ returnFromNestedLoop := by
  sol_prove (steps := 512)

end Solidity.Taclets.Remaining.LoopsUnwound

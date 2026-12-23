import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-! Three `do … while` loops of `taclets/Loops.sol`, unwound for the turns that leave them:
the third turn's condition is false, the first turn breaks, the third returns. -/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

def conditionReadsBodyFlag : Fml Solkey.Taclets.Loops [] :=
  turns% 3 Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem

theorem conditionReadsBodyFlag_proved : ⊢ conditionReadsBodyFlag := by
  sol_prove (steps := 512)

def doWhileBreak : Fml Solkey.Taclets.Loops [] :=
  turns% 1 Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem

theorem doWhileBreak_proved : ⊢ doWhileBreak := by
  sol_prove (steps := 512)

/-- **`invariantDoWhileBreakInFirstIteration` holds in the model.** -/
theorem doWhileBreak_valid :
    Fml.Valid Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem :=
  show Fml.Valid doWhileBreak from doWhileBreak_proved.fmlValid

def doWhileReturn : Fml Solkey.Taclets.Loops [] :=
  turns% 3 Solkey.Taclets.Loops.invariantDoWhileReturn.problem

theorem doWhileReturn_proved : ⊢ doWhileReturn := by
  sol_prove (steps := 512)

/-- **`invariantDoWhileReturn` holds in the model.** -/
theorem doWhileReturn_valid : Fml.Valid Solkey.Taclets.Loops.invariantDoWhileReturn.problem :=
  show Fml.Valid doWhileReturn from doWhileReturn_proved.fmlValid

end Solidity.Taclets.Remaining.LoopsUnwound

import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-! Loops of `taclets/Loops.sol` unwound for the turns that leave them.  Three are `do … while`:
the third turn's condition is false, the first turn breaks, the third returns.  Three have
modifiers and run to their bound; `LoopsModifiers` derives those with the loop annotated
`auto`, here the number of turns is written. -/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

def conditionReadsBodyFlag : Fml Solkey.Taclets.Loops [] :=
  unwound% 3 Solkey.Taclets.Loops.invariantDoWhileConditionReadsBodyFlag.problem

theorem conditionReadsBodyFlag_proved : ⊢ conditionReadsBodyFlag := by
  sol_prove (steps := 512)

def doWhileBreak : Fml Solkey.Taclets.Loops [] :=
  unwound% 1 Solkey.Taclets.Loops.invariantDoWhileBreakInFirstIteration.problem

theorem doWhileBreak_proved : ⊢ doWhileBreak := by
  sol_prove (steps := 512)

def doWhileReturn : Fml Solkey.Taclets.Loops [] :=
  unwound% 3 Solkey.Taclets.Loops.invariantDoWhileReturn.problem

theorem doWhileReturn_proved : ⊢ doWhileReturn := by
  sol_prove (steps := 512)

def calleeModifierWritesMemory : Fml Solkey.Taclets.Loops [] :=
  unwound% 1 Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem

theorem calleeModifierWritesMemory_proved : ⊢ calleeModifierWritesMemory := by
  sol_prove (steps := 512)

def calleeModifierReadsMemory : Fml Solkey.Taclets.Loops [] :=
  unwound% 2 Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem

theorem calleeModifierReadsMemory_proved : ⊢ calleeModifierReadsMemory := by
  sol_prove (steps := 512)

def inModifier : Fml Solkey.Taclets.Loops [] :=
  unwound% 5 Solkey.Taclets.Loops.invariantInModifier.problem

theorem inModifier_proved : ⊢ inModifier := by
  sol_prove (steps := 512)

end Solidity.Taclets.Remaining.LoopsUnwound

import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsUnwound.Turns

/-! The three loops with modifiers of `taclets/Loops.sol`, unwound for as many turns as their
bound says.  `LoopsModifiers` derives them with the loop annotated `auto`; here the number of
turns is written. -/

namespace Solidity.Taclets.Remaining.LoopsUnwound

open Solidity
open scoped Scoped

def calleeModifierWritesMemory : Fml Solkey.Taclets.Loops [] :=
  turns% 1 Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem

theorem calleeModifierWritesMemory_proved : ⊢ calleeModifierWritesMemory := by
  sol_prove (steps := 512)

def calleeModifierReadsMemory : Fml Solkey.Taclets.Loops [] :=
  turns% 2 Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem

theorem calleeModifierReadsMemory_proved : ⊢ calleeModifierReadsMemory := by
  sol_prove (steps := 512)

def inModifier : Fml Solkey.Taclets.Loops [] :=
  turns% 5 Solkey.Taclets.Loops.invariantInModifier.problem

theorem inModifier_proved : ⊢ inModifier := by
  sol_prove (steps := 512)

end Solidity.Taclets.Remaining.LoopsUnwound

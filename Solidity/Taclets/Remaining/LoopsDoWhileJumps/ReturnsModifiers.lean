import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Walk

/-! The loops of `taclets/Loops.sol` that return and those with modifiers, derived with
`Proves.unwindInv`: every loop with a written invariant annotated `unwind k` instead. -/

open Solidity Solidity.Taclets.Remaining.LoopsDoWhileJumps
open scoped Scoped

/-- The fourth turn returns. -/
theorem Solkey.Taclets.Loops.invariantReturnLeavesLoop.proved :
    ⊢ Solkey.Taclets.Loops.invariantReturnLeavesLoop.problem := by
  sol_prove_unwinding (steps := 512) (bounded 4)

/-- The second turn of the outer loop returns from the second of the inner. -/
theorem Solkey.Taclets.Loops.invariantReturnFromNestedLoop.proved :
    ⊢ Solkey.Taclets.Loops.invariantReturnFromNestedLoop.problem := by
  sol_prove_unwinding (steps := 512) (bounded 2)

/-- The callee's modifier loops once. -/
theorem Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.proved :
    ⊢ Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.problem := by
  sol_prove_unwinding (steps := 512) (bounded 1)

/-- The callee's modifier loops twice. -/
theorem Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.proved :
    ⊢ Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.problem := by
  sol_prove_unwinding (steps := 512) (bounded 2)

/-- The modifier loops five times, under the diamond. -/
theorem Solkey.Taclets.Loops.invariantInModifier.proved :
    ⊢ Solkey.Taclets.Loops.invariantInModifier.problem := by
  sol_prove_unwinding (steps := 512) (bounded 5)

/-- info: 'Solkey.Taclets.Loops.invariantReturnLeavesLoop.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantReturnLeavesLoop.proved

/-- info: 'Solkey.Taclets.Loops.invariantReturnFromNestedLoop.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantReturnFromNestedLoop.proved

/-- info: 'Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantCalleeModifierWritesMemory.proved

/-- info: 'Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantCalleeModifierReadsMemory.proved

/-- info: 'Solkey.Taclets.Loops.invariantInModifier.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantInModifier.proved

import Solidity.Taclets.Remaining.LoopsUnwound.Continue
import Solidity.Taclets.Remaining.LoopsDoWhileJumps.Walk

/-! `invariantDoWhileContinueInFirstIteration`, derived: one turn unwound by
`Proves.unwindInv`, the loop left with `I && !first` (`pastFirst`).  The walk leaves the four
leaves of `LoopsUnwound.doWhileContinue`, the exit's two with the end of the rule's scope. -/

open Solidity Solidity.Seq Solidity.Taclets.Remaining
open LoopsDoWhileJumps ComposedCallReceiver
open scoped Scoped

/-- The first turn continues at `i == 1`; the loop left keeps `I && !first`. -/
theorem Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved :
    ⊢ Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.problem :=
  proves_of_run pastFirst (SLeaf.cons LoopsUnwound.doWhileContinue_preserved <|
    SLeaf.cons LoopsUnwound.doWhileContinue_continues <|
    SLeaf.cons (addPop 12 LoopsUnwound.doWhileContinue_sum rfl) <|
    SLeaf.cons (addPop 8 LoopsUnwound.doWhileContinue_exit rfl) SLeaf.nil) (by kernel_eq)

/-- info: 'Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solkey.Taclets.Loops.invariantDoWhileContinueInFirstIteration.proved

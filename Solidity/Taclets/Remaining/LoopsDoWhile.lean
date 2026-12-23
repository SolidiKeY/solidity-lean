import Solidity.Solkey.Taclets.Loops
import Solidity.Taclets.Remaining.LoopsDoWhile.FirstIteration
import Solidity.Taclets.Remaining.LoopsDoWhile.ConditionReadsBodyFlag

/-!
# The do-while counter boxes of `taclets/Loops.sol`: true, not derived

`invariantDoWhileExitsAtBound`, `invariantDoWhileCounter` and
`invariantDoWhileConditionReadsBodyFlag` stay pending: neither `f.proved` nor `f.refuted`
is here.

* `f.valid`: the obligation is true in the model, so no counterexample refutes it.
* `f.residual`: a leaf of its walk is false, so no closer closes it.  The lowering
  (`first = true; while (first || c) { first = false; body }`) reads the written invariant
  at a head the body has not reached, and past its havoc `whileInvariantBox` no longer
  knows what the locals held there.

That no other derivation exists is an argument from the rules, not a theorem here:
`loopStep` gives a loop with an invariant that rule alone, and no rule of `Proves`
changes a loop's annotation or closes a goal with a program left in it.

What is missing is a rule that unwinds the first iteration of such a loop and reads the
invariant, with `!first`, from the second head on.  `valid_of_unwindFml` is its content:
the first two obligations so unwound are derived by `⊢`.  The third is not shown so: one
leaf of its unwound walk passes the closer's heartbeats, and its `valid` goes through a
stronger invariant instead (`LoopsDoWhile/ConditionReadsBodyFlag.lean`).
-/

open Solidity Solidity.Taclets.Remaining.LoopsDoWhile
open scoped Scoped

namespace Solidity.Taclets.Remaining.LoopsDoWhile

/-- `invariantDoWhileExitsAtBound`, its first iteration unwound. -/
def exitsAtBound : Fml Solkey.Taclets.Loops [] :=
  unwindFml (literal% Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem)

theorem exitsAtBound_proved : ⊢ exitsAtBound := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

/-- `invariantDoWhileCounter`, its first iteration unwound. -/
def counter : Fml Solkey.Taclets.Loops [] :=
  unwindFml (literal% Solkey.Taclets.Loops.invariantDoWhileCounter.problem)

theorem counter_proved : ⊢ counter := by
  sol_prove (steps := 512)
  all_goals sol_leaf
  all_goals sol_close

end Solidity.Taclets.Remaining.LoopsDoWhile

/-- "Invariant initially valid" fails: `1 <= i` at `i = 0`, before the body has run. -/
theorem Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.residual :
    ¬ (⊢ (walkLeaves Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem).getD 0 .tt) :=
  not_proves_of_fails (atUint 0) [] (σ₀ _) (by decide +kernel)

/-- The obligation is true in the model. -/
theorem Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.valid : Fml.Valid Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.problem :=
  valid_of_unwindFml exitsAtBound_proved

/-- "Body preserves invariant" fails at `x = n = 1`, `first = true`: the flag enters the body,
which sets `x = 2`. -/
theorem Solkey.Taclets.Loops.invariantDoWhileCounter.residual :
    ¬ (⊢ (walkLeaves Solkey.Taclets.Loops.invariantDoWhileCounter.problem).getD 1 .tt) :=
  not_proves_of_fails (atUint 1)
    [(0, .bool true), (1, .uint (PrimTy.ofIntD .uint 1))] (σ₀ _) (by decide +kernel)

/-- The obligation is true in the model. -/
theorem Solkey.Taclets.Loops.invariantDoWhileCounter.valid : Fml.Valid Solkey.Taclets.Loops.invariantDoWhileCounter.problem :=
  valid_of_unwindFml counter_proved

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.residual

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileExitsAtBound.valid

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileCounter.residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileCounter.residual

/--
info: 'Solkey.Taclets.Loops.invariantDoWhileCounter.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.Loops.invariantDoWhileCounter.valid

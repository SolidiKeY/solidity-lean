import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs

/-!
# A loop related to the state before it

`Grow.program` proved through its obligation.  The invariant
`total == \old@before(total) + i && i <= age` is inductive, so the body's goal
is proved at any state of the labels in scope (`loopInductive`) and the rest
by the strategy on the obligation without it.
-/

namespace Solidity.Examples.LabelledOld.Grow

open Solidity.LabelledOld

/-- The formula the rules leave of `Grow.program`. -/
def obligation : Fml StandardExample [] :=
  match program.obligation .tt ensures with
  | .ok φ => φ
  | .error _ => .ff

/-- The rules do leave one. -/
theorem obligation_eq : program.obligation .tt ensures = .ok obligation := rfl

/-- `total == \old@before(total) + age` where the loop ends, and so
`total == \old(total) + 5 + \old(age)`. -/
theorem obligation_valid : Fml.Valid obligation := by
  intro σ _
  refine holds_upd_mono (modalMono (holds_upd_mono (modalMono (loopInductive ?_)))) σ ?_
  · refine holds_anyState (Proves.sound (R := .all) ?_)
    sol_prove
    all_goals sol_leaf
    all_goals sol_close
  · refine Proves.sound (R := .all) (H := .nil) ?_ σ
    sol_prove
    all_goals sol_leaf
    all_goals sol_close

/-- Every run of `Grow.program` does what its claims say. -/
theorem correct : Correct .tt program ensures :=
  program.correct_of_obligation obligation_eq obligation_valid

end Solidity.Examples.LabelledOld.Grow

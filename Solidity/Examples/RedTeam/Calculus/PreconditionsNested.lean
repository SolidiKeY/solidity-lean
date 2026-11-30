import Solidity.Calculus.Preconditions

/-! # A "possible entry state" certificate for an obligation no entry state meets

**Claim.** `Fml.PreconditionsPossible φ` is "a kernel-checked refutation of entry impossibility,
hence a possible entry state" (`Solidity/Calculus/Preconditions.lean:69`): an obligation that has
it is not proved vacuously from its preconditions.

**Culprit.** `Solidity/Calculus/Preconditions.lean:19` (`Fml.EntryNegative.imp`): the check negates
the antecedent of the outermost implication only.  An obligation written as a chain
`a → (b → post)` (an environment premise, then the `requires`) is audited on `a` alone.

**Witness.** `true → (false → false)` has `PreconditionsPossible` (`possible`) and is valid
(`valid`) with the postcondition `false`: its second precondition admits no state.  No shipped
audit is shown wrong here: the obligations `cspec` builds carry one conjoined antecedent.

**Suggested fix.** Let `EntryNegative` collect every antecedent of an implication chain
(`a → b → post` checks `¬(a ∧ b)`), or state in the module text that only the first is audited. -/

namespace Solidity.Examples.RedTeam.Calculus.PreconditionsNested

variable {C : Contract}

/-- `true → (false → false)`. -/
def nested : Fml C [] := .imp .tt (.imp .ff .ff)

/-- The audit certifies a possible entry state: `¬true` is not valid. -/
theorem possible : (nested (C := C)).PreconditionsPossible :=
  ⟨_, .imp _ _, fun h => h (State.init C) trivial⟩

/-- Yet the obligation is valid with the postcondition `false`: no state meets `false`. -/
theorem valid : Fml.Valid (nested (C := C)) := fun _ _ h => (h trivial).elim

end Solidity.Examples.RedTeam.Calculus.PreconditionsNested

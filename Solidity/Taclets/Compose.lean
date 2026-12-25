import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.Calls.Settled
import Solidity.Taclets.EvaluationOrder.Settled
import Solidity.Taclets.Expressions.Settled
import Solidity.Taclets.Memory.Settled
import Solidity.Taclets.Modifiers.Settled
import Solidity.Taclets.NestedArrays.Settled
import Solidity.Taclets.Payments.Settled
import Solidity.Taclets.RequireAssert.Settled
import Solidity.Taclets.Storage.Settled
import Solidity.Taclets.StorageArrays.Settled

/-!
# The goal `solkeyTacletsDerived`, composed from the per-file `settled` theorems

Ten conjuncts are the landed `Solidity.Taclets.<File>.settled`; the other, Loops,
is a hypothesis of `solkey_taclets_derived_of`, so the goal stays open.
-/

namespace Solidity.Taclets

open Solidity

/-- `Solidity.Goals.solkeyTacletsDerived` from its one conjunct not yet proved.
The goal stays open: `st9-solkey-taclets-replace-testsuite` discharges the
hypothesis and proves the goal without it.  The hypothesis `loops` is the `Loops`
conjunct of the goal, word for word; `Loops.settled_of` (`st9b-loops-settled`)
reduces it to the obligations left to the `st7r-loops` steps. -/
theorem solkey_taclets_derived_of
    (loops : Settled (Solkey.Taclets.Loops.problems ++
        [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
      [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
       Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
       Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
       Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
       Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem]) :
    Solidity.Goals.solkeyTacletsDerived :=
  ⟨Calls.settled, EvaluationOrder.settled, Expressions.settled, loops, Memory.settled,
    Modifiers.settled, NestedArrays.settled, Payments.settled,
    RequireAssert.settled, Storage.settled, StorageArrays.settled⟩

/--
info: 'Solidity.Taclets.solkey_taclets_derived_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms solkey_taclets_derived_of

end Solidity.Taclets

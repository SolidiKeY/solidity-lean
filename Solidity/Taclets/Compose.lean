import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.Calls.Settled
import Solidity.Taclets.EvaluationOrder.Settled
import Solidity.Taclets.Expressions.Settled
import Solidity.Taclets.Modifiers.Settled
import Solidity.Taclets.Payments.Settled
import Solidity.Taclets.RequireAssert.Settled
import Solidity.Taclets.Storage.Settled

/-!
# The goal `solkeyTacletsDerived`, composed from the per-file `settled` theorems

Seven conjuncts are the landed `Solidity.Taclets.<File>.settled`; the other four
are hypotheses of `solkey_taclets_derived_of`, so the goal stays open.
-/

namespace Solidity.Taclets

open Solidity

/-- `Solidity.Goals.solkeyTacletsDerived` from its four conjuncts not yet proved.
The goal stays open: `st9-solkey-taclets-replace-testsuite` discharges the
hypotheses and proves the goal without them.  Each hypothesis is one conjunct of
the goal, word for word, proved by:
* `loops`: `st9b-loops-settled`, with the `st7r-loops` steps;
* `memory`: `st9b-memory-settled`;
* `nestedArrays`: `st9b-nestedarrays-settled`;
* `storageArrays`: `st9b-storagearrays-settled`, with `st2r-storagearrays-copies`. -/
theorem solkey_taclets_derived_of
    (loops : Settled (Solkey.Taclets.Loops.problems ++
        [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
      [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
       Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
       Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
       Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
       Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem])
    (memory : Settled Solkey.Taclets.Memory.problems
      [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
       Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem])
    (nestedArrays : Settled Solkey.Taclets.NestedArrays.problems [])
    (storageArrays : Settled (Solkey.Taclets.StorageArrays.problems ++
        [spec[Solkey.Taclets.StorageArrays]{specFixedArrayOfMappingsElement}]) []) :
    Solidity.Goals.solkeyTacletsDerived :=
  ⟨Calls.settled, EvaluationOrder.settled, Expressions.settled, loops, memory,
    Modifiers.settled, nestedArrays, Payments.settled, RequireAssert.settled,
    Storage.settled, storageArrays⟩

/--
info: 'Solidity.Taclets.solkey_taclets_derived_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms solkey_taclets_derived_of

end Solidity.Taclets

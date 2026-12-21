import Solidity.Tools.Goal
import Solidity.Taclets.Common.Settled
import Solidity.Solkey.Taclets.Calls
import Solidity.Solkey.Taclets.EvaluationOrder
import Solidity.Solkey.Taclets.Expressions
import Solidity.Solkey.Taclets.Loops
import Solidity.Solkey.Taclets.Memory
import Solidity.Solkey.Taclets.Modifiers
import Solidity.Solkey.Taclets.NestedArrays
import Solidity.Solkey.Taclets.Payments
import Solidity.Solkey.Taclets.RequireAssert
import Solidity.Solkey.Taclets.Storage
import Solidity.Solkey.Taclets.StorageArrays

/-!
# The plan goal `solkeyTacletsDerived` (`st0-solkey-taclets-import`)

solkey's `keyext.solidity.examples/taclets/` (solkey `664dd69818`, one contract per
theme file), imported from solc's AST as `Solkey.Taclets.<File>`
(`Solidity/Solkey/Taclets/`): every obligation of every imported contract is
derived (`⊢`) or refuted (`¬ ⊢`, a certified counterexample), none pending
(`Settled`, `Solidity/Taclets/Common/Settled.lean`).  A file's obligations are
the plain ones, `N.problems` (one per public function, box when tagged
`@custom:key box`, diamond otherwise; none for a skipped or internal function,
or for one the import reports `unsupported`), followed by the specified
functions' `spec[N]{f}`.  Two specified functions of `Calls.sol` with an empty body,
`specQuantifierOverEnumRange` and `specQuantifierOverTypeRange`, are no function
of the imported contract, so `spec[N]{f}` does not elaborate for them: an
importer gap, left out here until the import states them.  The `goal` status `proved` also asks that the proof
use no axiom but propext, Classical.choice and Quot.sound.

The refuted list of a file names the obligations false in the model.  It starts
with the functions of the same name and the same body that Lean refuted in the
old `TestSuite.sol` (`Solidity/TestSuite/Refuted.lean`); a step that refutes
another adds it here, with its theorem, and a step that derives a listed one
removes it.  Per file the pinned count is `Solidity/Taclets/<File>/Report.lean`.
-/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Taclets
open scoped Scoped

@[goal Solidity.Taclets.solkey_taclets_derived "st0-solkey-taclets-import"]
def solkeyTacletsDerived : Prop :=
  Settled (Solkey.Taclets.Calls.problems ++
      [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}]) [] ∧
  Settled Solkey.Taclets.EvaluationOrder.problems [] ∧
  Settled Solkey.Taclets.Expressions.problems
    [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem] ∧
  Settled (Solkey.Taclets.Loops.problems ++
      [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
    [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
     Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem] ∧
  Settled Solkey.Taclets.Memory.problems [] ∧
  Settled Solkey.Taclets.Modifiers.problems [] ∧
  Settled Solkey.Taclets.NestedArrays.problems [] ∧
  Settled Solkey.Taclets.Payments.problems [] ∧
  Settled Solkey.Taclets.RequireAssert.problems [] ∧
  Settled (Solkey.Taclets.Storage.problems ++
      [spec[Solkey.Taclets.Storage]{specArrayOfMappingsElement},
       spec[Solkey.Taclets.Storage]{specExistsWitnessBoundedByLength}]) [] ∧
  Settled (Solkey.Taclets.StorageArrays.problems ++
      [spec[Solkey.Taclets.StorageArrays]{specFixedArrayOfMappingsElement}]) []

end Solidity.Goals

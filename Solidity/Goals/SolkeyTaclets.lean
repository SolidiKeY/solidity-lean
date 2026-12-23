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

Every obligation of every `taclets/` contract (solkey `664dd69818`, imported as
`Solkey.Taclets.<File>`, `Solidity/Solkey/Taclets/`) is derived or refuted, none
pending (`Settled`).  A file's obligations are `N.problems` (one per public
function not skipped, internal or `unsupported`; box when tagged `box`), then the
specified functions' `spec[N]{f}`.  Not stated: `Calls.sol`'s empty-body
`specQuantifierOverEnumRange` and `specQuantifierOverTypeRange`, no function of
the imported contract (an importer gap).  The refuted lists start with the
same-named, same-body functions Lean refuted in `TestSuite.sol`; a step that
refutes another, or derives a listed one, edits its list here.
-/

namespace Solidity.Goals

open Solidity Solidity.Goal Solidity.Taclets
open scoped Scoped

@[goal Solidity.Taclets.solkey_taclets_derived "st0-solkey-taclets-import"]
def solkeyTacletsDerived : Prop :=
  Settled (Solkey.Taclets.Calls.problems ++
      [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}])
    [Solkey.Taclets.Calls.bitXorAverage.problem] ∧
  Settled Solkey.Taclets.EvaluationOrder.problems [] ∧
  Settled Solkey.Taclets.Expressions.problems
    [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
     Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
     Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem] ∧
  Settled (Solkey.Taclets.Loops.problems ++
      [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
    [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
     Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
     Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
     Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
     Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem] ∧
  Settled Solkey.Taclets.Memory.problems
    [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
     Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem] ∧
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

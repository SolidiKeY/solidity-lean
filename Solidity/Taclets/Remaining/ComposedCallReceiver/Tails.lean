import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut

/-!
# The leaves of `storageArrayMethodReferencesComposedCallReceiver`

The walk of the body leaves nine leaves: the eight `assert`s and the end.  Each starts
with the obligation's two premises (the call's and `wt(storage)`) and the three
`matrix.push()` (`entry`); what is left starts at `delete matrix` (`tail 0`, the end, to
`tail 8`, `assert(i == 1)`).
-/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- The first five entries of every leaf's context. -/
noncomputable def entry : Hyps Solkey.Taclets.StorageArrays [] [] :=
  ctxOf (cutLeaf 256 5
    Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem 0)

/-- What is left of the `i`th leaf behind `entry`, the end first. -/
noncomputable def tail (i : Nat) : Fml Solkey.Taclets.StorageArrays [] :=
  goalOf (cutLeaf 256 5
    Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem i)

/-- The walk's leaves are the tails behind `entry`. -/
theorem leafFmls_problem :
    leafFmls 256
      Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem =
        some ((List.range 9).map fun i => entry.wrap (tail i)) := by
  kernel_eq

end Solidity.Taclets.Remaining.ComposedCallReceiver

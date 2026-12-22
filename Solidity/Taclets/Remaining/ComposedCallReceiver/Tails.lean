import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut

/-!
# The leaves of `storageArrayMethodReferencesComposedCallReceiver`

The walk of the body leaves nine leaves: the eight `assert`s and the end.  Each starts
with the contract's two premises and the three `matrix.push()` (`entry`); what is left
starts at `delete matrix` (`tail0`, the end, to `tail8`, `assert(i == 1)`).
-/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

#cut_leaves 256 5 Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem

/-- The leaves behind `entry`, the end first. -/
def tails : List (Fml Solkey.Taclets.StorageArrays []) :=
  [tail0, tail1, tail2, tail3, tail4, tail5, tail6, tail7, tail8]

/-- The walk's leaves are the tails behind `entry`. -/
theorem leafFmls_problem :
    leafFmls 256
      Solkey.Taclets.StorageArrays.storageArrayMethodReferencesComposedCallReceiver.problem =
        some (tails.map entry.wrap) := by
  kernel_eq

end Solidity.Taclets.Remaining.ComposedCallReceiver

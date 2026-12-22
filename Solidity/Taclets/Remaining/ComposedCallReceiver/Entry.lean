import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Surface
import Solidity.Taclets.Remaining.ComposedCallReceiver.Tails

/-!
# The state `delete matrix` starts in

After three `matrix.push()` the array has at least three rows, so the delete clears the
rows the later pushes expose again.  This is all the leaves need of what came before.
-/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity
open scoped Scoped

local instance : InContract := ⟨Solkey.Taclets.StorageArrays⟩

/-- `matrix` has at least three rows. -/
def threeRows : Fml Solkey.Taclets.StorageArrays [] := dl!{ 3 <= matrix.length }

/-- The three pushes leave at least three rows. -/
theorem entry_threeRows : Fml.Valid (entry.wrap threeRows) :=
  Seq.checkCore_valid (by decide +kernel)

end Solidity.Taclets.Remaining.ComposedCallReceiver

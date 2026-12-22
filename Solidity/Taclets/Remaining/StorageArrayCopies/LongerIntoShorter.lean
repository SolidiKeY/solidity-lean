import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.StorageArrayCopies.Cut

/-! `taclets/StorageArrays.sol`: a longer mapped array copied over a shorter one, then pushed to.
Each leaf is cut before the copy (`Fml.Valid.of_copy`); the first assertion's is on the length
alone, which the last alternative gives as an equation. -/

open Solidity
open scoped Scoped

local instance StorageArrayCopies.inLongerIntoShorter : InContract := ⟨Solkey.Taclets.StorageArrays⟩

sol_auto_theorem Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.problem := by
  first
    | sol_decide
    | exact .of_copy 18 dl!{
        3 <= listsByKey[2].length ∧ listsByKey[2].length <= 3 ∧ listsByKey[1].length = 2 ∧
        listsByKey[2][0] = 11 ∧ listsByKey[2][1] = 12 ∧ listsByKey[2][2] = 13 }
        (by decide +kernel) (by decide +kernel)
    | exact .of_copy 18 dl!{ listsByKey[2].length = 3 } (by decide +kernel) (by decide +kernel)

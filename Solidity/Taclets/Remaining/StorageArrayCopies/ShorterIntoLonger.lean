import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.StorageArrayCopies.Cut

/-! `taclets/StorageArrays.sol`: a shorter storage array copied over a longer one, then pushed
to: the copied element and the cleared tail are read.  Each leaf is cut before the copy
(`Fml.Valid.of_copy`), with the lengths and the source's element. -/

open Solidity
open scoped Scoped

local instance StorageArrayCopies.inShorterIntoLonger : InContract := ⟨Solkey.Taclets.StorageArrays⟩

sol_auto_theorem Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.problem := by
  first
    | sol_decide
    | exact .of_copy 16 dl!{
        1 <= listsByKey[2].length ∧ listsByKey[2].length <= 1 ∧ listsByKey[1].length = 3 ∧
        listsByKey[2][0] = 11 }
        (by decide +kernel) (by decide +kernel)

sol_auto_theorem Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.problem := by
  first
    | sol_decide
    | exact .of_copy 12 dl!{
        1 <= rowsSource.length ∧ rowsSource.length <= 1 ∧ rows.length = 3 ∧
        rowsSource[0][0] = 11 }
        (by decide +kernel) (by decide +kernel)

sol_auto_theorem Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.problem := by
  first
    | sol_decide
    | exact .of_copy 12 dl!{
        1 <= tokensSource.length ∧ tokensSource.length <= 1 ∧ tokens.length = 3 ∧
        tokensSource[0].value = 11 }
        (by decide +kernel) (by decide +kernel)

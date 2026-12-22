import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Calculus.Closers
import Solidity.Taclets.Remaining.StorageArrayCopies.Cut

/-! `taclets/StorageArrays.sol`: the array of a struct copied over a longer one's, in an array of
structs.  Each leaf is cut twice, after the deletes and before the copy (`Fml.Valid.of_cut`,
`Fml.Valid.of_copy`); the first assertion's is on the length alone, which the last alternative
gives as an equation. -/

open Solidity
open scoped Scoped

local instance StorageArrayCopies.inBasket : InContract := ⟨Solkey.Taclets.StorageArrays⟩

sol_auto_theorem Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.proved :
    ⊢ Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.problem := by
  first
    | sol_decide
    | exact .of_cut 7 dl!{ 2 <= baskets.length ∧ baskets.length <= 2 ∧
      baskets[0].items.length = 0 ∧ baskets[1].items.length = 0 }
        (by sol_decide)
        (.of_copy 20 dl!{
          2 <= baskets.length ∧ baskets.length <= 2 ∧
          1 <= baskets[1].items.length ∧ baskets[1].items.length <= 1 ∧
          baskets[0].items.length = 3 ∧ baskets[1].items[0] = 11 }
          (by decide +kernel) (by decide +kernel))
    | exact .of_cut 7 dl!{ 2 <= baskets.length ∧ baskets.length <= 2 ∧
      baskets[0].items.length = 0 ∧ baskets[1].items.length = 0 }
        (by sol_decide)
        (.of_copy 20 dl!{
          2 <= baskets.length ∧ baskets.length <= 2 ∧ baskets[1].items.length = 1 }
          (by decide +kernel) (by decide +kernel))

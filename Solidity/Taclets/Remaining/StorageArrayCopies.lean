import Solidity.Taclets.Remaining.StorageArrayCopies.LongerIntoShorter
import Solidity.Taclets.Remaining.StorageArrayCopies.ShorterIntoLonger
import Solidity.Taclets.Remaining.StorageArrayCopies.Basket

/-! The whole-array copies of `taclets/StorageArrays.sol` into a nested or mapped array, derived
by `⊢`: the five functions whose leaves are past the closer's bounds, each leaf cut before the
copy (`Fml.Valid.of_copy`, `StorageArrayCopies/Cut.lean`).  The proofs use no axiom but Lean's
three. -/

#print axioms Solkey.Taclets.StorageArrays.mappingArrayCopyLongerIntoShorter.proved

#print axioms Solkey.Taclets.StorageArrays.mappingArrayCopyShorterIntoLonger.proved

#print axioms Solkey.Taclets.StorageArrays.fixedRowsCopyShorterIntoLonger.proved

#print axioms Solkey.Taclets.StorageArrays.structArrayCopyShorterIntoLonger.proved

#print axioms Solkey.Taclets.StorageArrays.basketArrayElementCopyShorterIntoLonger.proved

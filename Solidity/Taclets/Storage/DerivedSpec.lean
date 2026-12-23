import Solidity.Solkey.Taclets.Storage

/-! The specified functions of `taclets/Storage.sol` derived by `⊢`: the obligation
`spec[Solkey.Taclets.Storage]{f}` of its `@custom:key ensures` clause.
`specExistsWitnessBoundedByLength` (`boolFlags.push(true);` ensures
`\exists uint i; i + 1 == boolFlags.length`) is open: its leaf reads the length of an
array a push wrote, and the closer has no push clause (`Calculus/Close.lean`). -/

namespace Solidity.Taclets.Storage

open Solidity
open scoped Scoped

/-- `mapArray.push(); mapArray[mapArray.length - 1][5] = 7;`
ensures `mapArray[mapArray.length - 1][5] == 7`. -/
theorem specArrayOfMappingsElement :
    ⊢ spec[Solkey.Taclets.Storage]{specArrayOfMappingsElement} := by
  sol_prove

/--
info: 'Solidity.Taclets.Storage.specArrayOfMappingsElement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms specArrayOfMappingsElement

end Solidity.Taclets.Storage

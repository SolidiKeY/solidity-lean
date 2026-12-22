import Solidity.Solkey.Taclets.StorageArrays
import Solidity.Taclets.Remaining.StorageArrayPushes.Walk

/-! The functions of `taclets/StorageArrays.sol` that push empty slots after a delete or pop
of a nested array and read them back, derived by `⊢`.  They hold, but cost `sol_prove`
too much: it does not read the leaves of the first two (past `LFml.boundsOk`), and runs
past 110 s on the third.  `Proves.of_walkCut` closes all three. -/

open Solidity
open scoped Scoped

namespace Solidity.Taclets.Remaining.StorageArrayPushes

local instance : InContract := ⟨Solkey.Taclets.StorageArrays⟩

/-- `basketsByKey[1].items` gets `5` and `6`, so `delete basketsByKey[1]` clears the two slots
the empty pushes recycle: both read `0`, and `basketsByKey[2]` keeps its `9`. -/
theorem _root_.Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.problem :=
  Proves.of_walkCut 256 none (by decide +kernel)

/-- The `pop` clears the slot the next `push()` recycles, and `delete tokensByKey[1]`, of an
array two long, the slot of the last one: each pushed `Token` reads `value == 0`. -/
theorem _root_.Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved :
    ⊢ Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.problem :=
  Proves.of_walkCut 256 none (by decide +kernel)

/-- Three pushes make `signedValues` at least three long, all that is kept of them (the cut,
behind the two premises and the three updates in front of the `delete`); so the `delete`
clears the slots `push() -= 4`, `--push()` and `push()--` recycle, and they count from `0`. -/
theorem _root_.Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved :
    ⊢ Solkey.Taclets.StorageArrays.storagePushCompoundSigned.problem :=
  Proves.of_walkCut 256 (some (5, dl!{ 3 <= signedValues.length })) (by decide +kernel)

end Solidity.Taclets.Remaining.StorageArrayPushes

/--
info: 'Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.mappingStructArrayFieldDeleteThenPushReadsZero.proved

/--
info: 'Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.mappingStructArrayPopDeletePushReadsZero.proved

/--
info: 'Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.StorageArrays.storagePushCompoundSigned.proved

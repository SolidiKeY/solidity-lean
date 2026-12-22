import Solidity.Taclets.Remaining.Cube.StorageCopy
import Solidity.Taclets.Remaining.Cube.RowCopy

/-!
# The four cube copies of `taclets/NestedArrays.sol`
-/

open Solidity
open scoped Scoped

theorem Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeStorageCopy

theorem Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved :
    ⊢ Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.problem :=
  Solidity.Taclets.Cube.cubeRowCopy

/-- info: 'Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved

/-- info: 'Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved

import Solidity.Taclets.Remaining.DynamicCube.StorageToMemory
import Solidity.Taclets.Remaining.DynamicCube.MemoryToStorage
import Solidity.Taclets.Remaining.DynamicCube.SharedRows
import Solidity.Taclets.Remaining.DynamicCube.PushNested

/-! # The copies of a dynamic cube, derived

The four functions of `taclets/NestedArrays.sol` that copy a `uint[][2][]` and that `sol_prove`
alone leaves open. What it leaves is a fact about the copy of an array of arrays, whose
elements are references, which its closers do not follow. `DynamicCube/Memory.lean` and
`DynamicCube/Storage.lean` prove those facts once for every length (a copy shows the value
copied; a write, a push and a `delete` change what they name), and
`DynamicCube/Step.lean` and `DynamicCube/Walk.lean` walk a leaf with them. -/

/--
info: 'Solkey.Taclets.NestedArrays.dynamicCubeStorageToMemoryIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.NestedArrays.dynamicCubeStorageToMemoryIsDeep.proved

/--
info: 'Solkey.Taclets.NestedArrays.dynamicCubeMemoryToStorageIsDeep.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.NestedArrays.dynamicCubeMemoryToStorageIsDeep.proved

/--
info: 'Solkey.Taclets.NestedArrays.dynamicCubeSharedMemoryRowsCopyApart.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.NestedArrays.dynamicCubeSharedMemoryRowsCopyApart.proved

/--
info: 'Solkey.Taclets.NestedArrays.dynamicCubePushCopiesNestedElement.proved' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Solkey.Taclets.NestedArrays.dynamicCubePushCopiesNestedElement.proved

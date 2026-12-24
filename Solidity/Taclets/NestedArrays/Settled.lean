import Solidity.Taclets.Common.Settled
import Solidity.Taclets.NestedArrays.Derived
import Solidity.Taclets.Remaining.FixedMatrix
import Solidity.Taclets.Remaining.Cube
import Solidity.Taclets.Remaining.DynamicCube

/-! Every obligation of `Solkey.Taclets.NestedArrays.problems` is derived (`Derived.lean`,
`Remaining/FixedMatrix.lean`, `Remaining/Cube.lean`, `Remaining/DynamicCube.lean`), none
refuted: the `NestedArrays` conjunct of `Solidity.Goals.solkeyTacletsDerived`, chained in
the order of `problems`. -/

namespace Solidity.Taclets.NestedArrays

open Solidity

theorem settled : Settled Solkey.Taclets.NestedArrays.problems [] :=
  Settled.of_covered_nil <|
    .cons_derived Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicMatrixMemoryToStorageIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicMatrixSharedMemoryRowsCopyApart.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.fixedOuterIntoDynamicOuter.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.shorterFixedOuterEmptiesDynamicRow.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.cubeStorageCopyIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.cubeRowCopyIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.cubeStorageToMemoryIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.cubeMemoryToStorageIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicCubeStorageToMemoryIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicCubeMemoryToStorageIsDeep.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicCubeSharedMemoryRowsCopyApart.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicCubeDeleteResetsEveryLevel.proved <|
    .cons_derived Solkey.Taclets.NestedArrays.dynamicCubePushCopiesNestedElement.proved <|
    .nil

/--
info: 'Solidity.Taclets.NestedArrays.settled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms settled

end Solidity.Taclets.NestedArrays

import Solidity.Taclets.Remaining.FixedMatrix

/-! # Checks for the fixed-matrix proofs

The facts the four derivations are stepped by, by name, and the axioms of the four proofs. -/

namespace Solidity.FixedMatrix.Checks

example := @MemMatrix.write
example := @MemMatrix.writeRow
example := @MemMatrix.copyMem
example := @copySt_matrix
example := @StorageMatrix.at1
example := @StorageMatrix.at2
example := @StorageMatrix.root_some
example := @StorageMatrix.write
example := @StorageMatrix.whole
example := @delete_matrix
example := @write_matrix
example := @row_strip
example := @storageMatrix_dyn

end Solidity.FixedMatrix.Checks

/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixStorageToMemoryIsDeep.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixMemoryToStorageIsDeep.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMatrixSharedMemoryRowsCopyApart.proved
/--
info: 'Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.NestedArrays.fixedMemoryMatrixIntoDynamicRows.proved

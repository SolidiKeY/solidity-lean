import Solidity.Taclets.Remaining.FixedMatrix.Storage

/-! # Checks for the fixed-matrix proofs

The facts the derivations of the fixed-matrix copies are stepped by, by name. -/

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

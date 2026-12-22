import Solidity.Taclets.Remaining.FixedMatrix.Storage

/-! # Checks for the fixed-matrix proofs

The facts the derivations of the fixed-matrix copies are stepped by, by name. -/

namespace Solidity.FixedMatrix.Checks

example := @MemMatrix.write
example := @MemMatrix.writeRow
example := @MemMatrix.copyMem
example := @copySt_matrix
example := @StorageMatrix.write
example := @StorageMatrix.whole
example := @delete_matrix
example := @write_matrix

end Solidity.FixedMatrix.Checks

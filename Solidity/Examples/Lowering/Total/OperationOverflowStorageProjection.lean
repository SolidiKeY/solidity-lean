import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageProjection

namespace Solidity.Examples.Lowering.Total.OperationOverflowStorageProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- A visible pending cell prevents materializing either kind of storage view. -/
theorem visiblePendingCellBlocksProjection {E : Source.Env} (store : StoreView E)
    (p : Source.SPath) (value : SVal E.layout (E.cellTy p)) (missing : project value = none) :
    projectStorage (store.set p (some value)) = none := by
  apply projectStorage_missing _ p
  simp only [set_cell, projectCell, missing, Option.map_none]

/-- Clearing a path projects as actual absence. The overwritten value is still
present in the raw patches and this proof says nothing about journal snapshots. -/
theorem clearingShadowsPendingCell {E : Source.Env} (store : Source.Storage E.layout E.cellTy)
    (p : Source.SPath) (value : SVal E.layout (E.cellTy p)) :
    projectStorage (((StoreView.ofStorage store).set p (some value)).set p none) =
      some (store.set p none) := by
  apply (projectStorage_exact _ _).mpr
  intro q
  by_cases same : q = p
  · subst q
    simp [set_cell, projectCell, Source.Storage.set]
  · rw [set_other _ p q same, set_other _ p q same]
    simpa only [StoreView.ofStorage, cell_original, Source.Storage.set, dif_neg same] using
      projectCell_embed (store.cell q)

end Solidity.Examples.Lowering.Total.OperationOverflowStorageProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectStorage_embed
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectStorage_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectStorage_missing
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowStorageProjection.visiblePendingCellBlocksProjection
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowStorageProjection.clearingShadowsPendingCell

import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalFootprint

namespace Solidity.Examples.Lowering.Total.OperationOverflowJournalFootprint

open Solidity.Roadmap (Address)
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- Undoing a balance update leaves an effective transient write at the same
address and an effective persistent write at a different address untouched. -/
theorem balanceUndoKeepsBothOtherStores {E : Source.Env}
    (original : Source.ExecState E.layout E.lay E.lay) (a b : Address)
    (different : b ≠ a) (p : Source.SPath)
    (value : Option (Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      E.layout (E.cellTy p))) (balance : Source.Monetary.Balance) :
    let before := ((JournalView.ofExec original).apply (.persistent b p value)).apply (.transient a p value)
    let reached := before.apply (.balance a balance)
    reached.undoOne.account a = before.account a ∧
      reached.undoOne.account b = reached.account b ∧
      reached.undoOne.transient a = reached.transient a := by
  dsimp only
  rw [undo_apply]
  exact ⟨rfl, (account_other _ (.balance a balance) b different).symm, rfl⟩

/-- The next undo is still localized after consuming a transient entry. -/
theorem accountFootprintAfterTransientUndo {E : Source.Env}
    (original : Source.ExecState E.layout E.lay E.lay) (a : Address) (p : Source.SPath)
    (value : Option (Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      E.layout (E.cellTy p))) :
    let reached := ((JournalView.ofExec original).apply (.persistent a p value)).apply (.transient a p value)
    (reached.undoN 1).UndoLocal :=
  reachable_undoN_local ((JournalReachable.original original).apply (.persistent a p value)
    |>.apply (.transient a p value)) 1

end Solidity.Examples.Lowering.Total.OperationOverflowJournalFootprint

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms reachable_undoAccount
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms reachable_undoTransient
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms reachable_undoN_local
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalFootprint.balanceUndoKeepsBothOtherStores
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalFootprint.accountFootprintAfterTransientUndo

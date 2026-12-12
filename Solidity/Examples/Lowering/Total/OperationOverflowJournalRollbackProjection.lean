import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalRollbackProjection

namespace Solidity.Examples.Lowering.Total.OperationOverflowJournalRollbackProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The inherited journal remains authoritative across any actual rollback mark. -/
theorem inheritedRollbackAndLogs {E : Source.Env} (original : Source.ExecState E.layout E.lay E.lay)
    (logs : StageLogs) (mark : Nat × Nat) :
    let staged := JournalView.ofExec original
    (projectJournal (rollbackFields staged logs mark).1, (rollbackFields staged logs mark).2) =
      (some (original.undoN (original.journal.length - mark.1)), logs.drop (logs.length - mark.2)) :=
  projectRollbackFields (JournalReachable.original original) (projectJournal_embed original) logs mark

end Solidity.Examples.Lowering.Total.OperationOverflowJournalRollbackProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournal_undoOne
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournal_undoN
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectRollbackFields
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalRollbackProjection.inheritedRollbackAndLogs

import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalEntriesProjection

namespace Solidity.Examples.Lowering.Total.OperationOverflowJournalEntriesProjection

open Solidity.Roadmap (Address)
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- An empty overlay journal retains every inherited Source entry. -/
theorem keepsInheritedEntries {E : Source.Env} (original : Source.ExecState E.layout E.lay E.lay) :
    projectJournalEntries original [] = some original.journal := rfl

/-- Clearing a current cell cannot erase the pending value an actual undo
would restore from the saved account. This blocks journal projection. -/
theorem pendingSavedCellBlocksJournal {E : Source.Env} (original : Source.ExecState E.layout E.lay E.lay)
    (a : Address) (p : Source.SPath)
    (value : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      E.layout (E.cellTy p)) (missing : project value = none) :
    let before := (JournalView.ofExec original).apply (.persistent a p (some value))
    let reached := before.apply (.persistent a p none)
    projectJournalEntries reached.backing reached.undo = none := by
  let before := (JournalView.ofExec original).apply (.persistent a p (some value))
  change ((projectAccountView (before.account a)).map (Source.Entry.account a)).bind
    (fun entry => (projectJournalEntries before.backing before.undo).map (entry :: ·)) = none
  have saved := persistent_account (JournalView.ofExec original) a p (some value)
  change before.account a = _ at saved
  rw [saved]
  have absent : projectStorage (((JournalView.ofExec original).account a).storage.set p (some value)) = none := by
    apply projectStorage_missing _ p
    simp only [set_cell, projectCell, missing, Option.map_none]
  simp [projectAccountView, absent]

end Solidity.Examples.Lowering.Total.OperationOverflowJournalEntriesProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectAccountView_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournalEntry_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournalEntries_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournalEntries_length
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalEntriesProjection.keepsInheritedEntries
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalEntriesProjection.pendingSavedCellBlocksJournal

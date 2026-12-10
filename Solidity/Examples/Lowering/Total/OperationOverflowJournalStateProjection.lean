import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalStateProjection

namespace Solidity.Examples.Lowering.Total.OperationOverflowJournalStateProjection

open Solidity.Roadmap (Address)
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- An unchanged Source journal retains the complete world and transient table. -/
theorem projectsOriginalState {E : Source.Env} (original : Source.ExecState E.layout E.lay E.lay) :
    projectJournal (.ofExec original) = some original := projectJournal_embed original

/-- A pending visible persistent value blocks projection of the entire journal state. -/
theorem pendingAccountBlocksProjection {E : Source.Env} (original : Source.ExecState E.layout E.lay E.lay)
    (a : Address) (p : Source.SPath)
    (value : Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.SVal
      E.layout (E.cellTy p)) (missing : project value = none) :
    projectJournal ((JournalView.ofExec original).apply (.persistent a p (some value))) = none := by
  apply projectJournal_missingAccount _ a
  rw [persistent_account]
  have absent : projectStorage (((JournalView.ofExec original).account a).storage.set p (some value)) = none := by
    apply projectStorage_missing _ p
    simp only [set_cell, projectCell, missing, Option.map_none]
  simp [projectAccountView, absent]

end Solidity.Examples.Lowering.Total.OperationOverflowJournalStateProjection

open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectWorld_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectTransients_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournal_exact
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate in
#print axioms projectJournal_embed
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowJournalStateProjection.pendingAccountBlocksProjection

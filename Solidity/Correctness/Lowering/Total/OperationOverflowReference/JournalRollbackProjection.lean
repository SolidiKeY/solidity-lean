import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalStateProjection
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalFootprint

/-! Project actual reached journal rollback to Source's exact undo sequence. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env}

/-- The projections of the current state and each saved entry determine the
projection of the reached undo result, including every untouched address. -/
theorem projectJournal_undoOne {staged : JournalView E}
    {ordinary : Source.ExecState E.layout E.lay E.lay} (reached : JournalReachable staged)
    (projected : projectJournal staged = some ordinary) :
    projectJournal staged.undoOne = some ordinary.undo := by
  cases undo : staged.undo with
  | nil =>
    have same : staged = JournalView.ofExec staged.backing := by
      obtain ⟨accounts, transients⟩ := reachable_empty_tables reached undo
      cases staged
      simp_all [JournalView.ofExec]
    rw [same, projectJournal_embed] at projected
    have equal := Option.some.inj projected
    rw [reachable_inherited_undo reached undo, projectJournal_embed, ← equal]
  | cons entry tail =>
    have represented := (projectJournal_exact staged ordinary).mp projected
    cases ordinaryUndo : ordinary.journal with
    | nil =>
      have impossible : False := by
        simpa only [undo, ordinaryUndo, JournalEntriesRep] using represented.2.2
      exact False.elim impossible
    | cons old earlier =>
      have journal : JournalEntryRep staged.backing entry old ∧
          JournalEntriesRep staged.backing tail earlier := by
        simpa only [undo, ordinaryUndo, JournalEntriesRep] using represented.2.2
      cases entry with
      | accounts a saved =>
        cases old with
        | transient _ _ => exact False.elim journal.1
        | account b oldAccount =>
          obtain ⟨equalAddress, restored⟩ := journal.1
          subst b
          have fields := reachable_undoAccount reached a saved tail undo
          apply (projectJournal_exact _ _).mpr
          refine ⟨?_, ?_, ?_⟩
          · intro b
            rw [fields.1 b]
            simp only [Source.ExecState.undo, ordinaryUndo]
            by_cases addressed : b = a
            · subst b
              simpa only [if_pos rfl, Source.World.set_get] using restored
            · rw [if_neg addressed, Source.World.set_other _ addressed]
              exact represented.1 b
          · intro b
            simpa only [fields.2.1 b, Source.ExecState.undo, ordinaryUndo] using represented.2.1 b
          · simpa only [fields.2.2.1, fields.2.2.2, Source.ExecState.undo, ordinaryUndo] using journal.2
      | transients a saved =>
        cases old with
        | account _ _ => exact False.elim journal.1
        | transient b oldStore =>
          obtain ⟨equalAddress, restored⟩ := journal.1
          subst b
          have fields := reachable_undoTransient reached a saved tail undo
          apply (projectJournal_exact _ _).mpr
          refine ⟨?_, ?_, ?_⟩
          · intro b
            simpa only [fields.1 b, Source.ExecState.undo, ordinaryUndo] using represented.1 b
          · intro b
            rw [fields.2.1 b]
            simp only [Source.ExecState.undo, ordinaryUndo]
            by_cases addressed : b = a
            · subst b
              simpa [Source.Transient.set] using restored
            · simpa only [if_neg addressed, Source.Transient.set, dif_neg addressed] using represented.2.1 b
          · simpa only [fields.2.2.1, fields.2.2.2, Source.ExecState.undo, ordinaryUndo] using journal.2

theorem projectJournal_undoN {staged : JournalView E}
    {ordinary : Source.ExecState E.layout E.lay E.lay} (reached : JournalReachable staged)
    (projected : projectJournal staged = some ordinary) (n : Nat) :
    projectJournal (staged.undoN n) = some (ordinary.undoN n) := by
  induction n generalizing staged ordinary with
  | zero => exact projected
  | succ n ih =>
    exact ih (reachable_undo reached) (projectJournal_undoOne reached projected)

/-- Use the exact Source subtraction convention for both journal and log marks. -/
theorem projectRollbackFields {staged : JournalView E}
    {ordinary : Source.ExecState E.layout E.lay E.lay} (reached : JournalReachable staged)
    (projected : projectJournal staged = some ordinary) (logs : StageLogs) (mark : Nat × Nat) :
    (projectJournal (rollbackFields staged logs mark).1, (rollbackFields staged logs mark).2) =
      (some (ordinary.undoN (ordinary.journal.length - mark.1)), logs.drop (logs.length - mark.2)) := by
  have represented := (projectJournal_exact staged ordinary).mp projected
  have sourceLength := projectJournalEntries_length staged.backing staged.undo ordinary.journal
    ((projectJournalEntries_exact _ _ _).mpr represented.2.2)
  change (projectJournal (staged.undoN (staged.journalLength - mark.1)), logs.drop (logs.length - mark.2)) = _
  rw [show staged.journalLength = ordinary.journal.length from sourceLength.symm, projectJournal_undoN reached projected]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StateCore
import Solidity.Source.Eval

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.StateCore
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (l : Locals E.layout Γ) (s : St E) :
    (StateCore.ofSource l s).originalSnapshot = ⟨Γ, l, s⟩ := core_original_snapshot l s

example (E : Env) (l : Locals E.layout Γ) (s : St E) :
    (StateCore.ofSource l s).journal = .ofExec s.ex ∧
      (StateCore.ofSource l s).spaces = .ofHeap s.heap := core_original_views l s

example (E : Env) (s : StateCore E Γ) (j : JournalView E) :
    (s.setJournal j).journal = j := core_journal_set s j

example (E : Env) (s : StateCore E Γ) : s.setJournal s.journal = s := core_journal_self s

example (E : Env) (s : StateCore E Γ) (h : HeapSpaces E) :
    (s.setSpaces h).spaces = h := core_spaces_set s h

example (E : Env) (s : StateCore E Γ) : s.setSpaces s.spaces = s := core_spaces_self s

example (E : Env) (s : StateCore E Γ) (j : JournalView E) (h : HeapSpaces E) :
    (s.setJournal j).setSpaces h = (s.setSpaces h).setJournal j := core_updates_commute s j h

example (E : Env) (s : StateCore E Γ) (j : JournalView E) :
    (s.setJournal j).originalSnapshot = s.originalSnapshot ∧
      (s.setJournal j).active = s.active ∧ (s.setJournal j).suspended = s.suspended ∧
      (s.setJournal j).fnLocals = s.fnLocals ∧ (s.setJournal j).spaces = s.spaces ∧
      (s.setJournal j).nextInvocation = s.nextInvocation := core_journal_retained s j

example (E : Env) (s : StateCore E Γ) (h : HeapSpaces E) :
    (s.setSpaces h).originalSnapshot = s.originalSnapshot ∧
      (s.setSpaces h).backing = s.backing ∧ (s.setSpaces h).active = s.active ∧
      (s.setSpaces h).suspended = s.suspended ∧ (s.setSpaces h).fnLocals = s.fnLocals ∧
      (s.setSpaces h).journal = s.journal ∧ (s.setSpaces h).nextInvocation = s.nextInvocation :=
  core_spaces_retained s h

example (E : Env) (s : StateCore E Γ) (mark : Nat × Nat) :
    ((s.rollback mark).journal, (s.rollback mark).backing.logs) =
      rollbackFields s.journal s.backing.logs mark := core_rollback_fields s mark

example (E : Env) (s : StateCore E Γ) (mark : Nat × Nat) :
    s.rollback mark =
      { s with
        backing := { s.backing with
          ex := (s.journal.rollback mark.1).backing
          logs := s.backing.logs.drop (s.backing.logs.length - mark.2) }
        accounts := (s.journal.rollback mark.1).accounts,
        transients := (s.journal.rollback mark.1).transients,
        undo := (s.journal.rollback mark.1).undo } := core_rollback_exact s mark

example (E : Env) (l : Locals E.layout Γ) (s : St E) (mark : Nat × Nat) :
    (StateCore.ofSource l s).rollback mark =
      { StateCore.ofSource l { s with
          ex := s.ex.undoN (s.ex.journal.length - mark.1)
          logs := s.logs.drop (s.logs.length - mark.2) } with
        originalSnapshot := ⟨Γ, l, s⟩ } := core_rollback_original l s mark

/-- Compare with the actual Source helper, preserving the entry snapshot independently. -/
example (E : Env) (l : Locals E.layout Γ) (s : St E) (m : Nat × Nat × Heap E.layout) :
    let result := (Source.rollbackTo m : EM E Γ Unit).run (l, s)
    (StateCore.ofSource l s).rollback (m.1, m.2.1) =
      { StateCore.ofSource result.2.1 result.2.2 with originalSnapshot := ⟨Γ, l, s⟩ } :=
  core_rollback_original l s (m.1, m.2.1)

/-- Heap installation is not undone by journal rollback; the resource cursor is retained too. -/
example (E : Env) (s : StateCore E Γ) (h : HeapSpaces E) (mark : Nat × Nat) :
    ((s.setSpaces h).rollback mark).spaces = h ∧
      ((s.setSpaces h).rollback mark).backing.resource = s.backing.resource ∧
      ((s.setSpaces h).rollback mark).originalSnapshot = s.originalSnapshot := ⟨rfl, rfl, rfl⟩

/-- Pending captures survive journal rollback without narrowing or consulting backing locals. -/
example (E : Env) (s : StateCore E Γ) (mark : Nat × Nat) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal E.layout (.int t) := .wideInt false (.int 256 (by decide))
    let reached := { s with active := s.active.capture v }
    (reached.rollback mark).active.captures.values.get .here = v ∧
      (reached.rollback mark).fnLocals = s.fnLocals := ⟨rfl, rfl⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.StateCore

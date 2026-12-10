import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageUpdates

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.StorageUpdates
open Solidity.Source
open Solidity.Roadmap (Address)
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (s : StoreView E) (p q : SPath) (h : q ≠ p)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    (s.set p v).cell p = v ∧ (s.set p v).cell q = s.cell q :=
  ⟨set_cell s p v, set_other s p q h v⟩

example (E : Env) (s : Storage E.layout E.cellTy) (p q : SPath)
    (v : Option (Val E.layout (E.cellTy p))) :
    ((StoreView.ofStorage s).set p (v.map embed)).cell q = ((s.set p v).cell q).map embed :=
  set_original_cell s p q v

/-- Even clearing and same-value updates append an undo entry; backing stays exact. -/
example (E : Env) (s : JournalView E) (op : StorageOp E) :
    (s.apply op).undoOne = s ∧ (s.apply op).backing = s.backing ∧
      (s.apply op).journalLength = s.journalLength + 1 :=
  ⟨Candidate.undo_apply s op, backing_apply s op, Candidate.journal_apply s op⟩

/-- Mixed account/transient updates unwind in their actual reverse order. -/
example (E : Env) (s : JournalView E) (a : Address) (p : SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    (((s.apply (.persistent a p v)).apply (.transient a p none)).undoOne).undoOne = s := by
  rw [Candidate.undo_apply, Candidate.undo_apply]

example (E : Env) (s : ExecState E.layout E.lay E.lay) (a : Address) :
    (JournalView.ofExec s).undoOne = .ofExec s.undo ∧
    (JournalView.ofExec s).account a = .ofAccount (s.world.accounts a) ∧
    (JournalView.ofExec s).transient a = .ofStorage (s.transient.cells a) :=
  ⟨undo_original s, account_original s a, transient_original s a⟩

/-- Clearing updates storage alone, retaining all other effective account fields. -/
example (E : Env) (s : JournalView E) (a : Address) (p : SPath) :
    (s.apply (.persistent a p none)).account a =
      { s.account a with storage := (s.account a).storage.set p none } ∧
    (s.apply (.persistent a p none)).transient a = s.transient a :=
  ⟨persistent_account s a p none, rfl⟩

example (E : Env) (s : JournalView E) (a : Address) (p : SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    (s.apply (.transient a p v)).transient a = (s.transient a).set p v ∧
    (s.apply (.transient a p v)).account a = s.account a :=
  ⟨transient_store s a p v, rfl⟩

example (E : Env) (s : JournalView E) (a : Address) (n : Monetary.Balance) :
    (s.apply (.balance a n)).account a = { s.account a with balance := n } :=
  balance_account s a n

example (E : Env) (s : JournalView E) (op : StorageOp E) (b : Address)
    (h : b ≠ op.address) :
    (s.apply op).account b = s.account b ∧ (s.apply op).transient b = s.transient b :=
  ⟨account_other s op b h, transient_other s op b h⟩

/-- Snapshot identity is retained even when the effective balance is unchanged. -/
example (E : Env) (s : JournalView E) (a : Address) :
    (s.apply (.balance a (s.account a).balance)).undo = .accounts a s.accounts :: s.undo := rfl

/-- New overlay undo is consumed before inherited Source journal entries. -/
example (E : Env) (s : ExecState E.layout E.lay E.lay) (op : StorageOp E) :
    (((JournalView.ofExec s).apply op).undoOne).undoOne = .ofExec s.undo := by
  rw [Candidate.undo_apply, undo_original]

example (E : Env) (s : ExecState E.layout E.lay E.lay) (op : StorageOp E) :
    JournalReachable ((JournalView.ofExec s).apply op).undoOne :=
  reachable_undo (.apply (.original s) op)

/-- Empty overlay history on a derived local state exposes the exact inherited undo. -/
example (E : Env) (s : JournalView E) (h : JournalReachable s) (empty : s.undo = []) :
    s.accounts = [] ∧ s.transients = [] ∧ s.undoOne = .ofExec s.backing.undo :=
  let ⟨ha, ht⟩ := reachable_empty_tables h empty
  ⟨ha, ht, reachable_inherited_undo h empty⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.StorageUpdates

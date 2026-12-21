import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Rollback

/-! A reached overlay journal entry restores one address in one table. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

open Solidity.Roadmap (Address)
variable {E : Source.Env}

/-- Effective lookups outside the address and table named by a pending undo entry. -/
def JournalView.UndoLocal (s : JournalView E) : Prop :=
  match s.undo with
  | [] => True
  | .accounts a _ :: _ =>
      (∀ b, b ≠ a → s.undoOne.account b = s.account b) ∧
      (∀ b, s.undoOne.transient b = s.transient b)
  | .transients a _ :: _ =>
      (∀ b, s.undoOne.account b = s.account b) ∧
      (∀ b, b ≠ a → s.undoOne.transient b = s.transient b)

/-- Reachability follows the actual overlay operations. The older tables saved
in arbitrary raw values need not have this single-address property. -/
theorem reachable_undoLocal {s : JournalView E} (reached : JournalReachable s) : s.UndoLocal := by
  cases reached with
  | original _ => trivial
  | @apply before _ op =>
    cases op with
    | persistent a p v =>
      let op : StorageOp E := .persistent a p v
      change (∀ b, b ≠ a → (before.apply op).undoOne.account b = (before.apply op).account b) ∧
        (∀ b, (before.apply op).undoOne.transient b = (before.apply op).transient b)
      rw [undo_apply]
      exact ⟨fun b hb => (account_other before op b hb).symm, fun _ => rfl⟩
    | transient a p v =>
      let op : StorageOp E := .transient a p v
      change (∀ b, (before.apply op).undoOne.account b = (before.apply op).account b) ∧
        (∀ b, b ≠ a → (before.apply op).undoOne.transient b = (before.apply op).transient b)
      rw [undo_apply]
      exact ⟨fun _ => rfl, fun b hb => (transient_other before op b hb).symm⟩
    | balance a n =>
      let op : StorageOp E := .balance a n
      change (∀ b, b ≠ a → (before.apply op).undoOne.account b = (before.apply op).account b) ∧
        (∀ b, (before.apply op).undoOne.transient b = (before.apply op).transient b)
      rw [undo_apply]
      exact ⟨fun b hb => (account_other before op b hb).symm, fun _ => rfl⟩

/-- The restored account is read from the exact saved table and original backing.
Every other effective account and every transient store are retained. -/
theorem reachable_undoAccount {s : JournalView E} (reached : JournalReachable s)
    (a : Address) (old : Accounts E) (tail : List (OverlayUndo E))
    (entry : s.undo = .accounts a old :: tail) :
    (∀ b, s.undoOne.account b = if b = a then
      (lookupAddress a old).getD (.ofAccount (s.backing.world.accounts a)) else s.account b) ∧
    (∀ b, s.undoOne.transient b = s.transient b) ∧
    s.undoOne.backing = s.backing ∧ s.undoOne.undo = tail := by
  have outside := reachable_undoLocal reached
  rw [JournalView.UndoLocal, entry] at outside
  refine ⟨?_, outside.2, ?_, ?_⟩
  · intro b
    by_cases atAddress : b = a
    · subst b
      simp [JournalView.undoOne, JournalView.account, entry]
    · simpa only [if_neg atAddress] using outside.1 b atAddress
  · simp only [JournalView.undoOne, entry]
  · simp only [JournalView.undoOne, entry]

/-- The restored transient store is read from its exact saved table.
Every persistent account and every other transient store are retained. -/
theorem reachable_undoTransient {s : JournalView E} (reached : JournalReachable s)
    (a : Address) (old : Transients E) (tail : List (OverlayUndo E))
    (entry : s.undo = .transients a old :: tail) :
    (∀ b, s.undoOne.account b = s.account b) ∧
    (∀ b, s.undoOne.transient b = if b = a then
      (lookupAddress a old).getD (.ofStorage (s.backing.transient.cells a)) else s.transient b) ∧
    s.undoOne.backing = s.backing ∧ s.undoOne.undo = tail := by
  have outside := reachable_undoLocal reached
  rw [JournalView.UndoLocal, entry] at outside
  refine ⟨outside.1, ?_, ?_, ?_⟩
  · intro b
    by_cases atAddress : b = a
    · subst b
      simp [JournalView.undoOne, JournalView.transient, entry]
    · simpa only [if_neg atAddress] using outside.2 b atAddress
  · simp only [JournalView.undoOne, entry]
  · simp only [JournalView.undoOne, entry]

/-- Each prefix of the actual rollback has a correctly scoped next undo entry. -/
theorem reachable_undoN_local {s : JournalView E} (reached : JournalReachable s) (n : Nat) :
    (s.undoN n).UndoLocal := reachable_undoLocal (reachable_undoN reached n)

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

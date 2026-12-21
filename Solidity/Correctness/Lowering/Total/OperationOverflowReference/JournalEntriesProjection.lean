import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageProjection

/-! Project saved undo values and retain the original Source journal tail. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

open Solidity.Roadmap (Address)
variable {E : Source.Env}

def projectAccountView (staged : AccountView E) : Option (Source.Account E.layout E.cellTy) :=
  (projectStorage staged.storage).map fun storage => ⟨staged.balance, staged.nonce, staged.code, storage⟩

def AccountViewRep (staged : AccountView E) (ordinary : Source.Account E.layout E.cellTy) : Prop :=
  staged.balance = ordinary.balance ∧ staged.nonce = ordinary.nonce ∧ staged.code = ordinary.code ∧
    StorageRep staged.storage ordinary.storage

theorem projectAccountView_exact (staged : AccountView E) (ordinary : Source.Account E.layout E.cellTy) :
    projectAccountView staged = some ordinary ↔ AccountViewRep staged ordinary := by
  constructor
  · intro projected
    obtain ⟨storage, hs, equal⟩ := Option.map_eq_some_iff.mp projected
    subst ordinary
    exact ⟨rfl, rfl, rfl, (projectStorage_exact _ _).mp hs⟩
  · rintro ⟨balance, nonce, code, storage⟩
    rw [projectAccountView, (projectStorage_exact _ _).mpr storage, Option.map_some]
    cases ordinary
    simp_all

theorem projectAccountView_embed (ordinary : Source.Account E.layout E.cellTy) :
    projectAccountView (AccountView.ofAccount ordinary) = some ordinary := by
  cases ordinary
  simp only [projectAccountView, AccountView.ofAccount, projectStorage_embed, Option.map_some]

private abbrev SourceEntry (E : Source.Env) := Source.Entry E.layout E.lay E.lay
private abbrev SourceJournal (E : Source.Env) := Source.ExecState E.layout E.lay E.lay

private def savedAccount (base : SourceJournal E) (a : Address) (old : Accounts E) : AccountView E :=
  (lookupAddress a old).getD (.ofAccount (base.world.accounts a))

private def savedTransient (base : SourceJournal E) (a : Address) (old : Transients E) : StoreView E :=
  (lookupAddress a old).getD (.ofStorage (base.transient.cells a))

/-- Read the original value at this undo entry's address from its own snapshot. -/
def projectJournalEntry (base : SourceJournal E) : OverlayUndo E → Option (SourceEntry E)
  | .accounts a old => (projectAccountView (savedAccount base a old)).map (.account a)
  | .transients a old => (projectStorage (savedTransient base a old)).map (.transient a)

def JournalEntryRep (base : SourceJournal E) : OverlayUndo E → SourceEntry E → Prop
  | .accounts a old, .account b ordinary => a = b ∧ AccountViewRep (savedAccount base a old) ordinary
  | .transients a old, .transient b ordinary => a = b ∧ StorageRep (savedTransient base a old) ordinary
  | _, _ => False

theorem projectJournalEntry_exact (base : SourceJournal E) (staged : OverlayUndo E)
    (ordinary : SourceEntry E) : projectJournalEntry base staged = some ordinary ↔
    JournalEntryRep base staged ordinary := by
  cases staged <;> cases ordinary <;>
    simp [projectJournalEntry, JournalEntryRep, Option.map_eq_some_iff, projectAccountView_exact,
      projectStorage_exact, and_comm]
  all_goals
    constructor
    · rintro ⟨_, ⟨address, rfl⟩, related⟩
      exact ⟨address, related⟩
    · rintro ⟨address, related⟩
      exact ⟨_, ⟨address, rfl⟩, related⟩

/-- Preserve newest-first order and append the unchanged inherited Source journal. -/
def projectJournalEntries (base : SourceJournal E) : List (OverlayUndo E) → Option (List (SourceEntry E))
  | [] => some base.journal
  | entry :: entries =>
      (projectJournalEntry base entry).bind fun projected =>
        (projectJournalEntries base entries).map (projected :: ·)

def JournalEntriesRep (base : SourceJournal E) : List (OverlayUndo E) → List (SourceEntry E) → Prop
  | [], ordinary => base.journal = ordinary
  | _ :: _, [] => False
  | staged :: earlier, ordinary :: tail =>
      JournalEntryRep base staged ordinary ∧ JournalEntriesRep base earlier tail

theorem projectJournalEntries_exact (base : SourceJournal E) (staged : List (OverlayUndo E))
    (ordinary : List (SourceEntry E)) : projectJournalEntries base staged = some ordinary ↔
    JournalEntriesRep base staged ordinary := by
  induction staged generalizing ordinary with
  | nil => simp only [projectJournalEntries, Option.some.injEq, JournalEntriesRep]
  | cons entry entries ih =>
    cases he : projectJournalEntry base entry <;> cases ht : projectJournalEntries base entries <;>
      cases ordinary <;> simp [projectJournalEntries, JournalEntriesRep, he, ht,
        ← projectJournalEntry_exact, ← ih]

theorem projectJournalEntries_length (base : SourceJournal E) (staged : List (OverlayUndo E))
    (ordinary : List (SourceEntry E)) (projected : projectJournalEntries base staged = some ordinary) :
    ordinary.length = staged.length + base.journal.length := by
  have related := (projectJournalEntries_exact base staged ordinary).mp projected
  clear projected
  induction staged generalizing ordinary with
  | nil =>
    change base.journal = ordinary at related
    subst ordinary
    simp
  | cons entry entries ih =>
    cases ordinary with
    | nil => exact False.elim related
    | cons first rest =>
      have tail := ih rest related.2
      simp only [List.length_cons]
      omega

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

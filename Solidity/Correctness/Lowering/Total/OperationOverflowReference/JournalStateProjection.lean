import Solidity.Correctness.Lowering.Total.OperationOverflowReference.JournalEntriesProjection

/-! Project the complete current world, transient stores and addressed undo entries. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

open Solidity.Roadmap (Address)
variable {E : Source.Env}

private theorem lookupAddress_absent (a : Address) (entries : List (Address × α))
    (absent : a ∉ entries.map Prod.fst) : lookupAddress a entries = none := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨b, value⟩ := entry
    have different : b ≠ a := by
      intro equal
      subst b
      exact absent (by simp)
    simp only [lookupAddress, if_neg different]
    exact ih (fun inTail => absent (by simp [inTail]))

/-- Only overlaid addresses can fail. The other lookups come from the backing table. -/
private def projectAddressTable (lookup : Address → Option α) (backing : Address → α)
    (addresses : List Address) : Option (Address → α) :=
  if addresses.all (fun a => (lookup a).isSome) then
    some (fun a => (lookup a).getD (backing a))
  else none

private theorem projectAddressTable_exact (lookup : Address → Option α) (backing : Address → α)
    (addresses : List Address) (outside : ∀ a ∉ addresses, lookup a = some (backing a))
    (table : Address → α) : projectAddressTable lookup backing addresses = some table ↔
    ∀ a, lookup a = some (table a) := by
  constructor
  · intro projected
    by_cases checked : addresses.all (fun a => (lookup a).isSome) = true
    · have eq : (fun a => (lookup a).getD (backing a)) = table := Option.some.inj (by
        simpa [projectAddressTable, checked] using projected)
      subst table
      intro a
      by_cases overlaid : a ∈ addresses
      · have someValue := (List.all_eq_true.mp checked) a overlaid
        cases result : lookup a with
        | none => simp [result] at someValue
        | some value => simp only [result, Option.getD_some]
      · simp only [outside a overlaid, Option.getD_some]
    · simp [projectAddressTable, checked] at projected
  · intro pointwise
    have checked : addresses.all (fun a => (lookup a).isSome) = true :=
      List.all_eq_true.mpr (fun a _ => by simp only [pointwise a, Option.isSome_some])
    rw [projectAddressTable, if_pos checked]
    apply congrArg some
    funext a
    simp only [pointwise a, Option.getD_some]

private abbrev SourceWorld (E : Source.Env) := Source.World E.layout E.lay
private abbrev SourceTransient (E : Source.Env) := Source.Transient E.layout E.lay
private abbrev SourceJournal (E : Source.Env) := Source.ExecState E.layout E.lay E.lay

private theorem accountOutside (s : JournalView E) (a : Address) (outside : a ∉ s.accounts.map Prod.fst) :
    projectAccountView (s.account a) = some (s.backing.world.accounts a) := by
  simp only [JournalView.account, lookupAddress_absent a s.accounts outside, Option.getD_none,
    projectAccountView_embed]

private theorem transientOutside (s : JournalView E) (a : Address)
    (outside : a ∉ s.transients.map Prod.fst) :
    projectStorage (s.transient a) = some (s.backing.transient.cells a) := by
  simp only [JournalView.transient, lookupAddress_absent a s.transients outside, Option.getD_none,
    projectStorage_embed]

def projectWorld (s : JournalView E) : Option (SourceWorld E) :=
  (projectAddressTable (fun a => projectAccountView (s.account a)) s.backing.world.accounts
    (s.accounts.map Prod.fst)).map Source.World.mk

def projectTransients (s : JournalView E) : Option (SourceTransient E) :=
  (projectAddressTable (fun a => projectStorage (s.transient a)) s.backing.transient.cells
    (s.transients.map Prod.fst)).map Source.Transient.mk

theorem projectWorld_exact (staged : JournalView E) (ordinary : SourceWorld E) :
    projectWorld staged = some ordinary ↔ ∀ a, AccountViewRep (staged.account a) (ordinary.accounts a) := by
  constructor
  · intro projected
    obtain ⟨table, checked, rfl⟩ := Option.map_eq_some_iff.mp projected
    intro a
    apply (projectAccountView_exact _ _).mp
    exact (projectAddressTable_exact _ _ _ (accountOutside staged) table).mp checked a
  · intro represented
    apply Option.map_eq_some_iff.mpr
    refine ⟨ordinary.accounts, (projectAddressTable_exact _ _ _ (accountOutside staged) _).mpr
      (fun a => (projectAccountView_exact _ _).mpr (represented a)), ?_⟩
    cases ordinary
    rfl

theorem projectTransients_exact (staged : JournalView E) (ordinary : SourceTransient E) :
    projectTransients staged = some ordinary ↔ ∀ a, StorageRep (staged.transient a) (ordinary.cells a) := by
  constructor
  · intro projected
    obtain ⟨table, checked, rfl⟩ := Option.map_eq_some_iff.mp projected
    intro a
    apply (projectStorage_exact _ _).mp
    exact (projectAddressTable_exact _ _ _ (transientOutside staged) table).mp checked a
  · intro represented
    apply Option.map_eq_some_iff.mpr
    refine ⟨ordinary.cells, (projectAddressTable_exact _ _ _ (transientOutside staged) _).mpr
      (fun a => (projectStorage_exact _ _).mpr (represented a)), ?_⟩
    cases ordinary
    rfl

def JournalViewRep (staged : JournalView E) (ordinary : SourceJournal E) : Prop :=
  (∀ a, AccountViewRep (staged.account a) (ordinary.world.accounts a)) ∧
  (∀ a, StorageRep (staged.transient a) (ordinary.transient.cells a)) ∧
  JournalEntriesRep staged.backing staged.undo ordinary.journal

/-- Materialize all current effective lookups and all addressed saved undo values. -/
def projectJournal (staged : JournalView E) : Option (SourceJournal E) :=
  (projectWorld staged).bind fun world =>
    (projectTransients staged).bind fun transient =>
      (projectJournalEntries staged.backing staged.undo).map fun entries => ⟨world, transient, entries⟩

theorem projectJournal_exact (staged : JournalView E) (ordinary : SourceJournal E) :
    projectJournal staged = some ordinary ↔ JournalViewRep staged ordinary := by
  constructor
  · intro projected
    cases world : projectWorld staged with
    | none => simp [projectJournal, world] at projected
    | some w =>
      cases transient : projectTransients staged with
      | none => simp [projectJournal, world, transient] at projected
      | some t =>
        cases entries : projectJournalEntries staged.backing staged.undo with
        | none => simp [projectJournal, world, transient, entries] at projected
        | some j =>
          have equal : (⟨w, t, j⟩ : SourceJournal E) = ordinary := Option.some.inj (by
            simpa only [projectJournal, world, transient, entries, Option.bind_some, Option.map_some]
              using projected)
          subst ordinary
          exact ⟨(projectWorld_exact _ _).mp world, (projectTransients_exact _ _).mp transient,
            (projectJournalEntries_exact _ _ _).mp entries⟩
  · rintro ⟨world, transient, entries⟩
    rw [projectJournal, (projectWorld_exact _ _).mpr world, (projectTransients_exact _ _).mpr transient,
      (projectJournalEntries_exact _ _ _).mpr entries]
    cases ordinary
    rfl

theorem projectJournal_embed (ordinary : SourceJournal E) : projectJournal (.ofExec ordinary) = some ordinary := by
  apply (projectJournal_exact _ _).mpr
  refine ⟨?_, ?_, rfl⟩
  · intro a
    apply (projectAccountView_exact _ _).mp
    rw [account_original, projectAccountView_embed]
  · intro a
    apply (projectStorage_exact _ _).mp
    rw [transient_original, projectStorage_embed]

theorem projectJournal_missingAccount (staged : JournalView E) (a : Address)
    (missing : projectAccountView (staged.account a) = none) : projectJournal staged = none := by
  cases projected : projectJournal staged with
  | none => rfl
  | some journal =>
    have represented := (projectJournal_exact staged journal).mp projected
    have exactAccount := (projectAccountView_exact _ _).mpr (represented.1 a)
    rw [missing] at exactAccount
    cases exactAccount

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

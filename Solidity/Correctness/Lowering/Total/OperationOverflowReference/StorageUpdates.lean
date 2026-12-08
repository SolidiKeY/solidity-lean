import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ReadViews

/-! Typed storage patches and account/transient table snapshots; no EM dispatch claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Roadmap (Address)
variable {E : Source.Env}

def StoreView.ofStorage (s : Source.Storage E.layout E.cellTy) : StoreView E := ⟨s, []⟩

def StoreView.set (s : StoreView E) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) : StoreView E :=
  { s with patches := ⟨p, v⟩ :: s.patches }

theorem set_cell (s : StoreView E) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) : (s.set p v).cell p = v :=
  cell_head s.base p v s.patches

theorem set_other (s : StoreView E) (p q : Source.SPath) (h : q ≠ p)
    (v : Option (SVal E.layout (E.cellTy p))) : (s.set p v).cell q = s.cell q := by
  simp only [StoreView.set, StoreView.cell, lookupPatch_other q p (Ne.symm h)]

theorem set_original_cell (s : Source.Storage E.layout E.cellTy) (p q : Source.SPath)
    (v : Option (Source.Val E.layout (E.cellTy p))) :
    ((StoreView.ofStorage s).set p (v.map embed)).cell q = ((s.set p v).cell q).map embed := by
  by_cases h : q = p
  · subst q
    rw [set_cell]
    simp only [Source.Storage.set, dite_true]
  · rw [set_other _ p q h]
    simp only [StoreView.ofStorage, cell_original, Source.Storage.set, dif_neg h]

structure AccountView (E : Source.Env) where
  balance : Source.Monetary.Balance
  nonce : Nat
  code : Option Nat
  storage : StoreView E

def AccountView.ofAccount (a : Source.Account E.layout E.cellTy) : AccountView E :=
  ⟨a.balance, a.nonce, a.code, .ofStorage a.storage⟩

abbrev Accounts (E : Source.Env) := List (Address × AccountView E)
abbrev Transients (E : Source.Env) := List (Address × StoreView E)

def lookupAddress (a : Address) : List (Address × α) → Option α
  | [] => none
  | (b, x) :: rest => if b = a then some x else lookupAddress a rest

inductive OverlayUndo (E : Source.Env) where
  | accounts : Address → Accounts E → OverlayUndo E
  | transients : Address → Transients E → OverlayUndo E

structure JournalView (E : Source.Env) where
  backing : Source.ExecState E.layout E.lay E.lay
  accounts : Accounts E
  transients : Transients E
  undo : List (OverlayUndo E)

def JournalView.ofExec (s : Source.ExecState E.layout E.lay E.lay) : JournalView E :=
  ⟨s, [], [], []⟩

def JournalView.account (s : JournalView E) (a : Address) : AccountView E :=
  (lookupAddress a s.accounts).getD (.ofAccount (s.backing.world.accounts a))

def JournalView.transient (s : JournalView E) (a : Address) : StoreView E :=
  (lookupAddress a s.transients).getD (.ofStorage (s.backing.transient.cells a))

/-- Inputs contain evaluated values, never arbitrary account update functions. -/
inductive StorageOp (E : Source.Env) where
  | persistent (a : Address) (p : Source.SPath) :
      Option (SVal E.layout (E.cellTy p)) → StorageOp E
  | transient (a : Address) (p : Source.SPath) :
      Option (SVal E.layout (E.cellTy p)) → StorageOp E
  | balance : Address → Source.Monetary.Balance → StorageOp E

def StorageOp.address : StorageOp E → Address
  | .persistent a _ _ | .transient a _ _ | .balance a _ => a

def JournalView.apply (s : JournalView E) : StorageOp E → JournalView E
  | .persistent a p v =>
      { s with accounts := (a, { s.account a with storage := (s.account a).storage.set p v }) ::
          s.accounts, undo := .accounts a s.accounts :: s.undo }
  | .transient a p v =>
      { s with
        transients := (a, (s.transient a).set p v) :: s.transients
        undo := .transients a s.transients :: s.undo }
  | .balance a n =>
      { s with
        accounts := (a, { s.account a with balance := n }) :: s.accounts
        undo := .accounts a s.accounts :: s.undo }

def JournalView.undoOne (s : JournalView E) : JournalView E :=
  match s.undo with
  | [] => { s with backing := s.backing.undo }
  | .accounts _ old :: rest => { s with accounts := old, undo := rest }
  | .transients _ old :: rest => { s with transients := old, undo := rest }

def JournalView.journalLength (s : JournalView E) : Nat :=
  s.undo.length + s.backing.journal.length

theorem undo_apply (s : JournalView E) (op : StorageOp E) : (s.apply op).undoOne = s := by
  cases op <;> rfl

theorem backing_apply (s : JournalView E) (op : StorageOp E) : (s.apply op).backing = s.backing := by
  cases op <;> rfl

theorem journal_apply (s : JournalView E) (op : StorageOp E) :
    (s.apply op).journalLength = s.journalLength + 1 := by
  cases op <;> simp only [JournalView.apply, JournalView.journalLength, List.length_cons] <;> omega

theorem undo_original (s : Source.ExecState E.layout E.lay E.lay) :
    (JournalView.ofExec s).undoOne = .ofExec s.undo := rfl

theorem account_original (s : Source.ExecState E.layout E.lay E.lay) (a : Address) :
    (JournalView.ofExec s).account a = .ofAccount (s.world.accounts a) := rfl

theorem transient_original (s : Source.ExecState E.layout E.lay E.lay) (a : Address) :
    (JournalView.ofExec s).transient a = .ofStorage (s.transient.cells a) := rfl

theorem persistent_account (s : JournalView E) (a : Address) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) :
    (s.apply (.persistent a p v)).account a =
      { s.account a with storage := (s.account a).storage.set p v } := by
  simp only [JournalView.apply, JournalView.account, lookupAddress, ite_true, Option.getD_some]

theorem transient_store (s : JournalView E) (a : Address) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) :
    (s.apply (.transient a p v)).transient a = (s.transient a).set p v := by
  simp only [JournalView.apply, JournalView.transient, lookupAddress, ite_true, Option.getD_some]

theorem balance_account (s : JournalView E) (a : Address) (n : Source.Monetary.Balance) :
    (s.apply (.balance a n)).account a = { s.account a with balance := n } := by
  simp only [JournalView.apply, JournalView.account, lookupAddress, ite_true, Option.getD_some]

theorem account_other (s : JournalView E) (op : StorageOp E) (b : Address)
    (h : b ≠ op.address) : (s.apply op).account b = s.account b := by
  cases op <;> simp only [StorageOp.address] at h <;>
    simp only [JournalView.apply, JournalView.account, lookupAddress, if_neg (Ne.symm h)]

theorem transient_other (s : JournalView E) (op : StorageOp E) (b : Address)
    (h : b ≠ op.address) : (s.apply op).transient b = s.transient b := by
  cases op <;> simp only [StorageOp.address] at h <;>
    simp only [JournalView.apply, JournalView.transient, lookupAddress, if_neg (Ne.symm h)]

/-- Local update histories, not certificates supplied to the parent evaluator. -/
inductive JournalReachable : JournalView E → Prop where
  | original (s : Source.ExecState E.layout E.lay E.lay) : JournalReachable (.ofExec s)
  | apply {s} : JournalReachable s → (op : StorageOp E) → JournalReachable (s.apply op)

theorem reachable_undo {s : JournalView E} (h : JournalReachable s) :
    JournalReachable s.undoOne := by
  cases h with
  | original s => rw [undo_original]; exact .original _
  | apply h op => rw [undo_apply]; exact h

theorem reachable_empty_tables {s : JournalView E} (h : JournalReachable s)
    (empty : s.undo = []) : s.accounts = [] ∧ s.transients = [] := by
  cases h with
  | original s => exact ⟨rfl, rfl⟩
  | apply h op => cases op <;> simp only [JournalView.apply, reduceCtorEq] at empty

/-- The inherited journal boundary has no stale effective override tables. -/
theorem reachable_inherited_undo {s : JournalView E} (h : JournalReachable s)
    (empty : s.undo = []) : s.undoOne = .ofExec s.backing.undo := by
  obtain ⟨ha, ht⟩ := reachable_empty_tables h empty
  cases s with
  | mk backing accounts transients undo =>
    cases empty
    cases ha
    cases ht
    rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

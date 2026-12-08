import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StatePrimitives

/-! Closed effective scalar-storage access; no recursive copy or guard policy. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

def JournalView.storageAt (s : JournalView E) (F : Source.Fr) (p : Source.SPath) : StoreView E :=
  if E.transientRoot p then s.transient F.this else (s.account F.this).storage

def StorageOp.cell (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) : StorageOp E :=
  if E.transientRoot p then .transient F.this p v else .persistent F.this p v

def SM.readCell (F : Source.Fr) (p : Source.SPath) : SM E Γ (SVal E.layout (E.cellTy p)) :=
  ExceptT.mk fun s =>
    match (s.core.journal.storageAt F p).read p with
    | some v => (.ok v, s)
    | none => (.error (.source (.stuck "storage cell without a value")), s)

def SM.readAt (F : Source.Fr) (p : Source.SPath) (τ : Source.STy) : SM E Γ (SVal E.layout τ) := do
  let v ← SM.readCell F p
  if h : E.cellTy p = τ then pure (h ▸ v) else SM.halt (.source (.stuck "storage cell type"))

/-- Static rejection precedes the single concrete journal update. -/
def SM.applyStorage (F : Source.Fr) (op : StorageOp E) : SM E Γ Unit :=
  if F.static then SM.halt (.source (.revert [])) else
    ExceptT.mk fun s => (.ok (), { s with core := s.core.setJournal (s.core.journal.apply op) })

def SM.setCell (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) : SM E Γ Unit := SM.applyStorage F (.cell F p v)

/-- Source's type test precedes static rejection, without reading the old cell. -/
def SM.writeAt (F : Source.Fr) (p : Source.SPath) (v : SVal E.layout τ) : SM E Γ Unit :=
  if h : τ = E.cellTy p then SM.setCell F p (some (h ▸ v))
  else SM.halt (.source (.stuck "storage cell type"))

theorem storageAt_original (s : Source.ExecState E.layout E.lay E.lay)
    (F : Source.Fr) (p : Source.SPath) :
    ((JournalView.ofExec s).storageAt F p).read p =
      (if E.transientRoot p then (s.transient.cells F.this).read p
        else (s.world.accounts F.this).storage.read p).map embed := by
  unfold JournalView.storageAt
  split <;> simp only [account_original, transient_original, AccountView.ofAccount,
    StoreView.ofStorage, read_original]

theorem storageAt_cell_apply (s : JournalView E) (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) :
    ((s.apply (.cell F p v)).storageAt F p).cell p = v := by
  unfold StorageOp.cell JournalView.storageAt
  split <;> simp only [transient_store, persistent_account, set_cell]

theorem sm_readCell_run (F : Source.Fr) (p : Source.SPath) (s : StageState E Γ) :
    (SM.readCell F p).run s = match (s.core.journal.storageAt F p).read p with
      | some v => (.ok v, s)
      | none => (.error (.source (.stuck "storage cell without a value")), s) := rfl

theorem sm_readAt_empty (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (s : StageState E Γ) (h : (s.core.journal.storageAt F p).read p = none) :
    (SM.readAt F p τ).run s = (.error (.source (.stuck "storage cell without a value")), s) := by
  rw [SM.readAt, sm_bind_run, sm_readCell_run, h]

theorem sm_readAt_value (F : Source.Fr) (p : Source.SPath) (τ : Source.STy)
    (s : StageState E Γ) (v : SVal E.layout (E.cellTy p))
    (hv : (s.core.journal.storageAt F p).read p = some v) :
    (SM.readAt F p τ).run s =
      (if h : E.cellTy p = τ then (.ok (h ▸ v), s)
        else (.error (.source (.stuck "storage cell type")), s)) := by
  rw [SM.readAt, sm_bind_run, sm_readCell_run, hv]
  dsimp only
  split <;> rfl

theorem sm_applyStorage_run (F : Source.Fr) (op : StorageOp E) (s : StageState E Γ) :
    (SM.applyStorage F op).run s =
      if F.static then (.error (.source (.revert [])), s)
      else (.ok (), { s with core := s.core.setJournal (s.core.journal.apply op) }) := by
  unfold SM.applyStorage
  split <;> rfl

theorem sm_setCell_run (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (s : StageState E Γ) :
    (SM.setCell F p v).run s =
      if F.static then (.error (.source (.revert [])), s)
      else (.ok (), { s with core := s.core.setJournal (s.core.journal.apply (.cell F p v)) }) :=
  sm_applyStorage_run F (.cell F p v) s

theorem sm_writeAt_type_error (F : Source.Fr) (p : Source.SPath) (v : SVal E.layout τ)
    (s : StageState E Γ) (h : τ ≠ E.cellTy p) :
    (SM.writeAt F p v).run s = (.error (.source (.stuck "storage cell type")), s) := by
  simp only [SM.writeAt, dif_neg h, sm_halt_run]

theorem sm_writeAt_typed (F : Source.Fr) (p : Source.SPath)
    (v : SVal E.layout (E.cellTy p)) (s : StageState E Γ) :
    (SM.writeAt F p v).run s = (SM.setCell F p (some v)).run s := by
  simp only [SM.writeAt, dite_true]

theorem sm_setCell_once (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (s : StageState E Γ) (h : F.static = false) :
    ((SM.setCell F p v).run s).2.core.journal.journalLength = s.core.journal.journalLength + 1 := by
  rw [sm_setCell_run, h]
  exact journal_apply s.core.journal (.cell F p v)

theorem sm_writeAt_readCell (F : Source.Fr) (p : Source.SPath)
    (v : SVal E.layout (E.cellTy p)) (s : StageState E Γ) (h : F.static = false) :
    (SM.writeAt F p v >>= fun _ => SM.readCell F p).run s =
      (.ok v, { s with core := s.core.setJournal (s.core.journal.apply (.cell F p (some v))) }) := by
  rw [sm_bind_run, sm_writeAt_typed, sm_setCell_run, h]
  simp only [Bool.false_eq_true, ite_false]
  rw [sm_readCell_run]
  simp only [core_journal_set, StoreView.read, storageAt_cell_apply]

/-- Distinct paths stay distinct even when their transient-root classifications differ. -/
theorem storageAt_cell_other (s : JournalView E) (F : Source.Fr) (p q : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (h : q ≠ p) :
    ((s.apply (.cell F p v)).storageAt F q).cell q = (s.storageAt F q).cell q := by
  cases hp : E.transientRoot p <;> cases hq : E.transientRoot q <;>
    simp only [StorageOp.cell, JournalView.storageAt, hp, hq, Bool.false_eq_true,
      ite_false, ite_true, transient_store, persistent_account]
  all_goals first | exact set_other _ p q h v | rfl

theorem storageAt_read_other (s : JournalView E) (F : Source.Fr) (p q : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (h : q ≠ p) :
    ((s.apply (.cell F p v)).storageAt F q).read q = (s.storageAt F q).read q := by
  simp only [StoreView.read, storageAt_cell_other s F p q v h]

/-- Address separation preserves the entire effective queried store, not merely one cell. -/
theorem storageAt_other_address (s : JournalView E) (F G : Source.Fr) (p q : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (h : G.this ≠ F.this) :
    (s.apply (.cell F p v)).storageAt G q = s.storageAt G q := by
  have ha : G.this ≠ (StorageOp.cell (E := E) F p v).address := by
    unfold StorageOp.cell
    split <;> exact h
  unfold JournalView.storageAt
  split
  · exact transient_other s (.cell F p v) G.this ha
  · rw [account_other s (.cell F p v) G.this ha]

theorem sm_setCell_read_other (F : Source.Fr) (p q : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (s : StageState E Γ)
    (h : q ≠ p) (hs : F.static = false) :
    (SM.setCell F p v >>= fun _ => SM.readCell F q).run s =
      (((SM.readCell F q).run s).1,
       { s with core := s.core.setJournal (s.core.journal.apply (.cell F p v)) }) := by
  rw [sm_bind_run, sm_setCell_run, hs]
  simp only [Bool.false_eq_true, ite_false, sm_readCell_run, core_journal_set]
  rw [storageAt_read_other s.core.journal F p q v h]
  cases (s.core.journal.storageAt F q).read q <;> rfl

theorem sm_setCell_read_other_address (F G : Source.Fr) (p q : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (s : StageState E Γ)
    (h : G.this ≠ F.this) (hs : F.static = false) :
    (SM.setCell F p v >>= fun _ => SM.readCell G q).run s =
      (((SM.readCell G q).run s).1,
       { s with core := s.core.setJournal (s.core.journal.apply (.cell F p v)) }) := by
  rw [sm_bind_run, sm_setCell_run, hs]
  simp only [Bool.false_eq_true, ite_false, sm_readCell_run, core_journal_set]
  rw [storageAt_other_address s.core.journal F G p q v h]
  cases (s.core.journal.storageAt G q).read q <;> rfl

/-- Explicit rollback to the actual predecessor mark undoes precisely this one journal operation. -/
theorem core_rollback_apply (s : StateCore E Γ) (op : StorageOp E) :
    (s.setJournal (s.journal.apply op)).rollback
      (s.journal.journalLength, s.backing.logs.length) = s := by
  have hj : (s.journal.apply op).rollback s.journal.journalLength = s.journal :=
    rollback_run s.journal [op]
  rw [core_rollback_exact, core_journal_set, hj]
  simp only [StateCore.setJournal, Nat.sub_self, List.drop_zero]
  rfl

theorem sm_applyStorage_rollback (F : Source.Fr) (op : StorageOp E) (s : StageState E Γ)
    (hs : F.static = false) :
    (SM.applyStorage F op >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      (.ok (), s) := by
  rw [sm_bind_run, sm_applyStorage_run, hs]
  simp only [Bool.false_eq_true, ite_false, sm_rollback_run, core_rollback_apply]

/-- The state equality includes the complete raw pending state and the unchanged history. -/
theorem sm_setCell_rollback (F : Source.Fr) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (s : StageState E Γ) (hs : F.static = false) :
    (SM.setCell F p v >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      (.ok (), s) := sm_applyStorage_rollback F (.cell F p v) s hs

theorem sm_applyStorage_rollback_run (F : Source.Fr) (op : StorageOp E) (s : StageState E Γ) :
    (SM.applyStorage F op >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      if F.static then (.error (.source (.revert [])), s) else (.ok (), s) := by
  cases hs : F.static with
  | false => rw [sm_applyStorage_rollback F op s hs]; rfl
  | true => rw [sm_bind_run, sm_applyStorage_run, hs]; rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

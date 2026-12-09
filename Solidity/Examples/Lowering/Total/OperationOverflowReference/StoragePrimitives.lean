import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StoragePrimitives

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.StoragePrimitives
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (s : ExecState E.layout E.lay E.lay) (F : Fr) (p : Source.SPath) :
    ((JournalView.ofExec s).storageAt F p).read p =
      (if E.transientRoot p then (s.transient.cells F.this).read p
        else (s.world.accounts F.this).storage.read p).map embed := storageAt_original s F p

example (E : Env) (s : JournalView E) (F : Fr) (p : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    ((s.apply (.cell F p v)).storageAt F p).cell p = v := storageAt_cell_apply s F p v

/-- Clearing a raw cell uses the actual type default rather than automatically failing. -/
example (E : Env) (s : JournalView E) (F : Fr) (p : Source.SPath) :
    ((s.apply (.cell F p none)).storageAt F p).read p =
      (Source.Val.default E.layout (E.cellTy p)).map embed := by
  simp only [StoreView.read, storageAt_cell_apply]

/-- Missing effective/default data wins even when the requested type is wrong. -/
example (E : Env) (F : Fr) (p : Source.SPath) (τ : STy) (s : StageState E Γ)
    (h : (s.core.journal.storageAt F p).read p = none) :
    (SM.readAt F p τ).run s = (.error (.source (.stuck "storage cell without a value")), s) :=
  sm_readAt_empty F p τ s h

example (E : Env) (F : Fr) (p : Source.SPath) (τ : STy) (s : StageState E Γ)
    (v : Candidate.SVal E.layout (E.cellTy p))
    (hv : (s.core.journal.storageAt F p).read p = some v) (ht : E.cellTy p ≠ τ) :
    (SM.readAt F p τ).run s = (.error (.source (.stuck "storage cell type")), s) := by
  rw [sm_readAt_value F p τ s v hv, dif_neg ht]

/-- Type mismatch beats static-frame rejection; there is no old-cell read. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Candidate.SVal E.layout τ)
    (s : StageState E Γ) (h : τ ≠ E.cellTy p) :
    (SM.writeAt { F with static := true } p v).run s =
      (.error (.source (.stuck "storage cell type")), s) := sm_writeAt_type_error _ p v s h

example (E : Env) (F : Fr) (p : Source.SPath) (v : Candidate.SVal E.layout (E.cellTy p))
    (s : StageState E Γ) :
    (SM.writeAt { F with static := true } p v).run s = (.error (.source (.revert [])), s) := by
  rw [sm_writeAt_typed, sm_setCell_run]
  rfl

example (E : Env) (F : Fr) (op : StorageOp E) (s : StageState E Γ) :
    (SM.applyStorage { F with static := false } op).run s =
      (.ok (), { s with core := s.core.setJournal (s.core.journal.apply op) }) := by
  rw [sm_applyStorage_run]
  rfl

/-- Persistent/transient dispatch is fixed by the environment, with one journal entry. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Option (Candidate.SVal E.layout (E.cellTy p)))
    (s : StageState E Γ) :
    ((SM.setCell { F with static := false } p v).run s).2.core.journal.journalLength =
      s.core.journal.journalLength + 1 := sm_setCell_once _ p v s rfl

/-- A repeated identical write still adds a second journal entry. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Option (Candidate.SVal E.layout (E.cellTy p)))
    (s : StageState E Γ) :
    let write := SM.setCell { F with static := false } p v
    ((write >>= fun _ => write).run s).2.core.journal.journalLength =
      s.core.journal.journalLength + 2 := by
  dsimp only
  rw [sm_bind_run, sm_setCell_run]
  simp only [Bool.false_eq_true, ite_false]
  rw [sm_setCell_run]
  simp only [Bool.false_eq_true, ite_false, core_journal_set, journal_apply, Nat.add_assoc]

/-- Write/read retains the already evaluated staged value, including any unprojectable pending value. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Candidate.SVal E.layout (E.cellTy p))
    (s : StageState E Γ) :
    (SM.writeAt { F with static := false } p v >>= fun _ => SM.readCell { F with static := false } p).run s =
      (.ok v, { s with
        core := s.core.setJournal (s.core.journal.apply (.cell { F with static := false } p (some v))) }) :=
  sm_writeAt_readCell _ p v s rfl

/-- One step of undo restores the exact preceding overlay/backing journal view. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Option (Candidate.SVal E.layout (E.cellTy p)))
    (s : StageState E Γ) :
    ((SM.setCell { F with static := false } p v).run s).2.core.journal.undoOne = s.core.journal := by
  rw [sm_setCell_run]
  simp only [Bool.false_eq_true, ite_false, core_journal_set, undo_apply]

/-- Actual Source readCell comparison includes its exact missing-value error and complete current state. -/
example (E : Env) (F : Fr) (p : Source.SPath) (l : Locals E.layout Γ) (s : St E)
    (history : History E n) :
    (SM.readCell F p).run ⟨.ofSource l s, n, history⟩ =
      (((Source.readCell F p : EM E Γ _).run (l, s)).1.map embed |>.mapError StageHalt.source,
        ⟨.ofSource l s, n, history⟩) := by
  rw [sm_readCell_run]
  change (match ((JournalView.ofExec s.ex).storageAt F p).read p with
    | some v => (Except.ok (ε := StageHalt E) v, (⟨.ofSource l s, n, history⟩ : StageState E Γ))
    | none => (Except.error (.source (.stuck "storage cell without a value")), (⟨.ofSource l s, n, history⟩ : StageState E Γ))) = _
  rw [storageAt_original]
  cases h : (if E.transientRoot p then (s.ex.transient.cells F.this).read p
    else (s.ex.world.accounts F.this).storage.read p) <;>
    simp only [Option.map_none, Option.map_some]
  all_goals
    have hs : (Source.readCell F p : EM E Γ _).run (l, s) =
        (match (if E.transientRoot p then (s.ex.transient.cells F.this).read p
          else (s.ex.world.accounts F.this).storage.read p) with
          | some v => (.ok v, (l, s))
          | none => (.error (.stuck "storage cell without a value"), (l, s))) := by
      change ((match (if E.transientRoot p then (s.ex.transient.cells F.this).read p
        else (s.ex.world.accounts F.this).storage.read p) with
        | some v => pure v
        | none => Source.EM.halt (.stuck "storage cell without a value")) : EM E Γ _).run (l, s) = _
      rw [h]
      rfl
    rw [hs, h]
    rfl

/-- The actual Source mismatched write also fails before static rejection. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Source.Val E.layout τ)
    (l : Locals E.layout Γ) (s : St E) (history : History E n) (h : τ ≠ E.cellTy p) :
    (SM.writeAt { F with static := true } p (embed v)).run ⟨.ofSource l s, n, history⟩ =
      (((Source.writeAt { F with static := true } p v : EM E Γ Unit).run (l, s)).1.mapError StageHalt.source,
        ⟨.ofSource l s, n, history⟩) := by
  rw [sm_writeAt_type_error _ p (embed v) _ h]
  simp only [Source.writeAt, dif_neg h]
  rfl

/-- Typed writes in a static frame preserve the exact empty revert and unchanged state in both models. -/
example (E : Env) (F : Fr) (p : Source.SPath) (v : Source.Val E.layout (E.cellTy p))
    (l : Locals E.layout Γ) (s : St E) (history : History E n) :
    (SM.writeAt { F with static := true } p (embed v)).run ⟨.ofSource l s, n, history⟩ =
      (((Source.writeAt { F with static := true } p v : EM E Γ Unit).run (l, s)).1.mapError StageHalt.source,
        ⟨.ofSource l s, n, history⟩) := by
  rw [sm_writeAt_typed, sm_setCell_run]
  simp only [ite_true, Source.writeAt, dite_true, Source.setCell]
  cases E.transientRoot p <;> rfl

example (E : Env) (s : JournalView E) (F : Fr) (p q : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) (h : q ≠ p) :
    ((s.apply (.cell F p v)).storageAt F q).cell q = (s.storageAt F q).cell q ∧
      ((s.apply (.cell F p v)).storageAt F q).read q = (s.storageAt F q).read q :=
  ⟨storageAt_cell_other s F p q v h, storageAt_read_other s F p q v h⟩

/-- Even the same symbolic path belongs to a different store at a different address. -/
example (E : Env) (s : JournalView E) (F G : Fr) (p : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) (h : G.this ≠ F.this) :
    (s.apply (.cell F p v)).storageAt G p = s.storageAt G p :=
  storageAt_other_address s F G p p v h

example (E : Env) (s : StageState E Γ) (F : Fr) (p q : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) (h : q ≠ p) :
    (SM.setCell { F with static := false } p v >>= fun _ =>
      SM.readCell { F with static := false } q).run s =
      (((SM.readCell { F with static := false } q).run s).1,
       { s with
         core := s.core.setJournal (s.core.journal.apply (.cell { F with static := false } p v)) }) :=
  sm_setCell_read_other _ p q v s h rfl

example (E : Env) (s : StageState E Γ) (F G : Fr) (p : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) (h : G.this ≠ F.this) :
    (SM.setCell { F with static := false } p v >>= fun _ => SM.readCell G p).run s =
      (((SM.readCell G p).run s).1,
       { s with
         core := s.core.setJournal (s.core.journal.apply (.cell { F with static := false } p v)) }) :=
  sm_setCell_read_other_address _ G p p v s h rfl

/-- A missing read after a successful disjoint write retains the reached write and journal entry. -/
example (E : Env) (s : StageState E Γ) (F : Fr) (p q : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) (h : q ≠ p)
    (hr : (s.core.journal.storageAt F q).read q = none) (hs : F.static = false) :
    (SM.setCell F p v >>= fun _ => SM.readCell F q).run s =
      (.error (.source (.stuck "storage cell without a value")),
       { s with core := s.core.setJournal (s.core.journal.apply (.cell F p v)) }) := by
  rw [sm_setCell_read_other F p q v s h hs, sm_readCell_run, hr]

/-- Static write rejection suppresses the subsequent read, regardless of its data or type. -/
example (E : Env) (s : StageState E Γ) (F G : Fr) (p q : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    (SM.setCell { F with static := true } p v >>= fun _ => SM.readCell G q).run s =
      (.error (.source (.revert [])), s) := by
  rw [sm_bind_run, sm_setCell_run]
  rfl

example (E : Env) (s : StateCore E Γ) (op : StorageOp E) :
    (s.setJournal (s.journal.apply op)).rollback
      (s.journal.journalLength, s.backing.logs.length) = s := core_rollback_apply s op

example (E : Env) (s : StageState E Γ) (F : Fr) (op : StorageOp E) :
    (SM.applyStorage { F with static := false } op >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      (.ok (), s) := sm_applyStorage_rollback _ op s rfl

/-- The exact initial raw pending values, captures, heap, resource cursor and history return. -/
example (E : Env) (s : StageState E Γ) (F : Fr) (p : Source.SPath)
    (v : Option (Candidate.SVal E.layout (E.cellTy p))) :
    (SM.setCell { F with static := false } p v >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      (.ok (), s) := sm_setCell_rollback _ p v s rfl

example (E : Env) (s : StageState E Γ) (F : Fr) (op : StorageOp E) :
    (SM.applyStorage F op >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)).run s =
      if F.static then (.error (.source (.revert [])), s) else (.ok (), s) :=
  sm_applyStorage_rollback_run F op s

/-- The later halt follows an explicitly executed rollback; this is not automatic cleanup. -/
example (E : Env) (s : StageState E Γ) (F : Fr) (op : StorageOp E) (h : StageHalt E) :
    ((SM.applyStorage { F with static := false } op >>= fun _ =>
      SM.rollback (s.core.journal.journalLength, s.core.backing.logs.length)) >>=
      fun _ => (SM.halt h : SM E Γ Unit)).run s = (.error h, s) := by
  rw [sm_bind_run, sm_applyStorage_rollback _ op s rfl]
  rfl

/-- Static failure skips rollback even at an arbitrary earlier mark. -/
example (E : Env) (s : StageState E Γ) (F : Fr) (op : StorageOp E) (mark : Nat × Nat) :
    (SM.applyStorage { F with static := true } op >>= fun _ => SM.rollback mark).run s =
      (.error (.source (.revert [])), s) := by
  rw [sm_bind_run, sm_applyStorage_run]
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.StoragePrimitives

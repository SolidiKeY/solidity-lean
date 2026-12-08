import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StorageUpdates

/-! Journal/log rollback fields only; heap, events, locals and resource are not restored here. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

def JournalView.run (s : JournalView E) : List (StorageOp E) → JournalView E
  | [] => s
  | op :: ops => (s.apply op).run ops

def JournalView.undoN : Nat → JournalView E → JournalView E
  | 0, s => s
  | n + 1, s => undoN n s.undoOne

theorem undoN_succ (n : Nat) (s : JournalView E) :
    JournalView.undoN (n + 1) s = (JournalView.undoN n s).undoOne := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.undoOne

theorem undoN_run (s : JournalView E) (ops : List (StorageOp E)) :
    JournalView.undoN ops.length (s.run ops) = s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [JournalView.run, List.length_cons, undoN_succ, ih, undo_apply]

theorem journal_run (s : JournalView E) (ops : List (StorageOp E)) :
    (s.run ops).journalLength = s.journalLength + ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [JournalView.run, ih, journal_apply, List.length_cons]
    omega

theorem undoN_original (s : Source.ExecState E.layout E.lay E.lay) (n : Nat) :
    JournalView.undoN n (.ofExec s) = .ofExec (s.undoN n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [JournalView.undoN, undo_original, Source.ExecState.undoN, ih]

theorem reachable_run {s : JournalView E} (h : JournalReachable s) (ops : List (StorageOp E)) :
    JournalReachable (s.run ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op ops ih => exact ih (.apply h op)

theorem reachable_undoN {s : JournalView E} (h : JournalReachable s) (n : Nat) :
    JournalReachable (JournalView.undoN n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (reachable_undo h)

def JournalView.rollback (s : JournalView E) (mark : Nat) : JournalView E :=
  JournalView.undoN (s.journalLength - mark) s

theorem rollback_run (s : JournalView E) (ops : List (StorageOp E)) :
    (s.run ops).rollback s.journalLength = s := by
  have hn : (s.run ops).journalLength - s.journalLength = ops.length := by
    rw [journal_run]
    omega
  rw [JournalView.rollback, hn, undoN_run]

theorem rollback_future (s : JournalView E) (mark : Nat) (h : s.journalLength ≤ mark) :
    s.rollback mark = s := by
  have hn : s.journalLength - mark = 0 := by omega
  rw [JournalView.rollback, hn]
  rfl

theorem reachable_rollback {s : JournalView E} (h : JournalReachable s) (mark : Nat) :
    JournalReachable (s.rollback mark) := reachable_undoN h _

abbrev StageLogs := List (Solidity.Roadmap.Address × Solidity.Roadmap.Bytes)

/-- Source's subtraction/drop convention also applies to marks beyond current lengths. -/
def rollbackFields (s : JournalView E) (logs : StageLogs) (mark : Nat × Nat) :
    JournalView E × StageLogs :=
  (s.rollback mark.1, logs.drop (logs.length - mark.2))

theorem rollback_original_fields (s : Source.ExecState E.layout E.lay E.lay)
    (logs : StageLogs) (mark : Nat × Nat) :
    rollbackFields (.ofExec s) logs mark =
      (.ofExec (s.undoN (s.journal.length - mark.1)), logs.drop (logs.length - mark.2)) := by
  unfold rollbackFields JournalView.rollback
  rw [undoN_original]
  simp only [JournalView.journalLength, JournalView.ofExec, List.length_nil, Nat.zero_add]

theorem rollback_fields_run (s : JournalView E) (ops : List (StorageOp E))
    (older newer : StageLogs) :
    rollbackFields (s.run ops) (newer ++ older) (s.journalLength, older.length) =
      (s, older) := by
  unfold rollbackFields
  rw [rollback_run]
  have hn : (newer ++ older).length - older.length = newer.length := by
    rw [List.length_append]
    omega
  rw [hn, List.drop_left]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

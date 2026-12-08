import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Rollback
import Solidity.Source.Eval

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.Rollback
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (s : JournalView E) (ops : List (StorageOp E)) :
    JournalView.undoN ops.length (s.run ops) = s ∧
      (s.run ops).journalLength = s.journalLength + ops.length ∧
      (s.run ops).rollback s.journalLength = s :=
  ⟨Candidate.undoN_run s ops, Candidate.journal_run s ops, rollback_run s ops⟩

example (E : Env) (s : JournalView E) (n : Nat) :
    JournalView.undoN (n + 1) s = (JournalView.undoN n s).undoOne := undoN_succ n s

example (E : Env) (s : ExecState E.layout E.lay E.lay) (n : Nat) :
    JournalView.undoN n (.ofExec s) = .ofExec (s.undoN n) := undoN_original s n

example (E : Env) (s : JournalView E) (h : JournalReachable s)
    (ops : List (StorageOp E)) (n mark : Nat) :
    JournalReachable (s.run ops) ∧ JournalReachable (JournalView.undoN n s) ∧
      JournalReachable (s.rollback mark) :=
  ⟨reachable_run h ops, reachable_undoN h n, reachable_rollback h mark⟩

/-- Oversized marks are not errors and do not invent undo steps or removed logs. -/
example (E : Env) (s : JournalView E) (logs : StageLogs) (a b : Nat)
    (ha : s.journalLength ≤ a) (hb : logs.length ≤ b) :
    rollbackFields s logs (a, b) = (s, logs) := by
  unfold rollbackFields
  rw [rollback_future s a ha, Nat.sub_eq_zero_of_le hb, List.drop_zero]

example (E : Env) (s : JournalView E) (logs : StageLogs) :
    rollbackFields s logs (s.journalLength, logs.length) = (s, logs) := by
  unfold rollbackFields
  rw [rollback_future s _ (Nat.le_refl _), Nat.sub_self, List.drop_zero]

/-- Newly prepended logs and mixed journal operations unwind to the earlier mark. -/
example (E : Env) (s : JournalView E) (ops : List (StorageOp E)) (older newer : StageLogs) :
    rollbackFields (s.run ops) (newer ++ older) (s.journalLength, older.length) =
      (s, older) := rollback_fields_run s ops older newer

example (E : Env) (s : ExecState E.layout E.lay E.lay) (logs : StageLogs) (m : Nat × Nat) :
    rollbackFields (.ofExec s) logs m =
      (.ofExec (s.undoN (s.journal.length - m.1)), logs.drop (logs.length - m.2)) :=
  rollback_original_fields s logs m

/-- The actual Source EM result keeps every non-journal/log field, including current heap. -/
example (E : Env) (Γ : RCtx) (s : Locals E.layout Γ × St E) (m : Nat × Nat × Heap E.layout) :
    let fields := rollbackFields (.ofExec s.2.ex) s.2.logs (m.1, m.2.1)
    (Source.rollbackTo m : EM E Γ Unit).run s =
      (.ok (), (s.1, { s.2 with ex := fields.1.backing, logs := fields.2 })) := by
  dsimp only
  rw [rollback_original_fields]
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.Rollback

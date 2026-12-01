import Solidity.Syntax.Elab.Measure

namespace Solidity.ElabLoopMeasure

open Semantics

private theorem bindOk {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem bytesStmt_preserves (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) :
    out.control = s.control ∧ CalleeKernel.stmtWeight out = CalleeKernel.stmtWeight s := by
  unfold bytesStmt at success
  obtain ⟨mid, step, finish⟩ := bindOk success
  have control := RawStmt.mapExprsM_control (bytesPure C Γ) s
  have weight := CalleeKernel.mapExprsM_weight (bytesPure C Γ) s
  rw [step] at control weight
  change (Except.ok mid.control : Except String StmtControl) = .ok s.control at control
  change (Except.ok (CalleeKernel.stmtWeight mid) : Except String Nat) =
    .ok (CalleeKernel.stmtWeight s) at weight
  rw [← Except.ok.inj control, ← Except.ok.inj weight]
  split at finish
  all_goals
    repeat' (obtain ⟨_, _, finish⟩ := bindOk finish)
    cases finish
    exact ⟨rfl, rfl⟩

/-- Byte preprocessing can rewrite only a statement's own expressions, even
when it applies an additional conversion to the value written by the node. -/
theorem bytesStmt_control (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) : out.control = s.control :=
  (bytesStmt_preserves C Γ s out success).1

/-- The extra conversions leave the first statement-ranking component intact. -/
theorem bytesStmt_count (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) : stmtCount out = stmtCount s := by
  simpa only [controlCount_eq] using congrArg controlCount (bytesStmt_control C Γ s out success)

/-- The callee-side control weight, which counts `for` initializers twice,
is also constant across preprocessing. -/
theorem bytesStmt_weight (C : Contract) (Γ : ECtx) (s out : RawStmt)
    (success : bytesStmt C Γ s = .ok out) :
    CalleeKernel.stmtWeight out = CalleeKernel.stmtWeight s :=
  (bytesStmt_preserves C Γ s out success).2

end Solidity.ElabLoopMeasure

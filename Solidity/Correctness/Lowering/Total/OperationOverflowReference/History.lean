import Solidity.Correctness.Lowering.Total.OperationOverflowReference.StateCore
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Writes

/-! Finite history data and prefix snapshots; reference bounds alone prove no provenance. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

inductive OriginalNode (E : Source.Env) where
  | expr {Γ τ} : Source.RExpr E Γ τ → OriginalNode E
  | location {Γ τ} : Source.RLVal E Γ τ → OriginalNode E
  | statement {R M k Γ Δ} : Source.RStmt E R M k Γ Δ → OriginalNode E
  | items {R M k Γ Δ} : Source.RItems E R M k Γ Δ → OriginalNode E
  | body : Source.RBody E → OriginalNode E

structure Visit (E : Source.Env) where
  origin : LoopExhaustionReference.Origin
  original : OriginalNode E
  invocation : Nat
  calls : List Source.Decl
  glob : Source.Glob E
  frame : Source.Fr
  parameterCount : Nat
  plan : Source.FailureExecution.RuntimePlan
  calldataKnown : Bool

inductive Cut where
  | beforeOperand | afterOperand (index : Nat) | afterConversion | afterLocation
  | beforeWrite | afterWrite | afterCapture | afterCheck
  | scopeEnter | scopeExit | callEnter | callExit | rollback

inductive CheckInput (E : Source.Env) where
  | ordinary {t} : OrdinaryInput E.layout t → CheckInput E
  | narrow {t placement} : NarrowInput E.layout t placement → CheckInput E

inductive HistoryData (E : Source.Env) where
  | cut : Cut → HistoryData E
  | prepared {Γ τ} : PreparedValue E Γ τ → HistoryData E
  | check : CheckInput E → HistoryData E
  | written {Γ τ} : WriteResult E Γ τ → HistoryData E

inductive History (E : Source.Env) : Nat → Type where
  | empty : History E 0
  | step {n Γ} : History E n → Visit E → HistoryData E →
      StateCore E Γ → List (Fin n) → History E (n + 1)

structure StageState (E : Source.Env) (Γ : Source.RCtx) where
  core : StateCore E Γ
  length : Nat
  history : History E length

abbrev SomeSnapshot (E : Source.Env) := Σ Γ, StageState E Γ

def History.snapshotAt : {n : Nat} → History E n → Fin n → SomeSnapshot E
  | 0, .empty, i => Fin.elim0 i
  | n + 1, .step previous visit data core refs, i =>
      Fin.lastCases ⟨_, ⟨core, n + 1, .step previous visit data core refs⟩⟩
        previous.snapshotAt i

theorem snapshot_last (h : History E n) (v : Visit E) (d : HistoryData E)
    (s : StateCore E Γ) (refs : List (Fin n)) :
    (History.step h v d s refs).snapshotAt (Fin.last n) =
      ⟨Γ, ⟨s, n + 1, .step h v d s refs⟩⟩ := Fin.lastCases_last

theorem snapshot_old (h : History E n) (v : Visit E) (d : HistoryData E)
    (s : StateCore E Γ) (refs : List (Fin n)) (i : Fin n) :
    (History.step h v d s refs).snapshotAt i.castSucc = h.snapshotAt i :=
  Fin.lastCases_castSucc i

theorem snapshot_length (h : History E n) (i : Fin n) :
    (h.snapshotAt i).2.length = i.val + 1 := by
  induction h with
  | empty => exact Fin.elim0 i
  | step h v d s refs ih =>
    refine Fin.lastCases ?_ ?_ i
    · rw [snapshot_last]; rfl
    · intro j
      rw [snapshot_old]
      exact ih j

/-- Record the current core; this does not execute the payload or validate its references. -/
def StageState.record (s : StageState E Γ) (v : Visit E) (d : HistoryData E)
    (refs : List (Fin s.length)) : StageState E Γ :=
  ⟨s.core, s.length + 1, .step s.history v d s.core refs⟩

theorem record_snapshot (s : StageState E Γ) (v : Visit E) (d : HistoryData E)
    (refs : List (Fin s.length)) :
    (s.record v d refs).history.snapshotAt (Fin.last s.length) = ⟨Γ, s.record v d refs⟩ :=
  snapshot_last s.history v d s.core refs

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

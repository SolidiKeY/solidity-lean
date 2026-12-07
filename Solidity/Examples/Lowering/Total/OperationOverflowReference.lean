import Solidity.Source.MonetaryRollback

/-!
Controls for existing Source primitives needed by the proposed operation overlay.
These are not overlay execution laws or full-Request counterexamples. In particular,
they do not establish original Source association or production staging correspondence.
-/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference

open Solidity.Source

/-- For Solidity `x = v`, the storage write primitive needs no old-value read.
When the persistent `Storage.read` returns `none`, inserting such a read fails with the complete original
state, whereas the type-correct nonstatic write succeeds with its exact journaled state.
The premise concerns `Storage.read`, not raw `Storage.cell`: absent integer cells
read zero, so this is not a numeric missing-cell counterexample. The hypotheses
describe this primitive control, not a restriction on Request inputs. -/
theorem missingCell_write_without_read {E : Env} {Γ : RCtx}
    (F : Fr) (p : SPath) (v : Val E.layout (E.cellTy p)) (x : EMState E Γ)
    (hp : E.transientRoot p = false) (hs : F.static = false)
    (hm : (x.2.ex.world.accounts F.this).storage.read p = none) :
    (readCell F p).run x = (.error (.stuck "storage cell without a value"), x) ∧
    (writeAt F p v).run x =
      (.ok (), (x.1, { x.2 with ex := (x.2.ex.apply
        (.account F.this fun a => { a with storage := a.storage.set p (some v) })) })) := by
  constructor
  · unfold readCell
    rw [Hoare.run_bind]
    change ((match (if E.transientRoot p then (x.2.ex.transient.cells F.this).read p
        else (x.2.ex.world.accounts F.this).storage.read p) with
      | some v => pure v
      | none => EM.halt (.stuck "storage cell without a value")) : EM E Γ _).run x = _
    simp [hp, hm]
    rfl
  · simp [writeAt, setCell, hp, applyOp, hs, EM.modSt]
    rfl

/-- A failing Solidity callee restores the caller's local frame, but retains
all of the callee's returned global state and its exact failure payload. -/
theorem sub_failure_keeps_returned_state {E : Env} {Γ Δ : RCtx} {α : Type}
    (outer : Locals E.layout Γ) (inner returned : Locals E.layout Δ)
    (before after : St E) (body : EM E Δ α) (h : Halt)
    (run : body.run (inner, before) = (.error h, (returned, after))) :
    (EM.sub (Γ := Γ) inner body).run (outer, before) =
      (.error h, (outer, after)) := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk] at *
  rw [run]

/-- A failing Solidity call followed by journal/log rollback keeps its returned
heap; restoring a saved heap is a separate call-boundary operation. -/
theorem sub_attempt_rollback_keeps_returned_heap {E : Env} {Γ Δ : RCtx} {α : Type}
    (outer : Locals E.layout Γ) (inner returned : Locals E.layout Δ)
    (before after : St E) (body : EM E Δ α) (h : Halt)
    (saved : Nat × Nat × Heap E.layout)
    (run : body.run (inner, before) = (.error h, (returned, after))) :
    ((do
      let outcome ← EM.attempt (EM.sub inner body)
      rollbackTo saved
      pure outcome) : EM E Γ (Except Halt (α × Locals E.layout Δ))).run
        (outer, before) =
      (.ok (.error h), (outer, {after with
        ex := after.ex.undoN (after.ex.journal.length - saved.1),
        logs := after.logs.drop (after.logs.length - saved.2.1)})) := by
  simp only [Hoare.run_bind, MonetaryExecution.attempt_run,
    sub_failure_keeps_returned_state outer inner returned before after body h run,
    MonetaryExecution.rollback_run]
  rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference

/-- info: 'Solidity.Examples.Lowering.Total.OperationOverflowReference.sub_failure_keeps_returned_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowReference.sub_failure_keeps_returned_state
/-- info: 'Solidity.Examples.Lowering.Total.OperationOverflowReference.sub_attempt_rollback_keeps_returned_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.Examples.Lowering.Total.OperationOverflowReference.sub_attempt_rollback_keeps_returned_heap

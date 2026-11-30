import Solidity.Source.ExecutionObservation
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary

/-! Additive observation exports for the statement owner's adapter. These
observations recover actual executions exactly; they do not discharge decoding,
allocation, simulation or either direction of PassCorrect. The old policies
are recoverable projections, not claimed to be lossless. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation

abbrev SourceObservation (s : SourceProgram) :=
  Source.ExecutionObservation.Observation s.env s.before s.after

/-- The full horizon family, with no restriction on execution inputs. -/
def source {s : SourceProgram} (e : SourceExecution s) (n : Nat) : SourceObservation s :=
  Source.ExecutionObservation.observe (e.result n)

noncomputable def target {C Γ} (p : Blk C Γ) (e : State C Γ) :
    Solidity.ExecutionObservation.Observation C e.H p.1 :=
  Solidity.ExecutionObservation.execute p.2 e

theorem source_result {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    (source e n).result = e.result n := rfl

theorem target_result {C Γ} (p : Blk C Γ) (e : State C Γ) :
    (target p e).result = p.2.run e := rfl

/-- Equality of observations is exactly equality of complete actual executions. -/
theorem source_family_eq_iff {s : SourceProgram} (a b : SourceExecution s) :
    source a = source b ↔ a.result = b.result := by
  constructor
  · intro h
    funext n
    exact congrArg (fun f => (f n).result) h
  · intro h
    funext n
    exact congrArg Source.ExecutionObservation.observe (congrFun h n)

/-- Any predicate on both actual results transports without erasing a field.
In particular this transports the frozen Simulation.Final, with all its limits. -/
theorem relation_iff {s : SourceProgram} {C Γ} (p : Blk C Γ)
    (e : SourceExecution s) (t : State C Γ) (n : Nat)
    (R : SourceResult s → TRes (Out C t.H p.1) → Prop) :
    R (source e n).result (target p t).result ↔ R (e.result n) (p.2.run t) := Iff.rfl

/-- Compatibility projection to the unchanged Source policy; the lossless
family remains available separately, including every timeout state. -/
theorem source_policy {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    Observe.silent (Observe.first (fun m => Observe.sourceOutcome (source e m).result.1) n) =
      (Observe.source s).observe e n e.result := rfl

theorem target_policy {C Γ} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    Observe.silent (Observe.targetOutcome (target p e).result) =
      (Observe.target p).observe e n (fun _ => p.2.run e) := rfl

end Solidity.Correctness.Lowering.Total.ExecutionObservation

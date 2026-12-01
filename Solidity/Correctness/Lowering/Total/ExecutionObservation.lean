import Solidity.Source.ExecutionObservation
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

/-! Additive observation exports for the statement owner's adapter. These
observations recover actual executions exactly; they do not discharge decoding,
allocation, simulation or either direction of PassCorrect. The old policies
are recoverable projections, not claimed to be lossless. -/
namespace Solidity.Correctness.Lowering.Total.ExecutionObservation

abbrev SourceObservation (s : SourceProgram) :=
  Source.ExecutionObservation.Observation s.env s.before s.after

/-- The full horizon family, with no restriction on execution inputs. -/
def source {s : SourceProgram} (e : SourceExecution s) (n : Nat) : SourceObservation s :=
  Source.ExecutionObservation.family e.result n

noncomputable def target {C Γ} (p : Blk C Γ) (e : State C Γ) :
    Solidity.ExecutionObservation.Observation C e.H p.1 :=
  Solidity.ExecutionObservation.execute p.2 e

theorem source_result {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    (source e n).result = e.result n := Source.ExecutionObservation.result_observe _

theorem target_result {C Γ} (p : Blk C Γ) (e : State C Γ) :
    (target p e).result = p.2.run e := Solidity.ExecutionObservation.execute_result _ _

/-- Any predicate on both actual results transports without erasing a field.
In particular this transports the frozen Simulation.Final, with all its limits. -/
theorem relation_iff {s : SourceProgram} {C Γ} (p : Blk C Γ)
    (e : SourceExecution s) (t : State C Γ) (n : Nat)
    (R : SourceResult s → TRes (Out C t.H p.1) → Prop) :
    R (source e n).result (target p t).result ↔ R (e.result n) (p.2.run t) := by
  rw [source_result, target_result]

/-- Compatibility projection to the unchanged Source policy; the lossless
family remains available separately, including every timeout state. -/
theorem source_policy {s : SourceProgram} (e : SourceExecution s) (n : Nat) :
    Observe.silent (Observe.first (fun m => Observe.sourceOutcome (source e m).result.1) n) =
      (Observe.source s).observe e n e.result := rfl

theorem target_policy {C Γ} (p : Blk C Γ) (e : State C Γ) (n : Nat) :
    Observe.silent (Observe.targetOutcome (target p e).result) =
      (Observe.target p).observe e n (fun _ => p.2.run e) := rfl

/-- The frozen final matching predicate read through lossless observations.
This preserves its existing exclusions, including its refusal of exhaustion;
it does not assert that observation fidelity supplies a simulation. -/
def Matches {s : SourceProgram} {C Γ Δ H}
    (rel : Simulation.StateRelation s.env C) (m : Lowering.V07.ContextMap s.before Γ)
    (m' : Lowering.V07.ContextMap s.after Δ) (emb : Thin Γ Δ)
    (G : Source.Glob s.env) (F : Source.Fr) (src : SourceObservation s)
    (tgt : Solidity.ExecutionObservation.Observation C H Δ) : Prop :=
  Simulation.Final rel m m' emb G F src.result tgt.result

/-- The actual full horizon family, at precisely the original admission and
initial-state premises and with the original eventual matching quantifiers. -/
def SimulatesAt (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (s : SourceProgram) {C Γ} (p : Blk C Γ)
    (m : Lowering.V07.ContextMap s.before Γ) (m' : Lowering.V07.ContextMap s.after p.1)
    (emb : Thin Γ p.1) : Prop :=
  ∀ (e : SourceExecution s) (t : State C Γ), Observe.Admitted e →
    m.Related ((rel s.env C).val t.H) e.initial.1 t.env →
    (rel s.env C).glob e.glob e.frame e.initial.2 t.glob →
    ∃ N, ∀ n, Matches (rel s.env C) m m' emb e.glob e.frame (source e (n + N)) (target p t)

/-- Observation matching is exactly the unchanged actual-execution simulation. -/
theorem simulatesAt_iff {rel s C Γ} {p : Blk C Γ} {m m' emb} :
    SimulatesAt rel s p m m' emb ↔ Simulation.SimulatesAt rel s p m m' emb := Iff.rfl

/-- Adapter bridge for the complete frozen V2 contract. The entire V1 contract
is retained verbatim: producer, coverage, allocation, both loop families and
PassCorrect (including need_ok, back, environment soundness/onto and all resource
and guard fields). Initial matching and positional binding also remain. This
is an equivalence of obligations, not an inhabitant of either contract. -/
theorem contractV2_iff_observed
    (rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C)
    (b : SemanticBoundary) (i : RawSourceInterpretation) (decode : Request → Option SourceProgram) :
    LowerLoopsCorrectContractV2 rel b i decode ↔
      LowerLoopsCorrectContract b i decode ∧ Simulation.InitialMatching rel decode ∧
      (∀ (r : Request) o after parts (program : Blk r.contract r.context.ctx) s,
        decode r = some s → r.pipeline o after parts program →
        ∃ m m' emb, Simulation.Positional m ∧ SimulatesAt rel s program m m' emb) := by
  unfold LowerLoopsCorrectContractV2 Simulation.Bound
  simp only [simulatesAt_iff]

end Solidity.Correctness.Lowering.Total.ExecutionObservation

namespace Solidity.Correctness.Lowering.Total.AnnotationInputProposal

/-- H4176 input aliases, retaining annotations and every actual execution input.
The specification-dependent signatures await the statement owner's DraftV3. -/
abbrev Input := LoopExhaustionReference.Program
abbrev Env (a : Input) := SourceExecution a.erase
abbrev execute (a : Input) := LoopExhaustionReference.execute a

/-- A true annotated empty program completes with its entire original state,
for arbitrary runtime plan, calldata knowledge, placeholder and later horizon. -/
theorem true_nil_result {E R M k Γ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (n : Nat) :
    execute ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e (n + 2) =
      LoopExhaustionReference.inject (.ok (.normal e.initial.1), (.nil, e.initial.2)) := by
  cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

/-- Auxiliary ordinary correspondence, computed from both actual executions.
Only the existing initial local/global relation is required; no matching or
association premise is assumed. This is not the all-associated Bound theorem. -/
theorem true_nil_final {E R M k Γ C Δ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩)
    (t : State C Δ) (rel : Simulation.StateRelation E C)
    (m : Lowering.V07.ContextMap Γ Δ)
    (locals : m.Related (rel.val t.H) e.initial.1 t.env)
    (globals : rel.glob e.glob e.frame e.initial.2 t.glob) (n : Nat) :
    ∃ ordinary, LoopExhaustionReference.forget
        (execute ⟨E, R, M, k, Γ, Γ, .assume label (.bool true) (.legacy .nil)⟩ e (n + 2)) =
          some ordinary ∧
      Simulation.Final (s := ⟨E, R, M, k, Γ, Γ, .nil⟩) rel m m Thin.refl
        e.glob e.frame ordinary ((Prog.nil : Prog C Δ Δ).run t) := by
  rw [true_nil_result, LoopExhaustionReference.forget_inject]
  exact ⟨_, rfl, locals, globals⟩

/-- Actual `revert()` under a true annotation retains the complete Source state.
The six-step horizon includes the guard, statement, builtin and empty arguments. -/
theorem true_revert_result {E R M k Γ} (label : String)
    (e : Env ⟨E, R, M, k, Γ, Γ,
      .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩)
    (n : Nat) :
    execute ⟨E, R, M, k, Γ, Γ,
      .assume label (.bool true) (.legacy (.stmt (.expr (.builtin .revert .nil rfl)) .nil))⟩ e (n + 6) =
      LoopExhaustionReference.inject (.error (.revert []), (.nil, e.initial.2)) := by
  cases e with
  | mk G F nps ph initial plan known => cases known <;> rfl

end Solidity.Correctness.Lowering.Total.AnnotationInputProposal

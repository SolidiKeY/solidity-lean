import Solidity.Correctness.Lowering.Total.ObservationRefinement
import Solidity.Correctness.Lowering.Total.IntrinsicExhaustionSites
import Solidity.Semantics.RunFrame

/-!
Proposed Source observation obligations for the additive frame adapter.
The selected Prefix channel is coarse and silent; complete ordered events still
belong to raw state/result matching. These declarations install no specification
instance, target evaluator, association, refinement certificate or goal binding.
Every frozen adapter declaration remains unchanged.
-/
namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal
open Solidity.Roadmap

abbrev sourceRich := SemanticAdapter.DraftV3.annotatedSource
abbrev sourceOrdinary := SemanticAdapter.DraftV3.annotatedOrdinary

def liftTerminal : Roadmap.Outcome ⊕ Unit → SemanticAdapter.DraftV3.Outcome
  | .inl out => .completed out
  | .inr _ => .exhausted

def referencePrefix (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    Prefix Event SemanticAdapter.DraftV3.Outcome :=
  let observed := LoopExhaustionReference.observe a e n
  ⟨observed.events, observed.final.map liftTerminal⟩

theorem sourceRich_reference (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    (sourceRich a).observe e n (LoopExhaustionReference.execute a e) =
      referencePrefix a e n := rfl

theorem sourceOrdinary_reference (a : LoopExhaustionReference.Program)
    (e : SourceExecution a.erase) (n : Nat) :
    (sourceOrdinary a).observe e n (LoopExhaustionReference.execute a e) =
      SemanticAdapter.DraftV3.forget (referencePrefix a e n) := rfl

/-- Conclusions owed for an independently fixed specification; no execution premise. -/
structure SourceCompatibility (spec : AnnotationInputProposal.Specification) : Prop where
  rich : ∀ a e n, (spec.source a).observe e n (LoopExhaustionReference.execute a e) =
    referencePrefix a e n
  ordinary : ∀ a e n, (spec.ordinary a).observe e n (LoopExhaustionReference.execute a e) =
    SemanticAdapter.DraftV3.forget (referencePrefix a e n)
  allowed : ∀ a e, (spec.ordinary a).allowed e
  ready : ∀ a e n, (spec.ordinary a).behaviour.Ready e n

variable {spec : AnnotationInputProposal.Specification}

theorem compatibility_projection (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    SemanticAdapter.DraftV3.forget
      ((spec.source a).observe e n (LoopExhaustionReference.execute a e)) =
      (spec.ordinary a).observe e n (LoopExhaustionReference.execute a e) := by
  rw [h.rich, h.ordinary]

theorem compatibility_exhaustion (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    ((spec.source a).observe e n (LoopExhaustionReference.execute a e)).final = some .exhausted ↔
      LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e n) := by
  rw [h.rich, ← sourceRich_reference]
  exact SemanticAdapter.DraftV3.annotatedSource_exhausted a e n

theorem compatibility_silentLegacyComparison (h : SourceCompatibility spec)
    (s : SourceProgram) (e : SourceExecution s) (n : Nat) :
    (spec.ordinary (LoopExhaustionReference.Program.ofSource s)).observe e n
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
      (Observe.source s).observe e n e.result := by
  rw [h.ordinary, ← sourceOrdinary_reference]
  exact SemanticAdapter.DraftV3.annotatedOrdinary_ofSource s e n

/-- Prefix silence is a projection; full Source event histories remain in raw snapshots. -/
theorem compatibility_silent (h : SourceCompatibility spec)
    (a : LoopExhaustionReference.Program) (e : SourceExecution a.erase) (n : Nat) :
    ((spec.source a).observe e n (LoopExhaustionReference.execute a e)).events = [] := by
  rw [h.rich]
  rfl

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal

/-! Retained Source snapshot data. No target receipt, execution or coupling is installed. -/
namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal.Snapshot

inductive SnapshotStop (E : Source.Env) where
  | source (halt : Source.Halt)
  | intrinsic (halt : THalt)
  | refused (state : LoopExhaustionReference.RefusalState E)

abbrev AnnotatedSnapshot (E : Source.Env) (S T : Source.RCtx) :=
  Except (SnapshotStop E) (Source.Out E.layout S T) × Source.EMState E []

def sourceSnapshot {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) : AnnotatedSnapshot E S T :=
  let observed := LoopExhaustionReference.snapshot r
  (match observed.1 with
   | .ok out => .ok out
   | .error (.inl halt) => .error (.source halt)
   | .error (.inr refusal) => .error (.refused refusal), observed.2)

abbrev OrdinarySnapshot (E : Source.Env) (S T : Source.RCtx) :=
  Except (Source.Halt ⊕ THalt) (Source.Out E.layout S T) × Source.EMState E []

def nonrefusalView {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) : Option (OrdinarySnapshot E S T) :=
  match o.1 with
  | .ok out => some (.ok out, o.2)
  | .error (.source halt) => some (.error (.inl halt), o.2)
  | .error (.intrinsic halt) => some (.error (.inr halt), o.2)
  | .error (.refused _) => none

theorem sourceSnapshot_state {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) : (sourceSnapshot r).2 = r.2 := rfl

theorem sourceSnapshot_events {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) :
    (sourceSnapshot r).2.2.events = r.2.2.events := rfl

theorem sourceSnapshot_eq_iff {E : Source.Env} {S T : Source.RCtx}
    (r s : LoopExhaustionReference.Result E S T) :
    sourceSnapshot r = sourceSnapshot s ↔
      LoopExhaustionReference.snapshot r = LoopExhaustionReference.snapshot s := by
  unfold sourceSnapshot
  rcases LoopExhaustionReference.snapshot r with ⟨rx, rs⟩
  rcases LoopExhaustionReference.snapshot s with ⟨sx, ss⟩
  rcases rx with (rh | rq) | ro <;> rcases sx with (sh | sq) | so <;> simp

theorem sourceSnapshot_not_intrinsic {E : Source.Env} {S T : Source.RCtx}
    (r : LoopExhaustionReference.Result E S T) (halt : THalt) :
    (sourceSnapshot r).1 ≠ .error (.intrinsic halt) := by
  unfold sourceSnapshot
  rcases LoopExhaustionReference.snapshot r with ⟨rx, rs⟩
  rcases rx with (h | q) | o <;> simp

theorem nonrefusalView_state {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) (v : OrdinarySnapshot E S T)
    (h : nonrefusalView o = some v) : v.2 = o.2 := by
  rcases o with ⟨ox, st⟩
  rcases ox with (halt | halt | q) | out <;> simp [nonrefusalView] at h <;>
    cases h <;> rfl

theorem nonrefusalView_none_iff {E : Source.Env} {S T : Source.RCtx}
    (o : AnnotatedSnapshot E S T) :
    nonrefusalView o = none ↔ ∃ q, o.1 = .error (.refused q) := by
  rcases o with ⟨ox, st⟩
  rcases ox with (halt | halt | q) | out <;> simp [nonrefusalView]

theorem sourceSnapshot_success {E : Source.Env} {S T : Source.RCtx}
    (out : Source.Out E.layout S T) (st : Source.EMState E []) :
    sourceSnapshot (LoopExhaustionReference.inject (.ok out, st)) = (.ok out, st) := rfl

theorem sourceSnapshot_failure {E : Source.Env} {S T : Source.RCtx}
    (halt : Source.Halt) (st : Source.EMState E []) :
    sourceSnapshot (S := S) (T := T) (LoopExhaustionReference.inject (.error halt, st)) =
      (.error (.source halt), st) := rfl

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.Proposal.Snapshot

namespace Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

open Solidity.ExecutionObservation IntrinsicExhaustionSites

/-- Missing state-authority obligation for `lowerLoopsCorrect`: the actual
production/elaboration receipt and its exact execution observation admit a
true Boolean local. This is a choice of runtime input, not an inserted program
operation or a claim that a particular emitted read reaches this prestate.
Thus this witness does not refute synchronization under a separately proved
initialization/reachability invariant, nor discharge the five parent subjects. -/
theorem pipeline_allows_true_local {r : Request} {o : ProductionOutput}
    {after : Checker.Snapshot} {parts : SProg r.contract}
    {p : Blk r.contract r.context.ctx} (hp : r.pipeline o after parts p)
    (s : State r.contract r.context.ctx) (i : Idx r.context.ctx (.val .bool)) :
    ∃ st : State r.contract r.context.ctx,
      PipelineObservation r o after parts p st (execute p.2 st) ∧
      (Simple.local i).evalT st = true ∧
      (Val.simple (Simple.local i)).evalT st ≠ .ok false := by
  refine ⟨s.setLocal i true, pipelineObservation_execute hp _, ?_, ?_⟩
  · change TEnv.get i (TEnv.set i true s.env) = true
    exact TEnv.get_set i true s.env
  · change Except.ok (TEnv.get i (TEnv.set i true s.env)) ≠ Except.ok false
    rw [TEnv.get_set]
    intro h
    cases h

end Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2

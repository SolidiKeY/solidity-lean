import Solidity.Correctness.Lowering.Total.ObservationRefinement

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

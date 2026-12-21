import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.Boundary
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference

namespace Solidity.Examples.Correctness.Lowering.EmptyCallerInitial

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.AnnotationInputProposal

/-- The public theorem retains the complete successful-request and admitted
execution contract for the existing decoder projected through erase. -/
example : Simulation.InitialMatching loopRel
    (fun r => (decodeEmptyCaller r).map LoopExhaustionReference.Program.erase) :=
  initialMatching_decodeEmptyCaller

/-- The positional map supplied by the existing pipeline API also supplies
complete initial target states, with no extra metadata or execution premise. -/
example {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) (spec : Specification) :
    ∃ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      Simulation.Positional m ∧
      (∀ e : SourceExecution a.erase, Observe.Admitted e →
        ∃ tgt : State r.contract r.context.ctx,
          m.Related ((loopRel a.erase.env r.contract).val tgt.H)
            e.initial.1 tgt.env ∧
          (loopRel a.erase.env r.contract).glob
            e.glob e.frame e.initial.2 tgt.glob) ∧
      (∀ o after parts p, r.pipeline o after parts p →
        ∃ m' emb, AnnotationInputProposal.SimulatesAt spec loopRel a p m m' emb) := by
  obtain ⟨m, positional, _, pipelines⟩ :=
    decodeEmptyCaller_positional_pipelines selected spec
  exact ⟨m, positional,
    fun e admitted =>
      decodeEmptyCaller_initial_matching_at selected m positional e admitted,
    pipelines⟩

end Solidity.Examples.Correctness.Lowering.EmptyCallerInitial

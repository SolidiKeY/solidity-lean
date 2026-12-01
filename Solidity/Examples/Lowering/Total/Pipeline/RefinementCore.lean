import Solidity.Correctness.Lowering.Total.Pipeline.RefinementCore

/-! Primitive-context example of the additive H3336 interface. The simulation
is proved here; the covering abstraction remains an explicit premise. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.RefinementCore

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Pipeline.RefinementCore
open Solidity.Roadmap.G49Final

/-- A `skip` block over primitive locals. -/
def source (E : Source.Env) (ps : List PrimTy) : SourceProgram :=
  SourceProgram.ofStmt (Source.RStmt.skip (E := E) (R := []) (M := false)
    (k := ⟨false, false⟩) (Γ := Source.Agreement.sourceContext ps))

/-- The intrinsic block preserves the same primitive locals. -/
def target (C : Contract) (ps : List PrimTy) : Blk C (Source.Agreement.modelContext ps) :=
  ⟨_, .nil⟩

/-- Solidity `{ ; }`: the concrete stage-1 relation is preserved by this block. -/
theorem simulates (E : Source.Env) (C : Contract) (ps : List PrimTy) :
    Simulation.SimulatesAt loopRel (source E ps) (target C ps)
      (Simulation.primitiveMap ps) (Simulation.primitiveMap ps) .refl := by
  intro e t _ ls gl
  refine ⟨2, fun n => ?_⟩
  change (Simulation.primitiveMap ps).Related ((loopRel E C).val t.H)
    e.initial.1 t.env ∧ (loopRel E C).glob e.glob e.frame e.initial.2 t.glob
  exact ⟨ls, gl⟩

/-- Conditional v2 instantiation: this does not manufacture an environment
abstraction from the primitive onto lemmas, or claim full lowering correctness. -/
theorem refinement (E : Source.Env) (C : Contract) (ps : List PrimTy)
    (env : EnvironmentV2 loopRel (source E ps) (C := C) (Simulation.primitiveMap ps)) :
    Nonempty (PassCorrect (Observe.source (source E ps)).behaviour
      (Observe.target (target C ps)).behaviour) :=
  ⟨passCorrectV2 (simulates E C ps) env⟩

/-- A decoded primitive block uses the positional entry map selected by the
pipeline bound. Coverage remains required for every such map, even though the
source block itself is `skip`. This exercises the pipeline-facing v2 adapter. -/
theorem pipeline_refinement (E : Source.Env) (ps : List PrimTy)
    {decode : Request → Option SourceProgram} (bound : Simulation.Bound loopRel decode)
    {r : Request} {o after parts} {p : Blk r.contract r.context.ctx}
    (decoded : decode r = some (source E ps)) (run : r.pipeline o after parts p)
    (coverage : ∀ m : Lowering.V07.ContextMap (source E ps).before r.context.ctx,
      Simulation.Positional m →
        Nonempty (EnvironmentV2 loopRel (source E ps) (C := r.contract) m)) :
    Nonempty (PassCorrect (Observe.source (source E ps)).behaviour
      (Observe.target p).behaviour) :=
  pipelineV2 bound decoded run coverage

#print axioms refinement
#print axioms pipeline_refinement

end Solidity.Examples.Lowering.Total.Pipeline.RefinementCore

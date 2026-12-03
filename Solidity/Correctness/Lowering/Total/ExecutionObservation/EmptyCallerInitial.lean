import Solidity.Correctness.Lowering.Total.ExecutionObservation

namespace Solidity.Correctness.Lowering.Total.AnnotationInputProposal

open Simulation

/-- Every selected empty caller input has a positional map and a complete
related initial target state for every admitted Source execution. Metadata is
retained by the existing decoder; no success of the older decoder is needed. -/
theorem decodeEmptyCaller_initial_matching {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a) :
    ∃ m : Lowering.V07.ContextMap a.erase.before r.context.ctx,
      Positional m ∧ ∀ e : SourceExecution a.erase, Observe.Admitted e →
        ∃ tgt : State r.contract r.context.ctx,
          m.Related ((loopRel a.erase.env r.contract).val tgt.H) e.initial.1 tgt.env ∧
          (loopRel a.erase.env r.contract).glob e.glob e.frame e.initial.2 tgt.glob := by
  obtain ⟨m, positional, locals⟩ := decodeEmptyCaller_locals_matching selected
  refine ⟨m, positional, fun e admitted => ?_⟩
  obtain ⟨env, related⟩ := locals [] e.initial.1
  obtain ⟨_, _, C, L, hC, _, rfl⟩ := decodeEmptyCaller_eq_some.mp selected
  simp only [Decode.context, Option.map_eq_some_iff] at hC
  obtain ⟨u, hu, rfl⟩ := hC
  have hu' := hu
  unfold Decode.unit at hu'
  split at hu'
  · simp only [Option.map_eq_some_iff] at hu'
    obtain ⟨parts, hparts, _⟩ := hu'
    obtain ⟨storage, hstorage⟩ := fields_onto
      (fun p => ((e.initial.2.ex.world.accounts e.frame.this).storage.read p).map fun v => ⟨_, v⟩)
      r.contract.vars fun x T mem => by
        obtain ⟨p, rfl⟩ := stateVars_prim _ _ hparts x T mem
        exact ⟨p, rfl, read_prim _ _ p
          (Decode.unit_cellTy hu (lookup_of_mem _ r.contract.vars_nodup x _ mem))⟩
    exact ⟨⟨storage, [], Heap.empty, env, [], PrimTy.dflt .uint,
        { msgValue := wordDenote e.frame.value, timestamp := wordDenote e.glob.timestamp }⟩,
      related, hstorage, rfl, rfl, admitted.2.2.1, admitted.2.2.2⟩
  · cases hu'

/-- The positional witness can be shared with
`decodeEmptyCaller_positional_pipelines` by uniqueness of positional maps. -/
theorem decodeEmptyCaller_initial_matching_at {r : Request} {a : Input}
    (selected : decodeEmptyCaller r = some a)
    (m : Lowering.V07.ContextMap a.erase.before r.context.ctx) (positional : Positional m)
    (e : SourceExecution a.erase) (admitted : Observe.Admitted e) :
    ∃ tgt : State r.contract r.context.ctx,
      m.Related ((loopRel a.erase.env r.contract).val tgt.H) e.initial.1 tgt.env ∧
      (loopRel a.erase.env r.contract).glob e.glob e.frame e.initial.2 tgt.glob := by
  obtain ⟨m', positional', matching⟩ := decodeEmptyCaller_initial_matching selected
  cases positional.unique positional'
  exact matching e admitted

/-- Complete initial matching for the existing annotated decoder projected
through erase, with the original successful-request and admission quantifiers. -/
theorem initialMatching_decodeEmptyCaller :
    Simulation.InitialMatching loopRel
      (fun r => (decodeEmptyCaller r).map LoopExhaustionReference.Program.erase) := by
  intro r s _ decoded
  obtain ⟨a, selected, rfl⟩ := Option.map_eq_some_iff.mp decoded
  exact decodeEmptyCaller_initial_matching selected

end Solidity.Correctness.Lowering.Total.AnnotationInputProposal

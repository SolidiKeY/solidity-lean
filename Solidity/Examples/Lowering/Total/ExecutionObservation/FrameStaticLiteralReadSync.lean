import Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.LiteralReadSync
import Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStatic

/-!
Controls for the literal static-frame read synchronization leaf
(`FrameSemanticAdapterV2.LiteralReadSync`). Each family has one negative
control: a Boolean-true literal for the literal family and the actual
`if (b) {}` local read for the local family.
-/

namespace Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticLiteralReadSync

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.FrameSemanticAdapterV2.LiteralReadSync

/-- `if (false) {}`: the actual pipeline places the literal operand first, and its
read is `.ok false` at the seed and at an arbitrary state alike. -/
example (kernel : Solidity.Goals.elabKernelTotal) (base : State contract []) :
    program.2 = .cons (.ite (.simple (.bool false)) .nil .nil) .nil ∧
    condition.evalT (FrameExecution.LiteralSeed.state contract []) = .ok false ∧
    condition.evalT base = .ok false ∧
    request.pipeline output before parts program := by
  obtain ⟨hp, -, -, -, sync⟩ := literal_read_sync kernel
  obtain ⟨-, shape, value, -, reads, -⟩ := sync hp
  exact ⟨value ▸ shape, (reads _).2.2.1, (reads _).2.2.1, hp⟩

/-- Literal-family negative control (the true literal, not a pipeline run of
`if (true) {}`): the synthesizer selects the true literal, whose native read is `.ok true` at every state and whose Source
read is true. Agreement with `false` is a property of the false literal, not of
literal operands in general. -/
example [FreshNames] (C : Contract) (N : NCtx) (st : State C N.ctx)
    (e : SourceExecution source) (n : Nat) :
    synth C N (.bool true) = .ok (.val .bool (.simple (.bool true))) ∧
    (Val.simple (Simple.bool true) : Val C N.ctx .bool).evalT st ≠ .ok false ∧
    (Source.evalE e.glob e.frame (n + 1) (.bool true : Source.RExpr sourceEnv [] .bool)
      (plan := e.plan) (calldataKnown := e.calldataKnown)).run e.initial =
      (.ok (.val (.bool true)), e.initial) := by
  refine ⟨by rw [synth]; rfl, fun h => (by cases h), ?_⟩
  cases e.calldataKnown <;> rfl

/-- Local-family negative control: the actual `if (b) {}` pipeline places the
caller local as its first condition, and two native states with its exact
pipeline observation read that local differently, so its agreement with Source
needs the caller relation (see `first_read_seed_obstruction`). The false literal
reads the same on both. -/
example (kernel : Solidity.Goals.elabKernelTotal)
    (G : Source.Glob sourceEnv) (F : Source.Fr) (st : Source.St sourceEnv) :
    ∃ (r : Request) (o : ProductionOutput)
      (after : Solidity.Correctness.Lowering.Checker.Snapshot)
      (parts : SProg r.contract) (p : Blk r.contract r.context.ctx)
      (i : Idx r.context.ctx (.val .bool)) (σ τ : State r.contract r.context.ctx),
      r.pipeline o after parts p ∧
      p = ⟨r.context.ctx, .cons (.ite (.simple (.local i)) .nil .nil) .nil⟩ ∧
      IntrinsicExhaustionSites.PipelineObservation r o after parts p σ
        (Solidity.ExecutionObservation.execute p.2 σ) ∧
      IntrinsicExhaustionSites.PipelineObservation r o after parts p τ
        (Solidity.ExecutionObservation.execute p.2 τ) ∧
      (Val.simple (Simple.local i)).evalT σ ≠ (Val.simple (Simple.local i)).evalT τ ∧
      (Val.simple (Simple.bool false) : Val r.contract r.context.ctx .bool).evalT σ =
        (Val.simple (Simple.bool false) : Val r.contract r.context.ctx .bool).evalT τ := by
  obtain ⟨r, o, after, parts, p, i, hp, shape, -, seedObs, seed, -, other, otherObs, -,
    differs⟩ := FrameStatic.caller_seed_pipeline_read_boundary kernel G F st
  exact ⟨r, o, after, parts, p, i, _, other, hp, shape, seedObs, otherObs,
    fun h => differs (h ▸ seed), rfl⟩

end Solidity.Examples.Lowering.Total.ExecutionObservation.FrameStaticLiteralReadSync

import Solidity.Correctness.Lowering.Sim.Match.DiagramV4
import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4.Constructor
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter

/-! Freshness is a consequence of actual lowering, independently of association
or elaboration. This module supplies only the frozen freshness conjunct. -/
namespace Solidity.Correctness.Lowering.Sim.DiagramV4

open Solidity.Goals.Shrink.Lowering

/-- Every successful lowering run satisfies the complete frozen freshness contract. -/
theorem lower_fresh_of_lowered [FreshNames] {b : Body} {u : Emitted}
    (lowered : Lowered b u) : LowerFresh b u := by
  cases site : b.site with
  | loop =>
    rw [Lowered, site] at lowered
    have kept := Total.Pipeline.Allocation.LoopCounter.lowerLoops_preserves
      none b.input.raw u.output.raw b.input.scope b.input.before u.output.afterLower
      lowered.2
    exact ⟨kept.2.1, fun _ => ⟨kept.1, kept.2.2⟩⟩
  | callee d rho ctor selfFrame locals funs k =>
    rw [Lowered, site] at lowered
    have kept := ConstructorModifierCounter.callee_preserves u.C d rho ctor selfFrame
      locals b.input.scope b.input.before u.output.afterLower u.output.raw lowered.2.2
    exact ⟨kept.2.1, fun h => by rw [site] at h; cases h⟩
  | recursive d rho ctor selfFrame locals funs k outer rf =>
    rw [Lowered, site] at lowered
    have kept := ConstructorModifierCounter.callee_preserves u.C d rho ctor selfFrame
      locals b.input.scope b.input.before u.output.afterLower u.output.raw lowered.2.2
    exact ⟨kept.2.1, fun h => by rw [site] at h; cases h⟩

/-- Frozen v1 production supplies the successful lowering equation directly. -/
theorem lower_fresh_of_production [FreshNames] {b : Body} {u : Emitted}
    (production : Production b u) : LowerFresh b u :=
  lower_fresh_of_lowered production.1

/-- Caller-placed production retains the same successful lowering equation. -/
theorem lower_fresh_of_productionV2 [FreshNames] {b : Body} {u : Emitted}
    (production : ProductionV2 b u) : LowerFresh b u :=
  lower_fresh_of_lowered production.1

end Solidity.Correctness.Lowering.Sim.DiagramV4

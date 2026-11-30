import Solidity.Goals.LoweringDiagramV3
import Solidity.Correctness.Lowering.Sim.Coverage.ProductionV2

/-! Keep the equality bridge here so importing the legacy correctness modules
alone does not introduce competing goal-side names into existing open namespaces. -/
namespace Solidity.Correctness.Lowering.Sim.Coverage

open Solidity.Goals.Shrink.Lowering

/-- The proof-side H1182 boundary is the reviewed goal-side boundary. -/
theorem threadedV2_eq (b : Body) (u : Emitted) :
    ThreadedV2 b u = Solidity.Goals.Shrink.Lowering.ThreadedV2 b u := by
  cases hs : b.site <;>
    simp [ThreadedV2, Solidity.Goals.Shrink.Lowering.ThreadedV2, request,
      siteCallee, Total.Request.context, hs]

/-- The production boundary agrees with the goal-side contract. -/
theorem productionV2_eq [FreshNames] (b : Body) (u : Emitted) :
    ProductionV2 b u = Solidity.Goals.Shrink.Lowering.ProductionV2 b u := by
  unfold ProductionV2 Solidity.Goals.Shrink.Lowering.ProductionV2
  rw [threadedV2_eq]

/-- Coverage uses exactly the goal-side caller-placed production domain. -/
theorem totalV2_eq [FreshNames] (D : Diagram) : TotalV2 D = D.TotalV2 := by
  unfold TotalV2 Diagram.TotalV2
  simp only [productionV2_eq]

end Solidity.Correctness.Lowering.Sim.Coverage

namespace Solidity.Goals

/--
info: open Solidity.Goals.loweringBySimulationV3 ← Solidity.Correctness.Lowering.Sim.lowering_producer_v3 blocked by [Solidity.Goals.intrinsicSessionSemantics, Solidity.Goals.intrinsicStorageAccounting] plan ls3-lowering-compose
-/
#guard_msgs in
#roadmap_goal loweringBySimulationV3

namespace Shrink.Lowering

/-- Caller-placed production retains the complete frozen production receipt. -/
theorem production_of_productionV2 [FreshNames] {b : Body} {u : Emitted}
    (h : ProductionV2 b u) : Production b u :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Frozen coverage covers the caller-placed subdomain. -/
theorem totalV2_of_total [FreshNames] {D : Diagram} (h : D.Total) : D.TotalV2 :=
  fun b u production accepted => h b u (production_of_productionV2 production) accepted

/-- The goal statement changes coverage only. -/
example : loweringBySimulationV3 =
    (letI : FreshNames := productionNames;
      CallerBound ∧ ∃ D : Diagram, D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ SessionLift D) := rfl

/-- The proof-side boundaries equal the reviewed goal-side boundaries. -/
example (b : Body) (u : Emitted) :
    Solidity.Correctness.Lowering.Sim.Coverage.ThreadedV2 b u = ThreadedV2 b u :=
  Solidity.Correctness.Lowering.Sim.Coverage.threadedV2_eq b u

example [FreshNames] (b : Body) (u : Emitted) :
    Solidity.Correctness.Lowering.Sim.Coverage.ProductionV2 b u = ProductionV2 b u :=
  Solidity.Correctness.Lowering.Sim.Coverage.productionV2_eq b u

example [FreshNames] (D : Diagram) :
    Solidity.Correctness.Lowering.Sim.Coverage.TotalV2 D = D.TotalV2 :=
  Solidity.Correctness.Lowering.Sim.Coverage.totalV2_eq D

/-- The original H1182 request placement is exactly the goal-side boundary. -/
example (b : Body) (u : Emitted) : ThreadedV2 b u =
    (Threaded b u ∧ u.Γ = (Solidity.Correctness.Lowering.Sim.request b u).context.ctx ∧
      u.output.names = (Solidity.Correctness.Lowering.Sim.request b u).context.names) :=
  (Solidity.Correctness.Lowering.Sim.Coverage.threadedV2_eq b u).symm

end Shrink.Lowering

/-- V2 supplies every V3 obligation, restricting only the coverage domain. -/
theorem loweringBySimulationV3_of_v2 (h : loweringBySimulationV2) : loweringBySimulationV3 :=
  letI : FreshNames := Shrink.Lowering.productionNames
  let ⟨bound, D, simulation, frames, total, lift⟩ := h
  ⟨bound, D, simulation, frames, Shrink.Lowering.totalV2_of_total total, lift⟩

end Solidity.Goals

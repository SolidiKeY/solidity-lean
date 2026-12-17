import Solidity.Goals.LoweringDiagramV2

/-!
# Caller-placed lowering diagram, v3

Frozen `Production` leaves emitted context and names free, so the candidate
diagram cannot satisfy its `Total` contract. This additive boundary matches the proof-side
contract: loops use input locals; calls and recursion use declared frame locals,
with production names. Only coverage uses `ProductionV2`; `SimulatesV2`,
`FrameTotal`, `SessionLift` and both earlier goal modules are unchanged. This
states the boundary, proving neither coverage nor simulation.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

/-- V1 threading plus the caller's emitted context and names. -/
def ThreadedV2 (b : Body) (u : Emitted) : Prop :=
  letI : FreshNames := productionNames
  let caller := ECtx.toNCtx (match b.site with
    | .loop => b.input.before.locals.1
    | .callee _ _ _ _ Γf _ _ | .recursive _ _ _ _ Γf _ _ _ _ => Γf)
  Threaded b u ∧ u.Γ = caller.ctx ∧ u.output.names = caller.names

/-- Actual production with caller placement fixed, retaining every v1 receipt. -/
def ProductionV2 [FreshNames] (b : Body) (u : Emitted) : Prop :=
  Lowered b u ∧ Solidity.Correctness.Lowering.Checker.ElaborationReceipt u.output ∧ ThreadedV2 b u

/-- Coverage of every accepted production run at the caller-placement boundary. -/
def Diagram.TotalV2 [FreshNames] (D : Diagram) : Prop :=
  ∀ (b : Body) (u : Emitted), ProductionV2 b u → Accepted u →
    ∃ b' : Body, b'.SameInput b ∧ ∃ m, D.Assoc b' u m

end Shrink.Lowering

open Solidity.Goal

/-- Production lowering at transactional frames, with caller placement fixed
for coverage, under production names and lifted to intrinsic sessions. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v3 "ls3-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV3 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLift D

end Solidity.Goals

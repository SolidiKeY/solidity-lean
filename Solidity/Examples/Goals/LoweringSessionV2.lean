import Solidity.Goals.LoweringSessionV2
import Solidity.Correctness.Lowering.Sim.SessionLiftV4.SilentV2

/-! Checks of `loweringBySimulationV4`: its status, that it changes only the
session lift of `loweringBySimulationV3`, and that `SessionLiftV2` keeps content
(the silent compilation is refused) while the v1 address refusal has no
instance at the program's own parameters. -/
namespace Solidity.Goals

/--
info: open Solidity.Goals.loweringBySimulationV4 ← Solidity.Correctness.Lowering.Sim.lowering_producer_v4 blocked by [Solidity.Goals.intrinsicSessionSemantics, Solidity.Goals.intrinsicStorageAccounting] plan ls3v4-lowering-compose
-/
#guard_msgs in
#roadmap_goal loweringBySimulationV4

namespace Shrink.Lowering

/-- The goal changes the session lift only. -/
example : loweringBySimulationV4 =
    (letI : FreshNames := productionNames;
      CallerBound ∧ ∃ D : Diagram, D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ SessionLiftV2 D) := rfl

/-- The v2 behaviours change only the allowed environments. -/
example (F : Roadmap.Fixed) (x : Semantics.IntrinsicSession.Start) :
    (targetBehaviourV2 F x).observe = (targetBehaviour F x).observe ∧
      (targetBehaviourV2 F x).Admissible = (targetBehaviour F x).Admissible ∧
      (targetBehaviourV2 F x).Guard = (targetBehaviour F x).Guard := ⟨rfl, rfl, rfl⟩

example (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (x : Semantics.IntrinsicSession.Start) :
    (sourceBehaviourV2 D F P x).observe = (sourceBehaviour D F P x).observe ∧
      (sourceBehaviourV2 D F P x).Forward = (sourceBehaviour D F P x).Forward := ⟨rfl, rfl⟩

/-- Non-vacuity: a compilation that selects nothing does not lift. -/
example (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (C : Contract)
    (e : Roadmap.SessionEnv) (n : Nat) (allowed : e.Allowed)
    (deployed : SessionEnv.ToDeployed P.fixed e) {o : Roadmap.Bytes} {rest : List Roadmap.Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      Correctness.Lowering.Sim.SessionLiftV4.deployEvent e (.success o)
        (some (P.fixed.createAddress e.deployer e.deployNonce)) :: rest) :
    ¬ LiftV2 D P (Correctness.Lowering.Sim.SessionLiftV4.silent C) :=
  Correctness.Lowering.Sim.SessionLiftV4.liftV2_refused_silent D P C e n allowed deployed deploys

/-- The v1 address refusal needs parameters `SessionLiftV2` no longer takes. -/
example {E : Source.Env} (P : Source.SrcProg E) (e : Roadmap.SessionEnv) :
    ¬ P.fixed.createAddress e.deployer e.deployNonce ≠
      P.fixed.createAddress e.deployer e.deployNonce :=
  Correctness.Lowering.Sim.SessionLiftV4.address_agrees P e

end Shrink.Lowering

end Solidity.Goals

import Solidity.Goals.LoweringDiagramV3

/-!
# The session-level lift, v2 (additive)

`SessionLift` (`Goals/LoweringSession.lean`) refuses every compilation whose
lowered session is ready, for every diagram, in two ways that read neither the
diagram nor the compilation:

* it quantifies the target parameters `F` independently of the Source
  program's `P.fixed`, so the two sessions deploy at different addresses
  (`Correctness/Lowering/Sim/SessionLiftV4/AddressRefusal.lean`);
* a funded request to an address without an instance shows `revert []` in the
  Source session (`Source.runTx`) and `success []` in the intrinsic session
  (`IntrinsicSession.request`).

`SessionLiftV2` is `SessionLift` with the target parameters fixed to `P.fixed`
and the session environments restricted to those that address every request to
the deployed instance once its deployment succeeded (`SessionEnv.ToDeployed`);
credits and callbacks are unrestricted. Every other part (the compilation, `Names`, `Accepted`,
`BodiesBound`, `envAbs`, the resource transport, the behaviours' observations,
`Forward` and `Guard`, and boundary agreement) is v1's. `SessionLift`, its goals
and their bodies are unchanged; `loweringBySimulationV4` is
`loweringBySimulationV3` with `SessionLiftV2` for `SessionLift`.

## Not examined

The two refusals above are the ones known. Whether the sessions agree on
external calls of the system (the intrinsic session reads the empty ABI
`IntrinsicSession.wire`, so its frames receive no strategy answers) is not
examined here; it is the lift's to establish or refute.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

open Solidity.Roadmap (Event Outcome SessionEnv Action)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (Start spec runOf)
open Solidity.Correctness.Lowering.Sim.Session (SourceState sourceMachine)

/-- Every request of the environment targets the instance its deployment
creates under the parameters `F`, and is issued only after a history showing
that deployment succeed. -/
def SessionEnv.ToDeployed (F : Roadmap.Fixed) (e : SessionEnv) : Prop :=
  ∀ h i q, e.requests h i = some (.request q) →
    q.target = F.createAddress e.deployer e.deployNonce ∧
      ∃ d, Event.deploy e.deployer e.deployValue e.deployArgs (.success d)
        (some (F.createAddress e.deployer e.deployNonce)) ∈ h

/-- The lowered world's behaviour in environments addressing the deployed instance. -/
noncomputable def targetBehaviourV2 (F : Roadmap.Fixed) (x : Start) : Behaviour :=
  { targetBehaviour F x with Allowed := fun e => e.Allowed ∧ SessionEnv.ToDeployed F e }

/-- The Source program's behaviour in environments addressing the deployed instance. -/
noncomputable def sourceBehaviourV2 (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env}
    (P : Source.SrcProg E) (x : Start) : Behaviour :=
  { sourceBehaviour D F P x with Allowed := fun e => e.Allowed ∧ SessionEnv.ToDeployed F e }

/-- `Agrees` in environments addressing the deployed instance. -/
def AgreesV2 (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (x : Start) : Prop :=
  ∀ (e : SessionEnv) (n k i : Nat) (s : Source.St E) (last : Outcome), e.Allowed →
    SessionEnv.ToDeployed F e →
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e (transport D n) →
    (sourceMachine P e).Reachable (SourceState.run n k i s last) →
      s.events <+: ((spec F).lang.sem x e (transport D n)).events ∧
      ∀ w, (runOf F x e (transport D n)).worlds[i]? = some w →
        ∀ a, w.accounts (Solidity.Lowering.V08.EnvironmentProjection.liftAddress
          (P.fixed.createAddress e.deployer e.deployNonce)) = some a →
          D.globRel s (boundaryState a)

/-- `Lift` at the Source program's own parameters, in environments addressing
the deployed instance. -/
def LiftV2 (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  (∃ pc : PassCorrect (sourceBehaviourV2 D P.fixed P (loweredWorld c))
      (targetBehaviourV2 P.fixed (loweredWorld c)),
    pc.envAbs = envAbs ∧ ∀ e n, pc.need e n = transport D n) ∧
  AgreesV2 D P.fixed P (loweredWorld c)

variable [FreshNames]

/-- **The session-level lift, v2**: `SessionLift` at the Source program's own
parameters, in environments addressing the deployed instance. -/
def SessionLiftV2 (D : Diagram) : Prop :=
  ∀ (E : Source.Env) (P : Source.SrcProg E), InFragment P →
    ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound D P c ∧ LiftV2 D P c

end Shrink.Lowering

open Solidity.Goal

/-- `loweringBySimulationV3` with the v2 session lift. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v4 "ls3v4-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV4 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLiftV2 D

end Solidity.Goals

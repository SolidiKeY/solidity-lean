import Solidity.Goals.LoweringSessionV2
import Solidity.Correctness.Lowering.Sim.SessionLiftV4.SilentV2

/-! Checks of `loweringBySimulationV4`: its status, that it changes only the
session lift of `loweringBySimulationV3`, and that `SessionLiftV2` keeps content
(the silent compilation is refused). -/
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

/-- Non-vacuity: a compilation that selects nothing does not lift. -/
example (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (C : Contract)
    (e : Roadmap.SessionEnv) (n : Nat) (allowed : e.Allowed)
    (deployed : SessionEnv.ToDeployed P.fixed e) {o : Roadmap.Bytes} {rest : List Roadmap.Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      Correctness.Lowering.Sim.SessionLiftV4.deployEvent e (.success o)
        (some (P.fixed.createAddress e.deployer e.deployNonce)) :: rest) :
    ¬ LiftV2 D P (Correctness.Lowering.Sim.SessionLiftV4.silent C) :=
  Correctness.Lowering.Sim.SessionLiftV4.liftV2_refused_silent D P C e n allowed deployed deploys

end Shrink.Lowering

end Solidity.Goals

/-! ## Checks of `loweringBySimulationV5`: its status, that it changes only the
session lift of `loweringBySimulationV4`, and that the premises of
`SessionLiftV3` that the kernel can evaluate are met by a unit: `Origin` holds
for an empty contract, which `Source.elaborate` accepts. -/
namespace Solidity.Goals

/--
info: open Solidity.Goals.loweringBySimulationV5 ← Solidity.Correctness.Lowering.Sim.lowering_producer_v5 blocked by [Solidity.Goals.intrinsicSessionSemantics, Solidity.Goals.intrinsicStorageAccounting] plan ls3v5-lowering-compose
-/
#guard_msgs in
#roadmap_goal loweringBySimulationV5

namespace Shrink.Lowering

/-- The goal changes the session lift only. -/
example : loweringBySimulationV5 =
    (letI : FreshNames := productionNames;
      CallerBound ∧ ∃ D : Diagram, D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ SessionLiftV3 D) := rfl

/-- `contract C {}`. -/
def unitEmpty : Source.Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil .nil) .nil)

#guard (Source.elaborate (Source.resolveUnit { pipeline := .legacy } unitEmpty)).isSome

/-- Its raw compilation: no state, no constructor, no entry. -/
def compEmpty : Compilation where
  C := { vars := [] }
  ctorArgs _ := some []
  entries _ := none

theorem elaborate_res {r : Source.Resolution} {el : Source.Elaborated}
    (h : Source.elaborate r = some el) : el.res = r := by
  unfold Source.elaborate at h
  split at h
  · cases h; rfl
  · cases h

theorem exposed_empty :
    ((Source.resolveUnit { pipeline := .legacy } unitEmpty).env.exposed "C").isEmpty = true := by
  decide +kernel

/-- Non-vacuity: `Origin` holds for the elaboration of `unitEmpty`. -/
example (pipeline : Roadmap.Pipeline) (el : Source.Elaborated) (fixed : Roadmap.Fixed)
    (h : Source.elaborate (Source.resolveUnit { pipeline } unitEmpty) = some el) :
    Origin (srcProgOf el fixed "C") unitEmpty compEmpty := by
  have hx : (el.res.env.exposed "C").isEmpty = true := by
    rw [elaborate_res h]; exact exposed_empty
  refine ⟨⟨rfl, rfl, rfl, rfl, .nil⟩, ?_, fun _ => rfl, ?_, fun _ => rfl, fun _ h => nomatch h⟩
  · refine ⟨_, _, .nil, .nil, [], [], [], rfl, .cons .nil, ?_, rfl, .nil, .nil,
      .inl ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
    exact MainContract.contract fun _ h => nomatch h
  · intro env F input hF
    simp only [compEmpty, entryOf, Source.Glob.pickFn, hF, srcProgOf, List.isEmpty_iff.mp hx,
      List.find?_nil]

end Shrink.Lowering

end Solidity.Goals

/-! ## Checks of `sessionLiftV3DiagramV4`: its status and its statement. -/
namespace Solidity.Goals

/--
info: open Solidity.Goals.sessionLiftV3DiagramV4 ← Solidity.Correctness.Lowering.Sim.sessionLiftV3_diagramV4 blocked by [Solidity.Goals.elabKernelTotalV2] plan ls3v5-session-lift-elab-total
-/
#guard_msgs in
#roadmap_goal sessionLiftV3DiagramV4

example : sessionLiftV3DiagramV4 =
    (letI : FreshNames := Shrink.Lowering.productionNames;
      Shrink.Lowering.SessionLiftV3 Correctness.Lowering.Sim.diagramV4) := rfl

end Solidity.Goals

/-! ## Checks of the v4 lift: statuses, and that it only narrows the binding. -/
namespace Solidity.Goals

/--
info: open Solidity.Goals.loweringBySimulationV6 ← Solidity.Correctness.Lowering.Sim.lowering_producer_v6 blocked by [Solidity.Goals.intrinsicSessionSemantics, Solidity.Goals.intrinsicStorageAccounting] plan ls3v6-lowering-compose
-/
#guard_msgs in
#roadmap_goal loweringBySimulationV6

/--
info: open Solidity.Goals.sessionLiftV4DiagramV4 ← Solidity.Correctness.Lowering.Sim.sessionLiftV4_diagramV4 blocked by [Solidity.Goals.elabKernelTotalV2] plan ls3v6-session-lift-elab-total
-/
#guard_msgs in
#roadmap_goal sessionLiftV4DiagramV4

namespace Shrink.Lowering

variable [FreshNames]

/-- `BodiesBoundV3` is `BodiesBound` over fewer runs. -/
theorem bodiesBoundV3_of {D : Diagram} {E : Source.Env} {P : Source.SrcProg E} {c : Compilation}
    (h : BodiesBound D P c) : BodiesBoundV3 D P c :=
  fun d rb src _ _ _ _ _ _ hC calls _ _ _ prod acc => h d rb src _ _ _ _ _ _ hC calls prod acc

/-- The v3 lift implies the v4 lift. -/
theorem sessionLiftV4_of (D : Diagram) (h : SessionLiftV3 D) : SessionLiftV4 D :=
  fun u pipeline el fixed main c he o n a =>
    let r := h u pipeline el fixed main c he o n a
    ⟨bodiesBoundV3_of r.1, r.2⟩

end Shrink.Lowering

example : loweringBySimulationV6 =
    (letI : FreshNames := Shrink.Lowering.productionNames;
      Shrink.Lowering.CallerBound ∧ ∃ D : Shrink.Lowering.Diagram,
        D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLiftV4 D) := rfl

example : sessionLiftV4DiagramV4 =
    (letI : FreshNames := Shrink.Lowering.productionNames;
      Shrink.Lowering.SessionLiftV4 Correctness.Lowering.Sim.diagramV4) := rfl

end Solidity.Goals

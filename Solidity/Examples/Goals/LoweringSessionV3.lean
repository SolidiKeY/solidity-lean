import Solidity.Goals.LoweringSessionV3

/-! Checks of `loweringBySimulationV5`: its status, that it changes only the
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

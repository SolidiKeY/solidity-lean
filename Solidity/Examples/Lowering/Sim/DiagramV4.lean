import Solidity.Correctness.Lowering.Sim.Match.DiagramV4
import Solidity.Examples.Lowering.Sim.CheckedOverflowV4
import Solidity.Examples.Lowering.Sim.ConstructorV4
import Solidity.Correctness.Lowering.Sim.CoverageV3.Loop

namespace Solidity.Examples.Lowering.Sim.DiagramV4
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
local instance : FreshNames := productionNames

/-- Loop fixture 1a8107d954d3 retains its exact production input and output. -/
theorem checked_site_identity :
    CheckedOverflowV4.emptyBody = CoverageV3.Loop.overflowBody ∧
    CheckedOverflowV4.emptyEmitted = CoverageV3.Loop.overflowEmitted := ⟨rfl, rfl⟩

/-- Constructor fixture 579bd4adf3ad retains its exact production input/output. -/
theorem constructor_site_identity :
    ConstructorV4.constructorBody = CoverageV3.Callee.constructorBody ∧
    ConstructorV4.constructorEmitted = CoverageV3.Callee.constructorEmitted := ⟨rfl, rfl⟩

/-- The actual old unchecked production survives without changing its body. -/
theorem old_control :
    @ProductionV2 productionNames Coverage.uncheckedBody Coverage.uncheckedEmitted ∧
    Accepted Coverage.uncheckedEmitted ∧
    diagramV4.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted ContextMap.empty :=
  ⟨UncheckedV2.unchecked_production, .nil,
    Sim.DiagramV4.of_assocV3 UncheckedV2.unchecked_associated⟩

/-- The actual checked loop has same-input association with its receipts intact. -/
theorem checked_control : ∃ b, b.SameInput CheckedOverflowV4.emptyBody ∧
    @ProductionV2 productionNames b CheckedOverflowV4.emptyEmitted ∧
    Accepted CheckedOverflowV4.emptyEmitted ∧
    ∃ m, diagramV4.Assoc b CheckedOverflowV4.emptyEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := CheckedOverflowV4.empty_associated
  exact ⟨b, same, receipt, accepted, m, Sim.DiagramV4.of_checked assoc⟩

/-- This checked site genuinely requires an additive branch. -/
theorem checked_not_old (b : Body) (same : b.SameInput CheckedOverflowV4.emptyBody)
    (m : ContextMap b.ctx CheckedOverflowV4.emptyEmitted.Γ) :
    ¬ diagramV3.Assoc b CheckedOverflowV4.emptyEmitted m :=
  CoverageV3.Loop.overflow_unassociated b same m

/-- The genuine constructor witness carries its actual production receipt. -/
theorem constructor_control : ∃ b, b.SameInput ConstructorV4.constructorBody ∧
    @ProductionV2 productionNames b ConstructorV4.constructorEmitted ∧
    Accepted ConstructorV4.constructorEmitted ∧
    ∃ m, diagramV4.Assoc b ConstructorV4.constructorEmitted m := by
  obtain ⟨b, same, m, ⟨w⟩⟩ := ConstructorV4.constructor_witness
  exact Sim.DiagramV4.constructor_associated _ same w ConstructorV4.constructor_accepted

/-- This constructor site also genuinely requires an additive branch. -/
theorem constructor_not_old (b : Body) (same : b.SameInput ConstructorV4.constructorBody)
    (m : ContextMap b.ctx ConstructorV4.constructorEmitted.Γ) :
    ¬ diagramV3.Assoc b ConstructorV4.constructorEmitted m :=
  ConstructorV4.constructor_no_sameInput b same m

/-- Frozen V3 fuel transport is definitionally unchanged. -/
example : diagramV4.fuel = diagramV3.fuel := rfl
/-- Frozen V3 value relation is definitionally unchanged. -/
example : @diagramV4.valRel = @diagramV3.valRel := rfl
/-- Frozen V3 global relation is definitionally unchanged. -/
example : @diagramV4.globRel = @diagramV3.globRel := rfl
/-- Exactly the original transactional frame-total contract is inhabited. -/
example : diagramV4.FrameTotal := Sim.DiagramV4.frame_matching

/-- Constructor association retains capture alignment, without an Aligned premise. -/
example {b u m} (w : Sim.ConstructorV4.Witness b u m) :
    Sim.ConstructorV4.CaptureAligned m :=
  (Sim.DiagramV4.of_constructor (Or.inr ⟨w⟩)).captureAligned

end Solidity.Examples.Lowering.Sim.DiagramV4

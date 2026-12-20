import Solidity.Correctness.Lowering.Sim.Match.DiagramV5
import Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor
import Solidity.Examples.Lowering.Sim.DiagramV4

namespace Solidity.Examples.Lowering.Sim.DiagramV5
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open CoverageV3.Callee
open Solidity.Lowering.V07 (ContextMap)

private theorem attached_of_success {b : Body} {u : Emitted}
    (ok : (ConstructorPrototype.attempt b u).toOption.isSome = true)
    (receipt : @ProductionV2 productionNames b u) :
    Nonempty (ConstructorPrototype.Attached b u) := by
  cases h : ConstructorPrototype.attempt b u with
  | error failure => simp [h, Except.toOption] at ok
  | ok data => exact ⟨⟨data, h, receipt⟩⟩

/-- Actual decoding and inference on the original metadata-free constructor. -/
theorem metadataFree_attached :
    Nonempty (ConstructorPrototype.Attached metadataFreeConstructorBody constructorEmitted) :=
  attached_of_success (by rfl) CalleeResidualV4.Constructor.metadataFree_run

/-- The unused header remains in the original declaration and production input. -/
theorem unusedParameter_attached :
    Nonempty (ConstructorPrototype.Attached unusedParameterConstructorBody constructorEmitted) :=
  attached_of_success (by rfl) CalleeResidualV4.Constructor.unusedParameter_run

theorem metadataFree_control :
    ∃ b : Body, b.SameInput metadataFreeConstructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m := by
  obtain ⟨r⟩ := metadataFree_attached
  exact Sim.DiagramV5.residual_associated r constructor_accepted

theorem unusedParameter_control :
    ∃ b : Body, b.SameInput unusedParameterConstructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m := by
  obtain ⟨r⟩ := unusedParameter_attached
  exact Sim.DiagramV5.residual_associated r constructor_accepted

/-- Replay the existing ordinary witness at its actual production endpoint. -/
theorem ordinary_control (hk : Solidity.Goals.elabKernelTotal) :
    ∃ b : Body, b.SameInput ordinaryBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m := by
  obtain ⟨b, same, m, assoc⟩ := OrdinaryCalleeV4.empty_associated hk
  rcases assoc with old | ordinary
  · exact ⟨b, same, (@Sim.CalleeResidualV4.Constructor.productionV2_iff productionNames _ _ _ same).mpr
      (ordinary_production hk), constructor_accepted, m,
      Sim.DiagramV5.of_v4 (Sim.DiagramV4.of_ordinary (Or.inl old))⟩
  · obtain ⟨w⟩ := ordinary
    exact Sim.DiagramV5.ordinary_associated ordinaryBody same w constructor_accepted

/-- The previously constructed genuine constructor remains associated. -/
theorem constructor_control :
    ∃ b : Body, b.SameInput constructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ := CalleeResidualV4.constructor_correspondence
  exact ⟨b, same, receipt, accepted, m,
    Sim.DiagramV5.of_v4 (Sim.DiagramV4.of_widths (Sim.DiagramV4.of_assocV4 assoc))⟩

/-- The nonconstructor metadata-free control retains its actual refusal. -/
theorem ordinary_metadataFree_no_association (b : Body) (same : b.SameInput metadataFreeBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) :
    ¬ diagramV5.Assoc b constructorEmitted m := by
  intro assoc
  rcases Sim.DiagramV5.assoc_iff.mp assoc with old | residual
  · exact Sim.CalleeResidualV4.metadataFree_no_association b same m old
  · obtain ⟨d, rho, caller, funs, counter, site⟩ := residual.constructor_site
    rw [same.1] at site
    cases site

/-- The nonconstructor unused parameter still has no association on this exact input. -/
theorem ordinary_unusedParameter_no_association (b : Body) (same : b.SameInput unusedParameterBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) :
    ¬ diagramV5.Assoc b constructorEmitted m := by
  intro assoc
  rcases Sim.DiagramV5.assoc_iff.mp assoc with old | residual
  · exact Sim.CalleeResidualV4.unusedParameter_no_association b same m old
  · obtain ⟨d, rho, caller, funs, counter, site⟩ := residual.constructor_site
    rw [same.1] at site
    cases site

#print axioms Sim.DiagramV5.frame_matching
#print axioms metadataFree_control
#print axioms unusedParameter_control
#print axioms ordinary_control
#print axioms constructor_control
end Solidity.Examples.Lowering.Sim.DiagramV5

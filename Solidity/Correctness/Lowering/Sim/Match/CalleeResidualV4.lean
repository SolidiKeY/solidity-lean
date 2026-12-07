import Solidity.Correctness.Lowering.Sim.CoverageV3.Callee
import Solidity.Correctness.Lowering.Sim.Match.OrdinaryCalleeV4
import Solidity.Correctness.Lowering.Sim.Session.Binding

/-! Residual obligations for the exact accepted callee fixtures. These results
retain producer refusals and context obstructions; they add no association branch.
The parent goal `Solidity.Goals.loweringBySimulationV3` remains open. -/
namespace Solidity.Correctness.Lowering.Sim.CalleeResidualV4
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open Total.Version

/-- Actual lowering and acceptance, with the original kernel-totality premise.
No successful Source reconstruction is assumed for either residual input. -/
theorem residual_receipts (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames CoverageV3.Callee.metadataFreeBody CoverageV3.Callee.constructorEmitted ∧
    @ProductionV2 productionNames CoverageV3.Callee.unusedParameterBody CoverageV3.Callee.constructorEmitted ∧
    @ProductionV2 productionNames CoverageV3.Callee.constructorBody CoverageV3.Callee.constructorEmitted ∧
    Accepted CoverageV3.Callee.constructorEmitted :=
  ⟨CoverageV3.Callee.metadataFree_production hk, CoverageV3.Callee.unusedParameter_production hk,
    CoverageV3.Callee.constructor_production hk, CoverageV3.Callee.constructor_accepted⟩

/-- Every reconstruction site refuses this exact metadata-free declaration. -/
theorem metadataFree_refused (site : OrdinaryCalleeV4.Site) :
    OrdinaryCalleeV4.produce site CoverageV3.Callee.constructorEmitted.C CoverageV3.Callee.metadataFreeDeclaration = none :=
  OrdinaryCalleeV4.produce_missing_metadata rfl

/-- Changing only the resolved Source cannot supply the refused producer receipt. -/
theorem metadataFree_no_witness (b : Body) (same : b.SameInput CoverageV3.Callee.metadataFreeBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ Nonempty (OrdinaryCalleeV4.Witness b CoverageV3.Callee.constructorEmitted m) := by
  rintro ⟨w⟩
  have selected := w.selected
  rw [same.1] at selected
  have callee : w.callee =
      ⟨CoverageV3.Callee.metadataFreeDeclaration, [], false, false, [], [], 0⟩ :=
    (Option.some.inj selected).symm
  have produced := w.produced
  rw [callee, metadataFree_refused] at produced
  cases produced

/-- A successful reconstruction of the actual unused header retains a Source
slot. This conditional fact does not claim that reconstruction was executed. -/
theorem unusedParameter_nonempty {site : OrdinaryCalleeV4.Site}
    {s : CalleeBinding.Output}
    (produced : OrdinaryCalleeV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.unusedParameterDeclaration = some s) : ∃ τ, s.body.locals = [τ] := by
  obtain ⟨_, _, _, _, _, _, _, hn, hr, hp, hs, _⟩ :=
    OrdinaryCalleeV4.produce_function produced
  have locals := (OrdinaryCalleeV4.produce_body_frame produced).2.2.2
  change Total.Decode.Callee.Slots _ [("unused", .prim .bool)] s.frame.ps at hp
  change Total.Decode.Callee.Slots _ [] s.frame.rs at hs
  generalize hps : s.frame.ps = ps at hp
  generalize hrs : s.frame.rs = rs at hs
  cases hp with
  | cons slot tail =>
    cases tail
    cases hs
    rw [Source.Frame.locals, hn, hr, hps, hrs] at locals
    exact ⟨_, locals⟩

/-- Even a successful header reconstruction cannot supply a map from its exact
Source body context into the actual empty emitted context. -/
theorem unusedParameter_no_binding_map {site : OrdinaryCalleeV4.Site}
    {s : CalleeBinding.Output}
    (produced : OrdinaryCalleeV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.unusedParameterDeclaration = some s) :
    ¬ Nonempty (ContextMap s.body.locals CoverageV3.Callee.constructorEmitted.Γ) := by
  obtain ⟨τ, locals⟩ := unusedParameter_nonempty produced
  rw [locals]
  rintro ⟨m⟩
  exact CoverageV3.Callee.nonempty_context_no_empty_map τ [] m

/-- The exact accepted missing-target-header fixture cannot acquire the existing
ordinary witness by changing only its resolved Source program. -/
theorem unusedParameter_no_witness (b : Body)
    (same : b.SameInput CoverageV3.Callee.unusedParameterBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ Nonempty (OrdinaryCalleeV4.Witness b CoverageV3.Callee.constructorEmitted m) := by
  rintro ⟨w⟩
  have selected := w.selected
  rw [same.1] at selected
  have callee : w.callee =
      ⟨CoverageV3.Callee.unusedParameterDeclaration, [], false, false, [], [], 0⟩ :=
    (Option.some.inj selected).symm
  have produced := w.produced
  rw [callee] at produced
  have before : w.binding.body.locals = b.ctx := Session.Reads.before w.reads
  apply unusedParameter_no_binding_map produced
  rw [before]
  exact ⟨m⟩

end Solidity.Correctness.Lowering.Sim.CalleeResidualV4

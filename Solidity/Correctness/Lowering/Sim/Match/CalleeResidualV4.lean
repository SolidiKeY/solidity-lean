import Solidity.Correctness.Lowering.Sim.CoverageV3.Callee
import Solidity.Correctness.Lowering.Sim.Match.OrdinaryCalleeV4
import Solidity.Correctness.Lowering.Sim.Session.Binding
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-! Residual obligations for the exact accepted callee fixtures. These results
retain producer refusals and context obstructions; they add no association branch.
The parent goal `Solidity.Goals.loweringBySimulationV3` remains open.

## Residual contract and exported boundaries

The unchanged obligation quantifies over every original callee body `b` and
result `u`: actual `ProductionV2 productionNames b u` and `Accepted u` must yield
`b'` with `b'.SameInput b`, the same receipts and a map carrying the association.
SameInput preserves site, raw input, return slots, scope and pre-state. Replacing
resolved Source cannot fabricate metadata, a header, caller slot, request or result.

`DiagramV4.AssocOrdinary` remains additive: `AssocWidths` or the existing ordinary
association. This packet adds no interface. Any later branch must preserve those
branches, `CaptureAligned`, storage typing, exact renamed slots and frozen
forward/backward simulation and transactional-frame obligations. Producer success
alone supplies neither `Reads`, a map, alignment nor execution simulation.

The following are exact `CoverageV3.Callee` fixtures, all producing the accepted
`constructorEmitted` with empty target context and names:

| Fixture | Existing producer export and remaining obligation |
| --- | --- |
| `metadataFreeBody` / `metadataFreeDeclaration` | `produce_missing_metadata` refuses `sourceDecl = none` at every site. `metadataFree_refused` and `metadataFree_no_witness` preserve this refusal even after SameInput rebinding. The witness refusal is lifted to every current diagram branch by `metadataFree_no_association`. |
| `unusedParameterBody` / `unusedParameterDeclaration` | Conditional `produce_function` and `produce_body_frame` retain the unused Boolean parameter. `unusedParameter_nonempty` and `unusedParameter_no_binding_map` expose the singleton Source/empty target obstruction; `unusedParameter_no_witness` uses `Session.Reads.before` to bind it to the exact ordinary Witness. `unusedParameter_no_association` excludes every current diagram branch. No executed reconstruction success is claimed. Header erasure or an invented target slot is not authorized. |
| `constructorBody` / `constructorDeclaration` | Definitional identity controls allow reuse of the constructed `constructor_witness` through `DiagramV4.constructor_associated`. `constructor_correspondence` proves this concrete association only, not arbitrary constructor reconstruction or simulation. |

`residual_receipts` reuses each fixture's actual lowering receipt under the original
`elabKernelTotal` premise. The existing constructor example separately supplies
unconditional production (`constructor_receipt`). No metadata-free or missing-header
association is supplied; here the missing header means a missing target slot for
the retained Source parameter, not missing metadata.

This obstruction/correspondence packet requires substantive ordinary-producer,
DiagramV4-owner and callee-consumer review before any new interface freeze, implementation or
adoption. Constructor reconciliation is reused; unavailable historical evidence
is UNVERIFIABLE, not a proof prerequisite. Shared integration stays with DiagramV4;
universal same-input coverage and final consumption stay with the callee consumer.
This checkpoint does not discharge `Solidity.Goals.loweringBySimulationV3`.
-/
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

/-- At the exact empty-table ordinary site, all previously retained branches
are impossible. The remaining ordinary witness obligation is explicit. -/
theorem ordinary_empty_no_association (b : Body) (d : FunDecl)
    (site : b.site = .callee d [] false false [] [] 0)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ)
    (refused : ¬ Nonempty (OrdinaryCalleeV4.Witness b
      CoverageV3.Callee.constructorEmitted m)) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m := by
  intro assoc
  rcases DiagramV4.assocOrdinary_iff.mp assoc with widths | ordinary
  · rcases widths with previous | width
    · rcases DiagramV4.assoc_iff.mp previous with old | checked | ctor
      · exact CoverageV3.Callee.empty_functions_unassociated b
          CoverageV3.Callee.constructorEmitted d [] false false [] [] 0 site rfl m old
      · have loop := checked.1
        rw [site] at loop
        cases loop
      · obtain ⟨w⟩ := ctor
        have selected := w.selected
        simp only [site, siteCallee, Option.some.injEq] at selected
        have flag := w.constructor
        rw [← selected] at flag
        cases flag
    · have loop := width.1
      rw [site] at loop
      cases loop
  · exact refused ordinary

/-- The actual metadata-free fixture has no association in the current complete
ordinary diagram, even after an allowed SameInput source rebinding. -/
theorem metadataFree_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.metadataFreeBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m :=
  ordinary_empty_no_association b CoverageV3.Callee.metadataFreeDeclaration same.1 m
    (metadataFree_no_witness b same m)

/-- The retained unused header obstructs every current diagram branch without
removing the accepted fixture from the universal same-input domain. -/
theorem unusedParameter_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.unusedParameterBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m :=
  ordinary_empty_no_association b CoverageV3.Callee.unusedParameterDeclaration same.1 m
    (unusedParameter_no_witness b same m)

end Solidity.Correctness.Lowering.Sim.CalleeResidualV4

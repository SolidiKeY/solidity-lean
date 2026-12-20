import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4.Constructor

/-! Additive association for actual empty-constructor reconstruction receipts.
The prior diagram retains every ordinary, checked, unchecked and constructor
branch. Coverage and session composition are separate obligations. -/
namespace Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

namespace DiagramV5

/-- The prototype's computed candidate and canonical placement map are the
indices of the residual branch. The attachment retains the original production. -/
inductive Residual : (b : Body) → (u : Emitted) → ContextMap b.ctx u.Γ → Prop where
  | attached {original : Body} {u : Emitted} (r : ConstructorPrototype.Attached original u) :
      Residual r.data.candidate u r.map

/-- Extend the complete published ordinary diagram. -/
def Assoc (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  DiagramV4.AssocOrdinary b u m ∨ Residual b u m

theorem assoc_iff {b u m} : Assoc b u m ↔
    DiagramV4.AssocOrdinary b u m ∨ Residual b u m := Iff.rfl

theorem of_v4 {b u m} (h : DiagramV4.AssocOrdinary b u m) : Assoc b u m := Or.inl h

theorem of_ordinary {b u m} (w : OrdinaryCalleeV4.Witness b u m) : Assoc b u m :=
  of_v4 (DiagramV4.of_ordinary (Or.inr ⟨w⟩))

theorem of_residual {original u} (r : ConstructorPrototype.Attached original u) :
    Assoc r.data.candidate u r.map := Or.inr (.attached r)

theorem Residual.captureAligned {b u m} (h : Residual b u m) :
    ConstructorV4.CaptureAligned m := by
  cases h with
  | attached r => exact r.aligned

theorem Residual.storageTyped {b u m} (h : Residual b u m) : StorageTyped b.E u.C := by
  cases h with
  | attached r => exact r.data.storage_typed

theorem Residual.receipt {b u m} (h : Residual b u m) :
    @ProductionV2 productionNames b u := by
  cases h with
  | attached r => exact r.receipt

theorem Residual.placement {b u m} (h : Residual b u m) :
    u.Γ = [] ∧ u.output.names = [] := by
  cases h with
  | attached r => exact r.placement

/-- Elimination exposes the original production and exact SameInput relation. -/
theorem Residual.original {b u m} (h : Residual b u m) :
    ∃ original : Body, b.SameInput original ∧ @ProductionV2 productionNames original u := by
  cases h with
  | attached r => exact ⟨_, r.data.same_input, r.originalReceipt⟩

theorem Residual.constructor_site {b u m} (h : Residual b u m) :
    ∃ d rho caller funs counter, b.site = .callee d rho true false caller funs counter := by
  cases h with
  | attached r => exact ⟨_, _, _, _, _, r.data.siteEq⟩

theorem Assoc.captureAligned {b u m} (h : Assoc b u m) :
    ConstructorV4.CaptureAligned m := h.elim (fun h => h.captureAligned) (fun h => h.captureAligned)

theorem Assoc.storageTyped {b u m} (h : Assoc b u m) : StorageTyped b.E u.C :=
  h.elim (fun h => h.storageTyped) (fun h => h.storageTyped)

end DiagramV5

/-- All runtime and frame relations are inherited from the published diagram. -/
def diagramV5 : Diagram := { diagramV4Ordinary with Assoc := DiagramV5.Assoc }

namespace DiagramV5

theorem initial_matching {b u m} (h : Assoc b u m)
    (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env ∧
      diagramV5.globRel src.2 tgt :=
  OrdinaryCalleeV4.initial_matching_of_alignment h.captureAligned h.storageTyped src

theorem frame_matching [FreshNames] : diagramV5.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : Assoc b u m := assoc
  exact OrdinaryCalleeV4.frame_matching_of_alignment h.captureAligned h.storageTyped
    G F static checked src

theorem ordinary_associated (original : Body) {b u m}
    (same : b.SameInput original) (w : OrdinaryCalleeV4.Witness b u m)
    (accepted : Accepted u) :
    ∃ candidate : Body, candidate.SameInput original ∧ @ProductionV2 productionNames candidate u ∧
      Accepted u ∧ ∃ map, diagramV5.Assoc candidate u map :=
  ⟨b, same, w.receipt, accepted, m, of_ordinary w⟩

/-- Actual computational reconstruction and original production jointly imply
same-input association at the canonical placement. -/
theorem residual_associated {original u} (r : ConstructorPrototype.Attached original u)
    (accepted : Accepted u) :
    ∃ candidate : Body, candidate.SameInput original ∧ @ProductionV2 productionNames candidate u ∧
      Accepted u ∧ ∃ m, diagramV5.Assoc candidate u m :=
  ⟨r.data.candidate, r.data.same_input, r.receipt, accepted, r.map, of_residual r⟩

end DiagramV5
end Solidity.Correctness.Lowering.Sim

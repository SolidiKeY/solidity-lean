import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4

/-! Constructor residual boundary for `Solidity.Goals.loweringBySimulationV3`.
The published fixtures, SameInput, production and acceptance are unchanged.
These obstructions add no semantic interface or constructive association.
The gh5383 disposition and substantive producer/consumer review remain required
before interface adoption. DiagramV4 retains integration; the callee consumer
retains universal coverage. Constructive residual coverage, forward/backward
simulation and parent acceptance remain open after this bounded checkpoint. -/
namespace Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open Total.Version

/-- Actual runs of both published residual constructors, with the exact premise. -/
theorem residual_receipts (hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames CoverageV3.Callee.metadataFreeConstructorBody
      CoverageV3.Callee.constructorEmitted ∧
    @ProductionV2 productionNames CoverageV3.Callee.unusedParameterConstructorBody
      CoverageV3.Callee.constructorEmitted ∧ Accepted CoverageV3.Callee.constructorEmitted :=
  ⟨CoverageV3.Callee.metadataFreeConstructor_production hk,
    CoverageV3.Callee.unusedParameterConstructor_production hk,
    CoverageV3.Callee.constructor_accepted⟩

/-- The actual constructor producer refuses the declaration with absent metadata. -/
theorem metadataFree_refused (site : ConstructorV4.Site) :
    ConstructorV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.metadataFreeConstructorDeclaration = none := by
  cases hp : ConstructorV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.metadataFreeConstructorDeclaration with
  | none => rfl
  | some s =>
    obtain ⟨_, _, _, _, _, _, _, _, hs, _⟩ := ConstructorV4.produce_constructor hp
    cases hs

/-- Successful reconstruction retains the exact unused constructor header slot. -/
theorem unusedParameter_nonempty {site : ConstructorV4.Site} {s : CalleeBinding.Output}
    (produced : ConstructorV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.unusedParameterConstructorDeclaration = some s) :
    ∃ τ, s.body.locals = [τ] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, hr, hp, hs, _⟩ :=
    ConstructorV4.produce_constructor produced
  obtain ⟨_, _, _, _, _, _, _, hf, _, hb, _⟩ := ConstructorV4.produce_bound produced
  obtain ⟨f, _, hf', ⟨_, _, _, _, locals, _, _⟩, _⟩ := Source.mem_of_map_val hb
  have same : f = s.frame := Option.some.inj (hf'.symm.trans hf)
  subst f
  change Total.Decode.Callee.Slots _ [("unused", .prim .bool)] s.frame.ps at hp
  generalize hps : s.frame.ps = ps at hp
  cases hp with
  | cons slot tail =>
    cases tail
    rw [Source.Frame.locals, hn, hr, hps, hs] at locals
    exact ⟨_, locals⟩

/-- The actual emitted context cannot receive that nonempty reconstructed frame. -/
theorem unusedParameter_no_binding_map {site : ConstructorV4.Site}
    {s : CalleeBinding.Output}
    (produced : ConstructorV4.produce site CoverageV3.Callee.constructorEmitted.C
      CoverageV3.Callee.unusedParameterConstructorDeclaration = some s) :
    ¬ Nonempty (ContextMap s.body.locals CoverageV3.Callee.constructorEmitted.Γ) := by
  obtain ⟨τ, locals⟩ := unusedParameter_nonempty produced
  rw [locals]
  rintro ⟨m⟩
  exact CoverageV3.Callee.nonempty_context_no_empty_map τ [] m

/-- SameInput rebinding cannot supply the refused metadata reconstruction. -/
theorem metadataFree_no_witness (b : Body)
    (same : b.SameInput CoverageV3.Callee.metadataFreeConstructorBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ Nonempty (ConstructorV4.Witness b CoverageV3.Callee.constructorEmitted m) := by
  rintro ⟨w⟩
  have selected := w.selected
  rw [same.1] at selected
  have callee : w.callee =
      ⟨CoverageV3.Callee.metadataFreeConstructorDeclaration, [], true, false, [], [], 0⟩ :=
    (Option.some.inj selected).symm
  have produced := w.produced
  rw [callee, metadataFree_refused] at produced
  cases produced

/-- Reads binds the reconstructed context to the same-input witness's context. -/
theorem unusedParameter_no_witness (b : Body)
    (same : b.SameInput CoverageV3.Callee.unusedParameterConstructorBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ Nonempty (ConstructorV4.Witness b CoverageV3.Callee.constructorEmitted m) := by
  rintro ⟨w⟩
  have selected := w.selected
  rw [same.1] at selected
  have callee : w.callee =
      ⟨CoverageV3.Callee.unusedParameterConstructorDeclaration, [], true, false, [], [], 0⟩ :=
    (Option.some.inj selected).symm
  have produced := w.produced
  rw [callee] at produced
  have before : w.binding.body.locals = b.ctx := Session.Reads.before w.reads
  apply unusedParameter_no_binding_map produced
  rw [before]
  exact ⟨m⟩

/-- Eliminate every retained current diagram branch at the exact constructor site. -/
theorem constructor_no_association (b : Body) (d : FunDecl)
    (site : b.site = .callee d [] true false [] [] 0)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ)
    (refused : ¬ Nonempty (ConstructorV4.Witness b CoverageV3.Callee.constructorEmitted m)) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m := by
  intro assoc
  rcases DiagramV4.assocOrdinary_iff.mp assoc with widths | ordinary
  · rcases widths with previous | width
    · rcases DiagramV4.assoc_iff.mp previous with old | checked | ctor
      · exact CoverageV3.Callee.constructor_unassociated b
          CoverageV3.Callee.constructorEmitted d [] false [] [] 0 site m old
      · have loop := checked.1
        rw [site] at loop
        cases loop
      · exact refused ctor
    · have loop := width.1
      rw [site] at loop
      cases loop
  · obtain ⟨w⟩ := ordinary
    have selected := w.selected
    simp only [site, siteCallee, Option.some.injEq] at selected
    have flag := w.ordinary
    rw [← selected] at flag
    cases flag

/-- No current diagram association exists for any allowed metadata-free rebinding. -/
theorem metadataFree_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.metadataFreeConstructorBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m :=
  constructor_no_association b CoverageV3.Callee.metadataFreeConstructorDeclaration same.1 m
    (metadataFree_no_witness b same m)

/-- No current diagram association exists for any allowed unused-header rebinding. -/
theorem unusedParameter_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.unusedParameterConstructorBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV4Ordinary.Assoc b CoverageV3.Callee.constructorEmitted m :=
  constructor_no_association b CoverageV3.Callee.unusedParameterConstructorDeclaration same.1 m
    (unusedParameter_no_witness b same m)

/-- The metadata-free accepted run refutes this diagram's unchanged total coverage. -/
theorem metadataFree_not_totalV2 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV4Ordinary := by
  intro total
  obtain ⟨b, same, m, assoc⟩ := total _ _
    (CoverageV3.Callee.metadataFreeConstructor_production hk) CoverageV3.Callee.constructor_accepted
  exact metadataFree_no_association b same m assoc

/-- The unused-header accepted run separately refutes the same total coverage. -/
theorem unusedParameter_not_totalV2 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV4Ordinary := by
  intro total
  obtain ⟨b, same, m, assoc⟩ := total _ _
    (CoverageV3.Callee.unusedParameterConstructor_production hk) CoverageV3.Callee.constructor_accepted
  exact unusedParameter_no_association b same m assoc

/-- A nonempty Source domain cannot relate to a singleton unsupported target
slot. This diagnoses the withdrawn full-slot reconstruction rule; it says
nothing about empty Source domains or a successor diagram. No map is produced. -/
theorem unsupported_no_related {D : Source.Layout} {C : Contract} {H : HTy}
    {srcΓ : Source.RCtx} {τ : Source.STy} (u : LTy)
    (unsupported : u = .old ∨ u = .kint ∨ (∃ R, u = .alias R) ∨ (∃ R, u = .mem R))
    (m : ContextMap (τ :: srcΓ) [u])
    (source : Source.Locals D (τ :: srcΓ)) (target : TEnv C H [u]) :
    ¬ m.Related valRel source target := by
  intro related
  have h := related (Source.Idx.here : Source.Idx (τ :: srcΓ) τ)
  rcases hs : m.slot (Source.Idx.here : Source.Idx (τ :: srcΓ) τ) with ⟨v, i⟩
  rw [hs] at h
  cases i with
  | here =>
    rcases unsupported with rfl | rfl | ⟨R, rfl⟩ | ⟨R, rfl⟩ <;>
      cases τ <;> exact h
  | there i => cases i

/-- Actual chaining fixes the whole dependent program, not merely its raw body.
The original output, placement and complete snapshots are retained in `produced`. -/
theorem nil_program_of_production [FreshNames] {b : Body} {u : Emitted}
    (produced : Production b u) (empty : u.output.elaborated = []) :
    u.output.program = ⟨u.Γ, .nil⟩ := by
  have chain := produced.2.1.2
  rw [empty] at chain
  exact (Except.ok.inj chain).symm

/-- The caller-placement receipt retains the same chaining equation. -/
theorem nil_program_of_productionV2 [FreshNames] {b : Body} {u : Emitted}
    (produced : ProductionV2 b u) (empty : u.output.elaborated = []) :
    u.output.program = ⟨u.Γ, .nil⟩ :=
  nil_program_of_production ⟨produced.1, produced.2.1, produced.2.2.1⟩ empty

/-- All five frozen input components suffice for structural receipt transport;
Source adequacy is a separate obligation. The emitted output is unchanged. -/
theorem production_iff [FreshNames] {b' b : Body} {u : Emitted}
    (same : b'.SameInput b) : Production b' u ↔ Production b u := by
  rcases same with ⟨site, raw, returns, scope, before⟩
  simp only [Production, Lowered, Threaded, site, raw, returns, scope, before]

theorem productionV2_iff [FreshNames] {b' b : Body} {u : Emitted}
    (same : b'.SameInput b) : ProductionV2 b' u ↔ ProductionV2 b u := by
  rcases same with ⟨site, raw, returns, scope, before⟩
  simp only [ProductionV2, Lowered, ThreadedV2, Threaded, site, raw, returns, scope, before]

end Solidity.Correctness.Lowering.Sim.CalleeResidualV4.Constructor
namespace Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement
theorem decoded_locals {T : Total.Decode.Tables} {L : List (String × Source.STy)}
    (decoded : T.locals [] = some L) : L = [] ∧ Source.tysOf L = [] := by
  have eq : L = [] := Option.some.inj decoded.symm
  exact ⟨eq, by rw [eq]; rfl⟩
end Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement

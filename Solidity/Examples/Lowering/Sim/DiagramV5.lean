import Solidity.Correctness.Lowering.Sim.Match.DiagramV5
import Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor

/-! Replay of the `CalleeResidualV4` residual controls against `diagramV5`.
The metadata-free and unused-parameter constructor fixtures, previously without
any V4 association, are associated by their actual computation and their
actual production runs (no kernel-totality premise). The ordinary residual
fixtures keep their obstruction, which still refutes V5 coverage. -/
namespace Solidity.Examples.Lowering.Sim.DiagramV5
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open CoverageV3.Callee

/-! ## Executable computation controls -/

/-- Whether the deterministic prototype computation succeeds. -/
def succeeds {b : Body} {u : Emitted} (o : ConstructorPrototype.Outcome b u) : Bool :=
  match o with
  | .ok _ => true
  | .error _ => false

#guard succeeds (ConstructorPrototype.attempt metadataFreeConstructorBody constructorEmitted)
#guard succeeds (ConstructorPrototype.attempt unusedParameterConstructorBody constructorEmitted)
#guard succeeds (ConstructorPrototype.attempt constructorBody constructorEmitted)
#guard !succeeds (ConstructorPrototype.attempt metadataFreeBody constructorEmitted)
#guard !succeeds (ConstructorPrototype.attempt unusedParameterBody constructorEmitted)

/-! ## Constructor residuals: now associated -/

/-- The actual computation succeeds on the metadata-free constructor input. -/
theorem metadataFree_computed : ∃ d,
    ConstructorPrototype.attempt metadataFreeConstructorBody constructorEmitted = .ok d :=
  ⟨_, rfl⟩

/-- The actual computation succeeds on the unused-parameter constructor input. -/
theorem unusedParameter_computed : ∃ d,
    ConstructorPrototype.attempt unusedParameterConstructorBody constructorEmitted = .ok d :=
  ⟨_, rfl⟩

/-- Actual computation plus the actual (hk-free) production run. -/
theorem metadataFree_attached :
    Nonempty (ConstructorPrototype.Attached metadataFreeConstructorBody constructorEmitted) :=
  let ⟨d, h⟩ := metadataFree_computed
  ⟨⟨d, h, Examples.Lowering.Sim.CalleeResidualV4.Constructor.metadataFree_run⟩⟩

/-- Actual computation plus the actual (hk-free) production run. -/
theorem unusedParameter_attached :
    Nonempty (ConstructorPrototype.Attached unusedParameterConstructorBody constructorEmitted) :=
  let ⟨d, h⟩ := unusedParameter_computed
  ⟨⟨d, h, Examples.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_run⟩⟩

/-- The metadata-free constructor, refused by every V4 branch, is V5-associated
at the same input, with its complete receipt and acceptance. -/
theorem metadataFree_associated :
    ∃ b : Body, b.SameInput metadataFreeConstructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m :=
  let ⟨r⟩ := metadataFree_attached
  DiagramV5.empty_associated _ r constructor_accepted

/-- The unused-parameter constructor is V5-associated at the same input. -/
theorem unusedParameter_associated :
    ∃ b : Body, b.SameInput unusedParameterConstructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m :=
  let ⟨r⟩ := unusedParameter_attached
  DiagramV5.empty_associated _ r constructor_accepted

/-- The V4 refusals are unchanged: V5 is genuinely additive here. -/
example (b : Body) (same : b.SameInput metadataFreeConstructorBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) : ¬ diagramV4Ordinary.Assoc b constructorEmitted m :=
  CalleeResidualV4.Constructor.metadataFree_no_association b same m

example (b : Body) (same : b.SameInput unusedParameterConstructorBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) : ¬ diagramV4Ordinary.Assoc b constructorEmitted m :=
  CalleeResidualV4.Constructor.unusedParameter_no_association b same m

/-- The unused header is not reconstructed: the associated Source context is
empty and the actual target context stays empty. -/
theorem unusedParameter_no_header :
    ∃ (b : Body) (m : ContextMap b.ctx constructorEmitted.Γ),
      b.SameInput unusedParameterConstructorBody ∧ diagramV5.Assoc b constructorEmitted m ∧
      b.ctx = [] ∧ constructorEmitted.Γ = [] ∧ b.input.resolved = .block .nil := by
  obtain ⟨r⟩ := unusedParameter_attached
  let w := DiagramV5.EmptyWitness.ofAttached r
  exact ⟨_, _, w.same, DiagramV5.of_empty w, w.ctx_empty, rfl, w.resolved_nil⟩

/-- Frame matching and the nil runtime on the associated metadata-free body. -/
theorem metadataFree_frame_runtime :
    ∃ (b : Body) (m : ContextMap b.ctx constructorEmitted.Γ),
      b.SameInput metadataFreeConstructorBody ∧ diagramV5.Assoc b constructorEmitted m ∧
      (∀ (G : Source.Glob b.E) (F : Source.Fr), F.static = false → F.checked = true →
        ∀ src : Source.EMState b.E b.ctx, ∃ tgt : State constructorEmitted.C constructorEmitted.Γ,
          m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env ∧
          diagramV5.globRel src.2 tgt ∧ FrameRel G F tgt) ∧
      ∃ emb : Thin constructorEmitted.Γ constructorEmitted.output.program.1,
      ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
        (src : Source.EMState b.E b.ctx) (tgt : State constructorEmitted.C constructorEmitted.Γ),
        m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env →
        diagramV5.globRel src.2 tgt → FrameRel G F tgt →
        ∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
          diagramV5.Final m emb (sourceRun b G F n nps ph src)
            (constructorEmitted.output.program.2.runF (diagramV5.fuel n) tgt) := by
  obtain ⟨r⟩ := metadataFree_attached
  let w := DiagramV5.EmptyWitness.ofAttached r
  have produced : @Production productionNames r.data.candidate constructorEmitted :=
    ⟨w.receipt.1, w.receipt.2.1, w.receipt.2.2.1⟩
  obtain ⟨emb, run⟩ := w.runtime
  refine ⟨_, _, w.same, DiagramV5.of_empty w, ?_, emb, fun G F nps ph src tgt rel glob fr =>
    (run G F nps ph src tgt rel glob fr).1⟩
  intro G F static checked src
  exact @DiagramV5.frame_matching productionNames _ _ _ produced constructor_accepted
    (DiagramV5.of_empty w) G F static checked src

/-- The executable computation and the actual run give the association directly. -/
example : ∃ b : Body, b.SameInput unusedParameterConstructorBody ∧
    @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
    ∃ m, diagramV5.Assoc b constructorEmitted m :=
  let ⟨d, h⟩ := unusedParameter_computed
  DiagramV5.attempt_associated _ d h
    Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor.unusedParameter_run
    constructor_accepted

/-- Initial matching, freshness and the empty-witness elimination at the
associated unused-parameter body. -/
example : ∃ (b : Body) (m : ContextMap b.ctx constructorEmitted.Γ),
    b.SameInput unusedParameterConstructorBody ∧ LowerFresh b constructorEmitted ∧
    (∀ src : Source.EMState b.E b.ctx, ∃ tgt : State constructorEmitted.C constructorEmitted.Γ,
      m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env ∧ diagramV5.globRel src.2 tgt) := by
  obtain ⟨r⟩ := unusedParameter_attached
  let w := DiagramV5.EmptyWitness.ofAttached r
  exact ⟨_, _, w.same, w.lower_fresh ⟨w.receipt.1, w.receipt.2.1, w.receipt.2.2.1⟩,
    DiagramV5.initial_matching (DiagramV5.of_empty w)⟩

/-- Exact two-way elimination of the V5 association. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) :
    diagramV5.Assoc b u m ↔
      diagramV4Ordinary.Assoc b u m ∨ Nonempty (DiagramV5.EmptyWitness b u m) :=
  DiagramV5.assoc_iff

/-- At a loop, V5 is exactly the V4 width diagram. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) (loop : b.site = .loop) :
    diagramV5.Assoc b u m ↔ DiagramV4.AssocWidths b u m :=
  DiagramV5.loop_iff loop

/-- At a recursive site, V5 adds nothing to V4. -/
example (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) {d rho ctor sf Γf funs k rf s}
    (site : b.site = .recursive d rho ctor sf Γf funs k rf s) :
    diagramV5.Assoc b u m ↔ diagramV4Ordinary.Assoc b u m :=
  DiagramV5.recursive_iff site

/-! ## Retained V4 controls -/

/-- The genuine constructor fixture keeps its V4 association. -/
theorem constructor_v4_associated :
    ∃ b : Body, b.SameInput constructorBody ∧
      @ProductionV2 productionNames b constructorEmitted ∧ Accepted constructorEmitted ∧
      ∃ m, diagramV5.Assoc b constructorEmitted m := by
  obtain ⟨b, same, receipt, accepted, m, assoc⟩ :=
    Solidity.Examples.Lowering.Sim.CalleeResidualV4.constructor_correspondence
  exact DiagramV5.of_v4_associated
    ⟨b, same, receipt, accepted, m, DiagramV4.of_widths (DiagramV4.of_assocV4 assoc)⟩

/-- The old unchecked control keeps its V3 association. -/
example : diagramV5.Assoc Coverage.uncheckedBody Coverage.uncheckedEmitted ContextMap.empty :=
  DiagramV5.of_assocV3 UncheckedV2.unchecked_associated

/-! ## Ordinary residuals: obstruction retained -/

example (b : Body) (same : b.SameInput metadataFreeBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) : ¬ diagramV5.Assoc b constructorEmitted m :=
  DiagramV5.metadataFree_no_association b same m

example (b : Body) (same : b.SameInput unusedParameterBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) : ¬ diagramV5.Assoc b constructorEmitted m :=
  DiagramV5.unusedParameter_no_association b same m

/-- Counterexample trace to V5 coverage, with the original kernel premise. -/
example (hk : Solidity.Goals.elabKernelTotal) : ¬ @Diagram.TotalV2 productionNames diagramV5 :=
  DiagramV5.metadataFree_not_totalV2 hk

/-- The ordinary unused-parameter run is a second, independent counterexample. -/
example (hk : Solidity.Goals.elabKernelTotal) : ¬ @Diagram.TotalV2 productionNames diagramV5 :=
  DiagramV5.unusedParameter_not_totalV2 hk

#print axioms Solidity.Correctness.Lowering.Sim.DiagramV5.assoc_iff_branches
#print axioms Solidity.Correctness.Lowering.Sim.DiagramV5.frame_matching
#print axioms Solidity.Correctness.Lowering.Sim.DiagramV5.EmptyWitness.runtime
#print axioms Solidity.Correctness.Lowering.Sim.DiagramV5.metadataFree_not_totalV2
#print axioms metadataFree_associated
#print axioms unusedParameter_associated
#print axioms unusedParameter_no_header
#print axioms metadataFree_frame_runtime
#print axioms constructor_v4_associated

end Solidity.Examples.Lowering.Sim.DiagramV5

import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4.Constructor

/-! # Lowering association diagram, V5

Additive association only (H11597). `DiagramV5.Assoc` keeps every branch of
`DiagramV4.AssocOrdinary` (V3, checked overflow, constructor, width-preserving and
ordinary callee) and adds the empty-body constructor branch exported by
`ConstructorPrototype`, which covers the metadata-free and unused-parameter
constructor residual controls of `CalleeResidualV4.Constructor`.

The new branch requires the actual executable computation
(`ConstructorPrototype.attempt`), the original production receipt, the resolved
Source fixed as the deterministic candidate, `SameInput`, the receipt and empty
placement at the associated body, capture alignment and storage typing. It does
not reconstruct a header slot, invent a target slot or erase a parameter.

Every non-association field stays that of the frozen V3 diagram. Initial and
transactional-frame matching are proved from the existing relations; the empty
branch also re-exports the existing nil runtime. Accepted-input coverage
(`TotalV2`, still refuted by the ordinary metadata-free fixture), full simulation
of the other branches and session-lift composition remain obligations of
`Solidity.Goals.loweringBySimulationV3`, which this module does not discharge. -/
namespace Solidity.Correctness.Lowering.Sim

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)

namespace DiagramV5

/-- An empty-body constructor association. `original` is the actual production
input; the associated body is exactly the candidate computed from it. -/
structure EmptyWitness (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) where
  original : Body
  attached : ConstructorPrototype.Attached original u
  candidate : attached.data.candidate = b
  same : b.SameInput original
  receipt : @ProductionV2 productionNames b u
  placement : u.Γ = [] ∧ u.output.names = []
  aligned : ConstructorV4.CaptureAligned m
  typed : StorageTyped b.E u.C

/-- Retain every V4 branch and add only the empty-body constructor witness. -/
def Assoc (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  DiagramV4.AssocOrdinary b u m ∨ Nonempty (EmptyWitness b u m)

/-! ## Introduction -/

/-- The attached prototype supplies every witness field at its own candidate. -/
def EmptyWitness.ofAttached {o : Body} {u : Emitted} (r : ConstructorPrototype.Attached o u) :
    EmptyWitness r.data.candidate u r.map where
  original := o
  attached := r
  candidate := rfl
  same := r.data.same_input
  receipt := r.receipt
  placement := r.placement
  aligned := r.aligned
  typed := r.data.storage_typed

/-- Any aligned map at the candidate yields the witness; the remaining fields
are derived from the attachment. -/
def EmptyWitness.ofCandidate {b o : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (r : ConstructorPrototype.Attached o u) (candidate : r.data.candidate = b)
    (aligned : ConstructorV4.CaptureAligned m) : EmptyWitness b u m := by
  subst candidate
  exact { EmptyWitness.ofAttached r with aligned }

theorem of_ordinary {b u m} (h : DiagramV4.AssocOrdinary b u m) : Assoc b u m := Or.inl h

theorem of_assocV3 {b u m} (h : UncheckedV2.AssocV3 b u m) : Assoc b u m :=
  of_ordinary (DiagramV4.of_widths (DiagramV4.of_assocV4 (DiagramV4.of_assocV3 h)))

theorem of_checked {b u m} (h : CheckedOverflowV4.AssocV4 b u m) : Assoc b u m :=
  of_ordinary (DiagramV4.of_widths (DiagramV4.of_assocV4 (DiagramV4.of_checked h)))

theorem of_constructor {b u m} (h : ConstructorV4.AssocV4 b u m) : Assoc b u m :=
  of_ordinary (DiagramV4.of_widths (DiagramV4.of_assocV4 (DiagramV4.of_constructor h)))

theorem of_width {b u m} (h : DiagramV4.WidthAssoc b u m) : Assoc b u m :=
  of_ordinary (DiagramV4.of_widths (Or.inr h))

theorem of_ordinaryCallee {b u m} (h : OrdinaryCalleeV4.AssocV4 b u m) : Assoc b u m :=
  of_ordinary (DiagramV4.of_ordinary h)

theorem of_empty {b u m} (w : EmptyWitness b u m) : Assoc b u m := Or.inr ⟨w⟩

theorem of_attached {o u} (r : ConstructorPrototype.Attached o u) :
    Assoc r.data.candidate u r.map :=
  of_empty (EmptyWitness.ofAttached r)

/-! ## Elimination -/

/-- Exact elimination: the previous complete diagram or an empty witness. -/
theorem assoc_iff {b u m} : Assoc b u m ↔
    DiagramV4.AssocOrdinary b u m ∨ Nonempty (EmptyWitness b u m) := Iff.rfl

/-- Elimination into every retained branch, each with its original interface. -/
theorem assoc_iff_branches {b u m} : Assoc b u m ↔
    UncheckedV2.AssocV3 b u m ∨ CheckedOverflowV4.AssocV4 b u m ∨
      Nonempty (ConstructorV4.Witness b u m) ∨ DiagramV4.WidthAssoc b u m ∨
      Nonempty (OrdinaryCalleeV4.Witness b u m) ∨ Nonempty (EmptyWitness b u m) := by
  constructor
  · rintro ((((checked | old | ctor) | width) | ordinary) | empty)
    · exact Or.inr (Or.inl checked)
    · exact Or.inl old
    · exact Or.inr (Or.inr (Or.inl ctor))
    · exact Or.inr (Or.inr (Or.inr (Or.inl width)))
    · rcases ordinary with (old | ctor) | ordinary
      · exact Or.inl old
      · exact Or.inr (Or.inr (Or.inl ctor))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ordinary))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr empty))))
  · rintro (old | checked | ctor | width | ordinary | empty)
    · exact of_assocV3 old
    · exact of_checked checked
    · exact of_constructor (Or.inr ctor)
    · exact of_width width
    · exact of_ordinaryCallee (Or.inr ordinary)
    · exact Or.inr empty

/-- The witness site is the original constructor site with empty caller. -/
theorem EmptyWitness.site {b u m} (w : EmptyWitness b u m) :
    b.site = .callee w.attached.data.decl w.attached.data.rho true false []
      w.attached.data.funs w.attached.data.counter := by
  rw [w.same.1, w.attached.data.siteEq, w.attached.data.callerEq]

theorem EmptyWitness.ctx_empty {b u m} (w : EmptyWitness b u m) : b.ctx = [] := by
  rw [← w.candidate]
  exact w.attached.data.ctx_empty

theorem EmptyWitness.resolved_nil {b u m} (w : EmptyWitness b u m) :
    b.input.resolved = .block .nil := by
  have h := w.attached.data.resolved_nil
  rw [w.candidate] at h
  exact h

theorem EmptyWitness.raw_nil {b u m} (w : EmptyWitness b u m) : b.input.raw = [] := by
  rw [w.same.2.1]
  exact w.attached.data.rawEq

theorem EmptyWitness.program_nil {b u m} (w : EmptyWitness b u m) :
    u.output.program = ⟨u.Γ, .nil⟩ :=
  w.attached.program_nil

/-- Empty witnesses occur only at constructor sites. -/
theorem EmptyWitness.not_ordinary {b u m} (w : EmptyWitness b u m) {d rho sf Γf funs k}
    (site : b.site = .callee d rho false sf Γf funs k) : False := by
  have h := w.site
  rw [site] at h
  cases h

/-- Empty witnesses add no loop association. -/
theorem EmptyWitness.not_loop {b u m} (w : EmptyWitness b u m) (loop : b.site = .loop) : False := by
  have h := w.site
  rw [loop] at h
  cases h

theorem EmptyWitness.not_recursive {b u m} (w : EmptyWitness b u m) {d rho ctor sf Γf funs k rf s}
    (site : b.site = .recursive d rho ctor sf Γf funs k rf s) : False := by
  have h := w.site
  rw [site] at h
  cases h

/-- Capture alignment is supplied by every branch. -/
theorem Assoc.captureAligned {b u m} (h : Assoc b u m) : ConstructorV4.CaptureAligned m :=
  h.elim (fun h => h.captureAligned) (fun ⟨w⟩ => w.aligned)

/-- Storage typing is supplied by every branch. -/
theorem Assoc.storageTyped {b u m} (h : Assoc b u m) : StorageTyped b.E u.C :=
  h.elim (fun h => h.storageTyped) (fun ⟨w⟩ => w.typed)

/-- At loops V5 is exactly the V4 width diagram. -/
theorem loop_iff {b u m} (loop : b.site = .loop) : Assoc b u m ↔ DiagramV4.AssocWidths b u m := by
  constructor
  · rintro (old | w)
    · exact (DiagramV4.loopOrdinary_iff loop).mp old
    · obtain ⟨w⟩ := w
      exact (w.not_loop loop).elim
  · exact fun h => of_ordinary (DiagramV4.of_widths h)

/-- At ordinary callee sites V5 adds nothing to V4. -/
theorem ordinary_iff {b u m} {d rho sf Γf funs k}
    (site : b.site = .callee d rho false sf Γf funs k) :
    Assoc b u m ↔ DiagramV4.AssocOrdinary b u m := by
  constructor
  · rintro (old | w)
    · exact old
    · obtain ⟨w⟩ := w
      exact (w.not_ordinary site).elim
  · exact of_ordinary

/-- At recursive sites V5 adds nothing to V4. -/
theorem recursive_iff {b u m} {d rho ctor sf Γf funs k rf s}
    (site : b.site = .recursive d rho ctor sf Γf funs k rf s) :
    Assoc b u m ↔ DiagramV4.AssocOrdinary b u m := by
  constructor
  · rintro (old | w)
    · exact old
    · obtain ⟨w⟩ := w
      exact (w.not_recursive site).elim
  · exact of_ordinary

end DiagramV5

/-- Additive successor: every non-association field remains frozen V3. -/
def diagramV5 : Diagram := { diagramV4Ordinary with Assoc := DiagramV5.Assoc }

namespace DiagramV5

theorem diagramV5_fields :
    diagramV5.fuel = diagramV3.fuel ∧
    (@Diagram.valRel diagramV5 = @Diagram.valRel diagramV3) ∧
    (@Diagram.globRel diagramV5 = @Diagram.globRel diagramV3) := ⟨rfl, rfl, rfl⟩

/-- Initial matching is total for every associated body. -/
theorem initial_matching {b u m} (h : diagramV5.Assoc b u m) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ, m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env ∧
      diagramV5.globRel src.2 tgt :=
  OrdinaryCalleeV4.initial_matching_of_alignment (Assoc.captureAligned h)
    (Assoc.storageTyped h) src

/-- Matching at exactly the original non-static, checked transactional frames. -/
theorem frame_matching [FreshNames] : diagramV5.FrameTotal := by
  intro b u m _ _ assoc G F static checked src
  have h : Assoc b u m := assoc
  exact OrdinaryCalleeV4.frame_matching_of_alignment h.captureAligned h.storageTyped
    G F static checked src

/-- Producer freshness of the empty branch, from the actual production run. -/
theorem EmptyWitness.lower_fresh {b u m} (w : EmptyWitness b u m)
    (produced : @Production productionNames b u) : LowerFresh b u := by
  obtain ⟨o, r, rfl, -, -, -, -, -⟩ := w
  exact r.lower_fresh produced

/-- The empty branch discharges the forward, stability and backward runtime
clauses for every matched state, at the map it associates. -/
theorem EmptyWitness.runtime {b u m} (w : EmptyWitness b u m) :
    ∃ emb : Thin u.Γ u.output.program.1,
    ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
      (src : Source.EMState b.E b.ctx) (tgt : State u.C u.Γ),
      m.Related (fun τ v => diagramV5.valRel τ v) src.1 tgt.env → diagramV5.globRel src.2 tgt →
      FrameRel G F tgt →
      (∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        diagramV5.Final m emb (sourceRun b G F n nps ph src)
          (u.output.program.2.runF (diagramV5.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src) ∧
      (∀ n, u.output.program.2.runF n tgt ≠ .error .diverge →
        ∃ j, diagramV5.Final m emb (sourceRun b G F j nps ph src)
          (u.output.program.2.runF n tgt)) :=
  ConstructorNilRuntime.runtime w.resolved_nil u.output.program w.program_nil m

/-- Same-input association from an attached prototype of the actual input,
retaining the complete production receipt and acceptance. -/
theorem empty_associated (original : Body) {u : Emitted}
    (r : ConstructorPrototype.Attached original u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV5.Assoc b' u m :=
  ⟨_, r.data.same_input, r.receipt, accepted, _, of_attached r⟩

/-- A successful computation on an actual production run is attached and associated. -/
theorem attempt_associated (original : Body) {u : Emitted}
    (data : ConstructorPrototype.Data original u)
    (computation : ConstructorPrototype.attempt original u = .ok data)
    (production : @ProductionV2 productionNames original u) (accepted : Accepted u) :
    ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV5.Assoc b' u m :=
  empty_associated original ⟨data, computation, production⟩ accepted

/-- Every V4 same-input association carries over unchanged. -/
theorem of_v4_associated {original : Body} {u : Emitted}
    (h : ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV4Ordinary.Assoc b' u m) :
    ∃ b' : Body, b'.SameInput original ∧ @ProductionV2 productionNames b' u ∧
      Accepted u ∧ ∃ m, diagramV5.Assoc b' u m := by
  obtain ⟨b', same, receipt, accepted, m, assoc⟩ := h
  exact ⟨b', same, receipt, accepted, m, of_ordinary assoc⟩

/-- V5 coverage implies nothing beyond V4 at the exact empty-table ordinary site:
the residual obstruction survives. -/
theorem ordinary_empty_no_association (b : Body) (d : FunDecl)
    (site : b.site = .callee d [] false false [] [] 0)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ)
    (refused : ¬ Nonempty (OrdinaryCalleeV4.Witness b
      CoverageV3.Callee.constructorEmitted m)) :
    ¬ diagramV5.Assoc b CoverageV3.Callee.constructorEmitted m := by
  intro assoc
  have assoc : Assoc b _ m := assoc
  exact CalleeResidualV4.ordinary_empty_no_association b d site m refused
    ((ordinary_iff site).mp assoc)

/-- The ordinary metadata-free fixture still has no V5 association. -/
theorem metadataFree_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.metadataFreeBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV5.Assoc b CoverageV3.Callee.constructorEmitted m :=
  ordinary_empty_no_association b CoverageV3.Callee.metadataFreeDeclaration same.1 m
    (CalleeResidualV4.metadataFree_no_witness b same m)

/-- The ordinary unused-parameter fixture still has no V5 association. -/
theorem unusedParameter_no_association (b : Body)
    (same : b.SameInput CoverageV3.Callee.unusedParameterBody)
    (m : ContextMap b.ctx CoverageV3.Callee.constructorEmitted.Γ) :
    ¬ diagramV5.Assoc b CoverageV3.Callee.constructorEmitted m :=
  ordinary_empty_no_association b CoverageV3.Callee.unusedParameterDeclaration same.1 m
    (CalleeResidualV4.unusedParameter_no_witness b same m)

/-- Counterexample trace for V5 coverage: the accepted ordinary metadata-free run
has no same-input V5 association, so `TotalV2` fails under the original premise. -/
theorem metadataFree_not_totalV2 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV5 := by
  intro total
  obtain ⟨b, same, m, assoc⟩ := total _ _
    (CoverageV3.Callee.metadataFree_production hk) CoverageV3.Callee.constructor_accepted
  exact metadataFree_no_association b same m assoc

/-- The ordinary unused-parameter run separately refutes the same coverage. -/
theorem unusedParameter_not_totalV2 (hk : Solidity.Goals.elabKernelTotal) :
    ¬ @Diagram.TotalV2 productionNames diagramV5 := by
  intro total
  obtain ⟨b, same, m, assoc⟩ := total _ _
    (CoverageV3.Callee.unusedParameter_production hk) CoverageV3.Callee.constructor_accepted
  exact unusedParameter_no_association b same m assoc

end DiagramV5
end Solidity.Correctness.Lowering.Sim

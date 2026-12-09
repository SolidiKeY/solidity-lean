import Solidity.Correctness.Lowering.Total.ObservationRefinement

/-! Stage 1 of the statement-first split (H9364): the full-domain loop
observation policy, stated apart from the annotation-preserving proposal and
projected from it. Policies and refinement only. Decoder and Source
association coverage, exact concrete compatibility, the simulation relation,
canonical goal binding and adoption stay with the Stage 2 review and their
existing owners. Frozen V2 and the canonical Unstated goal are unchanged and
not implied. No instance is supplied. -/
namespace Solidity.Correctness.Lowering.Total.SemanticAdapter.Stage1

open Solidity.Roadmap Solidity.Roadmap.G49Final
open DraftV3 (Outcome forget Policy CoupledRefinement)
open AnnotationInputProposal (Specification ProposedContract RetainedObligations)

/-- One side of the policy: every environment is allowed and every horizon is
ready. The rich family projects exactly to the ordinary one, and its distinct
exhausted terminal is exactly the side's own exhaustion of the actual result.
Consistent ordered event prefixes are part of both policies (`SideLaws.richConsistent`,
`SideLaws.ordinaryConsistent`). -/
structure SideLaws {Env : Type} {Result : Env → Type} {execute : (e : Env) → Nat → Result e}
    (rich : Policy execute) (ordinary : ObservationPolicy execute)
    (exhausted : Env → Nat → Prop) : Prop where
  executions : ∀ e, ordinary.allowed e
  resources : ∀ e n, ordinary.behaviour.Ready e n
  projection : ∀ e n, forget (rich.observe e n (execute e)) = ordinary.observe e n (execute e)
  exhaustion : ∀ e n, (rich.observe e n (execute e)).final = some .exhausted ↔ exhausted e n

/-- The Source side reads only the annotated Source executor: no target
program or state is an argument of its exhaustion. -/
abbrev SourceLaws (spec : Specification) (a : LoopExhaustionReference.Program) : Prop :=
  SideLaws (spec.source a) (spec.ordinary a)
    (fun e n => LoopExhaustionReference.Exhausted (LoopExhaustionReference.execute a e n))

/-- The target side reads exhaustion from the actual intrinsic run. -/
abbrev TargetLaws (spec : Specification) (i : RawSourceInterpretation)
    {C : Contract} {Γ : Ctx} (p : Blk C Γ) : Prop :=
  SideLaws (spec.target p) (i.target p) (fun t _ => p.2.run t = .error .exhausted)

/-- **Stage 1 policy statement.** Exact successful-request admission with no
premise or exclusion; all legacy and annotated Source environments and all
target environments with every horizon ready; exact projections to the legacy
alphabet and independent exhaustion on each side; the legacy projection
equations; and, for every successful pipeline of every associated input, both
directions of the coupled certificate. That certificate retains legacy
`PassCorrect` and shares its environment abstraction (sound and onto) and its
resource translation with the rich certificate.

Which inputs are associated (coverage, erasure, decoder agreement) is a
Stage 2 obligation: this statement alone does not establish it. -/
structure Statement (spec : Specification) (i : RawSourceInterpretation) : Prop where
  admission : ∀ r, i.entry r ↔ r.Succeeds
  legacySourceExecutions : ∀ s e, (i.source s).allowed e
  legacySourceResources : ∀ s e n, (i.source s).behaviour.Ready e n
  source : ∀ a, SourceLaws spec a
  target : ∀ {C Γ} (p : Blk C Γ), TargetLaws spec i p
  legacyExecution : ∀ s (e : SourceExecution s) n,
    LoopExhaustionReference.forget
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e n) =
        some (e.result n)
  legacyPolicy : ∀ s (e : SourceExecution s) n,
    (spec.ordinary (LoopExhaustionReference.Program.ofSource s)).observe e n
      (LoopExhaustionReference.execute (LoopExhaustionReference.Program.ofSource s) e) =
        (i.source s).observe e n e.result
  refinement : ∀ (r : Request) o after parts (p : Blk r.contract r.context.ctx) a,
    spec.associated r a → r.pipeline o after parts p →
      Nonempty (CoupledRefinement (spec.ordinary a) (i.target p) (spec.source a) (spec.target p))

section

variable {Env : Type} {Result : Env → Type} {execute : (e : Env) → Nat → Result e}
variable {rich : Policy execute} {ordinary : ObservationPolicy execute}
variable {exhausted : Env → Nat → Prop}

/-- The rich family has consistent ordered event prefixes at every horizon. -/
theorem SideLaws.richConsistent (_ : SideLaws rich ordinary exhausted) (e : Env) :
    Prefixes.Consistent (fun n => rich.observe e n (execute e)) :=
  rich.consistent e

theorem SideLaws.ordinaryConsistent (_ : SideLaws rich ordinary exhausted) (e : Env) :
    Prefixes.Consistent (fun n => ordinary.observe e n (execute e)) :=
  ordinary.consistent e

/-- A completed rich terminal is ordinary and survives the projection. -/
theorem SideLaws.completed (h : SideLaws rich ordinary exhausted) {e : Env} {n : Nat}
    {o : Roadmap.Outcome} (seen : (rich.observe e n (execute e)).final = some (.completed o)) :
    (ordinary.observe e n (execute e)).final = some o ∧ ¬ exhausted e n := by
  refine ⟨?_, fun ex => ?_⟩
  · rw [← h.projection]
    simp [forget, seen]
  · have := (h.exhaustion e n).mpr ex
    rw [seen] at this
    cases this

/-- An exhausted terminal has no legacy terminal. -/
theorem SideLaws.exhausted_forget (h : SideLaws rich ordinary exhausted) {e : Env} {n : Nat}
    (ex : exhausted e n) : (ordinary.observe e n (execute e)).final = none := by
  rw [← h.projection]
  simp [forget, (h.exhaustion e n).mpr ex]

end

section

variable {SE TE : Type} {SR : SE → Type} {TR : TE → Type}
variable {se : (e : SE) → Nat → SR e} {te : (e : TE) → Nat → TR e}
variable {sl : ObservationPolicy se} {tl : ObservationPolicy te}
variable {sr : Policy se} {tr : Policy te}

/-- Forward direction of the rich certificate, read through the legacy
environment abstraction and forward resource map it shares. -/
theorem forward (c : CoupledRefinement sl tl sr tr) (e : TE) (n : Nat) (allowed : tl.allowed e)
    (ready : sl.behaviour.Ready (c.legacy.envAbs e) n) :
    tl.behaviour.Ready e (c.legacy.need e n) ∧
      (sr.observe (c.legacy.envAbs e) n (se _)).Le (tr.observe e (c.legacy.need e n) (te e)) := by
  have h := c.rich.need_ok () trivial e n allowed ready.1 ready.2.1 ready.2.2
  rw [c.need_eq] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- Backward direction of the rich certificate under the shared abstraction. -/
theorem back (c : CoupledRefinement sl tl sr tr) (e : TE) (n : Nat) (allowed : tl.allowed e)
    (admissible : tl.admissible n) (guard : tl.guard e n) :
    ∃ m, sl.admissible m ∧ sl.guard (c.legacy.envAbs e) m ∧
      (tr.observe e n (te e)).Le (sr.observe (c.legacy.envAbs e) m (se _)) :=
  c.rich.back () trivial e n allowed admissible guard

/-- The rich certificate is sound and onto for the same abstraction. -/
theorem envSound (c : CoupledRefinement sl tl sr tr) (e : TE) (allowed : tl.allowed e) :
    sl.allowed (c.legacy.envAbs e) :=
  c.rich.envSound e allowed

theorem envOnto (c : CoupledRefinement sl tl sr tr) (e : SE) (allowed : sl.allowed e) :
    ∃ e', tl.allowed e' ∧ c.legacy.envAbs e' = e :=
  c.rich.envOnto e allowed

end

/-- The annotation-preserving proposal projects to the Stage 1 statement:
every Stage 1 field is retained and the bound's coupled certificates are kept.
The Stage 2 fields (V1, full domain, association, decoder, initial matching,
relation) and the bound's simulation witnesses are dropped. -/
theorem ofProposed {spec : Specification}
    {rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C}
    {b : SemanticBoundary} {i : RawSourceInterpretation}
    {decode : Request → Option SourceProgram}
    (h : ProposedContract spec rel b i decode) : Statement spec i where
  admission := h.admission
  legacySourceExecutions := h.legacySourceExecutions
  legacySourceResources := h.legacySourceResources
  source a := ⟨h.sourceExecutions a, h.sourceResources a, h.sourceProjection a, h.sourceExhaustion a⟩
  target p := ⟨h.targetExecutions p, h.targetResources p, h.targetProjection p, h.targetExhaustion p⟩
  legacyExecution := h.legacyExecution
  legacyPolicy := h.legacyPolicy
  refinement r o after parts p a associated pipeline := by
    obtain ⟨_, _, _, _, _, c, _⟩ := h.bound r o after parts p a associated pipeline
    exact ⟨c⟩

/-- The retained ledger keeps frozen V2 beside Stage 1; neither implies the other. -/
theorem ofRetained {spec : Specification}
    {rel : (E : Source.Env) → (C : Contract) → Simulation.StateRelation E C}
    {b : SemanticBoundary} {i : RawSourceInterpretation}
    {decode : Request → Option SourceProgram}
    (h : RetainedObligations spec rel b i decode) :
    LowerLoopsCorrectContractV2 rel b i decode ∧ Statement spec i :=
  ⟨h.1, ofProposed h.2⟩

end Solidity.Correctness.Lowering.Total.SemanticAdapter.Stage1

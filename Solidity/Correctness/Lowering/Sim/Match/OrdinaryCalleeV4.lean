import Solidity.Correctness.Lowering.Sim.Match.ConstructorV4
import Solidity.Correctness.Lowering.Total.Versions.CalleeBinding.Frame

/-!
Explicit ordinary-callee reconstruction for `Solidity.Goals.loweringBySimulationV3`.
The selected declaration is explicit; membership in the emitted function table is not required.
These conditional producer certificates reuse the published binding machinery;
the additive association retains precise input relations and does not establish
universal reconstruction, accepted-input coverage or simulation.
-/
namespace Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4
open Solidity.Goals.Shrink.Lowering
open Total.Version
open Solidity.Lowering.V07 (ContextMap)

abbrev Site := ConstructorV4.Site

/-- Keep the ambient declarations and prepend the explicit ordinary callee in
its Source reconstruction only. The inert model label does not replace retained
Source metadata. Every component refusal is propagated unchanged. -/
def produce (site : Site) (C : Solidity.Contract) (d : FunDecl) :
    Option CalleeBinding.Output := do
  let parts ← Total.Decode.Constructor.declarationParts site.tables site.registry C
  CalleeBinding.fromFunctions site.tables site.registry site.settings site.scope
    parts (("", d) :: C.funs) 0

/-- A success selects the explicit declaration's translation in the actual unit,
with its actual resolution, frame and complete elaborated program body. -/
theorem produce_bound {site : Site} {C : Solidity.Contract} {d : FunDecl}
    {s : CalleeBinding.Output} (h : produce site C d = some s) :
    ∃ parts unit,
      Total.Decode.Constructor.declarationParts site.tables site.registry C = some parts ∧
      Total.Decode.Callee.withFunctions site.tables site.registry site.scope
        parts (("", d) :: C.funs) = some unit ∧
      s.source.res = Source.resolveUnit site.settings unit ∧
      Total.Decode.Callee.fromMetadata site.tables site.registry site.scope d = some s.declaration ∧
      s.declaration ∈ s.source.res.env.decls ∧
      CalleeBinding.fromResolution (Source.resolveUnit site.settings unit) s.declaration = some s ∧
      s.declaration.frame? s.source.res.env = some s.frame ∧
      s.source.prog.body s.declaration = some s.body ∧
      (Source.elabBody s.source.res.env s.declaration).map Subtype.val = some s.body := by
  simp only [produce, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨parts, hp, hs⟩ := h
  obtain ⟨unit, hu, hr, hd, hm, hb⟩ :=
    CalleeBinding.fromFunctions_bound hs (show (("", d) :: C.funs)[0]? = some ("", d) from rfl)
  obtain ⟨_, _, _, hf, hprog, hbody⟩ := CalleeBinding.fromResolution_bound hb
  exact ⟨parts, unit, hp, hu, hr, hd, hm, hb, hf, hprog, hbody⟩

/-- The selected frame retains arbitrary original parameter and return slots,
body spelling and flags, by the existing function-frame certificate. -/
theorem produce_function {site : Site} {C : Solidity.Contract} {d : FunDecl}
    {s : CalleeBinding.Output} (h : produce site C d = some s) :
    ∃ source visibility body, d.sourceDecl = some source ∧
      Total.Decode.Callee.ordinaryVisibility source.callable = some visibility ∧
      Total.Decode.Tables.WithExpr.items site.tables
        (Total.Decode.Calls.expr site.tables site.registry) .body d.body = some body ∧
      s.frame.body = body ∧
      s.frame.names = d.params.map (fun p => some p.1) ∧
      s.frame.rnames = d.rets.map (fun p => some p.1) ∧
      Total.Decode.Callee.Slots d.widths d.params s.frame.ps ∧
      Total.Decode.Callee.Slots d.widths d.rets s.frame.rs ∧
      s.frame.msgValue = Source.readsValue (some visibility)
        (Total.Decode.Callee.sourceMutability source.mutability) ∧
      s.frame.inModifier = false := by
  simp only [produce, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨parts, _, hs⟩ := h
  exact CalleeBinding.fromFunctions_frame hs
    (show (("", d) :: C.funs)[0]? = some ("", d) from rfl)

/-- The exact retained Source identity and assembly certificate also expose the
ordered modifier spelling and function node through `functionDecl_faithful`.
No alias-lookup equivalence is inferred from indexed declaration selection. -/
theorem produce_header {site : Site} {C : Solidity.Contract} {d : FunDecl}
    {s : CalleeBinding.Output} (h : produce site C d = some s) :
    ∃ source visibility, d.sourceDecl = some source ∧
      Total.Decode.Callee.ordinaryVisibility source.callable = some visibility ∧
      Total.Decode.Callee.functionDecl site.tables site.registry site.scope source.name
        (some visibility) (Total.Decode.Callee.sourceMutability source.mutability) d =
          some s.declaration ∧
      s.declaration.name = source.name ∧ s.declaration.scope = some site.scope := by
  obtain ⟨_, _, _, _, _, hd, _⟩ := produce_bound h
  exact Total.Decode.Callee.fromMetadata_header hd

/-- The actual resolved body has the frame's slots and local types; no
independently supplied body or context is substituted. -/
theorem produce_body_frame {site : Site} {C : Solidity.Contract} {d : FunDecl}
    {s : CalleeBinding.Output} (h : produce site C d = some s) :
    s.body.ps = s.frame.ps ∧ s.body.rs = s.frame.rs ∧
      s.body.inModifier = s.frame.inModifier ∧ s.body.locals = Source.tysOf s.frame.locals := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, _, hb⟩ := produce_bound h
  obtain ⟨f, _, hf', ⟨_, hp, hr, hm, hl, _, _⟩, _⟩ := Source.mem_of_map_val hb
  have same : f = s.frame := Option.some.inj (hf'.symm.trans hf)
  subst f
  exact ⟨hp, hr, hm, hl⟩

/-- Refusal at declaration reconstruction remains a genuine producer refusal. -/
theorem produce_refuses_parts {site : Site} {C : Solidity.Contract} (d : FunDecl)
    (h : Total.Decode.Constructor.declarationParts site.tables site.registry C = none) :
    produce site C d = none := by
  simp only [produce, h, Option.bind_eq_bind, Option.bind_none]

/-- Absent retained metadata is an actual refusal, not an accepted-input exclusion. -/
theorem produce_missing_metadata {site : Site} {C : Solidity.Contract} {d : FunDecl}
    (hm : d.sourceDecl = none) : produce site C d = none := by
  cases hp : produce site C d with
  | none => rfl
  | some s =>
      obtain ⟨source, _, hs, _⟩ := produce_header hp
      rw [hm] at hs
      cases hs

/-- Existing capture alignment and storage typing suffice for every initial
Source state; no initial-state restriction or producer success is assumed. -/
theorem initial_matching_of_alignment {b : Body} {u : Emitted}
    {m : ContextMap b.ctx u.Γ} (aligned : ConstructorV4.CaptureAligned m)
    (typed : StorageTyped b.E u.C) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt := by
  obtain ⟨env, related⟩ := aligned.locals b.E.layout u.C [] src.1
  obtain ⟨storage, funds, glob⟩ := globRel_total typed src.2 env
  exact ⟨_, related, glob⟩

/-- The same existing relations give a match at every transactional frame,
retaining the published static and checked premises. -/
theorem frame_matching_of_alignment {b : Body} {u : Emitted}
    {m : ContextMap b.ctx u.Γ} (aligned : ConstructorV4.CaptureAligned m)
    (typed : StorageTyped b.E u.C) (G : Source.Glob b.E) (F : Source.Fr)
    (static : F.static = false) (checked : F.checked = true)
    (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt ∧ frameRel G F tgt := by
  obtain ⟨env, related⟩ := aligned.locals b.E.layout u.C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame typed src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

/-- Retain actual production, caller placement, typed state and renamed slots,
with no bound on parameter or capture count. -/
structure Witness (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) where
  site : Site
  callee : Total.CalleeRequest
  binding : CalleeBinding.Output
  selected : siteCallee b.site = some callee
  ordinary : callee.constructor = false
  produced : produce site u.C callee.declaration = some binding
  receipt : @ProductionV2 productionNames b u
  reads : Reads b (AssociationV2.program binding)
  aligned : ConstructorV4.CaptureAligned m
  slots : ConstructorV4.RenamedSlots m callee binding.frame
  typed : StorageTyped b.E u.C
/-- Additive association: the existing branch is retained verbatim. -/
def AssocV4 (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  ConstructorV4.AssocV4 b u m ∨ Nonempty (Witness b u m)
/-- The actual lowering receipt is at the ordinary endpoint. -/
theorem Witness.lowered {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (w : Witness b u m) :
    b.input.raw = w.callee.declaration.body ∧
      Total.SuccessfulCalleeBodyRun productionNames u.C w.callee.declaration w.callee.names
        false w.callee.selfFrame w.callee.locals b.input.scope b.input.before
        ⟨u.output.raw, u.output.afterLower⟩ := by
  have success : (request b u).success ⟨u.output.raw, u.output.afterLower⟩ := by
    have selected := w.selected
    have lower := w.receipt.1
    cases hs : b.site <;> simp only [siteCallee, hs, Option.some.injEq] at selected
    · cases selected
    · simp only [Lowered, hs] at lower
      simpa only [request, hs, siteCallee, Total.Request.success] using And.intro lower.1 lower.2.2
    · simp only [Lowered, hs] at lower
      simpa only [request, hs, siteCallee, Total.Request.success] using And.intro lower.1 lower.2.2
  have h := (CalleeBinding.success_callee w.selected).mp success
  rw [w.ordinary] at h
  exact h
/-- The actual elaborator scope at either callee endpoint is checked. -/
theorem Witness.checked {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (w : Witness b u m) : u.output.elabScope.unchecked = false := by
  have thread := w.receipt.2.2.1
  have selected := w.selected
  cases hs : b.site <;> simp only [hs, Threaded] at thread
  · simp only [hs, siteCallee] at selected
    cases selected
  · rw [thread.2.2]; rfl
  · rw [thread.2.2]; rfl
/-- Retain the complete callee frame and production name placement. -/
theorem Witness.placement {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (w : Witness b u m) :
    u.Γ = (@ECtx.toNCtx productionNames w.callee.locals).ctx ∧
      u.output.names = (@ECtx.toNCtx productionNames w.callee.locals).names := by
  have placement := w.receipt.2.2
  dsimp only [ThreadedV2] at placement
  have placement := placement.2
  have selected := w.selected
  cases hs : b.site <;> simp only [hs, siteCallee, Option.some.injEq] at selected
  · cases selected
  · rw [← selected]
    simpa only [hs] using placement
  · rw [← selected]
    simpa only [hs] using placement
/-- Preserve every published constructor and older association branch. -/
theorem of_constructor {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : ConstructorV4.AssocV4 b u m) : AssocV4 b u m := Or.inl h

/-- Ordinary witnesses cannot introduce loop coverage. -/
theorem loop_iff {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (hl : b.site = .loop) : AssocV4 b u m ↔ UncheckedV2.AssocV3 b u m := by
  constructor
  · intro h
    rcases h with old | new
    · exact (ConstructorV4.loop_iff hl).mp old
    · obtain ⟨w⟩ := new
      have h := w.selected
      simp only [hl, siteCallee] at h
      cases h
  · intro h
    exact of_constructor (ConstructorV4.of_assocV3 h)

/-- Project existing capture alignment from each additive branch. -/
theorem AssocV4.captureAligned {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV4 b u m) : ConstructorV4.CaptureAligned m := by
  rcases h with old | new
  · rcases old with old | new
    · exact ConstructorV4.captureAligned_of_aligned old.aligned
    · obtain ⟨w⟩ := new
      exact w.aligned
  · obtain ⟨w⟩ := new
    exact w.aligned

/-- Project existing storage typing without a new state premise. -/
theorem AssocV4.storageTyped {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV4 b u m) : StorageTyped b.E u.C := by
  rcases h with old | new
  · rcases old with old | new
    · exact old.storageTyped
    · obtain ⟨w⟩ := new
      exact w.typed
  · obtain ⟨w⟩ := new
    exact w.typed

/-- Every Source initial state has a match through the additive association. -/
theorem initial_matching {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV4 b u m) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt :=
  initial_matching_of_alignment h.captureAligned h.storageTyped src

/-- Every transactional frame has a match under the unchanged frame premises. -/
theorem frame_matching {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV4 b u m) (G : Source.Glob b.E) (F : Source.Fr)
    (static : F.static = false) (checked : F.checked = true)
    (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt ∧ frameRel G F tgt :=
  frame_matching_of_alignment h.captureAligned h.storageTyped G F static checked src

end Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4

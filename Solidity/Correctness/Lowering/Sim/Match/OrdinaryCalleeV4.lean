import Solidity.Correctness.Lowering.Sim.Match.ConstructorV4
import Solidity.Correctness.Lowering.Total.Versions.CalleeBinding.Frame

/-!
Explicit ordinary-callee reconstruction for `Solidity.Goals.loweringBySimulationV3`.
The selected declaration is explicit; membership in the emitted function table is not required.
These conditional producer certificates reuse the published binding machinery;
they do not establish universal reconstruction, association or simulation.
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

end Solidity.Correctness.Lowering.Sim.OrdinaryCalleeV4

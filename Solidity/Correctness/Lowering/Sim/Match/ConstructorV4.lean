import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.Versions.CalleeBinding.Resolved
import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Correctness.Lowering.Sim.Match.DiagramV2
import Solidity.Goals.LoweringDiagramV3

/-!
Constructor binding uses the constructor resolver on the assembled original
contract, never the ordinary-function extractor. Success is a producer domain,
not a restriction of the consumer's universal `Site.callee` obligation.
-/
namespace Solidity.Correctness.Lowering.Sim.ConstructorV4

open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open Total.Version
open Total.Decode

structure Site where
  tables : Total.Decode.Tables
  registry : Total.CallSpellExt.Registry
  settings : Source.Settings
  scope : String

/-- Assemble the actual site declaration, ambient state declarations and function table,
then select the constructor through Source's real contract resolver. Site.d is
independent of C.ctor; no constructor-table membership is required. -/
def produce (site : Site) (C : Solidity.Contract) (d : FunDecl) : Option CalleeBinding.Output := do
  let parts ← Constructor.declarationParts site.tables site.registry { C with ctor := some d }
  let unit ← Total.Decode.Callee.withFunctions site.tables site.registry site.scope parts C.funs
  let res := Source.resolveUnit site.settings unit
  let declaration ← res.env.ctorDecl site.scope
  CalleeBinding.fromResolution res declaration

private theorem elaborate_ctor {res : Source.Resolution} {source : Source.Elaborated}
    {scope : String} {d : Source.Decl} {body : Source.RBody source.res.env}
    (h : Source.elaborate res = some source)
    (hd : source.res.env.ctorDecl scope = some d)
    (hb : (Source.elabBody source.res.env d).map Subtype.val = some body) :
    source.prog.ctor scope = some body := by
  unfold Source.elaborate at h
  split at h
  · cases h
    change (res.env.ctorDecl scope).bind _ = _
    rw [hd]
    exact hb
  · cases h

/-- Every success retains its actual unit, resolver answer and body binding. -/
theorem produce_bound {site : Site} {C : Solidity.Contract} {d : FunDecl} {s : CalleeBinding.Output}
    (h : produce site C d = some s) :
    ∃ parts unit,
      Constructor.declarationParts site.tables site.registry { C with ctor := some d } = some parts ∧
      Total.Decode.Callee.withFunctions site.tables site.registry site.scope parts C.funs = some unit ∧
      s.source.res = Source.resolveUnit site.settings unit ∧
      s.source.res.env.ctorDecl site.scope = some s.declaration ∧
      s.declaration ∈ s.source.res.env.decls ∧
      s.declaration.frame? s.source.res.env = some s.frame ∧
      s.source.prog.body s.declaration = some s.body ∧
      (Source.elabBody s.source.res.env s.declaration).map Subtype.val = some s.body ∧
      s.source.prog.ctor site.scope = some s.body := by
  simp only [produce, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨parts, hp, unit, hu, declaration, hd, hb⟩ := h
  obtain ⟨he, hr, helab, hf, hprog, hbody⟩ := CalleeBinding.fromResolution_bound hb
  subst declaration
  refine ⟨parts, unit, hp, hu, hr, ?_, ?_, hf, hprog, hbody, ?_⟩
  · rw [hr]; exact hd
  · rw [hr]
    exact List.mem_of_find?_eq_some hd
  · exact elaborate_ctor helab (by rw [hr]; exact hd) hbody

/-- Successful production identifies the *model constructor* and its complete
header/body translation, with all parameter slots in declaration order. -/
theorem produce_constructor {site : Site} {C : Solidity.Contract} {s : CalleeBinding.Output}
    {d : FunDecl} (h : produce site C d = some s) :
    ∃ node source pay ps ms body,
      Constructor.constructorPart site.tables site.registry d = some node ∧
      s.declaration = Constructor.ctorDecl site.scope node ∧
      d.sourceDecl = some source ∧ Constructor.payable? source = some pay ∧ d.rets = [] ∧
      Total.Decode.Callee.parameters d.widths d.params = some ps ∧
      Total.Decode.Callee.ModifierSpelling site.tables site.registry d.mods ms ∧
      Total.Decode.Tables.WithExpr.items site.tables
        (Total.Decode.Calls.expr site.tables site.registry) .body d.body = some body ∧
      node = .constructor ps ms pay none (.block body) ∧
      s.frame.names = d.params.map (fun p => some p.1) ∧ s.frame.rnames = [] ∧
      Total.Decode.Callee.Slots d.widths d.params s.frame.ps ∧ s.frame.rs = [] ∧
      s.frame.body = body ∧ s.frame.msgValue = pay ∧ s.frame.inModifier = false := by
  obtain ⟨parts, unit, hp, hu, hr, hd, _, hf, _⟩ := produce_bound h
  obtain ⟨ctors, hctors, hdecl, _⟩ := Constructor.withFunctions_ctor hp hu
  change Constructor.ctorDecls site.tables site.registry site.scope (some d) = some ctors at hctors
  simp only [Constructor.ctorDecls, Option.map_eq_some_iff] at hctors
  obtain ⟨node, hn, rfl⟩ := hctors
  have hd' : unit.env.ctorDecl site.scope = some s.declaration := by
    change (Source.resolveUnit site.settings unit).env.ctorDecl site.scope = _
    rw [← hr]; exact hd
  have same : s.declaration = Constructor.ctorDecl site.scope node :=
    Option.some.inj (hd'.symm.trans hdecl)
  obtain ⟨source, pay, ps, ms, body, frame, hs, hpay, hrets, hps, hms, hb,
      hnode, hframe, hnms, hrn, hslots, hrs, hfb, hv, hm⟩ :=
    Constructor.constructorPart_faithful hn site.scope s.source.res.env
  rw [← same] at hframe
  have he : frame = s.frame := Option.some.inj (hframe.symm.trans hf)
  subst frame
  exact ⟨node, source, pay, ps, ms, body, hn, same, hs, hpay, hrets, hps, hms,
    hb, hnode, hnms, hrn, hslots, hrs, hfb, hv, hm⟩

/-- Header slots may be embedded in the full callee frame. Target-only
captures are retained, with no restriction on their number or types. -/
def CaptureAligned {srcΓ : Source.RCtx} {Γ : Ctx} (m : ContextMap srcΓ Γ) : Prop :=
  ∃ (Δ : Ctx) (base : ContextMap srcΓ Δ) (thin : Thin Δ Γ),
    Aligned base ∧ m = base.wk thin

theorem captureAligned_of_aligned {srcΓ : Source.RCtx} {Γ : Ctx}
    {m : ContextMap srcΓ Γ} (h : Aligned m) : CaptureAligned m :=
  ⟨Γ, m, .refl, h, (ContextMap.wk_identity m).symm⟩

private def defaultLocal (C : Solidity.Contract) (H : HTy) : (t : LTy) → t.TDenote C H
  | .val p => PrimTy.dflt p
  | .alias _ => none
  | .mem _ => none
  | .old => SFields.dflt C.vars
  | .oldNet => []
  | .kint => 0
private def defaultEnv (C : Solidity.Contract) (H : HTy) : (Γ : Ctx) → TEnv C H Γ
  | [] => ()
  | t :: Γ => (defaultLocal C H t, defaultEnv C H Γ)

/-- Captures do not obstruct total initial matching of every Source state. -/
theorem CaptureAligned.locals {srcΓ : Source.RCtx} {Γ : Ctx} {m : ContextMap srcΓ Γ}
    (a : CaptureAligned m) (D : Source.Layout) (C : Solidity.Contract) (H : HTy)
    (ls : Source.Locals D srcΓ) :
    ∃ env : TEnv C H Γ, m.Related (fun τ u => valRel τ u) ls env := by
  obtain ⟨Δ, base, thin, aligned, rfl⟩ := a
  obtain ⟨env, related⟩ := aligned.locals D C H ls
  refine ⟨TEnv.put thin env (defaultEnv C H Γ), ?_⟩
  intro τ i
  change valRel τ (base.slot i).1 (ls.get i)
    (TEnv.get ((base.slot i).2.wk thin) (TEnv.put thin env _))
  rw [TEnv.get_put]
  exact related i

/-- A constructor witness retains the actual production receipt, full caller
input, renaming (including captures), typed state and caller placement.
No bound on parameter count or capture count occurs here. -/
structure Witness (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) where
  site : Site
  callee : Total.CalleeRequest
  binding : CalleeBinding.Output
  selected : siteCallee b.site = some callee
  constructor : callee.constructor = true
  produced : produce site u.C callee.declaration = some binding
  receipt : @ProductionV2 productionNames b u
  reads : Reads b (AssociationV2.program binding)
  aligned : CaptureAligned m
  typed : StorageTyped b.E u.C

/-- Additive association: the existing branch is retained verbatim. -/
def AssocV4 (b : Body) (u : Emitted) (m : ContextMap b.ctx u.Γ) : Prop :=
  UncheckedV2.AssocV3 b u m ∨ Nonempty (Witness b u m)

/-- The witness's exact lowering receipt is at the constructor endpoint;
there is no independently supplied successful ordinary run. -/
theorem Witness.lowered {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (w : Witness b u m) :
    b.input.raw = w.callee.declaration.body ∧
      Total.SuccessfulCalleeBodyRun productionNames u.C w.callee.declaration w.callee.names
        true w.callee.selfFrame w.callee.locals b.input.scope b.input.before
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
  rw [w.constructor] at h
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

/-- The receipt keeps the complete callee frame (not merely the parameter count)
and the production name supply's placement in the caller. -/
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

/-- The extension preserves the old association without altering a frozen definition. -/
theorem of_assocV3 {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : UncheckedV2.AssocV3 b u m) : AssocV4 b u m := Or.inl h

/-- Constructor witnesses do not fabricate loop coverage. -/
theorem loop_iff {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (hl : b.site = .loop) : AssocV4 b u m ↔ UncheckedV2.AssocV3 b u m := by
  constructor
  · intro h
    rcases h with old | new
    · exact old
    · obtain ⟨w⟩ := new
      have h := w.selected
      simp only [hl, siteCallee] at h
      cases h
  · exact of_assocV3

/-- All Source states and transactional frames have matching typed model states;
no extra premise on the initial Source state is introduced. -/
theorem frame_matching {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (h : AssocV4 b u m) (G : Source.Glob b.E) (F : Source.Fr)
    (static : F.static = false) (checked : F.checked = true) (src : Source.EMState b.E b.ctx) :
    ∃ tgt : State u.C u.Γ,
      m.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt ∧ frameRel G F tgt := by
  have aligned : CaptureAligned m := by
    rcases h with old | new
    · exact captureAligned_of_aligned old.aligned
    · obtain ⟨w⟩ := new
      exact w.aligned
  have typed : StorageTyped b.E u.C := by
    rcases h with old | new
    · exact old.storageTyped
    · obtain ⟨w⟩ := new
      exact w.typed
  obtain ⟨env, related⟩ := aligned.locals b.E.layout u.C [] src.1
  obtain ⟨⟨storage, H, heap, env', funds, tx⟩, rfl, same, glob, frame⟩ :=
    globRel_frame typed src.2 env G F static checked
  cases same
  exact ⟨_, related, glob, frame⟩

end Solidity.Correctness.Lowering.Sim.ConstructorV4

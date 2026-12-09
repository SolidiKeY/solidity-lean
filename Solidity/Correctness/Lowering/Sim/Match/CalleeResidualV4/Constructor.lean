import Solidity.Lowering.G19.ReturnTail
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
import Solidity.Correctness.Lowering.Sim.Match.CalleeResidualV4

/-! Constructor residual boundary for `Solidity.Goals.loweringBySimulationV3`.
The published fixtures, SameInput, production and acceptance are unchanged.
These obstructions add no semantic interface or constructive association.
Constructive source reconstruction and substantive producer/consumer review
remain required before interface adoption. DiagramV4 retains integration; the callee consumer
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

namespace Solidity.Correctness.Lowering.Sim.ConstructorModifierCounter
private def Preserves {a : Type} (x : ElabM a) : Prop :=
  ∀ scope before memo value after memo',
    x scope before memo = .ok ((value, after), memo') →
      after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo
private theorem keep_pure {a : Type} (v : a) : Preserves (pure v : ElabM a) := by
  intro _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_refl _, rfl⟩
private theorem keep_bind {a b : Type} {x : ElabM a} {f : a → ElabM b}
    (hx : Preserves x) (hf : ∀ v, Preserves (f v)) : Preserves (x >>= f) := by
  intro scope before memo value after memo' run
  change (do let ((v, mid), mm) ← x scope before memo
             f v scope mid mm) = .ok ((value, after), memo') at run
  cases he : x scope before memo with
  | error why => simp only [he, bind, Except.bind] at run; cases run
  | ok receipt =>
    rcases receipt with ⟨⟨v, mid⟩, mm⟩
    simp only [he, bind, Except.bind] at run
    obtain ⟨hl, hk, hm⟩ := hx _ _ _ _ _ _ he
    obtain ⟨fl, fk, fm⟩ := hf v _ _ _ _ _ _ run
    exact ⟨fl.trans hl, Nat.le_trans hk fk, fm.trans hm⟩
private theorem keep_capture [FreshNames] (base : String) : Preserves (freshCapture base) := by
  intro _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_succ _, rfl⟩
private theorem keep_throw {a : Type} (why : String) : Preserves (throw why : ElabM a) := by
  intro _ _ _ _ _ _ run
  cases run
private theorem keep_forIn {a b : Type} (xs : List a) (init : b)
    (f : a → b → ElabM (ForInStep b)) (h : ∀ x y, Preserves (f x y)) :
    Preserves (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simpa only [List.forIn_nil] using keep_pure init
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply keep_bind (h x init)
    intro step
    cases step with
    | done value => exact keep_pure value
    | yield value => exact ih value

set_option hygiene false in
scoped macro "constructor_counter_steps" : tactic => `(tactic|
  repeat' first
    | assumption
    | solve_by_elim
    | with_reducible apply keep_pure
    | with_reducible apply keep_capture
    | with_reducible apply keep_throw
    | with_reducible apply keep_forIn
    | with_reducible apply keep_bind
    | split
    | dsimp only
    | (intro a; rcases a with ⟨_, _⟩; dsimp only)
    | intro _)

private theorem keep_rename [FreshNames] (rho : List (String × String)) (ss : List RawStmt) :
    Preserves (renameStmts rho ss) := by
  induction rho, ss using renameStmts.induct
  all_goals rw [renameStmts]
  all_goals constructor_counter_steps

/-- Actual successful renaming preserves caller locals and memo, while its fresh
allocations can only increase the counter. No syntax family is excluded. -/
theorem rename_preserves [FreshNames] (rho : List (String × String)) (ss : List RawStmt)
    (scope : ElabScope) (before after : Checker.Snapshot) (output : List RawStmt)
    (run : (((renameStmts rho ss).run scope).run before.locals).run before.memo =
      .ok ((output, after.locals), after.memo)) :
    after.locals.1 = before.locals.1 ∧ before.locals.2 ≤ after.locals.2 ∧
      after.memo = before.memo :=
  keep_rename rho ss scope before.locals before.memo output after.locals after.memo run



private theorem keep_lift {a : Type} (x : Except String a) : Preserves (ElabM.lift x) := by
  cases x with
  | error why => exact keep_throw why
  | ok v => exact keep_pure v
private theorem keep_read : Preserves (read : ElabM ElabScope) := by
  intro _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_refl _, rfl⟩
private theorem keep_loops [FreshNames] (rs : Option (List String)) (ss : List RawStmt) :
    Preserves (lowerLoops rs ss) := by
  intro scope before memo value after memo' run
  exact Total.Pipeline.Allocation.LoopCounter.lowerLoops_preserves rs ss value scope
    ⟨before, memo⟩ ⟨after, memo'⟩ run

set_option hygiene false in
scoped macro "constructor_modifier_step" : tactic => `(tactic|
  first
    | assumption
    | with_reducible apply keep_bind
    | with_reducible apply keep_pure
    | with_reducible apply keep_capture
    | with_reducible apply keep_throw
    | with_reducible apply keep_lift
    | with_reducible apply keep_read
    | with_reducible apply keep_loops
    | with_reducible apply keep_rename
    | with_reducible apply keep_forIn
    | split
    | dsimp only
    | (intro a; rcases a with ⟨_, _⟩; dsimp only)
    | intro _)

private theorem keep_frame [FreshNames] (C : Contract) (d : FunDecl)
    (rho incoming : List (String × String)) (inner : List RawStmt) :
    Preserves (modifierFrame C d rho incoming inner) := by
  unfold modifierFrame
  repeat' constructor_modifier_step

private theorem keep_wrapMod [FreshNames] (C : Contract)
    (frame : Option (FunDecl × List (String × String))) (m : ModApp) (inner : List RawStmt) :
    Preserves (wrapMod C frame m inner) := by
  cases frame with
  | none =>
    unfold wrapMod
    repeat' first | with_reducible apply keep_bind | with_reducible apply keep_frame | constructor_modifier_step
  | some pair =>
    rcases pair with ⟨d, rho⟩
    unfold wrapMod
    repeat' first | with_reducible apply keep_bind | with_reducible apply keep_frame | constructor_modifier_step

private theorem keep_wrapMods [FreshNames] (C : Contract) (body : List RawStmt)
    (frame : Option (FunDecl × List (String × String))) (mods : List ModApp) :
    Preserves (wrapMods C body frame mods) := by
  induction mods with
  | nil => exact keep_pure body
  | cons m ms ih =>
    rw [wrapMods_cons]
    exact keep_bind ih (fun inner => keep_wrapMod C frame m inner)

private theorem keep_callee [FreshNames] (C : Contract) (d : FunDecl)
    (rho : List (String × String)) (ctor selfFrame : Bool) (locals : ECtx) :
    Preserves (calleeBody C d rho ctor selfFrame locals) := by
  unfold calleeBody
  repeat' first | with_reducible apply keep_wrapMods | constructor_modifier_step

/-- Actual successful callee lowering, including all modifier/frame modes. -/
theorem callee_preserves [FreshNames] (C : Contract) (d : FunDecl)
    (rho : List (String × String)) (ctor selfFrame : Bool) (locals : ECtx)
    (scope : ElabScope) (before after : Checker.Snapshot) (output : List RawStmt)
    (run : (((calleeBody C d rho ctor selfFrame locals).run scope).run before.locals).run before.memo =
      .ok ((output, after.locals), after.memo)) :
    after.locals.1 = before.locals.1 ∧ before.locals.2 ≤ after.locals.2 ∧
      after.memo = before.memo :=
  keep_callee C d rho ctor selfFrame locals scope before.locals before.memo output
    after.locals after.memo run

open Solidity.Goals.Shrink.Lowering

/-- Frozen freshness for either actual callee endpoint, including recursive sites.
The site split is not an exclusion from any coverage theorem. -/
theorem lower_fresh [FreshNames] {b : Body} {u : Emitted}
    (produced : Production b u) (callee : b.site ≠ .loop) : LowerFresh b u := by
  have lowered := produced.1
  cases site : b.site with
  | loop => exact False.elim (callee site)
  | callee d rho ctor selfFrame locals funs k =>
    rw [Lowered, site] at lowered
    have kept := callee_preserves u.C d rho ctor selfFrame locals b.input.scope
      b.input.before u.output.afterLower u.output.raw lowered.2.2
    exact ⟨kept.2.1, fun h => False.elim (callee h)⟩
  | recursive d rho ctor selfFrame locals funs k outer rf =>
    rw [Lowered, site] at lowered
    have kept := callee_preserves u.C d rho ctor selfFrame locals b.input.scope
      b.input.before u.output.afterLower u.output.raw lowered.2.2
    exact ⟨kept.2.1, fun h => False.elim (callee h)⟩

end Solidity.Correctness.Lowering.Sim.ConstructorModifierCounter

namespace Solidity.Correctness.Lowering.Sim.ConstructorStorageAssembly
open Total

/-- A property of the existing assembler, not a choice of element policy.
The pointwise premise is a helper obligation, never a parent admission premise. -/
theorem unitOf_storageTyped {ok : Contract → Bool}
    {el : Contract → Name → PrimTy → Option Source.Elem}
    (canonical : ∀ C x p e, el C x p = some e →
      e.ty .storage = Source.Agreement.sourceTy p)
    {C : Contract} {u : Source.Syn .unit} (assembled : Decode.unitOf ok el C = some u) :
    StorageTyped u.env C := by
  unfold Decode.unitOf at assembled
  split at assembled
  · simp only [Option.map_eq_some_iff] at assembled
    obtain ⟨parts, hparts, rfl⟩ := assembled
    have raw := hparts
    rw [← TransientDecode.declsT_nil_roots] at raw
    have decoded : TransientDecode.declsT (el C) [] C.vars = .ok parts := by
      cases hd : TransientDecode.declsT (el C) [] C.vars with
      | error err => simp [hd, Except.toOption] at raw
      | ok ps =>
        have same : ps = parts := by simpa [hd, Except.toOption] using raw
        simp [same]
    have faithful := (TransientDecode.declsT_ok_iff C.vars parts).mp decoded
    intro x U mem
    obtain ⟨p, rfl⟩ := faithful.prim x U mem
    obtain ⟨e, he, found⟩ := faithful.find x p
      (Simulation.lookup_of_mem _ C.vars_nodup x _ mem)
    have found' := found
    simp only [List.contains_nil, TransientDecode.stateVarDecl] at found'
    change (parts.collect (some Decode.contractName)).find?
      (fun d => d.kind == .stateVar && d.scope == some Decode.contractName && d.name == x) =
      some (Decode.varDecl x (.elem e)) at found'
    have decl : (Source.Syn.unit (.cons (.contract false Decode.contractName .none .nil parts)
        .nil)).env.declOf .stateVar ⟨some Decode.contractName, x⟩ =
        some (Decode.varDecl x (.elem e)) := by
      simp [Source.Env.declOf, Source.Syn.env, Source.Syn.decls, Source.Syn.collect, found']
    refine ⟨p, rfl, ?_⟩
    simp only [Source.Env.cellTy, Source.Env.pathTy, List.foldl_nil, Source.Env.rootTy, decl,
      Option.bind_some]
    have cell : (e.ty .storage).cell = Source.Agreement.sourceTy p := by
      rw [canonical C x p e he]
      cases p <;> rfl
    exact congrArg (fun τ => (some τ).getD (.tuple [])) cell
  · cases assembled

end Solidity.Correctness.Lowering.Sim.ConstructorStorageAssembly

namespace Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance
open Total

/-- The actual assembler retains a contract node and its computed parts.
This describes existing output, not a reconstruction of declaration metadata. -/
theorem unitOf_scope {ok : Contract → Bool}
    {el : Contract → Name → PrimTy → Option Source.Elem}
    {C : Contract} {u : Source.Syn .unit} (assembled : Decode.unitOf ok el C = some u) :
    ∃ parts, Decode.stateVarsOf (el C) C.vars = some parts ∧
      u = .unit (.cons (.contract false Decode.contractName .none .nil parts) .nil) ∧
      u.env.declOf .contract ⟨none, Decode.contractName⟩ =
        some ⟨.contract, Decode.contractName, none, true,
          .contract false Decode.contractName .none .nil parts⟩ := by
  unfold Decode.unitOf at assembled
  split at assembled
  · simp only [Option.map_eq_some_iff] at assembled
    obtain ⟨parts, hparts, rfl⟩ := assembled
    refine ⟨parts, hparts, rfl, ?_⟩
    simp [Source.Env.declOf, Source.Syn.env, Source.Syn.decls, Source.Syn.collect]
  · cases assembled

/-- Exact settings from the existing context decoder at any table version. -/
theorem context_fields {T : Decode.Tables} {r : Request} {ctx : Source.Ctx}
    (decoded : T.context r = some ctx) :
    ∃ u, T.unit r.contract = some u ∧
      ctx.env = u.env ∧ ctx.scope = some Decode.contractName ∧
      ctx.locals = [] ∧ ctx.rets = [] ∧ ctx.msgValue = true ∧ ctx.inModifier = false := by
  unfold Decode.Tables.context at decoded
  simp only [Option.map_eq_some_iff] at decoded
  obtain ⟨u, hu, rfl⟩ := decoded
  exact ⟨u, hu, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Fresh inference of actual empty items works in the supplied environment;
no old/new environment equality or dependent-term transport is used. -/
theorem infer_nil (ctx : Source.Ctx) (locals : List (String × Source.STy))
    (control : Source.SCtx) :
    Source.ItemsD.infer ctx locals (.nil : Source.Syn (.list (.item control))) =
      some ⟨locals, .nil⟩ := by
  rfl

/-- The model-primitive table satisfies the existing assembler helper obligation.
This is not recovery of width/address/bytes declaration metadata. -/
theorem primitive_canonical (p : PrimTy) (e : Source.Elem)
    (h : Decode.primElem p 256 = some e) :
    e.ty .storage = Source.Agreement.sourceTy p := by
  cases p <;> simp [Decode.primElem] at h <;> subst e <;> rfl

/-- Generic static consequence of this actual assembly expression. Neither
universal assembly success nor semantic policy adoption is asserted. -/
theorem primitive_unit_storageTyped {ok : Contract → Bool} {C : Contract}
    {u : Source.Syn .unit}
    (assembled : Decode.unitOf ok (fun _ _ p => Decode.primElem p 256) C = some u) :
    StorageTyped u.env C :=
  ConstructorStorageAssembly.unitOf_storageTyped
    (fun _ _ p e h => primitive_canonical p e h) assembled

end Solidity.Correctness.Lowering.Sim.ConstructorContextProvenance

namespace Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07
open Total

/-- Actual ordinary-callee placement, not a chosen target context or name list. -/
theorem callee_placement [FreshNames] {b : Body} {u : Emitted} {d : FunDecl}
    {rho : List (String × String)} {ctor selfFrame : Bool}
    {funs : List (Name × FunDecl)} {k : Nat}
    (site : b.site = .callee d rho ctor selfFrame [] funs k)
    (produced : ProductionV2 b u) : u.Γ = [] ∧ u.output.names = [] := by
  have threaded := produced.2.2
  rw [ThreadedV2, site] at threaded
  exact threaded.2

/-- The same actual placement at the recursive endpoint; no dispatch or frame
construction claim is made. -/
theorem recursive_placement [FreshNames] {b : Body} {u : Emitted} {d : FunDecl}
    {rho : List (String × String)} {ctor selfFrame : Bool}
    {funs : List (Name × FunDecl)} {k : Nat} {outer : ElabScope} {rf : RecFrame}
    (site : b.site = .recursive d rho ctor selfFrame [] funs k outer rf)
    (produced : ProductionV2 b u) : u.Γ = [] ∧ u.output.names = [] := by
  have threaded := produced.2.2
  rw [ThreadedV2, site] at threaded
  exact threaded.2

/-- Actual empty locals decoding determines the Source context; no slot is added. -/
theorem decoded_locals {T : Decode.Tables} {L : List (String × Source.STy)}
    (decoded : T.locals [] = some L) : L = [] ∧ Source.tysOf L = [] := by
  have eq : L = [] := Option.some.inj decoded.symm
  exact ⟨eq, by rw [eq]; rfl⟩

/-- Existing empty-map transport after both real context equations. This is a
static helper, not a Body reconstruction or association interface. -/
theorem aligned_empty {T : Decode.Tables} {L : List (String × Source.STy)} {Γ : Ctx}
    (decoded : T.locals [] = some L) (placed : Γ = []) :
    ∃ m : ContextMap (Source.tysOf L) Γ, ConstructorV4.CaptureAligned m := by
  obtain ⟨rfl, _⟩ := decoded_locals decoded
  subst Γ
  exact ⟨ContextMap.empty, ConstructorV4.captureAligned_of_aligned .nil⟩

/-- The returned derivation, not a separately selected desired block, determines
this identity. Block closes directly to the input context. -/
theorem inferred_nil_block (ctx : Source.Ctx) (L : List (String × Source.STy))
    (control : Source.SCtx)
    (result : (L' : List (String × Source.STy)) ×
      Source.ItemsD ctx (k := control) L .nil L')
    (inferred : Source.ItemsD.infer ctx L .nil = some result) :
    Source.RStmt.block result.2.toR =
      (Source.RStmt.block .nil : Source.RStmt ctx.env ctx.rets ctx.inModifier control
        (Source.tysOf L) (Source.tysOf L)) := by
  have eq : result = ⟨L, .nil⟩ := Option.some.inj inferred.symm
  subst result
  rfl

end Solidity.Correctness.Lowering.Sim.ConstructorEmptyPlacement

namespace Solidity.Correctness.Lowering.Sim.ConstructorEmptySpelling
open Solidity.Goals.Shrink.Lowering
open Total

/-- Actual successful spelling of the original empty raw list fixes the syn. -/
theorem spelled_nil {T : Decode.Tables} {control : Source.SCtx}
    {raw : List RawStmt} {syn : Source.Syn (.list (.item control))}
    (empty : raw = []) (spelled : T.items control raw = some syn) :
    syn = .nil := by
  subst raw
  exact Option.some.inj spelled.symm

/-- The actual spelling result computes fresh inference in any supplied context.
This does not construct an environment or claim accepted-input coverage. -/
theorem infer_spelled_nil {T : Decode.Tables} {control : Source.SCtx}
    {raw : List RawStmt} {syn : Source.Syn (.list (.item control))}
    (ctx : Source.Ctx) (L : List (String × Source.STy))
    (empty : raw = []) (spelled : T.items control raw = some syn) :
    ∃ result, Source.ItemsD.infer ctx L syn = some result := by
  obtain rfl := spelled_nil empty spelled
  exact ⟨⟨L, .nil⟩, rfl⟩

/-- Returned spelling and inference witnesses determine the exact resolved block;
no separately selected block or output-context equality is assumed. -/
theorem inferred_spelled_nil {T : Decode.Tables} {control : Source.SCtx}
    {raw : List RawStmt} {syn : Source.Syn (.list (.item control))}
    (ctx : Source.Ctx) (L : List (String × Source.STy))
    (result : (L' : List (String × Source.STy)) × Source.ItemsD ctx L syn L')
    (empty : raw = []) (spelled : T.items control raw = some syn)
    (inferred : Source.ItemsD.infer ctx L syn = some result) :
    Source.RStmt.block result.2.toR =
      (Source.RStmt.block .nil : Source.RStmt ctx.env ctx.rets ctx.inModifier control
        (Source.tysOf L) (Source.tysOf L)) := by
  obtain rfl := spelled_nil empty spelled
  exact ConstructorEmptyPlacement.inferred_nil_block ctx L control result inferred

end Solidity.Correctness.Lowering.Sim.ConstructorEmptySpelling

namespace Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07

/-- Semantic component for an actually identified nil resolved block. The
identity must be derived from inference before using this in construction. -/
theorem source_run_cases {b : Body} (empty : b.input.resolved = .block .nil)
    (G : Source.Glob b.E) (F : Source.Fr) (n nps : Nat) (ph : Option (Source.Ph b.E))
    (src : Source.EMState b.E b.ctx) :
    sourceRun b G F n nps ph src =
      (if n < 2 then .error .timeout else .ok (.normal src.1), (.nil, src.2)) := by
  unfold sourceRun
  rw [empty]
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Source.execS, Source.execItems, Source.Out.close,
        Solidity.Lowering.G19.ReturnTail.source_locals_restore_self, Source.EM.lift, pure_bind]
      rw [if_neg (show ¬ n + 1 + 1 < 2 by omega)]
      rfl

theorem source_stable {b : Body} (empty : b.input.resolved = .block .nil)
    (G : Source.Glob b.E) (F : Source.Fr) (n n' nps : Nat) (ph : Option (Source.Ph b.E))
    (src : Source.EMState b.E b.ctx) (le : n ≤ n')
    (complete : (sourceRun b G F n nps ph src).1 ≠ .error .timeout) :
    sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src := by
  have low : ¬ n < 2 := by
    intro h
    simp only [source_run_cases empty, h, ↓reduceIte] at complete
    exact complete rfl
  have low' : ¬ n' < 2 := Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt low) le)
  simp only [source_run_cases empty, low, low', ↓reduceIte]

theorem target_nil {C : Contract} {Γ : Ctx} (n : Nat) (t : State C Γ) :
    (Prog.nil : Prog C Γ Γ).runF n t = .ok ⟨t, List.prefix_refl _⟩ := rfl

/-- Every supplied compatible target, not a chosen matching representative. -/
theorem final_at {b : Body} (empty : b.input.resolved = .block .nil)
    {C : Contract} {Γ : Ctx} (m : ContextMap b.ctx Γ)
    (G : Source.Glob b.E) (F : Source.Fr) (n nps k : Nat) (ph : Option (Source.Ph b.E))
    (src : Source.EMState b.E b.ctx) (tgt : State C Γ)
    (related : m.Related (fun τ u => valRel τ u) src.1 tgt.env)
    (globals : globRel src.2 tgt)
    (complete : (sourceRun b G F n nps ph src).1 ≠ .error .timeout) :
    diagramV4Ordinary.Final m (.refl : Thin Γ Γ)
      (sourceRun b G F n nps ph src) ((Prog.nil : Prog C Γ Γ).runF k tgt) := by
  have low : ¬ n < 2 := by
    intro h
    simp only [source_run_cases empty, h, ↓reduceIte] at complete
    exact complete rfl
  rw [source_run_cases empty, if_neg low, target_nil]
  change (m.wk .refl).Related (fun τ u => valRel τ u) src.1 tgt.env ∧ globRel src.2 tgt
  rw [ContextMap.wk_identity]
  exact ⟨related, globals⟩

/-- Runtime clauses for an exact nil program identity. Actual production/chaining
must supply this identity; this lemma does not construct an association. -/
theorem runtime {b : Body} (empty : b.input.resolved = .block .nil)
    {C : Contract} {Γ : Ctx} (program : Blk C Γ) (nil_program : program = ⟨Γ, .nil⟩)
    (m : ContextMap b.ctx Γ) :
    ∃ emb : Thin Γ program.1,
    ∀ (G : Source.Glob b.E) (F : Source.Fr) (nps : Nat) (ph : Option (Source.Ph b.E))
      (src : Source.EMState b.E b.ctx) (tgt : State C Γ),
      m.Related (fun τ u => valRel τ u) src.1 tgt.env → globRel src.2 tgt → FrameRel G F tgt →
      (∀ n, (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        diagramV4Ordinary.Final m emb (sourceRun b G F n nps ph src)
          (program.2.runF (diagramV4Ordinary.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' → (sourceRun b G F n nps ph src).1 ≠ .error .timeout →
        sourceRun b G F n' nps ph src = sourceRun b G F n nps ph src) ∧
      (∀ n, program.2.runF n tgt ≠ .error .diverge →
        ∃ j, diagramV4Ordinary.Final m emb (sourceRun b G F j nps ph src)
          (program.2.runF n tgt)) := by
  subst program
  refine ⟨.refl, ?_⟩
  intro G F nps ph src tgt related globals _frame
  refine ⟨?_, ?_, ?_⟩
  · intro n complete
    exact final_at empty m G F n nps _ ph src tgt related globals complete
  · intro n n' le complete
    exact source_stable empty G F n n' nps ph src le complete
  · intro n _nondivergent
    refine ⟨2, final_at empty m G F 2 nps n ph src tgt related globals ?_⟩
    rw [source_run_cases empty]
    simp

end Solidity.Correctness.Lowering.Sim.ConstructorNilRuntime

namespace Solidity.Correctness.Lowering.Sim.ConstructorPrototype
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07
open Total Decode

def siteShape : Site → Bool
  | .callee _ _ true false _ _ _ => true
  | _ => false
structure SiteRow (b : Body) where
  decl : FunDecl
  rho : List (String × String)
  caller : ECtx
  funs : List (Name × FunDecl)
  counter : Nat
  siteEq : b.site = .callee decl rho true false caller funs counter
structure CallerRow (b : Body) extends SiteRow b where
  callerEq : caller = []
structure RawRow (b : Body) extends CallerRow b where
  rawEq : b.input.raw = []
structure LoweredRow (b : Body) (u : Emitted) extends RawRow b where
  loweredEq : u.output.raw = []
structure Shape (b : Body) (u : Emitted) extends LoweredRow b u where
  elaboratedEq : u.output.elaborated = []
structure ContextRow (b : Body) (u : Emitted) extends Shape b u where
  oldCtx : Source.Ctx
  contextEq : tablesS.context (request b u) = some oldCtx
structure UnitRow (b : Body) (u : Emitted) extends ContextRow b u where
  unit : Source.Syn .unit
  unitEq : unitOf (fun _ => true) (fun _ _ p => primElem p 256) u.C = some unit

def UnitRow.ctx {b u} (r : UnitRow b u) : Source.Ctx :=
  { r.oldCtx with env := r.unit.env }
structure LocalsRow (b : Body) (u : Emitted) extends UnitRow b u where
  names : List (String × Source.STy)
  localsEq : tablesS.locals caller = some names
structure SpellingRow (b : Body) (u : Emitted) extends LocalsRow b u where
  syn : Source.Syn (.list (.item .body))
  spellingEq : tablesS.items .body b.input.raw = some syn
structure Data (b : Body) (u : Emitted) extends SpellingRow b u where
  result : (L' : List (String × Source.STy)) × Source.ItemsD toUnitRow.ctx names syn L'
  inferenceEq : Source.ItemsD.infer toUnitRow.ctx names syn = some result

/-- Each failure retains its entire successful prior and exact failed test.
No refusal asserts nonproduction or excludes an accepted input. -/
inductive Refusal (b : Body) (u : Emitted) where
  | site (failed : siteShape b.site = false)
  | caller (prior : SiteRow b) (failed : prior.caller ≠ [])
  | raw (prior : CallerRow b) (failed : b.input.raw ≠ [])
  | lowered (prior : RawRow b) (failed : u.output.raw ≠ [])
  | elaborated (prior : LoweredRow b u) (failed : u.output.elaborated ≠ [])
  | context (prior : Shape b u) (failed : tablesS.context (request b u) = none)
  | unit (prior : ContextRow b u)
      (failed : unitOf (fun _ => true) (fun _ _ p => primElem p 256) u.C = none)
  | locals (prior : UnitRow b u) (failed : tablesS.locals prior.caller = none)
  | spelling (prior : LocalsRow b u) (failed : tablesS.items .body b.input.raw = none)
  | inference (prior : SpellingRow b u)
      (failed : Source.ItemsD.infer prior.toUnitRow.ctx prior.names prior.syn = none)
abbrev Outcome (b : Body) (u : Emitted) := Except (Refusal b u) (Data b u)

def inferStep {b u} (r : SpellingRow b u) : Outcome b u :=
  match h : Source.ItemsD.infer r.toUnitRow.ctx r.names r.syn with
  | none => .error (.inference r h)
  | some result => .ok ⟨r, result, h⟩
def spellStep {b u} (r : LocalsRow b u) : Outcome b u :=
  match h : tablesS.items .body b.input.raw with
  | none => .error (.spelling r h)
  | some syn => inferStep ⟨r, syn, h⟩
def localsStep {b u} (r : UnitRow b u) : Outcome b u :=
  match h : tablesS.locals r.caller with
  | none => .error (.locals r h)
  | some names => spellStep ⟨r, names, h⟩
def unitStep {b u} (r : ContextRow b u) : Outcome b u :=
  match h : unitOf (fun _ => true) (fun _ _ p => primElem p 256) u.C with
  | none => .error (.unit r h)
  | some unit => localsStep ⟨r, unit, h⟩
def contextStep {b u} (r : Shape b u) : Outcome b u :=
  match h : tablesS.context (request b u) with
  | none => .error (.context r h)
  | some ctx => unitStep ⟨r, ctx, h⟩
def elaboratedStep {b u} (r : LoweredRow b u) : Outcome b u :=
  match h : u.output.elaborated with
  | [] => contextStep ⟨r, h⟩
  | _ :: _ => .error (.elaborated r (by simp [h]))
def loweredStep {b} (u : Emitted) (r : RawRow b) : Outcome b u :=
  match h : u.output.raw with
  | [] => elaboratedStep ⟨r, h⟩
  | _ :: _ => .error (.lowered r (by simp [h]))
def rawStep {b} (u : Emitted) (r : CallerRow b) : Outcome b u :=
  match h : b.input.raw with
  | [] => loweredStep u ⟨r, h⟩
  | _ :: _ => .error (.raw r (by simp [h]))
def callerStep {b} (u : Emitted) (r : SiteRow b) : Outcome b u :=
  match h : r.caller with
  | [] => rawStep u ⟨r, h⟩
  | _ :: _ => .error (.caller r (by simp [h]))

/-- Exact deterministic order; Production and Accepted are not runtime tests. -/
def attempt (b : Body) (u : Emitted) : Outcome b u :=
  match h : b.site with
  | .callee d rho true false caller funs counter =>
      callerStep u ⟨d, rho, caller, funs, counter, h⟩
  | .callee _ _ false _ _ _ _ => .error (.site (by simp [h, siteShape]))
  | .callee _ _ true true _ _ _ => .error (.site (by simp [h, siteShape]))
  | .loop => .error (.site (by simp [h, siteShape]))
  | .recursive _ _ _ _ _ _ _ _ _ => .error (.site (by simp [h, siteShape]))

/-- Deterministic Source projection with all five frozen input components copied. -/
def Data.candidate {b u} (r : Data b u) : Body where
  E := r.toUnitRow.ctx.env
  returns := r.toUnitRow.ctx.rets
  modifier := r.toUnitRow.ctx.inModifier
  control := .body
  ctx := Source.tysOf r.names
  input :=
    { raw := b.input.raw, resolved := .block r.result.2.toR,
      returnSlots := b.input.returnSlots, scope := b.input.scope, before := b.input.before }
  site := b.site
theorem Data.same_input {b u} (r : Data b u) : r.candidate.SameInput b :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Proof-side attachment, separate from executable success. -/
structure Attached (b : Body) (u : Emitted) where
  data : Data b u
  computation : attempt b u = .ok data
  originalReceipt : @ProductionV2 productionNames b u
theorem Attached.receipt {b u} (r : Attached b u) :
    @ProductionV2 productionNames r.data.candidate u :=
  (CalleeResidualV4.Constructor.productionV2_iff r.data.same_input).mpr r.originalReceipt


theorem Data.names_empty {b u} (r : Data b u) : r.names = [] := by
  have decoded := r.localsEq
  rw [r.callerEq] at decoded
  exact (ConstructorEmptyPlacement.decoded_locals decoded).1

theorem Data.ctx_empty {b u} (r : Data b u) : r.candidate.ctx = [] := by
  change Source.tysOf r.names = []
  rw [r.names_empty]
  rfl

theorem Data.settings {b u} (r : Data b u) :
    r.toUnitRow.ctx.scope = some contractName ∧ r.toUnitRow.ctx.locals = [] ∧
    r.candidate.returns = [] ∧ r.toUnitRow.ctx.msgValue = true ∧
    r.candidate.modifier = false := by
  obtain ⟨_, _, _, hs, hl, hr, hv, hm⟩ :=
    ConstructorContextProvenance.context_fields r.contextEq
  exact ⟨hs, hl, hr, hv, hm⟩

theorem Data.scope_exists {b u} (r : Data b u) :
    ∃ d, r.candidate.E.declOf .contract ⟨none, contractName⟩ = some d := by
  obtain ⟨parts, _, _, found⟩ := ConstructorContextProvenance.unitOf_scope r.unitEq
  exact ⟨_, found⟩

theorem Data.storage_typed {b u} (r : Data b u) : StorageTyped r.candidate.E u.C :=
  ConstructorContextProvenance.primitive_unit_storageTyped r.unitEq

theorem Data.resolved_nil {b u} (r : Data b u) :
    r.candidate.input.resolved = .block .nil :=
  ConstructorEmptySpelling.inferred_spelled_nil r.toUnitRow.ctx r.names r.result
    r.rawEq r.spellingEq r.inferenceEq

theorem Attached.placement {b u} (r : Attached b u) : u.Γ = [] ∧ u.output.names = [] := by
  have site := r.data.siteEq
  rw [r.data.callerEq] at site
  exact @ConstructorEmptyPlacement.callee_placement productionNames _ _ _ _ _ _ _ _
    site r.originalReceipt

/-- Canonical transport of the existing empty map after proved context equations. -/
def emptyMap {src : Source.RCtx} {tgt : Ctx} (hs : src = []) (ht : tgt = []) :
    ContextMap src tgt := by
  subst src
  subst tgt
  exact ContextMap.empty
theorem emptyMap_aligned {src : Source.RCtx} {tgt : Ctx} (hs : src = []) (ht : tgt = []) :
    ConstructorV4.CaptureAligned (emptyMap hs ht) := by
  subst src
  subst tgt
  exact ConstructorV4.captureAligned_of_aligned .nil

def Attached.map {b u} (r : Attached b u) : ContextMap r.data.candidate.ctx u.Γ :=
  emptyMap r.data.ctx_empty r.placement.1
theorem Attached.map_eq {b u} (r : Attached b u) :
    r.map = emptyMap r.data.ctx_empty r.placement.1 := rfl
theorem Attached.aligned {b u} (r : Attached b u) : ConstructorV4.CaptureAligned r.map :=
  emptyMap_aligned _ _
theorem Attached.program_nil {b u} (r : Attached b u) :
    u.output.program = ⟨u.Γ, .nil⟩ :=
  CalleeResidualV4.Constructor.nil_program_of_productionV2
    r.originalReceipt r.data.elaboratedEq

theorem Attached.lower_fresh {b u} (r : Attached b u)
    (produced : @Production productionNames r.data.candidate u) : LowerFresh r.data.candidate u :=
  ConstructorModifierCounter.lower_fresh produced (by
    change b.site ≠ .loop
    rw [r.data.siteEq]
    intro h
    cases h)

theorem Attached.initial_matching {b u} (r : Attached b u)
    (_produced : @Production productionNames r.data.candidate u) (_accepted : Accepted u)
    (src : Source.EMState r.data.candidate.E r.data.candidate.ctx) :
    ∃ tgt : State u.C u.Γ,
      r.map.Related (fun τ v => valRel τ v) src.1 tgt.env ∧ globRel src.2 tgt :=
  OrdinaryCalleeV4.initial_matching_of_alignment r.aligned r.data.storage_typed src

theorem Attached.frame_matching {b u} (r : Attached b u)
    (_produced : @Production productionNames r.data.candidate u) (_accepted : Accepted u)
    (G : Source.Glob r.data.candidate.E) (F : Source.Fr)
    (static : F.static = false) (checked : F.checked = true)
    (src : Source.EMState r.data.candidate.E r.data.candidate.ctx) :
    ∃ tgt : State u.C u.Γ,
      r.map.Related (fun τ v => valRel τ v) src.1 tgt.env ∧
      globRel src.2 tgt ∧ frameRel G F tgt :=
  OrdinaryCalleeV4.frame_matching_of_alignment r.aligned r.data.storage_typed
    G F static checked src

theorem Attached.runtime {b u} (r : Attached b u)
    (produced : @Production productionNames r.data.candidate u) (_accepted : Accepted u) :
    LowerFresh r.data.candidate u ∧
    ∃ emb : Thin u.Γ u.output.program.1,
    ∀ (G : Source.Glob r.data.candidate.E) (F : Source.Fr) (nps : Nat)
      (ph : Option (Source.Ph r.data.candidate.E))
      (src : Source.EMState r.data.candidate.E r.data.candidate.ctx) (tgt : State u.C u.Γ),
      r.map.Related (fun τ v => valRel τ v) src.1 tgt.env → globRel src.2 tgt →
      FrameRel G F tgt →
      (∀ n, (sourceRun r.data.candidate G F n nps ph src).1 ≠ .error .timeout →
        diagramV4Ordinary.Final r.map emb (sourceRun r.data.candidate G F n nps ph src)
          (u.output.program.2.runF (diagramV4Ordinary.fuel n) tgt)) ∧
      (∀ n n', n ≤ n' →
        (sourceRun r.data.candidate G F n nps ph src).1 ≠ .error .timeout →
        sourceRun r.data.candidate G F n' nps ph src =
          sourceRun r.data.candidate G F n nps ph src) ∧
      (∀ n, u.output.program.2.runF n tgt ≠ .error .diverge →
        ∃ j, diagramV4Ordinary.Final r.map emb
          (sourceRun r.data.candidate G F j nps ph src) (u.output.program.2.runF n tgt)) :=
  ⟨r.lower_fresh produced,
    ConstructorNilRuntime.runtime r.data.resolved_nil u.output.program r.program_nil r.map⟩


end Solidity.Correctness.Lowering.Sim.ConstructorPrototype

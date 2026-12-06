import Solidity.Correctness.Lowering.Sim.Match.ConstructorV4
/-! H7536's genuine constructor fixture (579bd4adf3ad) with empty ambient
tables. Kernel proofs and executable producer checks are distinguished below. -/
namespace Solidity.Examples.Lowering.Sim.ConstructorV4
open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.ConstructorV4
open Solidity.Goals.Shrink.Lowering
open Solidity.Lowering.V07 (ContextMap)
open Solidity.Correctness.Lowering.Total.Version
open Solidity.Correctness.Lowering.Total.Decode
-- These three definitions preserve the H7536 production input verbatim.
def constructorDeclaration : FunDecl :=
  { sourceDecl := some { callable := .constructor }, params := [], body := [] }
def constructorBody : Body :=
  { Coverage.body with
    input := { Coverage.body.input with returnSlots := some [] }
    site := .callee constructorDeclaration [] true false [] [] 0 }
def constructorEmitted : Emitted where
  C := { vars := [] }
  Γ := []
  output :=
    { raw := [], afterLower := ⟨([], 0), {}⟩,
      elabScope := calleeScope { funs := [] } [] false 0 0,
      beforeElab := ⟨([], 0), {}⟩, afterElab := ⟨([], 0), {}⟩,
      elaborated := [], names := [], program := ⟨[], .nil⟩ }
/-- Genuine constructor production; no decoding or binding premise is assumed. -/
theorem constructor_production : @ProductionV2 productionNames constructorBody constructorEmitted := by
  letI : FreshNames := productionNames
  have lowered : calleeBody constructorEmitted.C constructorDeclaration [] true false [] = pure [] := by
    have loops : lowerLoops (some []) [] = pure [] := by
      unfold lowerLoops
      rw [lowerList]
      rfl
    have liftNil : ElabM.lift (pure ([] : List RawStmt)) = pure [] := rfl
    have fresh (avoid live : List String) :
        ElabM.lift (freshenBlocks avoid live []) = pure [] := by
      rw [freshenBlocks_nil]
      rfl
    simp only [calleeBody, constructorDeclaration, renameStmts_nil,
      List.map_nil, pure_bind, loops, lowerReturns_nil, liftNil, wrapMods_nil,
      Bool.false_eq_true, ↓reduceIte, constructorEmitted, List.nil_append, fresh]
    rfl
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · change (((calleeBody constructorEmitted.C constructorDeclaration
      [] true false []).run _).run _).run _ = _
    rw [lowered]; rfl
  · change (((elabStmtsP constructorEmitted.C []).run _).run _).run _ = _
    rw [elabStmtsP_nil]; rfl

theorem constructor_accepted : Accepted constructorEmitted := .nil
example : constructorEmitted.C.ctor = none ∧ constructorEmitted.C.funs = [] := ⟨rfl, rfl⟩

/-- Frozen-diagram rejection is a regression, never the new binding's proof. -/
theorem constructor_unassociated (b : Body) (u : Emitted)
    (d : FunDecl) (ρ : List (String × String)) (selfFrame : Bool)
    (Γf : ECtx) (funs : List (Name × FunDecl)) (k₀ : Nat)
    (site : b.site = .callee d ρ true selfFrame Γf funs k₀)
    (m : ContextMap b.ctx u.Γ) : ¬ diagramV3.Assoc b u m := by
  intro assoc
  rcases assoc with old | unchecked
  · rcases old.2.2.2 with ⟨s, spells, _⟩ | ⟨alias, binding, c, s, _, bound, _⟩
    · have plain := spells.1
      simp only [Total.Decode.plain, request, site, siteCallee,
        Option.isNone, Bool.false_and] at plain
      cases plain
    · have callee := bound.toBound.callee
      simp only [request, site, siteCallee, Option.some.injEq] at callee
      subst c
      cases bound.toBound.ordinaryEntry
  · rcases unchecked.2.2.2.2.2 with ⟨raw, s, _, spells, _⟩ | empty
    · have plain := spells.1
      simp only [Total.Decode.plain, UncheckedV2.wrapped, request, site,
        siteCallee, Option.isNone, Bool.false_and] at plain
      cases plain
    · have callee := empty.1
      simp only [request, site, siteCallee] at callee
      cases callee

theorem constructor_no_sameInput (b : Body) (same : b.SameInput constructorBody)
    (m : ContextMap b.ctx constructorEmitted.Γ) : ¬ diagramV3.Assoc b constructorEmitted m :=
  constructor_unassociated b constructorEmitted _ _ _ _ _ _ same.1 m

/-- Original hk-conditional regression statements remain available. -/
example (_hk : Solidity.Goals.elabKernelTotal) :
    @ProductionV2 productionNames constructorBody constructorEmitted := constructor_production

theorem not_totalV2 (_hk : Solidity.Goals.elabKernelTotal) : ¬ @Diagram.TotalV2 productionNames diagramV3 := by
  intro total
  obtain ⟨b, same, m, assoc⟩ := total constructorBody constructorEmitted
    constructor_production constructor_accepted
  exact constructor_no_sameInput b same m assoc

def bindingSite : ConstructorV4.Site :=
  ⟨Total.Decode.tablesS, [], { pipeline := .legacy }, "C"⟩
private def node : Source.Syn (.part false) := .constructor .nil .nil false none (.block .nil)
private def unit : Source.Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil (.cons node .nil)) .nil)
private def decl : Source.Decl := ⟨.constructor, "", some "C", false, node⟩
private def env : Source.Env :=
  ⟨[⟨.contract, "C", none, true, .contract false "C" .none .nil (.cons node .nil)⟩, decl]⟩
private def resolution : Source.Resolution := Source.resolveUnit {pipeline := .legacy} unit
private def frame := (decl.frame? env).get (by rfl)
private theorem body_some : (Source.elabBody env decl).isSome = true :=
  Solidity.Lowering.P9.InferenceCuts.body_some _ _ frame rfl (by rfl)
    (by rw [show decl.modInvs = .nil from rfl, Source.Syn.invList])
private theorem elaborates : Source.elaborates env = true := by
  have bases : (Source.elabBaseArgs env "C").isSome = true := by
    have hi : (env.inheritOf "C").inheritList = [] := by
      rw [show env.inheritOf "C" = .nil from rfl, Source.Syn.inheritList]
    have hs : (Source.elabInherit env "C" (env.inheritOf "C").inheritList).isSome = true := by
      rw [hi, Source.elabInherit]; rfl
    unfold Source.elabBaseArgs
    cases he : Source.elabInherit env "C" (env.inheritOf "C").inheritList with
    | none => have hx := hs; rw [he] at hx; cases hx
    | some v =>
        cases v
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · rfl
        · rename_i d hd
          have same : d = decl := Option.some.inj
            (hd.symm.trans (show env.ctorDecl "C" = some decl from rfl))
          subst d
          split
          · rfl
          · rename_i f hf
            have same : f = frame := Option.some.inj
              (hf.symm.trans (show decl.frame? env = some frame from rfl))
            subst f
            have hL : frame.locals = env.ctorFrameLocals "C" := by
              simp only [Source.Env.ctorFrameLocals, Source.Env.ctorFrame, hd,
                Option.bind_some, hf]
            have ok : (Source.elabCtorBases env "C" decl frame hL decl.modInvs.invList).isSome = true := by
              rw [show decl.modInvs = .nil from rfl, Source.Syn.invList, Source.elabCtorBases]
              rfl
            cases hc : Source.elabCtorBases env "C" decl frame hL decl.modInvs.invList with
            | none => rw [hc] at ok; cases ok
            | some v => cases v; rfl
  change ((true && ((Source.elabBody env decl).isSome && true)) &&
    true && ((Source.elabBaseArgs env "C").isSome && true)) = true
  rw [body_some, bases]; rfl

/-- The real constructor producer binds H7536 despite C.ctor = none. -/
theorem binding_exists : ∃ s, produce bindingSite constructorEmitted.C constructorDeclaration = some s := by
  unfold produce
  rw [show Constructor.declarationParts bindingSite.tables bindingSite.registry
    { constructorEmitted.C with ctor := some constructorDeclaration } = some (.cons node .nil) from rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show Total.Decode.Callee.withFunctions bindingSite.tables bindingSite.registry
    bindingSite.scope (.cons node .nil) constructorEmitted.C.funs = some unit from by
      simp only [Total.Decode.Callee.withFunctions, Total.Decode.Callee.appendParts]
      rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change ∃ s, CalleeBinding.fromResolution resolution decl = some s
  unfold CalleeBinding.fromResolution
  have hr : resolution.env = env := rfl
  simp only [Source.elaborate, hr, elaborates, ↓reduceIte,
    Option.bind_eq_bind, Option.bind_some]
  rw [show decl.frame? env = some frame from rfl]
  simp only [Option.bind_some]
  cases hb : Source.elabBody resolution.env decl with
  | none => have h := body_some; change (Source.elabBody resolution.env decl).isSome = true at h
            rw [hb] at h; cases h
  | some body => exact ⟨_, rfl⟩

/-- The same production input now has a genuinely constructor-bound Source body. -/
theorem constructor_witness : ∃ b, b.SameInput constructorBody ∧
    ∃ m, Nonempty (Witness b constructorEmitted m) := by
  obtain ⟨s, hs⟩ := binding_exists
  obtain ⟨_, _, _, _, _, _, _, hf, _, hb, _⟩ := produce_bound hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, hr, _⟩ := produce_constructor hs
  have hl : s.body.locals = [] := by
    have derived := Source.mem_of_map_val hb
    obtain ⟨f, after, hf', ⟨D, _, _, _, hl, _, _⟩, _⟩ := derived
    have same : f = s.frame := Option.some.inj (hf'.symm.trans hf)
    subst f
    rw [Source.Frame.locals, hn, hr] at hl
    exact hl
  rcases s with ⟨source, declaration, f, rb⟩
  rcases rb with ⟨ps, rs, inModifier, locals, after, items, mods⟩
  dsimp only at hl
  subst locals
  let b : Body :=
    { E := source.res.env, returns := rs, modifier := inModifier, control := .body,
      ctx := [], input := ⟨[], .block items, some [], { funs := [] }, ⟨([], 0), {}⟩⟩,
      site := .callee constructorDeclaration [] true false [] [] 0 }
  refine ⟨b, ⟨rfl, rfl, rfl, rfl, rfl⟩, ContextMap.empty, ⟨?_⟩⟩
  refine ⟨bindingSite, ⟨constructorDeclaration, [], true, false, [], [], 0⟩,
    ⟨source, declaration, f, ⟨ps, rs, inModifier, [], after, items, mods⟩⟩,
    rfl, rfl, hs, ?_, ⟨after, items, rfl, rfl⟩,
    captureAligned_of_aligned Aligned.nil, (by intro τ i; cases i), ?_⟩
  · exact constructor_production
  · intro x T mem; cases mem

/-- The positive control contributes the genuine constructor branch. -/
theorem associated : ∃ b, b.SameInput constructorBody ∧
    ∃ m, AssocV4 b constructorEmitted m := by
  obtain ⟨b, same, m, witness⟩ := constructor_witness
  exact ⟨b, same, m, Or.inr witness⟩

/-- The additive constructor branch preserves loop association exactly. -/
example {b : Body} {u : Emitted} {m : ContextMap b.ctx u.Γ}
    (hl : b.site = .loop) : AssocV4 b u m ↔ UncheckedV2.AssocV3 b u m :=
  loop_iff hl

-- Executable controls use the full constructor producer, retaining parameters/body.
def parameterConstructor : FunDecl :=
  { sourceDecl := some { callable := .constructor },
    params := [("seed", .prim .uint), ("enabled", .prim .bool)],
    body := [.assign (.name "x") (.name "seed")] }
def parameterContract : Solidity.Contract := { vars := [("x", .prim .uint)] }
#guard (produce bindingSite parameterContract parameterConstructor).isSome
#guard (produce bindingSite constructorEmitted.C constructorDeclaration).isSome

/-- Retain two differently typed captures with the existing thinning API. -/
example : CaptureAligned
    ((ContextMap.empty).wk (Thin.drop (t := .val .bool) (Thin.drop (t := .kint) Thin.refl))) :=
  ⟨[], ContextMap.empty, _, Aligned.nil, rfl⟩

-- Executable real producer check, followed by kernel slot-selection controls.
private def slotConstructor : FunDecl :=
  { sourceDecl := some { callable := .constructor }, params := [("seed", .prim .bool)], body := [] }
private def slotFrame : Source.Frame := ⟨[some "seed"], [.bool], [], [], .nil, false, false⟩
private def slotCallee : Total.CalleeRequest :=
  ⟨slotConstructor, [("seed", "actual")], true, false,
    [("capture", .val .bool), ("actual", .val .bool)], [], 0⟩
private def parameterMap := ContextMap.empty.cons .bool (.val .bool)
private def actualMap := parameterMap.wk (Thin.drop (t := .val .bool) Thin.refl)
private def captureMap := parameterMap.wk (Thin.keep (Thin.drop (t := .val .bool) Thin.refl))
#guard ((produce bindingSite { vars := [] } slotConstructor).map (fun s => s.frame.locals)) ==
  some slotFrame.locals
theorem parameter_slot_binding : CaptureAligned actualMap ∧ RenamedSlots actualMap slotCallee slotFrame := by
  refine ⟨⟨_, parameterMap, _, .cons _ _ .nil (liftable_prim .bool), rfl⟩, ?_⟩
  intro τ i
  cases i with
  | here => exact ⟨"seed", rfl, rfl⟩
  | there i => cases i
theorem capture_slot_rejected : ¬ RenamedSlots captureMap slotCallee slotFrame := by
  intro h
  obtain ⟨x, hx, bad⟩ := h (Source.Idx.here (Γ := []))
  have name : x = "seed" := (Prod.mk.inj (Option.some.inj hx)).1.symm
  subst x
  cases bad

#print axioms parameter_slot_binding
#print axioms capture_slot_rejected
#print axioms produce_bound
#print axioms Witness.lowered
#print axioms Witness.checked
#print axioms Witness.placement
#print axioms frame_matching
#print axioms not_totalV2
#print axioms CaptureAligned.locals
#print axioms produce_constructor
#print axioms constructor_production
#print axioms binding_exists
#print axioms constructor_witness
#print axioms associated

end Solidity.Examples.Lowering.Sim.ConstructorV4

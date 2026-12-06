import Solidity.Correctness.Lowering.Sim.Match.AssociationV2.Provenance
import Solidity.Correctness.Lowering.Sim.Match.AssociationV2
import Solidity.Goals.ElabTotal

/-! Recursive association composition for `Solidity.Goals.loweringBySimulation`.
The public equations below use exactly the existing kernel obligation. Trace
existence retains an optional event: it does not assert fresh-frame presence.
Existential Coverage and the universal recursive TotalV2 obligation are distinct.
-/
namespace Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

open Solidity.ElabCallTrace
open Solidity.Goals.Shrink.Lowering

/-- Actual body binding starts in the selected Source frame's full local
context, including every parameter and return slot. No empty-context premise
or independent body receipt replaces the producer's successful computation. -/
theorem binding_frame {res : Source.Resolution} {d : Source.Decl}
    {s : BindingOutput}
    (h : Total.Version.CalleeBinding.fromResolution res d = some s) :
    s.body.ps = s.frame.ps ∧ s.body.rs = s.frame.rs ∧
      s.body.inModifier = s.frame.inModifier ∧
      s.body.locals = Source.tysOf s.frame.locals := by
  obtain ⟨_, _, _, hf, _, hb⟩ :=
    Total.Version.CalleeBinding.fromResolution_bound h
  have derived : Source.RBody.Derived s.source.res.env d s.body :=
    Source.mem_of_map_val hb
  obtain ⟨frame, after, hf', ⟨D, hps, hrs, hm, hl, _, _⟩, _⟩ := derived
  have same : frame = s.frame := Option.some.inj (hf'.symm.trans hf)
  subst frame
  exact ⟨hps, hrs, hm, hl⟩

/-- The selected producer fixes the complete original parameter/return context.
This preserves slot order and does not infer caller placement or target names. -/
theorem binding_named_context
    {T : Total.Decode.Tables} {R : Total.CallSpellExt.Registry}
    {settings : Source.Settings} {scope : String}
    {leadingParts : Source.Syn (.list (.part false))}
    {fs : List (Name × FunDecl)} {index : Nat} {alias : Name} {d : FunDecl}
    {s : BindingOutput}
    (h : Total.Version.CalleeBinding.fromFunctions T R settings scope leadingParts
      fs index = some s) (hi : fs[index]? = some (alias, d)) :
    s.body.inModifier = false ∧
      s.body.locals = Source.tysOf
        ((((d.params.map (fun p => some p.1) ++ d.rets.map (fun p => some p.1)).zip
          (s.frame.ps ++ s.frame.rs)).map (fun (n, τ) => (n.getD "", τ))).reverse) := by
  obtain ⟨_, _, _, _, _, hb⟩ :=
    Total.Version.CalleeBinding.fromFunctions_bound h hi
  obtain ⟨_, _, _, _, _, _, _, hn, hrn, _, _, _, hm⟩ :=
    Total.Version.CalleeBinding.fromFunctions_frame h hi
  have frame := binding_frame hb
  refine ⟨frame.2.2.1.trans hm, ?_⟩
  rw [frame.2.2.2, Source.Frame.locals, hn, hrn]

/-- Recursive association binds the site's declaration in the contract itself.
A different scope-selected declaration cannot be substituted to obtain Coverage. -/
theorem recursive_declaration {b : Body} {u : Emitted} {alias : Name}
    {d : FunDecl} {ρ : List (String × String)} {ctor selfFrame : Bool}
    {Γf : ECtx} {funs : List (Name × FunDecl)} {k₀ : Nat}
    {sc : ElabScope} {rf : RecFrame}
    (site : b.site = .recursive d ρ ctor selfFrame Γf funs k₀ sc rf)
    (h : CalleeAt b u alias) : Semantics.lookupBy alias u.C.funs = some d := by
  obtain ⟨bindingSite, c, s, _, bound, _, _, _⟩ := h
  have hc : c = ⟨d, ρ, ctor, selfFrame, Γf, funs, k₀⟩ := by
    apply Option.some.inj
    simpa only [request, site, siteCallee] using bound.callee.symm
  subst c
  exact bound.lookup

namespace Candidate

/-- A candidate with the same declaration in scope and contract. The recursive
call is in an unreachable modifier tail; no execution of recursion is claimed. -/
def returnModifier : ModApp :=
  { name := "m", params := [], args := [],
    body := [.ret none, .call (.name "f") [], .hole] }
def modifiedDeclaration : FunDecl :=
  { Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration with
    mods := [returnModifier] }
def modifiedC : Solidity.Contract :=
  { vars := [], funs := [("f", modifiedDeclaration)] }
def modifierParts : Source.Syn (.list (.part false)) :=
  .cons (.modifier "m" .none false none (.some (.block
    (.cons (.stmtItem (.returnStmt .none))
      (.cons (.stmtItem (.simpleStmt (.exprStmt
        (.call (.ident "f") (.positional .nil)))) )
        (.cons (.stmtItem (.simpleStmt (.exprStmt (.ident "_")))) .nil)))))) .nil

theorem modified_callees : modifiedDeclaration.callees = ["f"] := by
  simp [FunDecl.callees, modifiedDeclaration, returnModifier,
    Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration,
    RawStmt.calleesList, RawStmt.flatMapDeep, RawStmt.exprs, RawExpr.callees]

theorem modified_valueCallees : modifiedDeclaration.valueCallees modifiedC = [] := by
  simp [FunDecl.valueCallees, modifiedC, modifiedDeclaration, returnModifier,
    Solidity.Correctness.Lowering.Sim.AssociationV2.emptyDeclaration,
    FunDecl.callees, RawStmt.calleesList, RawStmt.flatMapDeep, RawStmt.exprs,
    RawExpr.callees]

theorem classified : isRecursiveC modifiedC "f" = true := by
  change (reachableBy (fun d => d.callees ++ d.valueCallees modifiedC)
    [("f", modifiedDeclaration)] "f").contains "f" = true
  simp only [reachableBy, Semantics.lookupBy, List.length_cons, List.length_nil,
    ↓reduceIte, Option.map_some, Option.getD_some, apply_ite, modified_callees,
    modified_valueCallees, List.append_nil]
  rw [Std.Range.forIn_eq_forIn_range']
  rfl

private def sourceFunction : Source.Syn (.part false) :=
  .function (.ident "f") .nil (some .internal) none
    (.cons (.modInv ⟨"m", []⟩ (.some (.positional .nil))) .nil)
    false none .nil (.some (.block .nil))
private def sourceModifierNode : Source.Syn (.part false) :=
  match modifierParts with
  | .cons m _ => m
  | .nil => .modifier "m" .none false none .none
private def sourceParts : Source.Syn (.list (.part false)) :=
  .cons sourceModifierNode (.cons sourceFunction .nil)
private def sourceUnit : Source.Syn .unit :=
  .unit (.cons (.contract false "C" .none .nil sourceParts) .nil)
private def sourceDecl : Source.Decl := ⟨.function, "f", some "C", false, sourceFunction⟩
private def modifierDecl : Source.Decl := ⟨.modifier, "m", some "C", false, sourceModifierNode⟩
private def sourceEnv : Source.Env :=
  ⟨[⟨.contract, "C", none, true, .contract false "C" .none .nil sourceParts⟩,
    modifierDecl, sourceDecl]⟩
private def sourceResolution : Source.Resolution :=
  ⟨sourceUnit, sourceEnv, .legacy,
    Source.Settings.coder { pipeline := .legacy } sourceUnit⟩
private theorem source_resolve : Source.resolveUnit { pipeline := .legacy } sourceUnit =
    sourceResolution := by
  simp only [Source.resolveUnit, Source.Syn.env, Source.Syn.decls, sourceUnit,
    Source.Syn.collect, sourceParts, sourceFunction, sourceModifierNode, modifierParts]
  rfl
private theorem source_bases : sourceEnv.bases "C" = [] := by
  change (Source.inheritPaths (.nil : Source.Syn (.list .inherit))).map
    (fun p => p.tail.getLast?.getD p.head) = []
  rw [Source.inheritPaths]
  · rfl
  · intro c x xs hc hh; cases Source.Cat.list.inj hc; cases hh
  · intro p a hc _; cases hc
private theorem source_linearize : sourceEnv.linearize "C" = some ["C"] := by
  change sourceEnv.linearizeF 4 "C" = some ["C"]
  rw [Source.Env.linearizeF, source_bases]
  rfl
private def functionFrame := (sourceDecl.frame? sourceEnv).get (by rfl)
private def modifierFrame := (modifierDecl.frame? sourceEnv).get (by rfl)
private theorem function_infer :
    (Source.ItemsD.infer (functionFrame.ctx sourceEnv sourceDecl.scope)
      functionFrame.locals functionFrame.body).isSome = true := by rfl
private theorem modifier_infer :
    (Source.ItemsD.infer (modifierFrame.ctx sourceEnv modifierDecl.scope)
      modifierFrame.locals modifierFrame.body).isSome = true := by rfl

private theorem function_mods :
    (Source.elabMods sourceEnv sourceDecl functionFrame sourceDecl.modInvs.invList).isSome =
      true := by
  have hm : sourceEnv.modifierAt (some "C") ⟨"m", []⟩ = some (modifierDecl, []) := by
    simp only [Source.Env.modifierAt, Source.Env.lookupPath, Source.Env.lookup,
      source_linearize]
    rfl
  have hi : sourceDecl.modInvs.invList = [(⟨"m", []⟩, .some (.positional .nil))] := by
    rw [show sourceDecl.modInvs =
      .cons (.modInv ⟨"m", []⟩ (.some (.positional .nil))) .nil from rfl,
      Source.Syn.invList, Source.Syn.invList]
  rw [hi, Source.elabMods, Source.elabMods]
  dsimp only [Bind.bind, Option.bind]
  split
  next m ps he =>
    have eq : (m, ps) = (modifierDecl, []) := Option.some.inj (he.symm.trans hm)
    cases eq
    rfl
  next he =>
    change sourceEnv.modifierAt (some "C") ⟨"m", []⟩ = none at he
    rw [hm] at he; cases he
private theorem modifier_body : (Source.elabBody sourceEnv modifierDecl).isSome = true :=
  Solidity.Lowering.P9.InferenceCuts.body_some _ _ modifierFrame rfl modifier_infer
    (by rw [show modifierDecl.modInvs = .nil from rfl, Source.Syn.invList])
private theorem function_body : (Source.elabBody sourceEnv sourceDecl).isSome = true := by
  have hf : sourceDecl.frame? sourceEnv = some functionFrame := rfl
  have hi := function_infer
  have hm := function_mods
  unfold Source.elabBody
  split
  next he => rw [he] at hf; cases hf
  next f he =>
    have same : f = functionFrame := Option.some.inj (he.symm.trans hf)
    subst f
    split
    next he => rw [he] at hi; cases hi
    next after derivation he =>
      split
      next he => rw [he] at hm; cases hm
      next mods hmods he => rfl
private theorem source_elaborates : Source.elaborates sourceEnv = true := by
  have hb : (Source.elabBaseArgs sourceEnv "C").isSome = true :=
    Solidity.Lowering.P9.InferenceCuts.base_some _ _
      (by rw [show sourceEnv.inheritOf "C" = .nil from rfl, Source.Syn.inheritList]) rfl
  change ((true && ((Source.elabBody sourceEnv modifierDecl).isSome && ((Source.elabBody sourceEnv sourceDecl).isSome && true))) &&
    true && ((Source.elabBaseArgs sourceEnv "C").isSome && true)) = true
  rw [modifier_body, function_body, hb]
  rfl

/-- The actual binding producer succeeds on the same declaration used by the
recursive caller candidate. This supplies binding, not caller/event success. -/
theorem binding_exists : ∃ s : BindingOutput,
    Total.Version.CalleeBinding.fromFunctions Total.Decode.tablesS []
      { pipeline := .legacy } "C" modifierParts modifiedC.funs 0 = some s := by
  unfold Total.Version.CalleeBinding.fromFunctions
  rw [show Total.Decode.Callee.withFunctions Total.Decode.tablesS [] "C" modifierParts
      modifiedC.funs = some sourceUnit by
    simp only [Total.Decode.Callee.withFunctions, modifiedC, modifiedDeclaration,
      emptyDeclaration, returnModifier, Total.Decode.Callee.functionParts,
      Total.Decode.Callee.fromMetadata, Total.Decode.Callee.functionDecl,
      Total.Decode.Callee.modifiers, Total.Decode.Calls.exprs,
      Total.Decode.Callee.ordinaryVisibility, Total.Decode.Callee.signature,
      Total.Decode.Tables.WithExpr.items, Total.Decode.Callee.ordinaryNode,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Total.Decode.Callee.appendParts, modifierParts, sourceUnit, sourceParts,
      sourceModifierNode, sourceFunction]
    rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [source_resolve]
  change ∃ s, Total.Version.CalleeBinding.fromResolution sourceResolution sourceDecl = some s
  unfold Total.Version.CalleeBinding.fromResolution
  simp only [Source.elaborate, show sourceResolution.env = sourceEnv from rfl,
    source_elaborates, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  dsimp only [sourceResolution]
  cases hb : Source.elabBody sourceEnv sourceDecl with
  | none => have h := function_body; rw [hb] at h; cases h
  | some body => exact ⟨_, rfl⟩

/-- The actual binding supplies a Source body and Reads at every recursive site
parameter. This constructs no caller success, emitted frame or association. -/
theorem bound_body_exists (ρ : List (String × String)) (ctor selfFrame : Bool)
    (Γf : ECtx) (funs : List (Name × FunDecl)) (k₀ : Nat)
    (sc outer : ElabScope) (before : Solidity.Correctness.Lowering.Checker.Snapshot)
    (rf : RecFrame) : ∃ (s : BindingOutput) (b : Body),
    Total.Version.CalleeBinding.fromFunctions Total.Decode.tablesS []
      { pipeline := .legacy } "C" modifierParts modifiedC.funs 0 = some s ∧
    b.site = .recursive modifiedDeclaration ρ ctor selfFrame Γf funs k₀ outer rf ∧
    b.input.raw = modifiedDeclaration.body ∧
    b.input.returnSlots = some (returnSlots modifiedDeclaration ρ) ∧
    b.input.scope = sc ∧ b.input.before = before ∧ b.ctx = [] ∧ Reads b (program s) := by
  obtain ⟨s, hs⟩ := binding_exists
  let b : Body :=
    { E := s.source.res.env, returns := s.body.rs, modifier := s.body.inModifier,
      control := .body, ctx := s.body.locals,
      input := ⟨modifiedDeclaration.body, .block s.body.items,
        some (returnSlots modifiedDeclaration ρ), sc, before⟩,
      site := .recursive modifiedDeclaration ρ ctor selfFrame Γf funs k₀ outer rf }
  refine ⟨s, b, hs, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change s.body.locals = []
    rw [(binding_named_context hs
      (show modifiedC.funs[0]? = some ("f", modifiedDeclaration) from rfl)).2]
    rfl
  · exact ⟨s.body.out, s.body.items, rfl, rfl⟩

/-- Exact fresh-candidate lookup; no preparation, callback or event success is inferred. -/
theorem selection (outer : ElabScope) :
    let sc := { outer with funs := modifiedC.funs, recs := [] }
    sc.funs.findIdx? (·.1 == "f") = some 0 ∧
    sc.funs[0]? = some ("f", modifiedDeclaration) ∧
    sc.recs.find? (·.name == "f") = none ∧
    ∃ hi : 0 < sc.funs.length, (sc.funs[0]).1 = "f" ∧
      ∀ j (hj : j < 0), (sc.funs[j]'(Nat.lt_trans hj hi)).1 ≠ "f" := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact Provenance.declaration_selection _ _ _ rfl

section Lowering
variable [FreshNames]

private theorem modifier_rename :
    renameStmts [] returnModifier.body = pure returnModifier.body := by
  change renameStmts [] [.ret none, .call (.name "f") [], .hole] = _
  rw [renameStmts_leaf [] _ (.ret none) rfl,
    renameStmts_leaf [] _ (.call (.name "f") []) rfl,
    renameStmts_leaf [] _ .hole rfl, renameStmts_nil]
  rfl

private theorem modifier_loops :
    lowerLoops (some []) returnModifier.body = pure returnModifier.body := by
  funext sc st memo
  simp only [lowerLoops, returnModifier, lowerList.eq_def, lowerStmt.eq_def]
  rfl

private theorem modifier_wrap :
    wrapMod modifiedC none returnModifier [] = pure [] := by
  have hr : returnModifier.body.any RawStmt.hasReturn = true := by
    change (RawStmt.hasReturn (.ret none) || _) = true
    rw [RawStmt.hasReturn_ret_none]
    rfl
  change (do
    let code ← renameStmts [] returnModifier.body
    let code ← if code.any RawStmt.hasReturn then
        ElabM.lift (lowerReturns [] (← lowerLoops (some []) code))
      else pure code
    pure (← ElabM.lift (code.mapM (RawStmt.fillHole [])))) = pure []
  rw [modifier_rename]
  simp only [pure_bind, hr, ↓reduceIte, modifier_loops]
  rw [show lowerReturns [] returnModifier.body = pure [] from
    lowerReturns_ret_none [] _]
  rfl

/-- The actual same-declaration candidate lowers successfully to an empty body.
Equality of computations retains every caller scope, local state and memo;
this does not yet assert a call or recursive event succeeds. -/
theorem candidate_lowered :
    calleeBody modifiedC modifiedDeclaration [] false false [] = pure [] := by
  have loops : lowerLoops (some []) [] = pure [] := by
    unfold lowerLoops
    rw [lowerList.eq_def]
    rfl
  have liftNil : ElabM.lift (pure ([] : List RawStmt)) = pure [] := rfl
  have wrapped : wrapMods modifiedC [] none [returnModifier] = pure [] := by
    rw [wrapMods_cons, wrapMods_nil]
    simpa only [pure_bind] using modifier_wrap
  have mods :
      modifiedDeclaration.mods.map
        (fun m => { m with args := m.args.map (·.rename []) }) =
      [returnModifier] := rfl
  simp only [calleeBody,
    show modifiedDeclaration.body = [] from rfl,
    show modifiedDeclaration.rets = [] from rfl,
    show modifiedC.evalOrder.modifierFrames = false from rfl,
    List.map_nil, renameStmts_nil, pure_bind, loops, lowerReturns_nil,
    liftNil, Bool.false_eq_true, ↓reduceIte, mods, wrapped,
    List.nil_append, freshenBlocks_nil]
  rfl

/-- The actual lowering observer records the caller's full scope and both
unchanged mutable layers; no successful lowering premise is assumed. -/
theorem candidate_observed (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    observeCallLowering
      (calleeBody modifiedC modifiedDeclaration [] false false []) sc st memo =
      .ok ((([], sc, (st, memo), (st, memo)), st), memo) := by
  rw [candidate_lowered]
  rfl

/-- Empty returns select the actual no-return assembly shape without a
successful-preparation premise, retaining arbitrary caller state. -/
theorem candidate_prepared (Γ : NCtx) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    Occurrence.prepare (C := modifiedC) "f" Γ .none none [] [] [] sc st memo =
      .ok ((⟨[], Γ.ctx, .none, []⟩, st), memo) := rfl

end Lowering

end Candidate

/-- Explicit empty child input; identifying it with actual caller lowering is
still a separate obligation. All recursive scope and counter fields are retained. -/
def emptyChildInput (C : Solidity.Contract) (alias : String) (outer : ElabScope)
    (funs : List (Name × FunDecl)) (selfFrame : Bool) (start counter depth : Nat)
    (below : Unit → Prog C [] []) : RecursiveFrameInput C [] :=
  { alias, params := [], rets := [], raw := [], outer, funs, selfFrame,
    locals := [], start, afterLowerCounter := counter, placementNames := [], depth, below }

/-- Actual public callback and placement succeed for the empty child, including
its cleared inner memo and exact final counter. This is not caller reachability. -/
theorem empty_child_run (hk : Solidity.Goals.elabKernelTotal)
    (C : Solidity.Contract) [FreshNames] (alias : String) (outer : ElabScope)
    (funs : List (Name × FunDecl)) (selfFrame : Bool) (start counter depth : Nat)
    (below : Unit → Prog C [] []) :
    runRecursiveFrame (elabRec C ()).elabStmtsP
      (emptyChildInput C alias outer funs selfFrame start counter depth below) =
      .ok ⟨[], ([], counter), {}, ⟨[], Prog.nil⟩⟩ := by
  apply (runRecursiveFrame_eq_ok_iff _ _ _).mpr
  constructor
  · change ((elabRec C ()).elabStmtsP []) _ ([], counter) {} = _
    rw [(hk.1 C).1.1]
    rfl
  · rfl

/-- The eager helper really checks the canonical child over `recBase`; caller
locals and memo survive, while the counter comes from the child. No successful
callback premise or claim that a public caller reaches this helper is needed. -/
theorem empty_child_checked (hk : Solidity.Goals.elabKernelTotal)
    (C : Solidity.Contract) [FreshNames] (alias : String) (outer sc : ElabScope)
    (funs : List (Name × FunDecl)) (selfFrame : Bool) (start counter : Nat)
    (locals : ECtx × Nat) (memo : CallMemo) :
    let input := emptyChildInput C alias outer funs selfFrame start counter
    checkFirstRecursiveFrame (elabRec C ()).elabStmtsP input sc locals memo =
      .ok (((recursiveFrameThunk (elabRec C ()).elabStmtsP input,
        ⟨[], ([], counter), {}, ⟨[], Prog.nil⟩⟩), (locals.1, counter)), memo) := by
  dsimp only
  apply (checkFirstRecursiveFrame_eq_ok_iff _ _ _ _ _ _ _ _ _).mpr
  exact ⟨empty_child_run hk C alias outer funs selfFrame start counter
    (recDepth - 1) (fun _ => Prog.recBase), rfl, rfl, rfl⟩

namespace Candidate

/-- The canonical maker actually checks this candidate's empty child and emits
its event. Lowering snapshots are fixed by `candidate_observed`; reaching the
maker from the public caller is still a separate obligation. -/
theorem candidate_checked_event (hk : Solidity.Goals.elabKernelTotal) [FreshNames]
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let input := emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2
    ∃ event, checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP input
        modifiedDeclaration 0 0 [] sc (st, memo) (st, memo) sc st memo =
      .ok (((recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input, event), st), memo) ∧
      event.alias = "f" ∧ event.declaration = modifiedDeclaration ∧
      event.loweredRaw = [] ∧ event.parameterNames = [] ∧ event.returnNames = [] ∧
      event.beforeLower = (st, memo) ∧ event.afterLower = (st, memo) := by
  dsimp only
  let input := emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2
  refine ⟨FirstFrameEvent.ofFrame modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
    (input (recDepth - 1) (fun _ => Prog.recBase))
    ⟨[], ([], st.2), {}, ⟨[], Prog.nil⟩⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change Except.map (fun v => (((v.1.1.1,
    FirstFrameEvent.ofFrame modifiedDeclaration 0 0 [] sc (st, memo) (st, memo)
      (input (recDepth - 1) (fun _ => Prog.recBase)) v.1.1.2), v.1.2), v.2))
    (checkFirstRecursiveFrame (elabRec modifiedC ()).elabStmtsP input sc st memo) = _
  rw [empty_child_checked hk modifiedC "f" sc sc modifiedC.funs false st.2 st.2 st memo]
  rfl

/-- Actual candidate lowering and checking certify the same lazy thunk and
input snapshots. This is maker-level provenance, not public-caller occurrence. -/
theorem candidate_checked_provenance (hk : Solidity.Goals.elabKernelTotal) [FreshNames]
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let input := emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2
    let thunk := recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input
    ∃ event, checkFirstFrameEvent (elabRec modifiedC ()).elabStmtsP input
        modifiedDeclaration 0 0 [] sc (st, memo) (st, memo) sc st memo =
      .ok (((thunk, event), st), memo) ∧
      Provenance.CheckedFrameThunk (elabRec modifiedC ()).elabStmtsP [] thunk event ∧
      event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
      event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
      calleeBody modifiedC modifiedDeclaration [] false false []
        event.loweringScope event.beforeLower.1 event.beforeLower.2 =
          .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2) := by
  dsimp only
  let input := emptyChildInput modifiedC "f" sc modifiedC.funs false st.2 st.2
  obtain ⟨event, hframe, _⟩ := candidate_checked_event hk sc st memo
  have links := Provenance.observed_maker_links
    (calleeBody modifiedC modifiedDeclaration [] false false [])
    (elabRec modifiedC ()).elabStmtsP (input 0 (fun _ => Prog.recBase))
    modifiedDeclaration 0 0 [] sc sc (st, memo) (st, memo)
    st st st st memo memo memo memo []
    (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input) event
    (candidate_observed sc st memo) hframe
  refine ⟨event, hframe, ?_, links⟩
  obtain ⟨output, run, _, _, _, he⟩ := checkFirstFrameEvent_success
    (elabRec modifiedC ()).elabStmtsP input modifiedDeclaration 0 0 []
    sc (st, memo) (st, memo) sc st memo
    (recursiveFrameThunk (elabRec modifiedC ()).elabStmtsP input) event st memo hframe
  refine ⟨input, output, run, rfl, ?_, rfl⟩
  rw [he]
  rfl

end Candidate

variable (hk : Solidity.Goals.elabKernelTotal) (C : Solidity.Contract) [FreshNames]
include hk

/-- Extract the public call equation without replacing the kernel obligation
by an assumed producer equation or dropping any call-header parameter. -/
theorem public_call_eq (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    elabCallRet C f args res w targets ctor fresh self =
      elabCallRetWith C (elabRec C ()) f args res w targets ctor fresh self := by
  have hn := (hk.1 C).2.1
  rcases hn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, h⟩
  exact h f args res w targets ctor fresh self

/-- Public erasure is an equality of complete computations, including errors
and both mutable state layers. It does not choose or invent an event. -/
theorem public_trace_erase (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool) :
    Prod.fst <$> elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self =
      elabCallRet C f args res w targets ctor fresh self := by
  rw [elabCallRetWithTraceV2_erase, public_call_eq hk]

/-- The public successful computation and its traced counterpart have exactly
the same result, local context, fresh counter and memo. -/
theorem public_success_iff_trace (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo)
    (out : CallResult C) :
    elabCallRet C f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ event, elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self sc st memo =
          .ok (((out, event), finalSt), finalMemo) := by
  rw [public_call_eq hk]
  exact elabCallRetWith_eq_ok_iff_traceV2 C (elabRec C ())
    f args res w targets ctor fresh self sc st finalSt memo finalMemo out

/-- Public success carries the published occurrence and provenance certificate
for each present event, with the exact returned state. The optional event remains
optional: this theorem does not prove a recursive caller witness. -/
theorem public_success_iff_provenance (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor fresh self : Bool)
    (sc : ElabScope) (st finalSt : ECtx × Nat) (memo finalMemo : CallMemo)
    (out : CallResult C) :
    elabCallRet C f args res w targets ctor fresh self sc st memo =
        .ok ((out, finalSt), finalMemo) ↔
      ∃ observed, elabCallRetWithTraceV2 C (elabRec C ())
        f args res w targets ctor fresh self sc st memo =
          .ok (((out, observed), finalSt), finalMemo) ∧
        ∀ event, observed = some event →
          Provenance.ReturnedFrame sc (elabRec C ()).elabStmtsP f out event ∧
          (event.loweringScope = sc ∧ event.frameInput.outer = event.loweringScope ∧
            event.frameInput.afterLowerCounter = event.afterLower.1.2 ∧
            calleeBody C event.declaration event.«renaming» ctor (self || sc.selfFrame)
              event.calleeLocals event.loweringScope event.beforeLower.1 event.beforeLower.2 =
                .ok ((event.loweredRaw, event.afterLower.1), event.afterLower.2)) ∧
          (ctor = false ∧ sc.recs.find? (·.name == f) = none ∧
            isRecursiveC C f = true ∧ event.alias = f ∧
            sc.funs.findIdx? (·.1 == f) = some event.callerIndex ∧
            (sc.funs[event.callerIndex]?.map Prod.snd) = some event.declaration ∧
            event.contractIndex = (C.funs.findIdx? (·.1 == f)).getD 0) := by
  constructor
  · intro h
    rw [public_call_eq hk] at h
    exact Provenance.caller_event_occurrence C (elabRec C ()) f args res w
      targets ctor fresh self sc st finalSt memo finalMemo out h
  · rintro ⟨observed, traced, _⟩
    exact (public_success_iff_trace hk C f args res w targets ctor fresh self
      sc st finalSt memo finalMemo out).mpr ⟨observed, traced⟩

end Solidity.Correctness.Lowering.Sim.AssociationV2.Recursive

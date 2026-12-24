import Solidity.Examples.Stress.PaymentChannel.Contract
import Solidity.Examples.Summaries.Support

/-!
# One theorem per path, and past a signature check

`path_theorem n : φ` proves a function's obligation with the standard steps
(`sol_symex`, `sol_merge`, `CloseJ.peel`, `sol_close_eval`, `omega`, `grind`),
one theorem per path.  `sol_auto` closes only `extend` and `remaining`.

`withdraw` and `close` also call `_requireVoucher`, a private view function
that hashes an EIP-712 voucher in memory and compares `ecrecover`'s answer
with the sender.  Two things stop the standard tactics there:

* its inlined body is about 14.6 million nodes written out (it hashes byte by
  byte), and every compiled step compiles the whole formula;
* no call rule covers a callee that allocates memory and returns nothing:
  `Prog.within .view` is false of it.

`viewCall_valid` is the missing rule: such a call is dropped and the heap grown
(`Fml.grow`).  The command names the body by a constant, walks to the call and
applies the rule.  Nothing assumes what `keccak256` or `ecrecover` return, so
nothing about *who signed* is concluded.
-/

namespace Solidity.Stress.PaymentChannel

section Rule
set_option maxRecDepth 4096

/-- A call of a view function without assertions, its result unused: what
follows holds after it if it holds in every state with a grown heap and
everything else unchanged. -/
theorem holds_viewCall {C : Contract} {Γ ps Γf Γ₂ Γ₀ : Ctx} {f : Name} {args : Args C Γ ps}
    {body : Prog C ([] ++ ps) Γf} {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}
    (view : Prog.withinW .view body = true) (quiet : body.asserts = false)
    (values : Ctx.memFree ps = true) {σ : State C Γ}
    (rest : holds σ (.grow (.modal .box ω κ φ))) :
    holds σ (.modal .box (.cons (.call f args .none body) ω) κ φ) := by
  rw [holds_modal_iff, Prog.runSt_cons]
  show Modality.box.afterRunTR _ ((((TRun.call args .none body.ext body.runR σ).map
    (·.st)).bind _).bind _)
  rw [TRun.call_eq]
  cases hA : args.evalT σ with
  | error e =>
    exact ⟨trivial, fun hp => Args.evalT_noPanic σ args (hA.trans (by cases hp; rfl))⟩
  | ok a =>
    show Modality.box.afterRunTR _ (((Except.map (·.st) (TRun.callFrom .none body.ext
      body.runR σ ((CallRet.none (Γ := Γ)).enterT (σ.withEnv a)))).bind _).bind _)
    unfold TRun.callFrom
    cases hB : body.runR ((CallRet.none (Γ := Γ)).enterT (σ.withEnv a)).st with
    | error e =>
      exact ⟨trivial, fun hp => Prog.run_noPanic body quiet _ (hB.trans (by cases hp; rfl))⟩
    | ok o =>
      obtain ⟨he₁, hh₁, hb₁⟩ := CallRet.enterT_own (b := σ.H.length)
        (CallRet.none (Γ := Γ)) (σ.withEnv a) (Nat.le_refl _)
        (TEnv.Own.memFree values a) (Heap.ownAbove_length σ.heap)
      obtain ⟨hg, -, -, -⟩ := Prog.run_frameW body view 0 σ.H.length hB hb₁ he₁ hh₁
      have e₀ : σ.H <+: o.st.H := o.ext
      have hfr : TGFrameM .view σ o.st e₀ := TGFrameW.toM ⟨hg.keeps, hg.selfBalance, hg.tx, hg.keepsSt⟩
      have hM := rest ⟨e₀, o.st.heap, ()⟩ hfr.keeps
      rw [holds_modal_iff] at hM
      dsimp only [bind, Except.bind, Except.map, pure, Except.pure]
      obtain ⟨h1, h2⟩ := hfr.keepsSt (by decide)
      have hT : (State.adopt σ (⟨e₀, o.st.heap, ()⟩ : Grown σ.H fun _ => Unit)).1 =
          o.st.withEnv (CallRet.leaveT (TEnv.wk e₀ Γ σ.env) (CallRet.none (Γ := Γ))
            (TEnv.take [] (TEnv.drop body.ext o.st.env))) :=
        State.ext' h1.symm rfl HEq.rfl HEq.rfl h2.symm (hfr.selfBalance (by decide)).symm hfr.tx.symm
      rw [hT] at hM
      exact hM

/-- `holds_viewCall` behind a context. -/
theorem viewCall_valid {C : Contract} {Γ ps Γf Γ₂ Γ₀ : Ctx} {H : Hyps C [] Γ} {f : Name}
    {args : Args C Γ ps} {body : Prog C ([] ++ ps) Γf} {ω : Prog C Γ Γ₂} {κ : Frames C Γ₂ Γ₀}
    {φ : Fml C Γ₀} (view : Prog.withinW .view body = true) (quiet : body.asserts = false)
    (values : Ctx.memFree ps = true)
    (rest : Fml.Valid (H.wrap (.grow (.modal .box ω κ φ)))) :
    Fml.Valid (H.wrap (.modal .box (.cons (.call f args .none body) ω) κ φ)) := fun σ =>
  H.wrap_mono (fun _ h => holds_viewCall view quiet values h) σ (rest σ)

end Rule

open Lean Elab Tactic Meta

/-- The context in front of the goal `⊨ᶠ φ`, and the formula under it. -/
def peelGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr) := do
  let some (C, φ) ← Symex.validGoal? g | throwError "expected a goal `⊨ᶠ φ`"
  let nil := ctxE []
  let (H, Γ, χ) ← match φ.getAppFnArgs with
    | (``Hyps.wrap, #[_, _, Γ, H, ψ]) => Contract.peel C H Γ ψ
    | _ => Contract.peel C (mkApp2 (mkConst ``Hyps.nil) C nil) nil φ
  return (C, H, Γ, χ)

/-- Split the goal where a condition splits the path, not in the postcondition. -/
partial def splitPaths (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let (C, H, Γ, χ) ← peelGoal g
  let_expr Fml.and _ _ a b := χ | return [g]
  let isPath := (χ.find? fun e => e.isAppOf ``Fml.upd || e.isAppOf ``Fml.bind).isSome ||
    a.isAppOfArity ``Fml.imp 4 && a.appArg!.isAppOf ``Fml.tt ||
    b.isAppOfArity ``Fml.imp 4 && b.appArg!.isAppOf ``Fml.tt
  unless isPath do return [g]
  let side (x : Expr) := mkFreshExprSyntheticOpaqueMVar
    (mkApp2 (mkConst ``Fml.Valid) C (mkAppN (mkConst ``Hyps.wrap) #[C, ctxE [], Γ, H, x]))
  let (p, q) := (← side a, ← side b)
  g.assign (mkAppN (mkConst ``valid_wrap_and) #[C, Γ, H, a, b, p, q])
  return (← splitPaths p.mvarId!) ++ (← splitPaths q.mvarId!)

/-- `CloseJ.peel`: the updates in front evaluated one at a time. -/
elab "step_updates" : tactic => do
  let some (g, _, _) ← CloseJ.peel (← getMainGoal) {} #[] 0 | setGoals []; return
  setGoals [g]

/-- Drop hypotheses no value is read from, and read the grown state (`Fml.grow`)
as the state before it. -/
elab "read_through_grow" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if ((← instantiateMVars d.type).find? fun e => [``Fml, ``CloseS.Landed, ``State.GrowOf,
        ``Storage.len, ``Storage.checkIndex, ``Storage.write].any e.isConstOf).isSome then
      g ← g.tryClear d.fvarId
  replaceMainGoal [g]
  let reads ← g.withContext do (← getLCtx).foldlM (init := #[]) fun hs d => do
    let some (_, l, r) := (← instantiateMVars d.type).eq? | return hs
    let field := [``State.storage, ``State.net, ``State.tx, ``State.locV].any l.isAppOf
    return if field && l.appArg!.isFVar && !r.containsFVar l.appArg!.fvarId! then
      hs.push d.fvarId else hs
  for h in reads do
    let h ← withMainContext do Term.exprToSyntax (mkFVar h)
    evalTactic (← `(tactic| simp only [$h:term] at *))

/-- `simp only [close_rw_s, close_rw_s_last]` everywhere, with the storage frames
the evaluation left as hypotheses (`∀ q, … → st'.find q = st.find q`).
`sol_close_reads_all` uses every hypothesis (`simp_all`) and exceeds the
heartbeats where three writes and two payments follow each other. -/
elab "read_frames" : tactic => withMainContext do
  let mut frames : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
  let mut others := #[]
  for d in ← getLCtx do
    unless ← isProp d.type do continue
    let t ← instantiateMVars d.type
    let h ← Term.exprToSyntax d.toExpr
    if (t.getForallBody.eq?.any fun (_, l, _) => l.isAppOf ``Storage.find) then
      frames := frames.push (← `(Lean.Parser.Tactic.simpLemma| $h:term))
    else unless t.isConstOf ``True do others := others.push h
  evalTactic (← `(tactic| simp (config := { maxSteps := 400000 }) only
    [close_rw_s, close_rw_s_last, $frames,*] at $[$others]* ⊢))

/-- `net` is read at equal words, not only at the same one: the caller is the
sender. -/
theorem lookup_congr {n : List (PrimTy.uint.Denote × Int)} (i j : PrimTy.uint.Denote)
    (h : i.val = j.val) : Semantics.lookupBy i n = Semantics.lookupBy j n := by
  rw [show i = j from Subtype.ext h]

/-- Introduce the parameters and the precondition, read as Lean facts. -/
elab "open_pre" : tactic => do
  repeat
    let φ ← whnfR (← instantiateMVars (← getMainTarget)).appArg!
    if φ.isAppOf ``Fml.all then evalTactic (← `(tactic| intro _))
    else
      if φ.isAppOf ``Fml.imp then
        evalTactic (← `(tactic| (intro pre; simp only [close_rw_s] at pre)))
      break

/-- One path as arithmetic goals, one for each clause. -/
macro "open_path" : tactic => `(tactic|
  (sol_close_unwrap
   intro σ
   open_pre
   step_updates
   try (refine (CloseS.holds_grow _ _).2 ?_
        intro τ _ _ _ _ _ _
        step_updates)
   all_goals sol_close_eval
   all_goals intros
   all_goals read_through_grow
   all_goals try simp only [LocsV.push] at *
   all_goals try read_frames
   all_goals repeat' first | intro _ | apply And.intro))

/-- `path_theorem n : φ` proves `⊨ᶠ φ` for the obligation `φ` of a function:
its paths are the theorems `n.path1`, …; each path, and each clause left on
it, has the standard heartbeats.  `path_theorem n k : φ` is for a
function that calls `_requireVoucher` after `k` steps and two guards. -/
elab doc:(docComment)? "path_theorem " n:ident k:(num)? " : " φ:term : command =>
    Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ n.getId
  let e ← withCurrHeartbeats do instantiateMVars (← Term.elabTermAndSynthesize φ none)
  let C := (← inferType e).getAppArgs[0]!
  let valid (e : Expr) := mkApp2 (mkConst ``Fml.Valid) C e
  let mut root ← mkFreshExprSyntheticOpaqueMVar (valid e)
  let mut start := root.mvarId!
  if let some k := k then
    -- the callee's body, by a constant
    let e' := (← unfoldDefinition? e).getD e
    let some call := e'.find? fun e => e.isAppOf ``Stmt.call && !e.hasLooseBVars &&
      e.getAppArgs.contains (toExpr "_requireVoucher") | throwError "no call of _requireVoucher"
    let body := call.getAppArgs.back!
    let bodyC := mkConst (name ++ `body)
    withCurrHeartbeats do addAndCompile <| .defnDecl {
      name := name ++ `body, levelParams := [], type := ← inferType body
      value := body, hints := .abbrev, safety := .safe }
    let fold (e : Expr) := e.replace fun x => if x == body then some bodyC else none
    let b ← Term.exprToSyntax bodyC
    root ← mkFreshExprSyntheticOpaqueMVar (valid (fold e'))
    -- to the call, past the two guards' reverts, past the call
    let [g'] ← withCurrHeartbeats <| Tactic.run root.mvarId! do
        let g₁ ← Symex.applyValid "path_theorem" (← getMainGoal)
          (mkApp2 (mkConst ``symexS_valid) C (mkRawNatLit k.getNat))
        replaceMainGoal [← g₁.replaceTargetDefEq (fold (← g₁.getType))]
        for _ in [0:2] do
          let H ← Term.exprToSyntax (← peelGoal (← getMainGoal)).2.1
          evalTactic (← `(tactic| refine valid_wrap_and (H := $H) (by sol_close) ?_))
        let H ← Term.exprToSyntax (← peelGoal (← getMainGoal)).2.1
        evalTactic (← `(tactic| refine viewCall_valid (H := $H) (body := $b) (by decide +kernel)
          (by decide +kernel) rfl ?_)) | throwError "path_theorem: the call"
    start := g'
  let paths ← withCurrHeartbeats do
    let gs ← Tactic.run start (evalTactic (← `(tactic| (sol_symex; sol_merge))))
    return (← gs.mapM fun g => splitPaths g).flatten
  for g in paths, i in [1:paths.length + 1] do
    let ty ← instantiateMVars (← g.getType)
    let pf ← mkFreshExprSyntheticOpaqueMVar ty
    for c in ← withCurrHeartbeats <| Tactic.run pf.mvarId! <| evalTactic (← `(tactic| open_path)) do
      let [] ← withCurrHeartbeats <| Tactic.run c <| evalTactic (← `(tactic| first | omega | grind [lookup_congr]))
        | throwError "path_theorem: path {i} is open"
    let path := name ++ .mkSimple s!"path{i}"
    withCurrHeartbeats do addDecl <| .thmDecl {
      name := path, levelParams := [], type := ty, value := ← instantiateMVars pf }
    g.assign (mkConst path)
  withCurrHeartbeats do addDecl <| .thmDecl {
    name, levelParams := [], type := valid e, value := ← instantiateMVars root }
  if let some doc := doc then addDocStringCore name (← getDocStringText doc)

end Solidity.Stress.PaymentChannel

import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Correctness.Elab.StmtClosureCongruence
import Solidity.Correctness.Elab.KnotEdges
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
/-! Statement cut transport from actual reached callbacks, without stability or concrete ranks.
The general H7210 theorem is intermediate: trace existence for preparation and final
execution remains the separate statement-trace-existence obligation. -/
namespace Solidity.ElabAgree.StmtConditional
open Semantics ElabV2
variable (C : Contract) [FreshNames]
theorem statementFinal_eq (k : Knot Call (Call.Res C)) (s : RawStmt) :
    (callBodyRec C k).elabStmt1 s = elabStmt1With C (callBodyRec C k) s := by
  dsimp only [callBodyRec, elabRecWithCallbacks, elabRecWithProducers]
  conv => lhs; rw [elabStmt1ClosedWith_eq]
/-- The production preparation field uses the same hoisting body as the callback record. -/
theorem statementPrepare_eq (k : Knot Call (Call.Res C)) (s : RawStmt) :
    (callBodyRec C k).hoistStmt s = hoistStmtWith C (callBodyRec C k) s := by
  dsimp only [callBodyRec, elabRecWithProducers, elabRecWithCallbacks]
  unfold hoistStmtWith
  rfl
/-- Final non-call assignments execute independently of every callback record field. -/
theorem nonCall_assign_independent (rc rc' : ElabRec C) (lhs rhs : RawExpr)
    (notCall : (rhs matches .call ..) = false) :
    elabStmt1With C rc (.assign lhs rhs) = elabStmt1With C rc' (.assign lhs rhs) := by
  cases rhs <;> simp only [Bool.true_eq_false] at notCall
  all_goals rfl
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
namespace TraceLets
open Lean Meta Elab Tactic
private def traceParts? (t : Expr) : Option (Array Expr) := do
  guard (t.isAppOfArity ``Exists 2)
  let p := t.getAppArgs[1]!
  guard p.isLambda
  let b := p.bindingBody!
  guard (b.isAppOfArity ``DecodeTrace 8)
  return b.getAppArgs
private def inferTraceGoal (C k F sc st memo : Expr) : MetaM Expr := do
  withLocalDeclD `sites (mkApp (mkConst ``List [.zero]) (mkConst ``DecodeSite)) fun sites => do
    let body ← mkAppM ``DecodeTrace #[C, k, F, sc, st, memo, sites]
    mkAppM ``Exists #[← mkLambdaFVars #[sites] body]
private def traceGoal (C k β F sc st memo : Expr) : Expr :=
  let sitesTy := mkApp (mkConst ``List [.zero]) (mkConst ``DecodeSite)
  let body := mkAppN (mkConst ``DecodeTrace) #[C, k, β, F, sc, st, memo, .bvar 0]
  mkApp2 (mkConst ``Exists [.succ .zero]) sitesTy (.lam `sites sitesTy body .default)
/-- Constant stages are recognized syntactically, avoiding speculative normalization. -/
elab "trace_constant" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    if body.hasLooseBVars then throwError "producer depends on knot"
    evalTactic (← `(tactic| exact ⟨[], .constant _ _ _ _⟩))
/-- Try callback facts only at a record projection, never at an entire suffix. -/
elab "trace_field " hs:ident+ : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    let head := body.consumeMData.getAppFn
    unless head.isProj || head.isConst && head.constName!.toString.startsWith "Solidity.ElabRec." do
      throwError "not a record callback"
    for h in hs do
      let saved ← saveState
      try evalTactic (← `(tactic| exact $h _ _ _ _)); return
      catch _ => saved.restore
    throwError "no callback trace"
/-- Invoke compositional rules only at their visible production constructor. -/
elab "trace_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some a := traceParts? (← g.getType) | throwError "not a trace goal"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
    let head := body.consumeMData.getAppFn
    if head.isConstOf ``Bind.bind then evalTactic (← `(tactic| apply DecodeTrace.bind_exists))
    else if head.isConstOf ``ite then evalTactic (← `(tactic| apply decodeIf_trace))
    else throwError "not a bind or guard"
/-- Retain knot-dependent continuations instead of duplicating them at each guard. -/
elab "trace_let" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let F := a[3]!.consumeMData
  let .lam kn kt body bi := F | throwError "producer is not a lambda"
  let .letE n ty value rest _ := body.consumeMData | throwError "no outer producer let"
  let value := value.consumeMData
  let rebuild (b : Expr) := Expr.lam kn kt b bi
  if !value.hasLooseBVars then
    let (x, g') ← (← g.define n ty value).intro1
    let target ← g'.withContext do
      pure <| traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 (mkFVar x))) a[4]! a[5]! a[6]!
    return [← g'.replaceTargetDefEq target]
  if !value.isLambda || ty.hasLooseBVars then
    let target := traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 value)) a[4]! a[5]! a[6]!
    return [← g.replaceTargetDefEq target]
  let lifted := rebuild value
  let (jp, g') ← (← g.define n (← mkArrow kt ty) lifted).intro1
  g'.withContext do
    let side ← forallBoundedTelescope ty (some value.getNumHeadLambdas) fun args _ => do
      withLocalDeclD `state (← inferType a[5]!) fun state => do
        withLocalDeclD `store (← inferType a[6]!) fun store => do
          let producer ← withLocalDeclD kn kt fun K =>
            mkLambdaFVars #[K] (mkAppN (mkApp (mkFVar jp) K) args)
          mkForallFVars (args ++ #[state, store])
            (← inferTraceGoal a[0]! a[1]! producer a[4]! state store)
    let proof ← mkFreshExprSyntheticOpaqueMVar side
    let (_, main) ← (← g'.assert `traceContinuation side proof).intro1
    let target ← main.withContext do
      pure <| traceGoal a[0]! a[1]! a[2]! (rebuild (rest.instantiate1 (mkApp (mkFVar jp) (.bvar 0))))
        a[4]! a[5]! a[6]!
    let main ← main.replaceTargetDefEq target
    let (_, sideGoal) ← proof.mvarId!.intros
    return [sideGoal, main]
/-- Apply the trace fact for the shared continuation heading this producer. -/
elab "trace_local" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let .lam kn kt body bi := a[3]!.consumeMData | throwError "not a producer lambda"
  let head := body.consumeMData.getAppFn
  unless head.isFVar do throwError "not a local continuation"
  for d in ← getLCtx do
    if let some b := traceParts? d.type.getForallBody then
      if let .lam _ _ inner _ := b[3]!.consumeMData then
        if inner.consumeMData.getAppFn == head then
          return ← g.apply d.toExpr
  let some value ← head.fvarId!.getValue? | throwError "no continuation trace"
  let F' := Expr.lam kn kt (value.beta body.getAppArgs) bi
  return [← g.replaceTargetDefEq (traceGoal a[0]! a[1]! a[2]! F' a[4]! a[5]! a[6]!)]
/-- Split stored production discriminants while retaining their defining equation. -/
elab "trace_cases" : tactic => liftMetaTactic fun g => g.withContext do
  let some a := traceParts? (← g.getType) | throwError "not a trace goal"
  let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer lambda"
  let some app ← matchMatcherApp? body.consumeMData | throwError "not a match"
  for d in app.discrs do
    if d.isFVar then
      let saved ← saveState
      try
        let g ← if let some value ← d.fvarId!.getValue? then do
          let g' ← g.assert `traceDiscriminant (← mkEq d value) (← mkEqRefl d)
          pure (← g'.intro1).2
        else pure g
        return (← g.cases d.fvarId!).toList.map (·.mvarId)
      catch _ => saved.restore
  throwError "no stored discriminant"
end TraceLets

end Solidity.ElabAgree.StmtConditional

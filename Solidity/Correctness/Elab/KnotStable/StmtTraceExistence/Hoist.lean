import Solidity.Correctness.Elab.KnotStable.StmtConditional

/-! Production witnesses for the preparation half of statement elaboration. -/
namespace Solidity.ElabAgree.StmtTraceExistence
open Semantics ElabV2 StmtConditional StmtConditional.TraceLets
variable (C : Contract) [FreshNames]

open Lean Meta Elab Tactic in
/-- Strip elaborator metadata before using the imported syntax-directed trace tactics. -/
elab "hoist_trace_unmark" : tactic => liftMetaTactic fun g => do
  let t ← g.getType
  unless t.isMData do throwError "no outer metadata"
  return [← g.replaceTargetDefEq t.consumeMData]

open Lean Meta Elab Tactic in
/-- Apply concrete helper facts only at a visible helper or record field. -/
elab "hoist_trace_helper " hs:ident+ : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t := (← g.getType).consumeMData
    unless t.isAppOfArity ``Exists 2 do throwError "not an existential"
    let p := t.getAppArgs[1]!.consumeMData
    unless p.isLambda do throwError "not a trace predicate"
    let a := p.bindingBody!.consumeMData.getAppArgs
    unless a.size == 8 do throwError "not a trace"
    let .lam _ _ body _ := a[3]!.consumeMData | throwError "not a producer"
    let head := body.consumeMData.getAppFn
    unless head.isProj || head.isConst &&
      (head.constName!.toString.startsWith "Solidity.ElabRec." ||
        [``hoistTopWith, ``hoistAssignWith, ``hoistArgsWith, ``hoistCallArgsWith,
         ``hoistBinopWith, ``elabStmtsPWith, ``eagerArgsWith, ``StateT.run].contains head.constName!) do
      throwError "not a helper application"
    for h in hs do
      let saved ← saveState
      try evalTactic (← `(tactic| solve | apply $h <;> trivial)); return
      catch _ => saved.restore
    throwError "no matching concrete trace"

/-- Top-level arithmetic preserves the production folding and capture boundaries. -/
theorem hoistTop_trace (k : DecodeKnot C) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistTopWith C (callBodyRec C K).hoist e) sc st memo sites := by
  have hh := decodeActualHoist_trace C k
  have hb (op a b scope state store) := decodeHoistBinop_trace C k
    (fun K => (callBodyRec C K).hoist) op a b scope state store
    (fun state store => hh a scope state store)
    (fun state store => hh b scope state store)
  unfold hoistTopWith
  repeat' first
    | hoist_trace_unmark
    | trace_let
    | trace_local
    | trace_constant
    | trace_field hh
    | hoist_trace_helper hb
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace_cases

/-- Assignment preparation traces the RHS before the transformed destination. -/
theorem hoistAssign_trace (k : DecodeKnot C) (l r : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistAssignWith C (callBodyRec C K).hoist l r) sc st memo sites := by
  have hh := decodeActualHoist_trace C k
  have ht := hoistTop_trace C k
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  repeat' first
    | hoist_trace_unmark
    | trace_let
    | trace_local
    | trace_constant
    | trace_field hh
    | hoist_trace_helper ht
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace_cases

/-- Argument preparation includes delayed memory copies after the input traversal. -/
theorem hoistCallArgs_trace (k : DecodeKnot C) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => hoistCallArgsWith C (callBodyRec C K).hoist
        (fun s => K (.stmt s)) f args) sc st memo sites := by
  have hh := decodeActualHoist_trace C k
  have ha (args scope state store) := decodeHoistArgs_trace C k
    (fun K => (callBodyRec C K).hoist) args scope state store
    (fun e _ state store => hh e scope state store)
  have hs (ss scope state store) := decodeStmts_trace C k scope ss state store
  unfold hoistCallArgsWith
  repeat' first
    | hoist_trace_unmark
    | exact PUnit.unit
    | trace_let
    | trace_constant
    | trace_local
    | trace_field hh
    | hoist_trace_helper ha hs
    | (apply decodeForIn_trace; intro x hx acc state store)
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace_cases

private abbrev captureWalk (K : DecodeKnot C) (e : RawExpr) :
    StateT (SProg C) ElabM RawExpr := do
  let (Q, e) ← (callBodyRec C K).hoist e
  modify (· ++ Q)
  pure e

private theorem captureWalk_trace (k : DecodeKnot C) (e : RawExpr)
    (P : SProg C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => (captureWalk C K e).run P) sc st memo sites := by
  simp only [captureWalk, StateT.run_bind, liftM,
    StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
  apply DecodeTrace.bind_exists (decodeActualHoist_trace C k e sc st memo)
  rintro ⟨Q, e'⟩ next nextMemo _
  exact ⟨[], .constant _ _ _ _⟩

private theorem captureList_trace (k : DecodeKnot C) (es : List RawExpr)
    (P : SProg C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => (es.mapM (captureWalk C K)).run P) sc st memo sites := by
  induction es generalizing P st memo with
  | nil => exact ⟨[], .constant _ _ _ _⟩
  | cons e es ih =>
      simp only [List.mapM_cons, StateT.run_bind]
      apply DecodeTrace.bind_exists (captureWalk_trace C k e P sc st memo)
      rintro ⟨e', P'⟩ next nextMemo _
      apply DecodeTrace.bind_exists (ih P' next nextMemo)
      rintro ⟨es', P''⟩ last lastMemo _
      exact ⟨[], .constant _ _ _ _⟩

private def TraversalArm : RawStmt → Prop
  | .decl .. | .declStorage .. | .declMemory .. | .declStoragePush ..
  | .declPush .. | .incDec .. | .ite .. | .require .. | .requireMsg ..
  | .assert .. | .tryCall .. => True
  | _ => False

private theorem traversal_trace (k : DecodeKnot C) (s : RawStmt) (arm : TraversalArm s)
    (P : SProg C) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => (s.mapExprsM (captureWalk C K)).run P) sc st memo sites := by
  cases s <;> try contradiction
  all_goals try cases ‹Option RawExpr›
  all_goals simp only [RawStmt.mapExprsM, Option.mapM, ← bind_pure_comp, StateT.run_bind]
  all_goals repeat' first
    | hoist_trace_unmark
    | trace_let
    | trace_local
    | trace_constant
    | exact captureWalk_trace C k _ _ _ _ _
    | exact captureList_trace C k _ _ _ _ _
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split

/-- The actual production preparation field has a trace at every full input.
This is the hoistStmt premise of `knotF_stmt_cut_intermediate`, with no new premise. -/
theorem hoistStmt_trace (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ sites, DecodeTrace C k
      (fun K => (callBodyRec C K).hoistStmt s) sc st memo sites := by
  have hh := decodeActualHoist_trace C k
  have ht := hoistTop_trace C k
  have ha := hoistAssign_trace C k
  have hc := hoistCallArgs_trace C k
  have hb (args scope state store) := decodeHoistArgs_trace C k
    (fun K => (callBodyRec C K).hoist) args scope state store
    (fun e _ state store => hh e scope state store)
  have hs (ss scope state store) := decodeStmts_trace C k scope ss state store
  have he (args discard expected scope state store) := decodeEagerArgs_trace C k
    (fun K => (callBodyRec C K).hoist) args discard expected scope state store
    (fun e _ state store => hh e scope state store)
  simp only [statementPrepare_eq]
  unfold hoistStmtWith
  repeat' first
    | hoist_trace_unmark
    | exact PUnit.unit
    | trace_let
    | trace_constant
    | trace_local
    | trace_field hh ht hb hs
    | hoist_trace_helper ha hc he
    | hoist_trace_helper traversal_trace
    | trace_step
    | (intro v)
    | (dsimp -zeta only)
    | split
    | trace_cases

end Solidity.ElabAgree.StmtTraceExistence

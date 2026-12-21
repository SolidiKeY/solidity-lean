import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.Examples.ElabTotal.HoistWriteCongruence

open Solidity ElabAgree
variable [FreshNames]

/-- The assignment producer accepts precisely singleton assignments, including
those whose RHS was replaced by the production capture. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (l r : RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun body =>
      match body with
      | [.assign _ _] => rc.elabStmtsP body
      | _ => throw "unexpected assignment body"
    Agree sc (hoistWith C rc (.assign l r))
      (hoistWith C {rc with elabStmtsP := guarded} (.assign l r)) := by
  apply hoistWith_assign_agree C
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

/-- The compound producer accepts precisely singleton compound assignments. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (op : BinOp) (l r : RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun body =>
      match body with
      | [.opAssign _ _ _] => rc.elabStmtsP body
      | _ => throw "unexpected compound body"
    Agree sc (hoistWith C rc (.opAssign op l r))
      (hoistWith C {rc with elabStmtsP := guarded} (.opAssign op l r)) := by
  apply hoistWith_opAssign_agree C
  intro _
  exact agree_refl _ _

/-- Effectful compound targets refuse before either statement producer runs. -/
example (C : Contract) (rc rd : ElabRec C) (sc : ElabScope)
    (op : BinOp) (l r : RawExpr) (heffect : l.hasIncDec = true) :
    Agree sc (hoistWith C rc (.opAssign op l r))
      (hoistWith C rd (.opAssign op l r)) := by
  apply hoistWith_opAssign_agree C
  intro h
  simp only [heffect, Bool.true_eq_false] at h

/-- `xs[i++] = 7;` exercises the optional RHS capture before target hoisting.
The bound applies to the actual production helper at every successful run. -/
example (C : Contract) (H : RawExpr → ElabM (SProg C × RawExpr))
    (primitive : ∀ e, ElabControlProof.Obs (H e)
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height e))
    (top : ElabControlProof.Obs (hoistTopWith C H (.num 7))
      (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height (.num 7))) :
    ElabControlProof.Obs
      (hoistAssignWith C H (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7))
      (fun out => ElabV2.stmtHeight out.2 ≤
        ElabV2.stmtHeight (.assign (.index (.name "xs")
          (.incDec .postInc (.name "i"))) (.num 7))) :=
  ElabCallHeight.hoistAssignWith_output_height C H _ _ primitive top

/-- The effectful-target case has a successful production run, even with an
opaque reader and memo. The primitive callback leaves expressions in place. -/
example (sc : ElabScope) (m : CallMemo) :
    (((hoistAssignWith ({vars := []} : Contract) (fun e => pure ([], e))
      (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7)).run sc).run
      ([], 0)).run m = .ok ((([], .assign
        (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7)), ([], 0)), m) := by
  have literal (Γ : NCtx) : synth ({vars := []} : Contract) Γ (.num 7) =
      .ok (.val .uint (.simple (.lit 7 (by decide)))) := by
    rw [synth]
    rfl
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp [literal, RawExpr.hasIncDec, RawExpr.any, captureExpr, RawExpr.isLit]
  rfl

/-- `xs[i++] = missing.value;` refuses in the optional capture with the
production synthesis error. A field forces synthesis for every fresh-name spelling. -/
example (sc : ElabScope) (m : CallMemo) (n : Nat) :
    (((hoistAssignWith ({vars := []} : Contract) (fun e => pure ([], e))
      (.index (.name "xs") (.incDec .postInc (.name "i")))
      (.field (.name "missing") "value")).run sc).run ([], n)).run m =
        .error "unknown name missing" := by
  have unknown : synth ({vars := []} : Contract) [] (.name "missing") =
      .error "unknown name missing" := by
    rw [synth]
    rfl
  have missing : synth ({vars := []} : Contract) []
      (.field (.name "missing") "value") = .error "unknown name missing" := by
    rw [synth, unknown]
    rfl
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [StateT.run, ReaderT.run, bind, ReaderT.bind, StateT.bind, Except.bind,
      Bool.false_eq_true, ↓reduceIte, pure, nctx, get, getThe, MonadStateOf.get, liftM, monadLift,
      MonadLift.monadLift, ECtx.toNCtx, RawExpr.hasIncDec, RawExpr.any, Bool.or_self, Bool.or_false,
      Bool.or_true, captureExpr, RawExpr.isLit, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, Prod.exists, synthM, Option.orElse_eq_or,
      List.forIn_cons, List.forIn_nil, List.append_assoc, ReaderT.pure, StateT.pure, Except.pure,
      StateT.get, List.map_nil, missing, reduceCtorEq, imp_self, implies_true, or_self, ElabM.lift,
      StateT.lift]

/-- `xs[i++] = 7;` propagates a target callback refusal after the RHS and
literal capture succeed, for every reader, memo, and initial fresh counter. -/
example (sc : ElabScope) (m : CallMemo) (n : Nat) :
    (((hoistAssignWith ({vars := []} : Contract)
      (fun e => match e with
        | .num k => pure ([], .num k)
        | _ => throw "target hoist refused")
      (.index (.name "xs") (.incDec .postInc (.name "i"))) (.num 7)).run sc).run
      ([], n)).run m = .error "target hoist refused" := by
  have literal (Γ : NCtx) : synth ({vars := []} : Contract) Γ (.num 7) =
      .ok (.val .uint (.simple (.lit 7 (by decide)))) := by
    rw [synth]
    rfl
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [Bool.false_eq_true, ↓reduceIte, RawExpr.hasIncDec, RawExpr.any, Bool.or_self,
      Bool.or_false, Bool.or_true, captureExpr, RawExpr.isLit, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, Prod.exists, bind_pure_comp,
      Option.orElse_eq_or, map_pure, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind,
      List.append_assoc, or_self, List.cons_append, List.nil_append, literal, Except.ok.injEq,
      reduceCtorEq, imp_self, implies_true, or_false, map_bind, Functor.map_map, ReaderT.run_bind,
      ReaderT.run_map, StateT.run_bind, StateT.run_map]
  rfl

end Solidity.Examples.ElabTotal.HoistWriteCongruence

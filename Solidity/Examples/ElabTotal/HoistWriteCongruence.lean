import Solidity.Correctness.Elab.HoistWriteCongruence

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

end Solidity.Examples.ElabTotal.HoistWriteCongruence

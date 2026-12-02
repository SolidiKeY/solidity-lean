import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Syntax.Elab.Stmt

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Assignment agreement follows the RHS hoist, the storage-alias-dependent
capture, and the singleton write using the value actually produced by capture. -/
theorem hoistWith_assign_agree (rc rd : ElabRec C) (sc : ElabScope) (l r : RawExpr)
    (hr : Agree sc (rc.hoist r) (rd.hoist r))
    (hwrite : ∀ rhs ec captured,
      Out sc (rc.hoist r) rhs → Out sc ctx ec →
      Out sc (if storageMappingAlias? C ec l then forceArg C rhs.2
        else captureExpr C rhs.2) captured →
      Agree sc (rc.elabStmtsP [.assign l captured.2])
        (rd.elabStmtsP [.assign l captured.2])) :
    Agree sc (hoistWith C rc (.assign l r)) (hoistWith C rd (.assign l r)) := by
  have hlift : (liftM (RawExpr.assign l r).foldConst : ElabM RawExpr) =
      pure (.assign l r) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals first
    | exact hr
    | (apply hwrite _ _ _ (by assumption) (by assumption)
       split <;> first | assumption | contradiction)

/-- Compound assignment preserves the effectful-target refusal; otherwise its
only callback receives the original compound statement and its result is the target. -/
theorem hoistWith_opAssign_agree (rc rd : ElabRec C) (sc : ElabScope)
    (op : BinOp) (l r : RawExpr)
    (hwrite : l.hasIncDec = false →
      Agree sc (rc.elabStmtsP [.opAssign op l r]) (rd.elabStmtsP [.opAssign op l r])) :
    Agree sc (hoistWith C rc (.opAssign op l r)) (hoistWith C rd (.opAssign op l r)) := by
  have hlift : (liftM (RawExpr.opAssign op l r).foldConst : ElabM RawExpr) =
      pure (.opAssign op l r) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals apply hwrite; simpa only [Bool.not_eq_true] using (by assumption : ¬ l.hasIncDec = true)

end Solidity.ElabAgree

namespace Solidity.ElabCallHeight
open Semantics ElabControlProof
variable (C : Contract) [FreshNames]

/-- Successful assignment hoisting preserves statement height, including the
storage-to-memory copy and effectful-target capture before target hoisting. -/
theorem hoistAssignWith_output_height
    (H : RawExpr → ElabM (SProg C × RawExpr)) (l r : RawExpr)
    (primitive : ∀ e, Obs (H e) (fun out => height out.2 ≤ height e))
    (top : Obs (hoistTopWith C H r) (fun out => height out.2 ≤ height r)) :
    Obs (hoistAssignWith C H l r)
      (fun out => ElabV2.stmtHeight out.2 ≤ ElabV2.stmtHeight (.assign l r)) := by
  unfold hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [pure_bind]
  with_reducible apply obs_bind (P := fun out : SProg C × RawExpr × RawExpr =>
    height out.2.1 ≤ height l ∧ height out.2.2 ≤ height r)
  · split
    all_goals simp only [Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | (with_reducible apply obs_bind top; rintro ⟨P, r'⟩ hr)
      | (with_reducible apply obs_bind (primitive r); rintro ⟨P, r'⟩ hr)
    all_goals repeat' first
      | (with_reducible apply obs_bind (captureExpr_height_bound C _); rintro ⟨Pc, r''⟩ hcap)
      | (with_reducible apply obs_bind (primitive _); rintro ⟨Q, l'⟩ hl)
      | (with_reducible apply obs_pure
         constructor
         · exact hl
         · have := height_pos r
           simp only [height] at *
           omega)
      | (with_reducible apply obs_throw)
      | (with_reducible apply obs_bind (P := fun _ => False) obs_throw
         intro _ impossible
         cases impossible)
      | split
      | (with_reducible apply obs_any; intro value)
  · rintro ⟨P, l', r'⟩ ⟨hl, hr⟩
    with_reducible apply obs_pure
    change height l' ≤ height l at hl
    change height r' ≤ height r at hr
    simp only [ElabV2.stmtHeight, RawStmt.exprs, heights]
    omega

end Solidity.ElabCallHeight

/-- info: 'Solidity.ElabCallHeight.hoistAssignWith_output_height' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.ElabCallHeight.hoistAssignWith_output_height

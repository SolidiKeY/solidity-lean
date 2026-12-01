import Solidity.Correctness.Elab.HoistCongruence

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

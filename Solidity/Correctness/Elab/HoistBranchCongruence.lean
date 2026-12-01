import Solidity.Correctness.Elab.HoistCongruence

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Short-circuit hoisting asks for its left operand and the exact generated
body after the left operand and fresh name have been produced. -/
theorem hoistWith_shortCircuit_agree (rc rd : ElabRec C) (sc : ElabScope)
    (op : BinOp) (a b : RawExpr) (hshort : op.shortCircuits = true)
    (ha : Agree sc (rc.hoist a) (rd.hoist a))
    (hbody : ∀ captured fresh,
      Out sc (rc.hoist a) captured → Out sc (freshCapture "se") fresh →
      let x := toString fresh
      let test := if op == .and then RawExpr.name x else .unop .not (.name x)
      let body := [RawStmt.decl (.named "bool") x (some captured.2),
        .ite test [.assign (.name x) b] []]
      Agree sc (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    Agree sc (hoistWith C rc (.binop op a b)) (hoistWith C rd (.binop op a b)) := by
  have ops : op = .and ∨ op = .or := by cases op <;> simp_all [BinOp.shortCircuits]
  have npow : (op == .pow) = false := by rcases ops with rfl | rfl <;> rfl
  have fold : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
    rcases ops with rfl | rfl <;> simp only [RawExpr.foldConst, RawExpr.constRat?] <;>
      cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop op a b).foldConst : ElabM RawExpr) =
      pure (.binop op a b) := by
    rw [fold]
    rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, npow, Bool.false_and, Bool.false_eq_true, if_false, hshort, if_true]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)
  all_goals first | exact ha | exact hbody _ _ (by assumption) (by assumption)

/-- The statement producers used by conditional hoisting. The effectful reference path
passes the destination declaration and conditional assignments in separate calls. -/
inductive ConditionalBody (c a b : RawExpr) : List RawStmt → Prop
  | string (x : String) : ConditionalBody c a b
      [.declMemory (.named "string") x none,
        .ite c [.assign (.name x) a] [.assign (.name x) b]]
  | memory (ws : List (String × Nat)) (R : RefTy) (x : String) :
      ConditionalBody c a b [.declMemory (rawTyW ws (.ref R) "") x none]
  | copy (x : String) :
      ConditionalBody c a b [.ite c [.assign (.name x) a] [.assign (.name x) b]]
  | value (p : PrimTy) (w : Nat) (x : String) : ConditionalBody c a b
      [.decl (.named (tyName p w)) x none,
        .ite c [.assign (.name x) a] [.assign (.name x) b]]

/-- Conditional hoisting agrees at the condition, the two branch probes and
the statement lists produced after successful condition hoisting. -/
theorem hoistWith_conditional_agree (rc rd : ElabRec C) (sc : ElabScope) (c a b : RawExpr)
    (hc : Agree sc (rc.hoist c) (rd.hoist c))
    (ha : Agree sc (rc.hoist a) (rd.hoist a))
    (hb : Agree sc (rc.hoist b) (rd.hoist b))
    (hbody : ∀ captured body, Out sc (rc.hoist c) captured →
      ConditionalBody captured.2 a b body → Agree sc (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    Agree sc (hoistWith C rc (.ternary c a b)) (hoistWith C rd (.ternary c a b)) := by
  have hlift : (liftM (RawExpr.ternary c a b).foldConst : ElabM RawExpr) =
      pure (.ternary c a b) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0, 1] (← IO.mkRef 0) goal)
  all_goals first
    | exact hc
    | exact ha
    | exact hb
    | exact hbody _ _ (by assumption) (.string _)
    | exact hbody _ _ (by assumption) (.memory _ _ _)
    | exact hbody _ _ (by assumption) (.copy _)
    | exact hbody _ _ (by assumption) (.value _ _ _)
    | (dsimp +zetaDelta only; split <;> first | exact ha | exact hb)

end Solidity.ElabAgree

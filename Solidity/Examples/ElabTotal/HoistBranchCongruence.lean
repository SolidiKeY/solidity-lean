import Solidity.Correctness.Elab.HoistBranchCongruence

/-! Guards on the statement-list producer exercise the generated callback sites. -/
namespace Solidity.Examples.ElabTotal.HoistBranchCongruence

open Solidity ElabAgree

open ElabCallHeight

/-- The right-hand call selects the generated-list arm; its height can tie the input. -/
example :
    let right := RawExpr.call "f" []
    let body := [RawStmt.decl (.named "bool") "flag" (some (.bool true)),
      .ite (.unop .not (.name "flag")) [.assign (.name "flag") right] []]
    right.hasCall = true ∧ ElabLoopMeasure.listCount body = 0 ∧
      ElabV2.listHeight body = height (.binop .or (.bool true) right) := by
  refine ⟨?_, shortCircuitBody_measure .or (.bool true) (.call "f" []) "flag"⟩
  simp [RawExpr.hasCall, RawExpr.any]

/-- The copy request retains both conditional branches and drops the outer expression level. -/
example :
    ElabV2.listHeight [.ite (.bool true)
      [.assign (.name "result") (.num 1)] [.assign (.name "result") (.num 2)]] <
      height (.ternary (.bool true) (.num 1) (.num 2)) := by
  exact ConditionalBody.height_lt (.copy "result") (Nat.le_refl _)

variable [FreshNames]

/-- Short-circuit hoisting passes only a boolean declaration and the guarded
assignment of the right operand to its statement producer. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (op : BinOp)
    (a b : RawExpr) (hshort : op.shortCircuits = true) :
    let guarded : List RawStmt → ElabM (SProg C) := fun body =>
      match body with
      | [.decl (.named "bool") _ (some _), .ite _ [.assign _ _] []] => rc.elabStmtsP body
      | _ => throw "unexpected short-circuit body"
    Agree sc (hoistWith C rc (.binop op a b))
      (hoistWith C {rc with elabStmtsP := guarded} (.binop op a b)) := by
  apply hoistWith_shortCircuit_agree C
  · exact hshort
  · exact agree_refl _ _
  · intros
    exact agree_refl _ _

/-- The guarded producer accepts the conditional's declaration and copy
together, or the separate lists of the effectful reference path. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (c a b : RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun body =>
      match body with
      | [.declMemory _ _ none]
      | [.ite _ [.assign _ _] [.assign _ _]]
      | [.declMemory _ _ none, .ite _ [.assign _ _] [.assign _ _]]
      | [.decl _ _ none, .ite _ [.assign _ _] [.assign _ _]] => rc.elabStmtsP body
      | _ => throw "unexpected conditional body"
    Agree sc (hoistWith C rc (.ternary c a b))
      (hoistWith C {rc with elabStmtsP := guarded} (.ternary c a b)) := by
  apply hoistWith_conditional_agree C
  · exact agree_refl _ _
  · exact agree_refl _ _
  · exact agree_refl _ _
  · intro _ _ _ shape
    cases shape <;> exact agree_refl _ _

end Solidity.Examples.ElabTotal.HoistBranchCongruence

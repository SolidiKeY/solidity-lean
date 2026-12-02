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

end Solidity.Examples.ElabTotal.HoistWriteCongruence

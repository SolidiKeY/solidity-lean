import Solidity.Correctness.Elab.HoistPowerCongruence

/-! The guarded power arm supplies an actual loop to the statement producer. -/
namespace Solidity.Examples.ElabTotal.HoistPowerCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- Changing the statement-list producer to refuse lists with the wrong loop
count leaves both branches of power hoisting in agreement. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      if ElabLoopMeasure.listCount ss = 1 then rc.elabStmtsP ss
      else throw "unexpected power loop count"
    Agree sc (hoistWith C rc (.binop .pow a b))
      (hoistWith C {rc with elabStmtsP := guarded} (.binop .pow a b)) := by
  apply hoistWith_pow_agree
  · exact agree_refl _ _
  · exact agree_refl _ _
  · exact agree_refl _ _
  · intro _ _ _ ss _ _ operands shape
    simpa only [shape.loopCount, if_pos rfl] using (agree_refl sc (rc.elabStmtsP ss))

end Solidity.Examples.ElabTotal.HoistPowerCongruence

import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.PowerBody

/-! The guarded power arm supplies an actual loop to the statement producer. -/
namespace Solidity.Examples.ElabTotal.HoistPowerCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- Requiring one loop and height at most four at the statement-list producer
leaves both branches of power hoisting in agreement. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (a b : RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      if ElabLoopMeasure.listCount ss = 1 ∧ ElabV2.listHeight ss ≤ 4 then rc.elabStmtsP ss
      else throw "unexpected power body measure"
    Agree sc (hoistWith C rc (.binop .pow a b))
      (hoistWith C {rc with elabStmtsP := guarded} (.binop .pow a b)) := by
  apply hoistWith_pow_agree
  · exact agree_refl _ _
  · exact agree_refl _ _
  · exact agree_refl _ _
  · intro captured first last ss hout hpair operands shape
    have hguard : ElabLoopMeasure.listCount ss = 1 ∧ ElabV2.listHeight ss ≤ 4 :=
      ⟨shape.loopCount, powerBody_height_of_capture C rc sc a b captured first last ss hout hpair shape⟩
    simpa only [if_pos hguard] using (agree_refl sc (rc.elabStmtsP ss))

end Solidity.Examples.ElabTotal.HoistPowerCongruence

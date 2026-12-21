import Solidity.Correctness.Elab.AbiDecodeCongruence
import Solidity.Correctness.Elab.StmtCongruence
import Solidity.Syntax.Elab.Stmt

/-! Regression checks for direct statement closure and the generated try prefix. -/
namespace Solidity.Examples.ElabTotal.StmtClosureTry

open Solidity ElabAgree

variable [FreshNames]

/-- At a reason-bearing require, neither arm invokes the statement-list producer. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) (c m : RawExpr) :
    Agree sc
      (elabStmt1ClosedWith C {rc with elabStmtsP := fun _ => throw "list callback touched"}
        (.requireReason c m))
      (elabStmt1ClosedWith C rc (.requireReason c m)) := by
  apply elabStmt1ClosedWith_agree_of_sites
  · intro f g h
    exact h _ (.requireReason rfl)
  · intro t ht _
    cases ht <;> try contradiction
    cases ‹RawStmt.requireReason c m = RawStmt.requireReason _ _›
    apply elabStmt1With_agree_at
    · intro site hs
      cases hs <;> contradiction
    all_goals intros; exact agree_refl _ _

/-- The try prefix cannot trigger the producer's refusal of a leading reason-bearing revert.
The success body begins with a require, and the panic body is empty. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    let s := RawStmt.tryCall (.env .selfAddress) "f" [] [(.named "int8", "x")]
      [.require (.binop .lt (.name "x") (.num 7))] [] (some "panic") [] []
    let guarded : List RawStmt → ElabM (SProg C)
      | .revertReason _ :: _ => throw "unexpected decode prefix"
      | ss => rc.elabStmtsP ss
    Agree sc (elabStmt1With C {rc with elabStmtsP := guarded} s) (elabStmt1With C rc s) := by
  apply elabStmt1With_tryCall_agree_decodePrefix
  · intros; exact agree_refl _ _
  · intros; exact agree_refl _ _
  · intro pre hpre
    cases pre with
    | nil => exact agree_refl _ _
    | cons hd tl =>
      cases hpre hd (List.mem_cons_self ..) <;> exact agree_refl _ _
  · intro _; exact agree_refl _ _

/-- The signed check exercises the signed bounds, at the tight V2 height. -/
example (x : String) :
    ElabV2.stmtHeight (.require (inTyCond .int 8 (.name x))) = 4 := by
  have bound := tryDecodeCheck_height (TryDecodeCheck.range .int 8 x)
  have size : 4 ≤ ElabV2.stmtHeight (.require (inTyCond .int 8 (.name x))) := by
    exact Nat.le_refl 4
  exact Nat.le_antisymm bound size

end Solidity.Examples.ElabTotal.StmtClosureTry

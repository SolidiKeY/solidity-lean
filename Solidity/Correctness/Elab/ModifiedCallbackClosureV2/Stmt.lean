import Solidity.Correctness.Elab.ModifiedCallbackClosureV2.Hoist

/-! # The statement arm refines with its callbacks -/

namespace Solidity.ElabRefine

open Solidity Semantics ElabAgree

variable {C : Contract} [FreshNames] {b : String} {sc : ElabScope}

omit [FreshNames] in
theorem up_listMapM {α β : Type} (f g : α → ElabM β) (xs : List α)
    (h : ∀ a, Up b sc (f a) (g a)) : Up b sc (xs.mapM f) (xs.mapM g) := by
  induction xs with
  | nil => exact up_refl _ _ _
  | cons a as ih =>
    simp only [List.mapM_cons]
    exact up_bind (h a) fun _ _ => up_bind ih fun _ _ => up_refl _ _ _

omit [FreshNames] in
theorem up_optMapM {α β : Type} (f g : α → ElabM β) (x : Option α)
    (h : ∀ a, Up b sc (f a) (g a)) : Up b sc (x.mapM f) (x.mapM g) := by
  cases x with
  | none => exact up_refl _ _ _
  | some a =>
    simp only [Option.mapM, ← bind_pure_comp]
    exact up_bind (h a) fun _ _ => up_refl _ _ _

/-- Close the invocations an arm leaves with the record's fields. -/
local macro "stmt_fields" h:ident : tactic => `(tactic| all_goals first
  | up_field $h
  | (apply up_listMapM; intro a; up_field $h)
  | (apply up_optMapM; intro a; up_field $h)
  | exact ($h).uncheckedBranch _
  | exact ($h).checkedBranch _ _
  | exact eagerArgsWith_up ($h).hoist _ _ _
  | exact up_refl _ _ _)

/-- **The statement arm** refines with its callbacks. -/
theorem elabStmt1With_up {rc rd : ElabRec C} (h : RecUp C b sc rc rd) (s : RawStmt) :
    Up b sc (elabStmt1With C rc s) (elabStmt1With C rd s) := by
  cases s
  all_goals (unfold elabStmt1With; show Up b sc _ _; up_run)
  stmt_fields h

end Solidity.ElabRefine

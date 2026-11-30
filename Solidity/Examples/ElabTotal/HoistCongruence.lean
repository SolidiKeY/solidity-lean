import Solidity.Correctness.Elab.HoistCongruence

namespace Solidity.Examples.ElabTotal.HoistCongruence
open Solidity Semantics ElabAgree
variable (C : Contract) [FreshNames]

private def checkedStatements (_ : List RawStmt) : ElabM (SProg C) := do
  if (← read).unchecked then throw "different outside the checked scope"
  pure []

omit [FreshNames] in
private theorem checked_agree (sc : ElabScope) (hsc : sc.unchecked = false)
    (ss : List RawStmt) : Agree sc (pure []) (checkedStatements C ss) := by
  intro st m
  change (pure [] : ElabM (SProg C)) sc st m =
    (if sc.unchecked then (throw "different outside the checked scope" : ElabM (SProg C))
      else pure []) sc st m
  rw [hsc]
  rfl

/-- A consumer with genuinely different callbacks outside the chosen run scope.
Every call spelling and argument shape is admitted, including shadowed builtins. -/
theorem scoped_call_agree (rc : ElabRec C) (sc : ElabScope)
    (hsc : sc.unchecked = false) (f : String) (args : List RawExpr) :
    Agree sc (hoistWith C {rc with elabStmtsP := fun _ => pure []} (.call f args))
      (hoistWith C {rc with elabStmtsP := checkedStatements C} (.call f args)) := by
  apply hoistWith_call_all_agree
  all_goals first | (intros; exact agree_refl _ _) | exact checked_agree C sc hsc

/-- The imported encoder export is usable from the complete collection. -/
theorem scoped_encoder_agree (rc : ElabRec C) (sc : ElabScope)
    (hsc : sc.unchecked = false) (args : List RawExpr) :
    Agree sc (abiEncodeWith C {rc with elabStmtsP := fun _ => pure []} true false args [] none)
      (abiEncodeWith C {rc with elabStmtsP := checkedStatements C} true false args [] none) := by
  apply abiEncodeWith_agree
  · intro a; exact agree_refl _ _
  · exact checked_agree C sc hsc

/-- The nested encoder export compares each of its three lower callbacks. -/
theorem scoped_nested_agree (sc : ElabScope) (hsc : sc.unchecked = false)
    (B : RawExpr → ElabM (SProg C × String)) (args : List RawExpr) :
    Agree sc (abiEncodeNested? C (abiKind C) B (fun _ => pure []) args [none] none)
      (abiEncodeNested? C (abiKind C) B (checkedStatements C) args [none] none) := by
  apply abiEncodeNested_agree
  · intro a; exact agree_refl _ _
  · intro a; exact agree_refl _ _
  · exact checked_agree C sc hsc

/-- `abi.decode` instantiates the public decoder branch without an arm premise. -/
example (rc : ElabRec C) (sc : ElabScope) (hsc : sc.unchecked = false) :
    Agree sc (hoistWith C {rc with elabStmtsP := fun _ => pure []}
      (.call "abi.decode" [.name "payload", .name "uint256"]))
      (hoistWith C {rc with elabStmtsP := checkedStatements C}
      (.call "abi.decode" [.name "payload", .name "uint256"])) :=
  scoped_call_agree C rc sc hsc _ _

end Solidity.Examples.ElabTotal.HoistCongruence

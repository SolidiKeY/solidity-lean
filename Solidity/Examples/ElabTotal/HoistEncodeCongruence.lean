import Solidity.Correctness.Elab.HoistEncodeCongruence

namespace Solidity.Examples.ElabTotal.HoistEncodeCongruence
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

/-- Callbacks need agree only at the run's scope, including every state and memo. -/
theorem checked_encoder_agree (rc : ElabRec C) (sc : ElabScope) (hsc : sc.unchecked = false) :
    Agree sc
      (abiEncodeWith C {rc with elabStmtsP := fun _ => pure []}
        true false [.num 7] [some (.uint 256)] none)
      (abiEncodeWith C {rc with elabStmtsP := checkedStatements C}
        true false [.num 7] [some (.uint 256)] none) := by
  apply abiEncodeWith_agree
  · intro a; exact agree_refl _ _
  · exact checked_agree C sc hsc

/-- The nested consumer uses the lower helper directly, without the statement knot. -/
theorem nested_consumer_agree (sc : ElabScope) (hsc : sc.unchecked = false)
    (B : RawExpr → ElabM (SProg C × String)) (args : List RawExpr) :
    Agree sc (abiEncodeNested? C (abiKind C) B (fun _ => pure []) args [none] none)
      (abiEncodeNested? C (abiKind C) B (checkedStatements C) args [none] none) := by
  apply abiEncodeNested_agree
  · intro a; exact agree_refl _ _
  · intro a; exact agree_refl _ _
  · exact checked_agree C sc hsc

/-- An actual call arm instantiates the exported callback collection. -/
theorem array_call_agree (rc : ElabRec C) (sc : ElabScope) (hsc : sc.unchecked = false) :
    Agree sc (hoistWith C {rc with elabStmtsP := fun _ => pure []} (.call "#array" [.num 7]))
      (hoistWith C {rc with elabStmtsP := checkedStatements C} (.call "#array" [.num 7])) := by
  apply hoistWith_call_agree C _ _ sc "#array" [.num 7] (by intro _; decide)
  all_goals first | (intros; exact agree_refl _ _) | exact checked_agree C sc hsc

end Solidity.Examples.ElabTotal.HoistEncodeCongruence

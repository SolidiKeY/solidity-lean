import Solidity.Correctness.Elab.HoistCongruence

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

local macro "hoist_callback_goals " fold:term : tactic =>
  `(tactic|
    (have hoistFold := $fold
     unfold hoistWith
     extract_lets
     rw [hoistFold]
     simp -zeta only [pure_bind]
     run_tac do
       let goal ← Lean.Elab.Tactic.getMainGoal
       let goal ← goal.replaceTargetDefEq (← goal.getType).consumeMData
       Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) goal)))

/-- Field access only invokes the base callback, including fixed-length reads. -/
theorem hoistWith_field_agree (rc rd : ElabRec C) (sc : ElabScope) (e : RawExpr) (f : String)
    (he : Agree sc (rc.hoist e) (rd.hoist e)) :
    Agree sc (hoistWith C rc (.field e f)) (hoistWith C rd (.field e f)) := by
  have hlift : (liftM (RawExpr.field e f).foldConst : ElabM RawExpr) =
      pure (.field e f) := rfl
  hoist_callback_goals hlift
  all_goals exact he

/-- Indexing agrees at the base and optional index callback, including its capture paths. -/
theorem hoistWith_index_agree (rc rd : ElabRec C) (sc : ElabScope) (e k : RawExpr)
    (he : Agree sc (rc.hoist e) (rd.hoist e))
    (hk : Agree sc (rc.hoist k) (rd.hoist k)) :
    Agree sc (hoistWith C rc (.index e k)) (hoistWith C rd (.index e k)) := by
  have hlift : (liftM (RawExpr.index e k).foldConst : ElabM RawExpr) =
      pure (.index e k) := rfl
  hoist_callback_goals hlift
  all_goals first | exact he | exact hk

/-- Increment and decrement hoist only the operand before their typed checks. -/
theorem hoistWith_incDec_agree (rc rd : ElabRec C) (sc : ElabScope) (op : IncDec) (e : RawExpr)
    (he : Agree sc (rc.hoist e) (rd.hoist e)) :
    Agree sc (hoistWith C rc (.incDec op e)) (hoistWith C rd (.incDec op e)) := by
  have hlift : (liftM (RawExpr.incDec op e).foldConst : ElabM RawExpr) =
      pure (.incDec op e) := rfl
  hoist_callback_goals hlift
  all_goals exact he

/-- Allocation hoists the size before type and size elaboration. -/
theorem hoistWith_newArr_agree (rc rd : ElabRec C) (sc : ElabScope) (T : RawTy) (n : RawExpr)
    (hn : Agree sc (rc.hoist n) (rd.hoist n)) :
    Agree sc (hoistWith C rc (.newArr T n)) (hoistWith C rd (.newArr T n)) := by
  have hlift : (liftM (RawExpr.newArr T n).foldConst : ElabM RawExpr) =
      pure (.newArr T n) := rfl
  hoist_callback_goals hlift
  all_goals exact hn

/-- Named initialization requests the original arguments in declared field order. -/
theorem hoistWith_named_agree (rc rd : ElabRec C) (sc : ElabScope) (f : String) (ns : List String) (args : List RawExpr)
    (hcall :
      let ordered := (C.structFields f).map (·.1)
      let call := RawExpr.call f (ordered.map fun name => (lookupBy name (ns.zip args)).getD (.num 0))
      Agree sc (rc.hoist call) (rd.hoist call)) :
    Agree sc (hoistWith C rc (.named f ns args)) (hoistWith C rd (.named f ns args)) := by
  have hlift : (liftM (RawExpr.named f ns args).foldConst : ElabM RawExpr) =
      pure (.named f ns args) := rfl
  hoist_callback_goals hlift
  all_goals exact hcall

/-- Modular arithmetic preserves both argument orders and the early modulus check. -/
theorem hoistWith_modular_agree (rc rd : ElabRec C) (sc : ElabScope) (op : ModOp) (a b k : RawExpr)
    (hir : Agree sc (rc.hoistArgs [a, b, k]) (rd.hoistArgs [a, b, k]))
    (hmod : Agree sc (rc.hoist k) (rd.hoist k))
    (hlegacy : Agree sc (rc.hoistArgs [b, a]) (rd.hoistArgs [b, a])) :
    Agree sc (hoistWith C rc (.modular op a b k)) (hoistWith C rd (.modular op a b k)) := by
  have hlift : (liftM (RawExpr.modular op a b k).foldConst : ElabM RawExpr) =
      pure (.modular op a b k) := rfl
  hoist_callback_goals hlift
  all_goals first | exact hir | exact hmod | exact hlegacy

end Solidity.ElabAgree

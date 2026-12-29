import Solidity.Correctness.Elab.KnotStable.StmtDecreases.Own

/-! Statements with no own expression and no block: no callback at all. -/

namespace Solidity.ElabAgree.StmtDecreases

open ElabV2

variable {C : Contract} [FreshNames] {k : DecodeKnot C} {B : DecodeSite → Prop}

/-- Statements that hold no expression and no statement. -/
def inert : RawStmt → Bool
  | .revert | .revertMsg _ | .assumeFalse | .brk | .cont | .hole | .ret none => true
  | _ => false

/-- Production's route of an inert statement: every stage has a known value. -/
local macro "inert_route" : tactic => `(tactic|
  (refine .transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) rfl _ _) ?_
   unfold elabStmtPWith
   repeat' first
     | refine Below.known rfl ?_
     | (refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
        first
        | cases run
        | (obtain ⟨fact, same⟩ := lift_ok run; cases same; clear run; cases fact))
     | (refine Below.ite (fun test => ?_) (fun test => ?_) <;> try (cases test; done))
   all_goals first
     | exact Below.const _ _ _ _
     | (refine .bind (.transfer (fun K => by rw [StmtConditional.statementFinal_eq]) ?_)
          fun _ _ _ _ => .const _ _ _ _
        exact .const _ _ _ _)))

/-- An inert statement calls nothing. -/
theorem inert_below (s : RawStmt) (h : inert s = true) (sc st memo) :
    Below C k B (fun K => knotF C K (.stmt s)) sc st memo := by
  cases s with
  | ret e => cases e with
    | some => cases h
    | none => inert_route
  | revert | revertMsg | assumeFalse | brk | cont | hole => inert_route
  | _ => cases h

end Solidity.ElabAgree.StmtDecreases

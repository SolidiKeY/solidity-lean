import Solidity.Syntax.Elab.MeasureV3.RequirementTupleBudgets
import Solidity.Correctness.Elab.StmtCongruence

/-! Controls for local helper inputs; no original-entry preprocessing or
all-entry termination claim is made. -/
namespace Solidity.Examples.ElabTotal.MeasureV3.RequirementTupleBudgets

open Solidity Semantics ElabV3

/-- The actual reason-preserving helper site consumes requirement credit.
No claim is made here about the earlier preprocessing or hoist outputs. -/
example [FreshNames] (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : 0 < w.ternary) (sc : ElabScope) (c m : RawExpr) (child : RawStmt)
    (hsite : ElabAgree.Stmt1Site C sc (.requireReason c m) (.stmt1 child)) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.requireReason c m)) := by
  cases hsite <;> simp_all
  exact ElabV3.requirementRank_reason loopCost w reserve C sc _ _

/-- Both frame-sensitive message helper sites decrease; their actual routing
conditions are retained by Stmt1Site rather than replaced by a frame assumption. -/
example [FreshNames] (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (reserve : 0 < w.ternary) (sc : ElabScope) (c : RawExpr) (m : String)
    (child : RawStmt)
    (hsite : ElabAgree.Stmt1Site C sc (.requireMsg c m) (.stmt1 child)) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.requireMsg c m)) := by
  cases hsite <;> simp_all
  all_goals first
    | exact ElabV3.requirementRank_message loopCost w reserve C sc _ _ _ (.inl rfl)
    | exact ElabV3.requirementRank_message loopCost w reserve C sc _ _ _ (.inr rfl)

/-- A block still strictly dominates each selected child under requirement
credit, without requiring positive loop or expression reserves. -/
example (C : Contract) (loopCost : Nat) (w : ElabV3.ExprWeights)
    (sc : ElabScope) (ss : List RawStmt) (child : RawStmt) (h : child ∈ ss) :
    WellFoundedRelation.rel (ElabV3.requirementRank loopCost w C sc child)
      (ElabV3.requirementRank loopCost w C sc (.block ss)) := by
  exact ElabV3.requirementRank_child loopCost w C (.inl rfl)
    (by simp [RawStmt.blocks]) h


/-- The generated tuple ternary branch decreases for arbitrary targets;
no bound on target size or potential is imposed. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (h : 0 < w.ternary)
    (C : Contract) (sc : ElabScope) (ts : List (Option RawExpr)) (c a b : RawExpr) :
    WellFoundedRelation.rel
      (ElabV3.tupleBudgetRank loopCost w C sc (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (ElabV3.tupleBudgetRank loopCost w C sc (.tupleAssign ts (.ternary c a b))) :=
  ElabV3.tupleBudgetRank_ternary loopCost w h C sc ts c a b

/-- The same component keeps every block child, with no positivity assumption. -/
example (loopCost : Nat) (w : ElabV3.ExprWeights) (C : Contract) (sc : ElabScope)
    (s child : RawStmt) (b : List RawStmt) (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (ElabV3.tupleBudgetRank loopCost w C sc child)
      (ElabV3.tupleBudgetRank loopCost w C sc s) :=
  ElabV3.tupleBudgetRank_child loopCost w C (.inl rfl) hb hc

/-- Nested nonempty blocks retain both decreases with arbitrary reserves. -/
theorem deep_children (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (child : RawStmt) :
    WellFoundedRelation.rel
      (requirementRank loopCost w C sc (.block [child]))
      (requirementRank loopCost w C sc (.block [.block [child]])) ∧
    WellFoundedRelation.rel
      (tupleBudgetRank loopCost w C sc (.block [child]))
      (tupleBudgetRank loopCost w C sc (.block [.block [child]])) := by
  constructor
  · exact requirementRank_child loopCost w C (b := [.block [child]]) (.inl rfl)
      (by simp [RawStmt.blocks]) (by simp)
  · exact tupleBudgetRank_child loopCost w C (b := [.block [child]]) (.inl rfl)
      (by simp [RawStmt.blocks]) (by simp)

/-- All reserves may vanish for child descent. -/
def zeroWeights : ExprWeights :=
  ⟨0, 0, fun _ => 0, 0, 0, fun _ => 0, fun _ => 0, 0, 0⟩

/-- A nested requirement still descends with zero loop and expression costs. -/
example (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel
      (requirementRank 0 zeroWeights C sc (.block [.requireMsg (.bool true) "m"]))
      (requirementRank 0 zeroWeights C sc (.block [.block [.requireMsg (.bool true) "m"]])) ∧
    WellFoundedRelation.rel
      (tupleBudgetRank 0 zeroWeights C sc (.block [.requireMsg (.bool true) "m"]))
      (tupleBudgetRank 0 zeroWeights C sc (.block [.block [.requireMsg (.bool true) "m"]])) :=
  deep_children 0 zeroWeights C sc _

/-- The non-data message route has no strict decrease when its reserve vanishes. -/
theorem zero_message_not_decreasing (C : Contract) (sc : ElabScope) :
    ¬ WellFoundedRelation.rel
      (requirementRank 0 zeroWeights C sc (.require (.bool true)))
      (requirementRank 0 zeroWeights C sc (.requireMsg (.bool true) "m")) := by
  have equal : requirementRank 0 zeroWeights C sc (.require (.bool true)) =
      requirementRank 0 zeroWeights C sc (.requireMsg (.bool true) "m") := by
    simp [requirementRank, requirementExprs, statementCallExprs,
      RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential,
      zeroWeights, CalleeKernel.stmtWeight]
  rw [equal]
  exact WellFounded.induction
    (C := fun x : (Nat × Nat × Nat) × Nat × Nat => ¬ WellFoundedRelation.rel x x)
    WellFoundedRelation.wf _ (fun x ih h => ih x h h)

/-- With no ternary reserve, arbitrary target credit cannot supply the missing
strict budget decrease for `(targets) = c ? a : b`. -/
theorem zero_ternary_budget (loopCost : Nat) (w : ExprWeights)
    (hz : w.ternary = 0) (C : Contract) (sc : ElabScope)
    (ts : List (Option RawExpr)) :
    (tupleBudgetRank loopCost w C sc
      (.ite (.bool true) [.tupleAssign ts (.bool true)]
        [.tupleAssign ts (.bool false)])).2.1 =
    (tupleBudgetRank loopCost w C sc
      (.tupleAssign ts (.ternary (.bool true) (.bool true) (.bool false)))).2.1 := by
  simp [tupleBudgetRank, tupleDeepBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential, hz] <;> omega

end Solidity.Examples.ElabTotal.MeasureV3.RequirementTupleBudgets

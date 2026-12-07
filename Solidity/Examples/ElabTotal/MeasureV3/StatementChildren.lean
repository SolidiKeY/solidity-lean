import Solidity.Syntax.Elab.MeasureV3.StatementChildren
import Solidity.Correctness.Elab.KnotEdges

/-!
# Statement-child controls

These controls retain the empty-block counterexample to the three-coordinate
proposal. Only the added structural coordinate repairs this particular edge;
the complete rank and kernel totality obligations remain with the parent.
-/
namespace Solidity.Examples.ElabTotal.MeasureV3.StatementChildren

open Solidity Semantics ElabV3 ElabLoopMeasure

/-- `{ {} }`: the old coordinates are equal for arbitrary weights. -/
theorem empty_old_coordinates (w : ExprWeights) (C : Contract) (sc : ElabScope) :
    (sc.callRank C, stmtCount (.block []),
      exprPotentials w ((RawStmt.block []).flatMapDeep RawStmt.exprs)) =
    (sc.callRank C, stmtCount (.block [.block []]),
      exprPotentials w ((RawStmt.block [.block []]).flatMapDeep RawStmt.exprs)) := by
  simp only [stmtCount, listCount, RawStmt.flatMapDeep, RawStmt.exprs,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, exprPotentials]

/-- `{ {} }` cannot decrease the old triple; this negative control is retained. -/
theorem empty_old_not_decreasing (w : ExprWeights) (C : Contract) (sc : ElabScope) :
    ¬ WellFoundedRelation.rel
      (sc.callRank C, stmtCount (.block []),
        exprPotentials w ((RawStmt.block []).flatMapDeep RawStmt.exprs))
      (sc.callRank C, stmtCount (.block [.block []]),
        exprPotentials w ((RawStmt.block [.block []]).flatMapDeep RawStmt.exprs)) := by
  rw [empty_old_coordinates w C sc]
  exact WellFounded.induction
    (C := fun x : (Nat × Nat × Nat) × Nat × Nat => ¬ WellFoundedRelation.rel x x)
    WellFoundedRelation.wf _ (fun x ih h => ih x h h)

/-- `{ {} }` has structural weights one and two, respectively. -/
theorem empty_structural_weights :
    CalleeKernel.stmtWeight (.block []) = 1 ∧
      CalleeKernel.stmtWeight (.block [.block []]) = 2 := by decide

/-- `{ {} }` strictly descends with the fourth coordinate, even at zero reserves. -/
theorem empty_child (w : ExprWeights) (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel (statementRank w C sc (.block []))
      (statementRank w C sc (.block [.block []])) :=
  statementRank_child w C (b := [.block []]) (.inl rfl) (by simp only [RawStmt.blocks, List.mem_singleton])
    (by simp only [List.mem_singleton])

/-- The actual branch scope also decreases for the empty child in `{ {} }`. -/
example (w : ExprWeights) (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel
      (statementRank w C { sc with top := false } (.block []))
      (statementRank w C sc (.block [.block []])) :=
  statementRank_child w C (b := [.block []]) (ElabV2.callRank_branch C sc)
    (by simp only [RawStmt.blocks, List.mem_singleton])
    (by simp only [List.mem_singleton])

/-- The published production equation links `{ {} }` to its actual child list. -/
theorem empty_production [FreshNames] (C : Contract)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (sc : ElabScope) :
    ElabAgree.Agree sc (knotF C k (.stmt (.block [.block []])))
      (elabBranchWith C (fun s => k (.stmt s)) [.block []]) :=
  ElabAgree.knotF_block C k [.block []] sc

/-- `{}` has no child; the descent theorem does not invent an edge. -/
example (s : RawStmt) : s ∉ ([] : List RawStmt) := List.not_mem_nil

/-- `{ { x; } }` retains the nested expression in the complete traversal. -/
example (w : ExprWeights) :
    exprPotentials w ((RawStmt.block [.block [.eval [.name "x"]]]).flatMapDeep
      RawStmt.exprs) = w.atom := by
  simp only [RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, exprPotentials, exprPotential, Nat.max_zero]

/-- Zero reserves are a permitted instance, not a positivity assumption. -/
def zeroWeights : ExprWeights :=
  ⟨0, 0, fun _ => 0, 0, 0, fun _ => 0, fun _ => 0, 0, 0⟩

/-- `{ {} }` still descends with every expression reserve zero. -/
example (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel (statementRank zeroWeights C sc (.block []))
      (statementRank zeroWeights C sc (.block [.block []])) := empty_child _ _ _

/-- Zero reserves also cover a nonempty nested expression traversal. -/
example :
    exprPotentials zeroWeights
      ((RawStmt.block [.eval [.binop .add (.num 1) (.num 2)]]).flatMapDeep
        RawStmt.exprs) = 0 := by
  simp only [RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, exprPotentials, exprPotential, zeroWeights,
    Nat.add_zero, Nat.max_self]

/-- A nonempty nested block child descends with zero reserves. -/
example (C : Contract) (sc : ElabScope) :
    WellFoundedRelation.rel
      (statementRank zeroWeights C sc (.block [.eval [.name "x"]]))
      (statementRank zeroWeights C sc (.block [.block [.eval [.name "x"]]])) :=
  statementRank_child _ _ (b := [.block [.eval [.name "x"]]]) (.inl rfl)
    (by simp only [RawStmt.blocks, List.mem_singleton])
    (by simp only [List.mem_singleton])

/-- Every position of `for (init; cond; update) { body }` is a child position. -/
theorem for_positions (w : ExprWeights) (C : Contract) (sc : ElabScope)
    (a : RawLoopSpec) (i u b : List RawStmt) (c : Option RawExpr) (s : RawStmt)
    (h : s ∈ i ∨ s ∈ b ∨ s ∈ u) :
    WellFoundedRelation.rel (statementRank w C sc s)
      (statementRank w C sc (.forLoop a i c u b)) := by
  rcases h with h | h | h
  all_goals
    apply statementRank_child w C (.inl rfl) _ h
    simp only [RawStmt.blocks, List.mem_cons, or_true, true_or]

/-- Success, error, panic and fallback branches of `try` are all covered. -/
theorem try_positions (w : ExprWeights) (C : Contract) (sc : ElabScope)
    (r : RawExpr) (f : String) (args : List RawExpr) (rets : List (RawTy × String))
    (ok err pnc other : List RawStmt) (code : Option String) (s : RawStmt)
    (h : s ∈ ok ∨ s ∈ err ∨ s ∈ pnc ∨ s ∈ other) :
    WellFoundedRelation.rel (statementRank w C sc s)
      (statementRank w C sc (.tryCall r f args rets ok err code pnc other)) := by
  rcases h with h | h | h | h
  all_goals
    apply statementRank_child w C (.inl rfl) _ h
    simp only [RawStmt.blocks, List.mem_cons, or_true, true_or]

end Solidity.Examples.ElabTotal.MeasureV3.StatementChildren

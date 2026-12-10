import Solidity.Syntax.Elab.MeasureV3

/-!
# Requirement and tuple budget ranks

Local helper and child decreases only; the complete knot rank and kernel
totality remain separate obligations. Requires the retained call-root foundation.
-/
namespace Solidity.ElabV3

open Semantics

/-- Requirement wrappers reserve one ternary step for their generated branch.
The earlier call-root extractor remains unchanged. -/
def requirementExprs (s : RawStmt) : List RawExpr :=
  match s with
  | .requireReason c m => .ternary c m m :: statementCallExprs s
  | .requireMsg c _ => .ternary c (.bool true) (.bool false) :: statementCallExprs s
  | _ => statementCallExprs s

/-- An additive statement component for requirement helper re-entry.
This is not yet a measure for all entries of the elaborator knot. -/
def requirementRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s +
    exprPotentials w (s.flatMapDeep requirementExprs), CalleeKernel.stmtWeight s)

/-- Deep requirement credit preserves every block-child descent, including
zero loop cost and zero expression reserves. -/
theorem requirementRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (requirementRank loopCost w C sc' child)
      (requirementRank loopCost w C sc s) := by
  have hp : exprPotentials w (child.flatMapDeep requirementExprs) ≤
      exprPotentials w (s.flatMapDeep requirementExprs) := by
    apply potentials_le
    intro e he
    apply argument_le
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, he⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold requirementRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- The exact reason-preserving requirement rewrite consumes its reserve.
This compares the helper's input, not an earlier preprocessed knot input. -/
theorem requirementRank_reason (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope) (c m : RawExpr) :
    WellFoundedRelation.rel
      (requirementRank loopCost w C sc (.ite c [] [.revertReason m]))
      (requirementRank loopCost w C sc (.requireReason c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [requirementRank, requirementExprs, statementCallExprs,
    ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega

/-- Both frame-sensitive message rewrites consume the same requirement reserve.
No choice of frame flags is excluded. -/
theorem requirementRank_message (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope)
    (c : RawExpr) (m : String) (s : RawStmt)
    (hs : s = .ite c [] [.revertMsg m] ∨ s = .require c) :
    WellFoundedRelation.rel (requirementRank loopCost w C sc s)
      (requirementRank loopCost w C sc (.requireMsg c m)) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  rcases hs with rfl | rfl <;>
    simp [requirementRank, requirementExprs, statementCallExprs,
      ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
      RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega


/-- Tuple targets and RHS receive separate credit so a large target cannot
mask the ternary RHS decrease. Other roots retain requirement/call credit. -/
def tupleRootBudget (w : ExprWeights) : RawStmt → Nat
  | .tupleAssign ts rhs => exprPotentials w (ts.filterMap id) + exprPotential w rhs
  | s => exprPotentials w (requirementExprs s)

/-- The maximum local budget over every statement block, with no pruning. -/
def tupleDeepBudget (w : ExprWeights) (s : RawStmt) : Nat :=
  (s.flatMapDeep fun t => [tupleRootBudget w t]).foldr max 0

private theorem budgetMax_le (xs : List Nat) (n : Nat)
    (h : ∀ x ∈ xs, x ≤ n) : xs.foldr max 0 ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.foldr_cons]
    omega

private theorem le_budgetMax {x : Nat} {xs : List Nat}
    (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- A tuple-aware component, still not an all-entry knot measure. -/
def tupleBudgetRank (loopCost : Nat) (w : ExprWeights) (C : Contract)
    (sc : ElabScope) (s : RawStmt) : (Nat × Nat × Nat) × Nat × Nat :=
  (sc.callRank C, loopCost * ElabLoopMeasure.stmtCount s + tupleDeepBudget w s,
    CalleeKernel.stmtWeight s)

/-- Every block child decreases, even with zero reserves and zero loop cost. -/
theorem tupleBudgetRank_child (loopCost : Nat) (w : ExprWeights)
    (C : Contract) {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (tupleBudgetRank loopCost w C sc' child)
      (tupleBudgetRank loopCost w C sc s) := by
  have hp : tupleDeepBudget w child ≤ tupleDeepBudget w s := by
    apply budgetMax_le
    intro n hn
    apply le_budgetMax
    rw [RawStmt.flatMapDeep_eq]
    exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, hn⟩⟩))
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have count := Nat.mul_le_mul_left loopCost (Nat.le_trans hm.1 hb'.1)
  have budget := Nat.add_le_add count hp
  unfold tupleBudgetRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    rcases Nat.lt_or_eq_of_le budget with hbudget | hbudget
    · exact Prod.Lex.left _ _ hbudget
    · rw [hbudget]
      exact Prod.Lex.right _ (Nat.lt_of_le_of_lt hm.2.2 hb'.2.2)
  · exact Prod.Lex.left _ _ hs

/-- The exact ternary tuple helper output is smaller regardless of target
potential. Original-entry preprocessing and other tuple arms remain separate. -/
theorem tupleBudgetRank_ternary (loopCost : Nat) (w : ExprWeights)
    (reserve : 0 < w.ternary) (C : Contract) (sc : ElabScope)
    (ts : List (Option RawExpr)) (c a b : RawExpr) :
    WellFoundedRelation.rel
      (tupleBudgetRank loopCost w C sc (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
      (tupleBudgetRank loopCost w C sc (.tupleAssign ts (.ternary c a b))) := by
  apply Prod.Lex.right
  apply Prod.Lex.left
  change (_ : Nat) < _
  simp [tupleBudgetRank, tupleDeepBudget, tupleRootBudget, requirementExprs,
    statementCallExprs, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount,
    RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials, exprPotential] <;> omega

end Solidity.ElabV3

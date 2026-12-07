import Solidity.Syntax.Elab.MeasureV3.Foundation

/-!
# Weighted statement-child descent

A structural prerequisite only: this does not construct the full knot rank,
prove generated or re-entry edges, or establish kernel totality. The final
weight is essential even when all preceding coordinates are equal.
-/
namespace Solidity.ElabV3

open Semantics ElabLoopMeasure

/-- The complete traversal of a child in any block has no greater potential.
No positivity, runtime-success, or reachability premise is required. -/
theorem statement_child_potential_le (w : ExprWeights)
    {s child : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (hc : child ∈ b) :
    exprPotentials w (child.flatMapDeep RawStmt.exprs) ≤
      exprPotentials w (s.flatMapDeep RawStmt.exprs) := by
  apply potentials_le
  intro e he
  apply argument_le
  rw [RawStmt.flatMapDeep_eq]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_flatMap.mpr ⟨child, hc, he⟩⟩))

/-- Ordinary statement coordinates, with the structural tie-breaker last.
This is not a rank for every entry of the elaborator knot. -/
def statementRank (w : ExprWeights) (C : Contract) (sc : ElabScope) (s : RawStmt) :
    (Nat × Nat × Nat) × Nat × Nat × Nat :=
  (sc.callRank C, stmtCount s, exprPotentials w (s.flatMapDeep RawStmt.exprs),
    CalleeKernel.stmtWeight s)

/-- Every block-child edge strictly descends, including empty block children,
all try branches, and for initialization, body and update lists. -/
theorem statementRank_child (w : ExprWeights) (C : Contract)
    {sc sc' : ElabScope} {s child : RawStmt} {b : List RawStmt}
    (hs : sc'.callRank C = sc.callRank C ∨
      WellFoundedRelation.rel (sc'.callRank C) (sc.callRank C))
    (hb : b ∈ s.blocks) (hc : child ∈ b) :
    WellFoundedRelation.rel (statementRank w C sc' child) (statementRank w C sc s) := by
  have hm := ElabV2.mem_le hc
  have hb' := ElabV2.block_le hb
  have hp := statement_child_potential_le w hb hc
  unfold statementRank
  rcases hs with hs | hs
  · rw [hs]
    apply Prod.Lex.right
    by_cases hn : stmtCount child = stmtCount s
    · rw [hn]
      apply Prod.Lex.right
      by_cases he : exprPotentials w (child.flatMapDeep RawStmt.exprs) =
          exprPotentials w (s.flatMapDeep RawStmt.exprs)
      · rw [he]
        exact Prod.Lex.right _ (show CalleeKernel.stmtWeight child <
          CalleeKernel.stmtWeight s by omega)
      · exact Prod.Lex.left _ _ (show exprPotentials w (child.flatMapDeep RawStmt.exprs) <
          exprPotentials w (s.flatMapDeep RawStmt.exprs) by omega)
    · exact Prod.Lex.left _ _ (show stmtCount child < stmtCount s by omega)
  · exact Prod.Lex.left _ _ hs

end Solidity.ElabV3

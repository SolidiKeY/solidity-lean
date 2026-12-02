import Solidity.Syntax.Elab.CallOutput

namespace Solidity.Examples.ElabTotal.NarrowPreprocessingTraversal

open Semantics ElabCallHeight

private def ctx : ECtx := [("a", .val .int), ("b", .val .int)]
private def numerator : RawExpr := .name "a"
private def denominator : RawExpr := .name "b"
private def division : RawExpr := .binop .div numerator denominator

private def expanded : RawExpr :=
  let isMinusOne := RawExpr.binop .eqB denominator (.unop .neg (.num 1))
  let reduced := RawExpr.binop .div numerator
    (.ternary isMinusOne (.unop .neg denominator) denominator)
  .call "int" [.binop .mulW (.call "uint" [reduced])
    (.ternary isMinusOne (.num (2 ^ 256 - 1)) (.num 1))]

private theorem division_run (C : Contract) : narrowWrapNode C true ctx division = .ok expanded := by
  have typed : intTyOf C ctx division = some (.int, 256) := by rfl
  have lit : denominator.litVal? = none := rfl
  have effects : (numerator.hasIncDec || denominator.hasIncDec) = false := by
    simp [numerator, denominator, RawExpr.hasIncDec, RawExpr.any]
  unfold division at typed ⊢
  simp [narrowWrapNode, typed, lit, effects, expanded, pure, Except.pure, bind, Except.bind]

/-- The nonliteral signed division uses the full-width rewrite that duplicates the denominator. -/
example (C : Contract) : height expanded ≤ height division + 10 :=
  narrowWrapNode_height C true ctx division expanded (division_run C)

example : height expanded = 8 := rfl

/-- The same rewrite is applied under a call's argument traversal. -/
example (C : Contract) :
    height (.call "f" [expanded]) ≤ 11 * height (.call "f" [division]) := by
  apply narrowPure_height C true ctx (.call "f" [division]) (.call "f" [expanded])
  rw [narrowPure_call, List.mapM_cons, List.mapM_nil]
  have run := division_run C
  unfold division numerator denominator at run ⊢
  rw [narrowPure_binop, (narrowPure_other C true ctx).2.1, (narrowPure_other C true ctx).2.1]
  simp [pure, Except.pure, bind, Except.bind, run]

end Solidity.Examples.ElabTotal.NarrowPreprocessingTraversal

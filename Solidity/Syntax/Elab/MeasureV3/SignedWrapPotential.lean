import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.NarrowBounds

/-! Local signed wrapping-output potential bounds; no recursive rank claim. -/

namespace Solidity.ElabV3

open Semantics

/-- A successful signed wrapping-add rewrite pays for both possible word
operators and its casts. Literal sign changes and arbitrary weights are retained. -/
theorem narrowWrapNode_addW_potential [FreshNames] (w : ExprWeights)
    (C : Contract) (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .addW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .addW a b) = .ok out) :
    exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (exprPotential w a) (exprPotential w b) := by
  have bound : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ (.binop .addW a b))
      (fun result => exprPotential w result ≤ w.call (tyName .int n) +
        max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
        max (exprPotential w a) (exprPotential w b)) := by
    unfold narrowWrapNode
    rw [typed]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_bind]
    repeat' first
      | split
      | contradiction
      | (with_reducible apply ElabNarrowBounds.obs_pure
         simp only [exprPotential, exprPotentials, Nat.max_zero]
         omega)
      | (with_reducible apply ElabNarrowBounds.obs_any; intro value)
  exact bound out success

/-- A successful signed wrapping-subtraction rewrite pays for both possible word
operators and its casts. Literal sign changes and arbitrary weights are retained. -/
theorem narrowWrapNode_subW_potential [FreshNames] (w : ExprWeights)
    (C : Contract) (unc : Bool) (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .subW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .subW a b) = .ok out) :
    exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (exprPotential w a) (exprPotential w b) := by
  have bound : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ (.binop .subW a b))
      (fun result => exprPotential w result ≤ w.call (tyName .int n) +
        max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
        max (exprPotential w a) (exprPotential w b)) := by
    unfold narrowWrapNode
    rw [typed]
    dsimp only
    simp only [Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_bind]
    repeat' first
      | split
      | contradiction
      | (with_reducible apply ElabNarrowBounds.obs_pure
         simp only [exprPotential, exprPotentials, Nat.max_zero]
         omega)
      | (with_reducible apply ElabNarrowBounds.obs_any; intro value)
  exact bound out success

end Solidity.ElabV3

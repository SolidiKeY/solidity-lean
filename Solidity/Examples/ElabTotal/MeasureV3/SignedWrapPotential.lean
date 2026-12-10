import Solidity.Syntax.Elab.MeasureV3.SignedWrapPotential

/-! Controls for local output bounds only. Both operator and cast credits remain explicit. -/

namespace Solidity.Examples.ElabTotal.MeasureV3.SignedWrapPotential

open Semantics

/-- Signed wrapping addition retains both operator reserves and both cast contributions. -/
example [FreshNames] (w : ElabV3.ExprWeights) (C : Contract) (unc : Bool)
    (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .addW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .addW a b) = .ok out) :
    ElabV3.exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (ElabV3.exprPotential w a) (ElabV3.exprPotential w b) := by
  exact ElabV3.narrowWrapNode_addW_potential w C unc Γ a b out n typed success

/-- Signed wrapping subtraction retains both operator reserves and both cast contributions. -/
example [FreshNames] (w : ElabV3.ExprWeights) (C : Contract) (unc : Bool)
    (Γ : ECtx) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .subW a b) = some (.int, n))
    (success : narrowWrapNode C unc Γ (.binop .subW a b) = .ok out) :
    ElabV3.exprPotential w out ≤ w.call (tyName .int n) +
      max (w.binary .addW) (w.binary .subW) + w.call "uint" + w.atom +
      max (ElabV3.exprPotential w a) (ElabV3.exprPotential w b) := by
  exact ElabV3.narrowWrapNode_subW_potential w C unc Γ a b out n typed success

end Solidity.Examples.ElabTotal.MeasureV3.SignedWrapPotential

import Solidity.Syntax.Elab.Values
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.NarrowPreprocessingTraversal

/-! Rank-independent exports of the arbitrary-fresh-name preprocessing bounds. -/
namespace Solidity.ElabNarrowBounds
open ElabCallHeight
variable [FreshNames]

/-- Every successful node rewrite has bounded extra weighted height,
including the operand duplication in full-width signed division. -/
theorem narrowWrapNode_height_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowWrapNode C unc Γ e = .ok out) :
    height out ≤ height e + wrapOverhead :=
  narrowWrapNode_height_le_fresh C unc Γ e out h

/-- The actual bottom-up traversal multiplies weighted height by at most eleven. -/
theorem narrowPure_height_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ (wrapOverhead + 1) * height e :=
  narrowPure_height_le_fresh C unc Γ e out h

/-- Argument traversal bounds the maximum, including empty and duplicated lists. -/
theorem narrowPure_heights_le (C : Contract) (unc : Bool) (Γ : ECtx)
    (es outs : List RawExpr) (h : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ (wrapOverhead + 1) * heights es :=
  narrowPure_heights_le_fresh C unc Γ es outs h

-- The additive traversal interface accepts an arbitrary naming instance and
-- a local wrapper bound, independently of the unchanged default specialization.
example (C : Contract) (unc : Bool) (Γ : ECtx)
    (wrap : ∀ e out, narrowWrapNode C unc Γ e = .ok out → height out ≤ height e + 10)
    (e out : RawExpr) (h : narrowPure C unc Γ e = .ok out) :
    height out ≤ 11 * height e :=
  narrowPure_height_of_wrap_fresh C unc Γ wrap e out h

end Solidity.ElabNarrowBounds

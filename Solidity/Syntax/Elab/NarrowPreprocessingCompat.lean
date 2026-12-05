import Solidity.Syntax.Elab.NarrowPreprocessingTraversal
import Solidity.Syntax.Elab.NarrowBounds

/-!
# Narrow preprocessing: arbitrary fresh names versus the default results

The default results `ElabCallHeight.narrowWrapNode_height` and
`ElabCallHeight.narrowPure_height` are stated at the default `FreshNames`
instance with the literal constants `10` and `11`; the arbitrary-name exports
in `ElabNarrowBounds` use `wrapOverhead`. These additive lemmas give the
default statement shapes for every `FreshNames` instance, so a consumer
generic in the instance can discharge premises written against the default
results (for example `narrowPure_height_of_wrap`'s ten-level wrapper premise or
an eleven-fold `mapExprsM` bound) without changing any existing declaration.
-/

namespace Solidity.ElabNarrowCompat
open ElabCallHeight ElabNarrowBounds

/-- The overhead constant of the arbitrary-name exports is the default ten. -/
theorem wrapOverhead_eq : wrapOverhead = 10 := rfl

/-- The traversal factor of the arbitrary-name exports is the default eleven. -/
theorem wrapFactor_eq : wrapOverhead + 1 = 11 := rfl

variable [FreshNames]

/-- `narrowWrapNode_height` in its default shape, for every fresh-name instance. -/
theorem narrowWrapNode_height_any (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowWrapNode C unc Γ e = .ok out) : height out ≤ height e + 10 :=
  narrowWrapNode_height_le C unc Γ e out success

/-- `narrowPure_height` in its default shape, for every fresh-name instance. -/
theorem narrowPure_height_any (C : Contract) (unc : Bool) (Γ : ECtx) (e out : RawExpr)
    (success : narrowPure C unc Γ e = .ok out) : height out ≤ 11 * height e :=
  narrowPure_height_of_wrap_fresh C unc Γ (narrowWrapNode_height_any C unc Γ) e out success

/-- The argument-list bound with the default factor, for every fresh-name instance. -/
theorem narrowPure_heights_any (C : Contract) (unc : Bool) (Γ : ECtx)
    (es outs : List RawExpr) (success : es.mapM (narrowPure C unc Γ) = .ok outs) :
    heights outs ≤ 11 * heights es :=
  narrowPure_heights_le C unc Γ es outs success

/-- Any wrapper overhead `k` bounding every node rewrite lifts to the default
eleven-fold traversal bound once `k ≤ 10`; the wrapper premise is the only input. -/
theorem narrowPure_height_of_wrap_le (C : Contract) (unc : Bool) (Γ : ECtx) (k : Nat)
    (small : k ≤ 10)
    (wrap : ∀ e out, narrowWrapNode C unc Γ e = .ok out → height out ≤ height e + k)
    (e out : RawExpr) (success : narrowPure C unc Γ e = .ok out) :
    height out ≤ 11 * height e :=
  narrowPure_height_of_wrap_fresh C unc Γ
    (fun a b hb => Nat.le_trans (wrap a b hb) (Nat.add_le_add_left small _)) e out success

end Solidity.ElabNarrowCompat

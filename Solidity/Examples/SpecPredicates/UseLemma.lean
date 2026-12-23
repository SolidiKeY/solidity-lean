import Solidity.Calculus.SpecPredicates.Lemmas
import Solidity.Examples.SpecPredicates.Meaning

/-!
# A lemma over closed predicates

```
lemma mayActOwner(uint a) requires mayAct(a) ensures isOwner(a)
```
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred

/-- The lemma, proved by one unfolding, `isOwner` closed. -/
def mayActOwner : Lemma E [.val .uint] where
  name := "mayActOwner"
  requires := mayAct.call { args := one (.pvV .here) }
  ensures := isOwner.call { args := one (.pvV .here) }
  proved σ h := ((mayAct.holds_unfold _ σ).1 h).1

/-- `mayAct(7) → isOwner(7)` by the lemma, both predicates closed. -/
example : Fml.Valid (.imp (mayAct.call { args := one (lit (Γ := []) 7) }).toFml
    (isOwner.call { args := one (lit 7) }).toFml) :=
  useLemma (Γ := []) mayActOwner { args := one (lit 7) } (.pre .nil _) _
    (by intro σ _; exact (Binding.holds_returnsF _ σ).2 (Binding.returnsB_binds rfl σ))
    (by intro _ h; exact h) (by intro _ _ h; exact h)

/-- `mayAct(values[0]) → isOwner(values[0])`: the lemma owes that `values[0]`
returns, here from an assumption. -/
example : Fml.Valid (.imp (Binding.returnsF { args := one (value₀ (Γ := [])) })
    (.imp (mayAct.call { args := one value₀ }).toFml
      (isOwner.call { args := one value₀ }).toFml)) :=
  useLemma (Γ := []) mayActOwner { args := one value₀ } (.pre (.pre .nil _) _) _
    (by intro _ h _; exact h) (by intro _ _ h; exact h) (by intro _ _ _ h; exact h)

/-- An update of the storage goes into the call, `isOwner` closed. -/
example (s : Tm E [] .st) (σ : State E [])
    (h : holds σ (isOwner.call ⟨s, .net, one (lit 7)⟩).toFml) :
    holds σ (.upd .box (.snoc .nil (.storage s)) (isOwner.call { args := one (lit 7) }).toFml) := by
  refine applyOnPred (η := { st := s, args := .nil }) rfl (isOwner.call { args := one (lit 7) }) σ ?_
  exact h

end Solidity.Examples.SpecPredicates

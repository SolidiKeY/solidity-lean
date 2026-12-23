import Solidity.Calculus.SpecPredicates.Reading
import Solidity.Examples.SpecPredicates.Calls

/-!
# Unfolding a call keeps its meaning

The predicates are those of `Calls.lean`.  No example assumes that an
argument returns.
-/

namespace Solidity.Examples.SpecPredicates

open Solidity Solidity.SpecPred

/-- `mayAct(a)` holds only where `isOwner(a)` does: one unfolding, `isOwner`
closed. -/
example {Γ : Ctx} (a : Tm E Γ (.val .uint)) (σ : State E Γ)
    (h : holds σ (mayAct.call { args := one a }).toFml) :
    holds σ (isOwner.call { args := one a }).toFml :=
  ((mayAct.holds_unfold _ σ).1 h).1

/-- `values[0]`, which reverts on an empty array. -/
def value₀ {Γ : Ctx} : Tm E Γ (.val .uint) :=
  .app2 .find (.app0 .storage)
    (.app2 (.at (.arr .dyn)) (.app0 (.root "values" (T := .ref (.array (.prim .uint))) rfl)) (lit 0))

/-- `isOwner(values[0])` is `values[0] == owner`, also where `values` is
empty. -/
example (σ : State E []) :
    holds σ (isOwner.call { args := one value₀ }).toFml ↔
      holds σ (.eq value₀ (rootAt "owner" rfl (.app0 .storage))) :=
  isOwner.holds_unfold _ σ

end Solidity.Examples.SpecPredicates

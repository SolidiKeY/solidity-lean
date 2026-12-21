import Solidity.Semantics.RecursiveStorage.Arrays

/-! Operation-side commutation over the published intrinsic slot update.
These laws neither define a new store nor prove an EVM representation. -/

namespace Solidity.Backend.StorageOps

open TypeGraph

/-- Two writes at distinct keys commute, with no assumption on stored values
or on whether the slots were previously absent, live, or retained. -/
theorem writes_commute {K : Type} [DecidableEq K] {n : Nat}
    {G : Schema n} {E : TypeGraph.Ty n} (slots : K → Slot G E)
    (a b : K) (different : a ≠ b) (x y : Value G E) :
    Slots.write (Slots.write slots a x) b y =
      Slots.write (Slots.write slots b y) a x := by
  funext k
  by_cases ka : k = a
  · subst k
    simp only [Slots.write, if_neg different]
  · by_cases kb : k = b
    · subst k
      simp only [Slots.write, if_neg ka]
    · simp only [Slots.write, if_neg ka, if_neg kb]


end Solidity.Backend.StorageOps

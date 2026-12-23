import Solidity.Goals.RecursiveDecreases
import Solidity.Calculus.TotalRecursion.Sound

/-! The proof of `Solidity.Goals.recursiveDecreases`. -/

namespace Solidity.TotalRecursion

/-- A measured group's calls return with their contracts, never exhausted. -/
theorem recursive_decreases : Solidity.Goals.recursiveDecreases := by
  intro C ι _ n F
  refine ⟨fun h i D Γ Γ' f args ret σ a ha hr hw => returns_call f ret ha ?_, ?_⟩
  · rcases h with h | ⟨μ, h⟩
    · exact h.returns i D _ hr hw
    · exact h.returns i D _ hr hw
  · rintro ⟨i, σ, hr, hn⟩
    exact ⟨fun h => hn _ (h.returns i _ σ hr (Nat.lt_succ_self _)),
      fun μ h => hn _ (h.returns i _ σ hr (Nat.lt_succ_self _))⟩

end Solidity.TotalRecursion

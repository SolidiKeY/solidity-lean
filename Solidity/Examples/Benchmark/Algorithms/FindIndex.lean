import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# Find the first negative element

Source: K. Rustan M. Leino, *Program Proofs* (MIT Press, 2023),
array traversal and loop-invariant method. Adaptation: signed Solidity
array, with its length as the sentinel. This is predicate search rather
than the equality search in LinearSearch. `firstNegative` returns from
inside the loop; `firstNegativeGuarded` is the same scan with the test in
the guard, under the same three clauses.
-/
namespace Solidity.Examples.Benchmark.Algorithms.FindIndex

def FindIndex : Contract := contract!{
  ensures \result <= xs.length;
  ensures \result < xs.length -> xs[\result] < 0;
  ensures \forall uint j; j < \result -> xs[j] >= 0;
  function firstNegative(int[] memory xs) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] >= 0
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (xs[i] < 0) { return i; }
      i++;
    }
    return xs.length;
  }
  ensures \result <= xs.length;
  ensures \result < xs.length -> xs[\result] < 0;
  ensures \forall uint j; j < \result -> xs[j] >= 0;
  function firstNegativeGuarded(int[] memory xs) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] >= 0
    /// @custom:key decreases xs.length - i
    while (i < xs.length && xs[i] >= 0) { i++; }
    return i;
  }
}
local instance : InContract := ⟨FindIndex⟩
open scoped Scoped
/-- Unknown, not refuted: as `find` of `LinearSearch.lean`, the result slot
of the early `return` is out of the invariant's reach, so the exit leaf
`ret = true ⟹ slot <= xs.length ∧ …` stays open.  Missing: a loop rule (or
annotation syntax) that carries the pending result of a `return`. -/
def correctnessTarget := spec!{ firstNegative }

/-- `firstNegativeGuarded`'s walk: the initialization leaf by `sol_close`,
the step and exit leaves handed back. -/
def guardedLeaves :
    (Step : Prop) ×' (Exit : Prop) ×' (Step → Exit → ⊢ spec!{ firstNegativeGuarded }) := by
  apply PSigma.mk; apply PSigma.mk; intro step exit
  sol_prove
  case leaf1 => sol_leaf; sol_close
  case leaf2 => sol_leaf_keep; exact step
  case leaf3 => sol_leaf_keep; exact exit

/-- The step: `xs[i] >= 0` extends the prefix clause to `i + 1`. -/
theorem guarded_step : guardedLeaves.1 := by
  algo_leaf
  rename_i b hle hall hlt m hm0 hm1 hread _ hge _ _ _ _ _
  refine ⟨by omega, fun n h0 h1 hn => ?_⟩
  by_cases hi : n < (b ⟨_, Idx.here⟩).val
  · exact hall n h0 h1 hi
  · obtain rfl : n = (b ⟨_, Idx.here⟩).val := by omega
    exact ⟨_, hread, hge⟩

/-- The exit: the guard fails at `i == xs.length` or at `xs[i] < 0`. -/
theorem guarded_exit : guardedLeaves.2.1 := by
  algo_leaf
  all_goals (repeat' (first | intro _ | apply And.intro))
  all_goals try omega
  exact int_witness (P := (· < 0)) _ ‹_› ‹_› (by omega)

/-- `firstNegativeGuarded`: proved, the three clauses. -/
theorem spec_firstNegativeGuarded : ⊢ spec!{ firstNegativeGuarded } :=
  guardedLeaves.2.2 guarded_step guarded_exit

end Solidity.Examples.Benchmark.Algorithms.FindIndex

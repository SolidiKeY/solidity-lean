import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# Linear search, returning the first matching index

Source: Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*,
3rd edition (MIT Press, 2009), exercise 2.1-3 (linear search).
Adaptation: zero-based unsigned indices; the array length denotes absence.
The natural specification includes both the successful and absent cases and
minimality of the returned index. Arithmetic is Solidity checked arithmetic.
`find` is the exercise's loop with its early `return`; `findGuarded` is the
same search with the test in the guard (Leino, *Program Proofs*, MIT Press
2023, chapter 13, linear search), under the same three clauses.
-/
namespace Solidity.Examples.Benchmark.Algorithms.LinearSearch

def LinearSearch : Contract := contract!{
  ensures \result <= xs.length;
  ensures \result < xs.length -> xs[\result] == key;
  ensures \forall uint j; j < \result -> xs[j] != key;
  function find(uint[] memory xs, uint key) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] != key
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (xs[i] == key) { return i; }
      i++;
    }
    return xs.length;
  }
  ensures \result <= xs.length;
  ensures \result < xs.length -> xs[\result] == key;
  ensures \forall uint j; j < \result -> xs[j] != key;
  function findGuarded(uint[] memory xs, uint key) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] != key
    /// @custom:key decreases xs.length - i
    while (i < xs.length && xs[i] != key) { i++; }
    return i;
  }
}

local instance : InContract := ⟨LinearSearch⟩
open scoped Scoped

/-- Unknown, not refuted.  The early `return` lowers to a flag `ret` and a
result slot the invariant cannot name: after the iteration that returns, the
loop head knows `i <= xs.length` and the prefix clause but nothing of the
slot, so the exit leaf `ret = true ⟹ slot <= xs.length ∧ …` stays open
(the initialization leaf closes by `sol_close`).  Missing: a loop rule that
carries the pending result of a `return`, or annotation syntax for it. -/
def correctnessTarget := spec!{ find }

/-- `findGuarded`'s walk: the initialization leaf by `sol_close`, the step
and exit leaves handed back. -/
def findGuardedLeaves : (Step : Prop) ×' (Exit : Prop) ×' (Step → Exit → ⊢ spec!{ findGuarded }) := by
  apply PSigma.mk; apply PSigma.mk; intro step exit
  sol_prove
  case leaf1 => sol_leaf; sol_close
  case leaf2 => sol_leaf_keep; exact step
  case leaf3 => sol_leaf_keep; exact exit

/-- The step: `xs[i] != key` extends the prefix clause to `i + 1`. -/
theorem findGuarded_step : findGuardedLeaves.1 := by
  algo_leaf
  rename_i b hle hall hlt m hm0 hm1 hread _ hne _ _ _ _ _
  refine ⟨by omega, fun n h0 h1 hn => ?_⟩
  by_cases hi : n < (b ⟨_, Idx.here⟩).val
  · exact hall n h0 h1 hi
  · obtain rfl : n = (b ⟨_, Idx.here⟩).val := by omega
    exact ⟨_, hread, hne⟩

/-- The exit: the guard fails at `i == xs.length` or at `xs[i] == key`. -/
theorem findGuarded_exit : findGuardedLeaves.2.1 := by
  algo_leaf
  rename_i b hle hall
  all_goals (repeat' (first | intro _ | apply And.intro))
  all_goals try omega
  all_goals try (
    rename_i n1 h0 h1 hlt n2 g0 g1 hread hkey
    obtain ⟨a, ha, hne⟩ := hall n1 h0 h1 hlt
    cases ha.symm.trans hread
    exact hne hkey)
  exact uint_witness _ ‹_› ‹_›

/-- `findGuarded`: proved, the three clauses. -/
theorem spec_findGuarded : ⊢ spec!{ findGuarded } :=
  findGuardedLeaves.2.2 findGuarded_step findGuarded_exit

end Solidity.Examples.Benchmark.Algorithms.LinearSearch

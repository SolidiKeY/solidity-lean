import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Examples.Benchmark.Algorithms.LeafKit

/-!
# Quotient by repeated subtraction

Source: C. A. R. Hoare, "An Axiomatic Basis for Computer Programming",
Communications of the ACM 12(10), 1969, section 6 (the quotient and
remainder program). Adaptation: uint256 checked arithmetic, the quotient
returned. Natural specification: the result `q` satisfies
`q * b <= a < (q + 1) * b`; the upper bound is stated as `a - q * b < b`
(the remainder is below the divisor), since `(q + 1) * b` need not fit a
uint256. Invariant: Hoare's `a == q * b + r`; variant `r`.
-/
namespace Solidity.Examples.Benchmark.Algorithms.Division

def Division : Contract := contract!{
  requires b > 0;
  ensures \result * b <= a;
  ensures a - \result * b < b;
  function divide(uint a, uint b) public pure returns (uint) {
    uint q = 0; uint r = a;
    /// @custom:key invariant q * b + r == a
    /// @custom:key decreases r
    while (r >= b) { r -= b; q++; }
    return q;
  }
}
local instance : InContract := ⟨Division⟩
open scoped Scoped

/-- `divide`: proved. `sol_prove` leaves the three loop leaves; each is
linear over the atom `q * b` once `(q + 1) * b` is distributed and the
invariant's range premises `(0 <= q * b -> !(q * b < 2^256)) -> false` are
read as conjunctions (the step `sol_close_nonlin`'s search does not take);
the exit also needs `0 <= r` of the anonymised `r`. -/
theorem spec_divide : ⊢ spec!{ divide } := by
  sol_prove
  all_goals sol_leaf_keep
  all_goals algo_leaf
  all_goals simp only [Int.add_mul, Int.zero_mul, Int.one_mul, imp_false, Classical.not_imp,
    Classical.not_not] at *
  case leaf3 =>
    rename_i b _ _ _ _
    have := uint_nonneg (b ⟨_, Idx.here⟩)
    omega
  all_goals omega

end Solidity.Examples.Benchmark.Algorithms.Division

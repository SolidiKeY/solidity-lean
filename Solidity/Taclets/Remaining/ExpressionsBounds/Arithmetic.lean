/-! The integer facts behind the four symbolic boxes of `taclets/Expressions.sol`
(`Solidity/Taclets/Remaining/ExpressionsBounds.lean`): the bounds of a truncated quotient of
operands of opposite signs, of a right shift, and the powers at a literal exponent. -/

namespace Solidity.Taclets.ExpressionsBounds

/-- A nonpositive dividend over a positive divisor: the quotient lies between it and `0`. -/
theorem tdiv_bounds_nonpos_pos {x y : Int} (hx : x ≤ 0) (hy : 0 < y) :
    x ≤ x.tdiv y ∧ x.tdiv y ≤ 0 := by
  have h : x.tdiv y = -((-x) / y) := by
    rw [← Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -x by omega), Int.neg_tdiv, Int.neg_neg]
  have hle := Int.ediv_le_self y (show 0 ≤ -x by omega)
  have hge := Int.ediv_nonneg (show 0 ≤ -x by omega) (Int.le_of_lt hy)
  omega

/-- A nonnegative dividend over a negative divisor: the quotient lies between its negation
and `0`. -/
theorem tdiv_bounds_nonneg_neg {x y : Int} (hx : 0 ≤ x) (hy : y < 0) :
    -x ≤ x.tdiv y ∧ x.tdiv y ≤ 0 := by
  have h := tdiv_bounds_nonpos_pos (x := -x) (y := -y) (by omega) (by omega)
  rwa [Int.neg_tdiv_neg] at h

/-- A right shift does not increase a nonnegative value. -/
theorem shiftRight_le {x : Int} (hx : 0 ≤ x) (n : Nat) : x / 2 ^ n ≤ x :=
  Int.ediv_le_self _ hx

/-- `x ** 0`, the exponent as the evaluator reads it. -/
theorem pow_lit_zero (x : Int) : x ^ Int.toNat 0 = 1 := Int.pow_zero x

/-- `x ** 1`. -/
theorem pow_lit_one (x : Int) : x ^ Int.toNat 1 = x := by
  rw [show Int.toNat 1 = 0 + 1 from rfl, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- `x ** 2`. -/
theorem pow_lit_two (x : Int) : x ^ Int.toNat 2 = x * x := by
  rw [show Int.toNat 2 = 0 + 1 + 1 from rfl, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

end Solidity.Taclets.ExpressionsBounds

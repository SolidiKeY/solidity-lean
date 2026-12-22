import Solidity.Solkey.Taclets.Expressions
import Solidity.Taclets.Remaining.ExpressionsBounds.Arithmetic

/-! The four symbolic boxes of `taclets/Expressions.sol` that `sol_close` leaves open
(`Solidity/Taclets/Expressions/Report.lean`), derived by `⊢`: the strategy walks the program,
each leaf is read in an arbitrary state by the closer's own passes, and the arithmetic is
`ExpressionsBounds/Arithmetic.lean`'s. -/

open Solidity Solidity.Taclets.ExpressionsBounds
open scoped Scoped

/-- `require(x <= -1 && y >= 1); int q = x / y; assert(x <= q && q <= 0);` -/
theorem Solkey.Taclets.Expressions.signedDivisionNegativeDividendBounds.proved :
    ⊢ Solkey.Taclets.Expressions.signedDivisionNegativeDividendBounds.problem := by
  sol_prove (steps := 128)
  all_goals
    sol_leaf
    sol_close_unwrap
    intro σ
    sol_close_eval
    sol_close_landed
    intros
    grind [tdiv_bounds_nonpos_pos]

/-- `require(x >= 0 && y <= -1); int q = x / y; assert(-x <= q && q <= 0);` -/
theorem Solkey.Taclets.Expressions.signedDivisionNegativeDivisorBounds.proved :
    ⊢ Solkey.Taclets.Expressions.signedDivisionNegativeDivisorBounds.problem := by
  sol_prove (steps := 128)
  all_goals
    sol_leaf
    sol_close_unwrap
    intro σ
    sol_close_eval
    sol_close_landed
    intros
    grind [tdiv_bounds_nonneg_neg]

/-- `require(x <= 10); assert(x ** 0 == 1 && x ** 1 == x && x ** 2 == x * x);`: the powers
are read with the evaluation, so each comparison folds where it is met. -/
theorem Solkey.Taclets.Expressions.powerSymbolicBase.proved :
    ⊢ Solkey.Taclets.Expressions.powerSymbolicBase.problem := by
  sol_prove (steps := 128)
  all_goals
    sol_leaf
    sol_close_unwrap
    intro σ
    simp (config := { maxSteps := 400000 }) only
      [close_rw_s, pow_lit_zero, pow_lit_one, pow_lit_two]

/-- `require(x <= 100 && n < 8); uint y = 1 << n; y = x >> n; assert(y <= x);` -/
theorem Solkey.Taclets.Expressions.shiftSymbolicAmount.proved :
    ⊢ Solkey.Taclets.Expressions.shiftSymbolicAmount.problem := by
  sol_prove (steps := 128)
  sol_leaf
  sol_close_unwrap
  intro σ
  sol_close_eval
  sol_close_landed
  intros
  rw [if_pos (by omega)]
  exact shiftRight_le (by omega) _

/--
info: 'Solkey.Taclets.Expressions.signedDivisionNegativeDividendBounds.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Expressions.signedDivisionNegativeDividendBounds.proved

/--
info: 'Solkey.Taclets.Expressions.signedDivisionNegativeDivisorBounds.proved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Solkey.Taclets.Expressions.signedDivisionNegativeDivisorBounds.proved

/-- info: 'Solkey.Taclets.Expressions.powerSymbolicBase.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.Expressions.powerSymbolicBase.proved

/-- info: 'Solkey.Taclets.Expressions.shiftSymbolicAmount.proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solkey.Taclets.Expressions.shiftSymbolicAmount.proved

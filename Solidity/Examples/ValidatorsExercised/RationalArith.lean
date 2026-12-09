import Solidity.Correctness.Frontend.ValidatorsExercised.RationalArith
/-! Kernel controls for the rational arithmetic clauses: zero denominators, negative operands,
`Q.pow` at the 4096-bit bound, negative exponents, and the word-for-word fit of the seven theorems
into `RationalChecks`. -/
namespace Solidity.Examples.ValidatorsExercised.RationalArith
open Solidity.Frontend Solidity.Frontend.ValidatorsExercised Solidity.Interfaces.FrontendValidation
/-- Numerator and denominator of an optional result (`Q` has no decidable equality). -/
def view (o : Option Q) : Option (Int × Nat) := o.map fun q => (q.num, q.den)

/-! Zero denominators: refused by `make` and `div`, and by every operation on a zero-denominator operand. -/
theorem make_zero_den : view (Q.make 1 0) = none ∧ view (Q.make 0 0) = none := by decide
theorem div_zero : view (Q.div (Q.ofInt 5) (Q.ofInt 0)) = none := by decide
theorem zero_den_operand : view (Q.add ⟨1, 0⟩ (Q.ofInt 1)) = none ∧ view (Q.sub (Q.ofInt 1) ⟨1, 0⟩) = none ∧
    view (Q.mul ⟨1, 0⟩ ⟨1, 0⟩) = none := by decide
/-- `Q.div` does accept a zero-denominator dividend: the clause is stated for it too. -/
theorem div_zero_den_dividend : view (Q.div ⟨1, 0⟩ (Q.ofInt 2)) = none ∧ view (Q.div (Q.ofInt 2) ⟨1, 0⟩) = some (0, 1) := by decide

/-! Negative operands: the sign moves to the numerator and the result is reduced. -/
theorem make_negative : view (Q.make 6 (-4)) = some (-3, 2) ∧ view (Q.make (-6) (-4)) = some (3, 2) ∧
    view (Q.make (-6) 4) = some (-3, 2) ∧ view (Q.make 0 (-7)) = some (0, 1) := by decide
theorem arith_negative : view (Q.add ⟨-1, 2⟩ ⟨1, 3⟩) = some (-1, 6) ∧ view (Q.sub ⟨1, 3⟩ ⟨1, 2⟩) = some (-1, 6) ∧
    view (Q.mul ⟨-2, 3⟩ ⟨-3, 4⟩) = some (1, 2) ∧ view (Q.div ⟨1, 2⟩ ⟨-3, 4⟩) = some (-2, 3) := by decide
theorem int_controls : Q.int? ⟨-7, 1⟩ = some (-7) ∧ Q.int? ⟨-7, 2⟩ = none ∧ Q.int? ⟨4, 2⟩ = none := by decide

/-! `Q.pow` at the bound: base `2` has two bits, so exponent 2048 is the last accepted one, in both
directions; `±1` and `0` are never refused; a fractional exponent always is. -/
theorem pow_at_bound : view (Q.pow (Q.ofInt 2) (Q.ofInt 2048)) = some (2 ^ 2048, 1) ∧
    view (Q.pow (Q.ofInt 2) (Q.ofInt (-2048))) = some (1, 2 ^ 2048) := by decide +kernel
theorem pow_past_bound : view (Q.pow (Q.ofInt 2) (Q.ofInt 2049)) = none ∧
    view (Q.pow (Q.ofInt 2) (Q.ofInt (-2049))) = none ∧ view (Q.pow ⟨1, 2⟩ (Q.ofInt 2049)) = none ∧
    view (Q.pow (Q.ofInt (-3)) (Q.ofInt 2049)) = none := by decide
theorem pow_unbounded_units : view (Q.pow (Q.ofInt 1) (Q.ofInt 1000000)) = some (1, 1) ∧
    view (Q.pow (Q.ofInt (-1)) (Q.ofInt 1000001)) = some (-1, 1) ∧
    view (Q.pow (Q.ofInt (-1)) (Q.ofInt (-1000000))) = some (1, 1) ∧
    view (Q.pow (Q.ofInt 0) (Q.ofInt 1000000)) = some (0, 1) ∧
    view (Q.pow (Q.ofInt 7) (Q.ofInt 0)) = some (1, 1) := by decide
theorem pow_fractional_exponent : view (Q.pow (Q.ofInt 4) ⟨1, 2⟩) = none ∧ view (Q.pow (Q.ofInt 1) ⟨2, 2⟩) = none := by decide

/-! Negative exponents: the reciprocal power, reduced, sign in the numerator; zero is handled first. -/
theorem pow_negative_exponent : view (Q.pow ⟨2, 3⟩ (Q.ofInt (-2))) = some (9, 4) ∧
    view (Q.pow (Q.ofInt (-2)) (Q.ofInt (-3))) = some (-1, 8) ∧
    view (Q.pow ⟨-2, 3⟩ (Q.ofInt (-2))) = some (9, 4) ∧
    view (Q.pow (Q.ofInt 0) (Q.ofInt (-1))) = some (0, 1) ∧
    view (Q.pow ⟨2, 4⟩ (Q.ofInt (-1))) = some (2, 1) ∧
    view (Q.pow ⟨3, 0⟩ (Q.ofInt (-2))) = some (0, 1) := by decide

/-- The seven theorems are the interface clauses word for word: they fill clauses 1-6 and 8 of
`RationalChecks`, leaving clause 7 and clause 9 to their own lanes. -/
theorem fits_rationalChecks (h : RationalChecks) : RationalChecks :=
  ⟨rational_make, rational_add, rational_sub, rational_mul, rational_div, rational_int,
    h.2.2.2.2.2.2.1, rational_pow, h.2.2.2.2.2.2.2.2⟩

/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_make' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_make
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_add
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_sub
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_mul
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_div
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_int
/-- info: 'Solidity.Frontend.ValidatorsExercised.rational_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rational_pow
end Solidity.Examples.ValidatorsExercised.RationalArith

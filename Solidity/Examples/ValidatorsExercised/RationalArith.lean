import Solidity.Correctness.Frontend.ValidatorsExercised.RationalArith
/-! Kernel controls for the rational arithmetic clauses: zero denominators, negative operands,
`Q.pow` at the 4096-bit bound, negative exponents, and the assembly of `RationalChecks` from the seven
theorems and its two remaining clauses. -/
namespace Solidity.Examples.ValidatorsExercised.RationalArith
open Solidity.Frontend Solidity.Frontend.ValidatorsExercised Solidity.Interfaces.FrontendValidation
/-- Numerator and denominator of an optional result (`Q` has no decidable equality). -/
def view (o : Option Q) : Option (Int × Nat) := o.map fun q => (q.num, q.den)

/-! Zero denominators: `make` refuses a zero denominator and `div` a zero divisor; `add`, `sub` and `mul`
refuse a zero-denominator operand. -/
theorem make_zero_den : view (Q.make 1 0) = none ∧ view (Q.make 0 0) = none := by decide
theorem div_zero : view (Q.div (Q.ofInt 5) (Q.ofInt 0)) = none := by decide
theorem zero_den_operand : view (Q.add ⟨1, 0⟩ (Q.ofInt 1)) = none ∧ view (Q.sub (Q.ofInt 1) ⟨1, 0⟩) = none ∧
    view (Q.mul ⟨1, 0⟩ ⟨1, 0⟩) = none := by decide
/-- `Q.div` refuses a zero-denominator dividend but accepts a zero-denominator divisor (the result is
`0`): the clause is stated for such operands too. -/
theorem div_zero_den_operand : view (Q.div ⟨1, 0⟩ (Q.ofInt 2)) = none ∧ view (Q.div (Q.ofInt 2) ⟨1, 0⟩) = some (0, 1) := by decide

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

/-- Assembly: the seven theorems are the interface clauses word for word, so `RationalChecks` follows
from its two remaining clauses, 7 (`constVal`) and 9 (`parseRational`), taken here as hypotheses. -/
theorem rationalChecks_of_rest (h7 : ∀ j q, constVal j = some q → Canonical q)
    (h9 : ∀ s q, parseRational s = some q → Canonical q ∧ 0 ≤ q.num ∧
      let t := s.replace "_" "";
      if t.startsWith "0x" || t.startsWith "0X" then
        ∃ ds : List Nat, ds.length = (t.toList.drop 2).length ∧ (∀ (c : Char) (d : Nat), (c, d) ∈ List.zip (t.toList.drop 2) ds →
          d < 16 ∧ ((d < 10 ∧ c.toNat = 48 + d) ∨ (10 ≤ d ∧ (c.toNat = 87 + d ∨ c.toNat = 55 + d)))) ∧
          q.den = 1 ∧ q.num = (ds.foldl (fun n d => n * 16 + d) 0 : Nat) else
        ∃ m i f : String, ∃ e : Int, ∃ n : Nat,
          (((t.replace "E" "e").splitOn "e" = [m] ∧ e = 0) ∨ ∃ x, (t.replace "E" "e").splitOn "e" = [m, x] ∧
            (if x.startsWith "-" then (x.drop 1).toNat?.map (fun n => -(n : Int)) else x.toInt?) = some e) ∧
          (m.splitOn "." = [i] ∧ f = "" ∨ m.splitOn "." = [i, f]) ∧ (i ++ f) ≠ "" ∧ (i ++ f).toNat? = some n ∧ (n = 0 ∨ e.natAbs ≤ 4096) ∧
          q.num * (10 : Int) ^ (f.length + if e < 0 then e.natAbs else 0) = (n : Int) * 10 ^ (if e < 0 then 0 else e.natAbs) * q.den) :
    RationalChecks :=
  ⟨rational_make, rational_add, rational_sub, rational_mul, rational_div, rational_int,
    h7, rational_pow, h9⟩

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

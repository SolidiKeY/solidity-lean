import Solidity.Calculus.SpecUnbounded
import Solidity.Examples.Tactics.SpecArithReading

/-!
# Controls for the opt-in KeY `int` reading of `ensures` clauses

`spec_int!{ f }` (`Calculus/SpecUnbounded.lean`) reads the `ensures` of `f`
over KeY's unbounded `int`, as SolKey's `SpecCompiler` does; `spec!{ f }`
keeps Lean's checked reading.  The controls are SolKey's `OZMath.sol`
(pin `8f0bb7a5`, `Examples/Benchmark/SolkeyOz/OZMath.lean`) at the clauses
`Examples/Tactics/SpecArithReading.lean` refutes under the checked reading:

| function | `spec!{ f }` (checked) | `spec_int!{ f }` (KeY `int`) |
|---|---|---|
| `ceilDiv` | refuted (`ceilDiv_checked_refuted`) | proved (`ceilDiv_int_valid`) |
| `average` | refuted (`average_checked_refuted`) | proved (`average_int_valid`) |
| `tryAdd` | proved (`tryAdd_checked_valid`) | proved (`tryAdd_int_valid`) |
| `sdiv` (`-7 / 2 == -4`) | refuted (`sdiv_checked_refuted`) | clause `1` marked: proved (`sdiv_int_valid`) |

The bodies run as before, checked: only the marked clauses change reading.
`sdiv`'s marked clause is of literals: an `int256` leaf does not widen, so no
signed variable is read under the marker.  `zeroDiv` pins KeY's zero divisor
(`div(a, 0)` is one unspecified integer), `gdiv` a divisor that is no numeral.
The three leaf lemmas (`add_eq_and_xor`, `average_fact` and the quotient
bounds inside `ceilDiv_int_valid`) are what `sol_spec_close` lacks; their
place is `Calculus/Close.lean`, outside this step's scope.
-/

namespace Solidity.Examples.Tactics.SpecUnbounded

open Solidity.Tools
open Solidity.Examples.Tactics.SpecArithReading
open Solidity.Examples.Benchmark.SolkeyOz.OZMath (OZMath)

/-- `a + b = 2 * (a & b) + (a ^ b)`: a sum is its carries and its carry-less sum. -/
theorem add_eq_and_xor (a b : Nat) : a + b = 2 * (a &&& b) + (a ^^^ b) := by
  induction a using Nat.strongRecOn generalizing b with
  | _ a ih =>
    by_cases h : a = 0
    · subst h; simp
    · have := ih (a / 2) (by omega) (b / 2)
      rw [← Nat.and_div_two, ← Nat.xor_div_two] at this
      have h1 := Nat.and_mod_two_eq_one (a := a) (b := b)
      have h2 := Nat.xor_mod_two_eq_one (a := a) (b := b)
      omega

/-- `average`'s leaf: `(x & y) + (x ^ y) / 2` is the Euclidean quotient of `x + y` by `2`. -/
theorem average_fact (x y v : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ x + y - v * 2)
    (h1 : x + y - v * 2 < 2) :
    Semantics.uintBitwise (· &&& ·) x y + (Semantics.uintBitwise (· ^^^ ·) x y).tdiv 2 = v := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
  have := add_eq_and_xor a b
  simp only [Semantics.uintBitwise_natCast]
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

section
local instance : InContract := ⟨OZMath⟩
open scoped Scoped

/-- With no clause marked, the obligation is `spec!{ f }`'s: nothing existing changes. -/
example : spec_int!{ ceilDiv | } = spec!{ ceilDiv } := rfl

/-! ## `tryAdd`: the same under both readings -/

/-- `requires a >= 0 && b >= 0; ensures success -> r == a + b;
ensures !success -> r == 0; function tryAdd(uint256 a, uint256 b) … returns
(bool success, uint256 r) { unchecked { uint256 c = a + b; if (c < a) { return
(false, 0); } return (true, c); } }`: proved with both `ensures` over KeY `int`,
as it is under the checked reading (`tryAdd_checked_valid`). -/
theorem tryAdd_int_valid : ⊢ spec_int!{ tryAdd } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_close

/-! ## `average`, `ceilDiv`: refuted checked, proved over KeY `int` -/

/-- `requires a >= 0 && b >= 0; ensures r == (a + b) / 2;
function average(uint256 a, uint256 b) … { return (a & b) + (a ^ b) / 2; }`:
proved with the clause over KeY `int`, `a + b` unbounded and `/` KeY's `div`. -/
theorem average_int_valid : ⊢ spec_int!{ average } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_prep
  apply average_fact <;> assumption

/-- The unmarked clause keeps its refutation (at `a = b = 2²⁵⁶ - 1`). -/
theorem average_checked_refuted' : ¬ Fml.Valid spec!{ average } := average_checked_refuted

/-- `requires a >= 0 && b > 0; ensures a == 0 -> r == 0;
ensures a > 0 -> r * b >= a && (r - 1) * b < a;
function ceilDiv(uint256 a, uint256 b) … { if (b == 0) { return a / b; }
return a == 0 ? 0 : (a - 1) / b + 1; }`: proved with both clauses over KeY
`int`, where `r * b` does not overflow. -/
theorem ceilDiv_int_valid : ⊢ spec_int!{ ceilDiv } := by
  sol_prove (steps := 128)
  all_goals sol_leaf
  all_goals sol_spec_prep
  all_goals rename_i a _ _ b _ _ _ _ _ hb _ _ _ _ _ _ _ _ _ _ _ _ n _ _ hbody _ _
  all_goals simp only [Bool.cond_eq_ite, decide_eq_true_eq] at hbody
  all_goals (repeat' split at hbody)
  all_goals try omega
  · have hval := congrArg (Option.map (·.val)) hbody
    simp only [Option.map_some, Option.some.injEq] at hval
    omega
  all_goals
    have hq : (a - 1).tdiv b = (a - 1) / b := Int.tdiv_eq_ediv_of_nonneg (by omega)
    have h1 := Int.mul_ediv_add_emod (a - 1) b
    have h2 := Int.emod_nonneg (a - 1) (show b ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (a - 1) hb
    have h4 : 0 ≤ (a - 1) / b := Int.ediv_nonneg (by omega) (by omega)
    have h5 : (a - 1) / b ≤ a - 1 := Int.ediv_le_self _ (by omega)
    rw [Int.mul_comm] at h1
    have e1 : 0 ≤ a - 1 ∧ a - 1 < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e2 : 0 ≤ (a - 1) / b ∧ (a - 1) / b < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e3 : 0 ≤ (a - 1) / b + 1 ∧ (a - 1) / b + 1 < Semantics.uintBound := by
      simp only [Semantics.uintBound]; omega
    have e4 : 0 ≤ (a - 1) / b + 1 ∧ (a - 1) / b + 1 <
        115792089237316195423570985008687907853269984665640564039457584007913129639936 := by omega
    simp only [Option.bind_some, CloseS.ofInt?_uint, CloseS.uintOf_val', e1, and_self, if_true, hq, e2,
      e4]
      at hbody
    have hval := congrArg (Option.map (·.val)) hbody
    simp only [Option.map_some, Option.some.injEq, CloseS.uintOf_val', e3, and_self,
      if_true] at hval
    subst hval
    simp only [Int.add_mul, Int.add_sub_cancel]
    omega

/-- The unmarked clauses keep their refutation (at `a = 2²⁵⁶ - 1`, `b = 2`). -/
theorem ceilDiv_checked_refuted' : ¬ Fml.Valid spec!{ ceilDiv } := ceilDiv_checked_refuted
end

/-! ## Signed division and a zero divisor -/

/-- The signed and zero-divisor controls. -/
def Controls : Contract := contract!{
  requires a == -7 && b == 2;
  ensures r == -3;
  ensures -7 / 2 == -4 && -7 % 2 == 1;
  function sdiv(int256 a, int256 b) public pure returns (int256 r) { return a / b; }
  ensures a / 0 == a / 0 && a % 0 == a;
  function zeroDiv(uint256 a) public pure returns (uint256 r) { return a; }
  ensures 7 / -2 == -3 && 7 % -2 == 1;
  ensures a / b * b <= a && (b != 0 -> a < a / b * b + b);
  function gdiv(uint256 a, uint256 b) public pure returns (uint256 r) { return a; }
  ensures a / 0 == 0;
  function zeroDivFixed(uint256 a) public pure returns (uint256 r) { return a; }
}

local instance : InContract := ⟨Controls⟩
open scoped Scoped

/-- `Controls` has no state variables. -/
def start' : State Controls [] := Cand.tstate Controls { st := .nil, args := [] }

/-- `requires a == -7 && b == 2; ensures r == -3;
ensures -7 / 2 == -4 && -7 % 2 == 1;
function sdiv(int256 a, int256 b) … returns (int256 r) { return a / b; }`:
with only the second clause marked (position `1`; `r` is an `int256`, which
does not widen) the obligation is proved.  The body truncates, `r == -3`
(checked clause `0`); KeY's `div`, `mod` are Euclidean, `-4` and `1`. -/
theorem sdiv_int_valid : ⊢ spec_int!{ sdiv | 1 } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_close

/-! Marking every clause of `sdiv` is refused, not read another way (`r` is an
`int256`), and so is a position `sdiv` has no clause at. -/

/-- info: "`result` is a int: only a `uint` widens to a KeY `int` (`Op1.toInt`)" -/
#guard_msgs in #eval match Calculus.SpecUnbounded.specObligationZ Controls "sdiv" with
  | .error e => e
  | .ok _ => "read"
/-- info: "sdiv has no `ensures` at position 2" -/
#guard_msgs in #eval match Calculus.SpecUnbounded.specObligationZ Controls "sdiv" (some [2]) with
  | .error e => e
  | .ok _ => "read"

/-- Unmarked, the second clause is false: checked `-7 / 2` is `-3`, `-7 % 2` is `-1`. -/
theorem sdiv_checked_refuted : ¬ Fml.Valid spec!{ sdiv } :=
  not_valid_of_evalArith (poolDom [])
    [(.user "a", .int (PrimTy.ofIntD .int (-7))), (.user "b", .int (PrimTy.ofIntD .int 2))]
    start' (by decide +kernel)

/-- `ensures a / 0 == a / 0 && a % 0 == a;
function zeroDiv(uint256 a) … returns (uint256 r) { return a; }`: KeY's
`div(a, 0)` is one unspecified integer (`div` is a function, `div_axiom` says
nothing of it), and `mod(a, 0)` is `a - div(a, 0) * 0`, `a` (`mod_axiom`). -/
theorem zeroDiv_int_valid : ⊢ spec_int!{ zeroDiv } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_close

/-- `ensures 7 / -2 == -3 && 7 % -2 == 1;
ensures a / b * b <= a && (b != 0 -> a < a / b * b + b);
function gdiv(uint256 a, uint256 b) … returns (uint256 r) { return a; }`: a
negative divisor (Euclidean: the checked `7 / -2` also is `-3`, `7 % -2` is `1`)
and a variable one, `div_axiom`'s fact under `b != 0`; at `b == 0` the first
conjunct holds of every `div(a, 0)`. -/
theorem gdiv_int_valid : ⊢ spec_int!{ gdiv } := by
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_close

/-- `ensures a / 0 == 0; function zeroDivFixed(uint256 a) … { return a; }`:
no value of `div(a, 0)` is given, so the clause is refuted (at `div(0, 0) = 1`). -/
theorem zeroDivFixed_int_refuted : ¬ Fml.Valid spec_int!{ zeroDivFixed } :=
  not_valid_of_evalArith (poolDom [1]) [(.user "a", .uint (PrimTy.ofIntD .uint 0))] start'
    (by decide +kernel)

/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.tryAdd_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tryAdd_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.average_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms average_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.ceilDiv_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ceilDiv_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.sdiv_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sdiv_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.sdiv_checked_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sdiv_checked_refuted
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.zeroDiv_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeroDiv_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.gdiv_int_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gdiv_int_valid
/-- info: 'Solidity.Examples.Tactics.SpecUnbounded.zeroDivFixed_int_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms zeroDivFixed_int_refuted

end Solidity.Examples.Tactics.SpecUnbounded

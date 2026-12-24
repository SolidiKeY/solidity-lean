import Solidity.Examples.Stress.DoubleEndedQueue.Wrap
import Solidity.Tools.Counterexample

/-!
# DoubleEndedQueue: what the verifier refused or could not close

The blockers the contract met, on the smallest contract that shows each.  Two are
stated elsewhere: that an obligation is a box (`Reverts.lean`), and that the
general bound of `at` exceeds the default heartbeats (`Views.lean`).
-/
namespace Solidity.Examples.Stress.DoubleEndedQueue.Gaps
open scoped Scoped

/-- One `unchecked` increment, with the range of `x` as an invariant. -/
def Ranged : Contract := contract!{
  int128 x;
  invariant x >= -170141183460469231731687303715884105728 &&
    x <= 170141183460469231731687303715884105727;
  ensures \old(x) < 170141183460469231731687303715884105727 -> x == \old(x) + 1;
  function inc() external { unchecked { x = x + 1; } }
}

/-- **A wrapping `int128` in a goal.**  `inc();` adds one below the maximum.
`sol_prove` leaves the goal open; `deque_prove` closes it. -/
theorem ranged_inc : ⊢ spec[Ranged]{ inc } := by
  fail_if_success (sol_prove; done)
  deque_prove

/-- The same contract without the invariant. -/
def Unranged : Contract := contract!{
  int128 x;
  ensures \old(x) < 170141183460469231731687303715884105727 -> x == \old(x) + 1;
  function inc() external { unchecked { x = x + 1; } }
}

/-- **The range of an `int128` state variable.**  The layout premises
(`layoutFmls`) give it the range of an `int256`, where the clause on `inc();` is
false: hence the two invariants of the contract. -/
theorem unranged_inc_refuted : ¬ (⊢ spec[Unranged]{ inc }) := by sol_refute

/-- **Funds sent to a call that is not payable.**  Solidity reverts; the model has no
such check at a call, and `spec!{ … }` assumes `msg.value = 0`. -/
theorem paid_inc_commits : ⊢ dl[Unranged]{ (msg.value = 5 ∧ x = 0) → ⟨ inc(); ⟩ true } := by
  sol_prove

/-- `get(index)` reads `index` steps after `b`; its clause adds a `uint` to an `int`. -/
def Mixed : Contract := contract!{
  int128 b;
  mapping(int128 => bytes32) d;
  ensures \result == d[b + index];
  function get(uint256 index) external view returns (bytes32) {
    unchecked { return d[b + int128(uint128(index))]; }
  }
}

-- **Conversions in a clause**: the sum is refused, and no conversion can be written.
#guard match specObligation Mixed "get" with
  | .error e => e == "operands of + of types int and uint"
  | .ok _ => false

open Lean Elab Command in
/-- Whether `s` parses in the category `cat`. -/
def parses (cat : Lean.Name) (s : String) : CommandElabM Bool := do
  return (Parser.runParserCategory (← getEnv) cat s).isOk

/-- info: (false, true) -/
#guard_msgs in
#eval return (← parses `spec_expr "int256(index)", ← parses `spec_expr "b + index")

-- **A function named by a Lean keyword** has an obligation only under `«…»`.
/-- info: (false, true) -/
#guard_msgs in
#eval return (← parses `term "spec!{ at }", ← parses `term "spec!{ «at» }")

end Solidity.Examples.Stress.DoubleEndedQueue.Gaps

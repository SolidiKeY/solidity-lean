import Solidity.Examples.Benchmark.FixedPoint.WadMath
import Solidity.Calculus.LeafExport.Div

/-!
# WAD mul/div leaves closed as plain Lean goals

`Examples/Benchmark/FixedPoint/WadMath.lean` leaves `mulDivDown`, `mulDivUp`,
`wDivDown` and `wDivUp` unknown: the leaf bounds a quotient of a product by a
symbolic divisor, outside the closer's fragment.  `sol_export`
(`Calculus/LeafExport/Tactic.lean`) reads each leaf as a goal over `Int`
(the arguments, the checked product and its truncated quotient).
`sol_div_plain` (`Calculus/LeafExport/Div.lean`) reads the quotient
through `Int.ediv` facts (`a / b * b + a % b = a`, `0 ≤ a % b < b`) and
closes each conjunct by `omega`.  Back to the calculus through
`sol_leaf_keep` (`Proves.closeValid`, that is `Proves.closeHolds`).
Every clause is kept exactly.
-/
namespace Solidity.Examples.Benchmark.LeafExport.WadMath

open Solidity.Examples.Benchmark.FixedPoint.WadMath

local instance : InContract := ⟨WadMath⟩
open scoped Scoped

/-- `mulDivDown`'s walk, its leaves handed back. -/
def mulDivDownLeaves : (L : Prop) ×' (L → ⊢ mulDivDown_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `mulDivDown`'s leaf, exported: the quotient of the checked product bounded by
its division facts, under the leaf's range premises. -/
theorem mulDivDown_leaf : mulDivDownLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_div_plain

/-- `mulDivDown`, rounded down, every clause:
```solidity
ensures \result * d <= x * y;
ensures x * y - \result * d < d;
function mulDivDown(uint256 x, uint256 y, uint256 d) public pure returns (uint256) {
  return (x * y) / d;
}
``` -/
theorem mulDivDown_proved : ⊢ mulDivDown_obligation := mulDivDownLeaves.2 mulDivDown_leaf

/-- `mulDivUp`'s walk, its leaves handed back. -/
def mulDivUpLeaves : (L : Prop) ×' (L → ⊢ mulDivUp_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `mulDivUp`'s leaf, exported: the quotient of the checked product bounded by
its division facts, under the leaf's range premises. -/
theorem mulDivUp_leaf : mulDivUpLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_div_plain

/-- `mulDivUp`, rounded up, every clause:
```solidity
ensures \result == 0 -> x * y == 0;
ensures \result > 0 -> (\result - 1) * d < x * y && x * y - (\result - 1) * d <= d;
function mulDivUp(uint256 x, uint256 y, uint256 d) public pure returns (uint256) {
  return (x * y + (d - 1)) / d;
}
``` -/
theorem mulDivUp_proved : ⊢ mulDivUp_obligation := mulDivUpLeaves.2 mulDivUp_leaf

/-- `wDivDown`'s walk, its leaves handed back. -/
def wDivDownLeaves : (L : Prop) ×' (L → ⊢ wDivDown_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `wDivDown`'s leaf, exported: the quotient of the checked product bounded by
its division facts, under the leaf's range premises. -/
theorem wDivDown_leaf : wDivDownLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_div_plain

/-- `wDivDown`, rounded down, every clause:
```solidity
ensures \result * y <= x * 1000000000000000000;
ensures x * 1000000000000000000 - \result * y < y;
function wDivDown(uint256 x, uint256 y) public pure returns (uint256) {
  return mulDivDown(x, 1000000000000000000, y);
}
``` -/
theorem wDivDown_proved : ⊢ wDivDown_obligation := wDivDownLeaves.2 wDivDown_leaf

/-- `wDivUp`'s walk, its leaves handed back. -/
def wDivUpLeaves : (L : Prop) ×' (L → ⊢ wDivUp_obligation) := by
  apply PSigma.mk; intro l
  sol_prove
  all_goals (sol_leaf_keep; exact l)

/-- `wDivUp`'s leaf, exported: the quotient of the checked product bounded by
its division facts, under the leaf's range premises. -/
theorem wDivUp_leaf : wDivUpLeaves.1 := by
  show Fml.Valid _
  sol_export
  sol_div_plain

/-- `wDivUp`, rounded up, every clause:
```solidity
ensures \result == 0 -> x * 1000000000000000000 == 0;
ensures \result > 0 -> (\result - 1) * y < x * 1000000000000000000 && x * 1000000000000000000 - (\result - 1) * y <= y;
function wDivUp(uint256 x, uint256 y) public pure returns (uint256) {
  return mulDivUp(x, 1000000000000000000, y);
}
``` -/
theorem wDivUp_proved : ⊢ wDivUp_obligation := wDivUpLeaves.2 wDivUp_leaf

end Solidity.Examples.Benchmark.LeafExport.WadMath

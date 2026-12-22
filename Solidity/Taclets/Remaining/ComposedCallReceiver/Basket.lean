import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `basketRefWithEffect().items.pop`, and the end, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(basketA.items.length == 1)` -/
theorem tail2_valid : Fml.Valid (.imp threeRows tail2) := by
  sol_decide

/-- `assert(basketA.items[0] == 9)` -/
theorem tail1_valid : Fml.Valid (.imp threeRows tail1) := by
  sol_decide

/-- The end: every statement returns. -/
theorem tail0_valid : Fml.Valid (.imp threeRows tail0) := by
  sol_decide

end Solidity.Taclets.Remaining.ComposedCallReceiver

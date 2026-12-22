import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `matrixRefWithEffect()[i++].pop`, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(i == 1)` -/
theorem tail8_valid : Fml.Valid (.imp threeRows tail8) := by
  sol_decide

/-- `assert(matrix.length == 1)` -/
theorem tail7_valid : Fml.Valid (.imp threeRows tail7) := by
  sol_decide

/-- `assert(matrix[0].length == 0)` -/
theorem tail6_valid : Fml.Valid (.imp threeRows tail6) := by
  sol_decide

end Solidity.Taclets.Remaining.ComposedCallReceiver

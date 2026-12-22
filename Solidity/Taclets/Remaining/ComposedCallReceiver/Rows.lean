import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `matrixRefWithEffect().push().pop`, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(matrix.length == 3)` -/
theorem tail5_valid : Fml.Valid (.imp threeRows tail5) := by
  sol_decide

/-- `assert(matrix[1].length == 0)` -/
theorem tail4_valid : Fml.Valid (.imp threeRows tail4) := by
  sol_decide

/-- `assert(matrix[2].length == 0)` -/
theorem tail3_valid : Fml.Valid (.imp threeRows tail3) := by
  sol_decide

end Solidity.Taclets.Remaining.ComposedCallReceiver

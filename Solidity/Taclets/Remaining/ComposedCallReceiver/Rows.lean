import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `matrixRefWithEffect().push().pop`, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(matrix.length == 3)` -/
theorem tail5_valid : Fml.Valid (.imp threeRows (tail 5)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- `assert(matrix[1].length == 0)` -/
theorem tail4_valid : Fml.Valid (.imp threeRows (tail 4)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- `assert(matrix[2].length == 0)` -/
theorem tail3_valid : Fml.Valid (.imp threeRows (tail 3)) :=
  Seq.checkCore_valid (by decide +kernel)

end Solidity.Taclets.Remaining.ComposedCallReceiver

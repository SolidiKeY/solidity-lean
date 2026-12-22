import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `matrixRefWithEffect()[i++].pop`, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(i == 1)` -/
theorem tail8_valid : Fml.Valid (.imp threeRows (tail 8)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- `assert(matrix.length == 1)` -/
theorem tail7_valid : Fml.Valid (.imp threeRows (tail 7)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- `assert(matrix[0].length == 0)` -/
theorem tail6_valid : Fml.Valid (.imp threeRows (tail 6)) :=
  Seq.checkCore_valid (by decide +kernel)

end Solidity.Taclets.Remaining.ComposedCallReceiver

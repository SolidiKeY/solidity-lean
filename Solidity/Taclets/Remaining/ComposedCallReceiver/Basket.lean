import Solidity.Taclets.Remaining.ComposedCallReceiver.Entry

/-! # The asserts after `basketRefWithEffect().items.pop`, and the end, from `threeRows` -/

namespace Solidity.Taclets.Remaining.ComposedCallReceiver

open Solidity

/-- `assert(basketA.items.length == 1)` -/
theorem tail2_valid : Fml.Valid (.imp threeRows (tail 2)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- `assert(basketA.items[0] == 9)` -/
theorem tail1_valid : Fml.Valid (.imp threeRows (tail 1)) :=
  Seq.checkCore_valid (by decide +kernel)

/-- The end: every statement returns. -/
theorem tail0_valid : Fml.Valid (.imp threeRows (tail 0)) :=
  Seq.checkCore_valid (by decide +kernel)

end Solidity.Taclets.Remaining.ComposedCallReceiver

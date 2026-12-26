import Solidity.Tools.Goal
import Solidity.Semantics.Surface.Lower

/-! The loop lowering of the typed surface layer, correct (v2, H11558 option B):
stated beside the frozen `lowerLoopsCorrect` (`Goals/Loops.lean`), which stays as it is.
It is about `XProg.lowerLoops`, not the raw `lowerLoops` the elaborator runs. -/

namespace Solidity.Goals

/-- **The typed loop lowering is correct, v2**: `XProg.lowerLoops` keeps the run. -/
@[goal Solidity.XProg.lowerLoops_correct "ss4e-surface-lower-assembly"]
def lowerLoopsCorrectV2 : Prop := Solidity.LowerLoopsCorrect

end Solidity.Goals

import Solidity.Semantics.Surface.LowerCorrect.Straight
import Solidity.Semantics.Surface.LowerCorrect.Sequence
import Solidity.Semantics.Surface.LowerCorrect.For
import Solidity.Semantics.Surface.LowerCorrect.DoWhile

namespace Solidity

/-- Whenever loop lowering succeeds, it preserves the run of the typed surface program. -/
theorem XProg.lowerLoops_correct : LowerLoopsCorrect :=
  XLower.lowerLoopsCorrect_of_cases fun C =>
    ⟨XLower.stmtCases C, XLower.seqCases C, XLower.forCase, XLower.doWhileCase C⟩

end Solidity

/-- info: 'Solidity.XProg.lowerLoops_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.XProg.lowerLoops_correct

import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
# Weighted elaborator measure

Reexports the weighted expression foundation and the Stmt-free narrowing
bounds. The concrete rank and its every-call decrease proof remain open.
-/

import Solidity.Calculus.RuleShapes
import Solidity.Calculus.PortedMemory

/-!
# The ported memory rows name real constructors

`RuleShapes.memoryOrigins` keys its rows by plain name literals, so that the
rule table does not import `PortedMemory` (and with it the soundness
development).  This leaf checks the other direction: the rows are exactly the
constructors of `PortedMemoryTaclet`, each once.
-/

namespace Solidity

#check_constructor_table PortedMemoryTaclet, RuleShapes.memoryOrigins.map Prod.fst

end Solidity

import Solidity.Calculus.RuleShapes
import Solidity.Calculus.PortedStorage

/-!
# The ported storage rows name real constructors

`RuleShapes.storageOrigins` keys its rows by plain name literals, so that the
rule table does not import `PortedStorage` (and with it the soundness
development).  This leaf checks the other direction: the rows are exactly the
constructors of `PortedStorage.StorageTaclet`, each once.
-/

namespace Solidity

#check_constructor_table PortedStorage.StorageTaclet, RuleShapes.storageOrigins.map Prod.fst

end Solidity

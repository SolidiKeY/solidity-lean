import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-! # An invariant nothing establishes: `get()` "returns 5" in a contract deployed with `4`

**Claim.** `invariant e;` is "assumed and owed" (`Calculus/SurfaceSpec.lean:48`): every function
may assume it because the deployment and every function establish it, so a contract whose
obligations are all proved keeps it, and a clause proved under it reads true of the contract.

**Culprit.** `Solidity/Calculus/SurfaceSpec.lean:659` ("the contract declares no constructor: an
implicit one has no obligation") with `:748` (`(if ctor then [] else inv) ++ reqs`: every
function assumes `I`).  The only obligation that owes `I` without assuming it is
`spec!{constructor}`, which a contract with an implicit constructor does not have, though its
initializers run (`Contract.inits`).  `#verify C` lists `C.funs` only (`Tools/Verify.lean:147`,
read, not run here), so it asks for no deployment either.  The error text states the refusal;
no doc says that the invariant is then assumed unestablished.

**Witness.** `a` is initialized to `4`, the invariant says `a == 5`, there is no constructor.
`spec!{get}`, "`get` returns `5`", is proved (`spec_get`) and is the contract's only obligation.
The deployment (the implicit constructor from the empty storage) followed by `get()` ends and
returns `4` (`deployed_get`, a diamond), as under solc.  Each theorem is true as stated; what is
false is the reading "every obligation of `K` is proved, so `get` returns `5`".

**Suggested fix.** Give an implicit constructor its obligation whenever the contract has an
invariant (`{storage := mtSt ‖ …} [ constructor(); ] I`), and have `#verify C` ask for it. -/

namespace Solidity.Examples.RedTeam.Calculus.SpecInvariantNoCtor

def K : Contract := contract!{
  uint a = 4;
  invariant a == 5;
  ensures \result == 5;
  function get() public returns (uint) { return a; }
}
local instance : InContract := ⟨K⟩
open scoped Scoped

/-- `get`'s clause "returns `5`" is proved, from the invariant it assumes. -/
theorem spec_get : ⊢ spec!{ get } := by sol_prove

/-- Deployed from the empty storage, the contract answers `4`: the run ends there. -/
theorem deployed_get :
    ⊢ dl!{ { storage := mtSt } ⟨ constructor(); uint r = get(); ⟩ r == 4 } := by sol_prove

end Solidity.Examples.RedTeam.Calculus.SpecInvariantNoCtor

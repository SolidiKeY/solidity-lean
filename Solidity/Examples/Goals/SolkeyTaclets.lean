import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.RequireAssert.Settled

/-! Pin for the plan goal `solkeyTacletsDerived`, with the conjunct derived so far. -/

namespace Solidity.Goals

/--
info: open Solidity.Goals.solkeyTacletsDerived ← Solidity.Taclets.solkey_taclets_derived plan st0-solkey-taclets-import
-/
#guard_msgs in
#roadmap_goal solkeyTacletsDerived

/-- `RequireAssert.sol`, the ninth conjunct, is settled with nothing refuted. -/
example : Solidity.Taclets.Settled Solkey.Taclets.RequireAssert.problems [] :=
  Solidity.Taclets.RequireAssert.settled

end Solidity.Goals

import Solidity.Tools.RefuteFirst.Data
import Solidity.Tools.RefuteFirst.GenTest

/-!
# The probes of committed data, on planted data
-/

namespace Solidity.Tools.RefuteFirst.DataTest

open Solidity EndCleanup GenTest

/-- info: [true, true, true, false, true, true, false] -/
#guard_msgs in
#eval [varies Change,
  -- either snapshot missing, then both there
  refutes (missing none (some 1) Eq), refutes (missing (some 1) (none : Option Nat) Eq),
  refutes (missing (some 1) (some 2) Eq),
  -- a gate that is missing, one that admits every change, and the right one
  refutes (gated none), refutes (gated (some fun _ => true)),
  refutes (gated (some fun c => decide c.SizeAdmitted))]

/-- info: [some 0, some 200] -/
#guard_msgs in
-- what is there but not searched is discarded, not held
#eval [held (missing (some 1) (some 2) Eq), held (gated (some fun c => decide c.SizeAdmitted))]

end Solidity.Tools.RefuteFirst.DataTest

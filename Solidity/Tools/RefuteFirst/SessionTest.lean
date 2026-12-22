import Solidity.Tools.RefuteFirst.Session

/-!
# The session probe: a planted disagreement, and a session that agrees
-/

namespace Solidity.Tools.RefuteFirst.SelfTest

open Solidity

/-- `contract C { uint x; function f() public { body } }`. -/
def one (body : List RawStmt) : Contract :=
  { vars := [("x", .prim .uint)], funs := [("f", plainFun body)] }

/-- `some true` for a mismatch, `some false` for agreement. -/
def verdict : ModelRes → Option Bool
  | .hit _ => some true
  | .held => some false
  | .discarded => none

/-- info: (some true, some false, none) -/
#guard_msgs in
#eval (verdict (Session.compare (one [.assert (.bool false)]) ["f"]),
  verdict (Session.compare (one [.assign (.name "x") (.num 1), .require (.bool false)]) ["f", "f"]),
  -- outside the accepted fragment, so nothing is claimed
  verdict (Session.compare (one [.delete (.name "x")]) ["f"]))

end Solidity.Tools.RefuteFirst.SelfTest

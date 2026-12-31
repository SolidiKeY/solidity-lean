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

/-- The outcomes of the two sessions, by what their events print. -/
def outcomes (C : Contract) (calls : List Name) : Option (List String × List String) :=
  (Session.sessions C calls).map fun (s, l) => (s.events.map Session.eventText, l.map Session.eventText)

/-- Two requests that succeed, the second only on what the first stored. -/
def stores : Contract := { vars := [("x", .prim .uint)], funs := [
  ("f", plainFun [.assign (.name "x") (.num 1)]),
  ("g", plainFun [.require (.binop .eqB (.name "x") (.num 1))])] }

/--
info: (some
    (["deploy: success [], created", "request [226, 23, 155, 142]: revert []", "request [38, 18, 31, 240]: success []",
        "request [226, 23, 155, 142]: success []"],
      ["deploy: success [], created", "request [226, 23, 155, 142]: revert []", "request [38, 18, 31, 240]: success []",
        "request [226, 23, 155, 142]: success []"]),
  some false)
-/
#guard_msgs in
#eval (outcomes stores ["g", "f", "g"], verdict (Session.compare stores ["g", "f", "g"]))

end Solidity.Tools.RefuteFirst.SelfTest

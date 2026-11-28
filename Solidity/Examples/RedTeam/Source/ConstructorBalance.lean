import Solidity.Examples.RedTeam.Source.Run

/-!
# `address(this).balance` in a constructor does not see the deployment's value

Claim: for the text below deployed with value 5 at an address without funds,
solc 0.8.30 (both pipelines) stores `a = 5`: the value is credited before the
creation code runs.  The source semantics stores `a = 0`, while `msg.value`
in the same constructor is 5 and the balance read by a later call is 5.

Culprit: `Solidity/Source/Eval.lean:1069-1071` (`.balance` reads the world
account only when it has code, and the external ledger otherwise) with
`Solidity/Source/Semantics.lean:161-176` (`deploy` credits the account and
gives it its code only after `construct`): during construction the system's
own account is read from the ledger of external accounts.  Suggested fix: read
the world account whenever the address is one the system has created (a
nonzero nonce, or the frame's own `this`), not only when its code is set.

This is a run of the source semantics, not a refutation of an endpoint
theorem.
-/

namespace Solidity.Examples.RedTeam.Source.ConstructorBalance
open Solidity.Roadmap (Pipeline)

def src (rhs : String) : String := "
contract C {
  uint public a;
  constructor() payable { a = " ++ rhs ++ "; }
  function bal() public returns (uint) { return address(this).balance; }
}"

/-- Deployed with value 5: what the constructor stored, then the balance. -/
def stored (p : Pipeline) (rhs : String) (n : Nat) : Bool :=
  run p (src rhs) "C" [⟨"a()", 0, []⟩, ⟨"bal()", 0, []⟩] 5 == some [.success [], ret n, ret 5]

-- solc: 5 under both pipelines
#guard stored .legacy "address(this).balance" 0
#guard stored .viaIR "address(this).balance" 0
-- agreement: the value itself
#guard stored .legacy "msg.value" 5

end Solidity.Examples.RedTeam.Source.ConstructorBalance

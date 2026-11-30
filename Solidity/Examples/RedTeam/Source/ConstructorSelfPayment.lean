import Solidity.Examples.RedTeam.Source.Run

/-!
# A payment to `address(this)` in a constructor destroys the amount

Claim: for the text below deployed with value 5, solc 0.8.30 (both
pipelines) leaves the contract with balance 5: during construction the
account has no code, so `transfer` and `send` to `address(this)` are value
transfers from the account to itself.  The source semantics leaves 3 after
`transfer(2)` and 4 after `send(1)`: the amount is debited and credited to no
account of the system.

Culprit: `Solidity/Source/Eval.lean:1641-1646` (`callAddr`: an address
without an instance is the environment's, so the caller is debited and the
call is recorded as a call out; the check `a = F.this` at line 1634 is only in
the instance branch, and during construction `instanceAt` is `none` because
`deploy`, `Solidity/Source/Semantics.lean:176`, sets the code afterwards).
Suggested fix: in `callAddr`, treat `a = F.this` as a self-transfer whether
or not the account has code yet (succeed with empty return data when it has
none).

This is a run of the source semantics, not a refutation of an endpoint
theorem.
-/

namespace Solidity.Examples.RedTeam.Source.ConstructorSelfPayment
open Solidity.Roadmap (Pipeline)

def src (body : String) : String := "
contract C {
  constructor() payable { " ++ body ++ " }
  function bal() public returns (uint) { return address(this).balance; }
}"

/-- Deployed with value 5: the balance a later call reads. -/
def balance (p : Pipeline) (body : String) (n : Nat) : Bool :=
  run p (src body) "C" [⟨"bal()", 0, []⟩] 5 == some [.success [], ret n]

-- solc: 5 in all four runs
#guard balance .legacy "payable(address(this)).transfer(2);" 3
#guard balance .viaIR "payable(address(this)).transfer(2);" 3
#guard balance .legacy "payable(address(this)).send(1);" 4
#guard balance .viaIR "payable(address(this)).send(1);" 4
-- agreement: no payment
#guard balance .legacy "" 5

end Solidity.Examples.RedTeam.Source.ConstructorSelfPayment

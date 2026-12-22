import Solidity.Calculus.LabelledOld.Inductive
import Solidity.Calculus.Closers
import Solidity.Examples.LabelledOld.Programs

/-!
# An external call related to the state before it

`payable(msg.sender).transfer(7)` between a label and an assertion: the claim
reads the ledger at the label, and the storage the call leaves as it was.
-/

namespace Solidity.Examples.LabelledOld.Pay

open Solidity.LabelledOld

local instance : InContract := ⟨StandardExample⟩

/-- `(msg.sender != address(this) ==> net(msg.sender) == \old@paying(net(msg.sender)) - 7) &&
total == \old@paying(total)`; a contract that pays itself moves nothing. -/
def paid : Claim StandardExample [] :=
  TwoState.since (cdlIn![old, oldNet]{
    (¬ msg.sender = this → net(msg.sender) = net(oldNet, msg.sender) - 7) ∧
      find(storage, total) = find(old, total) })
    (.named "paying")

/-- ```solidity
total = total + 1;
label paying;
payable(msg.sender).transfer(7);
assert (msg.sender != address(this) ==> net(msg.sender) == \old@paying(net(msg.sender)) - 7) &&
  total == \old@paying(total);
``` -/
def program : Labelled StandardExample [] [] :=
  .code (sol{ total = total + 1; }) <| .label "paying" <|
    .code (sol{ payable(msg.sender).transfer(7); }) <| .assert paid .nil

/-- The formula the rules leave of `Pay.program`. -/
def obligation : Fml StandardExample [] :=
  match program.obligation .tt paid with
  | .ok φ => φ
  | .error _ => .ff

/-- The transfer is related to the state just before it, past an earlier write. -/
theorem obligation_valid : Fml.Valid obligation := by
  sol_prove
  all_goals sol_leaf
  all_goals sol_close

/-- Every run of `Pay.program` does what its claims say. -/
theorem correct : Correct .tt program paid :=
  program.correct_of_obligation rfl obligation_valid

end Solidity.Examples.LabelledOld.Pay

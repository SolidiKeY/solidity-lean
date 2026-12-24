import Solidity.Examples.Stress.TokenStream.Admin
import Solidity.Examples.Stress.TokenStream.Views
import Solidity.Examples.Stress.TokenStream.Withdraw

/-!
# Stress test: token streams

A linear token stream (deposit, rate per second, withdraw, cancel with pro-rata refund), proved on
`TokenStreamTry.sol` (`Contract.lean` says what differs from `TokenStream.sol`). `⊢` reads a `try` as
a call that does not call back and answers anything.

* Effect, the main reverts, and the amounts of other streams kept: the owner functions, `setRecipient`,
  `withdraw`, `createStream` (not its rate). That a call returns: the owner functions only.
* The value of each view: of `getStream` the amounts, of `withdrawable` and `refundable` between start
  and stop or canceled.
* `cancel`: only when it reverts; its effect is `cancel_effect_goal`.
* The shares of a live stream sum to its deposit (`Views.shares_sum_to_deposit`), in every typed
  state; no invariant over transaction sequences is proved.
-/

namespace Solidity.Examples.Stress.TokenStream
local instance : InContract := ⟨Tried.TokenStream⟩
open scoped Scoped

/-- `cancel(id)` by the sender between start and stop: the recipient has the streamed amount, the
sender the rest. A `stream_theorem` proof took 436 s and 11 GB outside the build; none is checked. -/
def cancel_effect_goal : Fml Tried.TokenStream [] :=
  dl!{ msg.sender == _streams[id].sender ∧ _streams[id].canceled == false ∧
      ¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
    [ cancel(id); ] (_streams[id].withdrawn =
        (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond ∧
      _streams[id].withdrawn + _streams[id].refunded == _streams[id].deposit ∧
      _streams[id].canceled == true) }

/-- `setRecipient(id, n)`: `sol_prove` leaves this leaf, `leaf_ints` closes it. -/
example : ⊢ dl!{ [ setRecipient(id, n); ] (_streams[id].recipient == n ∧ n != 0) } := by
  fail_if_success (sol_prove; done)
  exact Admin.setRecipient_effect

/-- `q = a / b; m = a % b;`: neither `sol_prove` nor `sol_auto` closes this, so `createStream`'s
`deposit = ratePerSecond * duration` is open; what it stores is `Admin.createStream_effect`. -/
example (h : ⊢ dl!{ [ uint q = a / b; uint m = a % b; ] (m == 0 → a = q * b) }) :
    ⊢ dl!{ [ uint q = a / b; uint m = a % b; ] (m == 0 → a = q * b) } := by
  fail_if_success (sol_prove; done)
  fail_if_success sol_auto
  exact h

/-- error: Solidity elaboration failed: token.transfer(…): the callee is not a function value -/
#guard_msgs in #check dl!{ [ require(token.transfer(to_, d)); ] true }
/-- error: Solidity elaboration failed: getStream returns a reference (Stream): a call's value is a value type -/
#guard_msgs in #check spec!{ getStream }
/-- error: unexpected syntax cdl[InContract.contract✝]{ d % e = 0 } -/
#guard_msgs (whitespace := lax) in #check dl!{ d % e = 0 }
/-- info: 'Solidity.Examples.Stress.TokenStream.Views.shares_sum_to_deposit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Views.shares_sum_to_deposit
/-- info: 'Solidity.Examples.Stress.TokenStream.Withdraw.withdraw_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Withdraw.withdraw_effect
/-- info: 'Solidity.Examples.Stress.TokenStream.Admin.createStream_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Admin.createStream_effect

end Solidity.Examples.Stress.TokenStream

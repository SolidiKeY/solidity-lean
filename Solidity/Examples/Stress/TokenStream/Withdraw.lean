import Solidity.Examples.Stress.TokenStream.Leaf
import Solidity.Examples.Stress.TokenStream.Contract

/-! # Token stream: `withdraw`, and when `cancel` reverts -/

namespace Solidity.Examples.Stress.TokenStream.Withdraw
local instance : InContract := ⟨Tried.TokenStream⟩
open scoped Scoped
set_option Elab.async false

/-- `withdraw(id, a)` from a stream that does not exist reverts. -/
theorem withdraw_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ withdraw(id, a); ] false } := by sol_prove

/-- `withdraw(id, a)` by any account but the recipient reverts. -/
theorem withdraw_only_recipient :
    ⊢ dl!{ msg.sender != _streams[id].recipient → [ withdraw(id, a); ] false } := by sol_prove

/-- `withdraw(id, a)` from a canceled stream reverts. -/
theorem withdraw_canceled :
    ⊢ dl!{ _streams[id].canceled == true → [ withdraw(id, a); ] false } := by sol_prove

/-- `withdraw(id, a)` adds `a`, which is not 0, to the withdrawn amount and keeps the deposit and the
refund. It returns only after the start. -/
stream_theorem withdraw_effect :
    ⊢ dl!{ w == _streams[id].withdrawn ∧ d == _streams[id].deposit ∧ r == _streams[id].refunded →
      [ withdraw(id, a); ] (_streams[id].withdrawn == w + a ∧ a != 0 ∧ _streams[id].deposit == d ∧
        _streams[id].refunded == r ∧ ¬ block.timestamp <= _streams[id].startTime) }

/-- After `withdraw(id, a)` between start and stop, no more than the streamed amount is withdrawn. -/
stream_theorem withdraw_bound :
    ⊢ dl!{ ¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
      [ withdraw(id, a); ] _streams[id].withdrawn <=
        (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond }

/-- `withdraw(id, a)` keeps the accounting of every other stream `j`. -/
stream_theorem withdraw_keeps :
    ⊢ dl!{ j != id ∧ w == _streams[j].withdrawn ∧ d == _streams[j].deposit ∧
        r == _streams[j].refunded → [ withdraw(id, a); ]
      (_streams[j].withdrawn == w ∧ _streams[j].deposit == d ∧ _streams[j].refunded == r) }

/-- `cancel(id)` of a stream that does not exist reverts. -/
theorem cancel_unknown : ⊢ dl!{ _streams[id].sender == 0 → [ cancel(id); ] false } := by sol_prove

/-- `cancel(id)` by an account that is neither party reverts. -/
theorem cancel_only_party : ⊢ dl!{ msg.sender != _streams[id].sender ∧
    msg.sender != _streams[id].recipient → [ cancel(id); ] false } := by sol_prove

/-- `cancel(id)` of a canceled stream reverts. -/
theorem cancel_canceled :
    ⊢ dl!{ _streams[id].canceled == true → [ cancel(id); ] false } := by sol_prove

end Solidity.Examples.Stress.TokenStream.Withdraw

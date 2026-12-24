import Solidity.Examples.Stress.TokenStream.Leaf
import Solidity.Examples.Stress.TokenStream.Contract

/-! # Token stream: the view functions, and the two shares of the deposit -/

namespace Solidity.Examples.Stress.TokenStream.Views
local instance : InContract := ⟨Tried.TokenStream⟩
open scoped Scoped
set_option Elab.async false

/-- `getStream(id)` of a stream that does not exist reverts. -/
theorem getStream_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ Stream memory r = getStream(id); ] false } := by sol_prove

/-- `getStream(id)` returns the stored amounts. -/
theorem getStream_value :
    ⊢ dl!{ [ Stream memory r = getStream(id); ] (r.deposit == _streams[id].deposit ∧
      r.withdrawn == _streams[id].withdrawn ∧ r.refunded == _streams[id].refunded) } := by sol_prove

/-- `elapsed(id)` of a stream that does not exist reverts. -/
theorem elapsed_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ uint r = elapsed(id); ] false } := by sol_prove

/-- `elapsed(id)`: 0 up to the start, then the time since the start, from the stop on the duration. -/
stream_theorem elapsed_value :
    ⊢ dl!{ [ uint r = elapsed(id); ] (
      (block.timestamp <= _streams[id].startTime → r == 0) ∧
      (¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
        r == block.timestamp - _streams[id].startTime) ∧
      (¬ block.timestamp <= _streams[id].startTime ∧ block.timestamp >= _streams[id].stopTime →
        r == _streams[id].stopTime - _streams[id].startTime)) }

/-- `streamed(id)`: the elapsed time at the rate, in each phase. -/
stream_theorem streamed_value :
    ⊢ dl!{ [ uint r = streamed(id); ] (
      (block.timestamp <= _streams[id].startTime → r == 0) ∧
      (¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
        r = (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond) ∧
      (¬ block.timestamp <= _streams[id].startTime ∧ block.timestamp >= _streams[id].stopTime →
        r = (_streams[id].stopTime - _streams[id].startTime) * _streams[id].ratePerSecond)) }

/-- `withdrawable(id)` and `refundable(id)` of a canceled stream are 0. -/
theorem canceled_value : ⊢ dl!{ _streams[id].canceled == true →
    [ uint a = withdrawable(id); uint b = refundable(id); ] (a == 0 ∧ b == 0) } := by sol_prove

/-- Between start and stop `withdrawable(id)` is the streamed amount less what was withdrawn, and
`refundable(id)` the deposit less the streamed amount. -/
stream_theorem shares_value :
    ⊢ dl!{ _streams[id].canceled == false ∧ ¬ block.timestamp <= _streams[id].startTime ∧
        ¬ block.timestamp >= _streams[id].stopTime →
      [ uint a = withdrawable(id); uint b = refundable(id); ] (a + _streams[id].withdrawn =
          (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond ∧
        b + (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond =
          _streams[id].deposit) }

/-- The property of the contract, for a live stream at any time: if both views return, what was
withdrawn, `withdrawable(id)` and `refundable(id)` sum to the deposit, so withdrawn plus refundable
does not exceed it. -/
stream_theorem shares_sum_to_deposit :
    ⊢ dl!{ _streams[id].canceled == false →
      [ uint a = withdrawable(id); uint b = refundable(id); ]
      (_streams[id].withdrawn + a + b == _streams[id].deposit ∧
        _streams[id].withdrawn + b <= _streams[id].deposit) }

end Solidity.Examples.Stress.TokenStream.Views

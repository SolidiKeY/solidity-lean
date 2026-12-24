import Solidity.Examples.Stress.TokenStream.Leaf
import Solidity.Examples.Stress.TokenStream.Contract

/-!
# Token stream: the view functions

The value of each view in each phase of the stream: before the start, between start and stop, from the
stop on, and after a cancel. Preconditions name the phase; `false` after a box is "reverts always".
-/

namespace Solidity.Examples.Stress.TokenStream.Views
local instance : InContract := ⟨Tried.TokenStream⟩
open scoped Scoped
set_option Elab.async false

/-- `getStream(id)` of a stream that does not exist reverts. -/
theorem getStream_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ Stream memory r = getStream(id); ] false } := by sol_prove

/-- `getStream(id)` returns the stored deposit. -/
theorem getStream_deposit :
    ⊢ dl!{ [ Stream memory r = getStream(id); ] r.deposit == _streams[id].deposit } := by sol_prove

/-- `elapsed(id)` of a stream that does not exist reverts. -/
theorem elapsed_unknown :
    ⊢ dl!{ _streams[id].sender == 0 → [ uint r = elapsed(id); ] false } := by sol_prove

/-- `elapsed(id)` up to the start is 0. -/
theorem elapsed_before :
    ⊢ dl!{ block.timestamp <= _streams[id].startTime → [ uint r = elapsed(id); ] r == 0 } := by
  sol_prove

/-- `elapsed(id)` between start and stop is the time since the start. -/
stream_theorem elapsed_during :
    ⊢ dl!{ ¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
      [ uint r = elapsed(id); ] r == block.timestamp - _streams[id].startTime }

/-- `elapsed(id)` from the stop on is the whole duration. -/
stream_theorem elapsed_after :
    ⊢ dl!{ ¬ block.timestamp <= _streams[id].startTime ∧ block.timestamp >= _streams[id].stopTime →
      [ uint r = elapsed(id); ] r == _streams[id].stopTime - _streams[id].startTime }

/-- `streamed(id)` up to the start is 0. -/
stream_theorem streamed_before :
    ⊢ dl!{ block.timestamp <= _streams[id].startTime → [ uint r = streamed(id); ] r == 0 }

/-- `streamed(id)` between start and stop is the elapsed time at the rate. -/
stream_theorem streamed_during :
    ⊢ dl!{ ¬ block.timestamp <= _streams[id].startTime ∧ ¬ block.timestamp >= _streams[id].stopTime →
      [ uint r = streamed(id); ]
      r = (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond }

/-- `streamed(id)` from the stop on is the duration at the rate. -/
stream_theorem streamed_after :
    ⊢ dl!{ ¬ block.timestamp <= _streams[id].startTime ∧ block.timestamp >= _streams[id].stopTime →
      [ uint r = streamed(id); ]
      r = (_streams[id].stopTime - _streams[id].startTime) * _streams[id].ratePerSecond }

/-- `withdrawable(id)` of a canceled stream is 0. -/
theorem withdrawable_canceled :
    ⊢ dl!{ _streams[id].canceled == true → [ uint r = withdrawable(id); ] r == 0 } := by sol_prove

/-- `refundable(id)` of a canceled stream is 0. -/
theorem refundable_canceled :
    ⊢ dl!{ _streams[id].canceled == true → [ uint r = refundable(id); ] r == 0 } := by sol_prove

/-- `withdrawable(id)` between start and stop: with what was withdrawn, the streamed amount. -/
stream_theorem withdrawable_during :
    ⊢ dl!{ _streams[id].canceled == false ∧ ¬ block.timestamp <= _streams[id].startTime ∧
        ¬ block.timestamp >= _streams[id].stopTime →
      [ uint r = withdrawable(id); ] r + _streams[id].withdrawn =
        (block.timestamp - _streams[id].startTime) * _streams[id].ratePerSecond }

/-- `refundable(id)` between start and stop: with the streamed amount, the deposit. -/
stream_theorem refundable_during :
    ⊢ dl!{ _streams[id].canceled == false ∧ ¬ block.timestamp <= _streams[id].startTime ∧
        ¬ block.timestamp >= _streams[id].stopTime →
      [ uint r = refundable(id); ] r + (block.timestamp - _streams[id].startTime) *
        _streams[id].ratePerSecond = _streams[id].deposit }

end Solidity.Examples.Stress.TokenStream.Views

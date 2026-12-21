import Solidity.Yul.RawCheckedAdapter
import Solidity.Yul.RawSourceAdapterIfElse

/-! Conditional composition over actual checked executable statement producers.
Nested branches retain exact normal/break/continue/error flow and raw frames.
Source transport keeps actual producer, checked-frame and coherence premises. -/
namespace Solidity.Yul.RawCheckedAdapterIfElse

def run {ctx returns modifier u condition yes no}
    (test : LocalBoolControl.Supported ctx.env ctx.tys condition)
    (one : RawCheckedAdapter.Adapter ctx returns modifier u yes)
    (two : RawCheckedAdapter.Adapter ctx returns modifier u no)
    (pipeline : Solidity.Roadmap.Pipeline) (fuel : Nat) (state : RawFrame.State ctx) :
    Solidity.Source.R RawLoopBody.Flow × RawFrame.State ctx :=
  match fuel with
  | 0 => (.error .timeout,state)
  | n+1 =>
    let first := RawCondition.eval test n state
    match first.1 with
    | .error halt => (.error halt,first.2)
    | .ok choice => if choice then one.run pipeline n first.2
      else two.run pipeline n first.2

end Solidity.Yul.RawCheckedAdapterIfElse

namespace Solidity.Yul.RawCheckedAdapterIfElse




end Solidity.Yul.RawCheckedAdapterIfElse
